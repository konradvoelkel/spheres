// Static site build for the Atlas of Spheres: build/atlas-bundle.json -> dist/. KaTeX runs here only.
//   node web/build.mjs [--bundle build/atlas-bundle.json] [--out dist] [--env site/site.env]
// Fails on: KaTeX errors (strict), unfilled placeholders, escaped tags, broken internal links,
// unexpected scripts, missing env keys; for search: invalid JSON-LD, duplicate titles, descriptions outside
// 50–170 characters, canonicals to non-canonical pages, a sitemap that is not exactly the indexable pages.
import { readFileSync, writeFileSync, mkdirSync, rmSync, cpSync, existsSync, readdirSync, statSync } from "node:fs";
import { createHash } from "node:crypto";
import { gzipSync } from "node:zlib";
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { blocks, inline, tex, esc, texCount, texStats } from "./lib/md.mjs";
import { fitTables } from "./lib/tables.mjs";
import { board, frame, LIGHT, sign, signBars, sprite } from "./lib/signs.mjs";
import { parseState, layout, secondValue, cellShows, mergePrimes, boundsLine } from "./assets/grid-core.js";
import { bibText, citeMisc, citePlain } from "./assets/cite.js";
import { cellValues, thinPage, knownKind, fitList, supNum, subNum, ordinal, sphereWords, combinedBound, absorbed, asciiTex, shortTitle } from "./lib/groups.mjs";
import { byItem, companionAnchor, proofLabel, proofShort, stmtCode, linkDecls, representative, atlasSummary, itemRows, placeholderRows, leanAnchor, leanDefAnchor, phAnchor, KIND_WORDS, docParts, PROVED_KINDS, provedRows, shortDecl } from "./lib/lean.mjs";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const arg = (k, d) => { const i = process.argv.indexOf(k); return i > 0 ? process.argv[i + 1] : d; };
// Relative paths are taken from the repository root, absolute ones as they are.
const BUNDLE = resolve(ROOT, arg("--bundle", "build/atlas-bundle.json"));
// /data/: the cells files and each page's raw data, written beside the bundle (scripts/export_cells.py, export_pages.py)
const DATA_DIR = join(dirname(BUNDLE), "data");
const OUT = resolve(ROOT, arg("--out", "dist"));
const ENVF = resolve(ROOT, arg("--env", "site/site.env"));
// OUT is deleted before writing: never the repository or a folder above it.
if ((ROOT + sep).startsWith(OUT + sep) || OUT === dirname(OUT)) throw new Error(`--out ${OUT}: refusing to replace a folder that contains the repository`);

// ---------- configuration ----------
const readEnv = (f) => Object.fromEntries(readFileSync(f, "utf8").split("\n").filter((l) => l.trim() && !l.trim().startsWith("#"))
  .map((l) => [l.slice(0, l.indexOf("=")).trim(), l.slice(l.indexOf("=") + 1).trim()]));
// The imprint data (author, contact, postal address) lives in a gitignored file beside site.env (PLAYBOOK §3.10):
// site/site.local.env, or the file SITE_LOCAL_ENV names (the server's publisher: /etc/spheres/site.local.env).
// Copy site/site.local.env.example to start; the build stops without it.
const LOCALF = resolve(ROOT, arg("--local-env", process.env.SITE_LOCAL_ENV || "site/site.local.env"));
if (!existsSync(LOCALF)) throw new Error(`${relative(ROOT, LOCALF)} is missing: copy site/site.local.env.example and fill in the imprint data`);
const env = { ...readEnv(ENVF), ...readEnv(LOCALF) };
for (const k of ["SITE_ORIGIN", "SITE_AUTHOR", "SITE_CONTACT", "SITE_ADDRESS", "STAGING"]) {
  if (!env[k]) throw new Error(`site.env: ${k} is missing or empty`);
}
if (!["0", "1"].includes(env.STAGING)) throw new Error("site.env: STAGING must be 0 or 1");
const STAGING = env.STAGING === "1";
// The write path (SPEC §14) needs the server's /api and /mod and a CSP that allows them. A tree for a server
// without them (site/deploy.sh DEPLOY_MODE=files, while spheres_write is off) is built with SPHERES_WRITE=0:
// no vote buttons, no "Add information" links, and the three pages say the write path opens soon.
if (!["", "0", "1"].includes(process.env.SPHERES_WRITE ?? "")) throw new Error("SPHERES_WRITE must be 0 or 1");
const WRITE = process.env.SPHERES_WRITE !== "0";
// The public repository (research/going-public.md): empty while it is private, and then no page links it. Set, the
// site offers pull requests beside the form: a section on /contribute/ (with the write path off too) and on About.
const REPO = (env.PUBLIC_REPO ?? "").replace(/\/$/, "");
if (REPO && !/^https:\/\/github\.com\/[\w.-]+\/[\w.-]+$/.test(REPO)) throw new Error("site.env: PUBLIC_REPO must be empty or https://github.com/<owner>/<repo>");
const ORIGIN = env.SITE_ORIGIN.replace(/\/$/, "");
// Bing Webmaster Tools' ownership check: a meta tag on the home page (site.env BING_SITE_VERIFICATION; Konrad 2026-12-07)
const BING = (env.BING_SITE_VERIFICATION ?? "").trim();
if (BING && !/^[0-9A-F]{32}$/.test(BING)) throw new Error("site.env: BING_SITE_VERIFICATION must be 32 hex digits");
const SITE = "Atlas of Spheres";

const B = JSON.parse(readFileSync(BUNDLE, "utf8"));
const V = B.vocabularies;
const byId = (xs) => Object.fromEntries(xs.map((x) => [x.id, x]));
const bases = byId(V.bases), techniques = byId(V.techniques), maps = byId(V.maps), refs = byId(B.references);
const atlases = byId(B.atlases), entries = byId(B.entries), families = byId(B.families), rules = byId(B.rules);
const tables = byId(B.tables), mapRules = byId(B.map_rules);
// An entry that a newer one `supersedes` (SPEC §13): out of the grids already (scripts/atlas/model.py active_entries);
// its page stays, says so under its heading and stays out of search (SEO audit 2026-12-07: "π₈₂ˢ not determined" was
// indexed with no pointer to the complete value).
const SUPERSEDED_BY = Object.fromEntries(B.entries.filter((e) => e.supersedes).map((e) => [e.supersedes, e.id]));
const VERSION = `${B.version.commit}${B.version.dirty ? "+dirty" : ""}`;
const VDATE = B.version.date || "";
// The release tag ("v1.0.0", or "v1.0.0+3" for a build 3 commits after it); "unreleased" before the first one.
const RELEASE = B.version.release || "";
// The Lean track (scripts/atlas/lean_report.py), written beside the bundle by build_browser_data.py.
const LEANF = join(dirname(BUNDLE), "lean.json");
if (!existsSync(LEANF)) throw new Error(`build: ${LEANF} missing; scripts/build_browser_data.py writes it beside the bundle`);
const LN = JSON.parse(readFileSync(LEANF, "utf8"));
const LEAN_BY = byItem(LN);
// The top of the trust ladder (Konrad, 2026-12-07): every Lean statement of the item proved, by the audit's
// classification (standard axioms only: no sorry, no placeholder). Above citation checked; no expert step.
const leanProved = (id) => { const ss = LEAN_BY.statements[id] || []; return ss.length > 0 && ss.every((s) => s.audit === "proved"); };
// the level (sheaf or sections) only where the atlas has both; a classical page has groups only (UX review 2026-12-07)
const levelBadge = (it) => (atlases[it.atlas]?.levels.length > 1
  ? ` <span class="badge" title="${it.level === "sheaf" ? "a statement about the homotopy sheaf" : "a statement about the groups of sections over the base"}">${esc(it.level)}</span>` : "");
// A table's Lean statements, one per value, have a page of their own, <table page>/lean/ (SEO audit 2026-12-07: they were
// 83–96 % of a table page's text, 222 theorems on Toda's); every other item shows its statements under #lean.
const LEAN_PAGE = new Set(B.tables.filter((t) => (LEAN_BY.statements[t.id] || []).length).map((t) => t.id));
const leanPageUrl = (id) => `${itemUrl(id)}lean/`;
/** The page that shows an item's Lean statements, with a statement's anchor (leanAnchor) where one is given. */
const leanHref = (id, anchor = "lean") => (LEAN_PAGE.has(id) ? `${leanPageUrl(id)}${anchor === "lean" ? "" : `#${anchor}`}`
  : kindOf(id)[0] === "map_rule" ? `/lean/#${anchor === "lean" ? leanAnchor(id) : anchor}` : `${itemUrl(id)}#${anchor}`);
// The badge links what it claims (SEO audit 2026-12-07: plain text on the group rows): the item's Lean section, or the
// statement itself where one is named.
const LEAN_TITLE = "Every Lean statement of this item is proved, on mathlib and TauCeti, with no sorry and no placeholder.";
const leanBadge = (id) => (leanProved(id) ? ` <a class="badge lean_proved" href="${leanHref(id)}" title="${LEAN_TITLE}">proved in Lean</a>` : "");

// ---------- data modules ----------
// The explorer's data (the cells of a grid, the console's previews) is not in the page but in a file of its own
// beside app.js, assets/data/<name>.<hash>.js (M10 "pages of sane size", Konrad 2026-12-06): `/` and the classical
// unstable atlas share one, and a reader's browser keeps it between pages. The name carries a hash of the content, so
// a cached copy is never stale. An ES module rather than JSON: the server's CSP (connect-src 'none' while the write
// path is off) forbids fetch, and import() needs only script-src 'self'. app.js finds it relative to itself.
const DATA = new Map();
function dataModule(stem, obj) {
  const text = `export default ${JSON.stringify(obj)};\n`;
  const name = `${stem.replace(/[^\w-]/g, "_")}.${createHash("sha256").update(text).digest("hex").slice(0, 12)}.js`;
  DATA.set(name, text);
  return name;
}
// No HTML page above this (M10); the build fails otherwise.
const MAX_PAGE_BYTES = 2 * 1024 * 1024;

// ---------- helpers ----------
const STATUS_LABEL = { proved: "proved", announced: "announced", conditional: "conditional", conjecture: "conjecture", open_unknown: "open / unknown" };
// The explorer's status filter, with the marks of the cells: "proved" in two disjoint parts (grid-core.js FILTERS).
const STATUS_FILTERS = [["lean", '<span class="lean-mark">Lean</span>', "proved in Lean"], ["literature", "✓", "proved in the literature, not in Lean here"],
  ["announced", "✓*", STATUS_LABEL.announced], ["conditional", "◐", STATUS_LABEL.conditional], ["conjecture", "◇", STATUS_LABEL.conjecture], ["open_unknown", "?", STATUS_LABEL.open_unknown]];
const VERIF_LABEL = { unverified: "unverified", citation_checked: "citation checked" };
const PROP_LABEL = { iso: "isomorphism", injective: "injective", surjective: "surjective", split_surjective: "split surjective",
  nonzero: "non-zero", zero: "zero", unknown: "unknown", completion: "ℓ-completion (⊗ ℤ_ℓ)", image_in: "image in n·ℤ" };
/** A recorded property in words; an image_in on an edge names its multiple ("image in 16ℤ"), plain text. */
const propLabel = (p) => (p.property === "image_in" && p.multiple ? `image in ${p.multiple}ℤ` : PROP_LABEL[p.property]);
/** What a property holds after, plain text: its qualifier, or its localization (SPEC §13.19); "" for neither. */
const afterText = (p) => (p.qualifier ? p.qualifier
  : p.localization?.kind === "completion" && p.localization.eta ? `after completion at ${p.localization.at} and η`
  : p.localization?.kind === "completion" ? `after ${p.localization.at}-completion`
  : p.localization?.kind === "rationalization" ? "after rationalization" : "");
const afterParen = (p) => (afterText(p) ? ` (${afterText(p)})` : "");
const KIND_PREFIX = { entry: "e", family: "f", rule: "r", table: "t" };
// "proved" is the state of the mathematics (the cited source proves it), not of Lean: beside a Lean link that says
// "not proved yet" a bare "proved" read as a contradiction (Konrad, 2026-12-07, on /maps/). The Lean side has its own
// badge, "proved in Lean".
const statusBadge = (s) => (s === "proved"
  ? `<span class="badge proved" title="The cited source proves it. Whether Lean proves it is a separate badge, &quot;proved in Lean&quot;.">proved in the literature</span>`
  : `<span class="badge ${s}">${STATUS_LABEL[s]}</span>`);
// An open item that carries bounds but gives the value of none of its cells (another item gives the group there):
// it states a bound, so "open" would mislead (M10: the image of J in stems 15–87, where the groups are known).
// Its badge says "bound only"; /open/ does not list it.
const BOUND_ONLY = new Set([...B.entries, ...B.families, ...B.tables]
  .filter((it) => it.status === "open_unknown" && it.value?.bounds && !B.open_cells.some((c) => c.origin_id === it.id)).map((it) => it.id));
const itemBadge = (it) => (BOUND_ONLY.has(it.id)
  ? `<span class="badge bound" title="A bound on the group, not the group itself; the cells it is about take their value from other sources.">bound only</span>`
  : statusBadge(it.status));
// Who set the level (UX review 2026-12-06): so far every check was Claude's, and the badge says so.
const byModel = (v) => !!v && v.level !== "unverified" && /^claude/i.test(v.by || "");
// A note in a tooltip: its $…$ in Unicode, the rest as written (plainLabel on the whole note made the entry id
// classical_stable_pi_51_two_primary into "classicalₛtableₚi₅1…": UX review 2026-12-07).
const plainMath = (s) => String(s).replace(/\$([^$]*)\$/g, (m) => plainLabel(m)).replace(/`/g, "");
const verifBadge = (v) => `<span class="badge ${v.level}" title="${esc(plainMath([v.by && v.level !== "unverified" ? `${VERIF_LABEL[v.level]} by ${v.by}${v.date ? ` on ${v.date}` : ""}.` : "", v.note || ""].filter(Boolean).join(" ")))}">${VERIF_LABEL[v.level]}${byModel(v) ? " by Claude" : ""}</span>`;

const UNI = [
  // \bar\kappa has a macron and keeps the space after it ("κ has order 8", it was "κhas": SEO audit 2026-12-09)
  [/\\bar\s*\\kappa(?![a-zA-Z])\s*/g, "κ\u0304 "],
  // whole commands first, so that \beta and \zeta are not read as \b + η (UX review 2026-12-06: "ℓ-completion … is -ℤℓ"
  // had lost its ⊗)
  ...[["otimes", "⊗"], ["oplus", "⊕"], ["times", "×"], ["to", "→"], ["infty", "∞"], ["cong", "≅"], ["simeq", "≃"], ["zeta", "ζ"],
    ["theta", "θ"], ["beta", "β"], ["rho", "ρ"], ["alpha", "α"], ["gamma", "γ"], ["mu", "μ"], ["Sigma", "Σ"], ["Omega", "Ω"], ["Phi", "Φ"],
    // (SEO audit 2026-12-07: "ν∈π₃,₂𝟙" had become "νπ₃,₂𝟙", "ψᵏ" "ᵏ", "M²→⋯" "M²→")
    ["in", "∈"], ["psi", "ψ"], ["phi", "ϕ"], ["varphi", "φ"], ["lambda", "λ"], ["delta", "δ"], ["epsilon", "ϵ"], ["varepsilon", "ε"],
    ["omega", "ω"], ["chi", "χ"], ["xi", "ξ"], ["kappa", "κ"], ["Gamma", "Γ"], ["Delta", "Δ"], ["Lambda", "Λ"], ["Pi", "Π"], ["Psi", "Ψ"],
    ["cdots", "⋯"], ["ldots", "…"], ["dots", "…"], ["cdot", "⋅"], ["circ", "∘"], ["partial", "∂"], ["ast", "∗"], ["pm", "±"],
    ["subseteq", "⊆"], ["subset", "⊂"], ["setminus", "∖"], ["vee", "∨"], ["approx", "≈"], ["sim", "∼"], ["ne", "≠"], ["mid", "∣"],
    ["twoheadrightarrow", "↠"], ["hookrightarrow", "↪"], ["rightarrow", "→"], ["leftarrow", "←"], ["mapsto", "↦"], ["emptyset", "∅"]]
    .map(([c, u]) => [new RegExp(`\\\\${c}(?![a-zA-Z])\\s*`, "g"), u]),
  // the macros of katex-macros.json (SEO audit 2026-12-07: "$\KM_{n+2}/24$ inside …" lost its K, "a $\Gm$-torsor" its 𝔾ₘ)
  ...[["KMW", "Kᴹᵂ"], ["KM", "Kᴹ"], ["GWsh", "GW"], ["GW", "GW"], ["W", "W"], ["Gm", "𝔾ₘ"]].map(([c, u]) => [new RegExp(`\\\\${c}(?![a-zA-Z])`, "g"), u]),
  [/\\colon\s*/g, ": "],
  [/\\mathbb\{A\}/g, "𝔸"], [/\\mathbb\{P\}/g, "ℙ"], [/\\mathbb\{G\}/g, "𝔾"], [/\\mathbb\{C\}/g, "ℂ"],
  [/\\mathbb\{R\}/g, "ℝ"], [/\\mathbb\{Z\}/g, "ℤ"], [/\\mathbb\{F\}/g, "𝔽"], [/\\smallsetminus\s*/g, "∖"], [/\\wedge\s*/g, "∧"],
  [/\\geq\s*/g, "≥"], [/\\leq?(?![a-zA-Z])\s*/g, "≤"], [/\\neq\s*/g, "≠"], [/\\frac\s*(?:\{([^{}]*)\}|(\w))\s*(?:\{([^{}]*)\}|(\w))/g, "$1$2/$3$4"],
  [/\\tau/g, "τ"], [/\\eta/g, "η"], [/\\pi/g, "π"], [/\\nu/g, "ν"], [/\\sigma/g, "σ"], [/\\ell/g, "ℓ"], [/\\operatorname\{([^}]*)\}/g, "$1 "], [/\\math(?:rm|bf)\{([^}]*)\}/g, "$1"],
  [/\^1/g, "¹"], [/\^2/g, "²"], [/\^3/g, "³"], [/C_2/g, "C₂"],
  [/\\pmod\s*\{?(\w+)\}?/g, " (mod $1)"], [/\\bmod\s*/g, " mod "], [/\\equiv\s*/g, "≡ "]];
/** Readable plain text from a label with $math$: for <title>, aria labels and the drawer. */
const clip = (s, n) => (s.length <= n ? s : `${s.slice(0, s.lastIndexOf(" ", n - 1))}…`);
// Sub- and superscripts in Unicode where a character has one (π₃,₂, 𝔾ₘ, (ℙ¹)∧ⁿ); others stay as they are.
const SUB = Object.fromEntries([..."0123456789+-=()aeoxhklmnpstijruv"].map((c, i) => [c, [..."₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜᵢⱼᵣᵤᵥ"][i]]));
const SUP = Object.fromEntries([..."0123456789+-=()niabcdekmts"].map((c, i) => [c, [..."⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱᵃᵇᶜᵈᵉᵏᵐᵗˢ"][i]]));
function plainLabel(md) {
  let s = String(md).replace(/\$/g, "").replace(/\\mathbb\{1\}/g, "𝟙");
  for (const [re, to] of UNI) s = s.replace(re, to);
  s = s.replace(/([_^])(?:\{([^{}]*)\}|([^\s{}\\]))/g, (m, op, grp, one) => [...(grp ?? one)].map((ch) => (op === "_" ? SUB : SUP)[ch] ?? ch).join(""));
  return s.replace(/\\[a-zA-Z]+/g, "").replace(/[{}]/g, "").replace(/\s+/g, " ").trim();
}
/** Like plainLabel, for <title> and meta descriptions: keeps the group of a multi-character index, so that
 *  S^{2,1} and π_{n+1} stay what a reader would type (plainLabel gives S²,¹ and πₙ₊₁). */
function metaText(md) {
  let s = String(md).replace(/\$/g, "").replace(/\\mathbb\{1\}/g, "𝟙");
  for (const [re, to] of UNI) s = s.replace(re, to);
  s = s.replace(/\\[a-zA-Z]+/g, "").replace(/([_^])\{([^{}]*)\}/g, (m, op, x) => ([...x.trim()].length > 1 ? `${op}\u0001${x.trim()}\u0002` : op + x.trim()));
  return s.replace(/[{}]/g, "").replace(/\u0001/g, "{").replace(/\u0002/g, "}").replace(/\s+/g, " ").trim();
}
/** For titles and meta descriptions, after metaText: no braces in a search result (SEO audit 2026-12-07, 197 had them).
 *  A group index goes to Unicode where each of its characters has one (π₃,₂, S²,¹, π₁₇₊ₖ; a smash power ∧ stays on the
 *  line: 𝔾_m∧³), else into parentheses (S^(n+σ)). */
const descText = (s) => s.replace(/([_^])\{([^{}]*)\}/g, (m, op, x) => {
  const t = op === "_" ? SUB : SUP;
  return [...x].every((ch) => t[ch] || ch === "," || ch === "∧") ? [...x].map((ch) => t[ch] || ch).join("") : `${op}(${x})`;
}).replace(/[{}]/g, "");
/** Plain <sub>/<sup> in a page's HTML (π<sub>17</sub>(S<sup>10</sup>) on the group pages) with TeX's _ and ^ before them in
 *  hidden <u class="tx"> (style.css), as plainmath.mjs writes its formulas: extracted text reads π_{17}(S^{10}), not
 *  "π17(S10)" (SEO audit 2026-12-07). A script that already starts with such a mark is left alone. */
const scriptMark = (op, x) => ([...x.replace(/<[^>]*>/g, "").replace(/&[a-z#0-9]+;/g, "x")].length > 1
  ? `<u class="tx">${op}{</u>${x}<u class="tx">}</u>` : `<u class="tx">${op}</u>${x}`);
const markScripts = (html) => html.replace(/<(sub|sup)>(?!<u)([\s\S]*?)<\/\1>/g, (m, t, x) => `<${t}>${scriptMark(t === "sub" ? "_" : "^", x)}</${t}>`);
/** "Motivic, unstable" -> "motivic unstable", for running text in titles and descriptions. */
const atlasWords = (aid) => metaText(atlases[aid].label).replace(/, /g, " ").replace(/^\p{Lu}(?=\p{Ll})/u, (c) => c.toLowerCase());
const cap = (s) => s.charAt(0).toUpperCase() + s.slice(1);
const titleHtml = (it) => inline(it.title, `title of ${it.id}`);
const titlePlain = (it) => plainLabel(it.title);
const baseLabel = (id) => inline(bases[id]?.label ?? id, `base ${id}`);
const atlasPath = (aid) => `/${atlases[aid].path}/`;
const pageUrl = (aid, page) => (atlases[aid].paged && page ? `${atlasPath(aid)}s/${page}/` : atlasPath(aid));
const cellId = (t, s, a) => [...a.target_keys.map((k) => t[k]), "_", ...a.source_keys.map((k) => s[k])].join(".").replace("._.", "_");
const cellUrl = (aid, page, t, s) => `${pageUrl(aid, page)}#cell=${cellId(t, s, atlases[aid])}`;

// ---------- the console: LCARS-inspired button rows above every explorer (Konrad, 2026-12-04) ----------
// Classical unstable first: it is where readers start (the home page shows it).
const ATLAS_ORDER = ["classical_unstable", "classical_stable", "motivic_unstable", "motivic_stable", "eta_periodic", "c2_unstable", "c2_stable", "etale"]
  .filter((id) => atlases[id]);
for (const a of B.atlases) if (!ATLAS_ORDER.includes(a.id)) ATLAS_ORDER.push(a.id);
const ATLAS_BUTTON = { classical_unstable: ["Classical", "unstable"], classical_stable: ["Classical", "stable"],
  motivic_unstable: ["Motivic", "unstable"], motivic_stable: ["Motivic", "stable"], eta_periodic: ["Motivic", "η inverted"], c2_unstable: ["C₂", "unstable"],
  c2_stable: ["C₂", "stable"], etale: ["Étale", "ℓ-adic"] };
// An atlas's name with its sign (web/lib/signs.mjs); `id`: the item it stands in, for error messages.
const atlasTag = (aid, id = aid) => `<span class="tag">${sign(aid)}${inline(atlases[aid].label, id)}</span>`;
const BASE_BUTTON = { perfect_field: "perfect k", char0_field: "char 0", alg_closed: "alg. closed", C: "ℂ", R: "ℝ",
  number_field: "number field", F_q: "𝔽q", Spec_Z: "Spec ℤ", integral: "spaces", C2: "C₂-spaces", l_adic: "ℓ-complete" };
const levelOrder = (a) => (a.levels.includes("sections") ? ["sections", ...a.levels.filter((l) => l !== "sections")] : a.levels);
const levelButton = (a, l) => (l === "sheaf" ? "sheaves" : a.levels.length > 1 ? "sections" : "groups");
// The base an atlas opens on (atlas.yaml default_base, else its first): the motivic stable atlas opens over ℂ, where its
// data is (SEO audit 2026-12-07, second round: over a perfect field k it showed 24 of 792 values, ℂ and ℝ behind the
// base buttons). The buttons keep the order of the bases.
const defaultBase = (a) => a.default_base || a.bases[0];
function defaultPage(a) {
  const dt = a.default_target ? a.target_keys.map((k) => a.default_target[k]).join("-") : (a.pages[0]?.key ?? "");
  return a.pages.find((p) => p.key === dt) || a.pages[0];
}

function consoleBar(a) {
  const atl = board(ATLAS_ORDER, (id, at) => {
    const [fam, kind] = ATLAS_BUTTON[id] || [plainLabel(atlases[id].label), ""];
    return `<a class="lc" href="${atlasPath(id)}" data-atlas="${id}" style="${at}"${id === a.id ? ' aria-current="page"' : ""}>` +
      `${sign(id)}<span>${esc(fam)}</span><span>${esc(kind)}</span></a>`;
  }, V.maps.map((m) => ({ from: m.from, to: m.to, label: esc(plainLabel(m.label)) })));
  const one = (xs) => (xs.length === 1 ? " disabled" : "");
  const bs = a.bases.map((b) => `<button type="button" class="lc" data-base="${b}" aria-pressed="false"${one(a.bases)} title="${esc(plainLabel(bases[b].label))}"><span>${esc(BASE_BUTTON[b] || plainLabel(bases[b].label))}</span></button>`).join("");
  const ls = levelOrder(a).map((l) => `<button type="button" class="lc" data-level="${l}" aria-pressed="false"${one(a.levels)}><span>${levelButton(a, l)}</span></button>`).join("");
  // On a phone the console folds to one line (UX review 2026-12-04: the grid started 1,000 px down); it starts folded
  // (data-folded only acts on a phone, style.css), app.js opens it on a wider screen and on a click. The rows only
  // JavaScript can use are in the page from the start, so that nothing moves when app.js runs (SEO audit 2026-12-07:
  // CLS 0.64 on desktop); without JavaScript, assets/nojs.css hides them.
  return `<nav class="lcars" data-folded aria-label="Atlases, base and view">
<button type="button" class="lc-toggle" data-lc-toggle data-js aria-expanded="false"><span class="lc-cap">Atlas</span><span data-lc-summary></span><span aria-hidden="true">▾</span></button>
<div class="lc-row lc-atlases"><span class="lc-cap">Atlas</span>${atl}</div>
<div class="lc-row" data-js><span class="lc-cap">Base</span><div class="lc-btns" role="group" aria-label="Base">${bs}</div></div>
<div class="lc-row" data-js><span class="lc-cap" title="Coefficients">Coeff.</span><div class="lc-btns" role="group" aria-label="Coefficients">${coefButtons(a)}</div></div>
<div class="lc-row" data-js><span class="lc-cap">Show</span><div class="lc-btns" role="group" aria-label="Show">${ls}</div></div>
<div class="lc-foot"><p class="lc-legend"><a href="/conventions/#legend-of-the-grid">What the marks in the cells mean</a></p><p class="lc-status" id="lc-status" aria-live="polite"></p></div>
</nav>`;
}

// The coefficients toggle (SPEC §13.15; Konrad, 2026-12-04: "a toggle to rationalize, localize and complete the groups at
// primes"): ℤ · ℚ · ℤ₍ₚ₎ · ∧ₚ · [1/char], with the prime p chosen beside them. The integral view is the default.
// Each button says in words what it does (M10: "∧ₚ" alone was cryptic); the symbol stays on its first line.
const COEF_BUTTONS = [["Z", "ℤ", "integral", "integral groups"], ["Q", "ℚ", "rational", "rationalized: ⊗ ℚ"],
  ["loc", "ℤ₍ₚ₎", "local at p", "localized at p: ⊗ ℤ_(p)"], ["comp", "∧ₚ", "complete at p", "completed at p: ⊗ ℤ_p"],
  ["inv", "[1/char]", "char. inverted", "the characteristic of the base inverted"]];
function coefButtons(a) {
  const btns = COEF_BUTTONS.filter(([k]) => k !== "inv" || a.bases.some((b) => baseChar(b)))
    .map(([k, label, words, title]) => `<button type="button" class="lc" data-coef="${k}" aria-pressed="false" title="${esc(title)}"><span>${esc(label)}</span><span>${esc(words)}</span></button>`).join("");
  const opts = ATLAS_PRIMES.get(a.id).map((p) => `<option value="${p}">${p}</option>`).join("");
  return `${btns}<label class="lc-prime">p = <select data-prime aria-label="the prime p">${opts}</select></label>`;
}
/** The characteristic a base fixes, as the browser reads it: [1, null] characteristic 0, [p, null] a prime, [null, n] an
 *  unknown prime ≥ n, null where the base does not fix it. */
function fillBases(a) {
  const from = a.bases.find((b) => !bases[b].localization);
  if (!from) return {};
  return Object.fromEntries(a.bases.filter((b) => bases[b].localization?.kind === "completion")
    .map((b) => [b, [from, bases[b].localization.at]]));
}
function baseChar(b) {
  const c = bases[b]?.characteristic;
  if (c === undefined || c === null) return null;
  if (typeof c === "object") return [null, c.at_least];
  return [c === 0 ? 1 : c, null];
}
// The primes offered for ℤ₍ₚ₎ and ∧ₚ: 2, 3, 5, 7, every prime a localized value of the data is completed at, and every
// prime that divides a torsion group of the atlas ("those used in the data").
const primeOf = (q) => { let p = 2; while (q % p) p++; return p; };
const LOC_PRIMES = [...B.entries, ...B.tables, ...B.families, ...B.rules, ...V.bases].map((x) => x.localization)
  .filter((l) => l?.kind === "completion").map((l) => l.at);
const ATLAS_PRIMES = new Map(B.atlases.map((a) => {
  const ps = new Set([2, 3, 5, 7, ...LOC_PRIMES]);
  for (const pg of a.pages) for (const c of pg.cells) for (const lv of Object.values(c.view || {})) for (const v of Object.values(lv || {})) {
    for (const x of [v, ...(v?.others || [])]) for (const q of x?.fg?.[1] || []) ps.add(primeOf(q));
  }
  return [a.id, [...ps].sort((x, y) => x - y)];
}));

// What an atlas looks like in its default view: the console shows it while the pointer is on its button. One copy
// of every atlas on every explorer page, values typeset once and shared (PH), a few kB compressed.
// A localized value (SPEC §13.11): the short mark in the cell and the words for screen readers and the drawer.
const SUBDIGITS = "₀₁₂₃₄₅₆₇₈₉";
function locMark(loc) {
  if (!loc) return null;
  // completed at ℓ and η (SPEC §13.29): its own mark, never read as the ℓ-completion
  if (loc.kind === "completion" && loc.eta) {
    const p = String(loc.at);
    return { m: `∧${[...p].map((d) => SUBDIGITS[+d]).join("")},η`, k: "completion", at: loc.at, eta: true,
      w: `(${p},η)-complete value: a group of the sphere completed at ${p} and η, not the integral group and not in general the ${p}-complete one` };
  }
  if (loc.kind === "completion") {
    const p = String(loc.at);
    return { m: `∧${[...p].map((d) => SUBDIGITS[+d]).join("")}`, k: "completion", at: loc.at,
      w: `${p}-complete value: a group of the ${p}-completed sphere, not the integral group` };
  }
  if (loc.kind === "rationalization") return { m: "ℚ", k: "rationalization", w: "rationalized value (⊗ ℚ), not the integral group" };
  return { m: "[1/p]", k: "inversion", w: "value with the characteristic p of the base inverted, not the integral group" };
}
const PH = [];
const phIdx = new Map();
const ph = (latex) => {
  if (!phIdx.has(latex)) { phIdx.set(latex, PH.length); PH.push(tex(latex, false, "preview")); }
  return phIdx.get(latex);
};
function previewOf(a) {
  const pg = defaultPage(a);
  const st = parseState("", { bases: a.bases, defaultBase: defaultBase(a), levels: a.levels, modes: a.modes, techniques: [] });
  const cells = [];
  for (const c of pg.cells) {
    const [x, y] = c.xy[st.axes];
    const own = c.view[st.level]?.[st.base];
    const s = own || (st.level === "sections" ? c.view.sheaf?.[st.base] : null);
    if (s) {
      const lm = locMark(c.cands[s.c].localization);
      cells.push([x, y, ph(s.latex), s.status, c.cands[s.c].origin, own ? 0 : 1, ...(lm ? [lm.m] : [])]);
    }
    else if ((c.links || []).length) cells.push([x, y]);
  }
  const [xl, yl] = a.mode_labels[st.axes];
  return { label: plainLabel(a.label), sphere: a.paged ? ph(pg.sphere_tex) : null, range: (pg.ranges || a.ranges)[st.axes],
    xl, yl, base: BASE_BUTTON[st.base] || plainLabel(bases[st.base].label), level: levelButton(a, st.level), cells, bases: a.bases, defaultBase: defaultBase(a) };
}
// Cells with a value at some level and base, per page: the sphere selector's counts and the home cards (UX review
// 2026-12-04: "cells shown" counted every cell of the window, linked or empty).
const hasValue = (c) => Object.values(c.view || {}).some((lv) => Object.values(lv || {}).some(Boolean));
const PAGE_VALUES = new Map(B.atlases.flatMap((a) => a.pages.map((p) => [`${a.id}#${p.key}`, p.cells.filter(hasValue).length])));
const valuesIn = (a) => a.pages.reduce((n, p) => n + PAGE_VALUES.get(`${a.id}#${p.key}`), 0);
const plural = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
const previews = Object.fromEntries(ATLAS_ORDER.map((id) => [id, previewOf(atlases[id])]));
// Where a cell sits in its atlas's preview (default page, default axes): the console outlines the cell that
// corresponds to the selected one while the pointer is on that atlas's button.
const PREVIEW_XY = new Map();
for (const a of B.atlases) {
  const mode = Object.keys(a.modes)[0];
  for (const c of defaultPage(a).cells) PREVIEW_XY.set(`${a.id}#${cellId(c.target, c.source, a)}`, c.xy[mode]);
}
const PREVIEW_SRC = dataModule("preview", { html: PH, atlases: previews });
// The cells with a row on /open/ (open or conjectured over some base): their drawer links to it, #cell-<atlas>-<id>.
const OPEN_IDS = new Set(B.open_cells.map((c) => `${c.atlas}#${cellId(c.target, c.source, atlases[c.atlas])}`));
const openAnchor = (aid, id) => `cell-${aid}-${id}`;
// The open cells of one atlas have a page of their own (2026-12-07: all of them on /open/ passed the 2 MB a page may have).
const openPath = (aid) => `/open${atlasPath(aid)}`;

// Wild guesses (in a cell's drawer, and on /open/): for a cell without a known value, what another atlas says there, as if
// the map in between were an isomorphism; a conjecture from the literature wins; otherwise Z/2, the commonest answer.
const MAP_RANK = (id) => (id.startsWith("stab") ? 0 : /^(complex|underlying)/.test(id) ? 1 : /^(etale|completion|c2_)/.test(id) ? 2 : 3);
// A guess never contradicts what the cell itself knows (UX review 2026-12-07, old finding 8: π₂₆(S²) guessed (ℤ/2)²
// beside its proved 2-primary part ℤ/4): a proved p-completed or p-localized value of the cell over the base fixes the
// p-primary part of every guess. A value the parser below does not read (GW(k), extensions, ℤ_p) constrains nothing.
const primePowers = (n) => { const out = []; for (let p = 2; n > 1; p++) { let q = 1; while (n % p === 0) { q *= p; n /= p; } if (q > 1) out.push(q); } return out; };
/** [rank, torsion as prime powers] of a plain group in TeX (0, ℤ, ℤ^k, ℤ/n, (ℤ/n)^k and their ⊕), else null. */
function fgOfTex(latex) {
  const s = String(latex).replace(/\s+/g, "").replace(/\\left|\\right/g, "");
  if (!s) return null;
  let r = 0;
  const t = [];
  for (const part of s.split("\\oplus")) {
    let m;
    if (part === "0") continue;
    if ((m = /^\\mathbb\{Z\}(?:\^\{?(\d+)\}?)?$/.exec(part))) { r += Number(m[1] || 1); continue; }
    if ((m = /^\(?\\mathbb\{Z\}\/\{?(\d+)\}?\)?(?:\^\{?(\d+)\}?)?$/.exec(part)) && (!m[2] || part.startsWith("("))) {
      for (let k = 0; k < Number(m[2] || 1); k++) t.push(...primePowers(Number(m[1])));
      continue;
    }
    return null;
  }
  return [r, t];
}
const pPart = (fg, p) => [fg[0], fg[1].filter((q) => q % p === 0).sort((x, y) => x - y)];
const samePart = (a, b) => a[0] === b[0] && a[1].join() === b[1].join();
// atlas#cell -> [{p, fg, latex, bases}] of proved p-local values, from every page of every atlas
const KNOWN_PARTS = new Map();
for (const a of B.atlases) for (const pg of a.pages) for (const c of pg.cells) for (const x of c.cands || []) {
  const lz = x.localization;
  if (x.status !== "proved" || !lz || !["completion", "localization"].includes(lz.kind) || !lz.at || lz.eta) continue;
  const fg = fgOfTex(x.latex);
  if (!fg) continue;
  const k = `${a.id}#${cellId(c.target, c.source, a)}`;
  if (!KNOWN_PARTS.has(k)) KNOWN_PARTS.set(k, []);
  KNOWN_PARTS.get(k).push({ p: lz.at, fg: pPart(fg, lz.at), latex: x.latex, bases: x.bases || [] });
}
// The techniques the values of an atlas use (UX review 2026-12-07: the classical filter listed 𝔸¹ techniques)
const ATLAS_TECHS = new Map(B.atlases.map((a) => [a.id, new Set(a.pages.flatMap((pg) => pg.cells.flatMap((c) =>
  (c.cands || []).flatMap((x) => (x.techniques || []).map((t) => t.id)))))]));
function guessFor(c, base, aid) {
  const known = (KNOWN_PARTS.get(`${aid}#${cellId(c.target, c.source, atlases[aid])}`) || []).filter((k) => k.bases.includes(base));
  const fits = (latex) => { const fg = fgOfTex(latex); return !fg || known.every((k) => samePart(pPart(fg, k.p), k.fg)); };
  const rank = (l) => (l.value_status === "conjecture" ? 0 : 100) + (l.at_base === base || (l.bases || []).includes(base) ? 0 : 10) +
    MAP_RANK(l.map) + (l.dir === "out" ? 0 : 0.5);
  const ls = (c.links || []).filter((l) => l.value && l.value !== "?" && fits(l.value)).sort((x, y) => rank(x) - rank(y));
  if (!ls.length) {
    if (fits("\\mathbb{Z}/2")) return ["\\mathbb{Z}/2", "ℤ/2, the commonest answer"];
    // nothing fits: the known p-primary parts alone, as if the group had no other torsion
    const ps = [...new Set(known.map((k) => k.p))].sort((x, y) => x - y);
    const parts = ps.map((p) => known.find((k) => k.p === p).latex).filter((x) => x !== "0");
    return [parts.length ? parts.join("\\oplus ") : "0", `the known ${ps.join("- and ")}-primary part${ps.length > 1 ? "s" : ""}, as if there were nothing else`];
  }
  const l = ls[0];
  return [l.value, l.value_status === "conjecture" ? `conjectured in ${plainLabel(atlases[l.atlas].label)}`
    : `as if ${plainLabel(l.label).replace(/^\w/, (ch) => ch.toLowerCase())} were an isomorphism here`];
}

function kindOf(id) {
  if (entries[id]) return ["entry", entries[id]];
  if (families[id]) return ["family", families[id]];
  if (rules[id]) return ["rule", rules[id]];
  if (tables[id]) return ["table", tables[id]];
  if (mapRules[id]) return ["map_rule", mapRules[id]];
  return [null, null];
}
function itemUrl(id) {
  const [kind, it] = kindOf(id);
  if (!kind) return null;
  if (kind === "map_rule") return `/maps/#rule-${id}`;
  return `${atlasPath(it.atlas)}${KIND_PREFIX[kind]}/${id}/`;
}

function shortRef(r) {
  return `${r.authors.map((a) => a.split(" ").slice(-1)[0]).join("–")} ${r.year}`;
}
function refLinks(r) {
  const out = [];
  if (r.arxiv) out.push(`<a href="https://arxiv.org/abs/${esc(r.arxiv)}">arXiv:${esc(r.arxiv)}</a>`);
  if (r.doi) out.push(`<a href="https://doi.org/${esc(r.doi)}">doi:${esc(r.doi)}</a>`);
  if (r.url) out.push(`<a href="${esc(r.url)}">link</a>`);
  return out.join(" · ");
}
// Citations that only explain or confirm: a value's source line and an item's answer name the others first.
const SRC_SKIP = new Set(["exposition", "confirmation"]);
const ROLE_LABEL = { transcribed_from: "transcribed from", original: "original", exposition: "exposition", confirmation: "confirmation" };
/** What a citation is for, and whether it was read: "(original; second hand)". */
const citeRole = (c) => {
  const w = [c.role && ROLE_LABEL[c.role], c.second_hand && "second hand, not read"].filter(Boolean);
  return w.length ? ` <span class="legend">(${esc(w.join("; "))})</span>` : "";
};
function citeList(cits, where) {
  if (!cits || !cits.length) return "<p>No citation.</p>";
  return `<ol class="cites">${cits.map((c) => {
    const r = refs[c.ref];
    return `<li><a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(r))}</a>${c.locator ? `, ${esc(c.locator)}` : ""}${citeRole(c)}${c.note ? ` — ${inline(c.note, where)}` : ""}</li>`;
  }).join("")}</ol>`;
}
/** A cell's own sources on one line, for a table row and the drawer. */
const citeInline = (cits, where) => cits.map((c) => `<a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>` +
  `${c.locator ? `, ${esc(c.locator)}` : ""}${citeRole(c)}${c.note ? ` — ${inline(c.note, where)}` : ""}`).join("; ");
function techList(ts) {
  if (!ts || !ts.length) return "<p>None recorded.</p>";
  return `<ul>${ts.map((t) => `<li><a href="/techniques/${t.id}/">${esc(techniques[t.id].label)}</a> <span class="badge">${t.role}</span></li>`).join("")}</ul>`;
}
/** A link to a catalogued item, named by its title; the internal id stays in the tooltip (UX review 2026-12-04). */
/** An item's title without a link, for a <summary>: a link there navigates instead of opening the details (Konrad,
 *  2026-12-07, on /lean/#map-rules). */
function itemTitleText(id) {
  const [, it] = kindOf(id);
  return it ? inline(plainLabel(it.title), id) : `<code>${esc(id)}</code>`;
}
function itemLink(id) {
  const [, it] = kindOf(id);
  const n = NOTES_BY_ID[id];
  const pb = !it && !n && PROBLEMS_BY_ID[id];
  if (pb) return `<a href="${problemUrl(id)}" title="${esc(id)}">${inline(pb.title, id)}</a>`;
  // `conditional_on` may name a machine effort (SPEC §13.27): link its row on /lean/ or /tools/.
  const ef = !it && !n && (B.efforts || []).find((x) => x.id === id);
  if (ef) return `<a href="/${ef.kind === "tool" ? "tools" : "lean"}/#effort-${esc(id)}" title="${esc(id)}">${inline(ef.title, id)}</a>`;
  if (!it && !n) return `<code>${esc(id)}</code>`;
  return `<a href="${n && !it ? `/notes/#${esc(id)}` : itemUrl(id)}" title="${esc(id)}">${titleHtml(it || n)}</a>`;
}
// Rules that differ only in the completion prime share one clause, as in the drawer (grid-core.js mergePrimes): "isomorphism
// (after p-completion) by Complex realization is an isomorphism in the τ-local region over ℂ, for p = 2, 3, 5, 7".
function propsText(props) {
  if (!props || !props.length) return "nothing recorded about the map";
  const title = (by) => { const [, it] = kindOf(by); return it ? titlePlain(it) : by; };
  return mergePrimes(props.map((p) => [`${propLabel(p)}${afterParen(p)}`, p.by]), title).map((e) => (e.primes
    ? `${esc(e.what)} by ${esc(e.title)}, for p = ${e.primes.map(([p, by]) => `<a href="${itemUrl(by)}" title="${esc(`${title(by)} (${by})`)}">${p}</a>`).join(", ")}`
    : `${esc(e.what)} by ${itemLink(e.by)}`)).join("; ");
}

// ---------- contributions and expert votes (SPEC §14) ----------
// The buttons are filled in by app.js from /api/votes; without JavaScript only the link remains.
function contribUrl({ atlas, target, source, base, item }) {
  const q = new URLSearchParams();
  const idx = (o) => Object.entries(o).map(([k, x]) => `${k}=${x}`).join(",");
  if (atlas) q.set("atlas", atlas);
  if (target && Object.keys(target).length) q.set("target", idx(target));
  if (source && Object.keys(source).length) q.set("source", idx(source));
  if (base) q.set("base", base);
  if (item) q.set("item", item);
  return `/contribute/?${q.toString()}`;
}
const votes = (key) => (WRITE ? `<span class="votes" data-vote-key="${esc(key)}"></span>` : "");
const actions = (it, cell = true) => !WRITE ? "" : `<p class="actions"><a class="button" href="${esc(contribUrl({ atlas: it.atlas,
  target: cell ? it.target : null, source: cell ? it.source : null, base: it.base?.id, item: it.id }))}">Add information</a> ${votes(it.id)}</p>`;

// ---------- page frame ----------
const NAV = [["/", "Atlases"], ["/maps/", "Maps"], ["/open/", "Open problems"], ["/lean/", "Lean"], ["/tools/", "Tools"], ["/techniques/", "Techniques"],
  ["/tables/", "Tables"], ["/notes/", "Notes"], ["/dissent/", "Dissent"], ["/refs/", "References"], ["/conventions/", "Conventions"], ...(WRITE || REPO ? [["/contribute/", "Contribute"]] : []), ["/about/", "About"]];
const pages = new Map();
// What the checks and the sitemap need to know of each page.
const pageMeta = new Map();
// The two KaTeX fonts nearly every formula uses; preloaded where formulas are, so that the fallback font katex.min.css
// shows meanwhile (font-display: swap, rewritten when it is copied below) is seldom seen.
// Formulas written as plain HTML (plainmath.mjs) have the class "katex ktx"; ℤ and its kin are in KaTeX_AMS.
const KATEX_PRELOAD = (body) => (/class="katex[ "]/.test(body) ? ["KaTeX_Main-Regular", "KaTeX_Math-Italic", ...(body.includes("mathbb") ? ["KaTeX_AMS-Regular"] : [])] : [])
  .map((f) => `<link rel="preload" href="/assets/katex/fonts/${f}.woff2" as="font" type="font/woff2" crossorigin>\n`).join("");
const jsonLd = (data) => `<script type="application/ld+json">${JSON.stringify({ "@context": "https://schema.org", ...data }).replace(/</g, "\\u003c")}</script>\n`;
/** BreadcrumbList for a trail of [name, path] pairs; the last one is the page itself. */
const breadcrumbs = (trail) => ({ "@type": "BreadcrumbList", itemListElement: trail.map(([name, path], i) =>
  ({ "@type": "ListItem", position: i + 1, name: descText(name), ...(path ? { item: ORIGIN + path } : {}) })) });
/**
 * title: the page's own title; " · Atlas of Spheres" is appended unless fullTitle.
 * noindex: utility pages (forms, lists loaded by JavaScript) stay out of search and the sitemap; "follow" says so.
 * ld: schema.org data for this page (without @context).
 * sided: on a wide screen the subnavigation stands beside the page and stays in view.
 */
/**
 * The subnavigation of a long page (Konrad, 2026-12-06; SPEC §13.22): the console's look (nav.lcars) as rows of plain
 * links to the page's own sections, right below the main menu. Links only, so it works without JavaScript and with the
 * keyboard; the rows wrap on a phone. rows: [caption, [[anchor, label html, second line html?, atlas id?], …]].
 */
function subnav(label, rows) {
  return `<nav class="lcars subnav" aria-label="${esc(label)}">${rows.filter(([, ls]) => ls.length).map(([cap, ls]) =>
    `<div class="lc-row"><span class="lc-cap" aria-hidden="true">${esc(cap)}</span><ul class="lc-btns" aria-label="${esc(cap)}">${ls.map(([href, text, sub, aid]) =>
      `<li><a class="lc${aid ? " lc-atlas" : ""}" href="${href}">${aid ? sign(aid) : ""}<span>${text}</span>${sub ? `<span>${sub}</span>` : ""}</a></li>`).join("")}</ul></div>`).join("\n")}</nav>\n`;
}
/**
 * An item of a long list as one line that opens (Konrad, 2026-12-16; SPEC §13.31): its heading, with `tags` beside it, and
 * the rest on demand. The id sits on the hidden part: a link to it opens the line in every browser without JavaScript
 * (an id in the <summary> would not). title and tags hold no links: a link in a <summary> navigates instead of opening.
 */
const foldRow = ({ id, title, body, tags = "", h = "h3" }) => `<details class="row"><summary><${h}>${title}</${h}>${tags ? `<span class="tags">${tags}</span>` : ""}</summary>` +
  `<div class="in" id="${esc(id)}">${body}</div></details>`;
/** "Open all": for reading through, and for searching in the page where a browser does not look into closed lines (download.js). */
const foldAll = '<p class="fold-all" hidden><button type="button" data-fold-all aria-pressed="false">Open all</button></p>';
const atlasButton = (aid) => (ATLAS_BUTTON[aid] || [plainLabel(atlases[aid].label), ""]).map(esc);
// Preview images (og:image), drawn by web/og.mjs from a built site and committed: an atlas's pages get its
// grid's corner, a section its card, every other page the default card.
const OG_DIR = join(ROOT, "web/assets/og");
const OG = new Set(existsSync(OG_DIR) ? readdirSync(OG_DIR).filter((f) => f.endsWith(".png")).map((f) => f.slice(0, -4)) : []);
const OG_LOGO = "The logo of the Atlas of Spheres (a figure pushing a sphere up a staircase of books)";
function ogImage(path) {
  const seg = path.split("/")[1];
  const a = atlasesByPath[seg];
  if (a && OG.has(`atlas-${seg}`)) return [`atlas-${seg}`, `${plainLabel(a.label)}: a corner of the grid at low indices, as the Atlas of Spheres shows it`];
  if (OG.has(`section-${seg}`)) return [`section-${seg}`, `${OG_LOGO} and the heading of the section`];
  return OG.has("default") ? ["default", `${OG_LOGO} and its subtitle, “Homotopy groups of spheres”`] : null;
}
// Sections whose pages have subpages of their own (/techniques/<id>/, /votes/doubts/).
const SECTION_TITLES = { techniques: "Techniques", votes: "Expert votes" };
/** The breadcrumb trail of a page that brings none: the atlas or the section it belongs to, then the page. */
function defaultTrail(path, title) {
  const top = path.split("/")[1];
  const trail = [["Atlases", "/"]];
  if (atlasesByPath[top] && path !== `/${top}/`) trail.push([atlasHead(atlasesByPath[top].id), atlasCanon(atlasesByPath[top].id)]);
  else if (top && path !== `/${top}/` && SECTION_TITLES[top]) trail.push([SECTION_TITLES[top], `/${top}/`]);
  return [...trail, [plainLabel(title), null]];
}
function page(path, { title, fullTitle = false, description, body, narrow = false, script = false, canonical = path, noindex = false, ld = null, sub = "", sided = false, lastmod = VDATE }) {
  if (pages.has(path)) throw new Error(`duplicate page ${path}`);
  body = fitTables(markScripts(body), narrow ? 45 : 69); // style.css: main is 72rem wide, main.narrow 48rem, each with 1rem on both sides
  sub = markScripts(sub);
  body += sprite(sub + body);
  title = descText(title);
  description = descText(description);
  const first = "/" + path.split("/")[1] + "/";
  const cur = path === "/" || atlasesByPath[path.split("/")[1]] ? "/" : first;
  // the site's name only where the title leaves room for it (search results cut titles at about 60 characters)
  const fullT = fullTitle || title.length > 50 ? title : `${title} · ${SITE}`;
  // noindex "follow": a page that points on to the one to index (a superseded entry)
  const robots = STAGING ? "noindex, nofollow" : noindex === "follow" ? "noindex, follow" : noindex ? "noindex" : "";
  const og = ogImage(path);
  // the page's own JSON in the head too, so a program or agent that reads the HTML finds it without guessing
  const alt = path === "/404/" ? null : dataHref(path);
  // lastmod: the item's own newest date on an item page (SEO audit 2026-12-07), the build's date elsewhere
  pageMeta.set(path, { title: fullT, description, canonical, noindex, og: og?.[0], lastmod });
  pages.set(path, `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(fullT)}</title>
<meta name="description" content="${esc(description)}">
${path === "/" && BING ? `<meta name="msvalidate.01" content="${BING}">\n` : ""}${robots ? `<meta name="robots" content="${robots}">\n` : ""}${WRITE ? "" : '<meta name="spheres-write" content="off">\n'}${canonical ? `<link rel="canonical" href="${ORIGIN}${canonical}">\n` : ""}${alt ? `<link rel="alternate" type="application/json" href="${alt}" title="This page's raw data (JSON, CC BY 4.0)">\n` : ""}<meta property="og:site_name" content="${SITE}">
<meta property="og:type" content="website">
<meta property="og:title" content="${esc(title)}">
<meta property="og:description" content="${esc(description)}">
${canonical ? `<meta property="og:url" content="${ORIGIN}${canonical}">\n` : ""}${og ? `<meta property="og:image" content="${ORIGIN}/assets/og/${og[0]}.png">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="${esc(og[1])}">
<meta name="twitter:card" content="summary_large_image">\n` : ""}<link rel="icon" href="/assets/favicon.svg" type="image/svg+xml"><link rel="apple-touch-icon" href="/assets/apple-touch-icon.png">
${KATEX_PRELOAD(body)}<link rel="stylesheet" href="/assets/katex/katex.min.css">
<link rel="stylesheet" href="/assets/style.css">
${body.includes(" data-js") ? '<noscript><link rel="stylesheet" href="/assets/nojs.css"></noscript>\n' : ""}${jsonLd(ld || breadcrumbs(defaultTrail(path, title)))}</head>
<body>
<a class="skip" href="#main">Skip to content</a>
${STAGING ? '<p class="staging">Preview: content under review. Please do not cite yet.</p>\n' : ""}<header class="site">
<a class="brand" href="/"><img src="/assets/logo-mark.svg" alt="" width="30" height="30">${SITE}</a>
<nav aria-label="Main">${NAV.map(([h, t]) => `<a href="${h}"${h === cur ? ' aria-current="page"' : ""}>${t}</a>`).join("")}</nav>
</header>
<main id="main"${narrow ? ' class="narrow"' : sided ? ' class="sided"' : ""}>
${sub}${body}
${downloads(path, canonical)}</main>
<footer>
<a href="/news/">${RELEASE ? esc(RELEASE) : "Unreleased"}</a> · commit ${esc(VERSION)}${VDATE ? ` (${esc(VDATE)})` : ""} · data <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a> · code <a href="https://www.apache.org/licenses/LICENSE-2.0">Apache 2.0</a> ·
<a href="/data/">Data</a> · ${WRITE ? '<a href="/submissions/">Submissions</a> · <a href="/votes/doubts/">Expert votes</a> · ' : ""}<a href="/impressum/">Impressum</a> · <a href="/privacy/">Privacy</a>
</footer>
${script ? '<script type="module" src="/assets/app.js"></script>\n' : ""}<script type="module" src="/assets/download.js"></script>
</body>
</html>
`);
}
const atlasesByPath = Object.fromEntries(B.atlases.map((a) => [a.path, a]));
// "Download raw data [JSON]" and "Download PDF" on every page (Konrad, 2026-12-07). The JSON: the page's own file under
// /data/ (scripts/export_pages.py); an atlas's page and / its atlas's cells file; /data/ all cells; /lean/ its targets;
// text pages have none. The PDF: the print stylesheet, through the browser's print dialog (assets/download.js), so it
// is always the page as built; on paper a line names the page, release and commit.
function dataHref(path) {
  if (path === "/") return `/data/${atlases[ATLAS_ORDER[0]].path}-cells.json`;
  if (path === "/data/") return "/data/cells.json";
  if (path === "/lean/") return "/lean/targets.json";
  const a = atlasesByPath[path.split("/")[1]];
  if (a && path === `/${a.path}/`) return `/data/${a.path}-cells.json`;
  const rel = path.replace(/^\/|\/$/g, "") + ".json";
  return existsSync(join(DATA_DIR, rel)) ? `/data/${rel}` : null;
}
function downloads(path, canonical) {
  if (path === "/404/") return "";
  const href = dataHref(path);
  const name = `atlas-of-spheres-${href ? href.replace(/^\/(data\/)?|\.json$/g, "").replace(/\//g, "-") : ""}.json`;
  return `<p class="downloads">${href ? `<a class="dl" href="${href}" download="${name}" type="application/json">Download raw data [JSON]</a> ` : ""}` +
    `<button type="button" class="dl" data-print hidden title="Opens your browser's print dialog: choose “Save as PDF”">Download PDF</button></p>
<p class="print-only">${esc(SITE)}, ${ORIGIN}${canonical || path} · ${RELEASE ? `release ${esc(RELEASE)}` : "unreleased"}, commit ${esc(VERSION)}${VDATE ? ` (${esc(VDATE)})` : ""} · data CC BY 4.0</p>
`;
}

// ---------- citation box ----------
// How to cite the atlas, a page or a cell (web/assets/cite.js): author, title, URL and DOI from CITATION.cff (the bundle's
// `citation`), release and commit of this build. The access date is the build's commit date in the HTML; app.js puts in
// the reader's today wherever an element carries data-accessed.
const CIT = B.citation;
const citeArgs = (key, title, path) => ({ key, title, url: `${ORIGIN}${path}`, release: RELEASE, commit: VERSION, date: VDATE, accessed: VDATE });
/** Plain text and BibTeX of a citation, with copy buttons; `id` names the <pre>. */
function citeBlock(id, args, what) {
  return `<p class="cite-plain" id="${id}-txt" data-accessed="${esc(VDATE)}">${esc(citePlain(CIT, args))}</p>` +
    `<pre id="${id}" data-accessed="${esc(VDATE)}">${esc(citeMisc(CIT, args))}</pre>` +
    `<p><button type="button" data-copy="${id}" hidden>Copy BibTeX of ${what}</button> <button type="button" data-copy="${id}-txt" hidden>Copy as text</button></p>`;
}
function refBibtex(r) {
  const f = [];
  const add = (k, v) => { if (v) f.push(`  ${k.padEnd(13)}= {${v}},`); };
  add("author", r.authors.map(bibText).join(" and "));
  add("title", `{${bibText(r.title)}}`);
  if (r.type === "article") { add("journal", bibText(r.venue)); add("volume", r.volume); add("pages", r.pages ? r.pages.replace("–", "--") : ""); }
  if (r.type === "book") { add(r.venue && /notes|series/i.test(r.venue) ? "series" : "publisher", bibText(r.venue)); add("volume", r.volume); }
  add("year", String(r.year));
  add("doi", r.doi);
  if (r.arxiv) { add("eprint", r.arxiv); add("archiveprefix", "arXiv"); }
  if (r.url && !r.doi && !r.arxiv) add("url", r.url);
  return `@${{ article: "article", book: "book" }[r.type] || "misc"}{${r.id},\n${f.join("\n").replace(/,$/, "")}\n}`;
}
function citeBox(it) {
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const keys = [...new Set(cits.map((c) => c.ref))];
  const cmds = cits.map((c) => `\\cite${c.locator ? `[${c.locator}]` : ""}{${c.ref}}`).join("\n");
  const ms = cits.some((c) => /^ms\b/.test(c.locator || ""))
    ? `<p class="legend">“ms” locators are numbered as in Morel’s author manuscript; in the Springer edition its chapters 5–7 are chapters 6–8 (see <a href="/refs/#ref-Morel2012">References</a>).</p>` : "";
  return `<h2>How to cite</h2>
<p>The mathematics belongs to its authors: cite the sources, with the locator where the statement is.${keys.length ? "" : " This item has no source yet."}</p>
${ms}${keys.length ? `<pre id="cite-${it.id}">${esc(cmds)}</pre><pre id="srcbib-${it.id}">${esc(keys.map((k) => refBibtex(refs[k])).join("\n\n"))}</pre><p><button type="button" data-copy="srcbib-${it.id}" hidden>Copy BibTeX of the sources</button></p>` : ""}
<p>To point readers to this page of the atlas as well (release, commit and the day you read it):</p>
${citeBlock(`bib-${it.id}`, citeArgs(`spheres:${it.id}`, it.title, itemUrl(it.id)), "this page")}`;
}

// ---------- items (for counters and drawer templates) ----------
const allItems = {};
for (const [kind, coll] of [["entry", entries], ["family", families], ["rule", rules], ["table", tables]]) {
  for (const it of Object.values(coll)) {
    allItems[it.id] = { kind, title: titlePlain(it), url: itemUrl(it.id),
      tp: (it.techniques || []).filter((t) => t.role === "primary").map((t) => t.id),
      tc: (it.techniques || []).filter((t) => t.role !== "primary").map((t) => t.id) };
  }
}
for (const r of Object.values(mapRules)) allItems[r.id] = { kind: "map rule", title: titlePlain(r), url: itemUrl(r.id), tp: [], tc: [] };
// The drawer links a value to its item's Lean section (M10): ln is the number of Lean statements of the item.
// lu: the page with the statements where it is not the item's own (a table's Lean page), for the drawer's links to them.
for (const [id, it] of Object.entries(allItems)) { const n = (LEAN_BY.statements[id] || []).length; if (n) it.ln = n; if (leanProved(id)) it.lp = 1; if (LEAN_PAGE.has(id)) it.lu = leanPageUrl(id); }
// vb: the item's level was set by Claude (the drawer's Verification row says so)
for (const coll of [entries, families, rules, tables, mapRules]) for (const it of Object.values(coll)) if (byModel(it.verification)) allItems[it.id].vb = 1;

function itemTemplate(id) {
  const [kind, it] = kindOf(id);
  if (!it) return "";
  return `<template id="item-${id}"><h3>${titleHtml(it)} ${itemBadge(it)} ${verifBadge(it.verification)}${leanBadge(id)}</h3>` +
    `<div>${inline(it.statement, `${kind} ${id}`)}</div><h4>Citations</h4>${citeList(it.citations, id)}</template>`;
}

// ---------- notes (SPEC §13.9): numerology and interpretation, attached to cells ----------
const NOTES = B.notes || [];
const NOTES_BY_ID = byId(NOTES);
// The sections of /notes/ in this order, each with a line of introduction (Konrad, 2026-12-05).
const NOTE_KIND = {
  numerology: ["Numerology", "Where a number in the tables comes from."],
  interpretation: ["Interpretation", "What an element or a group is: manifolds, maps, structure."],
  beyond: ["Beyond the atlas", "What the literature knows about homotopy groups of spheres that the atlases do not yet show as cells: other completions, localizations and bases."],
};
const sameIdx = (a, b) => JSON.stringify(Object.entries(a || {}).sort()) === JSON.stringify(Object.entries(b || {}).sort());
const notesFor = (atlas, target, source) => NOTES.filter((n) => n.about.some((c) => c.atlas === atlas && sameIdx(c.source, source)
  && (!c.target || sameIdx(c.target, target)))).map((n) => n.id);
// When a note's subject was found: its `discovered` year if set, else the year of its oldest original source (role `original`, or no role), else of its
// oldest source at all. /notes/ lists each section in that order, old to new, like a textbook. The heading shows the year
// only when it is a real date of discovery (`discovered`, or an original source): an exposition's year is not one.
function noteYear(n, strict = false) {
  if (Number.isInteger(n.discovered)) return n.discovered;
  const years = (pick) => n.citations.filter(pick).map((c) => refs[c.ref]?.year).filter((y) => Number.isFinite(y) && y > 0);
  const own = years((c) => !c.role || c.role === "original");
  const all = own.length || strict ? own : years(() => true);
  return all.length ? Math.min(...all) : 9999;
}
function noteBody(n, h = "h3") {
  const y = noteYear(n, true);
  return `<${h} id="${esc(n.id)}">${inline(n.title, n.id)}${y < 9999 ? ` <span class="note-year">${y}</span>` : ""} ${verifBadge(n.verification)}</${h}>` +
    `<p>${inline(n.text, n.id)}</p>${citeList(n.citations, n.id)}`;
}
/** Markdown with $math$ split after its first sentence: a full stop outside math, followed by a space and a capital,
 *  a digit or math, and not ending a common abbreviation. [first, rest]; rest is "" for a one-sentence text. */
function splitFirstSentence(md) {
  const s = String(md);
  let math = false;
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "\\" ) { i++; continue; }
    if (s[i] === "$") { math = !math; continue; }
    if (math || s[i] !== "." || !/\s/.test(s[i + 1] || "")) continue;
    if (/(?:\b(?:e\.g|i\.e|cf|resp|Thm|Prop|Lem|Cor|Def|Rem|Ex|Sec|Ch|vol|p|pp|no|et al)|\b[A-Z])$/.test(s.slice(0, i))) continue;
    const rest = s.slice(i + 1).trimStart();
    if (rest && /^[A-Z0-9$(“"]/.test(rest)) return [s.slice(0, i + 1), rest];
  }
  return [s, ""];
}
// In the drawer a note shows its title and first sentence; the rest opens on demand (the same notes sit on several
// cells, k = 3, 7, 11, 15, 19: UX review 2026-12-04). The notes page shows them in full.
function noteTemplate(id) {
  const n = NOTES_BY_ID[id];
  const [first, rest] = splitFirstSentence(n.text);
  return `<template id="note-${id}" data-kind="${esc(n.kind)}"><details class="note"><summary><strong>${inline(n.title, n.id)}</strong> ` +
    `${verifBadge(n.verification)}<span class="note-first">${inline(first, n.id)}</span></summary>` +
    `${rest ? `<p>${inline(rest, n.id)}</p>` : ""}${citeList(n.citations, n.id)}` +
    `<p><a href="/notes/#${esc(id)}">All notes →</a></p></details></template>`;
}

// ---------- problems (SPEC §13.13): no cell of their own, a dated history; on /open/ and in the drawer ----------
const PROBLEMS = B.problems || [];
const PROBLEMS_BY_ID = byId(PROBLEMS);
const PROBLEM_LABEL = { open: "open", proved: "proved", refuted: "refuted", partly: "partly settled" };
const PROBLEM_CLASS = { open: "open_unknown", proved: "proved", refuted: "refuted", partly: "conditional" };
const problemBadge = (s) => `<span class="badge ${PROBLEM_CLASS[s]}">${PROBLEM_LABEL[s]}</span>`;
const problemUrl = (id) => `/open/#problem-${id}`;
// Only the cells an `about` names show the problem in their drawer; a whole atlas is named on /open/ alone.
const problemsFor = (atlas, target, source) => PROBLEMS.filter((p) => p.about.some((c) => c.atlas === atlas && c.source
  && sameIdx(c.source, source) && (!c.target || sameIdx(c.target, target)))).map((p) => p.id);
function historyList(p) {
  return `<ol class="history">${p.history.map((h) => `<li><strong>${esc(String(h.date))}</strong> ${inline(h.event, p.id)} — ` +
    `<a href="/refs/#ref-${esc(h.ref)}">${esc(shortRef(refs[h.ref]))}</a>, ${esc(h.locator)}` +
    `${h.second_hand ? ` <span class="legend">(as reported there; the original not read)</span>` : ""}` +
    `${h.note ? ` — ${inline(h.note, p.id)}` : ""}</li>`).join("")}</ol>`;
}
function aboutLinks(p) {
  return p.about.map((c) => {
    if (!c.source) return `<a href="${atlasPath(c.atlas)}">${atlasTag(c.atlas)}</a>`;
    const pgKey = atlases[c.atlas].paged ? atlases[c.atlas].pages.find((pg) => sameIdx(pg.target, c.target))?.key : null;
    return `<a href="${cellUrl(c.atlas, pgKey, c.target || {}, c.source)}">${esc(Object.entries(c.source).map(([k, x]) => `${k} = ${x}`).join(", "))}</a> ` +
      `<span class="legend">in ${atlasTag(c.atlas)}</span>`;
  }).join(", ");
}
function problemTemplate(id) {
  const p = PROBLEMS_BY_ID[id];
  const [first] = splitFirstSentence(p.statement);
  return `<template id="note-${id}" data-kind="problem"><details class="note"><summary><strong>${inline(p.title, p.id)}</strong> ` +
    `${problemBadge(p.status)} ${verifBadge(p.verification)}<span class="note-first">${inline(first, p.id)}</span></summary>` +
    `${historyList(p)}<p><a href="${problemUrl(id)}">All problems →</a></p></details></template>`;
}

// ---------- errata (SPEC §13.14): mistakes in the literature, attached to cells ----------
const ERRATA = B.errata || [];
const ERRATA_BY_ID = byId(ERRATA);
const ERRATUM_KIND = { disagreement: "Disagreements", unclear: "Didn't understand", error: "Errors", misprint: "Misprints", citation: "Wrong citations" };
const ERRATUM_WORD = { disagreement: "disagreement", unclear: "didn't understand", error: "error", misprint: "misprint", citation: "wrong citation" };
const errataFor = (atlas, target, source) => ERRATA.filter((e) => (e.about || []).some((c) => c.atlas === atlas && sameIdx(c.source, source)
  && (!c.target || sameIdx(c.target, target)))).map((e) => e.id);
const errStateBadge = (e) => `<span class="badge e-${esc(e.resolution.state)}">${esc(e.resolution.state)}</span>`;
// In the drawer: one line per erratum about the cell, linked to the errata page (like the notes, shorter).
function erratumTemplate(id) {
  const e = ERRATA_BY_ID[id];
  return `<template id="erratum-${id}"><p class="erratum-line"><a href="/dissent/#${esc(id)}">${inline(e.title, e.id)}</a> ` +
    `<span class="badge">${esc(ERRATUM_WORD[e.kind])}</span> ${errStateBadge(e)} ${verifBadge(e.verification)}</p></template>`;
}
/** The cell's group as the explorer names it (from the bundle's pages), if the cell is shown. */
function groupTexOf(a, c) {
  for (const pg of a.pages) {
    const cell = pg.cells.find((x) => sameIdx(x.source, c.source) && sameIdx(x.target, c.target));
    if (cell) return cell.group_tex;
  }
  return null;
}
/** Where an erratum is: a link to each cell it is about. */
function errataAboutLinks(about, where) {
  return about.map((c) => {
    const a = atlases[c.atlas];
    const pgKey = a.paged ? a.pages.find((p) => sameIdx(p.target, c.target))?.key : null;
    const g = c.target || !a.target_keys.length ? groupTexOf(a, c) : null;
    const label = g ? tex(g, false, where) : esc(Object.entries(c.source).map(([k, x]) => `${k} = ${x}`).join(", "));
    return `<a href="${cellUrl(c.atlas, pgKey, c.target || {}, c.source)}">${label}</a> <span class="legend">in ${esc(plainLabel(a.label))}</span>`;
  }).join("; ");
}
function srcList(xs, where, says = true) {
  return `<ul class="cites">${xs.map((s) => `<li><a href="/refs/#ref-${esc(s.ref)}">${esc(shortRef(refs[s.ref]))}</a>, ${esc(s.locator)}` +
    `${says && s.says ? `: ${inline(s.says, where)}` : ""}</li>`).join("")}</ul>`;
}
function erratumBody(e) {
  const r = e.resolution;
  return `<p><span class="badge">${esc(ERRATUM_WORD[e.kind])}</span> ${errStateBadge(e)} ${verifBadge(e.verification)}</p>` +
    `<p>${inline(e.statement, e.id)}</p><h5>What the sources say</h5>${srcList(e.sources, e.id)}` +
    `<h5>${r.state === "resolved" ? "Resolved" : "Open"}</h5><p>${inline(r.text, e.id)}</p>${r.by?.length ? `<p>Settled by:</p>${srcList(r.by, e.id, false)}` : ""}` +
    `<h5>What the atlas enters</h5><p>${inline(e.atlas_choice, e.id)}</p>` +
    `${e.about?.length ? `<p class="legend">About: ${errataAboutLinks(e.about, e.id)}</p>` : ""}` +
    `<p class="legend">Recorded ${esc(e.added)}.${e.verification.note ? ` Verification: ${inline(e.verification.note, e.id)}` : ""}</p>`;
}

/** What the maps say about a cell: one line per map, atlas, base and what is recorded about the map, naming every cell
 *  it reaches there; cells with the same value share it ("π₆₂(S¹), π₆₅(S⁴), … = 0"). SEO audit 2026-12-07: one line per
 *  cell, each repeating four rules for p = 2, 3, 5, 7, made 55 % of the text of π₆₁ˢ's page. A localized value carries
 *  its mark, as in the drawer ("⊗ℚ 0", "∧₃ ℤ/3"). As in the drawer, the links about whose map nothing is recorded wait
 *  behind a fold. */
function linksHtml(links, where) {
  if (!links || !links.length) return "<p>No link to another atlas carries a value or a recorded property yet.</p>";
  // On /open/ the values are plain Unicode text (ℤ/32⊕ℤ/4⊕…): 1,300 such lines in KaTeX's markup were half of the
  // page and took it over the 2 MB a page may have (2026-12-07, after the first-stem families).
  const fm = where === "open" ? (s) => `<span class="plain-math">${esc(plainLabel(s))}</span>` : (s) => tex(s, false, where);
  const groups = new Map();
  for (const l of links) {
    const k = JSON.stringify([l.dir, l.label, l.atlas, l.at_base || null, (l.props || []).map((p) => [p.by, propLabel(p), afterText(p)])]);
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(l);
  }
  const line = (ls) => {
    const l = ls[0];
    const arrow = l.dir === "out" ? "→" : "←";
    const base = l.at_base ? ` (over ${baseLabel(l.at_base)})` : "";
    const byVal = new Map();
    for (const x of ls) {
      const v = JSON.stringify([x.value || "", locMark(x.value_localization)?.m || ""]);
      if (!byVal.has(v)) byVal.set(v, []);
      byVal.get(v).push(x);
    }
    const valueOf = (x) => {
      // the mark, unless the value says it already (K^{(1)}_{63}⊗ℚ)
      const lm = /\\otimes\s*\\mathbb\{Q\}/.test(x.value) ? null : locMark(x.value_localization);
      return ` = ${lm ? `<span class="legend" title="${esc(lm.w)}">${lm.k === "rationalization" ? "⊗ℚ" : esc(lm.m)}</span> ` : ""}${fm(x.value)}`;
    };
    const cells = [...byVal.values()].map((xs) => xs.map((x) => `<a href="${cellUrl(x.atlas, x.page, x.target, x.source)}">${esc(plainLabel(x.group_tex))}</a>`).join(", ") +
      (xs[0].value ? valueOf(xs[0]) : "")).join("; ");
    return `<li>${arrow} <strong>${esc(plainLabel(l.label))}</strong>${base}, <span class="legend">in ${atlasTag(l.atlas)}</span>: ${cells}` +
      `${l.props?.length ? ` <span class="legend">— ${propsText(l.props)}</span>` : ""}</li>`;
  };
  const gs = [...groups.values()];
  const known = gs.filter((ls) => ls[0].props?.length), bare = gs.filter((ls) => !ls[0].props?.length);
  const nBare = bare.reduce((n, ls) => n + ls.length, 0);
  return `${known.length ? `<ul class="links">${known.map(line).join("")}</ul>` : ""}` +
    (bare.length ? `<details class="more"><summary>${known.length ? "And " : ""}${plural(nBare, "link")} about whose map nothing is recorded</summary><ul class="links">${bare.map(line).join("")}</ul></details>` : "");
}

// ---------- explorer ----------
// A cell's indices the same way in every atlas (UX review 2026-12-04): first those of the group and the sphere, in the
// atlas's own order (coords: also the start of every cell's aria-label), then the derived ones the grid's axes use
// (cx), without the layout-only "row" of the stable atlases.
/** Another value of a cell for the grid data: formula index, status, verification, origin, item, how derived, localization. */
// The localization's note as HTML (it may hold TeX: "the groups tensored with $\mathbb{Q}$", UX review 2026-12-06).
const locNote = (loc, where) => (loc.note ? inline(loc.note, where) : null);
// What the bundle adds to a shown value (build_browser_data.finish, UX review 2026-12-06): the value as the source
// prints it where the site shows it tidied (hp), the cell symbols read from other atlases ([symbol, value, item]: rd),
// and the hypotheses on the base the item needs and the base shown lacks (rq).
const shownExtras = (o, h) => ({
  ...(o.printed ? { hp: h(o.printed, "as printed") } : {}),
  ...(o.read ? { rd: o.read.map(([sym, val, by]) => [h(sym, "read from"), h(val, "read from"), by]) } : {}),
  ...(o.requires ? { rq: o.requires } : {}),
  // the grid cell's form of a long value by prime, its invariant factors (Konrad, 2026-12-07; app.js cellHtml)
  ...(o.cell_latex ? { ch: h(o.cell_latex, "cell form"), cpl: o.cell_plain } : {}) });
// The base hypotheses an item can require (`requires`), as [HTML, plain text], for the drawer and the grid's mark.
const REQ = Object.fromEntries(V.requirements.map((r) => [r.id, [inline(r.label, r.id), plainLabel(r.label)]]));
// Proved in Lean, per value (UX review 2026-12-07: π₁(S¹), π₃(S²) were proved, but the drawer looked only at the
// item, and the Toda table as a whole is not): the cell's own statement of a table, by the audit; otherwise the item,
// when every statement of it is proved and the value is the item's own, not carried along an isomorphism or a map
// from a source that may not be. lq: the statement's anchor on the item page (leanAnchor).
const STMT_AT = new Map(LN.statements.filter((s) => s.cell && atlases[s.atlas])
  .map((s) => [`${s.item}|${cellId(s.cell.target || {}, s.cell.source || {}, atlases[s.atlas])}`, s]));
function leanOf(a, c, cand) {
  const s = STMT_AT.get(`${cand.origin_id}|${cellId(c.target || {}, c.source || {}, a)}`);
  if (s) return s.audit === "proved" ? { lq: leanAnchor(s.key) } : {};
  const own = !cand.via && !["transport", "rule_iso", "rule_sum"].includes(cand.origin);
  return own && leanProved(cand.origin_id) ? { lq: leanAnchor(LEAN_BY.statements[cand.origin_id][0].key) } : {};
}
// A sheaf on a base with no recorded evaluation is "W(perfect_field)" in the bundle (model.py sections_value, origin
// "formal"); the grid's aria-label and the static table name the base by its label, "W(perfect field k)" (UX review
// 2026-12-07).
const shownPlain = (o) => (o.derived !== "formal" ? o.plain
  : o.plain.replace(/\(([A-Za-z0-9_]+)\)$/, (m, id) => (bases[id] ? `(${plainLabel(bases[id].label)})` : m)));
function otherVariant(cand, o, h, lean = {}) {
  return { h: h(o.latex), pl: shownPlain(o), st: o.status, vf: o.verification, o: cand.origin, i: cand.origin_id, ...lean,
    ...(cand.via ? { via: cand.via } : {}), ...(o.derived ? { d: o.derived } : {}), ...(o.fg ? { fg: o.fg } : {}),
    ...(cand.localization ? { lz: locMark(cand.localization), lzn: locNote(cand.localization, cand.origin_id) } : {}),
    ...shownExtras(o, h),
    // an open value's bounds, so that the drawer lists "contains ℤ/65520" rather than "?" (the image of J, stem 23)
    ...(cand.bounds && (cand.bounds.contains?.length || cand.bounds.surjects_onto?.length)
      ? { bd: [(cand.bounds.contains || []).map((x) => h(x)), (cand.bounds.surjects_onto || []).map((x) => h(x)), null] } : {}),
    // a bound that only says `nonzero` (Ivanov–Mikhailov–Wu on π₃(S²)): "≠ 0", not "?" beside the proved ℤ (UX review 2026-12-06)
    ...(cand.bounds?.nonzero ? { nz: 1 } : {}) };
}
function coordsOf(a, c) {
  const own = [...a.source_keys, ...a.target_keys];      // as in π_i(S^n): the group, then the sphere
  const fmt = (ks) => ks.filter((k) => k in c.coords).map((k) => `${k} = ${c.coords[k]}`).join(", ");
  const rest = Object.keys(c.coords).filter((k) => !own.includes(k) && k !== "row").sort();
  return { coords: fmt(own), ...(rest.length ? { cx: fmt(rest) } : {}) };
}
// ---------- Source / Reliability / Completeness (UX review 2026-12-06; LMFDB shows these three per section) ----------
// All from the data: the tables and works behind the values on the page, the verification levels of the atlas's items
// and who set them, and how many cells of the range shown have a value, per base and level (app.js shows the one the
// grid shows).
const ATLAS_ITEMS = (aid) => [...B.entries, ...B.families, ...B.rules, ...B.tables].filter((it) => it.atlas === aid);
/** "value", "partial" (a value with an unknown part, π^s_n.?), "open" ("?") or null for nothing catalogued. */
const cellKind = (v) => (!v ? null : v.pl.trim() === "?" ? "open" : v.pl.includes("?") ? "partial" : "value");
// Counted as the ℤ view shows the cell (cellShows, as app.js draws it): an integral value, only a p-primary or other
// localized one (the muted "∧₂" cells), only a rationalized one (shown in the ℚ view only), the p-completion the atlas
// computes on a completed base, or nothing. UX review 2026-12-07: the box counted the first three alike as "with a
// value", 1363 on /classical-unstable/ where 185 had only a p-primary part and 257 only a rationalized one.
function completeness(cells, mode, ranges, level, base, fill) {
  const { xs, ys, at } = layout(cells, mode, ranges);
  const n = { value: 0, zero: 0, partial: 0, open: 0, local: 0, rational: 0, computed: 0, none: 0, all: xs.length * ys.length };
  for (const x of xs) for (const y of ys) {
    const c = at.get(x + "," + y);
    if (!c) { n.none++; continue; }
    const { full, v, filled } = cellShows(c, { level, base, coef: "Z", p: 2 }, fill);
    if (filled) n.computed++;
    else if (v && v.lz) n.local++;
    else if (v) {
      const k = cellKind(v);
      n[k]++;
      if (k === "value" && v.o === "rule_vanishing") n.zero++;
    } else if (full) n.rational++;
    else n.none++;
  }
  return n;
}
const completeText = (n) => [`${plural(n.value, "cell")} with an integral value${n.zero ? ` (${n.zero} of them zero by a vanishing range)` : ""}`,
  n.partial && `${n.partial} with an integral value that has an unknown part`,
  n.local && `${n.local} with only a p-primary or other localized value (muted, with its mark)`,
  n.rational && `${n.rational} with only a rationalized value (the ℚ view shows it)`,
  n.computed && `${n.computed} with a p-completion the atlas computes from the integral value`,
  `${n.open} open`, `${n.none} with nothing catalogued`].filter(Boolean).join(", ");
const minus = (x) => String(x).replace("-", "−");
function dataBox(a, pg, cells, here, st) {
  // Source: the atlas's tables on this page and what they cover (outside it an empty cell means "not entered", not
  // "unknown"; UX review 2026-12-04), the works the results used here cite, the values carried over by the maps
  const onPage = (tc) => !a.paged || sameIdx(tc.target, pg.target);
  const tbls = B.tables.filter((t) => t.atlas === a.id && t.cells.some(onPage));
  const span = (t) => {
    const cs = t.cells.filter(onPage);
    const ks = [...a.target_keys, ...a.source_keys].filter((k) => !a.paged || !a.target_keys.includes(k));
    return ks.map((k) => {
      const xs = cs.map((tc) => (tc.source?.[k] ?? tc.target?.[k])).filter((x) => x !== undefined);
      return xs.length ? `${minus(Math.min(...xs))} ≤ ${k} ≤ ${minus(Math.max(...xs))}` : null;
    }).filter(Boolean).join(", ");
  };
  const works = new Map();
  for (const id of here) {
    const [, it] = kindOf(id);
    for (const c of [...(it?.citations || []), ...(it?.cells || []).flatMap((x) => x.citations || [])]) if (refs[c.ref]) works.set(c.ref, refs[c.ref]);
  }
  const ws = [...works.values()].sort((x, y) => x.year - y.year || shortRef(x).localeCompare(shortRef(y)));
  const SHOW = 8;
  const carried = cells.some((c) => Object.values(c.v).some((v) => v.o === "transport"));
  const source = `${tbls.length ? `${plural(tbls.length, "source table")}: ${tbls.map((t) => `<a href="${itemUrl(t.id)}">${titleHtml(t)}</a> (${esc(span(t))})`).join("; ")}` +
    `; outside these ranges an empty cell means not entered yet, not unknown (<a href="/tables/#tables-${a.id}">all tables of this atlas</a>).` : `No source table of this atlas on this page (<a href="/tables/">Source tables</a>).`}` +
    ` The ${plural(here.length, "result")} used here cite ${plural(ws.length, "work")}${ws.length ? `: ${ws.slice(0, SHOW).map((r) => `<a href="/refs/#ref-${esc(r.id)}">${esc(shortRef(r))}</a>`).join(", ")}` +
      `${ws.length > SHOW ? ` and ${ws.length - SHOW} more` : ""}` : ""}; each cell's drawer names its own, with theorem and page (<a href="/refs/">References</a>).` +
    `${carried ? " Values marked ↔ are carried over from another atlas along a <a href=\"/maps/\">map</a>, or from another base by a base rule." : ""}`;
  // Reliability: the verification levels of the atlas's items, and who set them
  const its = ATLAS_ITEMS(a.id);
  const lv = (l) => its.filter((it) => it.verification.level === l);
  const checked = lv("citation_checked"), inLean = its.filter((it) => leanProved(it.id)).length, byClaude = checked.filter((it) => byModel(it.verification)).length;
  const reliability = its.length
    ? `Of the ${plural(its.length, "result")} of this atlas (entries, parameterized results, rules, tables), ${checked.length} ${checked.length === 1 ? "is" : "are"} citation checked` +
      `${checked.length ? ` (${byClaude === checked.length ? (checked.length === 1 ? "by Claude" : "all by Claude") : `${byClaude} by Claude, ${checked.length - byClaude} by a person`}, reading the cited statement at its locator)` : ""}, ` +
      `${lv("unverified").length || "none"} unverified; ${inLean ? `${inLean} proved in Lean` : "none proved in Lean yet"}. ` +
      `<a href="/about/#how-the-content-is-made-and-checked">How the checks are made</a>.`
    : "Nothing is catalogued in this atlas yet: no result to check.";
  // Completeness: per level and base over the range the grid shows first; app.js shows the one of the current view
  const r = (pg.ranges || a.ranges)[st.axes];
  const [xl, yl] = a.mode_labels[st.axes];
  const range = `${xl} ${minus(r.x[0])}…${minus(r.x[1])}${yl ? `, ${yl} ${minus(r.y[0])}…${minus(r.y[1])}` : ""}`;
  const spans = a.levels.flatMap((level) => a.bases.map((b) => {
    const n = completeness(cells, st.axes, pg.ranges || a.ranges, level, b, fillBases(a));
    const show = level === st.level && b === st.base;
    return `<span data-view="${level}|${b}"${show ? "" : " hidden"}>Over ${esc(plainLabel(bases[b].label))}${a.levels.length > 1 ? ` (${level === "sheaf" ? "sheaves" : "sections"})` : ""}, ` +
      `of the ${n.all} cells in the range shown (${esc(range)}): ${completeText(n)}.</span>`;
  })).join("");
  return `<section class="databox" aria-labelledby="databox-${a.id}"><h2 id="databox-${a.id}">About these values</h2><dl class="facts">` +
    `<dt>Source</dt><dd>${source}</dd><dt>Reliability</dt><dd>${reliability}</dd><dt>Completeness</dt><dd data-complete>${spans}</dd></dl></section>`;
}

const fmtN = (n) => n.toLocaleString("en");
/** The sentence above a grid that answers what a reader came for (SEO audit 2026-12-07, "answer before controls"): which
 *  groups the table gives, over which range, and how many of them have a value, from the same count as "About these
 *  values" (completeness). Plain words; the atlas's description before it names the groups in its notation. */
function answerLine(a, pg, cells, st) {
  const r = (pg.ranges || a.ranges)[st.axes];
  const [xl, yl] = a.mode_labels[st.axes];
  const n = completeness(cells, st.axes, pg.ranges || a.ranges, st.level, st.base, fillBases(a));
  const span = (l, [lo, hi]) => `${l.replace(/ = .*$/, "")} from ${minus(lo)} to ${minus(hi)}`;
  const over = a.levels.length > 1
    ? ` over ${plainLabel(bases[st.base].label)}${a.levels.length > 1 ? ` (${st.level === "sheaf" ? "sheaves" : "groups of sections"})` : ""}` : "";
  const where = `${span(xl, r.x)}${yl ? ` and ${span(yl, r.y)}` : ""}${over}`;
  const v = n.value + n.partial;
  if (!v && !n.local) return `The table below covers ${where}; no group there has a value yet.`;
  return `The table below covers ${where}: ${fmtN(v)} ${v === 1 ? "group has" : "groups have"} a value, each with its source theorem` +
    `${n.local ? `; ${fmtN(n.local)} more only a p-primary or other localized part` : ""}${n.open ? `; ${fmtN(n.open)} ${n.open === 1 ? "is" : "are"} open` : ""}.`;
}

/** What a paged atlas holds, on its landing page before the sphere picker (SEO audit 2026-12-07, second round). */
function atlasIntro(a) {
  const v = valuesIn(a), n = B.counts.per_atlas[a.id] || 0;
  return v ? `The atlas holds ${fmtN(v)} ${atlasWords(a.id)} homotopy groups with a value on ${a.pages.length} spheres, from ${plural(n, "result")}, each with its status and its source down to the theorem; the grid below shows one sphere at a time.`
    : `Nothing is catalogued in this atlas yet; the grid shows, for each of its ${a.pages.length} spheres, what the maps from the other atlases say.`;
}
/** What the drawer's "Cite this cell" needs (app.js): the atlas's citation, this build, the page's canonical address, and
 *  the atlas and its bases in words (plain) and in TeX (BibTeX). */
const citeData = (a, pg) => JSON.stringify({ cite: CIT, origin: ORIGIN, path: pageUrl(a.id, pg.key), release: RELEASE, commit: VERSION, date: VDATE,
  atlas: atlasWords(a.id), atlasTex: atlases[a.id].label.replace(/, /g, " ").replace(/^\p{Lu}(?=\p{Ll})/u, (c) => c.toLowerCase()), bases: Object.fromEntries(a.bases.map((b) => [b, bases[b].label])) }).replace(/</g, "\\u003c");

function explorerBody(a, pg, isIndex, home = false, afterGrid = "") {
  const htmlIdx = new Map();
  const H = [];
  const h = (latex, where) => {
    if (!htmlIdx.has(latex)) { htmlIdx.set(latex, H.length); H.push(tex(latex, false, where)); }
    return htmlIdx.get(latex);
  };
  const used = new Set();
  const W = [];
  const whyIdx = new Map();
  const usedNotes = new Set();
  const usedErrata = new Set();
  const cells = pg.cells.map((c) => {
    const v = {};
    for (const level of a.levels) {
      for (const [base, s] of Object.entries(c.view[level] || {})) {
        if (!s) continue;
        const cand = c.cands[s.c];
        used.add(cand.origin_id);
        if (cand.via && allItems[cand.via]) used.add(cand.via);
        // the cyclic bounds of the open values here, one prime each, as one group (audit B2): ℤ/1365 = ℤ/3 ⊕ … ⊕ ℤ/13
        const cb = combinedBound(c, base, level);
        for (const id of cb?.by || []) if (allItems[id]) used.add(id);
        v[`${level}|${base}`] = { h: h(s.latex, `cell of ${a.id}`), pl: shownPlain(s), st: s.status, vf: s.verification, o: cand.origin,
          i: cand.origin_id, via: cand.via, d: s.derived, note: cand.note, ...leanOf(a, c, cand),
          ...(cand.citations ? { ct: citeInline(cand.citations, cand.origin_id) } : {}),
          ...(cand.localization ? { lz: locMark(cand.localization), lzn: locNote(cand.localization, cand.origin_id) } : {}),
          ...shownExtras(s, h),
          // the value as an explicit finitely generated group, for the coefficients view (SPEC §13.15)
          ...(s.fg ? { fg: s.fg } : {}),
          // what is known of an open value (SPEC §2.3.1): [contains, surjects onto] as formula indices, the note as HTML,
          // and 1 for `nonzero`
          ...(cand.bounds ? (({ contains, surjects_onto, note, nonzero }) => ({ bd: [(contains || []).map((x) => h(x, `bounds of ${cand.origin_id}`)),
            (surjects_onto || []).map((x) => h(x, `bounds of ${cand.origin_id}`)),
            note ? inline(note, cand.origin_id) : null, nonzero ? 1 : 0] }))(absorbed(cand.bounds, cb)) : {}),
          // [ℤ/N, its summands by prime, the items whose bounds it combines]; the bounds one by one stay under "All values here"
          ...(cb ? { cb: [h(cb.latex, "combined bound"), h(cb.parts, "combined bound"), cb.by] } : {}),
          tp: cand.techniques.filter((t) => t.role === "primary").map((t) => t.id),
          tc: cand.techniques.filter((t) => t.role !== "primary").map((t) => t.id),
          // every other value known on this cell and base, best first (SPEC §13.11: no value is dropped)
          ...(s.others ? { al: s.others.map((o) => otherVariant(c.cands[o.c], o, (x) => h(x, `cell of ${a.id}`), leanOf(a, c, c.cands[o.c]))) } : {}) };
      }
    }
    const links = (c.links || []).map((l) => {
      // Open the other atlas over the base the link is evaluated at (a map into this atlas: a base of the other one;
      // a map out of it that keeps the base, stabilization: the same base), or over the only base the map is defined
      // over (real realization: ℝ). Its default base needs no query. app.js linkUrl may put the base shown here instead.
      const lb = l.at_base || ((l.bases || []).length === 1 ? l.bases[0] : null);
      const tb = lb && atlases[l.atlas].bases.includes(lb) && lb !== defaultBase(atlases[l.atlas]) ? lb : null;
      const tid = cellId(l.target, l.source, atlases[l.atlas]);
      return { dir: l.dir, label: plainLabel(l.label), atlas: plainLabel(atlases[l.atlas].label),
      url: `${pageUrl(l.atlas, l.page)}${tb ? `?base=${tb}` : ""}#cell=${tid}`, g: h(l.group_tex, "link"), val: l.value ? h(l.value, "link value") : null,
      // a localized value says so before it ("⊗ℚ: …"), so that it is not read as the group (UX review 2026-12-06)
      ...(l.value && l.value_localization ? { vl: locMark(l.value_localization) } : {}),
      base: l.at_base ? plainLabel(bases[l.at_base].label) : null,
      // for the corresponding cell when the reader switches atlas (app.js correspond): target atlas, map rank,
      // the base of this atlas the map starts from, and the place in the target's preview
      to: l.atlas, r: MAP_RANK(l.map), ab: l.dir === "out" ? l.at_base || null : null, ...(l.dir === "out" && l.bases ? { abs: l.bases } : {}),
      pv: PREVIEW_XY.get(`${l.atlas}#${tid}`) || null,
      // [what is known, by which item]: app.js names the item by its title (D.items), the id only in the tooltip
      props: (l.props || []).map((p) => [`${propLabel(p)}${afterParen(p)}`, p.by]) };
    });
    for (const l of c.links || []) for (const p of l.props || []) if (allItems[p.by]) used.add(p.by);
    const g = {};
    for (const level of a.levels) {
      for (const base of a.bases) {
        const have = v[`${level}|${base}`] || (level === "sections" ? v[`sheaf|${base}`] : null);
        if (have && have.st !== "open_unknown") continue;
        const [latex, why] = guessFor(c, base, a.id);
        if (!whyIdx.has(why)) { whyIdx.set(why, W.length); W.push(why); }
        g[`${level}|${base}`] = [h(latex, "wild guess"), whyIdx.get(why)];
      }
    }
    const n = [...notesFor(a.id, c.target, c.source), ...problemsFor(a.id, c.target, c.source)];
    n.forEach((id) => usedNotes.add(id));
    // The notes of the cells a proved isomorphism along suspension ties this cell to, in either direction (Konrad,
    // 2026-12-06): pi_n(S^n) shows the note on stem 0, pi_{n+1}(S^n) in the stable range those on stem 1.
    // Notes of the stable cell a proved, unlocalized suspension isomorphism sends this one to ("via suspension"):
    // only that way round, since a note about an unstable sphere (an exponent, James's orders) says nothing
    // about the stem.
    const vn = [];
    for (const l of c.links || []) {
      if (!l.map.startsWith("stab") || l.dir !== "out" || !(l.props || []).some((p) => p.property === "iso" && p.status === "proved" && !p.localization)) continue;
      for (const id of notesFor(l.atlas, l.target, l.source)) if (!n.includes(id) && !vn.includes(id)) vn.push(id);
    }
    vn.forEach((id) => usedNotes.add(id));
    // What a rule says about the cell without giving a value (an exponent, SPEC §2.4.1): [rule, text, status, bases].
    const x = (c.constraints || []).map((k) => { used.add(k.rule); return [k.rule, k.text, k.status, k.bases]; });
    const er = errataFor(a.id, c.target, c.source);
    er.forEach((id) => usedErrata.add(id));
    const cid = cellId(c.target, c.source, a);
    return { id: cid, t: c.target, s: c.source, xy: c.xy, title: h(c.group_tex, "title"), tt: c.group_tex, v, links, g,
      ...(OPEN_IDS.has(`${a.id}#${cid}`) ? { op: 1 } : {}), ...coordsOf(a, c), ...(n.length ? { n } : {}), ...(vn.length ? { vn } : {}), ...(x.length ? { x } : {}), ...(er.length ? { er } : {}) };
  });
  const ranges = pg.ranges || a.ranges;
  // The cell the grid starts at (UX review 2026-12-07, Konrad: "starting focus should show us π₁(S¹) or π_{1,1}(S^{1,1})"):
  // an unstable atlas's π_n(S^n) of the smallest sphere on the page (the source equal to the target, π_{p,q}(S^{p,q}) on a
  // sphere page), a stable atlas's stem 0 (every source index 0).
  const isStart = (c) => (a.target_keys.length ? a.source_keys.every((k, j) => c.s[k] === c.t[a.target_keys[j]]) : Object.values(c.s).every((x) => x === 0));
  const tkey = (c) => a.target_keys.map((k) => c.t[k]);
  const start = cells.filter(isStart).sort((x, y) => { const [p, q] = [tkey(x), tkey(y)]; const j = p.findIndex((v, i) => v !== q[i]); return j < 0 ? 0 : p[j] - q[j]; })[0]?.id ?? null;
  const D = { atlas: a.id, openPath: openPath(a.id), html: H, cells, items: allItems, bases: a.bases, defaultBase: defaultBase(a), levels: a.levels, modes: a.modes, ranges, start,
    modeLabels: a.mode_labels, techniques: Object.keys(techniques), why: W, req: REQ,
    baseLabels: Object.fromEntries(a.bases.map((b) => [b, plainLabel(bases[b].label)])),
    // the coefficients view (SPEC §13.15): the primes offered, and the characteristic each base fixes ([exact, at least])
    primes: ATLAS_PRIMES.get(a.id), chars: Object.fromEntries(a.bases.map((b) => [b, baseChar(b)])),
    // a base that is the p-completion of the atlas's unlocalized base shows that base's values completed where it has
    // none of its own (SPEC §13.21; the 2-primary base of the classical atlases): {base: [from, p]}
    fill: fillBases(a),
    // the page of the cell's sphere or stem, for the drawer (group pages, SEO audit 2026-12-07)
    ...(groupPages(a) ? { gp: groupPages(a) } : {}) };

  // static grid for readers without JavaScript: default state
  const st = parseState("", D);
  const mode = st.axes;
  const { xs, ys, at } = layout(cells, mode, ranges);
  const [xl, yl] = a.mode_labels[mode];
  const rows = ys.map((y) => `<tr><th scope="row">${y}</th>` + xs.map((x) => {
    const c = at.get(x + "," + y);
    const v = c && cellShows(c, st, D.fill).v;
    if (!v) return `<td class="empty"></td>`;
    const url = allItems[v.i]?.url || "#";
    const lz = v.lz ? `<span class="loc" title="${esc(v.lz.w)}">${v.lz.m}</span>` : "";
    const sv = secondValue(v);
    const two = sv ? `<span class="alt" title="${esc(sv.lz.w)}">${sv.lz.m} ${H[sv.ch ?? sv.h]}</span>` : "";
    // the value as plain text ("Z/84 + (Z/2)^2") in the link's name, for screen readers, as in the explorer's grid. Not a
    // second time in the cell (SEO audit 2026-12-07: a hidden copy beside the typeset value made extracted text read
    // "Z/24Z/24", 1,819 times on /); the typeset value carries its _ and ^ in hidden <u> (plainmath.mjs)
    const said = `${v.cpl ?? v.pl}${sv ? `; also ${sv.cpl ?? sv.pl}, ${sv.lz.w}` : ""}`;
    return `<td><a class="cell${sv ? " two" : ""}${v.lz ? " partial" : ""}" href="${url}" data-status="${v.st}" data-origin="${v.o}" aria-label="${esc(`${c.coords}: ${said}; ${STATUS_LABEL[v.st]}`)}">${H[v.ch ?? v.h]}${two}${lz}</a></td>`;
  }).join("") + `</tr>`).join("\n");
  const grid = `<caption>Columns: ${esc(xl)}${yl ? `; rows: ${esc(yl)}` : ""}. ${esc(st.level === "sheaf" ? "Sheaves" : "Groups")} over ${esc(plainLabel(bases[st.base].label))}. <a href="#databox-${a.id}">What the tables cover</a>; <a href="/conventions/">indexing conventions</a>.</caption>
<thead><tr><th scope="col"></th>${xs.map((x) => `<th scope="col">${x}</th>`).join("")}</tr></thead><tbody>${rows}</tbody>`;

  const fs = (legend, inner, show = true) => (show ? `<fieldset><legend>${legend}</legend>${inner}</fieldset>` : "");
  const cats = V.technique_categories.map((cat) => {
    const ts = V.techniques.filter((t) => t.category === cat.id && ATLAS_TECHS.get(a.id).has(t.id));
    return ts.length ? `<details><summary>${esc(cat.label)} (${ts.length})</summary>` +
      ts.map((t) => `<label><input type="checkbox" name="tech" value="${t.id}"> ${esc(t.label)}</label>`).join("") + `</details>` : "";
  }).join("");
  // Folded under the grid (SEO audit 2026-12-07: on a desktop the grid started 700 px down, behind the filters).
  const controls = `<details id="filters" class="filters"><summary>Filters: status, proved in Lean, verification, techniques</summary><form id="controls" hidden aria-label="Filters">
<input type="hidden" name="base" value="${st.base}"><input type="hidden" name="level" value="${st.level}">
<input type="hidden" name="coef" value="${st.coef}"><input type="hidden" name="p" value="${st.p}">
${fs("Axes", Object.keys(a.modes).map((m) => `<label><input type="radio" name="axes" value="${m}"> ${esc(a.mode_labels[m][0])}</label>`).join(""), Object.keys(a.modes).length > 1)}
${Object.keys(a.modes).length > 1 ? "" : `<input type="hidden" name="axes" value="${Object.keys(a.modes)[0]}">`}
${fs("Status", STATUS_FILTERS.map(([k, mark, l]) => `<label><input type="checkbox" name="status" value="${k}"> ${mark} ${l}</label>`).join("") +
    `<label>Verification <select name="verif"><option value="all">all</option><option value="checked">only checked</option></select></label>`)}
${fs("Techniques", `<label>Highlight the cells that use the techniques ticked below <select name="hl"><option value="primary">as their main technique</option><option value="contrib">as main or supporting technique</option><option value="dim">as main or supporting technique, and dim the rest</option></select></label>${cats}<p><button type="button" data-clear-tech>Clear techniques</button></p>`)}
</form></details>`;

  // The sphere selector sits next to the S^{p,q} heading (UX review 2026-12-04: it was a collapsed table at the bottom of
  // the sidebar, clipped, its links bare counts). Every link names its sphere; the count of cells with a value is
  // secondary. A <details> popover: works without JavaScript, scrolls inside itself on a phone.
  let picker = "";
  if (a.paged) {
    const keys = a.target_keys;
    const tgts = a.pages.map((p) => p.target);
    const rowsK = [...new Set(tgts.map((t) => t[keys[1]]))].sort((x, y) => x - y);
    const colsK = [...new Set(tgts.map((t) => t[keys[0]]))].sort((x, y) => x - y);
    // The sphere as its page names it (S^{3,2}; S^{1+σ} in the C₂ atlas), as HTML: KaTeX for 91 links would weigh 100 kB.
    const supTex = (tx) => { const m = /^S\^\{(.*)\}$/.exec(tx); return m ? m[1].replace(/\\sigma/g, "σ") : null; };
    const sup = (t) => `S<sup>${keys.map((k) => t[k]).join(",")}</sup>`;
    const sphereHtml = (p) => (supTex(p.sphere_tex) !== null ? `S<sup>${esc(supTex(p.sphere_tex))}</sup>` : esc(plainLabel(p.sphere_tex)));
    const sphereAria = (p) => (supTex(p.sphere_tex) !== null ? `S^(${supTex(p.sphere_tex)})` : plainLabel(p.sphere_tex));
    picker = `<details class="sphere-pick"><summary><span class="sp-label">${sup(Object.fromEntries(keys.map((k) => [k, k])))}</span> <span class="legend">choose a sphere (${a.pages.length})</span></summary>
<div class="pick-panel"><table><caption class="legend">Rows ${keys[1]}, columns ${keys[0]}. Small number: cells with a value.</caption>
<thead><tr><th scope="col">${keys[1]} \\ ${keys[0]}</th>${colsK.map((x) => `<th scope="col">${x}</th>`).join("")}</tr></thead><tbody>` +
      rowsK.map((r) => `<tr><th scope="row">${r}</th>` + colsK.map((x) => {
        const p = a.pages.find((pp) => pp.target[keys[0]] === x && pp.target[keys[1]] === r);
        if (!p) return "<td></td>";
        const n = PAGE_VALUES.get(`${a.id}#${p.key}`);
        return `<td><a data-keep-state data-path="${pageUrl(a.id, p.key)}" href="${pageUrl(a.id, p.key)}"${p.key === pg.key ? ' aria-current="page"' : ""} aria-label="${esc(sphereAria(p))}, ${plural(n, "cell")} with a value">${sphereHtml(p)}<small>${n}</small></a></td>`;
      }).join("") + `</tr>`).join("") + `</tbody></table></div></details>`;
  }
  const empty = !(B.counts.per_atlas[a.id] || 0)
    ? `<p class="empty-atlas" role="note"><strong>Nothing is catalogued in this atlas yet.</strong> The grid shows where the maps from the other atlases land (·): open a cell to see what they say about it.${WRITE ? ` Know a value? <a href="${esc(contribUrl({ atlas: a.id }))}">Add information</a>.` : ""}</p>` : "";

  const here = [...used].filter((id) => allItems[id]).sort();
  const listing = here.length ? `<ul>${here.map((id) => { const [kind, it] = kindOf(id); return `<li><a href="${allItems[id].url}">${titleHtml(it)}</a> <span class="badge">${kind.replace("_", " ")}</span> ${statusBadge(it.status)}</li>`; }).join("")}</ul>`
    : "<p>Nothing catalogued here yet. Cells still show what the maps from other atlases say.</p>";
  // the page's title as its heading (SEO audit 2026-12-07, second pass: "Classical, stable" under "Table of classical
  // stable homotopy groups of spheres"). A paged atlas's landing page is the atlas's, not its default sphere's (second
  // round: /motivic-unstable/ was headed "S^{3,2} in Motivic, unstable"): the atlas's heading, what the atlas holds,
  // then the sphere shown with the picker; its sphere pages name the sphere.
  const landing = a.paged && isIndex;
  const heading = !isIndex ? `Homotopy groups of ${tex(pg.sphere_tex, false, "h1")}, ${esc(atlasWords(a.id))}` : esc(atlasTitle(a.id));
  const hx = home ? "h2" : "h1";
  const answer = `<span class="answer">${esc(answerLine(a, pg, cells, st))}</span> Click a cell for its value, status and source, and for what the other atlases say.`;
  // The heading and the answer first, then the console and the grid; the filters folded under the grid (SEO audit
  // 2026-12-07, "answer before controls"). `afterGrid`: what the home page shows right under the grid.
  const [fam, kind] = ATLAS_BUTTON[a.id] || [plainLabel(a.label), ""];
  return `${frame(a.id, [fam, kind].filter(Boolean).map(esc).join(" · "), `${landing ? `<${hx} class="atlas-heading">${heading}</${hx}>
<p class="lede">${inline(a.description || "", a.id)} ${esc(atlasIntro(a))}</p>
<div class="heading-row"><h2 class="sphere-heading">${tex(pg.sphere_tex, false, "h2")} <span class="legend">one of its ${a.pages.length} spheres</span></h2>${picker}</div>
<p class="lede">${answer}</p>` : `<div class="heading-row"><${hx} class="atlas-heading">${heading}</${hx}>${picker}</div>
<p class="lede">${inline(a.description || "", a.id)} ${answer}</p>`}
${consoleBar(a)}`)}
<div class="explorer">
${empty}<p class="nojs legend">Without JavaScript the grid shows the default view; each cell links to its source.</p>
<div class="gridwrap"><table id="grid" class="grid" data-src="${dataModule(a.paged ? `${a.path}-${pg.key}` : a.path, D)}" data-preview="${PREVIEW_SRC}">${grid}</table></div>
${afterGrid}<p id="counter" aria-live="polite"></p>
${controls}
<details class="grid-legend"><summary>What the marks in the cells mean</summary><p class="legend"><span class="lg">✓ proved in the literature</span> <span class="lg"><span class="lean-mark">Lean</span> proved in Lean too (the cell's own statement), on a tinted cell</span> <span class="lg">✓* announced: stated without a published proof</span> <span class="lg">◐ conditional</span> <span class="lg">◇ conjecture</span> <span class="lg">? open / unknown</span> <span class="lg">dotted underline: unverified</span> <span class="lg">“sh”: sheaf shown in the sections view</span> <span class="lg">↔: value carried over from another atlas, or from another base by a base rule</span> <span class="lg">∧₂: 2-complete value, ∧₂,η: completed at 2 and η (not the 2-complete group), ℚ: rationalized value, [1/p]: characteristic inverted; muted with the mark before it when the cell has no integral value (not the group), as a small second line under the integral value when it has both</span> <span class="lg">†: holds only with more hypotheses on the base (char ≠ 2, k nonreal, …); the drawer names them</span> <span class="lg">Coeff. ℚ, ℤ₍ₚ₎, ∧ₚ, [1/char]: a value proved for that localization, else one the atlas computes from an explicit integral value (mark in colour), else the integral value, muted (mark ℤ); ⚠: a proved value differs from the computed one</span> <span class="lg">·: empty here, linked to another atlas</span> <span class="lg">hatched: nothing catalogued (click for details)</span> <span class="lg"><span class="lg-sel">framed</span>: selected; the atlas buttons above open the corresponding cell</span></p>
<p class="legend">All of it, with the status words and the indexing: <a href="/conventions/#legend-of-the-grid">conventions</a>.</p></details>
${dataBox(a, pg, cells, here, st)}
${groupIndex(a)}<h2>Results used here</h2>${listing}
</div>
<aside id="drawer" hidden aria-label="Cell details"><div class="drawer-head"><h2 class="drawer-title"></h2><button type="button" data-copy-link hidden>Copy link</button><button type="button" data-close>Close</button></div><div data-body></div></aside>
<script type="application/json" id="cite-data">${citeData(a, pg)}</script>
${here.map(itemTemplate).join("\n")}
${[...usedNotes].sort().map((id) => (PROBLEMS_BY_ID[id] ? problemTemplate(id) : noteTemplate(id))).join("\n")}
${[...usedErrata].sort().map(erratumTemplate).join("\n")}`;
}

// ---------- group pages: one per classical sphere, one per stable stem (SEO audit 2026-12-07, item 5) ----------
// No page stated a single classical group: its value lived only in the grid, behind #cell=. Now /classical-unstable/s/<n>/
// lists π_{n+k}(S^n) for every k, /classical-stable/stem/<k>/ the stem π_k^s, each value with status and source. Every
// stem has its page, a stem with entries of its own too, which it lists (SEO audit 2026-12-07, second pass: π₆₁ˢ and
// the Kervaire stems had none). Here the addresses (the explorer links them); the pages are written after the item pages.
const GU = atlases.classical_unstable, GS = atlases.classical_stable;
const BASE_LOC = Object.fromEntries(V.bases.map((b) => [b.id, b.localization || null]));
const sphereUrl = (n) => `${atlasPath(GU.id)}s/${n}/`;
const SPHERE_CELLS = new Map();
if (GU) for (const pg of GU.pages) for (const c of pg.cells) if (c.source.i >= c.target.n) (SPHERE_CELLS.get(c.target.n) ?? SPHERE_CELLS.set(c.target.n, []).get(c.target.n)).push(c);
for (const cs of SPHERE_CELLS.values()) cs.sort((x, y) => x.source.i - y.source.i);
const SPHERE_NS = [...SPHERE_CELLS.keys()].sort((x, y) => x - y);
const STEM_CELLS = new Map(GS ? GS.pages.flatMap((pg) => pg.cells).filter((c) => c.source.k >= 0).sort((x, y) => x.source.k - y.source.k).map((c) => [c.source.k, c]) : []);
const STEM_PAGE = new Map([...STEM_CELLS.keys()].map((k) => [k, `${atlasPath(GS.id)}stem/${k}/`]));
const stemUrl = (k) => STEM_PAGE.get(k) || null;
/** The entries of the classical stable atlas about one stem: integral, at a prime, superseded (each its own page). */
const STEM_ENTRIES = new Map();
if (GS) for (const e of B.entries) if (e.atlas === GS.id && Number.isInteger(e.source?.k)) (STEM_ENTRIES.get(e.source.k) ?? STEM_ENTRIES.set(e.source.k, []).get(e.source.k)).push(e);
// For the drawer (app.js): the page of the cell's sphere or stem, keyed by the index it is found under.
const groupPages = (a) => (a.id === GU?.id ? { from: "t", key: "n", what: "sphere", urls: Object.fromEntries(SPHERE_NS.map((n) => [n, sphereUrl(n)])) }
  : a.id === GS?.id ? { from: "s", key: "k", what: "stem", urls: Object.fromEntries(STEM_PAGE) } : null);
/** The short lists on the atlas pages (and the home page): every sphere, every stem. */
function groupIndex(a) {
  if (a.id === GU?.id && SPHERE_NS.length) {
    return `<h2 id="by-sphere">By sphere</h2><p>One page per sphere, with every group π<sub>n+k</sub>(S<sup>n</sup>), its value, status and source: ` +
      `${SPHERE_NS.map((n) => `<a href="${sphereUrl(n)}">S<sup>${n}</sup></a>`).join(" · ")}</p>`;
  }
  if (a.id === GS?.id && STEM_CELLS.size) {
    return `<h2 id="by-stem">By stem</h2><p>One page per stem π<sub>k</sub><sup>s</sup>, with its value, status and source, and the entries of the atlas about it: ` +
      `${[...STEM_CELLS.keys()].map((k) => `<a href="${stemUrl(k)}">${k}</a>`).join(" · ")}</p>`;
  }
  return "";
}

// An atlas's landing page is its own canonical, a paged atlas's too (SEO audit 2026-12-07: /motivic-unstable/ pointed
// at its default sphere page and was missing from the sitemap).
const atlasCanon = (aid) => atlasPath(aid);
// Cells with a value of their own on a page, as the sphere picker counts them.
const valueCount = (pg) => pg.cells.filter((c) => Object.values(c.view.sheaf || {}).concat(Object.values(c.view.sections || {}))
  .some((v) => v && c.cands[v.c].origin !== "rule_vanishing")).length;
const atlasHead = (aid) => `${cap(atlasWords(aid))} homotopy groups of spheres`;
// An atlas's landing page in search: "table" and "homotopy groups of spheres" in its title, what the table holds in its
// description, the atlas's own description added where it fits whole (SEO audit 2026-12-07).
const atlasTitle = (aid) => `Table of ${atlasWords(aid)} homotopy groups of spheres`;
function atlasDesc(a) {
  const v = valuesIn(a), n = B.counts.per_atlas[a.id] || 0;
  let d = v ? `${fmtN(v)} ${atlasWords(a.id)} homotopy groups of spheres with a value, from ${plural(n, "result")}, each with its status and its source down to the theorem.`
    : `The ${atlasWords(a.id)} homotopy groups of spheres: nothing catalogued yet; each cell shows what the maps from the other atlases say about it.`;
  const own = metaText(a.description || "").split(/(?<=\.) /)[0];
  for (const more of [own && ` ${own}`, " With the maps to the other atlases."]) if (more && d.length + more.length <= 160) d += more;
  return d;
}
const CC_BY = "https://creativecommons.org/licenses/by/4.0/";
const atlasDatasetId = (aid) => `${ORIGIN}/#dataset-${aid}`;
// What a page says of the nodes it points to: the @id and enough to name them (Google resolves @id within one document;
// the full nodes are on the home page: SEO audit 2026-12-09).
const personRef = () => ({ "@type": "Person", "@id": `${ORIGIN}/#author`, name: env.SITE_AUTHOR });
const siteRef = () => ({ "@type": "WebSite", "@id": `${ORIGIN}/#website`, name: SITE, url: `${ORIGIN}/` });
const siteDatasetRef = () => ({ "@type": "Dataset", "@id": `${ORIGIN}/#dataset`, name: SITE, url: `${ORIGIN}/` });
const atlasDatasetRef = (aid) => ({ "@type": "Dataset", "@id": atlasDatasetId(aid), name: `${SITE}: ${atlasHead(aid)}`, url: `${ORIGIN}${atlasCanon(aid)}` });
/** The graph of a page that is not an item: a WebPage (author, licence, the site and the atlas's Dataset it belongs to, what
 *  it is `about` with its plain-text spellings) next to its breadcrumbs. */
const pageGraph = ({ path, title, description, atlas, trail, about = null, parts = [] }) => ({ "@graph": [
  { "@type": "WebPage", "@id": `${ORIGIN}${path}`, url: `${ORIGIN}${path}`, name: descText(title), description: descText(description), inLanguage: "en",
    isPartOf: [siteRef(), ...(atlas ? [atlasDatasetRef(atlas)] : []), ...parts], author: personRef(), license: CC_BY, ...(about ? { about } : {}) },
  breadcrumbs(trail)] });
/** An atlas as a schema.org Dataset (Google Dataset Search): its cells file, CC BY 4.0, a part of the site's Dataset.
 *  The same node sits in the home page's hasPart; the author is referenced by @id (the home page defines it). */
const atlasDataset = (a) => ({ "@type": "Dataset", "@id": atlasDatasetId(a.id), name: `${SITE}: ${atlasHead(a.id)}`, url: `${ORIGIN}${atlasCanon(a.id)}`,
  description: atlasDesc(a), creator: personRef(), license: CC_BY, isAccessibleForFree: true, inLanguage: "en",
  isPartOf: siteDatasetRef(),
  distribution: [{ "@type": "DataDownload", encodingFormat: "application/json", contentUrl: `${ORIGIN}/data/${a.path}-cells.json` }] });
for (const a of B.atlases) {
  for (const pg of a.pages) {
    if (!a.paged) continue;
    const sphere = metaText(pg.sphere_tex);
    const n = valueCount(pg);
    const pgTitle = `Homotopy groups of ${sphere}, ${atlasWords(a.id)}`;
    const pgDesc = `The ${atlasWords(a.id)} homotopy groups of ${sphere}${a.bases.length > 1 ? " over each base" : ""}: ${n ? `${n} with a value, each with its status and source theorem,` : "nothing catalogued yet beyond the vanishing range,"} and what the maps to other atlases say.`;
    page(`${atlasPath(a.id)}s/${pg.key}/`, {
      title: pgTitle,
      description: pgDesc,
      body: explorerBody(a, pg, false), script: true,
      // nothing beyond the vanishing range: kept for readers, out of search and the sitemap (Konrad 2026-12-07)
      noindex: n === 0,
      ld: pageGraph({ path: `${atlasPath(a.id)}s/${pg.key}/`, title: pgTitle, description: pgDesc, atlas: a.id,
        trail: [["Atlases", "/"], [atlasHead(a.id), atlasCanon(a.id)], [sphere, null]], about: { "@type": "Thing", name: `homotopy groups of ${sphere}`, alternateName: asciiTex(`\\pi_*(${pg.sphere_tex})`) } }) });
  }
  const pg = defaultPage(a);
  page(atlasPath(a.id), { title: atlasTitle(a.id), description: atlasDesc(a), body: explorerBody(a, pg, true), script: true, canonical: atlasCanon(a.id),
    ld: { "@graph": [atlasDataset(a), breadcrumbs(defaultTrail(atlasPath(a.id), atlasTitle(a.id)))] } });
}

// ---------- item pages ----------
/** The value in display math with its extension, generators and bounds; `inAnswer`: the answer sentence above gives
 *  the value and its bounds, so only the extension and the generators follow. */
function valueBlock(it, rendered, inAnswer = false) {
  const v = it.value;
  let out = inAnswer ? "" : `<div class="value">${tex(rendered.latex, true, `value ${it.id}`)}</div>`;
  if (v.extension) {
    const x = v.extension;
    out += `<p>Extension: subobject ${tex(x.sub, false, it.id)}, quotient ${tex(x.quotient, false, it.id)}${x.central !== undefined ? `, ${x.central ? "central" : "not central"}` : ""}${x.split ? `, split: ${x.split}` : ""}.${x.note ? ` ${inline(x.note, it.id)}` : ""}</p>`;
  }
  if (v.generators?.length) out += `<p>Generators: ${v.generators.map((g) => tex(g.latex, false, it.id) + (g.note ? ` (${esc(g.note)})` : "")).join(", ")}</p>`;
  if (v.bounds && !inAnswer) out += `<p>Known: ${boundsHtml(v.bounds, it.id)}</p>`;
  return out;
}
/** "contains ℤ/24; surjects onto ℤ/2 — note" for a value's bounds; a family's templates are shown as written. */
function boundsHtml(b, where, template = false, extra = []) {
  const f = (x) => (template ? `<code>${esc(x)}</code>` : tex(x, false, where));
  return boundsLine(!!b.nonzero, [...extra, ...(b.contains || []).map((x) => `contains ${f(x)}`),
    ...(b.surjects_onto || []).map((x) => `surjects onto ${f(x)}`)],
    b.note ? (template ? esc(b.note) : inline(b.note, where)) : null, b.note);
}
function baseFacts(it) {
  const req = it.base.requires || [];
  const loc = it.localization || bases[it.base.id]?.localization;
  const lm = locMark(loc);
  return `${baseLabel(it.base.id)}${req.length ? `, with ${req.map((r) => inline(V.requirements.find((x) => x.id === r).label, it.id)).join(", ")}` : ""}` +
    (lm ? `; <strong>localized</strong>: ${esc(lm.w)}${loc.note ? ` (${inline(loc.note, it.id)})` : ""}` : "");
}
function relatedList(it) {
  const parts = [];
  for (const d of it.derived_from || []) {
    const id = d.entry || d.family || d.rule || d.table;
    parts.push(`derived from ${itemLink(id)} by ${esc(d.via)}`);
  }
  for (const c of it.conditional_on || []) parts.push(`conditional on ${itemLink(c)}`);
  if (it.supersedes) parts.push(`supersedes ${itemLink(it.supersedes)}`);
  return parts.length ? `<ul>${parts.map((x) => `<li>${x}</li>`).join("")}</ul>` : "";
}
// Titles and descriptions of item pages. Two items of the same title (one rule in two atlases) get their atlas.
const titleCount = {};
for (const it of [...B.entries, ...B.families, ...B.rules, ...B.tables]) titleCount[metaText(it.title)] = (titleCount[metaText(it.title)] || 0) + 1;
const itemTitle = (it) => metaText(it.title) + (titleCount[metaText(it.title)] > 1 ? ` (${atlasWords(it.atlas)})` : "");
// ---------- search metadata of item pages (SEO audit 2026-12-07) ----------
// Titles: the atlas's own words ("the 61-stem") are not what is searched for; a title leads with the value as a
// statement in plain Unicode (π₆₁ˢ = 0) where the entry states one, and names "homotopy group" or "table" otherwise.
const ORD = (n) => { const a = Math.abs(n) % 100; return `${n}${a >= 11 && a <= 13 ? "th" : ["th", "st", "nd", "rd"][a % 10] || "th"}`; };
const stemWords = (t) => t.replace(/^The (\d+-primary |\d+-complete )?(\d+)-stem\b/, (m, loc, k) =>
  `The ${loc ? `${loc}part of the ` : ""}${ORD(+k)} stable homotopy group of spheres`);
const uni = (map, x) => [...x].map((ch) => map[ch] ?? ch).join("");
/** The bundle's plain value (Z/2 + Z/8, (Z/2)^5, K^M_2/24) in Unicode (ℤ/2 ⊕ ℤ/8, (ℤ/2)⁵, Kᴹ₂/24); null where it does
 *  not read as plain text (F^A1(1), "stable pi_{-2,-3}", an open "?"). */
function plainValue(p) {
  const s = p.replace(/\bG_m\b/g, "𝔾ₘ").replace(/\bmu_(\d+)/g, (m, d) => `μ${uni(SUB, d)}`).replace(/\bK\^MW_/g, "Kᴹᵂ_").replace(/\bK\^M_/g, "Kᴹ_")
    .replace(/\bZ\b/g, "ℤ").replace(/ \+ /g, " ⊕ ").replace(/\^(\d+)/g, (m, d) => uni(SUP, d)).replace(/_(\d+)/g, (m, d) => uni(SUB, d));
  return /[?~^_{}]|\bpi\b|stable/.test(s) || s.length > 48 ? null : s;
}
const groupPlain = (g) => { const m = /^\\pi\^s_\{?(-?\d+)\}?$/.exec(g); return m ? `π${uni(SUB, m[1])}ˢ` : plainLabel(g); };
const LOC_WORD = { completion: (l) => (l.eta ? `(${l.at},η)-complete` : `${l.at}-complete`), rationalization: () => "rationalized", inversion: () => "characteristic inverted" };
/** "π₆₁ˢ = 0", "π₃₀ˢ = ℤ/2, 2-complete": what an entry states, or null (open, a bound, a value without plain form). */
// "over ℂ" where the base is a ring or field of the atlas's choice (not "spaces (integral)" or a localization).
const overBase = (e) => (atlases[e.atlas].bases.length > 1 && bases[e.base.id]?.symbol && !bases[e.base.id].localization ? ` over ${plainLabel(bases[e.base.id].label)}` : "");
/** "π₆₁ˢ = 0", "π₃₀ˢ = ℤ/2, 2-complete", "π₁,₀(𝟙) = ℤ/2 ⊕ ℤ/2 ⊕ ℤ/2 over ℝ" (`over`): what an entry states, or null (open,
 *  a bound, a value without a plain form). */
function valueStmt(e, over = "", withLoc = true) {
  if (e.status === "open_unknown" || BOUND_ONLY.has(e.id) || !e.group_tex) return null;
  const v = plainValue(e.rendered.plain);
  if (!v) return null;
  const loc = e.localization || bases[e.base.id]?.localization;
  return `${groupPlain(e.group_tex)} = ${v}${over}${withLoc && loc && LOC_WORD[loc.kind] ? `, ${LOC_WORD[loc.kind](loc)}` : ""}`;
}
const lcFirst = (t) => t.replace(/^(The|A|An) /, (m) => m.toLowerCase());
const reEsc = (x) => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
const KEYWORD = /homotopy groups?\b|\btables?\b|\bstems\b/i;
/** `head` + `tail` within `room` characters: the head is cut (shortTitle), the tail, which carries the searched words, stays. */
const withTail = (head, tail, room) => `${shortTitle(descText(head), Math.max(room - descText(tail).length, 30))}${tail}`;
function seoTitle(it, kind, room = 70) {
  const t = stemWords(itemTitle(it));
  const stmt = kind === "entry" ? valueStmt(it) : null;
  if (stmt) {
    // the item's title after the statement, without the group it names again ("the motivic stable group π₁,₀(𝟙) over ℝ"),
    // and the localization in the statement only where the title does not say it ("2-completed", "at the prime 2")
    const full = groupPlain(it.group_tex), g = full.replace(/\(.*\)$/, "");
    const rest = descText(lcFirst(t)).replace(new RegExp(`^(?:the [^π]*?)?(?:${reEsc(full)}|${reEsc(g)}(?= over| in|,))\\s*`), "");
    const stmt = valueStmt(it, "", !/complet|invert|primary|prime/.test(rest));
    return shortTitle(!rest ? `${stmt}: a ${atlasWords(it.atlas)} homotopy group` : /^(over|in|for|at) |^,/.test(rest) ? `${stmt}${rest.startsWith(",") ? "" : " "}${rest}` : `${stmt}: ${rest}`, room);
  }
  // what it is after the statement, shorter where the whole would pass 70 characters (SEO audit 2026-12-07, second pass:
  // 171 titles were longer, up to 133): a table is "table", a result of a stable atlas is about its "stems"; the title
  // itself is cut where a clause ends so that the searched words stay (SEO report 2026-12-09: 190 were over 70)
  const fits = (x) => descText(x).length <= room;
  if (kind === "table") {
    if (KEYWORD.test(t)) return fitKeeping(t, room);
    const full = `${t}: table${/homotopy group/i.test(t) ? "" : ` of ${atlasWords(it.atlas)} homotopy groups`}`;
    return fits(full) ? full : withTail(t, ": table", room);
  }
  if (/homotopy group/i.test(t)) return fitKeeping(t, room);
  const full = `${t}: ${atlasWords(it.atlas)} homotopy groups`;
  if (fits(full)) return full;
  return STABLE_ATLASES.has(it.atlas) ? withTail(t, `: ${atlasWords(it.atlas)} stems`, room) : withTail(t, `: ${atlasWords(it.atlas)} homotopy groups`, room);
}
/** A title that already names what it is: cut to the room unless the cut loses the searched words. */
const fitKeeping = (t, room) => { const c = shortTitle(descText(t), room); return KEYWORD.test(c) ? c : t; };
/** The atlases of stable groups, whose groups are called stems. */
const STABLE_ATLASES = new Set(B.atlases.filter((a) => !a.target_keys.length).map((a) => a.id));
/** An item page's heading: its title's statement, without the site's name (SEO audit 2026-12-07, second pass: the
 *  headings had kept the atlas's own words, "The 61-stem is trivial" under the title "π₆₁ˢ = 0: …"). Where the title
 *  starts with the item's own title, that part is typeset; a title that leads with a value is plain Unicode. */
function itemH1(it, kind) {
  const t = seoTitle(it, kind, 999), own = metaText(it.title); // the heading keeps the whole title (the <title> is cut)
  return t.startsWith(own) ? `${titleHtml(it)}${esc(descText(t.slice(own.length)))}` : esc(descText(t));
}
/** The newest of an item's own dates (when it was added, when it was last checked): its page's lastmod. */
const itemDate = (it) => [it.added, it.verification?.date].filter(Boolean).sort().at(-1) || VDATE;
/** A source as schema.org: a book a Book, anything else a ScholarlyArticle, with its DOI or address where it has one. */
const workLd = (r) => ({ "@type": r.type === "book" ? "Book" : "ScholarlyArticle", "@id": `${ORIGIN}/refs/#ref-${r.id}`, name: ldText(r.title),
  author: r.authors.map((n) => ({ "@type": "Person", name: n })), datePublished: String(r.year),
  ...(r.doi ? { identifier: `https://doi.org/${r.doi}` } : {}),
  ...(r.url || r.arxiv || r.doi ? { url: r.url || (r.arxiv ? `https://arxiv.org/abs/${r.arxiv}` : `https://doi.org/${r.doi}`) } : {}) });
/** Plain text from a statement: math as metaText and descText, markdown marks and code ticks dropped. */
const ldText = (md) => descText(metaText(String(md).replace(/\[([^\]]*)\]\([^)]*\)/g, "$1").replace(/[`*]/g, "")));
/** A source within `room` characters, never cut inside: "Wang–Xu 2017, proof of Corollary 1.15 (v4, p. 5)", else its
 *  locator up to the first ";" or " (", else author and year. */
function sourceFit(it, room) {
  const c = (it.citations || []).find((x) => refs[x.ref]);
  if (!c) return "";
  const who = shortRef(refs[c.ref]), loc = c.locator || "";
  const tries = [loc && `${who}, ${loc}`, loc && `${who}, ${loc.split(";")[0]}`, loc && `${who}, ${loc.split(" (")[0]}`, who].filter(Boolean);
  return tries.find((x) => x.length <= room) || who;
}
const STATUS_WORD = { proved: "Proved", announced: "Announced (no proof published)", conditional: "Conditional", conjecture: "Conjecture", open_unknown: "Open" };
/** The kind of an item in words, and what it gives, without its title: the start of its page's description. */
const KIND_WORDS_OF = { entry: "entry", family: "parameterized result", table: "table", rule: "rule" };
const itemLead = (it, k) => (k === "entry" ? valueStmt(it, overBase(it)) || lcFirst(stemWords(metaText(it.title)))
  : k === "family" ? `${it.value.bounds ? "bounds on" : it.cells.length === 1 ? "the value of" : "the values of"} ${it.cells.length === 1 ? "one cell" : `${fmtN(it.cells.length)} cells`}`
  : k === "table" ? `${fmtN(it.cells.length)} published values, laid out as in the source`
  : `${it.exponent ? "bounds the exponent of" : it.from_base ? `carries the values of ${plainLabel(bases[it.from_base].label)} to` : "determines"} ${plural(it.cell_count, "cell")}`);
/** An item page's description: status, what it gives, its source, then what fits. `distinct`: the item's title after
 *  the status, for items whose description would otherwise be another's (SEO audit 2026-12-07: 11 were shared by
 *  sibling pages, such as the Röndigs results over Spec ℤ and over ℤ₍ₚ₎). */
function itemDesc(it, k, distinct = false) {
  const kind = KIND_WORDS_OF[k], lead = itemLead(it, k);
  const status = BOUND_ONLY.has(it.id) ? "Bound only" : STATUS_WORD[it.status];
  const named = lcFirst(stemWords(itemTitle(it)));
  // the first head that leaves room for the source
  const heads = distinct ? [`${status}: ${named}; ${lead}.`, `${status}: ${named}.`] : [`${status}: ${lead}.`];
  const withSrc = (head) => { const src = sourceFit(it, 160 - head.length - " Source: .".length); return src ? `${head} Source: ${src}.` : head; };
  let description = heads.map(withSrc).find((d) => d.length <= 160) || heads.at(-1);
  for (const more of [` ${cap(kind === "entry" ? "an entry" : `a ${kind}`)} of the ${atlasWords(it.atlas)} atlas.`, " With BibTeX and the links to the other atlases."])
    if (description.length + more.length <= 160) description += more;
  return clip(description, 160);
}
/** What the entry that supersedes another states, in words: "π₈₂ˢ = (ℤ/2)⁶ ⊕ ℤ/8 ⊕ ℤ/3 ⊕ ℤ/7, proved (Burklund–Isaksen–Xu
 *  2024, Theorem 1.3)". */
const newerSays = (n, room = 160) => {
  const st = valueStmt(n, overBase(n)) || lcFirst(stemWords(metaText(n.title)));
  const head = `${st}, ${STATUS_LABEL[n.status]}`;
  const src = sourceFit(n, room - head.length - 3);
  return src ? `${head} (${src})` : head;
};
/** A superseded item's description: "Superseded: …" with what the newer entry states, then what this one said. */
function supersededDesc(it, k, newer) {
  const d = `Superseded: ${newerSays(newer, 160 - "Superseded: .".length)}.`;
  const old = ` This older ${KIND_WORDS_OF[k]}: ${itemLead(it, k)}.`;
  return d.length + old.length <= 160 ? d + old : clip(d, 160);
}
/** An entry's name in a link: "the 82nd stable homotopy group of spheres" for "The 82-stem", else its own title. */
const entryName = (n) => { const t = itemTitle(n), w = stemWords(t); return w !== t ? esc(descText(w)) : titleHtml(n); };
/** The banner under a superseded item's heading. */
const supersededBanner = (it) => {
  const n = entries[SUPERSEDED_BY[it.id]];
  if (!n) return "";
  const st = valueStmt(n, overBase(n));
  return `<p class="superseded" role="note"><strong>Superseded by <a href="${itemUrl(n.id)}">${entryName(n)}</a>:</strong> ` +
    `${st ? esc(st) : tex(n.rendered.latex, false, `superseded ${it.id}`)}, ${esc(STATUS_LABEL[n.status])}${sourceFit(n, 50) ? ` (${esc(sourceFit(n, 50))})` : ""}. ` +
    `The newer entry replaces this one in the grids; this page keeps what was recorded before.</p>`;
};
const ITEM_KINDS = [["entry", B.entries], ["family", B.families], ["table", B.tables], ["rule", B.rules]];
const DISTINCT_DESC = new Set();
{
  const byDesc = new Map();
  for (const [k, xs] of ITEM_KINDS) for (const it of xs) { const d = descText(itemDesc(it, k)); byDesc.set(d, [...(byDesc.get(d) || []), it.id]); }
  for (const ids of byDesc.values()) if (ids.length > 1) ids.forEach((id) => DISTINCT_DESC.add(id));
}
// Items whose cut title (seoTitle, 70 characters) is another's get more room, step by step, until they differ (at most the whole title).
const TITLE_ROOMS = [70, 85, 100, 999];
const TITLE_ROOM = {};
{
  const room = (it) => { const r = TITLE_ROOMS[TITLE_ROOM[it.id] || 0]; return SUPERSEDED_BY[it.id] ? r - 12 : r; };
  for (let step = 0; step < TITLE_ROOMS.length; step++) {
    const byTitle = new Map();
    for (const [k, xs] of ITEM_KINDS) for (const it of xs) { const t = seoTitle(it, k, room(it)).toLowerCase(); byTitle.set(t, [...(byTitle.get(t) || []), it.id]); }
    const clash = [...byTitle.values()].filter((ids) => ids.length > 1).flat();
    if (!clash.length) break;
    clash.forEach((id) => { TITLE_ROOM[id] = Math.min((TITLE_ROOM[id] || 0) + 1, TITLE_ROOMS.length - 1); });
  }
}
/** Title, description, lastmod and schema.org of an item page (SEO audit 2026-12-07: 97 descriptions repeated the
 *  title, 207 were cut inside their source). */
function itemMeta(it, k) {
  const kind = KIND_WORDS_OF[k];
  const newer = entries[SUPERSEDED_BY[it.id]];
  const title = `${newer ? "Superseded: " : ""}${seoTitle(it, kind, TITLE_ROOMS[TITLE_ROOM[it.id] || 0] - (newer ? 12 : 0))}`;
  const description = newer ? supersededDesc(it, k, newer) : itemDesc(it, k, DISTINCT_DESC.has(it.id));
  const path = itemUrl(it.id), date = itemDate(it);
  const cites = (it.citations || []).filter((c) => refs[c.ref]);
  const works = [...new Map(cites.map((c) => [c.ref, refs[c.ref]])).values()];
  // where the claim first appeared: the citation marked original, else the oldest work cited
  const first = refs[cites.find((c) => c.role === "original")?.ref] || [...works].sort((x, y) => x.year - y.year)[0];
  // each work once in the page's graph, the claim and the page pointing to it by @id (the same nodes /refs/ defines)
  const ref = (w) => ({ "@id": workLd(w)["@id"] });
  const claim = { "@type": "Claim", name: descText(metaText(it.title)), ...(it.group_tex ? { alternateName: asciiTex(it.group_tex) } : {}), text: ldText(it.statement || it.title),
    ...(first ? { firstAppearance: ref(first) } : {}), ...(works.length ? { appearance: works.map(ref) } : {}) };
  const atlasDs = atlasDatasetRef(it.atlas);
  // a table is a dataset in its own right: what it holds is its source's, so it is based on that source
  const table = k === "table" ? { "@type": "Dataset", "@id": `${ORIGIN}${path}#table`, name: descText(metaText(it.title)), url: `${ORIGIN}${path}`,
    description: descText(description), license: CC_BY, isAccessibleForFree: true, inLanguage: "en", creator: personRef(),
    isPartOf: atlasDs, ...(works.length ? { isBasedOn: works.map(ref) } : {}) } : null;
  const webPage = { "@type": "WebPage", "@id": `${ORIGIN}${path}`, url: `${ORIGIN}${path}`, name: descText(title), description: descText(description),
    inLanguage: "en", isPartOf: [siteRef(), atlasDs], dateModified: date, author: personRef(), license: CC_BY,
    ...(works.length ? { citation: works.map(ref) } : {}), mainEntity: table ? { "@id": table["@id"] } : claim };
  return { title, lastmod: date, description, ...(newer ? { noindex: "follow" } : {}),
    ld: { "@graph": [webPage, ...(table ? [table] : []), ...works.map(workLd), breadcrumbs([["Atlases", "/"], [atlasHead(it.atlas), atlasCanon(it.atlas)], [itemTitle(it), null]])] } };
}
// The item's id is printed with it (UX review 2026-12-06): the label to quote, as atlas.json and the Lean names use it.
const crumb = (it, kind) => `<p class="legend"><a href="/">Atlases</a> › <a href="${atlasPath(it.atlas)}">${atlasTag(it.atlas, it.id)}</a> › ${kind} <code class="item-id" title="Id of this ${kind} in atlas.json">${esc(it.id)}</code></p>`;
// ... and the item's last change, the date its page gives search engines (sitemap lastmod, dateModified)
const verifNote = (it) => (it.verification.note ? `<dt>Verification note</dt><dd>${inline(it.verification.note, it.id)}</dd>` : "") +
  `<dt>Last changed</dt><dd><time datetime="${esc(itemDate(it))}">${esc(itemDate(it))}</time></dd>`;

// ---------- Lean on item pages: the generated statement(s), or why there is none ----------
const PH_ROWS = placeholderRows(LN);
const PH_ROW_OF = {};
for (const r of PH_ROWS) { PH_ROW_OF[r.name] = r.name; r.companions.forEach((c) => { PH_ROW_OF[c.name] = r.name; }); }
const phList = (needs) => [...new Set(needs.map((n) => PH_ROW_OF[n] || n))].sort();
const needsHtml = (needs) => phList(needs).map((n) => `<a href="/lean/#${phAnchor(n)}"><code>${esc(n)}</code></a>`).join(", ") ||
  "none: only mathlib and TauCeti definitions";
const countOf = (xs) => xs.reduce((o, x) => ({ ...o, [x]: (o[x] || 0) + 1 }), {});
/** A placeholder's doc string: its Unicode notation in backticks as math (KaTeX), names as code; a formula KaTeX
 *  refuses stays code (the Lean source is the authority, not this rendering). */
const leanDoc = (doc, where) => docParts(doc).map(([k, x, orig]) => {
  if (k === "text") return inline(x, where);
  if (k === "code") return `<code>${esc(x)}</code>`;
  try { return tex(x, false, `Lean doc of ${where}`); } catch { return `<code>${esc(orig)}</code>`; }
}).join("");
// The non-generated adapter's definitions and lemmas that statements use (lean_report.adapter_decls), and one
// statement with what is known of its proof above it: proved (with its axioms), or not yet.
const ADAPTER = LN.adapter || { file: "", decls: {} };
const proofNote = (s) => {
  if (s.audit === "proved") {
    const ax = s.axioms?.length ? `axioms ${s.axioms.map((a) => `<code>${esc(a)}</code>`).join(", ")}, Lean's standard ones` : "no axioms";
    return `<span class="lean-ok">✓ proved in Lean</span> <span class="legend">no <code>sorry</code>; ${ax}</span>`;
  }
  if (s.audit === "sorry" || (!s.audit && s.proof === "sorry")) return `<span class="lean-open">proof not yet formalized</span> <span class="legend">the Lean proof is <code>sorry</code>, a stand-in for the missing proof</span>`;
  return `<span class="legend">${esc(proofLabel(s))}</span>`;
};
// The Lean source on GitHub, once the repository is public (PUBLIC_REPO): the file at the commit this site was built
// from, at the declaration's line (found here in the file, or given, as for companions); "" while it is private.
const LEAN_LINES = new Map();
function declLine(file, decl) {
  if (!LEAN_LINES.has(file)) {
    const p = join(ROOT, file);
    LEAN_LINES.set(file, existsSync(p) ? readFileSync(p, "utf8").split("\n") : []);
  }
  // the name as declared: the full name less the namespaces it sits in (Tables.lean declares `table.k20`), longest first
  const parts = decl.split(".");
  for (let j = 1; j < parts.length; j++) {
    const name = parts.slice(j).join(".").replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    const re = new RegExp(`^\\s*(?:@\\[[^\\]]*\\]\\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|class|instance|axiom|opaque) ${name}(?![\\w'.])`);
    const i = LEAN_LINES.get(file).findIndex((l) => re.test(l));
    if (i >= 0) return i + 1;
  }
  return null;
}
const leanSrcUrl = (file, line = null) => (REPO && file ? `${REPO}/blob/${B.version.commit}/${file}${line ? `#L${line}` : ""}` : "");
const leanSrcLink = (file, line, text = "the Lean source") => {
  const u = leanSrcUrl(file, line);
  return u ? ` <a class="lean-src" href="${esc(u)}">${text}</a>` : "";
};
const stmtBlock = (s, withDoc) => `<div class="lean-stmt" id="${leanAnchor(s.key)}"><p class="lean-proof">${proofNote(s)}${leanSrcLink(s.file, declLine(s.file, s.decl))}</p>` +
  `<pre id="${leanAnchor(s.key)}-code">${linkDecls(esc(stmtCode(s, withDoc)), s.uses, GLOSSARY_PAGE)}</pre></div>`;
// The non-generated adapter's definitions are shown once, in the glossary on /lean/ (SEO audit 2026-12-07: the same
// ~550 words folded on 105 item pages, 48–78 % of a classical entry's text). A statement links each name to it; under
// the statements one line says so.
const GLOSSARY_PAGE = "/lean/";
const GLOSSARY_ID = "glossary";
const adapterLine = (ss) => (!Object.keys(ADAPTER.decls).some((n) => ss.some((s) => s.uses?.includes(n))) ? ""
  : `<p class="legend">The linked names are defined by hand on mathlib and TauCeti, in <code>${esc(ADAPTER.file)}</code>: <a href="${GLOSSARY_PAGE}#${GLOSSARY_ID}">what the names mean</a>.</p>`);
/** The glossary on /lean/: every definition and lemma of the adapter, in file order, each name linked to its own. */
function glossaryHtml() {
  const names = Object.keys(ADAPTER.decls).sort((x, y) => (ADAPTER.decls[x].line ?? 0) - (ADAPTER.decls[y].line ?? 0));
  if (!names.length) return "";
  // every name linked, then a declaration's own name unlinked (so that `Sphere.pt` is not cut into `Sphere` and `.pt`)
  const pres = names.map((n) => `<pre id="${leanDefAnchor(n)}">${linkDecls(esc(ADAPTER.decls[n].text), names).split(`<a href="#${leanDefAnchor(n)}">${n}</a>`).join(n)}</pre>`).join("");
  return `<h2 id="${GLOSSARY_ID}">What the names mean</h2><p>The classical statements name mathlib's and TauCeti's objects through a few definitions and lemmas written by hand in ${leanSrcUrl(ADAPTER.file) ? `<a href="${esc(leanSrcUrl(ADAPTER.file))}"><code>${esc(ADAPTER.file)}</code></a>` : `<code>${esc(ADAPTER.file)}</code>`}, on mathlib and <a href="https://github.com/TauCetiProject/TauCeti">TauCeti</a> (${esc(LN.toolchain.tauceti)}). Here are all ${names.length} of them; a linked name is defined in this file, every other name comes from mathlib or TauCeti. Each statement on an item page links its names here.</p>${pres}`;
}
// A companion (SPEC §5.6): the value of a motivic statement on TauCeti's definitions, placeholder-free, with the
// helper definitions it uses from the same file.
const companionBlock = (c) => {
  const names = c.uses.map((u) => u.name);
  const helpers = c.uses.map((u) => `<pre>${esc(u.text)}</pre>`).join("");
  return `<div class="lean-stmt lean-companion" id="${companionAnchor(c.name)}"><p class="lean-proof">${proofNote({ ...c, proof: "edited" })}${leanSrcLink(c.file, c.line)}</p>` +
    `<pre>${linkDecls(esc(c.text), [])}</pre>${helpers ? `<details class="lean"><summary>${names.length === 1 ? "The definition" : `The ${names.length} definitions`} it uses: ${names.map((n) => `<code>${esc(n)}</code>`).join(", ")}</summary>${helpers}</details>` : ""}</div>`;
};
const companionsHtml = (cs) => !cs.length ? "" :
  `<h3 id="lean-companions">The value, on TauCeti's definitions</h3><p class="legend">${cs.length === 1 ? "A companion" : `${cs.length} companions`} in <code>${esc(cs[0].file)}</code>: the group this statement names, stated over a field on TauCeti's definitions, without placeholders, and proved. ${cs.length === 1 ? "It does" : "They do"} not prove the statement above, which needs 𝔸¹-homotopy theory; ${cs.length === 1 ? "it shows" : "they show"} that its value is the group the atlas writes down.</p>${cs.map(companionBlock).join("")}`;
const kindWord = (k, n) => KIND_WORDS[k][n === 1 ? 0 : 1];
// ---------- efforts (SPEC §13.17): formalizations elsewhere and computational tools ----------
const EFFORTS = B.efforts || [];
const writeLater = []; // [path under the site root, contents]: files that are not pages
const TARGETS = B.formalization_targets || [];
const EFFORTS_BY = {};
for (const ef of EFFORTS) for (const id of ef.about || []) (EFFORTS_BY[id] ||= []).push(ef);
const SYSTEM_LABEL = { lean4_mathlib: "mathlib", lean4_project: "Lean 4 project", lean3: "Lean 3", lean2_hott: "Lean 2 (HoTT)",
  coq: "Coq/Rocq", coq_hott: "Coq/Rocq HoTT library", unimath: "UniMath (Coq/Rocq)", agda_hott: "HoTT-Agda", agda_unimath: "agda-unimath",
  cubical_agda: "Cubical Agda", arend: "Arend", rzk: "Rzk", isabelle: "Isabelle/HOL", other_prover: "other prover", program: "program" };
const EFFORT_STATUS = { in_mathlib: "in mathlib", mathlib_pr_open: "pull request to mathlib open", project_in_progress: "in progress",
  project_complete: "complete", announced: "announced", available: "available", unmaintained: "not maintained", abandoned: "abandoned" };
const urlLabel = (u) => u.replace(/^https:\/\//, "").replace(/\/$/, "");
const whereHtml = (ef) => ef.where.map((w) => `<a href="${esc(w.url)}">${esc(w.label || urlLabel(w.url))}</a>` +
  (w.decls?.length ? ` <span class="legend">${w.decls.map((d) => `<code>${esc(d)}</code>`).join(", ")}</span>` : "")).join("<br>");
// Items whose value rests on the effort (`conditional_on`, SPEC §13.27), listed after those it is about.
const RESTS_ON = {};
for (const it of [...B.entries, ...B.families, ...B.rules, ...B.tables]) for (const c of it.conditional_on || []) (RESTS_ON[c] ||= []).push(it.id);
const aboutHtml = (ef) => (ef.about || []).map(itemLink).join(", ") +
  (RESTS_ON[ef.id] ? `${ef.about?.length ? "<br>" : ""}<span class="legend">Conditional on it:</span> ${RESTS_ON[ef.id].map(itemLink).join(", ")}` : "");
const effortsChecked = (efs) => `<p class="legend">Each row was checked against its sources on the date given there (${[...new Set(efs.map((ef) => ef.checked.on))].sort().map(esc).join(", ")}); what happened since may be missing. Corrections are welcome.</p>`;
const effortTable = (efs, tool = false, checked = true) => !efs.length ? "<p>None recorded yet.</p>" :
  `<div class="tablewrap"><table><thead><tr><th scope="col">${tool ? "Tool" : "Effort"}</th><th scope="col">${tool ? "Computes" : "States"}</th>` +
  `<th scope="col">${tool ? "Reached" : "System"}</th><th scope="col">Where</th><th scope="col">Who</th><th scope="col">Atlas items</th></tr></thead><tbody>${efs.map((ef) =>
    `<tr id="effort-${esc(ef.id)}"><th scope="row">${inline(ef.title, ef.id)}<br><span class="badge">${esc(EFFORT_STATUS[ef.status])}</span>${ef.unconfirmed ? ` <span class="badge" title="Some of this record could not be confirmed from its sources; see the note.">partly unconfirmed</span>` : ""}${ef.year ? ` <span class="legend">${ef.year}</span>` : ""}</th>` +
    `<td>${inline(ef.what, ef.id)}${ef.translatable ? `<br><span class="legend">To mathlib: ${esc(ef.translatable.to_mathlib)}${ef.translatable.note ? `, ${inline(ef.translatable.note, ef.id)}` : ""}</span>` : ""}` +
    `${tool && ef.extend ? `<br><span class="legend">Could give the atlas more: ${inline(ef.extend, ef.id)}</span>` : ""}${ef.note ? `<br><span class="legend">${inline(ef.note, ef.id)}</span>` : ""}</td>` +
    `<td>${tool ? `${ef.range ? inline(ef.range, ef.id) : ""}${ef.language ? `<br><span class="legend">${esc(ef.language)}${ef.license ? `, ${esc(ef.license)}` : ""}${ef.maintained === false ? ", not maintained" : ""}</span>` : ""}` : esc(SYSTEM_LABEL[ef.system])}</td>` +
    `<td>${whereHtml(ef)}</td><td>${esc((ef.people || []).join(", "))}</td><td>${aboutHtml(ef)}</td></tr>`).join("")}</tbody></table></div>` +
  (checked ? effortsChecked(efs) : "");
const STATUS_RANK = Object.keys(EFFORT_STATUS);
EFFORTS.sort((a, b) => STATUS_RANK.indexOf(a.status) - STATUS_RANK.indexOf(b.status) || (b.year || 0) - (a.year || 0));
const FORMAL = EFFORTS.filter((ef) => ef.kind === "formalization");
const LEAN4 = FORMAL.filter((ef) => ef.system === "lean4_mathlib" || ef.system === "lean4_project");
// The other proof systems in three groups, homotopy type theory first (Konrad, 2026-12-16). HoTT in Lean 2 and 3 stays
// with Lean; a system named in no group falls under "Other", so no record can be lost.
const OTHER_SYSTEMS = FORMAL.filter((ef) => !LEAN4.includes(ef));
const HOTT_SYSTEMS = ["cubical_agda", "agda_unimath", "agda_hott", "coq_hott", "unimath", "arend", "rzk"];
const IN_HOTT = OTHER_SYSTEMS.filter((ef) => HOTT_SYSTEMS.includes(ef.system));
const IN_OLD_LEAN = OTHER_SYSTEMS.filter((ef) => ["lean2_hott", "lean3"].includes(ef.system));
const IN_OTHER = OTHER_SYSTEMS.filter((ef) => !IN_HOTT.includes(ef) && !IN_OLD_LEAN.includes(ef));
const TOOLS = EFFORTS.filter((ef) => ef.kind === "tool");
// Targets for autoformalization groups: the statements, as generated, with their sources; also as JSON.
const hasDiff = TARGETS.some((t) => t.difficulty);
// A target on one cell of a table names it in its note ("The cell n1_i1 of the table."): its statement is that cell's,
// not the table's first. A target is proved when every statement it names is (the Lean audit, `#print axioms`); a proved
// target leaves the table for the line under it, since its "why" describes the state when it was chosen (UX review
// 2026-12-07: seven of eighteen targets were proved, four of them shown as the same cell).
const targetRows = TARGETS.map((t) => {
  const [, it] = kindOf(t.item);
  const all = LEAN_BY.statements[t.item] || [];
  const cell = /\bcell (n\d+_i\d+)\b/.exec(t.note || "")?.[1];
  const stmts = cell ? all.filter((s) => s.key === `${t.item}.${cell}`) : all;
  return { ...t, it, cell, stmts, proved: stmts.length > 0 && stmts.every((s) => s.audit === "proved") };
});
const openTargets = targetRows.filter((t) => !t.proved);
const provedTargets = targetRows.filter((t) => t.proved);
// a target is an item, a note or a problem (/open/#problem-…)
const PROBLEM_BY_ID = Object.fromEntries((B.problems || []).map((p) => [p.id, p]));
const targetObj = (t) => t.it || NOTES_BY_ID[t.item] || PROBLEM_BY_ID[t.item];
const TARGETS_JSON = [...openTargets, ...provedTargets].map((t) => ({
  item: t.item, title: metaText(targetObj(t)?.title || t.item),
  url: ORIGIN + (t.it ? itemUrl(t.item) : PROBLEM_BY_ID[t.item] ? `/open/#problem-${t.item}` : `/notes/#${t.item}`), status: t.it?.status,
  ...(t.cell ? { cell: t.cell } : {}), lean_proved: t.proved,
  verification: t.it?.verification?.level, why: t.why, needs: t.needs || [], difficulty: t.difficulty || null,
  lean: t.stmts.map((s) => ({ decl: s.decl, file: s.file, statement: s.head, needs_placeholders: s.needs, audit: s.audit || null, lean_proved: s.audit === "proved" })),
  sources: (targetObj(t)?.citations || []).map((c) => ({ ref: c.ref, locator: c.locator })),
}));

/** What an item's Lean statements are: declarations, file, placeholders, and the proofs where there are several. */
function leanFacts(ss, facts = "") {
  const one = ss.length === 1;
  const files = [...new Set(ss.map((s) => s.file))];
  const proofs = Object.entries(countOf(ss.map(proofLabel)));
  return `<dl class="facts">${facts}${one ? `<dt>Declaration</dt><dd><code>${esc(ss[0].decl)}</code></dd>`
    : `<dt>Declarations</dt><dd>${ss.length}, one per ${kindWord(ss[0].kind, 1)}: <code>${esc(ss[0].decl.replace(/\.[^.]*$/, ""))}.…</code></dd>`}` +
    `<dt>File</dt><dd>${files.map((f) => (leanSrcUrl(f) ? `<a href="${esc(leanSrcUrl(f))}"><code>${esc(f)}</code></a>` : `<code>${esc(f)}</code>`)).join(", ")}</dd>` +
    `<dt>Placeholders</dt><dd>${needsHtml(ss.flatMap((s) => s.needs))}</dd>` +
    // one statement: its proof line under the code says it (UX review 2026-12-07: "Proof: proved", then "✓ proved")
    `${one ? "" : `<dt>Proof</dt><dd>${proofs.map(([k, n]) => `${esc(k)}: ${n}`).join("; ")}</dd>`}</dl>`;
}
const provedOf = (ss) => ss.filter((s) => s.audit === "proved").length;
const LEAN_LEGEND = `<p class="legend">Statements generated from the data by <code>scripts/sync_lean_stubs.py</code>, proofs written by hand below them, ` +
  `all type-checked by <code>lake build</code>; “proved” is what <code>#print axioms</code> says after the build; ` +
  `see the <a href="/lean/">formalization roadmap</a>. Nothing here is proved in Lean while it depends on a placeholder or on <code>sorry</code>.</p>`;
function leanSection(id, facts = "") {
  const ss = LEAN_BY.statements[id] || [], sk = LEAN_BY.skipped[id] || [];
  const out = [];
  if (ss.length) {
    const one = ss.length === 1;
    out.push(leanFacts(ss, facts));
    const nProved = provedOf(ss);
    if (LEAN_PAGE.has(id)) {
      out.push(`<p><a href="${leanPageUrl(id)}">The ${plural(ss.length, "statement")} in Lean 4</a>, one per ${kindWord(ss[0].kind, 1)}` +
        `${nProved ? ` (${nProved === ss.length ? "all" : nProved} proved)` : ""}, are on a page of their own; each value's row above links its statement.</p>`);
    } else {
      const pres = ss.map((s) => stmtBlock(s, one)).join("");
      out.push(one ? `${pres}<p><button type="button" data-copy="${leanAnchor(ss[0].key)}-code" hidden>Copy statement</button></p>`
        : ss.length > 3 ? `<details class="lean"><summary>The ${ss.length} statements${nProved ? `, ${nProved === ss.length ? "all" : nProved} proved` : ", none proved yet"}</summary>${pres}</details>` : pres);
      out.push(adapterLine(ss));
    }
  }
  else if (facts) out.push(`<dl class="facts">${facts}</dl>`);
  out.push(companionsHtml(LEAN_BY.companions[id] || []));
  if (sk.length === 1 && sk[0].key === id) out.push(`<p>No Lean statement: ${esc(sk[0].reason)}.</p>`);
  else if (sk.length) {
    const lis = sk.map((s) => `<li>${s.key !== id ? `<code>${esc(s.key)}</code>: ` : ""}${esc(s.reason)}</li>`).join("");
    out.push(`<p>${ss.length ? `No statement for ${plural(sk.length, "cell")}:` : "No Lean statement:"}</p>` +
      (sk.length > 5 ? `<details class="lean"><summary>${sk.length} reasons</summary><ul>${lis}</ul></details>` : `<ul>${lis}</ul>`));
  }
  const efs = EFFORTS_BY[id] || [];
  if (efs.length) out.push(`<p>Formalized or computed elsewhere:</p><ul>${efs.map((ef) => `<li><a href="${ef.kind === "tool" ? "/tools/" : "/lean/"}#effort-${esc(ef.id)}">${inline(ef.title, ef.id)}</a> <span class="legend">(${esc(ef.kind === "tool" ? "program" : SYSTEM_LABEL[ef.system])}, ${esc(EFFORT_STATUS[ef.status])})</span></li>`).join("")}</ul>`);
  if (!ss.length) return `${out.join("\n") || "<p>No Lean statement.</p>"}<p class="legend">The <a href="/lean/#skipped">formalization roadmap</a> lists every item whose statement is not formalized here.</p>`;
  return `${out.join("\n")}${LEAN_LEGEND}`;
}
/** A table's Lean page: every statement, one per value, unfolded; the table's page keeps the values. */
/** "Lean 4 statements of the table X", within 70 characters where X allows: without X's closing parenthesis (the author),
 *  then shorter words, so that what tells the tables apart (the range of stems) stays. */
function leanTitle(name) {
  const bare = name.replace(/ \([^()]*\)$/, "");
  const tries = [`Lean 4 statements of the table ${name}`, `Lean 4 statements of the table ${bare}`, `Lean 4 statements: table ${bare}`, `Lean 4: table ${bare}`];
  return tries.find((x) => x.length <= 70) || shortTitle(tries.at(-1));
}
/** What the table states, in its own words, and the definitions its Lean statements use: the text that tells a table's Lean
 *  page from the others (SEO report 2026-12-09: the pages looked alike), above the facts and the code. */
function leanTableIntro(t, ss) {
  const defs = [...new Set(ss.flatMap((s) => s.uses || []))].filter((n) => ADAPTER.decls[n]).sort();
  return `<h2>What the table states</h2>\n${t.statement ? statementAnswer(t).replace('href="#citations"', `href="${itemUrl(t.id)}#citations"`) : ""}` +
    `<p>${plural(ss.length, "statement")} in Lean, one per cell of ${titleHtml(t)}, written on mathlib and TauCeti${defs.length ? `; the definitions they use: ${defs.map((n) => `<a href="${GLOSSARY_PAGE}#${leanDefAnchor(n)}"><code>${esc(n)}</code></a>`).join(", ")}` : ""}.</p>`;
}
function tableLeanPage(t) {
  const ss = LEAN_BY.statements[t.id];
  const nProved = provedOf(ss);
  const name = descText(metaText(t.title));
  const leanDesc = clip(`The ${fmtN(ss.length)} values of the table ${name} as Lean 4 theorems on mathlib and TauCeti, one per value: ${nProved ? `${nProved} proved in Lean` : "none proved in Lean yet"}.`, 165);
  page(leanPageUrl(t.id), {
    title: leanTitle(name),
    description: leanDesc,
    lastmod: itemDate(t),
    ld: pageGraph({ path: leanPageUrl(t.id), title: leanTitle(name), description: leanDesc, atlas: t.atlas, parts: [{ "@type": "WebPage", "@id": `${ORIGIN}${itemUrl(t.id)}` }],
      trail: [["Atlases", "/"], [atlasHead(t.atlas), atlasCanon(t.atlas)], [itemTitle(t), itemUrl(t.id)], ["Lean", null]],
      about: { "@type": "Thing", name: `Lean 4 statements of ${name}` } }),
    body: `<p class="legend"><a href="/">Atlases</a> › <a href="${atlasPath(t.atlas)}">${atlasTag(t.atlas, t.id)}</a> › table <a href="${itemUrl(t.id)}">${titleHtml(t)}</a> › Lean</p>
<h1>Lean 4 statements of the table ${titleHtml(t)}</h1>
<p class="lede">Each of the ${plural(ss.length, "value")} of <a href="${itemUrl(t.id)}">the table</a> as a Lean 4 theorem, generated from the data: ${nProved ? `${nProved === ss.length ? "all" : nProved} proved in Lean, ` : ""}${ss.length - nProved ? `${ss.length - nProved} with the proof not yet formalized (<code>sorry</code>)` : "none with <code>sorry</code>"}. The values themselves, with their notes and sources, are on <a href="${itemUrl(t.id)}">the table's page</a>.</p>
${leanTableIntro(t, ss)}
${leanFacts(ss)}
${adapterLine(ss)}
${ss.map((s) => stmtBlock(s, false)).join("")}
<details class="lean"><summary>How these statements are made</summary>${LEAN_LEGEND}</details>`,
  });
}

// ---------- the answer first (SEO audit 2026-12-07, second round) ----------
// An item page opened with its badges, "Add information" and the votes, a bare value and the facts; the sentence that
// says what the item states came after all that. Now: the heading, one sentence that answers (the value, its status,
// its source with the locator), then badges and facts; the controls follow the mathematics.
const STATUS_PHRASE = { proved: "proved", announced: "announced, no proof published", conditional: "proved conditionally", conjecture: "conjectured" };
/** The sources an answer names: the works cited other than as exposition or confirmation (else all), two of them with
 *  the locator of their first citation, the rest counted; "" without a citation. No final full stop. */
function answerSources(it) {
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const main = cits.filter((c) => !SRC_SKIP.has(c.role));
  const xs = (main.length ? main : cits).filter((c, i, all) => all.findIndex((x) => x.ref === c.ref) === i);
  if (!xs.length) return "";
  const one = (c) => `<a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>${c.locator ? `, ${esc(c.locator)}` : ""}`;
  return `${xs.length === 1 ? "source" : "sources"}: ${xs.slice(0, 2).map(one).join("; ")}${xs.length > 2 ? `; and ${xs.length - 2} more <a href="#citations">below</a>` : ""}`;
}
/** "Also written pi_{9,5}(S^{6,3})": the plain-text spelling of the group, as it is typed into a search box (SEO report 2026-12-09). */
const alsoWritten = (...forms) => `<p class="legend also-written">Also written ${forms.map((f) => `<code>${esc(f)}</code>`).join(", ")}.</p>`;
const answerP = (first, it) => { const src = answerSources(it); return `<p class="answer">${first}.${src ? ` ${cap(src)}.` : ""}</p>${it.group_tex ? alsoWritten(asciiTex(it.group_tex)) : ""}`; };
/** An entry's answer: "π₆₁ˢ = 0, proved. Sources: …", or what is known of an open group. */
function entryAnswer(e) {
  const g = `<a href="${cellUrl(e.atlas, e.page, e.target || {}, e.source)}">${tex(e.group_tex, false, e.id)}</a>`;
  if (e.status === "open_unknown" || BOUND_ONLY.has(e.id)) {
    const b = e.value?.bounds;
    return answerP(`${g}${esc(overBase(e))}: ${BOUND_ONLY.has(e.id) ? "a bound only" : "open"}${b ? `; ${boundsHtml(b, e.id)}` : ""}`, e);
  }
  const loc = e.localization || bases[e.base.id]?.localization;
  const lw = loc && LOC_WORD[loc.kind] ? ` (${esc(LOC_WORD[loc.kind](loc))})` : "";
  return answerP(`${g} = <span class="answer-value">${tex(e.rendered.latex, false, e.id)}</span>${esc(overBase(e))}${lw}, ${STATUS_PHRASE[e.status]}`, e);
}
/** A family's or rule's answer: the first sentence of its statement, and its sources. */
const statementAnswer = (it) => answerP(inline(splitFirstSentence(it.statement)[0].replace(/\.$/, ""), it.id), it);

for (const e of B.entries) {
  const a = atlases[e.atlas];
  const lean = e.lean || { status: "none" };
  // An entry may also record how far a human formalization has got (lean.status) and the notions it names.
  const leanBox = leanSection(e.id, lean.status === "none" ? "" : `<dt>Formalization status</dt><dd>${esc(lean.status)}</dd>` +
    `<dt>Missing mathlib notions</dt><dd>${(lean.mathlib_targets || []).map((t) => `<a href="/lean/#t-${t}"><code>${esc(t)}</code></a>`).join(", ") || "none"}</dd>`);
  const own = (e.implications || []).map((im) => `<li><strong>${esc(plainLabel(maps[im.via].label))}</strong>${im.at_base ? ` over ${baseLabel(im.at_base)}` : ""}: ${PROP_LABEL[im.property]}${esc(afterParen(im))}${im.note ? ` — ${inline(im.note, e.id)}` : ""}${im.citations?.length ? citeList(im.citations, e.id) : ""}</li>`).join("");
  const body = `${crumb(e, "entry")}
<h1>${itemH1(e, "entry")}</h1>
${supersededBanner(e)}${entryAnswer(e)}
<p>${itemBadge(e)} ${verifBadge(e.verification)}${leanBadge(e.id)}${levelBadge(e)} <span class="badge">${esc(e.regime)}</span></p>
${valueBlock(e, e.rendered, true)}
<dl class="facts"><dt>Base</dt><dd>${baseFacts(e)}</dd><dt>Coordinates</dt><dd>${(({ coords, cx }) => `${coords}${cx ? ` <span class="legend">(${cx})</span>` : ""}`)(coordsOf(a, e))}</dd>
<dt>Group</dt><dd>${esc(e.group_kind.replace("_", " "))}</dd><dt>Added</dt><dd>${esc(e.added)}</dd>${verifNote(e)}</dl>
<h2>Statement</h2><p>${inline(e.statement, e.id)}</p>
${e.sketch ? `<h2>Sketch</h2><p>${inline(e.sketch, e.id)}</p>` : ""}
${relatedList(e)}
<h2 id="citations">Citations</h2>${citeList(e.citations, e.id)}
<h2>Techniques</h2>${techList(e.techniques)}
<h2>In the other atlases</h2>
${own ? `<p>Recorded for this entry:</p><ul>${own}</ul>` : ""}
${linksHtml(e.links, e.id)}
${actions(e)}
<h2 id="lean">Lean</h2>${leanBox}
${citeBox(e)}`;
  page(`${atlasPath(e.atlas)}e/${e.id}/`, { ...itemMeta(e, "entry"), body, script: true });
}

for (const f of B.families) {
  const a = atlases[f.atlas];
  const byPage = {};
  for (const c of f.cells) (byPage[c.page] ??= []).push(c);
  const exprs = (o) => Object.entries(o || {}).map(([k, x]) => `${k} = ${x}`).join(", ");
  const body = `${crumb(f, "family")}<h1>${itemH1(f, "parameterized result")}</h1>
${statementAnswer(f)}
<p>${itemBadge(f)} ${verifBadge(f.verification)}${leanBadge(f.id)}${levelBadge(f)}</p>
<dl class="facts"><dt>Parameters</dt><dd><code>${esc(f.params.join(", "))}</code> with <code>${esc(f.where)}</code></dd>
<dt>Cells</dt><dd>${f.target ? `target <code>${esc(exprs(f.target))}</code>, ` : ""}source <code>${esc(exprs(f.source))}</code></dd>
<dt>Base</dt><dd>${baseFacts(f)}</dd>${f.value.bounds ? `<dt>Known on each cell</dt><dd>${boundsHtml(f.value.bounds, f.id, true)} <span class="legend">(@{…} is evaluated per cell; the drawer shows the result)</span></dd>` : ""}${verifNote(f)}</dl>
<h2>Statement</h2><p>${inline(f.statement, f.id)}</p>${f.sketch ? `<h2>Sketch</h2><p>${inline(f.sketch, f.id)}</p>` : ""}
<h2 id="citations">Citations</h2>${citeList(f.citations, f.id)}<h2>Techniques</h2>${techList(f.techniques)}
<h2>Cells shown (${f.cells.length})</h2><div class="tablewrap"><table><tbody>${Object.entries(byPage).map(([pk, cs]) =>
    `<tr><td><a href="${pageUrl(f.atlas, pk)}">${a.paged ? tex(a.pages.find((p) => p.key === pk)?.sphere_tex || "", false, f.id) : inline(a.label, f.id)}</a></td><td>${cs.map((c) =>
      `<a href="${cellUrl(f.atlas, pk, c.target, c.source)}">${tex(c.latex, false, f.id)}</a>`).join(", ")}</td></tr>`).join("")}</tbody></table></div>
${actions(f, false)}
<h2 id="lean">Lean</h2>${leanSection(f.id)}
${citeBox(f)}`;
  page(`${atlasPath(f.atlas)}f/${f.id}/`, { ...itemMeta(f, "family"), body, script: true });
}

/** A table's answer: how many groups it gives, over which indices, laid out how, from which source. */
function tableAnswer(t, matrix) {
  const a = atlases[t.atlas], cs = t.cells_rendered, sk = a.source_keys, tk = a.target_keys;
  const span = (v, xs) => { const lo = Math.min(...xs), hi = Math.max(...xs); return lo === hi ? `${v} = ${minus(lo)}` : `${v} from ${minus(lo)} to ${minus(hi)}`; };
  const scope = !cs.length ? "" : sk.length === 1 && tk.length === 1
    ? `, for ${span(tk[0], cs.map((c) => c.target[tk[0]]))} and stems ${span("k", cs.map((c) => c.source[sk[0]] - c.target[tk[0]]))}`
    : sk.length === 1 && !tk.length ? `, in stems ${span(sk[0], cs.map((c) => c.source[sk[0]]))}` : "";
  const st = BOUND_ONLY.has(t.id) ? ", bounds only" : t.status !== "proved" && STATUS_PHRASE[t.status] ? `, ${STATUS_PHRASE[t.status]}` : "";
  return answerP(`This table gives ${fmtN(cs.length)} ${esc(atlasWords(t.atlas))} homotopy group${cs.length === 1 ? "" : "s"} of spheres${scope}${st}, ` +
    `${matrix ? "laid out as in its source" : "as its source gives them"}`, t);
}
/** A table's values laid out as the source lays them out (SEO audit 2026-12-07: Toda's 222 values sat in one column,
 *  under the statement and above 222 Lean theorems): spheres with rows n and columns k = i − n, as Toda's tables;
 *  stable stems in one row, columns k (Konrad, 2026-12-08: rows of ten were confusing). Each value links to its row in the list below (note, sources, Lean).
 *  "" for a table of another shape (two target or source indices). */
function valuesMatrix(t) {
  const a = atlases[t.atlas];
  const cs = t.cells_rendered;
  const sk = a.source_keys[0], tk = a.target_keys[0];
  if (a.source_keys.length !== 1 || a.target_keys.length > 1 || !cs.length) return "";
  // the indices the table has, in order (the odd spheres of a p-primary table, the stems k ≡ 0, 1 mod 4 of Toda 2003)
  const range = (xs) => [...new Set(xs)].sort((x, y) => x - y);
  // [row, column] of a cell, the row and column labels, the corner, the caption
  const [pos, rows, cols, corner, caption] = tk
    ? [(c) => [c.target[tk], c.source[sk] - c.target[tk]], range(cs.map((c) => c.target[tk])), range(cs.map((c) => c.source[sk] - c.target[tk])),
      `${tk} \\ k`, `Rows: the sphere dimension ${tk}; columns: the stem k = ${sk} − ${tk}; each cell is π<sub>${tk}+k</sub>(S<sup>${tk}</sup>).`]
    : [(c) => [0, c.source[sk]], [0], range(cs.map((c) => c.source[sk])), sk, `Columns: the stem ${sk}; each cell is π<sup>s</sup><sub>${sk}</sub>.`];
  const at = new Map(cs.map((c) => [pos(c).join(","), c]));
  const head = cols.map((k) => `<th scope="col">${minus(k)}</th>`).join("");
  const body = rows.map((r) => `<tr><th scope="row">${tk ? minus(r) : `π<sup>s</sup><sub>${sk}</sub>`}</th>${cols.map((k) => {
    const c = at.get(`${r},${k}`);
    // the value as text and a small link to its row (SEO audit 2026-12-07, second round: a grid of links only was dropped
    // by text extraction as link-dense, and with it every value); the link is named by its group
    return c ? `<td>${tex(c.latex, false, t.id)}<a class="to-row" href="#cell-${cellId(c.target, c.source, a)}" aria-label="${esc(plainLabel(c.group_tex))}: note, sources, Lean">↓</a></td>` : "<td></td>";
  }).join("")}</tr>`).join("");
  return `<div class="tablewrap"><table class="values-matrix"><caption class="legend">${caption} The arrow beside each value leads to its row in the list below, with its note, sources and Lean statement.</caption>` +
    `<thead><tr><th scope="col">${esc(corner)}</th>${head}</tr></thead><tbody>${body}</tbody></table></div>`;
}

for (const t of B.tables) {
  // Each value links to its Lean statement (on the table's Lean page), or says why it has none.
  const cellStmt = (c) => (LEAN_BY.statements[t.id] || []).find((s) => sameIdx(s.cell.target, c.target) && sameIdx(s.cell.source, c.source));
  const matrix = valuesMatrix(t);
  const cellLean = (c) => { const s = cellStmt(c); return s ? `<a href="${leanHref(t.id, leanAnchor(s.key))}" title="${esc(s.decl)}"${s.audit === "proved" ? ' class="lean-ok"' : ""}>${esc(proofShort(s))}</a>` : `<span class="legend">no statement</span>`; };
  // the heading, one sentence, the values; badges and facts after them (SEO audit 2026-12-07, second round)
  const body = `${crumb(t, "table")}<h1>${itemH1(t, "table")}</h1>
${tableAnswer(t, !!matrix)}
${matrix ? `<h2 id="values">Values</h2>${matrix}` : ""}
<p>${itemBadge(t)} ${verifBadge(t.verification)}${leanBadge(t.id)}</p>
<dl class="facts"><dt>Base</dt><dd>${baseFacts(t)}</dd><dt>Cells</dt><dd>${t.cells.length}</dd>${verifNote(t)}</dl>
<h2>Statement</h2><p>${inline(t.statement, t.id)}</p>
<h2 id="citations">Citations</h2>${citeList(t.citations, t.id)}
<h2>${matrix ? "Each value: note, sources, Lean" : "Values"}</h2><p class="legend">Each value can be confirmed or doubted on its own. Under each group, the cell's id (as in <code>#cell=</code> of its address).</p><div class="tablewrap"><table><thead><tr><th>Group</th><th>Value</th><th>Note</th><th>Lean</th><th>Experts</th></tr></thead><tbody>${t.cells_rendered.map((c, i) =>
    `<tr id="cell-${cellId(c.target, c.source, atlases[t.atlas])}"><td><a href="${cellUrl(t.atlas, c.page, c.target, c.source)}">${tex(c.group_tex, false, t.id)}</a><br><code class="item-id">${esc(cellId(c.target, c.source, atlases[t.atlas]))}</code></td><td>${tex(c.latex, false, t.id)}</td><td>${t.cells[i].note ? inline(t.cells[i].note, t.id) : ""}${t.cells[i].value.bounds ? `${t.cells[i].note ? "<br>" : ""}Known: ${boundsHtml(t.cells[i].value.bounds, t.id)}` : ""}${t.cells[i].citations ? `${t.cells[i].note || t.cells[i].value.bounds ? "<br>" : ""}Sources: ${citeInline(t.cells[i].citations, t.id)}` : ""}</td><td>${cellLean(c)}</td><td>${votes(`${t.id}#${cellId(c.target, c.source, atlases[t.atlas])}`)}</td></tr>`).join("")}</tbody></table></div>
${actions(t, false)}
<h2 id="lean">Lean</h2>${leanSection(t.id)}
${citeBox(t)}`;
  page(`${atlasPath(t.atlas)}t/${t.id}/`, { ...itemMeta(t, "table"), body, script: true });
  if (LEAN_PAGE.has(t.id)) tableLeanPage(t);
}

/** What a base rule does (SPEC §13.29), as HTML: from which base, at which localization, how the values arrive. */
function baseRuleFacts(r) {
  const lm = locMark(r.localization);
  const at = r.localization.at, eta = !!r.localization.eta;
  const lw = eta ? `(${at},η)-complete` : `${at}-complete`;
  return `from ${baseLabel(r.from_base)}: each ${lw} value known there` +
    (eta ? `, and each ${at}-complete one where Hu–Kriz–Ormsby make the two completions the same (base requirement “${at === 2 ? "hko_eta_2" : "hko_eta_odd"}”)` : "") +
    `, and each integral value that is a finitely generated group, completed at ${at}${eta ? " (on such a base only: the atlas never computes a completion at η)" : ""}, ` +
    `goes to the base below, marked ↔ and ${esc(lm.m)}, with the weaker status and verification of the value and of this rule and with the rule's hypotheses on the base. ` +
    "Where that base has its own value at this localization, nothing is carried (the validator compares the two, W065).";
}
/** Up to 12 of the cells a base rule filled, as links into the explorer, and how many more (SPEC §13.29). */
function baseRuleCells(r) {
  const cs = r.cells_carried || [];
  if (!cs.length) return "";
  const a = atlases[r.atlas];
  const shown = cs.slice(0, 12).map((c) => `<a href="${pageUrl(r.atlas, c.page)}?base=${encodeURIComponent(r.base.id)}#cell=${cellId(c.target, c.source, a)}">${tex(c.group_tex, false, r.id)}</a>`).join(", ");
  return `: ${shown}${cs.length > 12 ? ` and ${cs.length - 12} more` : ""}`;
}
/** What an exponent rule says (SPEC §2.4.1), as HTML: "3^e kills the 3-primary part, e = n - 1". */
function exponentFacts(r) {
  const x = r.exponent;
  if (x.bound === "unnamed") {
    const dep = (x.depends_on || []).map((n) => `<code>${esc(n)}</code>`).join(", ");
    return `some number ${tex("N", false, r.id)}${dep ? `, depending only on ${dep}` : ""} and the same for every base, annihilates each group: the groups are torsion, with a bound the source does not name` +
      `${x.note ? `. ${inline(x.note, r.id)}` : ""}`;
  }
  const p = typeof x.prime === "number" ? String(x.prime) : "p";
  const which = x.prime === "odd" ? ", for every odd prime p" : x.prime === "all" ? ", for every prime p" : "";
  const e = typeof x.power === "number" ? String(x.power) : "e";
  return `${tex(`${p}^{${e}}`, false, r.id)} annihilates the ${esc(p)}-primary part of each group${which}` +
    `${typeof x.power === "number" ? "" : `, with <code>e = ${esc(x.power)}</code>`}${x.note ? `. ${inline(x.note, r.id)}` : ""}`;
}
for (const r of B.rules) {
  const body = `${crumb(r, `rule (${esc(r.kind)})`)}<h1>${itemH1(r, "rule")}</h1>
${statementAnswer(r)}
<p>${statusBadge(r.status)} ${verifBadge(r.verification)}${leanBadge(r.id)}</p>
<dl class="facts"><dt>Applies where</dt><dd>${r.where ? `<code>${esc(r.where)}</code>` : "every cell of the atlas"}${r.between ? ` between ${r.between.map((s) => tex(Object.keys(s).length === 1 ? `S^{${Object.values(s)[0]}}` : `S^{${s.p},${s.q}}`, false, r.id)).join(" and ")}` : ""}</dd>
${r.exponent ? `<dt>Exponent</dt><dd>${exponentFacts(r)}</dd>` : ""}
${r.sum_tex ? `<dt>Each cell</dt><dd>${tex(r.sum_tex, false, r.id)}</dd>` : ""}
${r.from_base ? `<dt>Carries values</dt><dd>${baseRuleFacts(r)}</dd>` : ""}
<dt>${r.from_base ? "To the base" : "Base"}</dt><dd>${baseFacts(r)}</dd><dt>${r.exponent ? "Cells in its region" : r.from_base ? "Values carried" : "Cells produced"}</dt><dd>${r.cell_count}${r.from_base ? baseRuleCells(r) : ""}</dd>${verifNote(r)}</dl>
<h2>Statement</h2><p>${inline(r.statement, r.id)}</p>${r.sketch ? `<h2>Sketch</h2><p>${inline(r.sketch, r.id)}</p>` : ""}
<h2 id="citations">Citations</h2>${citeList(r.citations, r.id)}<h2>Techniques</h2>${techList(r.techniques)}
${actions(r, false)}
<h2 id="lean">Lean</h2>${leanSection(r.id)}${citeBox(r)}`;
  page(`${atlasPath(r.atlas)}r/${r.id}/`, { ...itemMeta(r, "rule"), body, script: true });
}

// ---------- group pages (written here, after the item pages they link; addresses above, before the explorer) ----------
// Plain HTML, no script: a table with one row per value, its status and its source, and the sources in full below it.
/** The item a value comes from: a value carried along a map rule names the item it was carried from. */
const valueItem = (cand) => (cand.origin === "transport" && cand.root && kindOf(cand.root)[1] ? cand.root : cand.origin_id);
const citeShort = (c) => `${esc(shortRef(refs[c.ref]))}${c.locator ? `, ${esc(c.locator)}` : ""}`;
/**
 * A value's source on one line, with its locator where the data fixes it: the cell's own citations; else the item's
 * first citation (an entry, a family and a rule are about every cell they give); for a table, whose citations may each
 * cover a part of it, the one it was transcribed from, if it is just one, else its works (the locators are in the
 * Sources list below, which the line links). `used` collects the items for that list.
 */
function valueSource(cand, used) {
  if (cand.citations?.length) return citeInline(cand.citations, cand.origin_id);
  const id = valueItem(cand);
  const [kind, it] = kindOf(id);
  if (!it) return itemLink(id);
  used.add(id);
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const main = cits.filter((c) => !SRC_SKIP.has(c.role));
  const tr = cits.filter((c) => c.role === "transcribed_from");
  const one = kind !== "table" ? main[0] || cits[0] : cits.length === 1 ? cits[0] : tr.length === 1 ? tr[0] : null;
  const text = one ? citeShort(one) : [...new Set((main.length ? main : cits).map((c) => shortRef(refs[c.ref])))].slice(0, 3).map(esc).join("; ");
  const via = cand.origin === "transport" && id !== cand.origin_id ? ` <span class="legend">(carried along ${itemLink(cand.origin_id)})</span>` : "";
  return `<a href="#src-${esc(id)}">${text || "no citation"}</a>${via}`;
}
/** "contains ℤ/1365 = ℤ/3 ⊕ ℤ/5 ⊕ ℤ/7 ⊕ ℤ/13 (the bounds of 4 results together)" (audit B2); the results are in Sources. */
const combinedHtml = (cb, where, listed) => `contains ${tex(cb.latex, false, where)} = ${tex(cb.parts, false, where)} ` +
  `<span class="legend">(the bounds of ${cb.by.length} results together${listed ? ", see Sources" : ""})</span>`;
/** The value as HTML: open values say "unknown" and what is known; a localized one says which localization it is. c, used:
 *  the cell, to combine the bounds of its open values (combinedBound), and the page's Sources, to list their results. */
function groupValueHtml(v, where, c = null, used = null) {
  const { x, cand } = v;
  const unknown = x.status === "open_unknown" && x.plain.trim() === "?";
  let h = unknown ? "unknown" : tex(x.latex, false, where);
  const cb = c && v.key === "Z" ? combinedBound(c, v.base) : null;
  if (cb && used) for (const id of cb.by) if (allItems[id]) used.add(id);
  const b = absorbed(cand.bounds, cb) || {};
  const extra = cb ? [combinedHtml(cb, where, !!used)] : [];
  if (b.nonzero || b.contains?.length || b.surjects_onto?.length || extra.length) h += `; ${boundsHtml(b, cand.origin_id, false, extra)}`;
  const lm = locMark(v.loc);
  if (lm) h = `<span class="legend" title="${esc(lm.w)}">${lm.k === "completion" ? `${lm.at}-complete (${lm.m})` : lm.k === "rationalization" ? "rationally (⊗ ℚ)" : "characteristic inverted"}:</span> ${h}`;
  return h;
}
/** Status, verification (as the item has it, so that its date and checker show), proved in Lean for this very value. */
function groupStatusHtml(a, c, v) {
  const [, it] = kindOf(valueItem(v.cand));
  // without the note, which the Sources list below carries once per result (a row each made a sphere's page 200 kB)
  const vf = it?.verification?.level === v.x.verification ? { ...it.verification, note: "" } : { level: v.x.verification };
  const lq = leanOf(a, c, v.cand).lq;
  return `${statusBadge(v.x.status)} ${verifBadge(vf)}${lq ? ` <a class="badge lean_proved" href="${leanHref(v.cand.origin_id, lq)}" title="This value's own Lean statement is proved, with no sorry and no placeholder.">proved in Lean</a>` : ""}`;
}
/** Rows of one group: the group cell (rowspan) on the first, then value, status, source on each. */
function groupRows(a, c, vals, lead, used, rowId) {
  const where = `group page ${a.id}`;
  if (!vals.length) return `<tr id="${rowId}">${lead(1)}<td>nothing catalogued yet</td><td></td><td></td></tr>`;
  return vals.map((v, j) => `<tr${j ? "" : ` id="${rowId}"`}>${j ? "" : lead(vals.length)}<td>${groupValueHtml(v, where, c, used)}</td><td>${groupStatusHtml(a, c, v)}</td><td>${valueSource(v.cand, used)}</td></tr>`).join("");
}
/** The Sources list: every item a value on the page comes from, with all its citations and their locators. */
function groupSources(used) {
  if (!used.size) return "";
  const lis = [...used].sort().map((id) => {
    const [, it] = kindOf(id);
    const cits = (it.citations || []).filter((c) => refs[c.ref]);
    return `<li id="src-${esc(id)}">${itemLink(id)} ${verifBadge(it.verification)}<ul>${cits.map((c) => `<li><a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>` +
      `${c.locator ? `, ${esc(c.locator)}` : ""}${citeRole(c)}</li>`).join("") || "<li>No citation.</li>"}</ul></li>`;
  }).join("");
  return `<h2 id="sources">Sources</h2><p class="legend">The results the values come from, each with its citations and the locator of the statement (theorem, table, page). ` +
    `Open a result for its statement, its Lean statement and how to cite it.</p><ul class="cites">${lis}</ul>`;
}
const valuePlain = (v) => (v.x.status === "open_unknown" && v.x.plain.trim() === "?" ? null : plainLabel(v.x.latex));
const unverifiedMark = (v) => (v.x.verification === "unverified" ? " (unverified)" : "");
const KNOWN_WORDS = { integral: "known integrally", local: "known only at some primes", rational: "known only rationally", open: "open, with what is known", none: "not catalogued yet" };
const knownLine = (all) => {
  const n = countOf(all.map(knownKind));
  return Object.keys(KNOWN_WORDS).filter((k) => n[k]).map((k) => `${n[k]} ${KNOWN_WORDS[k]}`).join(", ");
};
const GRID_NOTE = (a) => `<p>The same values in the <a href="${atlasPath(a.id)}">grid of the ${esc(atlasWords(a.id))} atlas</a>: each group above links its cell, ` +
  `which also shows what the maps to the other atlases say and how to cite the cell. <a href="/conventions/">Conventions</a> explains the indexing, the marks and the status words.</p>`;
const vanishing = rules.classical_vanishing;

// The stories of a sphere (notes whose `about` names the sphere and no cell, 2026-12-10), and where the sphere goes under the maps.
// S⁰ has no page of its own (the grid starts at S¹): its story is shown on the page of the first sphere.
const sphereNotes = (atlas, target) => NOTES.filter((n) => n.about.some((c) => c.atlas === atlas && !c.source && sameIdx(c.target, target)));
const SPHERE_LINK_WORDS = {
  complex_betti: ["Complex realization: S<sup>p,q</sup> ↦ S<sup>p</sup>", "from"],
  real_betti: ["Real realization: S<sup>p,q</sup> ↦ S<sup>p−q</sup>", "from"],
  c2_betti: ["C₂-realization: the motivic sphere S<sup>p,q</sup> gives the C₂-sphere S<sup>p,q</sup>", "from"],
  fixed_points: ["Fixed points: S<sup>p,q</sup> ↦ S<sup>p−q</sup>", "from"],
  underlying: ["Underlying space: S<sup>p,q</sup> ↦ S<sup>p</sup>", "from"],
};
const sphereLabel = (aid, key) => {
  const pg = atlases[aid].pages.find((p) => p.key === key);
  const t = pg?.target || {};
  return "p" in t ? `S<sup>${t.p},${t.q}</sup>` : `S<sup>${t.n}</sup>`;
};
/** "In the other atlases" of a sphere: the spheres that map to it (links by the maps of the atlas) and where it goes, as a list. */
function sphereLinksHtml(aid, key) {
  const rows = [];
  const incoming = {};
  for (const l of B.sphere_links || []) if (l.to === aid && l.to_key === key && l.from !== aid) (incoming[l.map] ??= []).push(l);
  for (const [mid, ls] of Object.entries(incoming)) {
    const m = V.maps.find((x) => x.id === mid);
    const words = SPHERE_LINK_WORDS[m.kind];
    if (!words) continue;
    rows.push(`<li>${words[0]}: <span class="legend">${atlasTag(m.from)}</span> ` +
      ls.map((l) => `<a href="${pageUrl(l.from, l.from_key)}">${sphereLabel(l.from, l.from_key)}</a>`).join(" · ") + `</li>`);
  }
  for (const l of (B.sphere_links || []).filter((x) => x.from === aid && x.from_key === key && x.to_key === null)) {
    const m = V.maps.find((x) => x.id === l.map);
    if (m.kind !== "stabilization") continue;
    rows.push(`<li>Stabilization: the stable groups of this sphere are those of the sphere spectrum, in the <a href="${atlasPath(l.to)}">${esc(atlasWords(l.to))} atlas</a>` +
      `${aid === GU.id ? ` (π<sub>n+k</sub>(S<sup>n</sup>) → π<sub>k</sub><sup>s</sup> is an isomorphism for k &lt; n − 1)` : ""}.</li>`);
  }
  return rows.length ? `<h2 id="other-atlases">In the other atlases</h2><p class="legend">The maps between the atlases carry this sphere to these spheres; the groups at each end are linked by the same maps cell by cell, in the <a href="/maps/">atlas of maps</a>.</p><ul>${rows.join("")}</ul>` : "";
}
const sphereStoriesHtml = (n) => {
  const here = sphereNotes(GU.id, { n });
  const before = n === SPHERE_NS[0] ? NOTES.filter((x) => x.about.some((c) => c.atlas === GU.id && !c.source && c.target && c.target.n < n)) : [];
  const ns = [...before, ...here];
  return ns.length ? `<h2 id="about-sphere">About S<sup>${n}</sup></h2>${ns.map((x) => `<section class="note">${noteBody(x)}</section>`).join("")}` : "";
};

const groupPageCounts = { sphere: 0, stem: 0, noindex: 0 };
for (const n of SPHERE_NS) {
  const a = GU;
  const used = new Set();
  const rows = SPHERE_CELLS.get(n).map((c) => ({ c, i: c.source.i, k: c.source.i - n, vals: cellValues(c, a.bases, BASE_LOC) }));
  const thin = thinPage(rows.map((r) => r.vals));
  const S = `S${supNum(n)}`;
  const kMax = rows.at(-1).k;
  const lead = (r) => (span) => `<th scope="row"${span > 1 ? ` rowspan="${span}"` : ""}>${r.k}</th><td${span > 1 ? ` rowspan="${span}"` : ""}><a href="${cellUrl(a.id, null, r.c.target, r.c.source)}">π<sub>${r.i}</sub>(S<sup>${n}</sup>)</a>` +
    `${r.k <= n - 2 && stemUrl(r.k) ? `<br><span class="legend">stable: <a href="${stemUrl(r.k)}">π<sub>${r.k}</sub><sup>s</sup></a></span>` : ""}</td>`;
  const body_rows = rows.map((r) => groupRows(a, r.c, r.vals, lead(r), used, `pi-${r.i}`)).join("\n");
  const known = rows.filter((r) => knownKind(r.vals) === "integral").map((r) => [r, r.vals[0]]);
  const said = known.slice(0, 5).map(([r, v]) => `π${subNum(r.i)}(${S}) = ${valuePlain(v)}${unverifiedMark(v)}`);
  const zero = vanishing && n > 1 ? `<a href="${itemUrl(vanishing.id)}">π<sub>i</sub>(${S}) = 0 for i &lt; ${n}</a>` : "";
  const lede = `${said.length ? `${esc(said.join(", "))}${zero ? `, and ${zero}` : ""}. ` : zero ? `${zero}. ` : ""}` +
    `Below, every group π<sub>${n}+k</sub>(${S}) the atlas has, for k = 0 to ${kMax}: its value, its status and its source, down to the theorem or table.`;
  const desc = fitList(`Homotopy groups of ${sphereWords(n)}: `, known.map(([r, v]) => `π${subNum(r.i)}(${S}) = ${valuePlain(v)}`),
    `${known.length ? "" : "what is known of each group"}; each with status and source.`, 165);
  const sTitle = `π_{${n}+k}(${S}): homotopy groups of ${sphereWords(n)}`, sDesc = desc.length >= 50 ? desc : `${desc} The ${esc(atlasWords(a.id))} atlas.`;
  page(sphereUrl(n), {
    title: sTitle,
    description: sDesc,
    noindex: thin,
    ld: pageGraph({ path: sphereUrl(n), title: sTitle, description: sDesc, atlas: a.id, trail: [["Atlases", "/"], [atlasHead(a.id), atlasCanon(a.id)], [`Homotopy groups of ${S}`, null]],
      about: { "@type": "Thing", name: `homotopy groups of ${sphereWords(n)}`, alternateName: [`pi_{${n}+k}(S^${n})`, `pi_k(S^${n})`] } }),
    body: `<p class="legend"><a href="/">Atlases</a> › <a href="${atlasPath(a.id)}">${atlasTag(a.id)}</a> › by sphere</p>
<h1>π<sub>${n}+k</sub>(S<sup>${n}</sup>): homotopy groups of ${sphereWords(n)}</h1>
<p class="lede">${lede}</p>
${alsoWritten(`pi_{${n}+k}(S^${n})`)}
${sphereStoriesHtml(n)}
<p>Of these ${rows.length} groups: ${esc(knownLine(rows.map((r) => r.vals)))}.${thin ? " Nothing is catalogued for this sphere beyond the vanishing range yet." : ""}</p>
<div class="tablewrap"><table class="groups"><caption class="legend">k: the stem, i = ${n} + k. A value marked p-complete is the group after completion at p (for a finite group its p-primary part), not the group itself. Each group links its cell in the grid.</caption>
<thead><tr><th scope="col">k</th><th scope="col">Group</th><th scope="col">Value</th><th scope="col">Status</th><th scope="col">Source</th></tr></thead><tbody>
${body_rows}
</tbody></table></div>
${groupSources(used)}
${GRID_NOTE(a)}
${sphereLinksHtml(a.id, String(n))}
<p>Other spheres: ${SPHERE_NS.map((m) => (m === n ? `<strong>S<sup>${m}</sup></strong>` : `<a href="${sphereUrl(m)}">S<sup>${m}</sup></a>`)).join(" · ")}</p>`,
  });
  groupPageCounts.sphere++;
  if (thin) groupPageCounts.noindex++;
}

/** The entries about a stem, as a list: the current ones first (integral, then at a prime), then the superseded ones,
 *  each with what it states, its status and, if superseded, the entry that replaces it. */
function stemEntriesHtml(k) {
  const es = [...(STEM_ENTRIES.get(k) || [])].sort((x, y) => !!SUPERSEDED_BY[x.id] - !!SUPERSEDED_BY[y.id] ||
    GS.bases.indexOf(x.base.id) - GS.bases.indexOf(y.base.id) || x.id.localeCompare(y.id));
  if (!es.length) return "";
  const li = (e) => {
    const st = valueStmt(e, overBase(e)), sup = SUPERSEDED_BY[e.id];
    return `<li><a href="${itemUrl(e.id)}">${titleHtml(e)}</a>${st ? `: ${esc(st)}` : ""} <span class="legend">(${baseLabel(e.base.id)})</span> ${itemBadge(e)}` +
      `${sup ? ` <span class="badge superseded-badge">superseded</span> by <a href="${itemUrl(sup)}">${entryName(entries[sup])}</a>` : ""}</li>`;
  };
  return `<h2 id="entries">Entries about this stem</h2><p>The atlas's own ${es.length === 1 ? "entry" : `${es.length} entries`} for π<sub>${k}</sub><sup>s</sup>, each with its statement, citations and Lean statement; a superseded one is kept with a pointer to the entry that replaces it.</p><ul class="stem-entries">${es.map(li).join("")}</ul>`;
}
for (const [k, c] of STEM_CELLS) {
  const a = GS;
  const used = new Set();
  const vals = cellValues(c, a.bases, BASE_LOC);
  const thin = thinPage([vals]);
  const P = `π${subNum(k)}ˢ`;
  const z = vals.find((v) => v.key === "Z" && v.x.status === "proved");
  const lead = (span) => `<td${span > 1 ? ` rowspan="${span}"` : ""}><a href="${cellUrl(a.id, null, c.target || {}, c.source)}">π<sub>${k}</sub><sup>s</sup></a></td>`;
  const table = groupRows(a, c, vals, lead, used, `pi-s-${k}`);
  // the unstable groups of this stem, up to the first sphere in the stable range (Freudenthal: n ≥ k + 2)
  const unstable = GU ? SPHERE_NS.filter((n) => n <= k + 2).map((n) => [n, (SPHERE_CELLS.get(n) || []).find((x) => x.source.i - n === k)]).filter(([, x]) => x) : [];
  const uRows = unstable.map(([n, x]) => {
    const v = cellValues(x, GU.bases, BASE_LOC)[0];
    return `<tr><th scope="row">${n}</th><td><a href="${sphereUrl(n)}#pi-${n + k}">π<sub>${n + k}</sub>(S<sup>${n}</sup>)</a></td><td>${v ? groupValueHtml(v, `group page ${GU.id}`, x) : "nothing catalogued yet"}</td>` +
      `<td>${v ? groupStatusHtml(GU, x, v) : ""}</td></tr>`;
  }).join("");
  const freud = mapRules.freudenthal_iso;
  const stable = `${P} = π<sub>n+${k}</sub>(S<sup>n</sup>) for every n ≥ ${k + 2}${freud ? ` (<a href="/maps/#rule-${freud.id}">Freudenthal suspension</a>)` : ""}`;
  const srcText = (v) => { const [, it] = kindOf(valueItem(v.cand)); const c0 = (v.cand.citations || it?.citations || []).find((x) => refs[x.ref]); return c0 ? shortRef(refs[c0.ref]) : ""; };
  const lede = z ? `${esc(`${P} = ${valuePlain(z)}`)}${esc(unverifiedMark(z))}: the ${ordinal(k)} stable homotopy group of spheres, ${STATUS_LABEL[z.x.status]}${srcText(z) ? ` (${esc(srcText(z))})` : ""}; ${stable}.`
    : `The atlas does not have ${esc(P)}, the ${ordinal(k)} stable homotopy group of spheres, as an integral group; below is what it has${vals.length ? "" : ": nothing yet"}. ${stable}.`;
  const parts = vals.map((v) => { const p = valuePlain(v); const lm = locMark(v.loc); return lm ? `${lm.k === "completion" ? (lm.eta ? `(${lm.at},η)-complete` : `${lm.at}-complete`) : "rationally"} ${p ?? "unknown"}` : p ? `integrally ${p}${unverifiedMark(v)} (${STATUS_LABEL[v.x.status]})` : "not known integrally"; });
  const descZ = z && `${P} = ${valuePlain(z)}${unverifiedMark(z)}, the ${ordinal(k)} stable homotopy group of spheres: ${STATUS_LABEL[z.x.status]}${srcText(z) ? ` (${srcText(z)})` : ""}.`;
  const descTail = " With its status, its source and the unstable groups of the stem.";
  const desc = z ? (descZ.length + descTail.length <= 168 ? descZ + descTail : descZ)
    : fitList(`${P}, the ${ordinal(k)} stable homotopy group of spheres: `, parts.length ? parts : ["nothing catalogued yet"], ". Each with status and source.", 165);
  const stTitle = `${P}: the ${ordinal(k)} stable homotopy group of spheres`;
  page(STEM_PAGE.get(k), {
    title: stTitle,
    description: desc,
    noindex: thin,
    ld: pageGraph({ path: STEM_PAGE.get(k), title: stTitle, description: desc, atlas: a.id, trail: [["Atlases", "/"], [atlasHead(a.id), atlasCanon(a.id)], [`${P}, the ${ordinal(k)} stable stem`, null]],
      about: { "@type": "Thing", name: `the ${ordinal(k)} stable homotopy group of spheres`, alternateName: [`pi_${k}^s`, `pi^s_{${k}}`, `${k}-stem`] } }),
    body: `<p class="legend"><a href="/">Atlases</a> › <a href="${atlasPath(a.id)}">${atlasTag(a.id)}</a> › by stem</p>
<h1>π<sub>${k}</sub><sup>s</sup>: the ${ordinal(k)} stable homotopy group of spheres</h1>
<p class="lede">${lede}</p>
${alsoWritten(`pi_${k}^s`, `pi^s_{${k}}`, `${k}-stem`)}
<div class="tablewrap"><table class="groups"><caption class="legend">A value marked p-complete is the group after completion at p (for a finite group its p-primary part), not the group itself. The group links its cell in the grid.</caption>
<thead><tr><th scope="col">Group</th><th scope="col">Value</th><th scope="col">Status</th><th scope="col">Source</th></tr></thead><tbody>
${table}
</tbody></table></div>
${stemEntriesHtml(k)}
${uRows ? `<h2 id="unstable">The unstable groups of stem ${k}</h2><p>π<sub>n+${k}</sub>(S<sup>n</sup>) on the spheres the classical unstable atlas has, up to the stable range; each links its row on the sphere's page, with the source.</p>
<div class="tablewrap"><table class="groups"><thead><tr><th scope="col">n</th><th scope="col">Group</th><th scope="col">Value</th><th scope="col">Status</th></tr></thead><tbody>${uRows}</tbody></table></div>` : ""}
${groupSources(used)}
${GRID_NOTE(a)}
<p>Neighbouring stems: ${[k - 1, k + 1].filter((j) => stemUrl(j)).map((j) => `<a href="${stemUrl(j)}">π<sub>${j}</sub><sup>s</sup></a>`).join(" · ")} · <a href="${atlasPath(a.id)}#by-stem">all stems</a></p>`,
  });
  groupPageCounts.stem++;
  if (thin) groupPageCounts.noindex++;
}

// ---------- the concept map: the atlases and the maps between them, as one SVG (UX review 2026-12-07) ----------
// Unstable atlases in the upper row, stable ones in the lower, stabilization between them; the motivic column
// realizes to C₂ and to classical, the classical column completes to étale. Built from the data: a map between
// two atlases becomes an arrow with its label; an atlas without a place here goes to the end of the lower row.
// Inline on /maps/ and the home page (styled by style.css), and standalone at /assets/atlas-map.svg (own colours).
const CM = { w: 170, h: 70, row: [190, 420], col: [95, 415, 735, 1055] };
const CM_PLACE = { motivic_unstable: [0, 0], c2_unstable: [1, 0], classical_unstable: [2, 0], etale: [3, 0],
  motivic_stable: [0, 1], c2_stable: [1, 1], classical_stable: [2, 1], eta_periodic: [0, 2] };
function conceptMap(standalone = false) {
  const pos = {};
  let extra = 0;
  for (const aid of ATLAS_ORDER) {
    const [c, r] = CM_PLACE[aid] ?? [1 + extra++, 2];
    pos[aid] = { x: CM.col[c] ?? CM.col[0] + 320 * c, y: r < 2 ? CM.row[r] : 590, r };
  }
  const C = standalone
    ? { node: ' fill="#d8f5f5" stroke="#007d7e" stroke-width="1.5"', fam: ' fill="#16191d" font-weight="700" font-size="16"',
      kind: ' fill="#16191d" font-size="14"', count: ' fill="#5b6470" font-size="11.5"', edge: ' fill="none" stroke="#5b6470" stroke-width="1.6"',
      lab: ' fill="#005b5c" font-size="13"', head: ' fill="#5b6470"' }
    : { node: ' class="cm-node"', fam: ' class="cm-fam"', kind: ' class="cm-kind"', count: ' class="cm-count"', edge: ' class="cm-edge"',
      lab: ' class="cm-lab"', head: ' class="cm-head"' };
  const arrow = `marker-end="url(#cm-arrow${standalone ? "-s" : ""})"`;
  // One arrow per pair of atlases; two maps between the same pair share it, one label above and one below.
  const pairs = new Map();
  for (const m of V.maps) if (pos[m.from] && pos[m.to]) {
    const k = `${m.from}>${m.to}`;
    if (!pairs.has(k)) pairs.set(k, { from: m.from, to: m.to, maps: [] });
    pairs.get(k).maps.push(m);
  }
  const between = (a, b) => Object.values(pos).some((p) => p !== a && p !== b && p.y === a.y && p.x > Math.min(a.x, b.x) && p.x < Math.max(a.x, b.x));
  // Arcs leaving or entering a node are spread along its edge, the longer arc nearer the node's centre, so they do not cross.
  const arcs = [...pairs.values()].filter((e) => { const a = pos[e.from], b = pos[e.to]; return a.y === b.y && between(a, b); })
    .sort((e, f) => Math.abs(pos[f.to].x - pos[f.from].x) - Math.abs(pos[e.to].x - pos[e.from].x));
  const slot = {};
  const nextSlot = (aid) => (slot[aid] = (slot[aid] ?? -1) + 1);
  const arcSlot = new Map(arcs.map((e) => [e, [nextSlot(e.from), nextSlot(e.to)]]));
  const lab = (m, x, y, anchor = "middle") => `<a href="/maps/#map-${esc(m.id)}"><text x="${x}" y="${y}" text-anchor="${anchor}"${C.lab}>${esc(plainLabel(m.label))}</text></a>`;
  const edges = [...pairs.values()].map((e) => {
    const a = pos[e.from], b = pos[e.to], [m1, m2] = e.maps;
    const tail = e.maps.slice(2).map((m) => esc(plainLabel(m.label))).join(", ");
    if (a.y === b.y && !arcs.includes(e)) { // neighbours in a row
      const dir = Math.sign(b.x - a.x), x1 = a.x + dir * CM.w / 2, x2 = b.x - dir * (CM.w / 2 + 3), mx = (x1 + x2) / 2;
      return `<path d="M${x1},${a.y} L${x2},${b.y}"${C.edge} ${arrow}/>${lab(m1, mx, a.y - 9)}${m2 ? lab(m2, mx, a.y + 20) : ""}`;
    }
    if (a.x === b.x) { // stabilization, inverting η: down a column
      const y1 = a.y + CM.h / 2, y2 = b.y - CM.h / 2 - 3;
      return `<path d="M${a.x},${y1} L${b.x},${y2}"${C.edge} ${arrow}/>${e.maps.map((m, i) => lab(m, a.x + 10, (y1 + y2) / 2 + 5 + 17 * i, "start")).join("")}`;
    }
    if (arcs.includes(e)) { // over (upper row) or under (lower row) the atlases in between
      const up = a.r === 0, s = up ? -1 : 1, dir = Math.sign(b.x - a.x), span = Math.abs(b.x - a.x);
      const [sa, sb] = arcSlot.get(e), x1 = a.x + dir * (18 + 30 * sa), x2 = b.x - dir * (18 + 30 * sb);
      const y = a.y + s * CM.h / 2, h = 0.12 * span + (up ? 0 : 6), cy = y + s * 2 * h, px = (x1 + x2) / 2, py = y + s * h;
      // A label goes outside its arc, unless a longer arc runs outside it: then under it.
      const spanOf = (f) => Math.abs(pos[f.to].x - pos[f.from].x);
      const inside = arcs.some((f) => f !== e && pos[f.from].y === a.y && spanOf(f) > span);
      const labs = [m1, m2].filter(Boolean).map((m) => esc(plainLabel(m.label)));
      const text = labs.length === 2 && labs[0].endsWith(" realization") && labs[1].endsWith(" realization")
        ? `${labs[0].replace(/ realization$/, "")} and ${labs[1].replace(/ realization$/, "").toLowerCase()} realization` : labs.join(" and ");
      return `<path d="M${x1},${y} Q${px},${cy} ${x2},${y + (up ? -3 : 3)}"${C.edge} ${arrow}/>` +
        `<a href="/maps/#map-${esc(m1.id)}"><text x="${px}" y="${py + (up !== inside ? -7 : 17)}" text-anchor="middle"${C.lab}>${text}${tail ? `, ${tail}` : ""}</text></a>`;
    }
    const x1 = a.x, y1 = a.y + Math.sign(b.y - a.y) * CM.h / 2, x2 = b.x, y2 = b.y - Math.sign(b.y - a.y) * (CM.h / 2 + 3);
    return `<path d="M${x1},${y1} L${x2},${y2}"${C.edge} ${arrow}/>${lab(m1, (x1 + x2) / 2 + 8, (y1 + y2) / 2, "start")}`;
  }).join("");
  const nodes = ATLAS_ORDER.map((aid) => {
    const p = pos[aid], [fam, kind] = ATLAS_BUTTON[aid] || [plainLabel(atlases[aid].label), ""], n = valuesIn(atlases[aid]);
    return `<a href="${atlasPath(aid)}"><rect x="${p.x - CM.w / 2}" y="${p.y - CM.h / 2}" width="${CM.w}" height="${CM.h}" rx="8"${C.node}/>` +
      `<g transform="translate(${p.x - CM.w / 2 + 10} ${p.y - CM.h / 2 + 10})">${signBars(aid, standalone ? (t) => LIGHT[t] : undefined)}</g>` +
      `<text x="${p.x}" y="${p.y - 9}" text-anchor="middle"${C.fam}>${esc(fam)}</text><text x="${p.x}" y="${p.y + 10}" text-anchor="middle"${C.kind}>${esc(kind)}</text>` +
      `<text x="${p.x}" y="${p.y + 27}" text-anchor="middle"${C.count}>${n.toLocaleString("en")} cells with a value</text></a>`;
  }).join("");
  const H = Math.max(...Object.values(pos).map((p) => p.y)) + CM.h / 2 + 12, W = Math.max(...Object.values(pos).map((p) => p.x)) + CM.w / 2 + 15;
  const title = `The ${ATLAS_ORDER.length} atlases of ${SITE} and the maps between them`;
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" class="concept-map-svg" aria-labelledby="cm-title${standalone ? "" : "-i"}"` +
    `${standalone ? ` width="${W}" height="${H}" font-family="system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif"` : ""}>` +
    `<title id="cm-title${standalone ? "" : "-i"}">${esc(title)}</title>` +
    `<defs><marker id="cm-arrow${standalone ? "-s" : ""}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">` +
    `<path d="M0,0 L10,5 L0,10 z"${C.head}/></marker></defs>` +
    `${standalone ? `<rect width="${W}" height="${H}" fill="#ffffff"/>` : ""}${edges}${nodes}</svg>`;
}
const CONCEPT_MAP = `<figure class="concept-map"><div class="concept-map-wrap">${conceptMap()}</div>` +
  `<figcaption class="legend">The atlases (boxes; the number counts cells with a value) and the maps between them (arrows). ` +
  `Click a box for its atlas, a label for what is known about the map. <a href="/assets/atlas-map.svg" download>The map as an SVG file</a>.</figcaption></figure>`;
writeLater.push(["assets/atlas-map.svg", `<?xml version="1.0" encoding="UTF-8"?>\n${conceptMap(true)}\n`]);

// ---------- home ----------
const mapsFrom = {};
for (const m of V.maps) (mapsFrom[m.from] ??= []).push(m);
// The home page opens on the classical unstable atlas (Konrad, 2026-12-04); the console switches to the others.
const homeAtlas = atlases[ATLAS_ORDER[0]];
const HOME_TITLE = `Homotopy groups of spheres: tables in ${ATLAS_ORDER.length} atlases`;
const HOME_DESC = "Homotopy groups of spheres across homotopy theories: motivic, classical, equivariant, étale, unstable and stable, with sources at theorem level.";
// The author's ORCID iD from CITATION.cff (through the bundle's citation), the one place it is written down.
const ORCID = (CIT.authors.find((x) => String(env.SITE_AUTHOR || "").includes(x.family)) || CIT.authors[0])?.orcid;
const author = { "@type": "Person", "@id": `${ORIGIN}/#author`, name: env.SITE_AUTHOR, ...(env.SITE_AUTHOR_URL ? { url: env.SITE_AUTHOR_URL } : {}),
  ...(ORCID ? { sameAs: [ORCID] } : {}) };
// The first tagged version, v0.1.0 (the news page): when the dataset was first published.
const DATASET_PUBLISHED = "2026-12-06";
// For newcomers, right under the grid (it stood above the console: SEO audit 2026-12-07, the grid started 700 px down).
const NEW_HERE = `<p class="legend newhere">New here? A homotopy group π<sub>i</sub>(S<sup>n</sup>) counts the ways an i-dimensional sphere can be mapped onto an n-dimensional one, up to deformation. Start with <a href="/notes/#degree_winding_number_orientation">the winding number</a> (π<sub>1</sub>(S<sup>1</sup>) = ℤ) and <a href="/notes/#hopf_invariant_linking_number">the Hopf map</a> (π<sub>3</sub>(S<sup>2</sup>) = ℤ), or read <a href="/about/">what the atlas is for</a>. The entries are drafted and checked against their sources by Claude, an AI model; the last step is a proof in Lean, not an expert's review: <a href="/about/#how-the-content-is-made-and-checked">how this works</a>.</p>
<p class="legend newhere">The groups stop depending on n once n ≥ k+2 (the stable range): π<sub>n+k</sub>(S<sup>n</sup>) is then the stable stem π<sub>k</sub><sup>s</sup>, for example π<sub>1</sub><sup>s</sup> = ℤ/2, π<sub>2</sub><sup>s</sup> = ℤ/2 and π<sub>3</sub><sup>s</sup> = ℤ/24; they are in <a href="/classical-stable/">the classical stable atlas</a>. For an introduction outside the atlas: <a href="https://en.wikipedia.org/wiki/Homotopy_groups_of_spheres" rel="noopener">Wikipedia</a>, <a href="https://ncatlab.org/nlab/show/homotopy+groups+of+spheres" rel="noopener">nLab</a>, and Hatcher's <a href="https://pi.math.cornell.edu/~hatcher/AT/ATpage.html" rel="noopener">Algebraic Topology</a>, §4.1.</p>
`;
page("/", {
  // the searched words first (SEO audit 2026-12-07)
  title: HOME_TITLE, description: HOME_DESC,
  script: true,
  // The atlas as a dataset (CC BY 4.0, atlas.json); schema.org Dataset, as Google Dataset Search reads it.
  ld: { "@graph": [
    { "@type": "WebSite", "@id": `${ORIGIN}/#website`, url: `${ORIGIN}/`, name: SITE, inLanguage: "en", publisher: { "@id": author["@id"] } },
    author,
    { "@type": "Dataset", "@id": `${ORIGIN}/#dataset`, name: SITE, url: `${ORIGIN}/`, description: HOME_DESC + " Values, hypotheses, references with theorem locators, techniques, and the maps between the atlases.",
      creator: { "@id": author["@id"] }, license: "https://creativecommons.org/licenses/by/4.0/", isAccessibleForFree: true, inLanguage: "en",
      version: RELEASE || VERSION, ...(VDATE ? { dateModified: VDATE } : {}), datePublished: DATASET_PUBLISHED,
      // the site's address until the first release has a DOI (CITATION.cff, then the bundle's citation)
      identifier: CIT.doi ? `https://doi.org/${CIT.doi}` : `${ORIGIN}/`, publisher: { "@id": author["@id"] },
      measurementTechnique: ["Transcription from the literature, each value with its source's theorem, table or page",
        "Checked against the cited statement at its locator (citation checked)", "Formalization in Lean 4 on mathlib and TauCeti"],
      // one dataset per atlas, each with its cells file
      hasPart: ATLAS_ORDER.map((id) => atlases[id]).map(atlasDataset),
      keywords: ["homotopy groups of spheres", "stable homotopy groups of spheres", "motivic homotopy theory", "A1-homotopy theory",
        "C2-equivariant homotopy theory", "étale homotopy theory", "algebraic topology"],
      distribution: [{ "@type": "DataDownload", encodingFormat: "application/json", contentUrl: `${ORIGIN}/atlas.json` },
        { "@type": "DataDownload", encodingFormat: "application/json", contentUrl: `${ORIGIN}/data/cells.json` }] },
  ] },
  body: `<h1>${esc(HOME_TITLE)}</h1>
<p class="lede">Homotopy groups of spheres in several homotopy theories, side by side, joined by the maps between them: realizations, stabilization, fixed points, completion. Every value names its source down to the theorem; every map says what is known about it. Seeing the atlases together shows which values are forced, which are only constrained, and where the conjectures stand.</p>
${explorerBody(homeAtlas, defaultPage(homeAtlas), true, true, NEW_HERE)}
<h2>The atlases</h2>
${CONCEPT_MAP}
<div class="cards atlases">${ATLAS_ORDER.map((id) => atlases[id]).map((a) => `<div class="card"><h3><a href="${atlasPath(a.id)}">${atlasTag(a.id)}</a></h3><p>${inline(a.description || "", a.id)}</p>
<p class="legend">${B.counts.per_atlas[a.id] ? `${plural(B.counts.per_atlas[a.id], "result")} · ${plural(valuesIn(a), "cell")} with a value` : "nothing catalogued yet; maps from other atlases only"}${a.paged ? ` · ${a.pages.length} spheres` : ""}</p>
${(mapsFrom[a.id] || []).length ? `<p class="legend">Maps out: ${mapsFrom[a.id].map((m) => `${esc(plainLabel(m.label))} → <a href="${atlasPath(m.to)}">${esc(plainLabel(atlases[m.to].label))}</a>`).join("; ")}</p>` : ""}</div>`).join("")}</div>
<h2>Two roadmaps</h2>
<ul><li><a href="/open/">Open problems</a>: conjectures and open cells across all atlases, with what the other atlases say about them.</li>
<li><a href="/lean/">Formalization</a>: the atlases' statements as Lean stubs, and the notions mathlib and TauCeti are missing for them.</li></ul>
<p>Start with the <a href="/conventions/">conventions</a> before comparing with a paper; indexing differs across the literature.</p>`,
});

// ---------- maps ----------
const rulesOn = (map) => B.map_rules.filter((r) => r.map === map);
const MAPS_SUB = subnav("Sections of this page", [["Page", [["#maps", "Maps", plural(V.maps.length, "map")], ["#map-rules", "Map rules", plural(B.map_rules.length, "rule")]]],
  ["Rules on", V.maps.filter((m) => rulesOn(m.id).length).map((m) => [`#rules-${m.id}`, esc(plainLabel(m.label)), `${/_stable|stable_|^eta/.test(m.id) ? "stable, " : /_unstable|unstable_/.test(m.id) ? "unstable, " : ""}${rulesOn(m.id).length}`])]]);
page("/maps/", {
  sub: MAPS_SUB, sided: true,
  title: "Maps between atlases", description: "Realizations, stabilization, fixed points and completion between the atlases, with what is known about each.",
  body: `<h1>Maps between atlases</h1>${CONCEPT_MAP}<p class="lede">Each map sends a cell of one atlas to a cell of another; the target is computed from the indices. What is known about a map on a cell is recorded by a map rule (a whole region) or by an entry (one cell). A proved isomorphism without qualifier carries values across. One that holds after a completion at a prime or after rationalization carries them too, brought to that localization first: across a 2-complete isomorphism ℤ/24 arrives as the 2-complete ℤ/8, marked ∧₂. One with a qualifier in words (for instance after completion at 2 and η) is shown but never used to transport a value. A proved ℓ-completion carries a value forward only, completed: a group A becomes A ⊗ ℤ<sub>ℓ</sub>.</p>
${foldAll}<h2 id="maps">Maps</h2>${V.maps.map((m) => foldRow({ id: `map-${m.id}`, title: inline(m.label, m.id),
    tags: `${atlasTag(m.from, m.id)} → ${atlasTag(m.to, m.id)}`,
    body: `<p><a href="${atlasPath(m.from)}">${inline(atlases[m.from].label, m.id)}</a> → <a href="${atlasPath(m.to)}">${inline(atlases[m.to].label, m.id)}</a>` +
      `${rulesOn(m.id).length ? ` · <a href="#rules-${m.id}">${plural(rulesOn(m.id).length, "map rule")}</a>` : ""}</p><p>${inline(m.description || "", m.id)}</p>` +
      `<p>Exists over: ${m.bases ? m.bases.map((b) => inline(bases[b]?.label || b, m.id)).join(", ") : m.requires_property ? esc(m.requires_property.replace("_", " ")) : "every base"}.</p>` +
      `${citeList(m.citations, m.id)}<p>${verifBadge(m.verification)}</p>` })).join("")}
<h2 id="map-rules">Map rules</h2><p>What is known about a map on a whole region of cells, by map.</p>${V.maps.filter((m) => rulesOn(m.id).length).map((m) =>
    `<h3 id="rules-${m.id}">${inline(m.label, m.id)} <span class="tags">${atlasTag(m.from, m.id)} → ${atlasTag(m.to, m.id)}</span></h3>` + rulesOn(m.id).map((r) => {
      const prop = `${PROP_LABEL[r.property]}${esc(afterParen(r))}`;
      return foldRow({ id: `rule-${r.id}`, h: "h4", title: titleHtml(r), tags: `${prop}${r.status === "proved" ? "" : ` ${statusBadge(r.status)}`}`,
        body: `<p>${inline(r.statement, r.id)}</p><dl class="facts"><dt>Map</dt><dd><a href="#map-${r.map}">${inline(maps[r.map].label, r.id)}</a></dd><dt>Where</dt><dd><code>${esc(r.where)}</code></dd>` +
          `<dt>Property</dt><dd>${PROP_LABEL[r.property]}${r.image_in ? `, n = <code>${esc(r.image_in.multiple)}</code>` : ""}${esc(afterParen(r))}</dd><dt>Cells</dt><dd>${r.edge_count}</dd>` +
          `${LEAN_BY.statements[r.id] ? `<dt>Lean</dt><dd><a href="/lean/#${leanAnchor(r.id)}">Lean statement</a> <span class="legend">(${esc(proofShort(LEAN_BY.statements[r.id][0]))})</span></dd>` : ""}</dl>` +
          `${citeList(r.citations, r.id)}<p>${statusBadge(r.status)} ${verifBadge(r.verification)}</p>${WRITE ? `<p>${votes(r.id)} <a href="${esc(contribUrl({ item: r.id }))}">Add information</a></p>` : ""}` });
    }).join("")).join("")}`,
  script: true,
});

// ---------- open problems ----------
// not a superseded entry: the newer one says what is known now (pi_82_iwx, "2-primary part not determined", is not open)
const openItems = [...B.entries, ...B.families, ...B.tables].filter((it) => ["conjecture", "open_unknown", "conditional"].includes(it.status) && !BOUND_ONLY.has(it.id) && !SUPERSEDED_BY[it.id]);
const openByAtlas = {};
// One row per cell, value and status, with the bases it holds over (UX review 2026-12-04: one row per base repeated
// the cell up to seven times); the links are the same over every base.
for (const c of B.open_cells) {
  const rows = (openByAtlas[c.atlas] ??= []);
  const k = JSON.stringify([c.page, c.target, c.source, c.latex, c.status]);
  const row = rows.find((r) => r.k === k);
  if (row) row.bases.push(c.base); else rows.push({ ...c, k, bases: [c.base] });
}
// A title that already ends in its status ("…, conjecture") gets no second badge saying the same.
const statusAfter = (it) => (plainLabel(it.title).toLowerCase().endsWith(STATUS_LABEL[it.status]) ? "" : ` ${statusBadge(it.status)}`);
// Beside each open cell, the wild guess the explorer's drawer shows for it (Konrad, 2026-12-06; SPEC §13.22):
// guessFor, the same rule and the same reason, per base; bases with the same guess share a line. A conjectured cell has a
// value of its own, so it gets no guess, as in the explorer.
function openGuess(c) {
  if (c.status !== "open_unknown") return "";
  const gs = new Map();
  for (const b of c.bases) {
    const [latex, why] = guessFor(c, b, c.atlas);
    const k = JSON.stringify([latex, why]);
    if (!gs.has(k)) gs.set(k, { latex, why, bases: [] });
    gs.get(k).bases.push(b);
  }
  return [...gs.values()].map((g) => `<p class="open-guess"><span class="guess-val">${tex(g.latex, false, "open guess")}` +
    `<span class="glyph" aria-hidden="true">⚂</span></span> <span class="legend">wild guess, not mathematics: ${esc(g.why)}` +
    `${gs.size > 1 ? ` (over ${g.bases.map(baseLabel).join(", ")})` : ""}</span></p>`).join("");
}
const openAtlases = ATLAS_ORDER.filter((aid) => openByAtlas[aid]);
// The first row of each cell carries its anchor (a cell open over one base and conjectured over another has two rows).
const openRowSeen = new Set();
const openRowId = (aid, c) => {
  const id = openAnchor(aid, cellId(c.target, c.source, atlases[aid]));
  if (openRowSeen.has(id)) return "";
  openRowSeen.add(id);
  return ` id="${esc(id)}"`;
};
const openCellCount = B.open_cells.length;
// Open problems first, then the partly solved, then the settled (UX review 2026-12-07: the page opened with a refuted
// conjecture and three proved ones); the data's order within each group.
const PROBLEM_RANK = { open: 0, partly: 1 };
const PROBLEMS_ORDERED = PROBLEMS.map((p, j) => [p, j]).sort(([p, j], [q, k]) => (PROBLEM_RANK[p.status] ?? 2) - (PROBLEM_RANK[q.status] ?? 2) || j - k).map(([p]) => p);
const nOpenProblems = PROBLEMS_ORDERED.filter((p) => p.status in PROBLEM_RANK).length;
const OPEN_SUB = subnav("Sections of this page", [
  ["Page", [...(PROBLEMS.length ? [["#problems", "Problems", plural(PROBLEMS.length, "with history", "with history")]] : []),
    ["#conjectures", "Conjectures", "and open results"], ["#open-cells", "Open cells", "by atlas, with guesses"]]],
  ["Atlas", openAtlases.map((aid) => { const [fam, kind] = atlasButton(aid); return [`#open-${aid}`, fam, kind, aid]; })],
]);
page("/open/", {
  title: "Open problems", description: "Conjectures and open cells across the atlases, with what the other atlases say about each.", sub: OPEN_SUB,
  body: `<h1>Open problems</h1><p class="lede">Problems of the field with their history, conjectures, conditional results and cells the atlases do not determine, with the constraints coming from the other atlases through the maps. A conjecture that is proved over some base (for example in characteristic 0) appears with that base in its own atlas.</p>
${PROBLEMS.length ? `<h2 id="problems">Problems and their history</h2><p>Problems of the field that have no cell of their own, open or settled, with the steps that settled them.</p>` +
  PROBLEMS_ORDERED.map((p, j) => (j === nOpenProblems && j ? `<p class="legend problems-settled">Settled, with the steps that settled them:</p>` : "") +
    `<section class="problem"><h3 id="problem-${esc(p.id)}">${inline(p.title, p.id)} ${problemBadge(p.status)} ${verifBadge(p.verification)}</h3>` +
    `<p>${inline(p.statement, p.id)}</p>${historyList(p)}<p class="legend">About: ${aboutLinks(p)}</p></section>`).join("") : ""}
<h2 id="conjectures">Conjectures and open results</h2><ul>${openItems.map((it) => { const [kind] = kindOf(it.id); return `<li><a href="${itemUrl(it.id)}">${titleHtml(it)}</a>${statusAfter(it)} <span class="legend">${esc(kind)} in ${atlasTag(it.atlas)}</span><br>${inline(it.statement, it.id)}</li>`; }).join("")}</ul>
<h2 id="open-cells">Open cells by atlas</h2><p>Every cell the atlases do not determine, one page per atlas, each cell with its wild guess and what the other atlases say about it.</p>
<ul>${openAtlases.map((aid) => `<li id="open-${aid}"><a href="${openPath(aid)}">${atlasTag(aid)}</a> <span class="legend">${plural(openByAtlas[aid].length, "open cell")}</span></li>`).join("")}</ul>`,
});
// The pages of open cells: a row to the other atlases' pages and back to /open/.
const OPEN_ATLAS_SUB = subnav("Open cells by atlas", [["Open", [["/open/", "Problems", "and conjectures"]]],
  ["Atlas", openAtlases.map((aid) => { const [fam, kind] = atlasButton(aid); return [openPath(aid), fam, kind, aid]; })]]);
const GUESS_INTRO = `<p>Beside each open cell, marked <span class="glyph-guess" aria-hidden="true">⚂</span>, is the wild guess the explorer shows when the cell is clicked: what another atlas says at the corresponding cell, as if the map in between were an isomorphism, a conjecture from the literature first; where no other atlas says anything, ℤ/2, the commonest answer. <strong>A wild guess is not mathematics</strong>: it is not a value of the atlas, not a conjecture and not a claim of anyone's; it only shows which neighbouring value a first guess would copy.</p>`;
for (const aid of openAtlases) {
  const cs = openByAtlas[aid];
  page(openPath(aid), {
    title: `Open cells: ${atlasHead(aid)}`,
    description: `The ${plural(cs.length, "cell")} of the ${atlasWords(aid)} atlas that the literature does not determine, each with its bounds, a wild guess and what the other atlases say.`,
    sub: OPEN_ATLAS_SUB,
    ld: breadcrumbs([["Open problems", "/open/"], [atlasHead(aid), null]]),
    body: `<h1 id="open-${aid}">Open cells: ${esc(atlasHead(aid))}</h1><p class="lede">The ${plural(cs.length, "cell")} of this atlas that the atlas does not determine, with the constraints coming from the other atlases through the maps. The <a href="/open/">open problems</a> page has the problems of the field and the conjectures; the <a href="${atlasPath(aid)}">atlas</a> shows them in the grid.</p>
${GUESS_INTRO}<div class="tablewrap"><table class="open-cells"><thead><tr><th scope="col">Cell</th><th scope="col"><span aria-hidden="true">⚂ </span>Wild guess <span class="legend">(not mathematics)</span></th><th scope="col">Bases</th><th scope="col">Status</th><th scope="col">What the other atlases say</th></tr></thead><tbody>${cs.map((c) =>
    `<tr${openRowId(aid, c)}><td><a href="${cellUrl(aid, c.page, c.target, c.source)}">${tex(c.group_tex, false, "open")}</a> = ${tex(c.latex, false, "open")}</td><td>${openGuess(c)}</td><td>${c.bases.map(baseLabel).join(", ")}</td><td>${statusBadge(c.status)}</td><td>${c.links.length ? linksHtml(c.links, "open") : "nothing yet"}</td></tr>`).join("")}</tbody></table></div>`,
  });
}

// ---------- lean ----------
// Everything here comes from build/lean.json, computed by the code that writes the stubs (lean_report.py).
const leanEntries = B.entries.filter((e) => e.lean && e.lean.status !== "none");
const LS = LN.summary, TC = LN.toolchain;
const proofSummary = (ss) => Object.entries(countOf(ss.map(proofLabel))).map(([k, n]) => (n === ss.length ? `all ${esc(k)}` : `${n} ${esc(k)}`)).join(", ");
const allSorry = LS.statements > 0 && LS.proof.sorry === LS.statements;
const usedPh = PH_ROWS.filter((p) => p.statements > 0);
// An item link that lands on the item's Lean section; a map rule's statement is on this page, below.
const leanLink = (id) => `<a href="${kindOf(id)[0] !== "map_rule" ? `${itemUrl(id)}#lean` : LEAN_BY.statements[id] ? `#${leanAnchor(id)}` : itemUrl(id)}" title="${esc(id)}">${titleHtml(kindOf(id)[1])}</a>`;
const itemsCell = (items) => {
  const links = Object.entries(items).map(([id, n]) => `${leanLink(id)}${n > 1 ? ` <span class="legend">(${n})</span>` : ""}`);
  return links.length > 6 ? `<details class="lean"><summary>${plural(links.length, "item")}</summary>${links.join(", ")}</details>` : links.join(", ");
};
const skipCount = (cat) => LN.skipped.filter((s) => s.category === cat).length;
const leanAtlases = ATLAS_ORDER.filter((aid) => atlases[aid]);
const atlasLean = (aid) => {
  const sm = atlasSummary(LN, aid);
  const rows = itemRows(LN, aid, ["entry", "family", "rule", "table"]);
  const ex = representative(LN.statements.filter((s) => s.atlas === aid && s.kind !== "map_rule"));
  const kinds = ["entry", "table", "family", "rule", "map_rule"].filter((k) => sm.kinds[k]).map((k) => `${sm.kinds[k]} ${kindWord(k, sm.kinds[k])}`);
  const head = `<h3 id="atlas-${aid}">${atlasTag(aid)}</h3>`;
  if (!sm.statements) return `${head}<p>No statements${sm.skipped ? `; ${plural(sm.skipped, "item")} whose statement is not formalized here (<a href="#skipped">see below</a>)` : ": nothing with a value is catalogued here yet"}.</p>`;
  return `${head}<p>${plural(sm.statements, "statement")}: ${kinds.join(", ")}. ${sm.mathlibOnly === sm.statements ? "None needs a placeholder."
    : sm.mathlibOnly ? `${sm.mathlibOnly} need no placeholder, ${sm.statements - sm.mathlibOnly} do.` : "Every one needs a placeholder."}${sm.skipped ? ` ${plural(sm.skipped, "item")} whose statement is not formalized here (<a href="#skipped">see below</a>).` : ""}</p>` +
    (ex ? `<p class="legend">For example, from ${itemLink(ex.item)}:</p><pre>${esc(stmtCode(ex, false))}</pre>` : "") +
    (rows.length ? `<details class="lean"><summary>All statements of this atlas, by item (${plural(rows.length, "item")})</summary><div class="tablewrap"><table><thead><tr><th scope="col">Item</th><th scope="col">Kind</th><th scope="col">Statements</th><th scope="col">Placeholders</th><th scope="col">Proof</th><th scope="col">File</th></tr></thead><tbody>${rows.map((r) => {
      const [, it] = kindOf(r.item);
      return `<tr><th scope="row"><a href="${itemUrl(r.item)}#lean" title="${esc(r.item)}">${titleHtml(it)}</a> ${itemBadge(it)}</th><td>${esc(KIND_WORDS[r.kind][0])}</td>` +
        `<td>${r.statements.length}${r.skipped ? ` <span class="legend">(${r.skipped} without)</span>` : ""}</td><td>${needsHtml([...r.needs])}</td><td>${proofSummary(r.statements)}</td>` +
        `<td>${[...r.files].map((f) => `<code>${esc(f.replace(/^lean\/AtlasOfSpheres\//, ""))}</code>`).join(", ")}</td></tr>`;
    }).join("")}</tbody></table></div></details>` : "");
};
// Everything proved in one place (Konrad, 2026-12-07: "31 proved" should be clickable): the section #proved on this
// page and /lean-proved.json, both from the audit's classification; the count in the first card links here.
const PROVED = provedRows(LN);
const leanStmtUrl = (s) => leanHref(s.item, leanAnchor(s.key));
const PROVED_SECTION = `<h2 id="proved">Proved in Lean</h2>
${LN.audited ? PROVED.map(({ audit, head, statements, items }) => {
  if (!statements.length) return audit === "proved" ? `<p>No statement is proved yet.</p>` : "";
  return `<h3>${head} <span class="legend">(${plural(statements.length, "statement")}, ${plural(items.length, "item")})</span></h3>
<ul class="proved-list">${items.map(([id, xs]) => `<li>${leanLink(id)}: ${xs.map((x) => `<a href="${esc(leanStmtUrl(x))}" title="${esc(x.decl)}"><code>${esc(shortDecl(x.decl, id))}</code></a>`).join(", ")}</li>`).join("")}</ul>`;
}).join("\n") + `<p class="legend">The same list as a file: <a href="/lean-proved.json" download><code>/lean-proved.json</code></a> (every proved statement with its item, page, declaration, file and axioms class); all statements with their axioms are in <a href="/lean-audit.json"><code>/lean-audit.json</code></a>.</p>`
  : `<p>This build has no audit of the Lean files, so it cannot say which proofs are complete (it has ${plural(LN.statements.filter((x) => x.proof === "edited").length, "statement")} with an edited proof).</p>`}`;
const PROVED_JSON = LN.audited ? PROVED.flatMap(({ audit, statements }) => statements.map((x) => ({
  item: x.item, kind: kindOf(x.item)[0], title: plainLabel(kindOf(x.item)[1]?.title || x.item), atlas: x.atlas,
  page: `${ORIGIN}${leanStmtUrl(x)}`, declaration: x.decl, file: x.file, audit,
}))) : null;
const mapRuleStmts = LN.statements.filter((s) => s.kind === "map_rule");
const COMPS = LN.companions || [];
const LEAN_SUB = subnav("Sections of this page", [
  ["Page", [["#proved", "Proved", LN.audited ? `${PROVED[0].statements.length} in Lean` : "no audit"], ["#mathlib", "In mathlib", "and on the way"], ["#targets", "Targets", "for autoformalization"], ["#placeholders", "Placeholders", PH_ROWS.length ? "what mathlib and TauCeti lack" : "none left"], ["#glossary", "Names", "defined by hand"],
    ...(COMPS.length ? [["#companions", "Companions", "values on TauCeti"]] : []),
    ["#by-atlas", "By atlas", plural(LS.statements, "statement")], ["#skipped", "Skipped", `${LS.skipped} not formalized here`], ["#named", "Named", "by hand"],
    ["#toolchain", "Toolchain", "and checks"], ["#other-systems", "Other systems", "HoTT and more"]]],
  ["Atlas", [...leanAtlases.map((aid) => { const [fam, kind] = atlasButton(aid); return [`#atlas-${aid}`, fam, kind, aid]; }),
    ...(mapRuleStmts.length ? [["#map-rules", "Map rules", plural(mapRuleStmts.length, "statement")]] : [])]],
]);
const nProofs = LN.statements.filter((s) => s.proof === "edited").length;
// proved = audited: an edited proof that the axiom audit accepts, on real definitions only (Konrad, 2026-12-07: this number first)
const nProvedLean = LN.statements.filter((s) => s.audit === "proved").length;
// Where cubical Agda is ahead (Konrad, 2026-12-10, to invite the Lean community). The counts were taken by hand on
// 2026-12-10 over the classical unstable grid (n ≤ 35, stems −1..73): a cell counts for Lean when one of its integral
// values rests only on statements the audit calls proved, for Agda when it also may rest on the two theorems below.
// πₙ(Sⁿ) ≅ ℤ was a third theorem until it turned out to be on TauCeti (`classical_degree`, proved the same day).
// The paragraph is shown only while neither theorem is proved in Lean, so it cannot outlive its claim.
const AGDA_AHEAD = ["freudenthal_iso", "serre_stem_1"];
const AGDA_AHEAD_HTML = AGDA_AHEAD.some((id) => !kindOf(id)[1] || leanProved(id)) ? "" : `<h3 id="agda-ahead">Where cubical Agda is ahead (as of 2026-12-10)</h3>
<p>Two classical theorems are formalized in <a href="#effort-cubical_hopf_freudenthal_les">cubical Agda</a> and not yet on mathlib or TauCeti: the Freudenthal suspension theorem (<code>Cubical/Homotopy/Freudenthal.agda</code>) and Brunerie's π₄(S³) ≅ ℤ/2 (<a href="#effort-cubical_pi4s3_brunerie"><code>Cubical/Homotopy/Group/Pi4S3/Summary.agda</code></a>). On the classical table of this atlas (n ≤ 35, stems −1 to 73) cubical Agda reaches 178 values and Lean 144; the 34 between them are π₄(S³), π₄(S²) (by the Hopf fibration), and the first stem π<sub>n+1</sub>(Sⁿ) ≅ ℤ/2 for 4 ≤ n ≤ 35, obtained by applying Freudenthal to π₄(S³). (πₙ(Sⁿ) ≅ ℤ for every n, also in cubical Agda as <code>Cubical/Homotopy/Group/PinSn.agda</code>, is on TauCeti as the degree.) Their Lean statements, still <code>sorry</code>: ${AGDA_AHEAD.map((id) => leanLink(id)).join("; ")}. The Agda proofs are about the spheres of homotopy type theory; that these agree with the classical ones is a known theorem, not itself formalized.</p>`;
page("/lean/", {
  title: "Lean 4 formalization of homotopy groups of spheres: roadmap", description: "Every statement of the atlases as Lean 4, on definitions built on mathlib and TauCeti: what is proved, what is stated, and what is skipped and why.", sub: LEAN_SUB,
  body: `<h1>Lean 4 formalization of homotopy groups of spheres: roadmap</h1><p class="lede">Every item of the atlases whose value is a term becomes a Lean 4 theorem, generated from the data and type-checked against mathlib and <a href="https://github.com/TauCetiProject/TauCeti">TauCeti</a>. The classical statements use real definitions: mathlib's homotopy groups of spheres and TauCeti's stable stems. ${nProofs ? `The ${nProofs} of them that TauCeti already proves have a proof; every other proof is still <code>sorry</code>.` : "Every proof is still <code>sorry</code>."} Neither mathlib nor TauCeti has 𝔸¹-homotopy theory, genuine C₂-equivariant homotopy or étale homotopy types, so the notions of the motivic, C₂-equivariant and étale statements are defined in this project, on mathlib and TauCeti${PH_ROWS.length ? `, except for <a href="#placeholders">${plural(PH_ROWS.length, "placeholder")}</a>` : ""}. Nothing here is “proved in Lean” while it depends on a placeholder or on <code>sorry</code>.</p>
<div class="tablewrap"><table><caption class="legend">Statements by atlas and kind of item (a map rule counts for the atlas it starts from, or for its target when only the target needs placeholders)</caption><thead><tr><th scope="col">Atlas</th>${["entry", "table", "family", "rule", "map_rule"].map((k) => `<th scope="col">${cap(KIND_WORDS[k][1])}</th>`).join("")}<th scope="col">No placeholder</th><th scope="col">Skipped</th></tr></thead><tbody>${leanAtlases.map((aid) => {
    const sm = atlasSummary(LN, aid);
    return `<tr><th scope="row"><a href="#atlas-${aid}">${atlasTag(aid)}</a></th>${["entry", "table", "family", "rule", "map_rule"].map((k) => `<td>${sm.kinds[k] || ""}</td>`).join("")}<td>${sm.mathlibOnly || ""}</td><td>${sm.skipped || ""}</td></tr>`;
  }).join("")}<tr><th scope="row">All atlases</th>${["entry", "table", "family", "rule", "map_rule"].map((k) => `<td>${LS.by_kind[k] || ""}</td>`).join("")}<td>${LS.mathlib_only}</td><td>${LS.skipped}</td></tr></tbody></table></div>
<div class="cards lean-summary">
<div class="card"><h3><a href="#proved"><span class="num">${nProvedLean}</span> formally proved with Lean</a></h3><p>${LN.audited ? `every one listed below, and as a file: <a href="/lean-proved.json" download><code>lean-proved.json</code></a>` : "this build has no audit of the proofs"}</p></div>
<div class="card"><h3><a href="#by-atlas"><span class="num">${LS.statements - nProvedLean}</span> formalized with Lean, not proved yet</a></h3><p>${nProvedLean ? `of ${LS.statements} statements ` : ""}in ${LS.files} files under <code>lean/AtlasOfSpheres/</code>; the proof is still <code>sorry</code></p></div>
<div class="card"><h3><a href="#by-atlas"><span class="num">${LS.mathlib_only}</span> need no placeholder</a></h3><p>they mention real definitions only, such as πᵢ(Sⁿ) as mathlib's homotopy group of the unit sphere and π<sup>s</sup><sub>k</sub> as TauCeti's stable stem; a proof of one of these is a proof in Lean</p></div>
<div class="card"><h3><a href="#placeholders"><span class="num">${LS.with_placeholders}</span> need placeholders</a></h3><p>${usedPh.length ? `at least one of the <a href="#placeholders">${usedPh.length} placeholders</a> in <code>Core.lean</code>` : "every notion in a statement is a definition on mathlib and TauCeti"}</p></div>
<div class="card"><h3><a href="#skipped"><span class="num">${LS.skipped}</span> statement not formalized here</a></h3><p><a href="#skipped">${Object.entries(LS.skipped_by_category).map(([c, n]) => `${n} ${esc(LN.categories[c].replace(/ \(.*\)$/, ""))}`).join("; ")}</a></p></div>
</div>
${PROVED_SECTION}
<h2 id="mathlib">In mathlib and on the way</h2>
<p>What mathlib and other Lean 4 projects already have that bears on the atlas, and who works on what: recorded so that work can be coordinated, not duplicated. The end goal is every statement of the atlas checked in Lean.</p>
${effortTable(LEAN4)}
${AGDA_AHEAD_HTML}
<h2 id="targets">Targets for autoformalization</h2>
<p>Statements of the atlas that are well posed with mathlib's own definitions (no placeholder) and plausibly within reach: for formalization and autoformalization groups looking for honest targets with a literature source. The same list as JSON, with the Lean statements and the sources: <a href="/lean/targets.json"><code>/lean/targets.json</code></a>.</p>
${!openTargets.length ? `<p>${targetRows.length ? "Every target selected so far is proved (below)." : "None selected yet."}</p>` : `<div class="tablewrap"><table><thead><tr><th scope="col">Statement</th><th scope="col">Why within reach</th><th scope="col">Needs</th>${hasDiff ? '<th scope="col">Difficulty</th>' : ""}</tr></thead><tbody>${openTargets.map((t) =>
  `<tr><th scope="row">${t.it ? leanLink(t.item) : itemLink(t.item)}${t.stmts.length ? `<br><code class="legend">${esc(t.stmts[0].decl)}</code>${t.stmts.length > 1 ? ` <span class="legend">and ${t.stmts.length - 1} more</span>` : ""}` : ""}</th>` +
  `<td>${inline(t.why, t.item)}</td><td>${(t.needs || []).map((n) => esc(n)).join("; ")}</td>${hasDiff ? `<td>${esc(t.difficulty || "")}</td>` : ""}</tr>`).join("")}</tbody></table></div>`}
${provedTargets.length ? `<p id="targets-proved"><strong>Proved since they were chosen</strong> (${plural(provedTargets.length, "target")}, no <code>sorry</code> and no placeholder by the audit): ${Object.entries(Object.groupBy(provedTargets, (t) => t.item)).map(([id, ts]) =>
  `${leanLink(id)}: ${ts.flatMap((t) => t.stmts).map((s) => `<a href="${leanHref(id, leanAnchor(s.key))}"><code>${esc(s.decl)}</code></a>`).join(", ")}`).join("; ")}. In the JSON they stay, marked <code>"lean_proved": true</code>.</p>` : ""}
<h2 id="placeholders">What mathlib and TauCeti are missing</h2>
${PH_ROWS.length ? `<p>Each placeholder is an <code>axiom</code> in <code>lean/AtlasOfSpheres/Core.lean</code> that only gives the statements a type; it defines nothing. Replacing one by a real definition, in mathlib or TauCeti, is where a formalization would start; where they already have a part (a site, the groups over a field), the placeholder's description names it. Ranked by the number of statements that need it, directly or through another placeholder (as <code>#print axioms</code> reports it).</p>
<div class="tablewrap"><table><thead><tr><th scope="col">Placeholder</th><th scope="col">Stands for</th><th scope="col">Statements</th><th scope="col">Items</th></tr></thead><tbody>${PH_ROWS.map((p) =>
    `<tr id="${phAnchor(p.name)}"><th scope="row"><code>${esc(p.name)}</code>${p.companions.map((c) => `<br><span class="legend">and <code>${esc(c.name)}</code>: ${leanDoc(c.doc, c.name)}</span>`).join("")}</th><td>${leanDoc(p.doc, p.name)}</td>` +
    `<td>${p.statements || `0 <span class="legend">(declared, not used yet)</span>`}</td><td>${itemsCell(p.items)}</td></tr>`).join("")}</tbody></table></div>` : `<p>A placeholder was an <code>axiom</code> in <code>lean/AtlasOfSpheres/Core.lean</code> that only gave the statements a type. None is left since 2026-12-16: the motivic spaces and spectra, their homotopy sheaves, the sheaves of Milnor–Witt K-theory, hermitian K-theory and its effective cover, the C₂-equivariant stems, the completed spheres and the realizations are definitions in <code>lean/AtlasOfSpheres/</code>. That such a definition agrees with the one of the literature is in general not proved in Lean; the header of each file says what is proved and what is not. These notions would belong in mathlib or TauCeti.</p>`}
${glossaryHtml()}
${COMPS.length ? `<h2 id="companions">Companions: the values, on TauCeti's definitions</h2>
<p>A motivic statement is about homotopy sheaves, but the group it names is often one that TauCeti defines over a field: the Grothendieck–Witt ring, the Witt ring, Milnor K-theory. A companion, written by hand in <code>${esc(COMPS[0].file)}</code>, states that group alone and proves what the atlas says it is. It does not prove the motivic statement and never changes its proof status. Each companion is shown on the pages of the items it backs.</p>
<div class="tablewrap"><table><thead><tr><th scope="col">Companion</th><th scope="col">Proof</th><th scope="col">Backs</th></tr></thead><tbody>${COMPS.map((c) =>
    `<tr><th scope="row"><code>${esc(c.name)}</code><br><span class="legend">${leanDoc(c.text.match(/\*\*([^*]+)\*\*/)?.[1] ?? "", c.name)}</span></th><td>${esc(proofShort({ ...c, proof: "edited" }))}</td>` +
    `<td>${c.items.map((id) => `<a href="${itemUrl(id)}#${companionAnchor(c.name)}">${esc(id)}</a>`).join(", ")}</td></tr>`).join("")}</tbody></table></div>` : ""}
<h2 id="by-atlas">Statements by atlas</h2>
<p>Each item links to its page, where its Lean section shows the statements in full. The files are in the repository under <code>lean/AtlasOfSpheres/</code>.</p>
${leanAtlases.map(atlasLean).join("\n")}
<h3 id="map-rules">Map rules</h3><p>${plural(mapRuleStmts.length, "statement")} in <code>lean/AtlasOfSpheres/Maps.lean</code>: a rule states a property of a homomorphism between the cells' groups. All the maps are real definitions, such as the stabilization <code>stabClassical</code>, TauCeti's map into the colimit, or the stable complex realization <code>motivicComplexStable</code>.</p>
${mapRuleStmts.map((s) => `<details class="lean" id="${leanAnchor(s.key)}"><summary>${itemTitleText(s.item)} <span class="legend">${esc(proofLabel(s))}</span></summary><p>${itemLink(s.item)}</p><pre>${esc(stmtCode(s, true))}</pre></details>`).join("\n")}
<h2 id="skipped">Without a statement</h2>
<p>An item gets no statement where its value has no faithful Lean rendering yet. Nothing is dropped silently: each case is listed with the reason the generator gave.</p>
<div class="tablewrap"><table><thead><tr><th scope="col">Item</th><th scope="col">Atlas</th><th scope="col">Why</th></tr></thead><tbody>${Object.keys(LS.skipped_by_category).map((cat) => `<tr><th scope="rowgroup" colspan="3">${esc(cap(LN.categories[cat]))} (${skipCount(cat)})</th></tr>` +
    LN.skipped.filter((s) => s.category === cat).map((s) => `<tr><td>${leanLink(s.item)}${s.key !== s.item ? ` <code>${esc(s.key)}</code>` : ""}</td><td>${esc(plainLabel(atlases[s.atlas]?.label ?? s.atlas))}</td><td>${esc(s.reason)}</td></tr>`).join("")).join("")}</tbody></table></div>
<h2 id="named">Notions named by hand</h2>
<p>Some entries also record, by hand, the mathlib notions a proof would need (<code>lean.mathlib_targets</code>) and how far a human formalization has got.</p>
<div class="tablewrap"><table><thead><tr><th scope="col">Notion</th><th scope="col">Entries</th></tr></thead><tbody>${Object.entries(B.lean_targets).map(([t, n]) => `<tr id="t-${t}"><th scope="row"><code>${esc(t)}</code></th><td>${n}: ${leanEntries.filter((e) => (e.lean.mathlib_targets || []).includes(t)).map((e) => `${itemLink(e.id)} <span class="legend">(${esc(e.lean.status)})</span>`).join(", ")}</td></tr>`).join("")}</tbody></table></div>
<h2 id="toolchain">Toolchain and checks</h2>
<dl class="facts"><dt>Sources</dt><dd>the Lean files are generated into the repository under <code>lean/AtlasOfSpheres/</code>; the repository becomes public with the first public release, until then the statements are on the item pages</dd>
<dt>Lean</dt><dd><code>${esc(TC.lean_toolchain)}</code> (<code>lean/lean-toolchain</code>)</dd>
<dt>TauCeti</dt><dd><code>${esc(TC.tauceti)}</code>, commit <code>${esc(TC.tauceti_commit.slice(0, 12))}</code> (<code>lean/lakefile.toml</code>), built from source; a nightly tag, moved by hand</dd>
<dt>mathlib</dt><dd>through TauCeti: <code>${esc(TC.mathlib)}</code>, commit <code>${esc(TC.mathlib_commit.slice(0, 12))}</code> (<code>lean/lake-manifest.json</code>)</dd>
<dt>In sync with the data</dt><dd><code>scripts/sync_lean_stubs.py --check</code> in CI and before every push: no statement missing, drifted or orphaned</dd>
<dt>Type-checked</dt><dd><code>lake build</code> in CI: every statement elaborates against mathlib, TauCeti and the placeholders; <code>sorry</code> is a warning, an error fails the build</dd>
<dt>Audit</dt><dd><code>scripts/sync_lean_stubs.py --status-from-lean</code>: <code>#print axioms</code> for every declaration, classified as sorry, proved modulo placeholders, or proved. ${LN.audited
    ? `This build has the audit for ${Object.values(LS.audit).reduce((a, b) => a + b, 0)} of the ${LS.statements} statements: ${Object.entries(LS.audit).map(([k, n]) => `${n} ${esc(k)}`).join(", ")} (each declaration with its axioms: <a href="/lean-audit.json"><code>/lean-audit.json</code></a>).`
    : "This build has no audit; the proof states above are read from the files."}</dd></dl>
<h2 id="other-systems">Other proof systems</h2>
<p>${plural(OTHER_SYSTEMS.length, "effort")} outside Lean 4: <a href="#other-hott">${IN_HOTT.length} in homotopy type theory</a>, <a href="#other-lean">${IN_OLD_LEAN.length} in older versions of Lean</a>, <a href="#other-rest">${IN_OTHER.length} in other systems</a>.</p>
<h3 id="other-hott">HoTT</h3>
<p>Homotopy type theory proves facts about homotopy groups of spheres synthetically, from its own axioms for types as spaces; the systems here are Cubical Agda, Agda, Coq/Rocq (with UniMath), Arend and Rzk. These proofs do not port to mathlib directly, but they are worked-out formal arguments that a translation can follow.${AGDA_AHEAD_HTML ? ` What they have and Lean does not yet: <a href="#agda-ahead">where cubical Agda is ahead</a>.` : ""}</p>
${effortTable(IN_HOTT, false, false)}
<h3 id="other-lean">Lean (also older Lean/mathlib versions)</h3>
<p>The efforts in Lean 4 are above, under <a href="#mathlib">In mathlib and on the way</a>. These are the older ones, in Lean 2 and Lean 3; most of them are homotopy type theory too.</p>
${effortTable(IN_OLD_LEAN, false, false)}
<h3 id="other-rest">Other</h3>
<p>Isabelle/HOL, HOL Light, Mizar, Metamath, and the certified parts of Kenzo.</p>
${effortTable(IN_OTHER, false, false)}
${effortsChecked(OTHER_SYSTEMS)}`,
});
writeLater.push(["lean/targets.json", JSON.stringify({ generated: B.version, targets: TARGETS_JSON }, null, 1)]);

// ---------- computational tools ----------
page("/tools/", {
  title: "Computational tools", description: "Programs that compute Ext groups, spectral sequences and homotopy groups: what they compute, how far they got, where they are, which atlas values came from them.",
  body: `<h1>Computational tools</h1><p class="lede">Much of what is known about the stems was computed by machine: minimal resolutions and Ext groups, Adams differentials, effective homology. These are the programs, what they reached, where to find them, and which items of the atlas rest on them. A value computed by a program enters the atlas only through the publication that reports it.</p>
${effortTable(TOOLS, true)}`,
});

// ---------- techniques, references ----------
// "Highlight in the atlas": the explorer of each atlas the technique is used in, with it selected (UX review 2026-12-04).
function highlightIn(tid, uses) {
  const as = ATLAS_ORDER.filter((aid) => uses.some(([id]) => kindOf(id)[1]?.atlas === aid));
  return as.length ? `<p>Highlight in the atlas: ${as.map((aid) => `<a href="${atlasPath(aid)}?hl=contrib&amp;tech=${tid}">${atlasTag(aid)}</a>`).join(" · ")}</p>` : "";
}
const usesOf = (tid) => Object.entries(allItems).filter(([, it]) => it.tp.includes(tid) || it.tc.includes(tid));
page("/techniques/", {
  title: "Techniques", description: `How the values of the atlases were found, grouped by category: ${V.techniques.length} techniques, each with the results that use it.`,
  body: `<h1>Techniques</h1><p class="lede">Select techniques in an explorer to highlight the cells that use them.</p>` + V.technique_categories.map((cat) => {
    const ts = V.techniques.filter((t) => t.category === cat.id);
    return ts.length ? `<h2>${esc(cat.label)}</h2><ul>${ts.map((t) => { const u = usesOf(t.id); return `<li><a href="/techniques/${t.id}/">${esc(t.label)}</a>: ${u.length} result${u.length === 1 ? "" : "s"} (${u.filter(([, it]) => it.tp.includes(t.id)).length} primary)</li>`; }).join("")}</ul>` : "";
  }).join(""),
});
/** As many whole sentences as fit in `max` characters ("" if the first does not). */
const sentencesFit = (text, max) => {
  let out = "";
  for (const x of text.split(/(?<=[.!?])\s+(?=[\p{Lu}\d])/u)) {
    const next = out ? `${out} ${x}` : x;
    if (next.length > max) break;
    out = next;
  }
  return out;
};
/** A technique's description: whole sentences of its summary, else of its one-line description, else what the page
 *  holds (SEO audit 2026-12-07: 28 were cut off with "…", one inside a formula; a sentence cut at a comma can say
 *  something else than the whole, so none is cut). */
function techDesc(t, n) {
  // not plainLabel: a script without a Unicode form keeps its ^ (Ω^VΣ^VY, not ΩVΣVY)
  const txt = (md) => metaText(md).replace(/([_^])([^\s{}\\])/g, (m, op, ch) => (op === "_" ? SUB : SUP)[ch] ?? m);
  const sum = t.summary ? txt(t.summary.text) : "", one = t.description ? txt(t.description).replace(/([^.])$/, "$1.") : "";
  for (const d of [sentencesFit(sum, 160), sentencesFit(one, 160)]) if (d.length >= 50) return d;
  return `How the ${SITE} uses ${t.label}: the method in brief, its sources${n ? `, and the ${n === 1 ? "result that uses" : `${n} results that use`} it` : ""}.`;
}
for (const t of V.techniques) {
  const u = usesOf(t.id);
  page(`/techniques/${t.id}/`, {
    title: t.label,
    description: techDesc(t, u.length),
    body: `<p class="legend"><a href="/techniques/">Techniques</a> › ${esc(V.technique_categories.find((c) => c.id === t.category).label)}</p><h1>${esc(t.label)}</h1>` +
      `${t.description ? `<p class="lede">${inline(t.description, t.id)}</p>` : ""}` +
      (t.summary ? `<section class="summary" aria-labelledby="brief"><h2 id="brief">In brief</h2><p>${inline(t.summary.text, t.id)}</p>` +
        `<p class="legend">Written by Claude from the passages cited below. ${verifBadge(t.summary.verification)}</p>` +
        `<h3>Sources</h3>${citeList(t.summary.citations, t.id)}</section>` : "") +
      `${t.references?.length ? `<p>Literature: ${t.references.map((r) => `<a href="/refs/#ref-${r}">${esc(shortRef(refs[r]))}</a>`).join(", ")}</p>` : ""}` +
      `<h2>Used by (${u.length})</h2>${highlightIn(t.id, u)}<ul>${u.map(([id, it]) => `<li>${itemLink(id)} <span class="badge">${it.kind}</span> <span class="badge">${it.tp.includes(t.id) ? "primary" : "contributory"}</span></li>`).join("")}</ul>`,
  });
}
// ---------- source tables: an index of the published tables taken over, by atlas (M10) ----------
/** The range a table covers, per index: "n 1–8, i 1–12". */
function tableRange(t) {
  const lo = {}, hi = {};
  for (const c of t.cells) for (const [k, x] of Object.entries({ ...(c.target || {}), ...(c.source || {}) })) {
    if (typeof x !== "number") continue;
    lo[k] = Math.min(lo[k] ?? x, x); hi[k] = Math.max(hi[k] ?? x, x);
  }
  return Object.keys(lo).map((k) => `${k} ${lo[k] === hi[k] ? lo[k] : `${lo[k]}–${hi[k]}`}`).join(", ");
}
const tableSources = (t, role) => (t.citations || []).filter((c) => refs[c.ref] && (role ? c.role === role : !["original", "transcribed_from"].includes(c.role)))
  .map((c) => `<a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>${c.locator ? `, ${esc(c.locator)}` : ""}`).join("; ");
const TABLES_SUB = subnav("Atlases on this page", [["Atlas", ATLAS_ORDER.filter((aid) => B.tables.some((t) => t.atlas === aid))
  .map((aid) => [`#tables-${aid}`, plainLabel(atlases[aid].label), plural(B.tables.filter((t) => t.atlas === aid).length, "table")])]]);
page("/tables/", {
  title: "Source tables", sub: TABLES_SUB,
  description: `The ${B.tables.length} published tables the atlases take values from, by atlas: original source, the copy read, range and verification.`,
  body: `<h1>Source tables</h1><p class="lede">The published tables whose values the atlases take over, ${B.tables.length} in all. ` +
    `The original is the work where the values were first computed; a table transcribed from a later copy (a book, a survey) names both. ` +
    `Each table has its own page with every cell and its sources.</p>` +
    ATLAS_ORDER.filter((aid) => B.tables.some((t) => t.atlas === aid)).map((aid) => `<h2 id="tables-${aid}">${atlasTag(aid)}</h2>` +
      `<div class="tablewrap"><table><thead><tr><th>Table</th><th>Original</th><th>Transcribed from</th><th>Other sources</th><th>Range</th><th>Cells</th><th>Status</th></tr></thead><tbody>` +
      B.tables.filter((t) => t.atlas === aid).map((t) => `<tr id="table-${t.id}"><td><a href="${itemUrl(t.id)}">${titleHtml(t)}</a><br><code class="item-id">${esc(t.id)}</code></td>` +
        `<td>${tableSources(t, "original") || "—"}</td><td>${tableSources(t, "transcribed_from") || "—"}</td><td>${tableSources(t, null) || "—"}</td>` +
        `<td>${esc(tableRange(t))}</td><td>${t.cells.length}</td><td>${statusBadge(t.status)} ${verifBadge(t.verification)}</td></tr>`).join("") +
      `</tbody></table></div>`).join(""),
});
// The notes a newcomer reads first, in this order, in a "Start here" box above the chapters (UX review 2026-12-07:
// the chapters run by year of discovery, so stem 0 and the Hopf invariant were lost among the rest).
const START_NOTES = ["degree_winding_number_orientation", "stem_1_spin", "hopf_invariant_linking_number"].filter((id) => NOTES_BY_ID[id]);
const startHere = () => !START_NOTES.length ? "" : `<section class="start-here" aria-labelledby="start-here"><h2 id="start-here">Start here</h2>` +
  `<p>New to homotopy groups of spheres? These notes begin at the beginning; read them in this order, then any chapter below.</p><ol>` +
  START_NOTES.map((id) => `<li><a href="#${esc(id)}">${inline(NOTES_BY_ID[id].title, id)}</a></li>`).join("") + `</ol></section>`;
// The three chapters of /notes/ as the subnavigation (it was a plain list, nav.toc, until 2026-12-06), after "Start here".
const NOTES_SUB = subnav("Chapters of this page", [["Chapter", [...(START_NOTES.length ? [["#start-here", "Start here", plural(START_NOTES.length, "note")]] : []),
  ...Object.entries(NOTE_KIND).filter(([k]) => NOTES.some((n) => n.kind === k))
    .map(([k, [label]]) => [`#notes-${k}`, label, plural(NOTES.filter((n) => n.kind === k).length, "note")])]]]);
page("/notes/", {
  title: "Notes", description: "Why the numbers are what they are: numerology of the homotopy groups of spheres, with sources.", sub: NOTES_SUB, sided: true,
  body: `<h1>Notes</h1><p class="lede">Short explanations attached to cells of the atlases: where a number comes from, what it means, ` +
    `and what the literature knows beyond the cells shown. Each chapter runs from the oldest discovery to the newest; the year beside a title is that of ` +
    `the discovery, or of the oldest original source cited. Written by Claude from the cited passages; each note also appears in the drawer of the cells it is about.</p>` +
    startHere() + foldAll + Object.entries(NOTE_KIND).map(([k, [label, intro]]) => {
    const ns = NOTES.filter((n) => n.kind === k).map((n, i) => [noteYear(n), i, n]).sort((a, b) => a[0] - b[0] || a[1] - b[1]).map(([, , n]) => n);
    return ns.length ? `<h2 id="notes-${k}">${label}</h2><p>${intro}</p>` + ns.map((n) => foldRow({ id: n.id, title: inline(n.title, n.id), tags: noteYear(n, true) < 9999 ? `<span class="note-year">${noteYear(n, true)}</span>` : "",
      body: `<p>${inline(n.text, n.id)}</p>${citeList(n.citations, n.id)}<p>${verifBadge(n.verification)}</p><p class="legend">About: ${n.about.map((c) => {
      const pgKey = atlases[c.atlas].paged ? atlases[c.atlas].pages.find((p) => sameIdx(p.target, c.target))?.key : null;
      if (!c.source) return c.atlas === GU.id ? `<a href="${sphereUrl(Math.max(c.target.n, SPHERE_NS[0]))}">S<sup>${c.target.n}</sup></a>` : `<a href="${pageUrl(c.atlas, pgKey)}">${esc(Object.entries(c.target).map(([kk, x]) => `${kk} = ${x}`).join(", "))}</a>`;
      return `<a href="${cellUrl(c.atlas, pgKey, c.target || {}, c.source)}">${esc(Object.entries(c.source).map(([kk, x]) => `${kk} = ${x}`).join(", "))}</a>`;
    }).join(", ")} in ${esc(plainLabel(atlases[n.about[0].atlas].label))}</p>` })).join("") : "";
  }).join(""),
});
// An open erratum gets a button to the form, prefilled with the erratum (amendable by its id, service/mod.py) and its
// first cell, so that an author or an expert can settle it in a few words (Konrad, 2026-12-06).
const settleButton = (e) => !WRITE ? "" : `<p class="actions"><a class="button" href="${esc(contribUrl({ atlas: e.about?.[0]?.atlas,
  target: e.about?.[0]?.target, source: e.about?.[0]?.source, item: e.id }))}">Resolve this</a> <span class="legend">Know the answer, ` +
  `or a correction by the authors? Say what settles it; a moderator reads the source.</span></p>`;
// Open errata first (disagreements first, then what the atlas did not understand), then the resolved ones; within a state by
// kind (Konrad, 2026-12-04; "didn't understand" 2026-12-07).
const errataIn = (state, kind) => ERRATA.filter((e) => e.resolution.state === state && e.kind === kind);
const DISSENT_STATES = [["open", "Open"], ["resolved", "Resolved"]];
const DISSENT_SUB = subnav("Sections of this page", DISSENT_STATES.map(([state, label]) => [label, Object.entries(ERRATUM_KIND)
  .map(([k, kl]) => [k, kl, errataIn(state, k).length]).filter(([, , n]) => n)
  .map(([k, kl, n]) => [`#dissent-${state}-${k}`, kl, `${n} ${state}`])]));
page("/dissent/", {
  title: "Dissent", sub: DISSENT_SUB, sided: true,
  description: "Misprints, errors, wrong citations, open disagreements and passages not understood in the literature on homotopy groups of spheres, and what the atlas enters.",
  body: `<h1>Dissent</h1><p class="lede">Mistakes and open disagreements in the literature that came up while the atlases were checked ` +
    `against it: misprints, errors, wrong attributions, sources that disagree, and passages we did not understand and leave to an expert. ` +
    `For each: what the source says at its locator, whether it is ` +
    `settled who is right, and what the atlas enters. Slips of this kind come with every long computation; nothing here belittles the authors, on whose work the atlases rest. ` +
    `Each erratum is also shown in the drawer of the cells it is about.</p>` +
    (ERRATA.length ? foldAll : "<p>Nothing recorded yet.</p>") +
    DISSENT_STATES.map(([state, label]) => {
      const groups = Object.entries(ERRATUM_KIND).map(([k, kl]) => [k, kl, errataIn(state, k)]).filter(([, , es]) => es.length);
      return groups.length ? `<h2 id="dissent-${state}">${label}</h2>` + groups.map(([k, kl, es]) => `<h3 id="dissent-${state}-${k}">${kl}</h3>` +
        es.map((e) => foldRow({ id: e.id, h: "h4", title: inline(e.title, e.id), tags: [...new Set(e.sources.map((x) => esc(shortRef(refs[x.ref]))))].slice(0, 2).join("; "),
          body: erratumBody(e) + (state === "open" ? settleButton(e) : "") })).join("")).join("") : "";
    }).join(""),
});
const citedBy = {};
const noteCite = (cits, id) => (cits || []).forEach((c) => { (citedBy[c.ref] ??= new Set()).add(id); });
for (const it of [...B.entries, ...B.families, ...B.rules, ...B.tables, ...B.map_rules]) {
  noteCite(it.citations, it.id);
  (it.implications || []).forEach((im) => noteCite(im.citations, it.id));
  (it.cells || []).forEach((c) => noteCite(c.citations, it.id));
}
for (const n of NOTES) noteCite(n.citations, `note:${n.id}`);
for (const p of PROBLEMS) noteCite(p.history, p.id);
// Errata whose sources, or what settles them, include a reference: "Errata here" on /refs/.
const errataOf = {};
for (const e of ERRATA) for (const s of [...e.sources, ...(e.resolution.by || [])]) (errataOf[s.ref] ??= new Set()).add(e.id);
// Sort keys of the reference list: first author's surname (last word, accents dropped), year, number of citing items.
// The page is built newest first; app.js re-sorts on the buttons (alphabetical, most cited).
const refAlpha = (r) => `${(r.authors[0] || "").split(/\s+/).pop()} ${r.authors.join(" ")} ${r.year}`.normalize("NFD").replace(/[\u0300-\u036f]/g, "").toLowerCase();
const refUses = (r) => (citedBy[r.id] || new Set()).size;
const refsNewest = [...B.references].sort((a, b) => (b.year - a.year) || refAlpha(a).localeCompare(refAlpha(b)));
// Works cited only at second hand because nobody here has a copy (`not_seen`): a call for help below the list.
const refWhere = (r) => `${r.venue ? `, ${esc(r.venue)}` : ""}${r.volume ? ` ${esc(r.volume)}` : ""}${r.pages ? `, ${esc(r.pages)}` : ""}`;
const refCite = (r) => `<strong>${esc(r.authors.join(", "))}</strong>, <em>${inline(r.title, r.id)}</em>${refWhere(r)}, ${r.year}.`;
const UNSEEN = [...B.references].filter((r) => r.not_seen).sort((a, b) => refAlpha(a).localeCompare(refAlpha(b)));
const unseenSection = !UNSEEN.length ? "" :
  // The poster is a joke with a real request behind it (Konrad, 2026-12-07); the heading below stays the anchor.
  `<div class="wanted"><p class="wanted-most">Most</p><p class="wanted-big">Wanted</p>` +
  `<p class="wanted-sub">Dead or alive, preferably as a PDF</p>` +
  `<p class="wanted-reward">Reward: our eternal gratitude, and a citation checked at first hand</p></div>` +
  `<h2 id="not-seen">Sources not yet seen (${UNSEEN.length})</h2>` +
  `<p class="lede">The atlas cites these works only at second hand, as other sources quote them: we have not found a copy. ` +
  `If you can tell us where one is (a library scan, the author's page, a reprint), or can check the cited statement at its page, ` +
  `please ${WRITE ? `use <a href="/contribute/">Add information</a> or ` : ""}write to the address in the <a href="/impressum/">Impressum</a>. ` +
  `When a copy turns up, the cited statement is read at its page (so far always by Claude) and only then marked <em>citation checked</em>, with who read it and when; a reader's report alone does not mark it checked.</p>` +
  `<ol class="unseen">${UNSEEN.map((r) => `<li id="unseen-${esc(r.id)}">${refCite(r)} <a href="#ref-${esc(r.id)}">In the list</a>` +
    `<br>Would settle: ${inline(r.not_seen.wanted, r.id)}` +
    `<br><span class="legend">${r.not_seen.searched ? `Looked for: ${esc(r.not_seen.searched)}` : "Not looked for yet."}</span></li>`).join("")}</ol>`;
page("/refs/", {
  title: "References", description: "The literature cited by the atlases, with the results that cite each source.", script: true,
  ld: { "@graph": [...refsNewest.map(workLd), breadcrumbs([["Atlases", "/"], ["References", null]])] },
  body: `<h1>References</h1>${UNSEEN.length ? `<p class="legend" id="unseen-jump"><a href="#not-seen">Sources not yet seen (${UNSEEN.length})</a>: ` +
    `the works the atlas cites only at second hand, because nobody here has found a copy. Most wanted.</p>` : ""}<p class="filter" id="ref-sort" hidden>Sort: <button type="button" data-sort="new" aria-pressed="true">newest first</button> ` +
    `<button type="button" data-sort="alpha" aria-pressed="false">alphabetical</button> <button type="button" data-sort="uses" aria-pressed="false">most cited</button></p>` +
    `${foldAll}<ol id="reflist">${refsNewest.map((r) => {
    const url = (id) => (id.startsWith("note:") ? `/notes/#${id.slice(5)}` : PROBLEMS_BY_ID[id] ? problemUrl(id) : itemUrl(id));
    const by = [...(citedBy[r.id] || [])].sort().filter((id) => url(id));
    return `<li data-year="${r.year}" data-alpha="${esc(refAlpha(r))}" data-uses="${refUses(r)}">` + foldRow({ id: `ref-${r.id}`, h: "span",
      title: `<strong>${esc(r.authors.join(", "))}</strong>, <em>${inline(r.title, r.id)}</em>, ${r.year}`,
      tags: `${r.not_seen ? '<span class="badge unverified">not yet seen</span> ' : ""}${by.length ? `cited by ${by.length}` : ""}`,
      body: `<p>${refWhere(r) ? `${refWhere(r).replace(/^,? /, "")}. ` : ""}${refLinks(r)}` +
      `${r.not_seen ? ` <a class="badge unverified" href="#unseen-${esc(r.id)}" title="No copy at hand: cited at second hand only">not yet seen</a>` : ""}` +
      `${r.note ? `<br><span class="legend">${inline(r.note, r.id)}</span>` : ""}${by.length ? `<br>Cited by ${by.length}: ${by.map((id) => itemLink(id.startsWith("note:") ? id.slice(5) : id)).join(", ")}` : ""}` +
      `${errataOf[r.id] ? `<br>Dissent here: ${errataOf[r.id].size}: ${[...errataOf[r.id]].sort().map((id) => `<a href="/dissent/#${esc(id)}">${inline(ERRATA_BY_ID[id].title, id)}</a>`).join(", ")}` : ""}</p>` }) + `</li>`;
  }).join("")}</ol>` + unseenSection,
});

// ---------- contribute, submissions, votes (SPEC §14) ----------
const VOTE_HELP = {
  confirm: "I, as an expert, confirm that this is true, or stated so in the cited literature.",
  doubt: "I, as an expert, have doubts whether this is correct: either the cited literature is wrong here, or it is not transcribed correctly.",
};
// What the list pages need to name and link items; read by app.js. No user input in here.
const lookup = `<script type="application/json" id="lookup">${JSON.stringify({
  atlases: Object.fromEntries(B.atlases.map((a) => [a.id, plainLabel(a.label)])),
  bases: Object.fromEntries(V.bases.map((b) => [b.id, plainLabel(b.label)])),
  items: Object.fromEntries([...Object.entries(allItems).map(([id, it]) => [id, [it.url, it.title, it.kind]]),
    ...ERRATA.map((e) => [e.id, [`/dissent/#${e.id}`, plainLabel(e.title), "dissent entry"]])]),
}).replace(/</g, "\\u003c")}</script>`;
const atlasOptions = B.atlases.map((a) => `<option value="${a.id}" data-tk="${a.target_keys.join(",")}" data-sk="${a.source_keys.join(",")}">${esc(plainLabel(a.label))}</option>`).join("");
const sel = (name, opts, first) => `<select name="${name}" id="f-${name}"><option value="">${first}</option>${opts}</select>`;
const SOON = `<p class="lede">Suggestions and expert votes open soon. Until then, please write to the address in the <a href="/impressum/">Impressum</a>.</p>`;
// `tail` stays with the write path off too (the pull-request path on /contribute/)
const writePage = (path, o) => page(path, WRITE ? { ...o, body: o.body + (o.tail || "") }
  : { ...o, script: false, body: o.body.slice(0, o.body.indexOf("</h1>") + 5) + "\n" + SOON + (o.tail || "") });
// The pull-request path, once the repository is public (PUBLIC_REPO in site.env); the rules are CONTRIBUTING.md's.
const PULL_REQUEST = !REPO ? "" : `\n<section id="pull-request">
<h2>As a pull request</h2>
<p>The atlas is also a repository on GitHub, <a href="${esc(REPO)}">${esc(REPO.replace(/^https:\/\//, ""))}</a>. If you work in git, you can propose a change to the data (<code>data/atlas.yaml</code>, or a contribution file) or to the code as a pull request. The rules are those of every entry: each value names a source with its locator (theorem, table or page) and its hypotheses; new and changed items stay <em>unverified</em> until the cited statement has been read at its locator (so far every such check was made by Claude); the checks must pass. <a href="${esc(REPO)}/blob/main/CONTRIBUTING.md">CONTRIBUTING.md</a> says how. What you add to the data you dedicate to the public domain under CC0 1.0, as with the form; code is under the Apache License 2.0.</p>
</section>`;
// Finding a copy of a work cited only at second hand is a contribution too (the list is on /refs/); shown with the write
// path off as well.
const FIND_SOURCE = !UNSEEN.length ? "" : `\n<section id="find-source">
<h2>Find a source we have not seen</h2>
<p>The atlas cites ${UNSEEN.length === 1 ? "one work" : `${UNSEEN.length} works`} only at second hand, as other sources quote them, because nobody here has found a copy: ${UNSEEN.map((r) => `<a href="/refs/#unseen-${esc(r.id)}">${esc((r.authors[0] || "").split(/\s+/).pop())} ${r.year}</a>`).join(", ")}. If you can tell us where one is (a library scan, the author's page, a reprint), or can check the cited statement at its page, ${WRITE ? "use the form above or " : ""}write to the address in the <a href="/impressum/">Impressum</a>. What each would settle is in the list of <a href="/refs/#not-seen">sources not yet seen</a>.</p>
</section>`;
// The literature campaign's leftovers as a download for helpers and their agents (Konrad, 2026-12-07: a data file,
// not a page, temporary, not part of the data package); written by scripts/reading_list.py, shown only if present.
const READING_LIST_FILE = join(ROOT, "web/contribute/reading-list.json");
const READING_LIST = !existsSync(READING_LIST_FILE) ? null : JSON.parse(readFileSync(READING_LIST_FILE, "utf8"));
const READING = !READING_LIST ? "" : `\n<section id="reading-list">
<h2>Read or find a paper for us</h2>
<p>The literature campaign behind the atlas leaves two lists: ${READING_LIST.to_read.length} works judged of low relevance that nobody here will read, and ${READING_LIST.to_find.length} works for which we found no copy. <a href="/contribute/reading-list.json" download>The reading list as a JSON file</a> (${esc(READING_LIST.generated)}) has both, with the bibliographic data and a short reason for each, for you or your agent to work through. Skim a work from <code>to_read</code> for statements about homotopy groups or sheaves of spheres and send each with its exact place (theorem, page); for a work from <code>to_find</code>, send where an openly accessible copy is, or its DOI. Links, please, not files. ${WRITE ? "Use the form above or " : "Write to the address in the <a href=\"/impressum/\">Impressum</a> or "}open a pull request. The list is temporary and not part of the atlas's data.</p>
</section>`;
// A proof in Lean is a contribution too (UX review 2026-12-07, Konrad: "via PR or proving it elsewhere and giving a
// reference"): shown with the write path off as well.
const LEAN_PROOF = `\n<section id="lean-proof">
<h2>A proof in Lean</h2>
<p>Every value that has a Lean statement shows it on its page, under “Lean”, and <a href="/lean/#targets">the formalization roadmap</a> lists the statements that need nothing beyond mathlib and TauCeti. A statement proved with no <code>sorry</code> and no placeholder, on mathlib and <a href="https://github.com/TauCetiProject/TauCeti">TauCeti</a>, takes its value to the top of the ladder, <em>proved in Lean</em>. There are two ways to bring a proof:</p>
<ul><li><strong>As a pull request</strong>${REPO ? ` to <a href="${esc(REPO)}">the repository</a>` : ", once the repository is public with the first release"}: replace the <code>sorry</code> below the line <code>ATLAS-PROOF</code> of the statement's file under <code>lean/AtlasOfSpheres/</code> (the statement above that line is generated from the data and stays as it is). The build checks the proof, and the audit (<code>#print axioms</code>) must find only Lean's standard axioms.</li>
<li><strong>Proved elsewhere</strong>, in mathlib, TauCeti or a repository of your own: tell us where, as you would name any source: the repository, the commit or pull request, and the name of the declaration. ${WRITE ? "Use the form above, with these in “Literature reference”, or write to" : "Write to"} the address in the <a href="/impressum/">Impressum</a>. The atlas then lists the proof among the <a href="/lean/#mathlib">formalizations elsewhere</a> and, where it proves the atlas's statement, builds on it.</li></ul>
</section>`;
writePage("/contribute/", {
  title: "Add information", narrow: true, script: true, noindex: true,
  description: "Suggest a value, a correction or a source for the Atlas of Spheres; a moderator checks it against the literature.",
  body: `<h1>Add information</h1>
<p class="lede">Suggest a value, a correction or a source. A literature reference and a few words on what is in it are enough; a moderator reads the source and turns it into an entry, or amends an existing one.</p>
<p id="started-from" class="legend" hidden></p>
<form id="contribute" class="contribute" method="post" action="/api/submit">
<fieldset><legend>Where in the atlases</legend>
<p class="legend">Prefilled from where you came from. Change anything: another atlas, the unstable instead of the stable group, another cell.</p>
<label for="f-atlas">Atlas</label>${sel("atlas", atlasOptions, "not sure, or several")}
<label for="f-target">Sphere (indices of the target)</label><input id="f-target" name="target" maxlength="200" placeholder="for example p=3,q=2" pattern="\\s*([a-z][a-z0-9]?\\s*=\\s*-?\\d{1,3}\\s*,?\\s*)*">
<label for="f-source">Group (indices of the source)</label><input id="f-source" name="source" maxlength="200" placeholder="for example a=2,b=1" pattern="\\s*([a-z][a-z0-9]?\\s*=\\s*-?\\d{1,3}\\s*,?\\s*)*">
<p class="legend" id="keys-hint">Indices as in the <a href="/conventions/">conventions</a>.</p>
<label for="f-base">Base</label>${sel("base", V.bases.map((b) => `<option value="${b.id}">${esc(plainLabel(b.label))}</option>`).join(""), "no particular base")}
<label for="f-item">Existing result to amend (its id, if any)</label><input id="f-item" name="item" maxlength="80">
</fieldset>
<fieldset><legend>The source (required)</legend>
<label for="f-reference">Literature reference</label><textarea id="f-reference" name="reference" required maxlength="2000" rows="3" placeholder="Authors, title, journal and year, or an arXiv id"></textarea>
<label for="f-ref_id">arXiv id, DOI or URL (optional)</label><input id="f-ref_id" name="ref_id" maxlength="300" placeholder="2001.04511, 10.1007/…, https://…">
<label for="f-locator">Where in the source (optional)</label><input id="f-locator" name="locator" maxlength="300" placeholder="Theorem 4.2, Table 3, p. 17">
</fieldset>
<fieldset><legend>What it says (required)</legend>
<label for="f-description">Description, in plain words; rough is fine</label><textarea id="f-description" name="description" required maxlength="6000" rows="6" placeholder="What does the source prove or conjecture, and how does it relate to the atlas?"></textarea>
<label for="f-proposed_value">Value, if you have one (LaTeX welcome)</label><input id="f-proposed_value" name="proposed_value" maxlength="2000">
<label for="f-proposed_status">Status</label>${sel("proposed_status", Object.entries(STATUS_LABEL).map(([k, l]) => `<option value="${k}">${l}</option>`).join(""), "not sure")}
</fieldset>
<fieldset><legend>You (optional)</legend>
<label for="f-name">Name, for credit</label><input id="f-name" name="name" maxlength="200" autocomplete="name">
<p class="legend">Shown with your submission on the <a href="/submissions/">submissions page</a> once it is accepted. Leave it empty to stay anonymous.</p>
<label for="f-email">E-mail, for questions</label><input id="f-email" type="email" name="email" maxlength="200" autocomplete="email">
<p class="legend">Only the moderators see it; it is not published and not passed on.</p>
</fieldset>
<div class="hp" aria-hidden="true"><label for="f-website">Leave this field empty</label><input id="f-website" name="website" tabindex="-1" autocomplete="off"></div>
<p><label class="consent"><input type="checkbox" name="consent" value="2" required> I am at least 18 years old. I dedicate what I write here (description, value, locator) to the public domain under <a href="https://creativecommons.org/publicdomain/zero/1.0/">CC0 1.0</a>, so that it can enter the atlas's dataset (CC BY 4.0). I agree that it is stored for moderation as the <a href="/privacy/">privacy notice</a> describes: the reference and the cell are listed publicly at once, the description and value once a moderator has decided.</label></p>
<p><button type="submit">Submit for moderation</button></p>
</form>
<p class="legend">Every submission is listed on the <a href="/submissions/">submissions page</a>, pending, accepted or rejected. To say that a statement already in the atlas is right or wrong, use the confirm and doubt buttons on its page.</p>${lookup}`,
  tail: PULL_REQUEST + LEAN_PROOF + FIND_SOURCE + READING,
});
writePage("/submissions/", {
  title: "Submissions", narrow: false, script: true, noindex: true,
  description: "Every suggestion made to the Atlas of Spheres, with its state: pending, accepted, rejected.",
  body: `<h1>Submissions</h1>
<p class="lede">Everything readers have suggested, newest first. Pending submissions show their reference and cell; the description and value appear once a moderator has decided. Accepted submissions link to what they became.</p>
<p><a class="button" href="/contribute/">Add information</a></p>
<div id="submissions" data-filter="all"><p class="legend">The list is loaded from the server and needs JavaScript.</p></div>${lookup}`,
});
for (const [kind, title, other] of [["confirm", "Confirmations", ["doubts", "Doubts"]], ["doubt", "Doubts", ["confirmations", "Confirmations"]]]) {
  writePage(`/votes/${kind === "confirm" ? "confirmations" : "doubts"}/`, {
    title: `Expert votes: ${title.toLowerCase()}`, script: true, noindex: true,
    description: `${title} by experts of statements in the Atlas of Spheres.`,
    body: `<h1>Expert votes: ${title.toLowerCase()}</h1>
<p class="lede">Every statement in the atlases has two buttons. <strong>✓ confirm</strong>: “${esc(VOTE_HELP.confirm)}” <strong>⚑ doubt</strong>: “${esc(VOTE_HELP.doubt)}”</p>
<p>${kind === "doubt" ? "Doubts are the list of what to investigate. A reason given with a doubt appears here once a moderator has read it; reasons are in the public domain (CC0 1.0). Once a doubt is cleared (the entry corrected, or the source re-read and confirmed), a moderator marks it resolved with a comment; it then moves to the end of this list." : "Confirmations are counts, not proofs."} Votes are anonymous: the server keeps one vote per browser and statement, a hash of a random number your browser made up, and no names. They sort, they do not prove. See also: <a href="/votes/${other[0]}/">${other[1].toLowerCase()}</a>.</p>
<div id="votelist" data-kind="${kind}"><p class="legend">The list is loaded from the server and needs JavaScript.</p></div>${lookup}`,
  });
}

// ---------- text pages ----------
const textVars = {
  contact: env.SITE_CONTACT, author: env.SITE_AUTHOR, repo: REPO,
  address: { html: env.SITE_ADDRESS.split("|").map((l) => "<br>" + esc(l)).join("") },
  // The tooltip is an easter egg (Konrad, 2026-12-07): Camus, on the figure pushing its sphere up the books.
  logo: { html: `<img class="about-logo" src="/assets/logo.svg" alt="${esc(OG_LOGO)}" title="Il faut imaginer Sisyphe heureux" width="300" height="236">` },
  entries: B.counts.entries, families: B.counts.families, rules: B.counts.rules, tables: B.counts.tables, table_cells: B.counts.table_cells,
  map_rules: B.counts.map_rules, atlases: B.atlases.length, maps: V.maps.length, commit: VERSION, date: VDATE, release: RELEASE || "unreleased",
  cells: B.counts.cells, open_cells: B.open_cells.length, refs: B.references.length, errata: B.counts.errata, efforts: B.counts.efforts,
  checked: B.counts.by_verification.citation_checked || 0, unverified: B.counts.by_verification.unverified || 0, lean_statements: LS.statements,
  lean_proofs: LS.audit?.proved ?? LN.statements.filter((s) => s.audit === "proved").length,
  // About's benchmark paragraph (research/llm-benchmark.md): the statements a proof of which is a proof in Lean
  lean_mathlib_only: LS.mathlib_only,
  // who set the levels (UX review 2026-12-06): the about page says how many checks were Claude's
  // over the same collections as counts.by_verification (map rules included)
  checked_by_claude: [...B.entries, ...B.families, ...B.rules, ...B.tables, ...B.map_rules].filter((it) => it.verification?.level === "citation_checked" && byModel(it.verification)).length,
  // the top rung: items whose Lean statements are all proved (leanProved)
  lean_proved: [...B.entries, ...B.families, ...B.rules, ...B.tables, ...B.map_rules].filter((it) => leanProved(it.id)).length,
};
textVars.checked_by_people = textVars.checked - textVars.checked_by_claude;
textVars.cite_atlas = { html: citeBlock("cite-atlas", citeArgs("spheres", CIT.title, "/"), "the atlas") };
// /conventions/, "Bases" (UX review 2026-12-07): every base from the data, the atlases that show it (opened over it), the
// bases it lies below (`specializes`: their entries reach it, as far as their hypotheses allow) and its description.
textVars.bases_table = { html: `<div class="tablewrap"><table class="bases"><thead><tr><th scope="col">Base</th><th scope="col">Atlases</th>` +
  `<th scope="col">Takes the entries of</th><th scope="col">What the atlas assumes</th></tr></thead><tbody>` +
  V.bases.filter((b) => ATLAS_ORDER.some((aid) => atlases[aid].bases.includes(b.id))).map((b) => {
    const shown = ATLAS_ORDER.filter((aid) => atlases[aid].bases.includes(b.id)).map((aid) =>
      `<a href="${atlasPath(aid)}${defaultBase(atlases[aid]) === b.id ? "" : `?base=${encodeURIComponent(b.id)}`}">${atlasTag(aid)}</a>`);
    const above = (b.specializes || []).filter((x) => bases[x]).map((x) => inline(bases[x].label, x));
    return `<tr id="base-${esc(b.id)}"><td>${inline(b.label, b.id)}</td><td>${shown.join("<br>")}</td><td>${above.join("<br>") || "—"}</td>` +
      `<td>${b.description ? inline(b.description, b.id) : "—"}</td></tr>`;
  }).join("") + `</tbody></table></div>` };
// /conventions/, "The signs of the atlases" (web/lib/signs.mjs).
textVars.signs_table = { html: `<div class="tablewrap"><table><thead><tr><th scope="col">Atlas</th><th scope="col">What its sign says</th></tr></thead><tbody>` + [
  ["motivic_stable", "three bars: its maps lead on to the C₂-equivariant and the classical atlas; unbroken: stable"],
  ["motivic_unstable", "the same three bars, in pieces: unstable"],
  ["eta_periodic", "three bars with one gap: stable, with η inverted"],
  ["c2_stable", "two bars: its maps lead on to the classical atlas; unbroken: stable"],
  ["c2_unstable", "two bars in pieces: unstable"],
  ["classical_stable", "one bar, unbroken: stable"],
  ["classical_unstable", "one bar in pieces: unstable"],
  ["etale", "dots instead of bars: the ℓ-completed spheres (the maps to it add no bar to the other signs)"],
].filter(([aid]) => atlases[aid]).map(([aid, what]) => `<tr><td><a href="${atlasPath(aid)}">${atlasTag(aid)}</a></td><td>${esc(what)}</td></tr>`).join("") + `</tbody></table></div>` };
// /data/ (research/archive/data-api.md, Konrad 2026-12-07): the cells files written by scripts/export_cells.py beside the bundle,
// one with every atlas and one per atlas, listed with their counts and sizes; copied into dist/data/ below.
const CELL_FILES = ["cells.json", ...ATLAS_ORDER.map((id) => `${atlases[id].path}-cells.json`)];
for (const f of CELL_FILES) if (!existsSync(join(DATA_DIR, f))) throw new Error(`build/data/${f} is missing: run scripts/build_browser_data.py`);
const sizeText = (n) => (n >= 1048576 ? `${(n / 1048576).toFixed(1)} MB` : `${Math.max(1, Math.round(n / 1024))} kB`);
const fileRow = (href, what, cells, values, buf) => `<tr><td><a href="${href}"><code>${esc(href.replace("/data/", ""))}</code></a></td><td>${what}</td><td>${cells}</td><td>${values}</td>` +
  `<td>${sizeText(buf.length)}, ${sizeText(gzipSync(buf).length)} gzipped</td></tr>`;
textVars.data_files = { html: `<div class="tablewrap"><table class="data-files"><thead><tr><th scope="col">File in <code>/data/</code></th><th scope="col">Atlas</th><th scope="col">Cells</th><th scope="col">Values</th><th scope="col">Size</th></tr></thead><tbody>` +
  CELL_FILES.map((f) => {
    const buf = readFileSync(join(DATA_DIR, f));
    const d = JSON.parse(buf.toString("utf8"));
    const what = f === "cells.json" ? "all" : inline(d.atlases[0].label, f);
    return fileRow(`/data/${f}`, what, d.counts.cells, d.counts.values, buf);
  }).join("") + `</tbody></table></div>` };
textVars.data_example = { html: `<pre><code>${esc(`import json, urllib.request

url = "${ORIGIN}/data/classical-unstable-cells.json"
cells = json.load(urllib.request.urlopen(url))["cells"]
# pi_{n+k}(S^n) for k = 3, as the site shows it on the integral base
for c in cells:
    if c["coords"]["k"] == 3:
        v = c["shown"]["sections"].get("integral")
        if v:
            print(c["group"], v["plain"], v["status"], c["url"])`)}</code></pre>` };
// The text pages describe the write path only where it runs: {{#write}}…{{/write}} is kept with SPHERES_WRITE on and
// dropped with it off, {{^write}}…{{/write}} the other way round. Markers may sit inside a paragraph or on lines of
// their own; they do not nest.
// {{#repo}}…{{/repo}} likewise, kept only with PUBLIC_REPO set.
const FLAGS = { write: WRITE, repo: !!REPO };
const writeOnly = (src) => src.replace(/\{\{([#^])(write|repo)\}\}([\s\S]*?)\{\{\/\2\}\}/g, (_m, k, flag, text) => ((k === "#") === FLAGS[flag] ? text : ""));
for (const [slug, title, desc] of [["data", "Data", "The Atlas of Spheres as data, CC BY 4.0: every cell with its values, sources and status as JSON, one file per atlas and one with all, and the results they rest on."],
  ["conventions", "Conventions", "Indexing and notation of every atlas: motivic spheres S^{p,q}, classical, C₂-equivariant and étale spheres, the maps between them, values, status and verification."],
  ["news", "What's new", "What changed in each release of the Atlas of Spheres; the first, the initial release, is still to come."],
  ["about", "About", "What the Atlas of Spheres is, why the atlases are shown together, how to read it, how its content is made and checked, how to contribute, licences and versions."],
  ["impressum", "Impressum", "Legal notice of the Atlas of Spheres: who is responsible for the site and its content, and how to reach them."],
  ["privacy", "Privacy", WRITE ? "What the Atlas of Spheres keeps about its readers: no cookies, no tracking, no access logs; what suggestions and expert votes store, and for how long."
    : "What the Atlas of Spheres keeps about its readers: no cookies, no tracking, no storage, no access logs."]]) {
  // About has the atlas's citation with copy buttons and the reader's access date (app.js)
  page(`/${slug}/`, { title, description: desc, body: blocks(writeOnly(readFileSync(join(ROOT, "web/content", `${slug}.md`), "utf8")), slug, textVars), narrow: true, script: slug === "about" });
}

// ---------- write ----------
rmSync(OUT, { recursive: true, force: true });
mkdirSync(OUT, { recursive: true });
for (const [path, html] of pages) {
  mkdirSync(join(OUT, path), { recursive: true });
  writeFileSync(join(OUT, path, "index.html"), html);
}
page("/404/", { title: "Not found", description: "Page not found.", canonical: null, noindex: true, body: `<h1>Not found</h1><p>There is no page at this address. Try the <a href="/">atlases</a> or the <a href="/refs/">references</a>.</p>`, narrow: true });
writeFileSync(join(OUT, "404.html"), pages.get("/404/"));
for (const [path, text] of writeLater) {
  mkdirSync(dirname(join(OUT, path)), { recursive: true });
  writeFileSync(join(OUT, path), text);
}
pages.delete("/404/");
mkdirSync(join(OUT, "assets/data"), { recursive: true });
for (const [name, text] of DATA) writeFileSync(join(OUT, "assets/data", name), text);
mkdirSync(join(OUT, "assets/katex"), { recursive: true });
for (const f of ["style.css", "nojs.css", "app.js", "grid-core.js", "gridmap.js", "coef.js", "cite.js", "download.js", "favicon.svg", "logo.svg", "logo-mark.svg", "apple-touch-icon.png", "icon-512.png", "logo-1024.png"]) cpSync(join(ROOT, "web/assets", f), join(OUT, "assets", f));
for (const name of OG) cpSync(join(OG_DIR, `${name}.png`), join(OUT, "assets/og", `${name}.png`));
// KaTeX's stylesheet with font-display: swap instead of block (SEO audit 2026-12-07: with block, formulas stay invisible
// until their font is loaded); the build fails below if a `block` is left.
writeFileSync(join(OUT, "assets/katex/katex.min.css"), readFileSync(join(ROOT, "node_modules/katex/dist/katex.min.css"), "utf8")
  .replace(/font-display:\s*block/g, "font-display:swap"));
cpSync(join(ROOT, "node_modules/katex/dist/fonts"), join(OUT, "assets/katex/fonts"), { recursive: true });
cpSync(join(ROOT, "node_modules/katex/LICENSE"), join(OUT, "assets/katex/LICENSE.txt"));
cpSync(join(dirname(BUNDLE), "atlas.json"), join(OUT, "atlas.json"));
// The server's rebuild after an accepted contribution has no Lean toolchain; it reads the audit back
// from the live site (site/build-server.sh).
if (PROVED_JSON) writeFileSync(join(OUT, "lean-proved.json"), JSON.stringify({ generated: VDATE, commit: VERSION, statements: PROVED_JSON }, null, 1) + "\n");
if (existsSync(join(dirname(BUNDLE), "lean-audit.json"))) cpSync(join(dirname(BUNDLE), "lean-audit.json"), join(OUT, "lean-audit.json"));
cpSync(join(ROOT, "schema/atlas.schema.json"), join(OUT, "atlas.schema.json"));
if (READING_LIST) cpSync(READING_LIST_FILE, join(OUT, "contribute/reading-list.json"));
mkdirSync(join(OUT, "data"), { recursive: true });
cpSync(DATA_DIR, join(OUT, "data"), { recursive: true });
for (const f of ["cells.schema.json", "page.schema.json"]) cpSync(join(ROOT, "schema", f), join(OUT, "data", f));
// The write path's endpoints and the moderation are no pages for search engines.
writeFileSync(join(OUT, "robots.txt"), STAGING ? "User-agent: *\nDisallow: /\n" : `User-agent: *\nContent-Signal: search=yes, ai-input=yes, ai-train=yes\nAllow: /\nDisallow: /api/\nDisallow: /mod/\nSitemap: ${ORIGIN}/sitemap.xml\n`);
// /llms.txt (llmstxt.org): where programs and agents find the data, rather than scraping the pages (research/archive/data-api.md).
// It promises /stem/<k>/ for every k of a range: the stems are that range, without a gap (checked below).
const STEM_KS = [...STEM_PAGE.keys()].sort((x, y) => x - y);
const STEM_IDX = STEM_KS.filter((k) => !pageMeta.get(STEM_PAGE.get(k))?.noindex); // the pages that may be indexed (the last may be noindex)
const mb = (f) => `${(statSync(join(OUT, f)).size / 1048576).toFixed(statSync(join(OUT, f)).size > 10485760 ? 0 : 1)} MB`;
writeFileSync(join(OUT, "llms.txt"), `# ${SITE}

> Curated, citable atlases of the homotopy groups of spheres, one per homotopy theory (classical, motivic,
> C2-equivariant, étale, η-periodic; unstable and stable), joined by the maps between them. Every value cites its
> source with a locator and states its hypotheses; \`status\` is the state of mathematics, \`verification.level\` the
> state of this atlas (unverified, citation_checked, proved in Lean). Data CC BY 4.0, code Apache 2.0.

Read the JSON files below instead of the HTML pages. The pages of atlases, tables and items with a data file link it in
their head (\`<link rel="alternate" type="application/json">\`); the stem and sphere pages do not: their values are in the
cells file of their atlas. Cite a release and commit (${RELEASE || "unreleased"}, ${VERSION}).

## Data

- [All cells](${ORIGIN}/data/cells.json): every cell of every atlas with value, status, sources and verification, ${mb("data/cells.json")} ([schema](${ORIGIN}/data/cells.schema.json))
${B.atlases.map((a) => `- [${plainLabel(a.label)}](${ORIGIN}/data/${a.path}-cells.json): the cells of one atlas`).join("\n")}
- [The whole dataset](${ORIGIN}/atlas.json): entries, families, rules, maps, references, techniques, ${mb("atlas.json")} ([schema](${ORIGIN}/atlas.schema.json))
- [Data overview](${ORIGIN}/data/): what each file holds, and which fields are stable

## Pages

${B.atlases.map((a) => `- [${plainLabel(a.label)}](${ORIGIN}/${a.path}/): the grid`).join("\n")}
${SPHERE_NS.length ? `- [Homotopy groups of S^n, one page per sphere](${ORIGIN}${sphereUrl(SPHERE_NS[0])}): ${ORIGIN}${atlasPath(GU.id)}s/<n>/ for n = ${SPHERE_NS[0]} to ${SPHERE_NS.at(-1)}, every group pi_{n+k}(S^n) with value, status and source\n` : ""}${STEM_PAGE.size ? `- [Stable stems, one page per stem](${ORIGIN}${STEM_PAGE.values().next().value}): ${ORIGIN}${atlasPath(GS.id)}stem/<k>/ for k = ${STEM_IDX[0]} to ${STEM_IDX.at(-1)}, the stem pi_k^s with value, status and source, and the entries about it (all listed on ${ORIGIN}${atlasPath(GS.id)}#by-stem)\n` : ""}- [About](${ORIGIN}/about/): what the atlas is, how to cite
- [Conventions](${ORIGIN}/conventions/): notation, the marks in the grids, what the statuses mean
- [Lean](${ORIGIN}/lean/): the Lean statements and which are proved
- [References](${ORIGIN}/refs/)

## Optional

- [Open problems](${ORIGIN}/open/)
- [Dissent](${ORIGIN}/dissent/): errors and disagreements in the literature
- [Contribute](${ORIGIN}/contribute/)${REPO ? `\n- [Repository](${REPO}): the data (data/atlas.yaml, CC BY 4.0), the generator and the Lean statements (Apache 2.0)` : ""}
`);
// Only pages that are their own canonical and may be indexed (a paged atlas's landing page points to its default sphere).
const inSitemap = [...pages.keys()].filter((p) => pageMeta.get(p).canonical === p && !pageMeta.get(p).noindex);
writeFileSync(join(OUT, "sitemap.xml"), `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n` +
  inSitemap.map((p) => `<url><loc>${ORIGIN}${p}</loc>${pageMeta.get(p).lastmod ? `<lastmod>${pageMeta.get(p).lastmod}</lastmod>` : ""}</url>`).join("\n") + `\n</urlset>\n`);

// ---------- checks ----------
const files = [];
const walk = (d) => readdirSync(d).forEach((n) => { const f = join(d, n); statSync(f).isDirectory() ? walk(f) : files.push(f); });
walk(OUT);
const problems = [];
// A link to an anchor lands on an element of that id (2026-12-07: the Lean statements of the tables and the names of
// TauCeti.lean moved to pages of their own). #cell= and #sel= are read by app.js, not ids.
const idsIn = new Map();
const idsOf = (f) => idsIn.get(f) ?? idsIn.set(f, new Set([...readFileSync(f, "utf8").matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]))).get(f);
for (const f of files.filter((x) => x.endsWith(".html"))) {
  const html = readFileSync(f, "utf8");
  if (/__[A-Z_]+__|\{\{\w+\}\}/.test(html)) problems.push(`${relative(OUT, f)}: unfilled placeholder`);
  // TeX sources in KaTeX annotations may contain "a<p" (escaped as a&lt;p): not a tag shown as text
  if (/&lt;\/?(br|p|a|em|strong|code|div|span|ul|li)\b/.test(html.replace(/<annotation\b[^>]*>[\s\S]*?<\/annotation>/g, ""))) problems.push(`${relative(OUT, f)}: escaped HTML tag visible as text`);
  for (const m of html.matchAll(/(?:href|src)="(\/[^"#?]*)/g)) {
    const t = m[1];
    const ok = existsSync(join(OUT, t)) && (statSync(join(OUT, t)).isFile() || existsSync(join(OUT, t, "index.html")));
    if (!ok) problems.push(`${relative(OUT, f)}: broken link ${t}`);
  }
  for (const m of html.matchAll(/href="(\/[^"#?]*)?(?:\?[^"#]*)?#([^"=]+)"/g)) {
    const to = m[1] ? join(OUT, m[1], m[1].endsWith("/") ? "index.html" : "") : f;
    if (to.endsWith(".html") && existsSync(to) && !idsOf(to).has(m[2].replace(/&amp;/g, "&"))) problems.push(`${relative(OUT, f)}: link to a missing anchor ${m[1] || ""}#${m[2]}`);
  }
  if (Buffer.byteLength(html) > MAX_PAGE_BYTES) problems.push(`${relative(OUT, f)}: ${(Buffer.byteLength(html) / 1048576).toFixed(1)} MB, more than the 2 MB a page may have`);
  for (const m of html.matchAll(/data-(?:src|preview)="([^"]*)"/g)) if (!DATA.has(m[1])) problems.push(`${relative(OUT, f)}: data module ${m[1]} missing`);
  if (/<script(?![^>]*(type="module" src="\/assets\/(app|download)\.js"|type="application\/(ld\+)?json"))/.test(html)) problems.push(`${relative(OUT, f)}: unexpected script`);
  for (const m of html.matchAll(/<script type="application\/ld\+json">([\s\S]*?)<\/script>/g)) {
    try {
      const ld = JSON.parse(m[1]);
      if (ld["@context"] !== "https://schema.org") throw new Error("no @context");
      // every @id a page points to is defined on the page or is one of the site's fixed nodes (home page); every Dataset
      // has a licence (Google Dataset Search needs name, description and, best, licence and a source or a distribution)
      const nodes = ld["@graph"] || [ld], defined = new Set(nodes.map((n) => n["@id"]).filter(Boolean));
      const site = new Set([`${ORIGIN}/#website`, `${ORIGIN}/#author`, `${ORIGIN}/#dataset`, ...B.atlases.map((a) => atlasDatasetId(a.id))]);
      const refsIn = (v) => (Array.isArray(v) ? v.flatMap(refsIn) : v && typeof v === "object" ? (Object.keys(v).length === 1 && v["@id"] ? [v["@id"]] : Object.values(v).flatMap(refsIn)) : []);
      for (const n of nodes) for (const id of refsIn(Object.values(n))) if (!defined.has(id) && !site.has(id)) problems.push(`${relative(OUT, f)}: JSON-LD points to ${id}, defined nowhere`);
      for (const n of nodes.filter((x) => x["@type"] === "Dataset")) if (!n.license || !n.description || !(n.distribution || n.isBasedOn || n.hasPart)) problems.push(`${relative(OUT, f)}: Dataset without licence, description, or distribution/source`);
    } catch (e) { problems.push(`${relative(OUT, f)}: JSON-LD ${e.message}`); }
  }
  if ((html.match(/<title>/g) || []).length !== 1 || (html.match(/<meta name="description"/g) || []).length !== 1) problems.push(`${relative(OUT, f)}: not one title and one description`);
  if (/\son[a-z]+=/i.test(html.replace(/<script type="application\/json"[\s\S]*?<\/script>/g, ""))) problems.push(`${relative(OUT, f)}: inline event handler`);
}
// Search: every indexable page has a title of its own and a description of a useful length; canonicals point to
// pages that are their own canonical; the sitemap lists exactly the indexable pages; staging hides everything.
const seen = new Map(), seenDesc = new Map();
const indexable = new Set();
for (const [p, m] of pageMeta) {
  if (p === "/404/") continue;
  // Titles and descriptions say what the page answers (SEO audit 2026-12-07): a description adds to the title instead of
  // repeating it, reads as text (no TeX braces, no "1 cells"); an atlas's or item's title names homotopy groups or a
  // table, or states a value (π₆₁ˢ = 0).
  const own = m.title.replace(` · ${SITE}`, "");
  if (m.description === own || m.description.startsWith(own)) problems.push(`${p}: description repeats the title`);
  if (/[{}\\]/.test(m.description)) problems.push(`${p}: description has a brace or backslash: ${m.description}`);
  if (/[{}\\]/.test(m.title)) problems.push(`${p}: title has a brace or backslash: ${m.title}`);
  if (descText(m.title).length > 130) problems.push(`${p}: title of ${descText(m.title).length} characters (search results show about 60): ${m.title}`);
  if (/\b1 (cells|values|groups|results)\b/.test(m.description)) problems.push(`${p}: description says "1 …s"`);
  const [top, kindDir] = p.split("/").slice(1);
  if (atlasesByPath[top] && (p === `/${top}/` || ["e", "f", "r", "t", "s"].includes(kindDir)) && !(/homotopy groups?\b|\btables?\b|\bstems\b/i.test(own) || /^π[^:]* = /.test(own)))
    problems.push(`${p}: title "${own}" names neither homotopy groups, stems nor a table, nor states a value`);
  if (m.canonical && (!pages.has(m.canonical) || pageMeta.get(m.canonical).canonical !== m.canonical)) problems.push(`${p}: canonical ${m.canonical} is not a page that is its own canonical`);
  if (m.noindex || m.canonical !== p) continue;
  if (seen.has(m.title)) problems.push(`${p}: title "${m.title}" also on ${seen.get(m.title)}`);
  seen.set(m.title, p);
  if (seenDesc.has(m.description)) problems.push(`${p}: description also on ${seenDesc.get(m.description)}`);
  seenDesc.set(m.description, p);
  indexable.add(p);
  if (m.description.length < 50 || m.description.length > 170) problems.push(`${p}: description has ${m.description.length} characters, not 50–170`);
}
if (STEM_KS.some((k, i) => k !== STEM_KS[0] + i)) problems.push(`llms.txt: the stem pages ${STEM_KS[0]}–${STEM_KS.at(-1)} have a gap`);
for (const k of STEM_KS) if (!pages.has(STEM_PAGE.get(k))) problems.push(`${STEM_PAGE.get(k)}: no stem page`);
const katexCss = readFileSync(join(OUT, "assets/katex/katex.min.css"), "utf8");
if (/font-display:\s*(?!swap)/.test(katexCss) || !katexCss.includes("font-display:swap")) problems.push("assets/katex/katex.min.css: a font-display other than swap");
const sm = readFileSync(join(OUT, "sitemap.xml"), "utf8");
const smPaths = [...sm.matchAll(/<loc>([^<]*)<\/loc>/g)].map((m) => m[1].slice(ORIGIN.length));
if (smPaths.length !== indexable.size || smPaths.some((p) => !indexable.has(p))) problems.push(`sitemap.xml: ${smPaths.length} URLs, expected the ${indexable.size} indexable pages`);
if (STAGING && (!readFileSync(join(OUT, "robots.txt"), "utf8").includes("Disallow: /\n") || [...pages.values()].some((h) => !h.includes('<meta name="robots" content="noindex, nofollow">')))) problems.push("staging: robots.txt or a page does not hide the site");
if (problems.length) {
  console.error(problems.slice(0, 40).join("\n"));
  throw new Error(`build: ${problems.length} problem(s)`);
}
const ts = texStats();
const big = files.filter((f) => f.endsWith(".html")).map((f) => [statSync(f).size, relative(OUT, f)]).sort((x, y) => y[0] - x[0])[0];
console.log(`build: ${pages.size + 1} pages, ${files.length} files, ${texCount()} formulas (${ts.plain} inline as plain HTML, ${ts.katex} by KaTeX` +
  `${ts.mismatch.length ? `, ${ts.mismatch.length} of them read differently by plainmath.mjs` : ""}), ${groupPageCounts.sphere} sphere and ${groupPageCounts.stem} stem pages (${groupPageCounts.noindex} noindex), largest page ${big[1]} ${(big[0] / 1048576).toFixed(2)} MB, ${DATA.size} data modules, ${STAGING ? "STAGING (noindex)" : "public"} -> ${relative(ROOT, OUT)}/`);
