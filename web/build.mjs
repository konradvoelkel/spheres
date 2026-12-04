// Static site build: build/atlas-bundle.json -> dist/. KaTeX runs here, never in the browser.
//   node web/build.mjs [--bundle build/atlas-bundle.json] [--out dist] [--env site/site.env]
// Fails on: KaTeX errors (strict), unfilled placeholders, broken internal links, missing env keys.
import { readFileSync, writeFileSync, mkdirSync, rmSync, cpSync, existsSync, readdirSync, statSync } from "node:fs";
import { dirname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";
import { blocks, inline, tex, esc, texCount } from "./lib/md.mjs";
import { parseState, variantFor, layout } from "./assets/grid-core.js";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const arg = (k, d) => { const i = process.argv.indexOf(k); return i > 0 ? process.argv[i + 1] : d; };
const BUNDLE = join(ROOT, arg("--bundle", "build/atlas-bundle.json"));
const OUT = join(ROOT, arg("--out", "dist"));
const ENVF = join(ROOT, arg("--env", "site/site.env"));

// ---------- configuration ----------
const env = Object.fromEntries(readFileSync(ENVF, "utf8").split("\n")
  .filter((l) => l.trim() && !l.trim().startsWith("#")).map((l) => [l.slice(0, l.indexOf("=")).trim(), l.slice(l.indexOf("=") + 1).trim()]));
for (const k of ["SITE_ORIGIN", "SITE_AUTHOR", "SITE_CONTACT", "SITE_ADDRESS", "STAGING"]) {
  if (!env[k]) throw new Error(`site.env: ${k} is missing or empty`);
}
if (!["0", "1"].includes(env.STAGING)) throw new Error("site.env: STAGING must be 0 or 1");
const STAGING = env.STAGING === "1";
const ORIGIN = env.SITE_ORIGIN.replace(/\/$/, "");

const B = JSON.parse(readFileSync(BUNDLE, "utf8"));
const V = B.vocabularies;
const bases = Object.fromEntries(V.bases.map((b) => [b.id, b]));
const techniques = Object.fromEntries(V.techniques.map((t) => [t.id, t]));
const refs = Object.fromEntries(B.references.map((r) => [r.id, r]));
const entries = Object.fromEntries(B.entries.map((e) => [e.id, e]));
const families = Object.fromEntries(B.families.map((f) => [f.id, f]));
const rules = Object.fromEntries(B.rules.map((r) => [r.id, r]));
const targetsById = Object.fromEntries(B.external_targets.map((t) => [t.id, t]));
const VERSION = `${B.version.commit}${B.version.dirty ? "+dirty" : ""}`;
const VDATE = B.version.date || "";

// ---------- helpers ----------
const STATUS_LABEL = { proved: "proved", conditional: "conditional", conjecture: "conjecture", open_unknown: "open / unknown" };
const VERIF_LABEL = { unverified: "unverified", citation_checked: "citation checked", expert_reviewed: "expert reviewed" };
const MAP_LABEL = { iso: "isomorphism", injective: "injective", surjective: "surjective", nonzero: "non-zero", zero: "zero", unknown: "unknown" };
const ORIGIN_LABEL = { entry: "entry", family: "family", rule_iso: "isomorphism rule", rule_vanishing: "vanishing rule" };
const statusBadge = (s) => `<span class="badge ${s}">${STATUS_LABEL[s]}</span>`;
const verifBadge = (v) => `<span class="badge ${v.level}" title="${esc(v.note || "")}">${VERIF_LABEL[v.level]}</span>`;
const piTex = (a, b, p, q) => `\\pi_{${a},${b}}(S^{${p},${q}})`;
const itemUrl = (kind, id) => `/${{ entry: "e", family: "f", rule: "r" }[kind]}/${id}/`;
const itemOf = (id) => (entries[id] ? ["entry", entries[id]] : families[id] ? ["family", families[id]] : rules[id] ? ["rule", rules[id]] : [null, null]);

const UNI = [[/\\mathbb\{A\}/g, "𝔸"], [/\\mathbb\{P\}/g, "ℙ"], [/\\mathbb\{G\}/g, "𝔾"], [/\\mathbb\{C\}/g, "ℂ"],
  [/\\mathbb\{R\}/g, "ℝ"], [/\\mathbb\{Z\}/g, "ℤ"], [/\\mathbb\{F\}/g, "𝔽"], [/\\smallsetminus\s*/g, "∖"], [/\\wedge\s*/g, "∧"],
  [/\\geq\s*/g, "≥"], [/\\pi/g, "π"], [/\\operatorname\{([^}]*)\}/g, "$1 "], [/\\math(?:rm|bf)\{([^}]*)\}/g, "$1"],
  [/\^1/g, "¹"], [/\^2/g, "²"], [/\^3/g, "³"]];
/** Readable plain text from a label with $math$: for <title>, aria labels and the drawer. */
function plainLabel(md) {
  let s = String(md).replace(/\$/g, "");
  for (const [re, to] of UNI) s = s.replace(re, to);
  return s.replace(/\\[a-zA-Z]+/g, "").replace(/[{}]/g, "").replace(/\s+/g, " ").trim();
}
const titleHtml = (it) => inline(it.title, `title of ${it.id}`);
const titlePlain = (it) => plainLabel(it.title);
const baseLabel = (id) => inline(bases[id]?.label ?? id, `base ${id}`);

function sphereAlias(p, q) {
  if (p === 2 && q === 1) return "\\simeq\\mathbb{P}^1";
  if (q > 0 && p === 2 * q - 1) return `\\simeq\\mathbb{A}^{${q}}\\smallsetminus 0`;
  if (q > 0 && p === 2 * q) return `\\simeq(\\mathbb{P}^1)^{\\wedge ${q}}`;
  if (q === 0) return `=S^{${p}}_s`;
  if (p === q) return q === 1 ? "=\\mathbb{G}_m" : `=\\mathbb{G}_m^{\\wedge ${q}}`;
  return `=S^{${p - q}}_s\\wedge\\mathbb{G}_m^{\\wedge ${q}}`;
}

function shortRef(r) {
  const names = r.authors.map((a) => a.split(" ").slice(-1)[0]);
  return `${names.length > 2 ? names.join("–") : names.join("–")} ${r.year}`;
}

function refLinks(r) {
  const out = [];
  if (r.arxiv) out.push(`<a href="https://arxiv.org/abs/${esc(r.arxiv)}">arXiv:${esc(r.arxiv)}</a>`);
  if (r.doi) out.push(`<a href="https://doi.org/${esc(r.doi)}">doi:${esc(r.doi)}</a>`);
  if (r.url) out.push(`<a href="${esc(r.url)}">link</a>`);
  return out.join(" · ");
}

function citeList(cits, where) {
  if (!cits || !cits.length) return "<p>No citation.</p>";
  return `<ol class="cites">${cits.map((c) => {
    const r = refs[c.ref];
    return `<li><a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(r))}</a>${c.locator ? `, ${esc(c.locator)}` : ""}` +
      `${c.note ? ` — ${inline(c.note, where)}` : ""}</li>`;
  }).join("")}</ol>`;
}

function techList(ts) {
  if (!ts || !ts.length) return "<p>None recorded.</p>";
  return `<ul>${ts.map((t) => `<li><a href="/techniques/${t.id}/">${esc(techniques[t.id].label)}</a> <span class="badge">${t.role}</span></li>`).join("")}</ul>`;
}

const NAV = [["/", "Explorer"], ["/techniques/", "Techniques"], ["/projection/", "Projection"], ["/refs/", "References"],
  ["/lean/", "Lean"], ["/conventions/", "Conventions"], ["/about/", "About"]];

const pages = new Map();
function page(path, { title, description, body, narrow = false, script = false, canonical = path }) {
  if (pages.has(path)) throw new Error(`duplicate page ${path}`);
  const cur = path === "/" || path.startsWith("/s/") ? "/" : "/" + path.split("/")[1] + "/";
  const html = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)} · Motivic Sphere Atlas</title>
<meta name="description" content="${esc(description)}">
${STAGING ? '<meta name="robots" content="noindex, nofollow">\n' : ""}<link rel="canonical" href="${ORIGIN}${canonical}">
<link rel="icon" href="/assets/favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="/assets/katex/katex.min.css">
<link rel="stylesheet" href="/assets/style.css">
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
${STAGING ? '<p class="staging">Preview: content under review. Please do not cite yet.</p>\n' : ""}<header class="site">
<a class="brand" href="/">Unstable Motivic Homotopy Atlas</a>
<nav aria-label="Main">${NAV.map(([h, t]) => `<a href="${h}"${h === cur ? ' aria-current="page"' : ""}>${t}</a>`).join("")}</nav>
</header>
<main id="main"${narrow ? ' class="narrow"' : ""}>
${body}
</main>
<footer>
Dataset ${esc(VERSION)}${VDATE ? ` (${esc(VDATE)})` : ""} · data <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a> · code MIT ·
<a href="/atlas.json">atlas.json</a> · <a href="/impressum/">Impressum</a> · <a href="/privacy/">Privacy</a>
</footer>
${script ? '<script type="module" src="/assets/app.js"></script>\n' : ""}</body>
</html>
`;
  pages.set(path, html);
}

// ---------- explorer (one page per sphere) ----------
const D = B.display;
const allItems = {};
for (const [kind, coll] of [["entry", entries], ["family", families], ["rule", rules]]) {
  for (const it of Object.values(coll)) {
    allItems[it.id] = { kind, title: titlePlain(it), url: itemUrl(kind, it.id),
      tp: (it.techniques || []).filter((t) => t.role === "primary").map((t) => t.id),
      tc: (it.techniques || []).filter((t) => t.role !== "primary").map((t) => t.id) };
  }
}
const sphereCount = Object.fromEntries(B.spheres.map((s) => [`${s.p}-${s.q}`,
  s.cells.filter((c) => c.cands.some((x) => x.origin !== "rule_vanishing")).length]));

function itemTemplate(id) {
  const [kind, it] = itemOf(id);
  if (!it) return "";
  return `<template id="item-${id}"><h3>${titleHtml(it)} ${statusBadge(it.status)} ${verifBadge(it.verification)}</h3>` +
    `<div>${inline(it.statement, `${kind} ${id}`)}</div><h4>Citations</h4>${citeList(it.citations, id)}</template>`;
}

function sphereBody(sph, isIndex) {
  const { p, q } = sph;
  const htmlIdx = new Map();
  const H = [];
  const h = (latex, where) => {
    if (!htmlIdx.has(latex)) { htmlIdx.set(latex, H.length); H.push(tex(latex, false, where)); }
    return htmlIdx.get(latex);
  };
  const used = new Set();
  const cells = sph.cells.map((c) => {
    const v = {};
    for (const level of ["sheaf", "sections"]) {
      for (const [base, s] of Object.entries(c.view[level])) {
        if (!s) continue;
        const cand = c.cands[s.c];
        used.add(cand.origin_id);
        if (cand.via) used.add(cand.via);
        v[`${level}|${base}`] = {
          h: h(s.latex, `cell ${c.a},${c.b} of S^${p},${q}`), pl: s.plain, st: s.status, vf: s.verification,
          o: cand.origin, i: cand.origin_id, via: cand.via, d: s.derived,
          tp: cand.techniques.filter((t) => t.role === "primary").map((t) => t.id),
          tc: cand.techniques.filter((t) => t.role !== "primary").map((t) => t.id),
        };
      }
    }
    return { a: c.a, b: c.b, k: c.k, t: c.t, m: c.m, title: h(piTex(c.a, c.b, p, q), "title"), v };
  });
  const data = {
    p, q, html: H, cells, items: allItems, bases: Object.keys(bases), techniques: Object.keys(techniques),
    baseLabels: Object.fromEntries(Object.keys(bases).map((b) => [b, plainLabel(bases[b].label)])),
    mRange: [-1, D.m_max], tRange: [-q, D.t_max],
  };

  // static grid for readers without JavaScript: default state
  const st = parseState("", data.bases, data.techniques);
  const { xs, ys, at } = layout(cells, "mw", data.mRange, data.tRange);
  const rows = ys.map((y) => `<tr><th scope="row">${y}</th>` + xs.map((x) => {
    const c = at.get(x + "," + y);
    const v = c && variantFor(c, st);
    if (!v) return `<td class="empty"></td>`;
    const it = allItems[v.i];
    return `<td><a class="cell" href="${it.url}" data-status="${v.st}" data-origin="${v.o}">${H[v.h]}</a></td>`;
  }).join("") + `</tr>`).join("\n");
  const grid = `<caption>Columns: Milnor–Witt stem m = (a − b) − (p − q); rows: weight shift t = b − q. Sheaves over a perfect field.</caption>
<thead><tr><th scope="col">t \\ m</th>${xs.map((x) => `<th scope="col">${x}</th>`).join("")}</tr></thead><tbody>${rows}</tbody>`;

  const cats = V.technique_categories.map((cat) => {
    const ts = V.techniques.filter((t) => t.category === cat.id);
    if (!ts.length) return "";
    return `<details><summary>${esc(cat.label)} (${ts.length})</summary>` +
      ts.map((t) => `<label><input type="checkbox" name="tech" value="${t.id}"> ${esc(t.label)}</label>`).join("") + `</details>`;
  }).join("");
  const controls = `<details id="filters" class="filters" open><summary>Filters</summary><form id="controls" hidden aria-label="Filters">
<fieldset><legend>Base</legend><select name="base">${Object.keys(bases).map((b) => `<option value="${b}">${esc(plainLabel(bases[b].label))}</option>`).join("")}</select></fieldset>
<fieldset><legend>Show</legend><label><input type="radio" name="level" value="sheaf"> sheaves</label><label><input type="radio" name="level" value="sections"> sections over the base</label></fieldset>
<fieldset><legend>Axes</legend><label><input type="radio" name="axes" value="mw"> Milnor–Witt stem m</label><label><input type="radio" name="axes" value="top"> topological stem k</label></fieldset>
<fieldset><legend>Status</legend>${Object.entries(STATUS_LABEL).map(([k, l]) => `<label><input type="checkbox" name="status" value="${k}"> ${l}</label>`).join("")}
<label>Verification <select name="verif"><option value="all">all</option><option value="checked">only checked</option></select></label></fieldset>
<fieldset><legend>Techniques</legend><label>Highlight <select name="hl"><option value="primary">primary only</option><option value="contrib">primary + contributory</option><option value="dim">dim the rest</option></select></label>
${cats}<p><button type="button" data-clear-tech>Clear techniques</button></p></fieldset>
</form></details>`;

  const picker = `<details class="spheres"${isIndex ? "" : " open"}><summary>Spheres</summary><div class="tablewrap"><table><caption class="legend">Rows q (weight), columns p; number = cells with a result</caption>
<thead><tr><th>q \\ p</th>${Array.from({ length: D.p_max }, (_, i) => `<th>${i + 1}</th>`).join("")}</tr></thead><tbody>` +
    Array.from({ length: D.q_max + 1 }, (_, qq) => `<tr><th>${qq}</th>` + Array.from({ length: D.p_max }, (_, i) => {
      const pp = i + 1;
      if (qq > pp) return "<td></td>";
      const n = sphereCount[`${pp}-${qq}`] ?? 0;
      return `<td><a data-keep-state data-path="/s/${pp}-${qq}/" href="/s/${pp}-${qq}/"${pp === p && qq === q ? ' class="current" aria-current="page"' : ""} title="S^{${pp},${qq}}">${n}</a></td>`;
    }).join("") + `</tr>`).join("") + `</tbody></table></div></details>`;

  const here = [...used].filter((id) => allItems[id]).sort();
  const listing = here.length
    ? `<ul>${here.map((id) => { const [kind, it] = itemOf(id); return `<li><a href="${allItems[id].url}">${titleHtml(it)}</a> <span class="badge">${kind}</span> ${statusBadge(it.status)}</li>`; }).join("")}</ul>`
    : "<p>Nothing catalogued on this sphere yet.</p>";

  return `<h1>${tex(`\\pi_{a,b}(S^{${p},${q}})`, false, "h1")}, ${tex(`S^{${p},${q}}${sphereAlias(p, q)}`, false, "alias")}</h1>
<p class="lede">Simplicial degree ${p - q}, weight ${q}. Each cell is one group or sheaf ${tex("\\pi_{a,b}", false, "lede")}; click it for the value, its status and where it comes from.${isIndex ? ' New here? Start with the <a href="/conventions/">conventions</a>.' : ""}</p>
<div class="explorer">
<div>${controls}${picker}</div>
<div>
<p class="nojs legend">Without JavaScript the grid shows sheaves over a perfect field; each cell links to its source.</p>
<div class="gridwrap"><table id="grid" class="grid">${grid}</table></div>
<p id="counter" aria-live="polite"></p>
<p class="legend"><span>✓ proved</span> <span>◐ conditional</span> <span>◇ conjecture</span> <span>? open / unknown</span> <span>dotted underline: unverified</span> <span>“sh”: sheaf shown in the sections view</span> <span>hatched: nothing catalogued</span></p>
<h2>Results used on this sphere</h2>${listing}
</div>
</div>
<aside id="drawer" hidden aria-label="Cell details"><button type="button" data-close>Close</button><div data-body></div></aside>
<script type="application/json" id="grid-data">${JSON.stringify(data).replace(/</g, "\\u003c")}</script>
${here.map(itemTemplate).join("\n")}`;
}

for (const sph of B.spheres) {
  page(`/s/${sph.p}-${sph.q}/`, {
    title: `Sphere S^{${sph.p},${sph.q}}`,
    description: `Unstable motivic homotopy sheaves of the sphere S^{${sph.p},${sph.q}}: values, status and sources.`,
    body: sphereBody(sph, false), script: true,
  });
}
const def = B.spheres.find((s) => s.p === D.default_target.p && s.q === D.default_target.q);
page("/", {
  title: "Explorer",
  description: "A curated, citeable atlas of unstable motivic homotopy sheaves of motivic spheres, with sources at theorem level.",
  body: sphereBody(def, true), script: true, canonical: "/",
});

// ---------- entries ----------
function implicationCards(e) {
  return `<div class="cards">${e.implications_all.map((im) => {
    const t = im.target ? targetsById[im.target] : null;
    const val = t ? ` = ${tex(t.value_latex, false, `target ${t.id}`)}` : "";
    const map = im.given ? `<p class="map">Map: ${MAP_LABEL[im.map]}${im.at_base ? ` (over ${baseLabel(im.at_base)})` : ""}</p>` : "<p>No information recorded.</p>";
    return `<div class="card${im.applies ? "" : " inapplicable"}"><h3>${inline(im.label, e.id)}</h3><p>${tex(im.group_latex, false, `implication ${e.id}`)}${val}</p>${map}` +
      `${im.note ? `<p>${inline(im.note, e.id)}</p>` : ""}${im.citations?.length ? citeList(im.citations, e.id) : ""}` +
      `${im.applies ? "" : "<p>Needs a base this entry does not cover.</p>"}</div>`;
  }).join("")}</div>`;
}

function valueBlock(it, rendered) {
  const v = it.value;
  let out = `<div class="value">${tex(rendered.latex, true, `value ${it.id}`)}</div>`;
  if (v.extension) {
    const x = v.extension;
    out += `<p>Extension: subobject ${tex(x.sub, false, it.id)}, quotient ${tex(x.quotient, false, it.id)}` +
      `${x.central !== undefined ? `, ${x.central ? "central" : "not central"}` : ""}${x.split ? `, split: ${x.split}` : ""}.` +
      `${x.note ? ` ${inline(x.note, it.id)}` : ""}</p>`;
  }
  if (v.generators?.length) out += `<p>Generators: ${v.generators.map((g) => tex(g.latex, false, it.id) + (g.note ? ` (${esc(g.note)})` : "")).join(", ")}</p>`;
  if (v.bounds) {
    const b = v.bounds;
    out += `<p>Known: ${[...(b.contains || []).map((x) => `contains ${tex(x, false, it.id)}`), ...(b.surjects_onto || []).map((x) => `surjects onto ${tex(x, false, it.id)}`)].join("; ")}${b.note ? ` — ${inline(b.note, it.id)}` : ""}</p>`;
  }
  return out;
}

function baseFacts(it) {
  const req = it.base.requires || [];
  return `${baseLabel(it.base.id)}${req.length ? `, with ${req.map((r) => inline(V.requirements.find((x) => x.id === r).label, it.id)).join(", ")}` : ""}`;
}

function relatedList(it) {
  const parts = [];
  for (const d of it.derived_from || []) {
    const id = d.entry || d.family || d.rule;
    const [kind] = itemOf(id);
    parts.push(`derived from <a href="${itemUrl(kind, id)}">${esc(id)}</a> by ${esc(d.via)}`);
  }
  for (const c of it.conditional_on || []) parts.push(`conditional on <a href="${itemUrl("entry", c)}">${esc(c)}</a>`);
  if (it.supersedes) parts.push(`supersedes <a href="${itemUrl("entry", it.supersedes)}">${esc(it.supersedes)}</a>`);
  return parts.length ? `<ul>${parts.map((x) => `<li>${x}</li>`).join("")}</ul>` : "";
}

const TEX_ACCENTS = { "ä": '{\\"a}', "ö": '{\\"o}', "ü": '{\\"u}', "Ä": '{\\"A}', "Ö": '{\\"O}', "Ü": '{\\"U}',
  "ß": "{\\ss}", "é": "{\\'e}", "è": "{\\`e}", "ø": "{\\o}", "Ø": "{\\O}", "å": "{\\aa}", "–": "--", "—": "---" };
const TEX_SYMBOLS = [[/A¹/g, "$\\mathbb{A}^1$"], [/P¹/g, "$\\mathbb{P}^1$"], [/¹/g, "$^1$"], [/²/g, "$^2$"], [/∖/g, "$\\smallsetminus$"]];
/** Text for a BibTeX field: accents as TeX, a few Unicode symbols as math, $...$ left alone. */
function bibText(s) {
  let out = String(s);
  for (const [re, to] of TEX_SYMBOLS) out = out.replace(re, to);
  return out.replace(/[äöüÄÖÜßéèøØå–—]/g, (c) => TEX_ACCENTS[c]);
}
const bibAuthors = (names) => names.map((n) => bibText(n)).join(" and ");

/** BibTeX for one reference of the atlas. */
function refBibtex(r) {
  const f = [];
  const add = (k, v) => { if (v) f.push(`  ${k.padEnd(13)}= {${v}},`); };
  add("author", bibAuthors(r.authors));
  add("title", `{${bibText(r.title)}}`);
  if (r.type === "article") { add("journal", bibText(r.venue)); add("volume", r.volume); add("pages", r.pages ? r.pages.replace("–", "--") : ""); }
  if (r.type === "book") { add(r.venue && /notes|series/i.test(r.venue) ? "series" : "publisher", bibText(r.venue)); add("volume", r.volume); }
  add("year", String(r.year));
  add("doi", r.doi);
  if (r.arxiv) { add("eprint", r.arxiv); add("archiveprefix", "arXiv"); }
  if (r.url && !r.doi && !r.arxiv) add("url", r.url);
  const type = { article: "article", book: "book" }[r.type] || "misc";
  return `@${type}{${r.id},\n${f.join("\n").replace(/,$/, "")}\n}`;
}

/** BibTeX for the atlas page of an item: who curates it, what, where, when. No note field. */
function itemBibtex(it, kind) {
  const month = VDATE ? ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"][Number(VDATE.slice(5, 7)) - 1] : "";
  return `@misc{spheres:${it.id},
  author       = {${bibText(env.SITE_AUTHOR)}},
  title        = {{${bibText(it.title)}}},
  howpublished = {Unstable Motivic Homotopy Atlas, \\url{${ORIGIN}${itemUrl(kind, it.id)}}},
  year         = {${(VDATE || "2026").slice(0, 4)}},${month ? `\n  month        = ${month},` : ""}
}`.replace(/,\n}$/, "\n}");
}

function citeBox(it, kind) {
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const keys = [...new Set(cits.map((c) => c.ref))];
  const citeCmds = cits.map((c) => `\\cite${c.locator ? `[${c.locator}]` : ""}{${c.ref}}`).join("\n");
  const srcBib = keys.map((k) => refBibtex(refs[k])).join("\n\n");
  return `<h2>How to cite</h2>
<p>The mathematics belongs to its authors: cite the sources, with the locator where the statement is.${keys.length ? "" : " This item has no source yet."}</p>
${cits.some((c) => /^ms\b/.test(c.locator || "")) ? `<p class="legend">“ms” locators are numbered as in Morel’s author manuscript; in the Springer edition its chapters 5–7 are chapters 6–8 (see the note under <a href="/refs/#ref-Morel2012">References</a>).</p>` : ""}
${keys.length ? `<pre id="cite-${it.id}">${esc(citeCmds)}</pre><pre id="srcbib-${it.id}">${esc(srcBib)}</pre><p><button type="button" data-copy="srcbib-${it.id}" hidden>Copy BibTeX of the sources</button></p>` : ""}
<p>To point readers to this page of the atlas as well:</p>
<pre id="bib-${it.id}">${esc(itemBibtex(it, kind))}</pre><p><button type="button" data-copy="bib-${it.id}" hidden>Copy BibTeX of this page</button></p>`;
}

for (const e of B.entries) {
  const c = e.coords;
  const lean = e.lean || { status: "none" };
  const leanBox = lean.status === "none" ? "<p>No Lean statement for this entry.</p>" :
    `<dl class="facts"><dt>Status</dt><dd>${esc(lean.status)}${lean.audit ? ` (audit: ${esc(lean.audit.classification)})` : ""}</dd><dt>File</dt><dd><code>${esc(lean.file)}</code></dd>` +
    `<dt>Declaration</dt><dd><code>${esc(lean.declaration)}</code></dd><dt>Missing mathlib notions</dt><dd>${(lean.mathlib_targets || []).map((t) => `<a href="/lean/#t-${t}"><code>${esc(t)}</code></a>`).join(", ") || "none"}</dd></dl>` +
    (lean.stub ? `<pre id="lean-${e.id}">${esc(lean.stub)}</pre><p><button type="button" data-copy="lean-${e.id}" hidden>Copy stub</button></p>` : "");
  const body = `<p class="legend"><a href="/s/${e.target.p}-${e.target.q}/">${tex(`S^{${e.target.p},${e.target.q}}`, false, "crumb")}</a> › entry</p>
<h1>${titleHtml(e)}</h1>
<p>${tex(`${piTex(e.source.a, e.source.b, e.target.p, e.target.q)},\\quad S^{${e.target.p},${e.target.q}}${sphereAlias(e.target.p, e.target.q)}`, false, e.id)}</p>
<p>${statusBadge(e.status)} ${verifBadge(e.verification)} <span class="badge">${esc(e.level)}</span> <span class="badge">${esc(e.regime)}</span></p>
${valueBlock(e, e.rendered)}
<dl class="facts"><dt>Base</dt><dd>${baseFacts(e)}</dd><dt>Coordinates</dt><dd>k = ${c.k}, t = ${c.t}, m = ${c.m} (s = ${c.s}, weight ${c.w})</dd>
<dt>Group</dt><dd>${esc(e.group_kind.replace("_", " "))}</dd><dt>Added</dt><dd>${esc(e.added)}</dd>
${e.verification.note ? `<dt>Verification note</dt><dd>${inline(e.verification.note, e.id)}</dd>` : ""}</dl>
<h2>Statement</h2><p>${inline(e.statement, e.id)}</p>
${e.sketch ? `<h2>Sketch</h2><p>${inline(e.sketch, e.id)}</p>` : ""}
${relatedList(e)}
<h2>Citations</h2>${citeList(e.citations, e.id)}
<h2>Techniques</h2>${techList(e.techniques)}
<h2>What it says downstream</h2>${implicationCards(e)}
<h2>Lean roadmap</h2>${leanBox}
${citeBox(e, "entry")}`;
  page(`/e/${e.id}/`, { title: titlePlain(e), description: `${titlePlain(e)}: ${e.rendered.plain}. ${STATUS_LABEL[e.status]}, with sources.`, body, script: true });
}

for (const f of B.families) {
  const cellsBySphere = {};
  for (const c of f.cells) (cellsBySphere[`${c.p}-${c.q}`] ??= []).push(c);
  const body = `<p class="legend">family</p><h1>${titleHtml(f)}</h1>
<p>${statusBadge(f.status)} ${verifBadge(f.verification)} <span class="badge">${esc(f.level)}</span></p>
<dl class="facts"><dt>Parameters</dt><dd><code>${esc(f.params.join(", "))}</code> with <code>${esc(f.where)}</code></dd>
<dt>Cells</dt><dd>${tex(`\\pi_{${f.source.a},\\,${f.source.b}}(S^{${f.target.p},\\,${f.target.q}})`.replace(/\*/g, "\\cdot "), false, f.id)}</dd>
<dt>Base</dt><dd>${baseFacts(f)}</dd>
${f.verification.note ? `<dt>Verification note</dt><dd>${inline(f.verification.note, f.id)}</dd>` : ""}</dl>
<h2>Statement</h2><p>${inline(f.statement, f.id)}</p>
${f.sketch ? `<h2>Sketch</h2><p>${inline(f.sketch, f.id)}</p>` : ""}
<h2>Citations</h2>${citeList(f.citations, f.id)}
<h2>Techniques</h2>${techList(f.techniques)}
<h2>Cells in the display window (${f.cells.length})</h2>
<div class="tablewrap"><table><thead><tr><th>Sphere</th><th>Cells</th></tr></thead><tbody>${Object.entries(cellsBySphere).map(([k, cs]) => {
    const [p, q] = k.split("-");
    return `<tr><td><a href="/s/${k}/">${tex(`S^{${p},${q}}`, false, f.id)}</a></td><td>${cs.map((c) => `${tex(`\\pi_{${c.a},${c.b}}`, false, f.id)} ${tex(`=${c.latex}`, false, f.id)}`).join("; ")}</td></tr>`;
  }).join("")}</tbody></table></div>
${citeBox(f, "family")}`;
  page(`/f/${f.id}/`, { title: titlePlain(f), description: `${titlePlain(f)}: a parameterized result in the motivic sphere atlas.`, body, script: true });
}

for (const r of B.rules) {
  const body = `<p class="legend">rule (${esc(r.kind)})</p><h1>${titleHtml(r)}</h1>
<p>${statusBadge(r.status)} ${verifBadge(r.verification)}</p>
<dl class="facts"><dt>Applies where</dt><dd><code>${esc(r.where)}</code>${r.between ? ` between ${r.between.map((s) => tex(`S^{${s.p},${s.q}}`, false, r.id)).join(" and ")}` : ""}</dd>
<dt>Base</dt><dd>${baseFacts(r)}</dd><dt>Cells produced</dt><dd>${r.cell_count}</dd>
${r.verification.note ? `<dt>Verification note</dt><dd>${inline(r.verification.note, r.id)}</dd>` : ""}</dl>
<h2>Statement</h2><p>${inline(r.statement, r.id)}</p>${r.sketch ? `<h2>Sketch</h2><p>${inline(r.sketch, r.id)}</p>` : ""}
<h2>Citations</h2>${citeList(r.citations, r.id)}<h2>Techniques</h2>${techList(r.techniques)}${citeBox(r, "rule")}`;
  page(`/r/${r.id}/`, { title: titlePlain(r), description: `${titlePlain(r)}: a rule of the motivic sphere atlas.`, body, script: true });
}

// ---------- techniques ----------
const usesOf = (tid) => Object.entries(allItems).filter(([, it]) => it.tp.includes(tid) || it.tc.includes(tid));
page("/techniques/", {
  title: "Techniques", description: "Techniques used in the atlas, grouped by category, with how often each is used.",
  body: `<h1>Techniques</h1><p class="lede">Select techniques in the explorer to highlight the cells that use them.</p>` +
    V.technique_categories.map((cat) => {
      const ts = V.techniques.filter((t) => t.category === cat.id);
      if (!ts.length) return "";
      return `<h2>${esc(cat.label)}</h2><ul>${ts.map((t) => {
        const u = usesOf(t.id);
        return `<li><a href="/techniques/${t.id}/">${esc(t.label)}</a>: ${u.length} result${u.length === 1 ? "" : "s"} (${u.filter(([, it]) => it.tp.includes(t.id)).length} primary)</li>`;
      }).join("")}</ul>`;
    }).join(""),
});
for (const t of V.techniques) {
  const u = usesOf(t.id);
  page(`/techniques/${t.id}/`, {
    title: t.label, description: `${t.label}: where this technique is used in the motivic sphere atlas.`,
    body: `<p class="legend"><a href="/techniques/">Techniques</a> › ${esc(V.technique_categories.find((c) => c.id === t.category).label)}</p><h1>${esc(t.label)}</h1>` +
      `${t.description ? `<p>${inline(t.description, t.id)}</p>` : ""}${t.references?.length ? `<p>Literature: ${t.references.map((r) => `<a href="/refs/#ref-${r}">${esc(shortRef(refs[r]))}</a>`).join(", ")}</p>` : ""}` +
      `<p><a href="/?tech=${t.id}&amp;hl=contrib">Highlight in the explorer</a></p>` +
      `<h2>Used by (${u.length})</h2><ul>${u.map(([id, it]) => `<li><a href="${it.url}">${esc(it.title)}</a> <span class="badge">${it.kind}</span> <span class="badge">${it.tp.includes(t.id) ? "primary" : "contributory"}</span></li>`).join("")}</ul>`,
  });
}

// ---------- references ----------
const citedBy = {};
const noteCite = (cits, id) => (cits || []).forEach((c) => { (citedBy[c.ref] ??= new Set()).add(id); });
for (const it of [...B.entries, ...B.families, ...B.rules]) {
  noteCite(it.citations, it.id);
  (it.implications || []).forEach((im) => noteCite(im.citations, it.id));
}
page("/refs/", {
  title: "References", description: "The literature cited by the atlas, with the results that cite each source.",
  body: `<h1>References</h1><p class="lede">Locators marked “ms” refer to the author’s manuscript of Morel’s book; see the note there.</p><ol>${B.references.map((r) => {
    const by = [...(citedBy[r.id] || [])].sort();
    return `<li id="ref-${r.id}"><strong>${esc(r.authors.join(", "))}</strong>, <em>${titleHtml(r)}</em>${r.venue ? `, ${esc(r.venue)}` : ""}${r.volume ? ` ${esc(r.volume)}` : ""}${r.pages ? `, ${esc(r.pages)}` : ""}, ${r.year}. ${refLinks(r)}` +
      `${r.note ? `<br><span class="legend">${inline(r.note, r.id)}</span>` : ""}` +
      `${by.length ? `<br>Cited by: ${by.map((id) => `<a href="${allItems[id].url}">${esc(id)}</a>`).join(", ")}` : ""}</li>`;
  }).join("")}</ol>`,
});

// ---------- projection ----------
const KIND_LABEL = { classical_unstable: "Classical unstable homotopy groups", c2_equivariant: "C₂-equivariant groups", etale: "Étale realizations", motivic_stable: "Motivic stable stems" };
const projByKind = {};
for (const pr of B.projection) (projByKind[pr.kind] ??= []).push(pr);
page("/projection/", {
  title: "Projection", description: "From classical, real, C2-equivariant and stable homotopy groups back to the motivic results that map to them.",
  body: `<h1>What motivic knowledge says here</h1><p class="lede">Each group below receives a realization or stabilization map from a catalogued motivic result. Complex realization sees the topological stem $k$, real realization the Milnor–Witt stem $m$.</p>`.replace(/\$([^$]+)\$/g, (_m, x) => tex(x, false, "projection")) +
    Object.entries(projByKind).map(([kind, list]) => `<h2>${KIND_LABEL[kind]}</h2><div class="tablewrap"><table><thead><tr><th>Group</th><th>Value</th><th>Motivic sources</th></tr></thead><tbody>${list.map((pr) => {
      const t = pr.target ? targetsById[pr.target] : null;
      return `<tr><td>${tex(pr.group_latex, false, "projection")}</td><td>${t ? tex(t.value_latex, false, "projection") + citeList(t.citations, t.id) : "not recorded"}</td><td><ul>${pr.sources.map((s) => {
        const e = entries[s.entry];
        return `<li><a href="/e/${s.entry}/">${tex(piTex(e.source.a, e.source.b, e.target.p, e.target.q), false, "projection")}</a> by ${esc(V.realizations.find((r) => r.id === s.realization).label.toLowerCase())}${s.at_base ? ` over ${baseLabel(s.at_base)}` : ""}: <strong>${MAP_LABEL[s.map]}</strong></li>`;
      }).join("")}</ul></td></tr>`;
    }).join("")}</tbody></table></div>`).join(""),
});

// ---------- lean ----------
const leanEntries = B.entries.filter((e) => e.lean && e.lean.status !== "none");
page("/lean/", {
  title: "Lean roadmap", description: "Which notions mathlib would need for the atlas's statements, and the status of each Lean stub.",
  body: `<h1>Lean roadmap</h1><p class="lede">mathlib has no A¹-homotopy theory yet. Each Lean stub states an atlas entry against opaque placeholders, with the proof left as <code>sorry</code>; nothing here is “proved in Lean” while it depends on a placeholder. The useful output is the list of notions a formalization would need first.</p>` +
    `<h2>Missing notions, by number of entries that need them</h2><div class="tablewrap"><table><thead><tr><th>Notion</th><th>Entries</th></tr></thead><tbody>${Object.entries(B.lean_targets).map(([t, n]) => `<tr id="t-${t}"><td><code>${esc(t)}</code></td><td>${n}: ${leanEntries.filter((e) => (e.lean.mathlib_targets || []).includes(t)).map((e) => `<a href="/e/${e.id}/">${esc(e.id)}</a>`).join(", ")}</td></tr>`).join("")}</tbody></table></div>` +
    `<h2>Stubs</h2><div class="tablewrap"><table><thead><tr><th>Entry</th><th>Status</th><th>File</th></tr></thead><tbody>${leanEntries.map((e) => `<tr><td><a href="/e/${e.id}/">${titleHtml(e)}</a></td><td>${esc(e.lean.status)}${e.lean.audit ? ` (${esc(e.lean.audit.classification)})` : ""}</td><td><code>${esc(e.lean.file)}</code></td></tr>`).join("")}</tbody></table></div>`,
});

// ---------- text pages ----------
const textVars = {
  conventions_version: 1, contact: env.SITE_CONTACT, author: env.SITE_AUTHOR,
  address: { html: env.SITE_ADDRESS.split("|").map((l) => "<br>" + esc(l)).join("") },
  entries: B.counts.entries, families: B.counts.families, rules: B.counts.rules, commit: VERSION, date: VDATE,
};
for (const [slug, title, desc] of [["conventions", "Conventions", "Indexing and notation used throughout the atlas."],
  ["about", "About", "What the atlas is, how it is made and checked, licences."],
  ["impressum", "Impressum", "Legal notice of the atlas."], ["privacy", "Privacy", "No cookies, no tracking, no storage, no access logs."]]) {
  const md = readFileSync(join(ROOT, "web/content", `${slug}.md`), "utf8");
  page(`/${slug}/`, { title, description: desc, body: blocks(md, slug, textVars), narrow: true });
}
const notFound = `<h1>Not found</h1><p>There is no page at this address. Try the <a href="/">explorer</a> or the <a href="/refs/">references</a>.</p>`;

// ---------- write ----------
rmSync(OUT, { recursive: true, force: true });
mkdirSync(OUT, { recursive: true });
for (const [path, html] of pages) {
  const dir = join(OUT, path);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, "index.html"), html);
}
page("/404/", { title: "Not found", description: "Page not found.", body: notFound, narrow: true });
writeFileSync(join(OUT, "404.html"), pages.get("/404/"));
pages.delete("/404/");
mkdirSync(join(OUT, "assets/katex"), { recursive: true });
for (const f of ["style.css", "app.js", "grid-core.js", "favicon.svg"]) cpSync(join(ROOT, "web/assets", f), join(OUT, "assets", f));
cpSync(join(ROOT, "node_modules/katex/dist/katex.min.css"), join(OUT, "assets/katex/katex.min.css"));
cpSync(join(ROOT, "node_modules/katex/dist/fonts"), join(OUT, "assets/katex/fonts"), { recursive: true });
cpSync(join(ROOT, "node_modules/katex/LICENSE"), join(OUT, "assets/katex/LICENSE.txt"));
cpSync(join(dirname(BUNDLE), "atlas.json"), join(OUT, "atlas.json"));
cpSync(join(ROOT, "schema/atlas.schema.json"), join(OUT, "atlas.schema.json"));
writeFileSync(join(OUT, "robots.txt"), STAGING ? "User-agent: *\nDisallow: /\n" : `User-agent: *\nAllow: /\nSitemap: ${ORIGIN}/sitemap.xml\n`);
writeFileSync(join(OUT, "sitemap.xml"), `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n` +
  [...pages.keys()].map((p) => `<url><loc>${ORIGIN}${p}</loc>${VDATE ? `<lastmod>${VDATE}</lastmod>` : ""}</url>`).join("\n") + `\n</urlset>\n`);

// ---------- checks ----------
const files = [];
const walk = (d) => readdirSync(d).forEach((n) => { const f = join(d, n); statSync(f).isDirectory() ? walk(f) : files.push(f); });
walk(OUT);
const problems = [];
for (const f of files.filter((x) => x.endsWith(".html"))) {
  const html = readFileSync(f, "utf8");
  if (/__[A-Z_]+__|\{\{\w+\}\}/.test(html)) problems.push(`${relative(OUT, f)}: unfilled placeholder`);
  if (/&lt;\/?(br|p|a|em|strong|code|div|span|ul|li)\b/.test(html)) problems.push(`${relative(OUT, f)}: escaped HTML tag visible as text`);
  for (const m of html.matchAll(/(?:href|src)="(\/[^"#?]*)/g)) {
    const target = m[1];
    const ok = existsSync(join(OUT, target)) && (statSync(join(OUT, target)).isFile() || existsSync(join(OUT, target, "index.html")));
    if (!ok) problems.push(`${relative(OUT, f)}: broken link ${target}`);
  }
  if (/<script(?![^>]*(type="module" src="\/assets\/app\.js"|type="application\/json"))/.test(html)) problems.push(`${relative(OUT, f)}: unexpected script`);
  if (/\son[a-z]+=/i.test(html.replace(/<script type="application\/json"[\s\S]*?<\/script>/g, ""))) problems.push(`${relative(OUT, f)}: inline event handler`);
}
if (problems.length) {
  console.error(problems.slice(0, 40).join("\n"));
  throw new Error(`build: ${problems.length} problem(s)`);
}
console.log(`build: ${pages.size + 1} pages, ${files.length} files, ${texCount()} formulas, ${STAGING ? "STAGING (noindex)" : "public"} -> ${relative(ROOT, OUT)}/`);
