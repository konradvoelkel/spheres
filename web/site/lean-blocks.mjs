// Lean on item pages: the generated statements, or why there is none.
import { join } from "node:path";
import { existsSync, readFileSync } from "node:fs";
import {
  companionAnchor,
  docParts,
  KIND_WORDS,
  leanAnchor,
  leanDefAnchor,
  linkDecls,
  proofLabel,
  stmtCode,
} from "../lib/lean.mjs";
import { esc, inline, tex } from "../lib/md.mjs";
import { REPO, ROOT } from "./config.mjs";
import { B, LN } from "./bundle.mjs";

// Every notion a statement uses is a definition since 2026-12-16; the pages say so, and speak of "placeholders" no more
// (Konrad, 2026-12-16). The generator still knows them (an axiom in Core.lean that only gives a statement a type): were
// one to come back, the site must not be built as if nothing were missing.
if (LN.placeholders.length)
  throw new Error(
    "build: the statements use notions that are only axioms (" +
      LN.placeholders.map((p) => p.name).join(", ") +
      "); /lean/ says that all are defined",
  );
export const countOf = (xs) => xs.reduce((o, x) => ({ ...o, [x]: (o[x] || 0) + 1 }), {});
/** A doc string of the Lean files: its Unicode notation in backticks as math (KaTeX), names as code; a formula KaTeX
 *  refuses stays code (the Lean source is the authority, not this rendering). */
export const leanDoc = (doc, where) =>
  docParts(doc)
    .map(([k, x, orig]) => {
      if (k === "text") return inline(x, where);
      if (k === "code") return `<code>${esc(x)}</code>`;
      try {
        return tex(x, false, `Lean doc of ${where}`);
      } catch {
        return `<code>${esc(orig)}</code>`;
      }
    })
    .join("");
// The non-generated adapter's definitions and lemmas that statements use (lean_report.adapter_decls), and one
// statement with what is known of its proof above it: proved (with its axioms), or not yet.
export const ADAPTER = LN.adapter || { files: [], decls: {} };
const proofNote = (s) => {
  if (s.audit === "proved") {
    const ax = s.axioms?.length
      ? `axioms ${s.axioms.map((a) => `<code>${esc(a)}</code>`).join(", ")}, Lean's standard ones`
      : "no axioms";
    return `<span class="lean-ok">✓ proved in Lean</span> <span class="legend">no <code>sorry</code>; ${ax}</span>`;
  }
  if (s.audit === "sorry" || (!s.audit && s.proof === "sorry"))
    return (
      '<span class="lean-open">proof not yet formalized</span> <span class="legend">the Lean proof is ' +
      "<code>sorry</code>, a stand-in for the missing proof</span>"
    );
  return `<span class="legend">${esc(proofLabel(s))}</span>`;
};
// The Lean source on GitHub, once the repository is public (PUBLIC_REPO): the file at the commit this site was built
// from, at the declaration's line (found here in the file, or given, as for companions); "" while it is private.
const LEAN_LINES = new Map();
const DECLARES =
  /^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|class|instance|axiom|opaque) ([^\s(){}[\]:⦃⦄]+)/;
/** The names a file declares, each with the line of its first declaration. Read once: a search per statement took a sixth of the build. */
function declared(file) {
  if (!LEAN_LINES.has(file)) {
    const p = join(ROOT, file);
    const at = new Map();
    for (const [i, l] of (existsSync(p) ? readFileSync(p, "utf8").split("\n") : []).entries()) {
      const name = l.match(DECLARES)?.[1];
      if (name && !at.has(name)) at.set(name, i + 1);
    }
    LEAN_LINES.set(file, at);
  }
  return LEAN_LINES.get(file);
}
function declLine(file, decl) {
  // the name as declared: the full name less the namespaces it sits in (Tables.lean declares `table.k20`), longest first
  const parts = decl.split(".");
  for (let j = 1; j < parts.length; j++) {
    const line = declared(file).get(parts.slice(j).join("."));
    if (line) return line;
  }
  return null;
}
export const leanSrcUrl = (file, line = null) =>
  REPO && file ? `${REPO}/blob/${B.version.commit}/${file}${line ? `#L${line}` : ""}` : "";
const leanSrcLink = (file, line, text = "the Lean source") => {
  const u = leanSrcUrl(file, line);
  return u ? ` <a class="lean-src" href="${esc(u)}">${text}</a>` : "";
};
export const stmtBlock = (s, withDoc) =>
  `<div class="lean-stmt" id="${leanAnchor(s.key)}"><p class="lean-proof">${proofNote(s)}` +
  `${leanSrcLink(s.file, declLine(s.file, s.decl))}</p>` +
  `<pre id="${leanAnchor(s.key)}-code">${linkDecls(esc(stmtCode(s, withDoc)), s.uses, GLOSSARY_PAGE)}</pre></div>`;
// The non-generated adapter's definitions are shown once, in the glossary on /lean/ (SEO audit 2026-12-07: the same
// ~550 words folded on 105 item pages, 48–78 % of a classical entry's text). A statement links each name to it; under
// the statements one line says so.
export const GLOSSARY_PAGE = "/lean/";
const GLOSSARY_ID = "glossary";
export const adapterLine = (ss) => {
  const used = new Set(ss.flatMap((s) => s.uses || []).map((n) => ADAPTER.decls[n]?.file));
  const files = ADAPTER.files.filter((f) => used.has(f)).map((f) => `<code>${esc(f)}</code>`);
  return files.length
    ? `<p class="legend">The linked names are defined by hand on mathlib and TauCeti, in ${files.join(" and ")}: ` +
        `<a href="${GLOSSARY_PAGE}#${GLOSSARY_ID}">what the names mean</a>.</p>`
    : "";
};
/** The glossary on /lean/: every definition and lemma of the adapter, in file order, each name linked to its own. */
export function glossaryHtml() {
  // by file, then by line (the JSON has its keys sorted)
  const at = (n) => [ADAPTER.files.indexOf(ADAPTER.decls[n].file), ADAPTER.decls[n].line];
  const names = Object.keys(ADAPTER.decls).sort((x, y) => at(x)[0] - at(y)[0] || at(x)[1] - at(y)[1]);
  if (!names.length) return "";
  // every name linked, then a declaration's own name unlinked (so that `Sphere.pt` is not cut into `Sphere` and `.pt`)
  const pres = names
    .map(
      (n) =>
        `<pre id="${leanDefAnchor(n)}">${linkDecls(esc(ADAPTER.decls[n].text), names)
          .split(`<a href="#${leanDefAnchor(n)}">${n}</a>`)
          .join(n)}</pre>`,
    )
    .join("");
  return (
    `<h2 id="${GLOSSARY_ID}">What the names mean</h2><p>Where mathlib and TauCeti lack a notion, this project ` +
    "defines it: the motivic spaces and spectra, their homotopy sheaves, the sheaves of Milnor–Witt K-theory, " +
    "hermitian K-theory and its effective cover, the C₂-equivariant stems, the completed spheres and the " +
    "realizations, in <code>lean/AtlasOfSpheres/</code>. That such a definition agrees with the one of the " +
    "literature is in general not proved in Lean; the header of each file says what is proved and what is not. " +
    "These notions would belong in mathlib or TauCeti.</p>\n" +
    "<p>The classical statements name mathlib's and TauCeti's objects through a few definitions and lemmas written " +
    "by hand in " +
    ADAPTER.files
      .map((f) =>
        leanSrcUrl(f) ? `<a href="${esc(leanSrcUrl(f))}"><code>${esc(f)}</code></a>` : `<code>${esc(f)}</code>`,
      )
      .join(" and ") +
    `, on mathlib and <a href="https://github.com/TauCetiProject/TauCeti">TauCeti</a> (${esc(LN.toolchain.tauceti)}` +
    `). Here are all ${names.length} of them; a linked name is defined in ${ADAPTER.files.length === 1 ? "this file" : "these files"}, every other name comes from ` +
    `mathlib or TauCeti. Each statement on an item page links its names here.</p>${pres}`
  );
}
// A companion (SPEC §5.6): the value of a motivic statement on TauCeti's definitions, with the
// helper definitions it uses from the same file.
const companionBlock = (c) => {
  const names = c.uses.map((u) => u.name);
  const helpers = c.uses.map((u) => `<pre>${esc(u.text)}</pre>`).join("");
  return (
    `<div class="lean-stmt lean-companion" id="${companionAnchor(c.name)}"><p class="lean-proof">` +
    `${proofNote({ ...c, proof: "edited" })}${leanSrcLink(c.file, c.line)}</p>` +
    `<pre>${linkDecls(esc(c.text), [])}</pre>` +
    (helpers
      ? '<details class="lean"><summary>' +
        (names.length === 1 ? "The definition" : `The ${names.length} definitions`) +
        " it uses: " +
        names.map((n) => `<code>${esc(n)}</code>`).join(", ") +
        `</summary>${helpers}</details>`
      : "") +
    "</div>"
  );
};
export const companionsHtml = (cs) =>
  !cs.length
    ? ""
    : `<h3 id="lean-companions">The value, on TauCeti's definitions</h3><p class="legend">` +
      (cs.length === 1 ? "A companion" : `${cs.length} companions`) +
      ` in <code>${esc(cs[0].file)}</code>: the group this statement names, stated over a field on TauCeti's ` +
      `definitions, and proved. ${cs.length === 1 ? "It does" : "They do"} not prove the statement above, which ` +
      `needs 𝔸¹-homotopy theory; ${cs.length === 1 ? "it shows" : "they show"} that its value is the group the ` +
      `atlas writes down.</p>${cs.map(companionBlock).join("")}`;
export const kindWord = (k, n) => KIND_WORDS[k][n === 1 ? 0 : 1];
