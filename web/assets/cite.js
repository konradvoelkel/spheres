// How to cite the atlas, one of its pages, or one cell (UX review 2026-12-06, LMFDB and Belmans): one format for the
// item pages, About and the drawer's "Cite this cell". Used by web/build.mjs at build time and by app.js in the browser.
// `C` is the bundle's `citation`, read from CITATION.cff by scripts/build_browser_data.py: {title, authors: [{family,
// given}], url, doi?}; a group of authors has its whole name in `family` and an empty `given`. A DOI (milestone M14) is added there, and every citation on the site carries it.

const TEX_ACCENTS = {
  ä: '{\\"a}',
  ö: '{\\"o}',
  ü: '{\\"u}',
  Ä: '{\\"A}',
  Ö: '{\\"O}',
  Ü: '{\\"U}',
  ß: "{\\ss}",
  é: "{\\'e}",
  É: "{\\'E}",
  è: "{\\`e}",
  ø: "{\\o}",
  Ø: "{\\O}",
  å: "{\\aa}",
  "–": "--",
  "—": "---",
};
const TEX_SYMBOLS = [
  [/A¹/g, "$\\mathbb{A}^1$"],
  [/P¹/g, "$\\mathbb{P}^1$"],
  [/¹/g, "$^1$"],
  [/²/g, "$^2$"],
  [/∖/g, "$\\smallsetminus$"],
  [/η/g, "$\\eta$"],
  [/ℓ/g, "$\\ell$"],
  [/β/g, "$\\beta$"],
  [/π/g, "$\\pi$"],
  [/ℝ/g, "$\\mathbb{R}$"],
  [/₁/g, "$_1$"],
  [/₂/g, "$_2$"],
  [/₃/g, "$_3$"],
  // a bare & stops BibTeX's output in LaTeX
  [/(?<!\\)&/g, "\\&"],
];
/** Text for a BibTeX field: accents as TeX commands, the few Unicode symbols the atlas uses as math. */
export function bibText(s) {
  let out = String(s);
  for (const [re, to] of TEX_SYMBOLS) out = out.replace(re, () => to);
  // two formulas side by side are one: "$$" would open a display
  out = out.replaceAll("$$", "");
  return out.replace(/[äöüÄÖÜßéÉèøØå–—]/g, (c) => TEX_ACCENTS[c]);
}

const MONTHS = ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"];
/** "unreleased" before the first release tag, else the tag ("v1.0.0", "v1.0.0+3"). */
export const releaseText = (release) => release || "unreleased";

/** An author for BibTeX; a group's name in braces, or BibTeX would take it apart as a person's. */
const bibAuthor = (a) => (a.given ? bibText(`${a.family}, ${a.given}`) : `{${bibText(a.family)}}`);
/** The authors in a sentence: "Konrad Völkel and the Atlas of Spheres Contributors". */
export function authorsText(authors) {
  const names = authors.map((a, i) =>
    a.given ? `${a.given} ${a.family}` : i ? a.family.replace(/^The /, "the ") : a.family,
  );
  return names.length > 1 ? `${names.slice(0, -1).join(", ")} and ${names.at(-1)}` : names.join("");
}

/** A BibTeX @misc for the atlas, a page or a cell.
 *  key, title (TeX), url; release, commit, date (YYYY-MM-DD, the commit's: year and month); accessed (YYYY-MM-DD). */
export function citeMisc(C, { key, title, url, release, commit, date, accessed }) {
  const f = [];
  const add = (k, v) => {
    if (v) f.push(`  ${k.padEnd(13)}= ${v},`);
  };
  add("author", `{${C.authors.map(bibAuthor).join(" and ")}}`);
  add("title", `{{${bibText(title)}}}`);
  // \url inside a field: # and % escaped, as the url package wants them in an argument; a backslash, which no URL has, as %5C
  add(
    "howpublished",
    `{${bibText(C.title)}, \\url{${url.replace(/[\\#%]/g, (c) => (c === "\\" ? "\\%5C" : `\\${c}`))}}}`,
  );
  add("year", date ? `{${date.slice(0, 4)}}` : "");
  add("month", date ? MONTHS[Number(date.slice(5, 7)) - 1] : "");
  add("version", `{${releaseText(release)}}`);
  add("note", `{Release ${releaseText(release)}, commit ${commit}${accessed ? `; accessed ${accessed}` : ""}}`);
  add("urldate", accessed ? `{${accessed}}` : "");
  add("doi", C.doi ? `{${C.doi}}` : "");
  return `@misc{${key},\n${f.join("\n").replace(/,$/, "")}\n}`;
}

/** The same as one line of text: "Konrad Völkel and the Atlas of Spheres Contributors. Title. Atlas of Spheres, release …, commit …. URL (accessed …)." */
export function citePlain(C, { title, url, release, commit, accessed }) {
  const t = title === C.title ? C.title : `${title}. In: ${C.title}`;
  return (
    `${authorsText(C.authors)}. ${t}, release ${releaseText(release)}, commit ${commit}.${C.doi ? ` doi:${C.doi}.` : ""} ${url}` +
    `${accessed ? ` (accessed ${accessed})` : ""}.`
  );
}

/** TeX of a cell's group as plain text a reader would type: π_{6,4}(S^{3,2}), with Greek and blackboard letters. */
export function texPlain(tx) {
  const sym = {
    pi: "π",
    sigma: "σ",
    eta: "η",
    tau: "τ",
    rho: "ρ",
    ell: "ℓ",
    nu: "ν",
    infty: "∞",
    wedge: "∧",
    times: "×",
    otimes: "⊗",
  };
  const bb = { A: "𝔸", P: "ℙ", G: "𝔾", C: "ℂ", R: "ℝ", Z: "ℤ", F: "𝔽", Q: "ℚ" };
  return String(tx)
    .replace(/\$/g, "")
    .replace(/\\mathbb\{(\w)\}/g, (m, c) => bb[c] || c)
    .replace(/\\operatorname\{([^}]*)\}/g, "$1 ")
    .replace(/\\([a-zA-Z]+)\s*/g, (m, c) => sym[c] ?? "")
    .replace(/([_^])\{([^{}])\}/g, "$1$2")
    .replace(/\s+/g, " ")
    .trim();
}

/** Today in the reader's calendar, YYYY-MM-DD: the access date. */
export function today(d = new Date()) {
  return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, "0")}-${String(d.getDate()).padStart(2, "0")}`;
}
