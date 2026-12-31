import { test } from "node:test";
import assert from "node:assert/strict";
import { bibText, citeMisc, citePlain, texPlain, today, releaseText } from "../assets/cite.js";

const C = {
  title: "Atlas of Spheres",
  authors: [{ family: "Völkel", given: "Konrad" }],
  url: "https://spheres.example",
};
const cell = {
  key: "spheres:motivic_unstable:3.2_6.4",
  title: "$\\pi_{6,4}(S^{3,2})$ over $\\mathbb{C}$, motivic unstable",
  url: "https://spheres.example/motivic-unstable/s/3-2/?base=C#cell=3.2_6.4",
  release: null,
  commit: "abcdef012345",
  date: "2026-12-06",
  accessed: "2026-12-24",
};

test("a cell's @misc names the atlas, the cell, its address, release, commit and access date", () => {
  const b = citeMisc(C, cell);
  assert.match(b, /^@misc\{spheres:motivic_unstable:3\.2_6\.4,\n/);
  assert.match(b, /author {7}= \{V\{\\"o\}lkel, Konrad\},/);
  assert.match(b, /title {8}= \{\{\$\\pi_\{6,4\}\(S\^\{3,2\}\)\$ over \$\\mathbb\{C\}\$, motivic unstable\}\},/);
  // # escaped inside \url, as the url package wants it in an argument
  assert.match(
    b,
    /howpublished = \{Atlas of Spheres, \\url\{https:\/\/spheres\.example\/motivic-unstable\/s\/3-2\/\?base=C\\#cell=3\.2_6\.4\}\},/,
  );
  assert.match(b, /year {9}= \{2026\},\n {2}month {8}= dec,/);
  assert.match(b, /version {6}= \{unreleased\},/);
  assert.match(b, /note {9}= \{Release unreleased, commit abcdef012345; accessed 2026-12-24\},/);
  assert.match(b, /urldate {6}= \{2026-12-24\}\n\}$/);
  assert.doesNotMatch(b, /doi/);
});

test("a group among the authors: braces in BibTeX, 'and the …' in the text", () => {
  const G = { ...C, authors: [...C.authors, { family: "The Atlas of Spheres Contributors", given: "" }] };
  assert.match(citeMisc(G, cell), /author {7}= \{V\{\\"o\}lkel, Konrad and \{The Atlas of Spheres Contributors\}\},/);
  assert.match(citePlain(G, cell), /^Konrad Völkel and the Atlas of Spheres Contributors\. /);
});

test("a DOI in CITATION.cff reaches the citation", () => {
  const D = { ...C, doi: "10.5281/zenodo.1" };
  assert.match(citeMisc(D, cell), /doi {10}= \{10\.5281\/zenodo\.1\}\n\}$/);
  assert.match(citePlain(D, { ...cell, title: "x" }), / doi:10\.5281\/zenodo\.1\. /);
});

test("the plain citation reads as one line", () => {
  assert.equal(
    citePlain(C, { ...cell, title: "π_{6,4}(S^{3,2}) over ℂ, motivic unstable", release: "v1.0.0" }),
    "Konrad Völkel. π_{6,4}(S^{3,2}) over ℂ, motivic unstable. In: Atlas of Spheres, release v1.0.0, commit " +
      "abcdef012345. " +
      "https://spheres.example/motivic-unstable/s/3-2/?base=C#cell=3.2_6.4 (accessed 2026-12-24).",
  );
  // the atlas itself is not "in" itself
  assert.match(
    citePlain(C, { ...cell, title: "Atlas of Spheres" }),
    /^Konrad Völkel\. Atlas of Spheres, release unreleased/,
  );
});

test("TeX of a group as text a reader would type", () => {
  assert.equal(texPlain("\\pi_{6,4}(S^{3,2})"), "π_{6,4}(S^{3,2})");
  assert.equal(texPlain("\\pi^{C_2}_{5}(S^{1+\\sigma})"), "π^{C_2}_5(S^{1+σ})");
  assert.equal(texPlain("\\pi_{0,0}(\\mathbb{1})"), "π_{0,0}(1)");
  assert.equal(texPlain("\\pi_{3}((S^{3})^\\wedge_\\ell)"), "π_3((S^3)^∧_ℓ)");
});

test("BibTeX text: accents, the atlas's Greek letters; release and date helpers", () => {
  assert.equal(
    bibText("Étale (ℓ-adic), η inverted, Isaksen–Wang–Xu"),
    "{\\'E}tale ($\\ell$-adic), $\\eta$ inverted, Isaksen--Wang--Xu",
  );
  assert.equal(releaseText(null), "unreleased");
  assert.equal(releaseText("v1.0.0+3"), "v1.0.0+3");
  assert.equal(today(new Date(2026, 0, 5)), "2026-01-05");
});

test("a backslash in a URL does not escape the escapes of the BibTeX field", () => {
  const t = citeMisc(
    { title: "T", authors: [{ family: "F" }] },
    { key: "k", title: "t", url: "https://x.org/a\\#b", commit: "c" },
  );
  assert.ok(t.includes("\\url{https://x.org/a\\%5C\\#b}"), t);
});

test("BibTeX fields: a bare & is escaped, and two formulas side by side are one", () => {
  assert.equal(bibText("Geometry & Topology"), "Geometry \\& Topology");
  assert.equal(bibText("Algebra \\& Number Theory"), "Algebra \\& Number Theory");
  assert.equal(bibText("Stable motivic π₁"), "Stable motivic $\\pi_1$");
});
