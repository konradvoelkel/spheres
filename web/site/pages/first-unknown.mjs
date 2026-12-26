// /first-unknown-stable-stem/: the question people type into a search engine, and its answers (Konrad, 2026-12-23, SPEC §13.45).
// The stems 84, 85, 86, 91, 92, 93 and 94 are named in prose; the build fails when the data no longer say what the prose says.
import { cellValues, subNum } from "../../lib/groups.mjs";
import { esc } from "../../lib/md.mjs";
import { GS, refs } from "../bundle.mjs";
import { LARGE, RANGES, rangeText } from "../ext.mjs";
import { page } from "../frame.mjs";
import { atlasHead, BASE_LOC, STEM_CELLS, stemUrl } from "../group-index.mjs";
import { pageGraph } from "../jsonld.mjs";
import { atlasPath, crumbsNav, itemUrl, shortRef } from "../links.mjs";
import { plainLabel } from "../text.mjs";

const PATH = "/first-unknown-stable-stem/";
const cite = (id, locator) => `<a href="/refs/#ref-${id}">${esc(shortRef(refs[id]))}</a>, ${locator}`;
const pi = (k) => `π<sub>${k}</sub><sup>s</sup>`;
const stem = (k) => `<a href="${stemUrl(k)}">stem ${k}</a>`;

/** The whole group in stem k as the atlas has it, or null. */
function group(k) {
  const cell = STEM_CELLS.get(k);
  const v = cell && cellValues(cell, GS.bases, BASE_LOC).find((x) => x.key === "Z" && x.x.status === "proved");
  return v ? plainLabel(v.x.latex).replaceAll(/\s*⊕\s*/g, " ⊕ ") : null;
}
const gaps = [...STEM_CELLS.keys()].filter((k) => group(k) === null).sort((a, b) => a - b);
const noBound = LARGE.complete_to_stem.classical + 1;
const lastRange = [...RANGES.keys()].at(-1);
const exact = (k) => RANGES.get(k)[0] === RANGES.get(k)[1];
if (gaps.slice(0, 4).join() !== "85,86,93,94" || !exact(93) || !exact(94) || exact(95) || LARGE.stems.has(noBound))
  throw new Error(`first-unknown: the first gaps are now ${gaps.slice(0, 4)}; rewrite the page`);

const TITLE = "What is the first unknown stable stem?";
const DESCRIPTION =
  "Stem 84 by the standard published table, stem 85 with the newest data. What is known about both, and where even the " +
  "bounds end.";

page(PATH, {
  title: TITLE,
  description: DESCRIPTION,
  ld: pageGraph({
    path: PATH,
    title: TITLE,
    description: DESCRIPTION,
    trail: [
      ["Atlases", "/"],
      [atlasHead(GS.id), atlasPath(GS.id)],
      ["The first unknown stem", null],
    ],
  }),
  body:
    `${crumbsNav('<a href="/">Atlases</a>', `<a href="${atlasPath(GS.id)}">Stable stems</a>`, "The first unknown stem")}\n` +
    `<h1>${TITLE}</h1>\n` +
    `<p class="lede"><strong>By the standard published table it is stem 84. With newer data it is stem 85.</strong> ` +
    `The k-th stable stem ${pi("k")} is the group π<sub>n+k</sub>(S<sup>n</sup>), which is the same for all n ≥ k + 2. Every one is known ` +
    "up to k = 83.</p>\n" +
    '<h2 id="published">The answer in the books: stem 84</h2>\n' +
    `<p>The reference is the paper of Isaksen, Wang and Xu on the dimensions 0 to 90 (${cite("IsaksenWangXu2023", "Table 1, p. 7 of arXiv v3")}). ` +
    "From dimension 84 on, its table leaves some groups undecided. In stem 84 the 2-primary part is (ℤ/2)⁶ or (ℤ/2)⁵, depending on one Adams differential " +
    "d₉ that the paper could not decide. The list of orders in the " +
    '<a href="https://oeis.org/A048648">On-Line Encyclopedia of Integer Sequences, A048648</a>, also ends at 83.</p>\n' +
    `<p>The stems 82 and 83 were settled only recently (${cite("BurklundIsaksenXu2024", "Theorem 1.1")}).</p>\n` +
    '<h2 id="stem-84">What is known about stem 84 today</h2>\n' +
    `<p><strong>${pi(84)} = ${group(84)}.</strong> The missing differential is in the computer-generated dataset of Lin, Wang and Xu ` +
    `(${cite("LinWangXu2024Dataset", "stem 84")}): it is not zero, so five classes are left at the prime 2. No paper we have read states the group. ` +
    `That the table and the dataset together give the group is <a href="${itemUrl("classical_stable_pi_84_lwx")}">concluded here</a>; we have not rerun the ` +
    "computation.</p>\n" +
    '<h2 id="stem-85">So the first open one is stem 85</h2>\n' +
    `<p>Here even the order is known, by the same dataset: 2⁹ · 3² = 4608. But two groups of that order are left: ${pi(85)} is ` +
    "(ℤ/2)⁵ ⊕ (ℤ/4)² ⊕ (ℤ/3)² or (ℤ/2)⁷ ⊕ ℤ/4 ⊕ (ℤ/3)². What decides is one hidden extension: whether twice an element detected by h₁f₂ is zero. " +
    `See ${stem(85)}. The case of ${stem(86)} is similar. The stems 87 to 90 are known.</p>\n` +
    "<p>For the stems 91 and 92 no text we have read gives the group. The same dataset and one lemma of Isaksen, Wang and Xu determine them: " +
    `<a href="${itemUrl("classical_stable_pi_91_lwx")}">${pi(91)} = ${group(91)}</a> and ` +
    `<a href="${itemUrl("classical_stable_pi_92_lwx")}">${pi(92)} = ${group(92)}</a>, again concluded here. ` +
    `<a href="${stemUrl(93)}">Stem 93</a> is like stem 85: <a href="${itemUrl("classical_stable_pi_93_lwx")}">its order is 80640</a>, the group is open.</p>\n` +
    '<div class="tablewrap"><table class="groups"><thead><tr><th scope="col">Stem</th><th scope="col">Group</th></tr></thead><tbody>' +
    [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93]
      .map(
        (k) =>
          `<tr><th scope="row"><a href="${stemUrl(k)}">π${subNum(k)}ˢ</a></th><td>${group(k) ?? (k < 93 ? "one of two groups of the same order" : "order 80640, group not known")}</td></tr>`,
      )
      .join("") +
    "</tbody></table></div>\n" +
    '<h2 id="edge">Past the edge of the map: stem 94, then stem ' +
    `${noBound}</h2>\n` +
    `<p><strong>From stem 94 on the atlas mostly has only bounds.</strong> The 2-primary part of ${pi(94)} has ${rangeText(94)}, by an argument of ours that nobody has refereed; the group is not known. Up to stem ${lastRange} the dataset gives ` +
    `<a href="${LARGE.path}#ranges">such a range for every order</a>, and in a few stems, like <a href="${itemUrl("classical_stable_pi_97_lwx")}">stem 97</a>, the group. ` +
    `From stem ${lastRange + 1} on there is only <a href="${LARGE.path}#bounds">an upper bound</a>, concluded here: count the ` +
    "classes on the E₂ page of the Adams spectral sequence and take away those that known differentials remove.</p>\n" +
    `<p><strong>From stem ${noBound} on the atlas has not even a bound.</strong> Its table of the E₂ page is complete to stem ${noBound - 1}. This edge is one of ` +
    `computing time, not of mathematics: <a href="/tools/speed/#cost">a longer run</a> would move it. What remains true in every stem k > 0 is that the group is ` +
    "finite, as Serre proved.</p>\n" +
    '<p>More: <a href="/ext/explainer/">why a count of classes is a bound and not a group</a> · ' +
    `<a href="${atlasPath(GS.id)}">all stable stems</a> · <a href="/open/">open problems</a></p>\n`,
});
