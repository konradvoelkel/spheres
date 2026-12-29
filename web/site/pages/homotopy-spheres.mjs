// /groups-of-homotopy-spheres/: Theta_n for n = 1 to 126, computed from the stable stems (SPEC §6.6, proofs/homotopy-spheres.md).
// The rows come from scripts/atlas/homotopy_spheres.py through the bundle; the build fails when they no longer say what the prose says.
import { inline, tex } from "../../lib/md.mjs";
import { GS } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { page } from "../frame.mjs";
import { atlasHead, stemUrl } from "../group-index.mjs";
import { pageGraph } from "../jsonld.mjs";
import { atlasPath, crumbsNav } from "../links.mjs";
import { bk, bpCell, digits, LONG, orderCell, partTex, PATH, rest, short, SPHERES } from "../homotopy-spheres.mjs";

const at = (n) => SPHERES.get(n);
const LAST = Math.max(...SPHERES.keys());

const ranges = (ns) => {
  const out = [];
  for (const n of ns) {
    const run = out.at(-1);
    if (run && run[1] === n - 1) run[1] = n;
    else out.push([n, n]);
  }
  return out.map(([a, b]) => (a === b ? `${a}` : b === a + 1 ? `${a}, ${b}` : `${a} to ${b}`)).join(", ");
};
const all = [...SPHERES.values()];
const bounded = all.filter((r) => !r.group);
const gap = bounded[0].n;
const zero = all.filter((r) => r.order[1] === "1").map((r) => r.n);
const parts = (n) => at(n).parts;
if (
  LAST !== 126 ||
  gap !== 95 ||
  zero.join() !== "1,2,3,4,5,6,12,56,61" ||
  at(126).bp !== "1" ||
  at(126).group ||
  at(125).bp !== "1" ||
  at(70).order[0] !== "256" ||
  at(82).group?.join() !== "2,2,2,2,2,2,8,3,7"
)
  throw new Error("homotopy-spheres: the data no longer say what the page says; rewrite the page");

const TITLE = "The groups of homotopy spheres";
const DESCRIPTION =
  `The groups of smooth structures on the n-sphere for n up to ${LAST}, computed from the stable stems and compared with ` +
  "the published tables.";
const big = all.filter((r) => !short(r));
const row = (r) =>
  `<tr id="n-${r.n}"><th scope="row">${stemUrl(r.n) ? `<a href="${stemUrl(r.n)}">${r.n}</a>` : r.n}</th>` +
  `<td>${bpCell(r)}</td><td>${rest(r)}</td><td>${orderCell(r)}${r.concluded_here ? "*" : ""}</td></tr>`;
const p126 = (p) => partTex(p, parts(126)[p]);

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
      ["Homotopy spheres", null],
    ],
  }),
  body:
    `${crumbsNav('<a href="/">Atlases</a>', `<a href="${atlasPath(GS.id)}">Stable stems</a>`, "Homotopy spheres")}\n` +
    `<h1>${TITLE}</h1>\n` +
    `<p class="lede">${inline(
      "A homotopy $n$-sphere is a closed smooth manifold with the homotopy type of $S^n$. Up to h-cobordism they form a group $\\Theta_n$. " +
        `For $n\\ge5$ its elements are the oriented smooth structures on $S^n$. We compute it from our stable stems, for $n$ up to ${LAST}.`,
      PATH,
    )}</p>\n` +
    '<h2 id="how">How it follows from the stems</h2>\n' +
    `<p>${inline(
      "Let $n\\ge5$. The spheres that bound a manifold with trivial tangent bundle form a cyclic subgroup $bP_{n+1}$. Its order is a formula: $1$ for even $n$; $2$ for $n=4k+1$, but $1$ if there is an element of Kervaire invariant one in dimension $n+1$; and " +
        "$b_k=2^{2k-2}(2^{2k-1}-1)$ times the numerator of $4B_{2k}/k$ for $n=4k-1$. The quotient $\\Theta_n/bP_{n+1}$ is the stem $\\pi^s_n$ modulo the image of J. " +
        "In the dimensions 6, 14, 30, 62 and 126 it is the subgroup of index 2 on which the Kervaire invariant is 0 ([Kervaire–Milnor 1963](/refs/#ref-KervaireMilnor1963); " +
        "[Isaksen–Wang–Xu 2023](/refs/#ref-IsaksenWangXu2023), Theorem 1.5).",
      PATH,
    )}</p>\n` +
    `<p>${inline(
      "The group is the direct sum: $\\Theta_n\\cong bP_{n+1}\\oplus\\Theta_n/bP_{n+1}$ for every $n$ in the table. For $n=5,13,29,61,125$ this is so because $bP_{n+1}=0$, for the others it is a theorem of Brumfiel ([1970](/refs/#ref-Brumfiel1970), p. 217). " +
        "So no extension is left open, and the group is known wherever the stem is.",
      PATH,
    )} ${REPO ? `<a href="${REPO}/blob/main/proofs/homotopy-spheres.md">The argument in full</a>. ` : ""}The essay on <a href="/notes/exotic-spheres/">exotic spheres</a> explains the ideas.</p>\n` +
    '<h2 id="table">Dimension by dimension</h2>\n' +
    `<p>${inline(
      `$\\Theta_n$ is the sum of the second and the third column. For $n$ = ${ranges(bounded.map((r) => r.n))} the stem is not known, and we give what follows: the group at some primes, and the order or bounds for it at the others. ` +
        `At primes that are not named the third column is 0. The stems 70, 71, 84 to 86 and those from 90 on use the data set of [Lin, Wang and Xu](/refs/#ref-LinWangXu2024Dataset). * marks what rests on a conclusion of our own that nobody has refereed. The numbers $b_k$ with more than ${LONG} digits are [below](#bk).`,
      PATH,
    )}</p>\n` +
    '<div class="tablewrap"><table class="groups"><thead><tr><th scope="col">n</th>' +
    `<th scope="col">${tex("bP_{n+1}", false, PATH)}</th><th scope="col">${tex("\\Theta_n/bP_{n+1}", false, PATH)}</th>` +
    `<th scope="col">Order of ${tex("\\Theta_n", false, PATH)}</th></tr></thead><tbody>\n${all.map(row).join("\n")}\n</tbody></table></div>\n` +
    '<h2 id="dimension-4">Dimension 4</h2>\n' +
    `<p>${inline(
      "$\\Theta_4=0$ says that every homotopy 4-sphere is h-cobordant to $S^4$ ([Kervaire–Milnor 1963](/refs/#ref-KervaireMilnor1963), p. 504). It does not say that $S^4$ has only one smooth structure: " +
        "in dimension 4 an h-cobordism need not be a product. That is a separate question, and the stems do not answer it. Lean proofs of December 2026, made by language models, show that there are infinitely many structures; " +
        "we know of no person who claims to have understood one of them in full ([more](/notes/exotic-spheres/#spheres-with-one-smooth-structure)). " +
        "In the dimensions 1, 2 and 3 the smooth structure is unique, and $\\Theta_3=0$ by the Poincaré conjecture.",
      PATH,
    )}</p>\n` +
    '<h2 id="dimension-126">Dimensions 125 and 126</h2>\n' +
    `<p>${inline(
      "Lin, Wang and Xu show that an element of Kervaire invariant one exists in dimension 126 ([2024](/refs/#ref-LinWangXu2024), a preprint whose proofs we did not check). Two rows rest on this theorem. " +
        "In dimension 125 the group $bP_{126}$ is 0, and not $\\mathbb{Z}/2$. In dimension 126 the homotopy spheres are half of the stem. " +
        `The stem itself is not known, so there are only bounds: at 2 ${p126(2)}, at 3 ${p126(3)}, and nothing at other primes.`,
      PATH,
    )}</p>\n` +
    '<h2 id="one">Dimensions with one smooth structure</h2>\n' +
    `<p>${inline(
      `$\\Theta_n=0$ for $n=${zero.join(", ")}$ and for no other $n$ up to ${LAST}. This agrees with [the theorems on that question](/open/#problem-smooth_structures_on_spheres).`,
      PATH,
    )}</p>\n` +
    '<h2 id="compared">Compared with published tables</h2>\n' +
    `<ul>\n${[
      "**Isaksen, Wang and Xu** ([2023](/refs/#ref-IsaksenWangXu2023), Table 1) list the groups up to $n=90$, without $n=4$. All rows agree but two. In the dimensions 70 and 71 our groups have half their order, because [the stems were corrected](/corrections/iwx_2023_stems_70_71/) by Burklund, Isaksen and Xu. " +
        "In the dimensions 82, 84, 85, 86 and 90 the table leaves alternatives, and ours is one of them. (In row 82 the second alternative [should not be there](/corrections/isaksen_wang_xu_2023_table_1_row_82/).)",
      "**Kervaire and Milnor** ([1963](/refs/#ref-KervaireMilnor1963), pp. 504 and 512) give the orders up to $n=18$, with a question mark for $n=3$. All agree. Their order of $bP_{20}$ is [half of the right one](/corrections/kervaire_milnor_1963_order_bp_20/).",
      "**The OEIS**, [A001676](https://oeis.org/A001676), has the orders up to $n=83$ (compared on 29 December 2026). 81 of the 83 agree. For $n=70$ and $71$ it has twice our number, for the same reason as above.",
    ]
      .map((x) => `<li>${inline(x, PATH)}</li>`)
      .join("\n")}\n</ul>\n` +
    "<p>These lists and ours have sources in common, so the agreement is no independent check.</p>\n" +
    `<h2 id="bk">${tex("b_k", false, PATH)}, the orders of ${tex("bP_{4k}", false, PATH)}</h2>\n` +
    '<div class="tablewrap"><table class="groups"><thead><tr><th scope="col">k</th><th scope="col">n = 4k − 1</th>' +
    `<th scope="col">${tex("b_k", false, PATH)}</th></tr></thead><tbody>\n` +
    big.map((r) => `<tr><th scope="row">${bk(r.n)}</th><td>${r.n}</td><td>${digits(r.bp)}</td></tr>`).join("\n") +
    "\n</tbody></table></div>\n" +
    `<p>More: <a href="/orders-of-stable-stems/">the orders of the stable stems</a> · <a href="/notes/kervaire-invariant-one/">the Kervaire invariant</a> · ` +
    `<a href="${atlasPath(GS.id)}">all stable stems</a></p>\n`,
});
