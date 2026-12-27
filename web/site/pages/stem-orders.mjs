// /orders-of-stable-stems/: the number of elements of each stable stem, for people who come with a number (SPEC §13.45).
import { cellValues } from "../../lib/groups.mjs";
import { esc, tex } from "../../lib/md.mjs";
import { GS } from "../bundle.mjs";
import { page } from "../frame.mjs";
import { ownValue } from "../grid-data.mjs";
import { atlasHead, BASE_LOC, STEM_CELLS, stemUrl } from "../group-index.mjs";
import { pageGraph } from "../jsonld.mjs";
import { atlasPath, crumbsNav, itemUrl } from "../links.mjs";

const PATH = "/orders-of-stable-stems/";
const SUP = (n) => [...String(n)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]).join("");

/** The smallest prime factor of a prime power is its prime. */
function primeOf(q) {
  for (let p = 2; p * p <= q; p++) if (q % p === 0) return p;
  return q;
}
/** [prime, exponent] of the order of a group, from its summands of prime power order. */
function factors(torsion) {
  const e = new Map();
  for (const q of torsion) {
    const p = primeOf(q);
    e.set(p, (e.get(p) ?? 0) + Math.round(Math.log(q) / Math.log(p)));
  }
  return [...e].sort((a, b) => a[0] - b[0]);
}
const rows = [...STEM_CELLS.keys()]
  .filter((k) => k > 0)
  .sort((a, b) => a - b)
  .map((k) => {
    const v = cellValues(STEM_CELLS.get(k), GS.bases, BASE_LOC).find((x) => x.key === "Z" && x.x.status === "proved");
    if (!v?.x.fg) return { k };
    const [rank, torsion] = v.x.fg;
    if (rank) throw new Error(`stem-orders: stem ${k} is not finite`);
    return { k, v, order: torsion.reduce((a, q) => a * BigInt(q), 1n), f: factors(torsion), own: ownValue(v.cand) };
  });
const gap = rows.find((r) => !r.v).k;
const last = rows.filter((r) => r.v).at(-1).k;
const known = rows.filter((r) => r.v && r.k <= last);
// what the text says of the stems 70 and 71 (tests/test_stem_orders_oeis.py compares the 83 terms)
const at = (k) => known.find((r) => r.k === k).order;
if (at(70) !== 256n || at(71) !== 141498040320n) throw new Error("stem-orders: the orders of the stems 70, 71 changed");

const TITLE = "Orders of the stable homotopy groups of spheres";
const DESCRIPTION =
  `The number of elements of each stable stem from 1 to ${gap - 1}, with its factorization and the group, ` +
  `and of ${known.filter((r) => r.k > gap).length} later stems. Compared with OEIS A048648.`;
const digits = (n) => String(n).replace(/\B(?=(\d{3})+$)/g, " ");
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
      ["Orders", null],
    ],
  }),
  body:
    `${crumbsNav('<a href="/">Atlases</a>', `<a href="${atlasPath(GS.id)}">Stable stems</a>`, "Orders")}\n` +
    `<h1>${TITLE}</h1>\n` +
    '<p class="lede">For k &gt; 0 the k-th stable stem π<sub>k</sub><sup>s</sup> is a finite group, as Serre proved. This is the number of its elements, ' +
    `for every k up to ${gap - 1} and for the later stems whose group the atlas has.</p>\n` +
    '<h2 id="oeis">Compared with the OEIS</h2>\n' +
    '<p>The <a href="https://oeis.org/A048648">On-Line Encyclopedia of Integer Sequences, A048648</a>, lists the orders up to k = 83 (its revision of 28 June 2026, ' +
    `compared on 26 December 2026). 81 of the 83 agree with ours. In the stems 70 and 71 it has 512 and ${digits(2n * at(71))}, twice our ${at(70)} and ${digits(at(71))}: these are the ` +
    `orders of the groups that Isaksen, Wang and Xu print, which <a href="${itemUrl("iwx_2023_stems_70_71")}">Burklund, Isaksen and Xu correct</a>. ` +
    "The two lists have sources in common, so the agreement is no independent check.</p>\n" +
    '<h2 id="list">As a list</h2>\n' +
    `<p>k = 1 to ${gap - 1}, separated by commas:</p>\n<pre><code>${rows
      .filter((r) => r.k < gap)
      .map((r) => r.order)
      .join(", ")}</code></pre>\n` +
    '<h2 id="table">Stem by stem</h2>\n' +
    `<p>* marks a value that the atlas concludes itself and that nobody has refereed. For k = ${rows
      .filter((r) => !r.v && r.k < last)
      .map((r) => r.k)
      .join(", ")} the atlas has no group; the pages of these stems say what is known.</p>\n` +
    '<div class="tablewrap"><table class="groups"><thead><tr><th scope="col">k</th><th scope="col">Order</th><th scope="col">Factorized</th>' +
    '<th scope="col">Group</th></tr></thead><tbody>\n' +
    known
      .map(
        (r) =>
          `<tr><th scope="row"><a href="${stemUrl(r.k)}">${r.k}</a></th><td>${digits(r.order)}${r.own ? "*" : ""}</td><td>` +
          `${esc(r.f.map(([p, e]) => `${p}${e > 1 ? SUP(e) : ""}`).join(" · ")) || "1"}</td><td>${tex(r.v.x.latex, false, "stem orders")}</td></tr>`,
      )
      .join("\n") +
    "\n</tbody></table></div>\n" +
    `<p>More: <a href="/first-unknown-stable-stem/">the first unknown stable stem</a> · <a href="${atlasPath(GS.id)}">all stable stems</a> · ` +
    '<a href="/data/">the data as files</a></p>\n',
});
