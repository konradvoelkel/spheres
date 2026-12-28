// /ext/odd/ and one page for each odd prime: the E₂ term of the Adams–Novikov spectral sequence (SPEC §13.47).
import { cyclic, heightBands, oddChart, oddClasses } from "../../lib/odd.mjs";
import { supNum } from "../../lib/groups.mjs";
import { B } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { ODD } from "../ext.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { arxiv, cite, computedLine, crumbs, SUB } from "./ext.mjs";

const fmt = (n) => n.toLocaleString("en-US");
const file = (path, text) => (REPO ? `<a href="${REPO}/blob/${B.version.commit}/${path}">${text}</a>` : text);
const AUBRY = '<a href="https://eudml.org/doc/173384">Aubry 1984</a>';
/** The published range at each prime, in stems: where E₂ and the differentials are known, and by whom. */
const PUBLISHED = {
  3: { to: 108, by: cite("Ravenel2003", "Table A3.4") },
  5: { to: 999, by: cite("Ravenel2003", "Table A3.5") },
};
const published = (t) =>
  PUBLISHED[t.prime] ?? {
    to: (3 * t.prime ** 2 + 4 * t.prime) * t.q - 1,
    by: `${AUBRY}, as reported by ${cite("BrunerRognes2021", "p. 464")}`,
  };
/** Prime, stem, filtration: how far the ranks were compared with sseq (research/odd-primes.md §6). */
/**
 * The primes 29 to 47 (Konrad, 2026-12-23): runs to t = 128, checked against the closed formulas, and a guess of the cost to the end of Aubry's range
 * (research/odd-primes.md, "Larger primes"): measured runs to t = p² + 2p at 11 to 29, extrapolated in t with the exponents 7 to 8 (time) and 5 to 6.5
 * (memory) measured at 17 to 23, in p beyond 29 with the exponents 4.7 and 3.2 measured between 17 and 29; both products in two runs.
 * Prime, stem to which t ≤ 128 is complete, hours on one thread (low, high), gigabytes (low, high), machine words of a number.
 */
const LARGER = [
  [29, 7212, 60, 176, 14, 72, 5],
  [31, 7728, 83, 243, 18, 90, 6],
  [37, 9278, 193, 570, 31, 159, 7],
  [41, 10310, 316, 934, 44, 223, 8],
  [43, 10828, 397, 1173, 51, 260, 8],
  [47, 11860, 607, 1796, 68, 348, 9],
];
const days = (h) => (h < 48 ? `${h} hours` : `${Math.round(h / 24)} days`);
const LARGER_SECTION =
  '<h2 id="larger">The primes 29 to 47</h2><p>For each of these primes a run to t = 128 takes a twentieth of a second, and it agrees with the closed formulas everywhere: ' +
  `the lines s = 1 and s = 2, and all lines up to stem (p² + p)q (${cite("Ravenel2003", "Theorem 4.4.20")}). It is not shown, because it holds nothing new. ` +
  "At these primes the generators v₂, v₃ have the degrees p + 1 and p² + p + 1 in units of q, so for a long range E₂ has only the image of J and few other classes. " +
  `Toda computed the stems up to (p² + 2p)q − 4, and ${AUBRY} all below (3p² + 4p)q (both as reported by ${cite("BrunerRognes2021", "p. 464")}). ` +
  "A table goes beyond only from t ≈ 3p² + 4p on, 20 to 50 times further than t = 128.</p>" +
  "<p>What a run to that point would cost is a guess: we extrapolated our runs at the primes 11 to 29, to t = p² + 2p, with the growth measured at 17 to 23. " +
  "Time is on one thread, both products together, in two runs; the memory is that of the larger run. Either may be off by a factor of 3.</p>" +
  '<div class="tablewrap"><table><thead><tr><th scope="col">Prime</th><th scope="col">t ≤ 128 complete to stem</th><th scope="col">Aubry’s range ends at stem</th>' +
  '<th scope="col">Time to get there</th><th scope="col">Memory</th></tr></thead><tbody>' +
  LARGER.map(
    ([p, done, t0, t1, m0, m1, words]) =>
      `<tr><th scope="row">${p}</th><td>${fmt(done)}</td><td>${fmt((3 * p * p + 4 * p) * (2 * p - 2) - 1)}</td><td>${days(t0)} to ${days(t1)}</td>` +
      `<td>${m0} to ${m1} GB${words > 8 ? ", and numbers longer than the program allows" : ""}</td></tr>`,
  ).join("") +
  "</tbody></table></div><p>More threads shorten the time, not the memory. So on one desktop computer with 64 GB, 29 and 31 might go past Aubry’s range; the larger primes could not.</p>\n";

const SSEQ = [
  [3, 120, 45],
  [5, 700, 80],
  [7, 1530, 60],
  [11, 3300, 30],
  [13, 5200, 32],
  [17, 1700, 45],
  [19, 2200, 45],
  [23, 3200, 45],
];
/** The run of 2026-12-28 at 3 (research/odd-primes.md §6): what was compared, and what was not. */
const LONGER_AT_3 =
  '<p id="longer">An earlier table ended at stem 261. The same program, run again to there, gives the same output byte for byte, and this longer table contains it unchanged: ' +
  "every class, algebraic differential, group and product. A run to stem 301 in between is contained in it too. The lines s = 1 and s = 2 are those of the theorems in every degree, and up to stem 48 all lines are " +
  `(${cite("Ravenel2003", "Theorem 4.4.20")}), with <a href="/ext/odd/#checks">one exception in stem 48</a>. No second program has checked the range beyond stem + s = 184, so nothing that is new after stem 261. ` +
  "This is the E₂ page only: it gives no new stable stem.</p>";
const COMPUTED = computedLine(
  'The Ext groups and their products are from <a href="/tools/#odd-primes">our program <code>oddnov</code></a>. Lean has checked none of this.',
);
const LINE = "Ext<sup>s,qt</sup>";
const order = (p, n) => (n ? `${p}${n > 1 ? supNum(n) : ""}` : "1");

const NO_GROUPS =
  "<p>These are Ext groups, not homotopy groups. A class can support a differential or be hit by one. The program computes no differential of this spectral " +
  "sequence; those used below are published ones.</p>";
const PICTURE = '<a href="/notes/the-chromatic-picture/#a-lowest-height-for-every-class">the chromatic picture</a>';
/** The least heights on the page of one prime. */
const heights = ({ prime: p, groups }) => {
  const why =
    `Each class of E₂ has a height n, its column in the chromatic spectral sequence. By Morava’s vanishing theorem (${cite("Ravenel2003", "5.1.15")}) column n ends at the line n² + n, unless ` +
    "p − 1 divides n. So the line of a class gives a lower bound for its height. That this follows is our step; " +
    `${PICTURE} explains it. The height itself is not computed here.`;
  if (p === 3)
    return `<h2 id="heights">Heights</h2><p>${why} At 3 the bound is 2 for every class of the table, since p − 1 = 2.</p>\n`;
  const top = Math.max(...groups.map((g) => g[0]));
  return (
    `<h2 id="heights">Heights</h2><p>${why} The dashed lines in the chart are the steps of this table.</p>` +
    '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Line s</th><th scope="col">Height at least</th><th scope="col">Groups</th></tr></thead><tbody>' +
    heightBands(p, top, groups)
      .map(
        (b) =>
          `<tr><th scope="row">${b.from === b.to ? b.from : `${b.from} to ${b.to}`}</th><td>${b.n}</td><td>${fmt(b.groups)}</td></tr>`,
      )
      .join("") +
    "</tbody></table></div>\n"
  );
};
const what = (c, cs, p, key) => {
  const list = c[key];
  if (!list.length) return "0";
  return list
    .map(([i, k]) => {
      const to = cs[i];
      const own = list.length === 1 && c.name && to.name === `α₁${c.name}`; // the product that the name says
      return `${k === 1 || own ? "" : `${k}·`}${to.under && to.id !== c.next?.id ? `(${to.place})` : `<a href="#${to.id}">${to.name ?? `(${to.place})`}</a>`}`;
    })
    .join(" + ");
};

for (const t of ODD) {
  const { prime: p, q } = t;
  const cs = oddClasses(t);
  // a class that is β₁ times another one has no line of its own; the line of the lowest class of the tower says how long it is
  const heads = cs.filter((c) => !c.under).sort((a, b) => a.stem - b.stem || a.s - b.s);
  const known = published(t);
  const beyond = t.complete_to_stem > known.to;
  const title = `The Adams–Novikov E₂ page of the sphere at the prime ${p}: table and chart`;
  const description =
    `Ext over BP₊BP at the prime ${p} to stem ${fmt(t.complete_to_stem)}: groups, products with α₁ and β₁, chart, and what they allow for the stable stems.`.replace(
      "BP₊BP",
      "BP_*BP",
    );
  const bound = p === 3 ? 109 : Infinity;
  page(t.path, {
    sided: true,
    stems: true,
    above: SUB(t.path),
    title,
    description,
    ld: pageGraph({
      path: t.path,
      title,
      description,
      trail: [
        ["How the groups are computed", "/ext/"],
        ["Odd primes", "/ext/odd/"],
        [`The prime ${p}`, null],
      ],
    }),
    body:
      `${crumbs(`The prime ${p}`)}\n<h1>The Adams–Novikov E₂ page at the prime ${p}</h1>\n` +
      `<p class="lede">${LINE} over BP<sub>*</sub>BP, with q = ${q}, for t ≤ ${t.tmax}: the start of the spectral sequence that converges to the ` +
      `${p}-primary stable homotopy groups of spheres. The table is complete to stem ${fmt(t.complete_to_stem)}.</p>\n${COMPUTED}${NO_GROUPS}` +
      `<p>${
        beyond
          ? `Published, with differentials: to stem ${fmt(known.to)} (${known.by}). ${p === 3 ? `The E₂ page itself was computed by Belmont and Wang to stem 158 (${arxiv("2109.01059", "Belmont–Shimomura", "§3")}). ` : ""}Of what lies beyond, the atlas knows no published table.`
          : `All of it lies in a range that is published: to stem ${fmt(known.to)} (${known.by}).`
      }</p>\n` +
      `<h2 id="line1">The line s = 1</h2><p>In degree t the group is ℤ/${p}<sup>1+v(t)</sup>, with v(t) the exponent of ${p} in t: the image of J, in stem ${q}t − 1 ` +
      `(${cite("Ravenel2003", "Theorems 5.2.6 and 5.3.7")}). Every class survives. Table and chart leave it out.</p>\n` +
      `<h2 id="chart">Chart</h2><p class="legend">Across: t, with the degree ${q}t in brackets; the stem is ${q}t − s. Up: s. One dot for each class of the table. Lines: ` +
      `multiplication by α₁ (one on, one up, green) and β₁ (${p} on, two up, thin).${p > 3 ? ' Dashed: <a href="#heights">the least height</a> goes up.' : ""}</p>${oddChart(cs, t)}\n${heights(t)}` +
      `<h2 id="stems">What is left in each stem</h2><p>${
        p > 5
          ? `Below stem ${fmt(t.stems_to + 1)} the only differentials are Toda’s, d<sub>${2 * p - 1}</sub>(β<sub>${p}/${p}</sub>) = α₁β₁${supNum(p)} up to a unit, and its product with β₁ ` +
            `(${cite("Ravenel2003", "Theorems 4.4.20 and 4.4.22, pp. 134–137")}). So the last column is the order of the ${p}-primary part without the image of J.`
          : p === 5
            ? `Five published differentials and their products leave these orders. In every stem up to ${t.stems_to} they are those of ${cite("Ravenel2003", "Table A3.5")}, without the image of J.`
            : `Eight published differentials and their products leave these orders, without the image of J. In the stems 1 to 108 they are those of ${cite("Ravenel2003", "Table A3.4")}, but for stem 107: ` +
              "the table lists two elements there, and the computation leaves order 3. From stem 109 on more differentials may exist, and the number is only an upper bound."
      } Stems that are not listed have only the image of J.</p>` +
      `<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Order in E₂, s ≥ 2</th><th scope="col">Order left</th></tr></thead><tbody>` +
      t.stems
        .map(
          ([n, e2, left]) =>
            `<tr><th scope="row" id="stem-${n}">${fmt(n)}</th><td>${order(p, e2)}</td><td>${n >= bound && left ? "at most " : ""}${order(p, left)}</td></tr>`,
        )
        .join("") +
      "</tbody></table></div>\n" +
      `<h2 id="classes">The classes</h2><p>${fmt(t.rows.length)} classes for t ≤ ${t.tmax}, in ${fmt(t.groups.length)} groups. A class that is β₁ times another one has no line; the last column says how often ` +
      "β₁ can be applied before the product vanishes or leaves the table. β<sub>m/j,i</sub> is the generator of a cyclic group on the line s = 2, and so defined up to a unit " +
      `(${cite("MillerRavenelWilson1977", "Theorem 2.6")}); a class without a name is given by its place (stem, s). Products are exact for the classes the program chose, which are the named ones up to a unit.</p>` +
      `<div class="tablewrap"><table class="ext-stems ext-classes"><thead><tr><th scope="col">Class</th><th scope="col">Stem</th><th scope="col">s</th><th scope="col">t</th>` +
      `<th scope="col">Adams filtration</th><th scope="col">times ${p}</th><th scope="col">times α₁</th><th scope="col">β₁-multiples</th></tr></thead><tbody>` +
      heads
        .map(
          (c) =>
            `<tr id="${c.id}"><th scope="row">${c.name ?? `(${c.place})`}</th><td>${c.stem}</td><td>${c.s}</td><td>${c.t}</td><td>${c.f}</td>` +
            `<td>${what(c, cs, p, "p")}</td><td>${what(c, cs, p, "alpha1")}</td><td>${c.height}</td></tr>`,
        )
        .join("") +
      "</tbody></table></div>\n" +
      `<h2 id="sources">Where the table comes from</h2><p>Computed for the atlas by <a href="/tools/#odd-primes">its program <code>oddnov</code></a>, with integers modulo ${p}${supNum(t.program_run.digits)}` +
      `${t.program_run.seconds ? `, in ${Math.round(t.program_run.seconds)} seconds on ${t.program_run.threads} threads with ${Math.max(1, Math.round(t.program_run.gigabytes))} GB of memory` : ""}. ` +
      '<a href="/ext/odd/#checks">The checks</a> are on the overview. No person has reviewed the program, and nothing here is proved in Lean.</p>' +
      (p === 3 ? LONGER_AT_3 : "") +
      `<p>Download: <a href="/data/ext/adams-novikov-${p}.json" download>adams-novikov-${p}.json</a>, with every class and all products; ${file("scripts/tables/odd_prime_tables.py", "the script")} that writes it explains the columns.</p>`,
  });
}

const TITLE = "The odd primes: Adams–Novikov E₂ pages from 3 to 23";
const DESCRIPTION =
  "Tables of Ext over BP_*BP at the primes 3 to 23: how far they reach, what was published before, and why there is no motivic page.";
page("/ext/odd/", {
  sided: true,
  above: SUB("/ext/odd/"),
  title: TITLE,
  description: DESCRIPTION,
  ld: pageGraph({
    path: "/ext/odd/",
    title: TITLE,
    description: DESCRIPTION,
    trail: [
      ["How the groups are computed", "/ext/"],
      ["Odd primes", null],
    ],
  }),
  body:
    `${crumbs("Odd primes")}\n<h1>The odd primes</h1>\n` +
    '<p class="lede">At an odd prime p the best start for the stable stems is the Adams–Novikov spectral sequence, whose E₂ page is Ext over BP<sub>*</sub>BP. ' +
    `Here are tables of it for the primes 3 to 23.</p>\n${COMPUTED}` +
    '<div class="tablewrap"><table><thead><tr><th scope="col">Prime</th><th scope="col">q = 2p − 2</th><th scope="col">First class off the image of J</th>' +
    '<th scope="col">Published, with differentials, to stem</th><th scope="col">Table complete to stem</th><th scope="col">Classes</th></tr></thead><tbody>' +
    ODD.map(
      (t) =>
        `<tr><th scope="row"><a href="${t.path}">${t.prime}</a></th><td>${t.q}</td><td>β₁ in stem ${fmt(t.prime * t.q - 2)}</td><td>${fmt(published(t).to)}</td>` +
        `<td>${fmt(t.complete_to_stem)}</td><td>${fmt(t.rows.length)}</td></tr>`,
    ).join("") +
    "</tbody></table></div>" +
    `<p>Published: at 3 and 5 the tables of ${cite("Ravenel2003", "Tables A3.4 and A3.5")}; for every p ≥ 5 the computation of ${AUBRY} below stem (3p² + 4p)q, which the atlas knows from the report in ` +
    `${cite("BrunerRognes2021", "p. 464")} and has not read. Where a table here goes beyond, it gives the E₂ page and its products, not the stems.</p>\n` +
    LARGER_SECTION +
    '<h2 id="all">What holds for every odd prime</h2><ul>' +
    `<li>${LINE} is 0 unless the internal degree is a multiple of q, so differentials d<sub>r</sub> exist only for r ≡ 1 modulo q; the first is d<sub>2p−1</sub> (${cite("Ravenel2003", "Proposition 4.4.2")}).</li>` +
    `<li>The line s = 1 is the image of J: ℤ/p<sup>1+v(t)</sup> in stem qt − 1 (${cite("Ravenel2003", "Theorems 5.2.6 and 5.3.7")}).</li>` +
    `<li>The line s = 2 is a sum of cyclic groups generated by classes β<sub>m/j,i</sub> of order p<sup>i</sup> in stem (m(p + 1) − j)q − 2 (${cite("MillerRavenelWilson1977", "Theorem 2.6")}).</li>` +
    `<li>Up to stem (p² + p)q all lines are known in closed form (${cite("Ravenel2003", "Theorem 4.4.20")}), and the only differentials there are Toda’s and its product with β₁.</li>` +
    `<li>Every α₁x<sup>p</sup> with x of order p is 0 (Toda; ${cite("Ravenel2003", "p. 137")}). So α₁β₁<sup>p</sup> must be hit, and this gives the first differential.</li>` +
    `<li>A class on the line s ≥ 2 has height at least the smallest n ≥ 2 with n² + n ≥ s or p − 1 dividing n: our step from Morava’s vanishing theorem (${cite("Ravenel2003", "5.1.15")}), ` +
    `explained in ${PICTURE}.</li></ul>\n` +
    `<h2 id="motivic">Why there is no page over ℂ</h2><p>At 2 the motivic Adams spectral sequence over ℂ says much about the classical one, because its E₂ page has classes that a power of τ kills. ` +
    `At an odd prime the motivic Steenrod algebra over ℂ is the classical one with τ adjoined, and Ext is free over 𝔽<sub>p</sub>[τ] (${arxiv("2305.12630", "Wang–Zhang", "Propositions 2.1 and 2.3")}): nothing new.</p>\n` +
    '<h2 id="method">How the tables were computed</h2><p><a href="/tools/#odd-primes">The program <code>oddnov</code></a> resolves BP<sub>*</sub> over BP<sub>*</sub>BP degree by degree, with integers modulo a power of p in the coordinates of the logarithm, and filters the result ' +
    "by powers of the ideal (p, v₁, v₂, …). This gives the algebraic Novikov spectral sequence with all its differentials, and from it the groups and the products. If the power of p is too small to see every differential, the program stops.</p>\n" +
    '<h2 id="checks">What was checked</h2><ul>' +
    "<li>At every prime and in every degree of the table the lines s = 1 and s = 2 are those of the theorems above; up to stem (p² + p)q all lines are, with one exception: " +
    `at p = 3 Theorem 4.4.20 lists β₁β<sub>3/2</sub> in its last degree, stem 48, and the computation gives 0. ${cite("Ravenel2003", "pp. 279–280")} itself says that this product is a coboundary.</li>` +
    "<li>At 3 the classes and algebraic differentials agree with the data of Belmont and Wang to stem + s = 184, below Adams filtration 38, where their run ends. " +
    'Beyond that no second program has checked the table; <a href="/ext/odd/3/#longer">what we compared</a> is on the page of the prime 3.</li>' +
    `<li>The ranks of the Adams E₂ page agree with the independent program <code>sseq</code> in every place compared: ${SSEQ.map(([p, stem, f]) => `at ${p} to stem ${fmt(stem)} and filtration ${f}`).join(", ")}. ` +
    "This compares numbers in each degree, not products.</li>" +
    `<li>With published differentials the tables give the orders of ${cite("Ravenel2003", "Tables A3.4 and A3.5")}: at 3 in the stems 1 to 108 except 107, at 5 in the stems 1 to 404.</li>` +
    "<li>In every run the program checks that d² = 0, that the maps for the products are chain maps, and the order of each group in a second way where the digits allow it.</li></ul>",
});
