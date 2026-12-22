// /ext/: how the groups are computed. The E₂ pages of the Adams spectral sequence at 2, classical and over ℂ (SPEC §13.38).
import { dotChart, extChart, inWeight, TOWER } from "../../lib/ext.mjs";
import { esc } from "../../lib/md.mjs";
import { supNum } from "../../lib/groups.mjs";
import { atlases, B, refs } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { BOUND_STEMS, className, EXT, inStem, LARGE, LAST_STEM, largeClassical, powerOf2, stemLength } from "../ext.mjs";
import { atlasCanon, stemUrl } from "../group-index.mjs";
import { cellUrl, crumbsNav, shortRef } from "../links.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page, subnav } from "../frame.mjs";

const cite = (id, locator) => `<a href="/refs/#ref-${id}">${esc(shortRef(refs[id]))}</a>, ${locator}`;
const arxiv = (id, name, locator) => `<a href="https://arxiv.org/abs/${id}">${name}, arXiv ${id}</a>, ${locator}`;
const zenodo = (n, name) => `<a href="https://zenodo.org/records/${n}">${name}</a>`;
const leanFile = (file, text) =>
  REPO ? `<a href="${REPO}/blob/${B.version.commit}/lean/AtlasOfSpheres/Theory/Steenrod/${file}">${text}</a>` : text;
const pi = (k) => `π<sub>${k}</sub><sup>s</sup>`;

const NOT_GROUPS =
  "<p>These are Ext groups, not homotopy groups. A class can be hit by a differential or support one, and then it says " +
  "nothing about the stem; the atlas has no page of the differentials yet. So the number of classes is an upper bound: " +
  "n classes in a stem allow a 2-primary part of at most 2ⁿ elements.</p>";
const LEGEND = (c) =>
  `<p class="legend">Across: the stem. Up: the Adams filtration. Lines: multiplication by h₀ (upright), h₁ (slope 1) and ` +
  "h₂ (slope 1/3, thin)" +
  (c
    ? "; dashed where the product is τ or a power of τ times the class. A filled circle generates a free module over " +
      "𝔽₂[τ], an open one is killed by a power of τ"
    : "") +
  ". The tower over stem 0 goes on without end. The grey corner was not computed. Point at a circle for its name; it " +
  "leads to its class in the table.</p>";

/** The checks both tables passed, and what Lean proves. */
const checks = (c) =>
  '<h2 id="sources">Where the table comes from</h2><p>The atlas computed it, with the program ' +
  `${REPO ? `<a href="${REPO}/blob/${B.version.commit}/scripts/ext_motivic.py"><code>scripts/ext_motivic.py</code></a>` : "<code>scripts/ext_motivic.py</code>"}` +
  ": a minimal resolution over the dual Steenrod algebra" +
  (c ? ` over ℂ (${cite("DuggerIsaksen2010", "§2")})` : ", the one over ℂ at τ = 1") +
  ". No chart was copied. Tests compare it with published data, class by class, and everything agrees: with " +
  `${zenodo(6987157, "Isaksen–Wang–Xu")}` +
  (c
    ? " (weights, τ-torsion and the products with h₀, h₁, h₂ included)"
    : `, ${zenodo(7865526, "Lin")} and ${zenodo(8021736, "Beauvais-Feisthauer–Chatham–Chua")}`) +
  ". The names are theirs and Isaksen’s " +
  `(${cite("Isaksen2019StableStems", "Table 8")}); a name written here with several factors is a product.</p>` +
  (c
    ? `<p>Complete in the stems 1 to ${EXT.motivic.complete}: Ext over ℂ vanishes above a line of slope 1 ` +
      `(${arxiv("1406.7733", "Guillou–Isaksen", "p. 14")}), and Isaksen–Wang–Xu’s longer table has no further class there. ` +
      `Above a line of slope 1/2 every class is a multiple of h₁ (${arxiv("1501.02872", "Guillou–Isaksen", "Theorem 1.1")}). ` +
      `The spectral sequence converges to the stems over ℂ completed at 2 (${cite("DuggerIsaksen2010", "Corollary 7.15")}).</p>`
    : `<p>Complete in the stems 1 to ${EXT.classical.complete}: Ext vanishes above a line of slope 1/2 (Adams; quoted by ` +
      `${arxiv("1501.02872", "Guillou–Isaksen", "p. 1")}, where the convergence to the 2-completed stems is stated too), and ` +
      "Lin’s table, up to stem + filtration = 261, has no further class there.</p>") +
  "<p>In Lean: " +
  (c
    ? `${leanFile("MotivicExt.lean", "Ext over ℂ")} is proved for stem + filtration ≤ 8, with h₁⁴, the first class killed by τ.`
    : `${leanFile("SteenrodExt.lean", "the dimension of every Ext group")} is proved for stem + filtration ≤ 18.`) +
  " That is a theorem about Ext; it proves no stable stem.</p>";

const SUB = (path) =>
  subnav("Pages: how the groups are computed", [
    [
      "Pages",
      [
        ["/ext/", "Overview", "", null, path === "/ext/"],
        ["/ext/classical/", "Classical", "", null, path === "/ext/classical/"],
        ["/ext/motivic-c/", "Over ℂ", "", null, path === "/ext/motivic-c/"],
        ["/ext/large/", "Large table", "", null, path === "/ext/large/"],
      ],
    ],
  ]);
const crumbs = (name) => crumbsNav('<a href="/ext/">How the groups are computed</a>', name);
const torsion = (c) => (c.kill === null ? "" : `τ${c.kill > 1 ? supNum(c.kill) : ""}-torsion`);

/** One stem's classes as a list; each has the anchor its circle links, and links the same class on the other page. */
const classList = (cs, c) =>
  `<ul class="ext-classes">${cs
    .map((x) => {
      const other = c ? x.under : x.over;
      const to = other ? `${c ? EXT.classical.path : EXT.motivic.path}#${other.id}` : "";
      const facts = [`filtration ${x.f}`, c && `weight ${x.w}`, c && torsion(x)].filter(Boolean).join(", ");
      return (
        `<li id="${x.id}"><b>${className(x)}</b>${x.also && !c ? ` = ${esc(x.also)}` : ""} ` +
        `<span class="legend">${facts}${to ? ` · <a href="${to}">${c ? "at τ = 1" : "over ℂ"}</a>` : ""}</span></li>`
      );
    })
    .join("")}</ul>`;

const stemRange = (table) => Array.from({ length: LAST_STEM + 1 }, (_, k) => k).filter((k) => inStem(table, k).length);

// ---------- classical ----------
function classicalRow(k) {
  const cs = inStem(EXT.classical, k);
  const lead = `<th scope="row" id="stem-${k}"><a href="${stemUrl(k)}#adams">${pi(k)}</a></th>`;
  if (k === 0)
    return (
      `<tr>${lead}<td>${classList(cs.slice(0, TOWER), false)}<p class="legend">and so on: h₀ⁿ for every n</p></td>` +
      "<td>no bound: the tower is ℤ₂</td><td>ℤ₂</td><td></td></tr>"
    );
  const whole = k <= EXT.classical.complete;
  const n = stemLength(k);
  const gone = whole && n !== null ? cs.length - n : null;
  return (
    `<tr>${lead}<td>${classList(cs, false)}</td><td>${whole ? powerOf2(cs.length) : "table not complete"}</td>` +
    `<td>${n === null ? "not known here" : powerOf2(n)}</td><td>${gone === null ? "" : gone || "none"}</td></tr>`
  );
}
const EMPTY = Array.from({ length: EXT.classical.complete }, (_, i) => i + 1).filter(
  (k) => !inStem(EXT.classical, k).length,
);
const compared = Array.from({ length: EXT.classical.complete }, (_, i) => i + 1).filter((k) => stemLength(k) !== null);
const sharp = compared.filter((k) => stemLength(k) === inStem(EXT.classical, k).length);
for (const k of compared)
  if (stemLength(k) > inStem(EXT.classical, k).length) throw new Error(`ext: stem ${k} is larger than its Ext bound`);

const CL_TITLE = "The Adams E₂ page of the sphere at 2: classes and chart";
const CL_DESC =
  `Ext over the Steenrod algebra at the prime 2 up to stem + filtration ${EXT.classical.tmax}: ${EXT.classical.classes.length} ` +
  "classes with their names, and beside each stem the stable group.";
page(EXT.classical.path, {
  sub: SUB(EXT.classical.path),
  title: CL_TITLE,
  description: CL_DESC,
  ld: pageGraph({
    path: EXT.classical.path,
    title: CL_TITLE,
    description: CL_DESC,
    trail: [
      ["How the groups are computed", "/ext/"],
      ["The classical Adams E₂ page", null],
    ],
  }),
  body:
    `${crumbs("Classical")}\n<h1>The classical Adams E₂ page at the prime 2</h1>\n` +
    `<p class="lede">Ext<sup>f</sup>(𝔽₂, 𝔽₂) over the Steenrod algebra, up to stem + filtration = ${EXT.classical.tmax}: the ` +
    "start of the Adams spectral sequence, which converges to the 2-completed stable homotopy groups of spheres.</p>\n" +
    `${NOT_GROUPS}<h2 id="chart">Chart</h2>${extChart(EXT.classical.classes, EXT.classical.tmax)}${LEGEND(false)}\n` +
    '<h2 id="stems">Stem by stem</h2>' +
    `<p>In ${sharp.length} of the stems 1 to ${EXT.classical.complete} the group is as large as its classes allow. ` +
    "In the others differentials remove the classes counted in the last column. No class at all, so no " +
    `2-torsion: stems ${EMPTY.map((k) => `<a href="${stemUrl(k)}#adams">${k}</a>`).join(", ")}.</p>` +
    '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes</th>' +
    '<th scope="col">2-primary order at most</th><th scope="col">Order in the atlas</th>' +
    '<th scope="col">Classes that do not survive</th></tr></thead>' +
    `<tbody>${stemRange(EXT.classical).map(classicalRow).join("\n")}</tbody></table></div>\n${checks(false)}`,
});

// ---------- over ℂ ----------
const GM = atlases.motivic_stable;
const shownOverC = new Map(); // the cells with a value
for (const pg of GM?.pages || [])
  for (const c of pg.cells)
    if (c.view?.sections?.C && c.view.sections.C.plain.trim() !== "?")
      shownOverC.set(`${c.source.s},${c.source.w}`, c.view.sections.C);
/** The cells over ℂ the atlas has no integral value for, where the table is complete: what the number of classes allows. */
const gaps = [];
for (let s = 1; s <= EXT.motivic.complete; s++)
  for (let w = GM.display.w_min; w <= GM.display.w_max; w++)
    if (s - w >= GM.display.m_min && s - w <= GM.display.m_max && !shownOverC.has(`${s},${w}`))
      gaps.push({ s, w, cs: inStem(EXT.motivic, s).filter((c) => inWeight(c, w)) });

const C_TITLE = "The Adams E₂ page over ℂ at 2: motivic classes and chart";
const nTau = EXT.motivic.classes.filter((c) => c.kill !== null).length;
const C_DESC =
  `Ext over the ℂ-motivic Steenrod algebra at 2 up to stem + filtration ${EXT.motivic.tmax}: ${EXT.motivic.classes.length} classes ` +
  "with weight, τ-torsion and name, and their classical images.";
page(EXT.motivic.path, {
  sub: SUB(EXT.motivic.path),
  title: C_TITLE,
  description: C_DESC,
  ld: pageGraph({
    path: EXT.motivic.path,
    title: C_TITLE,
    description: C_DESC,
    trail: [
      ["How the groups are computed", "/ext/"],
      ["The Adams E₂ page over ℂ", null],
    ],
  }),
  body:
    `${crumbs("Over ℂ")}\n<h1>The motivic Adams E₂ page over ℂ at the prime 2</h1>\n` +
    '<p class="lede">Ext over the ℂ-motivic Steenrod algebra, a module over 𝔽₂[τ], up to stem + filtration = ' +
    `${EXT.motivic.tmax}: the start of the spectral sequence that converges to the <a href="${atlasCanon(GM.id)}">motivic stable ` +
    "stems</a> over ℂ, completed at 2.</p>\n" +
    `${NOT_GROUPS}<p>Every class has a weight w, and τ lowers the weight by one: a free class of weight w counts in every ` +
    "weight up to w, a class killed by τᵏ only in the k weights from w down. " +
    `Setting τ = 1 kills the ${nTau} classes with torsion and turns the other ${EXT.motivic.classes.length - nTau} into the ` +
    `<a href="${EXT.classical.path}">classical page</a>. The classes with s + f = 2w are a second copy of the classical page, ` +
    `with degrees doubled (${cite("IsaksenWangXu2023", "Theorem 2.13")}).</p>` +
    `<h2 id="chart">Chart</h2>${extChart(EXT.motivic.classes, EXT.motivic.tmax)}${LEGEND(true)}\n` +
    (gaps.length
      ? '<h2 id="gaps">Cells without an integral value</h2><p>In the stems 1 to ' +
        `${EXT.motivic.complete} the atlas has no integral value over ℂ for these ${gaps.length} cells. The classes there bound the group, ` +
        "completed at 2:</p>" +
        '<div class="tablewrap"><table><thead><tr><th scope="col">Group</th><th scope="col">Classes</th>' +
        `<th scope="col">Order at most</th></tr></thead><tbody>${gaps
          .map(
            ({ s, w, cs }) =>
              `<tr><th scope="row"><a href="${cellUrl(GM.id, null, {}, { s, w })}">π<sub>${s},${w}</sub></a></th><td>` +
              `${cs.map((c) => `${w < c.w ? `τ${c.w - w > 1 ? supNum(c.w - w) : ""}·` : ""}<a href="#${c.id}">${className(c)}</a>`).join(", ") || "none"}` +
              `</td><td>${powerOf2(cs.length)}</td></tr>`,
          )
          .join("")}</tbody></table></div>`
      : "") +
    '\n<h2 id="stems">Stem by stem</h2><div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th>' +
    '<th scope="col">Classes</th></tr></thead><tbody>' +
    stemRange(EXT.motivic)
      .map((k) => {
        const cs = inStem(EXT.motivic, k);
        return (
          `<tr><th scope="row" id="stem-${k}">${k}</th><td>${classList(k ? cs : cs.slice(0, TOWER), true)}` +
          `${k ? "" : '<p class="legend">and so on: h₀ⁿ for every n</p>'}</td></tr>`
        );
      })
      .join("\n") +
    `</tbody></table></div>\n${checks(true)}`,
});

// ---------- the large table ----------
{
  const done = LARGE.complete_to_stem;
  const rows = [...LARGE.stems.values()];
  for (const { stem, bound } of rows)
    if ((stemLength(stem) ?? 0) > bound) throw new Error(`ext: stem ${stem} is larger than its bound`);
  const fmt = (n) => n.toLocaleString("en-US");
  const unknown = rows.filter((r) => stemLength(r.stem) === null).map((r) => r.stem);
  const title = `Ext over ℂ at 2 up to stem + filtration ${LARGE.tmax}: a computed table`;
  const description =
    `The Adams E₂ page over ℂ, computed for the atlas up to stem + filtration ${LARGE.tmax}: ${fmt(LARGE.classes)} classes to ` +
    `download, and a bound for every stable stem up to ${done.classical}.`;
  page(LARGE.path, {
    sub: SUB(LARGE.path),
    title,
    description,
    ld: pageGraph({
      path: LARGE.path,
      title,
      description,
      trail: [
        ["How the groups are computed", "/ext/"],
        ["The large table", null],
      ],
    }),
    body:
      `${crumbs("Large table")}\n<h1>The large Ext table over ℂ at the prime 2</h1>\n` +
      `<p class="lede">The motivic Adams E₂ page over ℂ up to stem + filtration = ${LARGE.tmax}: ${fmt(LARGE.classes)} classes, of which ` +
      `${fmt(LARGE.classes_free)} are free over 𝔽₂[τ]. Those are the classes of the classical page.</p>\n` +
      `<p><a class="dl" href="/data/ext/${LARGE.table}" download>Download the table [CSV, gzip]</a> One line per class: stem, ` +
      "filtration, its number in that place, weight, the power of τ that kills it (empty if none does), and its products with " +
      "h₀, h₁, h₂, … as sums of τᵖ times a class of the target place. Classes have no names here; the " +
      `<a href="${EXT.classical.path}">classical page</a> and <a href="${EXT.motivic.path}">the page over ℂ</a> name those up to ` +
      `stem + filtration ${EXT.motivic.tmax}.</p>\n${NOT_GROUPS}` +
      `<h2 id="chart">Chart</h2><p>The classical classes in the stems 1 to ${done.classical}, all that there are.</p>` +
      `${dotChart(largeClassical(), done.classical)}<p class="legend">Across: the stem. Up: the Adams filtration. Lines: ` +
      "multiplication by h₀ (upright), h₁ (slope 1) and h₂ (slope 1/3, thin).</p>\n" +
      '<h2 id="stems">What each stem allows</h2><p>The first differentials, d₂, were computed by machine and published by ' +
      `${zenodo(8021736, "Beauvais-Feisthauer–Chatham–Chua")}. The classes they leave bound the 2-primary part of the stable stem; from stem ${BOUND_STEMS[0]} on, ` +
      '<a href="#bounds">longer differentials</a> lower the bound. ' +
      `For ${unknown.length} of these stems the atlas has no complete value at 2, so there the bound is what it can say. The ` +
      "group can be much smaller than the bound.</p>" +
      '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes</th>' +
      '<th scope="col">After d₂</th><th scope="col">2-primary order at most</th><th scope="col">Order in the atlas</th>' +
      '<th scope="col">Further classes over ℂ, killed by a power of τ</th></tr></thead><tbody>' +
      rows
        .map(({ stem, e2, e3, bound, torsion }) => {
          const n = stemLength(stem);
          const url = stemUrl(stem);
          return (
            `<tr><th scope="row" id="stem-${stem}">${url ? `<a href="${url}#adams">${pi(stem)}</a>` : pi(stem)}</th><td>${e2}</td>` +
            `<td>${e3}</td><td>${powerOf2(bound)}</td><td>${n === null ? "not known here" : powerOf2(n)}</td>` +
            `<td>${torsion ?? "not complete"}</td></tr>`
          );
        })
        .join("\n") +
      "</tbody></table></div>\n" +
      `<h2 id="bounds">The bounds for the stems ${BOUND_STEMS[0]} to ${BOUND_STEMS[1]}</h2><p>These are a conclusion of the atlas: no source ` +
      "states them. They hold if the published tables they use are right. No group is determined by them.</p><ul>" +
      `<li><strong>d₃.</strong> The differentials d₃ up to stem 90 are known (${zenodo(6987157, "Isaksen–Wang–Xu")}). Beyond, the program ` +
      "looks for all d₃ that respect the products and the motivic weight, and counts what they have in common.</li>" +
      "<li><strong>Every length.</strong> A class that supports a differential in the motivic cofibre of τ does not survive in the sphere " +
      `either, if no class killed by a power of τ interferes. The differentials there were computed by machine and published (${zenodo(6987227, "Isaksen–Wang–Xu")}); ` +
      "the table over ℂ on this page says where nothing interferes.</li></ul>" +
      "<p>As a test the program was run with the known d₃ only up to stem 0, 30, 60 and 80. Up to stem 90 it never found a differential " +
      "that the published tables do not have. No person has refereed the argument yet. " +
      "Least certain are the stems 111, 112, 116 and 117, where the bound uses entries of the machine table for the cofibre that no " +
      "second table confirms, and 108 and 109, where it uses a differential that is missing from the published classical chart. " +
      (REPO
        ? `<a href="${REPO}/blob/${B.version.commit}/research/stem-bounds.md">The argument</a> · ` +
          `<a href="${REPO}/blob/${B.version.commit}/scripts/ext_bounds.py">the program</a> · `
        : "") +
      '<a href="/data/ext/stem-bounds-2.json" download>the bounds [JSON]</a></p>\n' +
      '<h2 id="sources">Where the table comes from</h2><p>Computed for the atlas on one computer with a graphics card, with ' +
      `<a href="${LARGE.program}">the program <code>cmot</code></a>, a part of the atlas’s fork of ` +
      '<a href="https://github.com/SpectralSequences/sseq">sseq</a>. It resolves over the motivic Steenrod algebra with ' +
      `${arxiv("1910.04063", "Nassau’s algorithm", "§7")}, one weight at a time, and multiplies with the GPU code of Joey ` +
      "Beauvais-Feisthauer.</p><p>What was checked: at τ = 1 the number of classes agrees in every place with the published classical " +
      `table (${zenodo(8021736, "Beauvais-Feisthauer–Chatham–Chua")}). Over ℂ the table agrees up to stem + filtration 132 with ` +
      `${zenodo(6987157, "Isaksen–Wang–Xu")}, the products with h₀ to h₃ included. Beyond that the atlas knows no published table over ℂ. ` +
      "There the classes with s + f = 2w form a copy of the classical page with degrees doubled, as they must " +
      `(${cite("IsaksenWangXu2023", "Theorem 2.13")}), and the program itself checks d² = 0 and exactness as it runs. It is not proved ` +
      `in Lean.</p><p>Complete are the classical stems 1 to ${done.classical} and the stems 1 to ${done.C} over ℂ; the ` +
      "table has classes beyond, but not all of them.</p>",
  });
}

// ---------- overview ----------
page("/ext/", {
  sub: SUB("/ext/"),
  title: "How the stable groups are computed: Ext and the Adams E₂ page",
  description:
    "From Ext over the Steenrod algebra to the stable homotopy groups of spheres: the steps, which of them the atlas has, " +
    "and the tables, classical and over ℂ.",
  body:
    "<h1>How the groups are computed</h1>\n" +
    '<p class="lede">The atlases give the groups. Behind a stable group at the prime 2 stands a computation in four steps, and ' +
    "these pages show the first.</p>\n" +
    '<div class="tablewrap"><table><thead><tr><th scope="col">Step</th><th scope="col">What it is</th>' +
    '<th scope="col">In the atlas</th></tr></thead><tbody>' +
    '<tr><th scope="row">1. Ext</th><td>The E₂ page of the Adams spectral sequence: a finite computation in every degree</td>' +
    `<td><a href="${EXT.classical.path}">Classical</a> and <a href="${EXT.motivic.path}">over ℂ</a>, stem + filtration up to ` +
    `${EXT.classical.tmax}, with names; <a href="${LARGE.path}">a large table</a> up to ${LARGE.tmax}</td></tr>` +
    '<tr><th scope="row">2. Differentials</th><td>Which classes cancel each other; what is left is the E<sub>∞</sub> page</td>' +
    `<td>only what they leave at most in a stem, in <a href="${LARGE.path}#stems">the large table</a></td></tr>` +
    '<tr><th scope="row">3. Extensions</th><td>How the classes left in a stem form a group: ℤ/4 or ℤ/2 ⊕ ℤ/2</td><td>not yet</td></tr>' +
    '<tr><th scope="row">4. Groups</th><td>The stable homotopy groups</td>' +
    `<td><a href="${atlasCanon("classical_stable")}">Classical stable</a>, <a href="${atlasCanon(GM.id)}">motivic stable</a></td></tr>` +
    "</tbody></table></div>\n" +
    `<h2 id="example">An example: stem 3</h2><p>The classical page has three classes in stem 3: h₂, h₀h₂ and h₀²h₂. No ` +
    `differential touches them, and multiplication by h₀ stands for multiplication by 2, so the 2-primary part of ` +
    `<a href="${stemUrl(3)}">${pi(3)}</a> = ℤ/24 is ℤ/8. In <a href="${EXT.classical.path}#stem-14">stem 14</a> five classes ` +
    `stand against a group of order 4: a differential from stem 15, d₂(h₄) = h₀h₃², is one of the reasons ` +
    `(${cite("Isaksen2019StableStems", "Table 8")}).</p>\n` +
    '<h2 id="bound">The bound as a check</h2><p>The build compares every 2-primary value of the stable atlases with the number of ' +
    `classes, in the stems 1 to ${EXT.classical.complete} (over ℂ 1 to ${EXT.motivic.complete}), and fails if a group is too large.</p>\n` +
    `<p>Other programs that compute such tables are listed under <a href="/tools/">Tools</a>.</p>`,
});
