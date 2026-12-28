// /ext/: how the groups are computed. The E₂ pages of the Adams spectral sequence at 2, classical and over ℂ (SPEC §13.38).
import {
  classText,
  dotChart,
  edgeStem,
  extChart,
  groupText,
  inWeight,
  LEAN_TO,
  leanVerified,
  TOWER,
  twoExponents,
} from "../../lib/ext.mjs";
import { esc } from "../../lib/md.mjs";
import { cellValues, subNum, supNum } from "../../lib/groups.mjs";
import { COMPUTED_BADGE, LEAN_COMPUTED_BADGE } from "../badges.mjs";
import { atlases, B, refs } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import {
  BOUND_STEMS,
  BOUND_WITHOUT_TMF,
  C_ADAMS,
  className,
  EXT,
  FATE,
  inStem,
  LARGE,
  LAST_STEM,
  largeClassical,
  MOD_TAU,
  ODD,
  PARTS,
  powerOf2,
  SMALL,
  stemLength,
  RANGES,
  rangeText,
} from "../ext.mjs";
import { ownValue } from "../grid-data.mjs";
import { atlasCanon, stemLink, stemUrl } from "../group-index.mjs";
import { cellUrl, crumbsNav, itemUrl, shortRef } from "../links.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page, subnav } from "../frame.mjs";

export const cite = (id, locator) => `<a href="/refs/#ref-${id}">${esc(shortRef(refs[id]))}</a>, ${locator}`;
export const arxiv = (id, name, locator) =>
  `<a href="https://arxiv.org/abs/${id}">${name}, arXiv ${id}</a>, ${locator}`;
/** The differentials of the cofibre of τ from `algnov` alone behind a bound beyond stem 117 (research/stem-bounds.md §5). */
const ALGNOV_ALONE = [
  ["121", "120, 121", "7 (62): d₄"],
  ["131", "130, 131", "9 (68): d₃"],
  ["133", "132, 133", "5 (69): d₃"],
  ["134", "133, 134", "18 (68): d₃"],
  ["140", "139, 140", "4, 18 (72): d₃"],
  ["141", "140, 141", "16, 17, 18 (72): d₃; 16 (73): d₂ and d₃; 18 (73): d₂"],
  ["142", "141, 142", "4, 5, 6 (72), 4 (73): d₃"],
  ["143", "142, 143", "67 (72): d₃"],
  ["144", "143, 144", "4 (74): d₃"],
  ["148", "147, 148", "17 (76): d₃"],
  ["150", "149, 150", "11 (76): d₃"],
  ["153", "152, 153", "18 (80): d₃"],
  ["155", "154, 155", "5, 6 (80): d₄"],
  ["157", "156, 157", "5, 6 (81): d₃"],
  ["158", "157, 158", "5, 6, 7 (80): d₃"],
  ["159", "158, 159", "7 (82): d₃"],
  ["160", "159, 160", "17 (84): d₃"],
  ["161", "160, 161", "15 (84): d₃"],
  ["163", "162, 163", "7 (84): d₃"],
  ["165", "164, 165", "3, 4 (84): d₄; 5 (85): d₃"],
  ["166", "165, 166", "18 (84): d₄"],
  ["172", "171, 172", "4 (88): d₅"],
  ["175", "174, 175", "83 (88): d₃"],
  ["176", "175, 176", "7 (91): d₃"],
];

export const zenodo = (n, name) => `<a href="https://zenodo.org/records/${n}">${name}</a>`;
const leanFile = (file, text) =>
  REPO ? `<a href="${REPO}/blob/${B.version.commit}/lean/AtlasOfSpheres/Theory/Steenrod/${file}">${text}</a>` : text;
/** The line under the heading: what our programs computed, and what of it Lean has checked (SPEC §13.46). */
export const computedLine = (text) => `<p class="computed-line">${COMPUTED_BADGE} ${text}</p>\n`;
export const LEAN_MARK = '<span class="lean-mark">Lean</span>';
/** The second line: `theorem` says what the theorem gives, `not` what it leaves out. */
export const leanLine = (file, theorem, not) =>
  `<p class="computed-line">${LEAN_COMPUTED_BADGE} for stem + filtration ≤ ${LEAN_TO}: ${leanFile(file, "the theorem")} gives ${theorem} ` +
  `These classes have the mark ${LEAN_MARK} in <a href="#stems">the list</a>. ${not}</p>\n`;
const pi = (k) => `π<sub>${k}</sub><sup>s</sup>`;

const NOT_GROUPS =
  "<p>These are Ext groups, not homotopy groups. A class can be hit by a differential or support one, and then it says " +
  `nothing about the stem; the differentials are here for <a href="/ext/motivic-c/#differentials">the sphere over ℂ to stem ${C_ADAMS.last_stem}</a> and for <a href="/ext/mod-tau/">the cofibre of τ</a>. So the number of classes is an upper bound: ` +
  "n classes in a stem allow a 2-primary part of at most 2ⁿ elements.</p>";
const LEGEND = (c) =>
  `<p class="legend">Across: the stem. Up: the Adams filtration. Lines: multiplication by h₀ (upright), h₁ (one stem on, ` +
  "one up) and h₂ (three stems on, one up, thin)" +
  (c
    ? "; dashed where the product is τ or a power of τ times the class. A filled circle generates a free module over " +
      "𝔽₂[τ], an open one is killed by a power of τ. An arrow: every multiple by a power of h₁ is a further class, killed by " +
      "τ; the chart and the table below leave these out"
    : '. The grey steps are <a href="#edge">the edge</a>') +
  ". The tower over stem 0 goes on without end. Point at a circle for its name; it leads to its class in the table.</p>";
/** The chart in its parts, with links to them. */
const charts = (table, c) =>
  `<h2 id="chart">Chart</h2><p>In ${PARTS.length} parts: ${PARTS.map(([x, y]) => `<a href="#chart-${x}">stems ${x} to ${y}</a>`).join(", ")}.</p>${LEGEND(c)}` +
  PARTS.map(
    ([x, y]) =>
      `<h3 id="chart-${x}">Stems ${x} to ${y}</h3>${extChart(table.classes, x, y, undefined, c ? null : edgeStem)}`,
  ).join("\n");

/** The vanishing line of the classical chart, with what our table says about it (tests/test_ext_edge.py). */
const EDGE =
  '<h2 id="edge">The edge</h2><p>Above a certain line, and away from stem 0, the chart is empty. Adams found exactly where: in filtration f the first class ' +
  "stands in stem 2f − 1 if f leaves the remainder 0 or 1 modulo 4, in stem 2f − 2 for the remainder 2, and in stem 2f − 3 for the remainder 3 " +
  `(${cite("Adams1964Lectures", "p. 61")}; ${cite("Ravenel2003", "Theorem 3.4.5(a), p. 87")}). Four steps up are eight stems on. This is the period of Bott, and ` +
  "the classes near the edge repeat with it: they belong to the image of J and the elements μ next to it.</p>" +
  `<p>In <a href="${LARGE.path}">our large table</a> the edge is where Adams put it, in each of the filtrations 1 to 90.</p>`;

/** Where the tables and the names come from, and what Lean proves. */
const checks = (c) =>
  '<h2 id="sources">Where the table comes from</h2><p>The atlas computed it: ' +
  (c ? "this is" : "this is, at τ = 1,") +
  ` the part of <a href="${LARGE.path}">the large table</a> up to stem ${LAST_STEM}, where it has every class. No chart was copied. ` +
  `It agrees with published data ${c ? `(${zenodo(6987157, "Isaksen–Wang–Xu")})` : `(${zenodo(8021736, "Beauvais-Feisthauer–Chatham–Chua")})`}, and up to stem + filtration 60 with ` +
  `${REPO ? `<a href="${REPO}/blob/${B.version.commit}/scripts/tables/ext_motivic.py">a second program of the atlas</a>` : "a second program of the atlas"}, ` +
  `whose tables are <a href="/data/ext/classical-2.json" download>classical-2.json</a> and <a href="/data/ext/motivic-c-2.json" download>motivic-c-2.json</a>.</p>` +
  `<h2 id="names">The names</h2><p>They are those of ${zenodo(6987157, "Isaksen–Wang–Xu")}, whose chart over ℂ has the same classes. ` +
  `${REPO ? `<a href="${REPO}/blob/${B.version.commit}/scripts/tables/ext_names.py">A program</a>` : "A program"} finds which class has which name, from the degree, the ` +
  "torsion and the products with h₀, h₁, h₂. Where several classes share a place a name can belong to more than one of them: f₀ in stem 18, " +
  "for example, is as good a name for f₀ + h₀²h₂h₄. So there a name means the class only up to " +
  (c ? "multiples of τ and classes killed by a smaller power of τ" : "classes that over ℂ have a larger weight") +
  `. A name written with several factors is a product, one with + a sum. An equals sign between two names stands only where both are exactly that class. ${unnamed(c)} The names go back to several authors; for the generators in low stems see ` +
  `${cite("Isaksen2019StableStems", "Table 8")}. Download: <a href="/data/ext/names-c-2.json" download>names-c-2.json</a>.</p>` +
  '<h2 id="theory">What it rests on</h2>' +
  (c
    ? `<p>Ext over ℂ vanishes above a line of slope 1 (${arxiv("1406.7733", "Guillou–Isaksen", "p. 14")}), so the stems shown are complete. ` +
      `Above a line of slope 1/2 every class is a multiple of h₁ (${arxiv("1501.02872", "Guillou–Isaksen", "Theorem 1.1")}). ` +
      `The spectral sequence converges to the stems over ℂ completed at 2 (${cite("DuggerIsaksen2010", "Corollary 7.15")}).</p>`
    : `<p>Ext vanishes above <a href="#edge">the edge</a>, a line of slope 1/2, so the stems shown are complete. The convergence to the 2-completed stems is stated by ${arxiv("1501.02872", "Guillou–Isaksen", "p. 1")}.</p>`) +
  "<p>In Lean: " +
  (c
    ? `${leanFile("MotivicBitExt.lean", "Ext over ℂ")} is proved for stem + filtration ≤ ${LEAN_TO}, with the 35 classes there that τ kills.`
    : `${leanFile("MotivicBitExtMore.lean", "the dimension of every Ext group")} is proved for stem + filtration ≤ ${LEAN_TO}, from the resolution over ℂ at τ = 1.`) +
  " That is a theorem about Ext; it proves no stable stem.</p>";
const unnamed = (c) => {
  const cs = (c ? EXT.motivic : EXT.classical).classes.filter((x) => x.tower < 2);
  return `Of the ${cs.length.toLocaleString("en-US")} classes here ${cs.filter((x) => !x.label).length} have no name yet; their place stands for them.`;
};

export const SUB = (path) =>
  subnav("Pages: how the groups are computed", [
    [
      "Pages",
      [
        ["/ext/", "Overview", "", null, path === "/ext/"],
        ["/ext/classical/", "Classical", "", null, path === "/ext/classical/"],
        ["/ext/motivic-c/", "Over ℂ", "", null, path === "/ext/motivic-c/"],
        ["/ext/motivic-r/", "Over ℝ", "", null, path === "/ext/motivic-r/"],
        ["/ext/motivic-r/classes/", "Over ℝ: classes", "", null, path === "/ext/motivic-r/classes/"],
        ["/ext/c2/", "Over C₂", "", null, path === "/ext/c2/"],
        ["/ext/c2/tables/", "Over C₂: tables", "", null, path === "/ext/c2/tables/"],
        ["/ext/mod-tau/", "Modulo τ", "", null, path.startsWith(MOD_TAU.path)],
        ["/ext/large/", "Table and bounds", "", null, path === "/ext/large/"],
        ["/ext/odd/", "Odd primes", "", null, path.startsWith("/ext/odd/")],
        ["/ext/explainer/", "In plain words", "", null, path === "/ext/explainer/"],
      ],
    ],
    [
      "Spectra",
      path.startsWith(MOD_TAU.path)
        ? [[MOD_TAU.path, "Sphere"], ...SMALL.map((x) => [x.path, `Cofibre of ${x.name}`])].map(([to, text]) => [
            to,
            text,
            "",
            null,
            path.replace("higher/", "") === to,
          ])
        : [],
    ],
    [
      "Primes",
      path.startsWith("/ext/odd/") ? ODD.map((t) => [t.path, String(t.prime), "", null, path === t.path]) : [],
    ],
    [
      "Stems",
      path.startsWith(MOD_TAU.path)
        ? [
            ["", "0 to 60"],
            ["higher/", `61 to ${MOD_TAU.last}`],
          ].map(([h, text]) => [
            path.replace("higher/", "") + h,
            text,
            "",
            null,
            path.endsWith("higher/") === (h !== ""),
          ])
        : [],
    ],
  ]);
export const crumbs = (name) => crumbsNav('<a href="/ext/">How the groups are computed</a>', name);
const torsion = (c) => (c.kill === null ? "" : `τ${c.kill > 1 ? supNum(c.kill) : ""}-torsion`);

/** What a differential does with a class over ℂ, as far as the differentials are known here. */
const linkedClass = (x) => (x.tower === 2 ? className(x) : `<a href="#${x.id}">${className(x)}</a>`);
const dr = (r) => `d${subNum(r)}`;
const tauPower = (n) => (n ? `τ${n > 1 ? supNum(n) : ""}` : "");
/** The class times its power of τ in the weight w. */
const inTheWeight = (x, w) => tauPower(x.w - w) + linkedClass(x);
function fateOf(x) {
  const { d, hit } = FATE.get(x.key) ?? { d: [], hit: [] };
  if (d.length)
    return ` · ${d
      .map(
        (e) =>
          `<strong>${dr(e.r)}</strong>${e.from.length > 1 || e.w < x.w ? `(${e.from.map((c) => inTheWeight(c, e.w)).join(" + ")})` : ""} = ${inTheWeight(e.to, e.w)}`,
      )
      .join(", ")}`;
  if (x.stem > C_ADAMS.last_stem) return "";
  if (!hit.length) return " · survives";
  const e = hit.reduce((a, b) => (b.w > a.w ? b : a)); // the others hit multiples of it that are 0 by then
  const by = `hit by <strong>${dr(e.r)}</strong> of ${e.from.map((c) => inTheWeight(c, e.w)).join(" + ")}`;
  return e.w < x.w ? ` · survives; ${tauPower(x.w - e.w)} times it is ${by}` : ` · ${by}`;
}

/** One stem's classes as a list; each has the anchor its circle links, and links the same class on the other page. */
const classList = (cs, c) =>
  `<ul class="ext-classes">${cs
    .map((x) => {
      const other = c ? x.under : x.over;
      const to = other ? `${c ? EXT.classical.path : EXT.motivic.path}#${other.id}` : "";
      const facts = [`filtration ${x.f}`, c && `weight ${x.w}`, c && torsion(x), x.tower && "start of an h₁-tower"]
        .filter(Boolean)
        .join(", ");
      const fate = c ? fateOf(x) : "";
      return (
        `<li id="${x.id}"><b>${className(x)}</b>${x.also && !c ? ` = ${esc(x.also)}` : ""} ` +
        `<span class="legend">${facts}${leanVerified(x) ? ` · ${LEAN_MARK}` : ""}${to ? ` · <a href="${to}">${c ? "at τ = 1" : "over ℂ"}</a>` : ""}</span>${fate}</li>`
      );
    })
    .join("")}</ul>`;

const stemRange = (table) => Array.from({ length: LAST_STEM + 1 }, (_, k) => k).filter((k) => inStem(table, k).length);

/** The order in the atlas; without a group, what the dataset of Lin, Wang and Xu leaves (the table #ranges). */
const orderCell = (k) => {
  const n = stemLength(k);
  if (n !== null) return powerOf2(n);
  return RANGES.has(k)
    ? `<a href="${LARGE.path}#ranges">${rangeText(k).replace(" elements", "")}</a>`
    : "not known here";
};

// ---------- classical ----------
function classicalRow(k) {
  const cs = inStem(EXT.classical, k);
  const lead = `<th scope="row" id="stem-${k}"><a href="${stemUrl(k)}#adams">${pi(k)}</a></th>`;
  if (k === 0)
    return (
      `<tr>${lead}<td>${classList(cs.slice(0, TOWER), false)}<p class="legend">and so on: h₀ⁿ for every n</p></td>` +
      "<td>no bound: the tower is ℤ₂</td><td>ℤ₂</td><td></td></tr>"
    );
  const n = stemLength(k);
  const gone = n !== null ? cs.length - n : null;
  return (
    `<tr>${lead}<td>${classList(cs, false)}</td><td>${powerOf2(LARGE.stems.get(k).bound)}</td>` +
    `<td>${orderCell(k)}</td><td>${gone === null ? "" : gone || "none"}</td></tr>`
  );
}
const EMPTY = Array.from({ length: LAST_STEM }, (_, i) => i + 1).filter((k) => !inStem(EXT.classical, k).length);
const compared = Array.from({ length: LAST_STEM }, (_, i) => i + 1).filter((k) => stemLength(k) !== null);
const sharp = compared.filter((k) => stemLength(k) === inStem(EXT.classical, k).length);
for (const k of compared)
  if (stemLength(k) > inStem(EXT.classical, k).length) throw new Error(`ext: stem ${k} is larger than its Ext bound`);

const CL_TITLE = "The Adams E₂ page of the sphere at 2: classes and chart";
const CL_DESC =
  `Ext over the Steenrod algebra at the prime 2 up to stem ${LAST_STEM}: chart, classes with their names, and beside each ` +
  "stem the order of the stable group.";
page(EXT.classical.path, {
  sided: true,
  stems: true,
  above: SUB(EXT.classical.path),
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
    `<p class="lede">Ext<sup>f</sup>(𝔽₂, 𝔽₂) over the Steenrod algebra, in the stems 0 to ${LAST_STEM}: the ` +
    "start of the Adams spectral sequence, which converges to the 2-completed stable homotopy groups of spheres.</p>\n" +
    `${computedLine(`The whole table is from <a href="/tools/#our-program">our program <code>cmot</code></a>, over ℂ and at τ = 1.`)}${leanLine("MotivicBitExtMore.lean", "the number of classes in each place, from the output of our program itself.", "Names and products are not part of it.")}` +
    `${NOT_GROUPS}${charts(EXT.classical, false)}\n` +
    '<h2 id="stems">Stem by stem</h2>' +
    `<p>In ${sharp.length} of the stems 1 to ${LAST_STEM} the group is as large as its classes allow. ` +
    "In the others differentials remove the classes counted in the last column. The bound already takes " +
    `<a href="${LARGE.path}#stems">published differentials</a> into account. Where the group is not known, the order or a range for it is ` +
    `<a href="${LARGE.path}#ranges">counted from the dataset of Lin, Wang and Xu</a>. No class at all, so no ` +
    `2-torsion: stems ${EMPTY.map((k) => `<a href="${stemUrl(k)}#adams">${k}</a>`).join(", ")}.</p>` +
    '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes</th>' +
    '<th scope="col">2-primary order at most</th><th scope="col">Order in the atlas</th>' +
    '<th scope="col">Classes that do not survive</th></tr></thead>' +
    `<tbody>${stemRange(EXT.classical).map(classicalRow).join("\n")}</tbody></table></div>\n${EDGE}\n${checks(false)}`,
});

// ---------- over ℂ ----------
const GM = atlases.motivic_stable;
const shownOverC = new Map(); // the cells with a value, integral or completed at 2; a rational 0 says nothing here
for (const pg of GM?.pages || [])
  for (const c of pg.cells) {
    const v = cellValues(c, ["C"]).find((v) => ["Z", "completion:2"].includes(v.key) && v.x.plain.trim() !== "?");
    if (v) shownOverC.set(`${c.source.s},${c.source.w}`, v);
  }
/** The cells over ℂ the atlas has no such value for, in the first stems: what the number of classes allows. */
const GAP_STEMS = 40;
const gaps = [];
for (let s = 1; s <= GAP_STEMS; s++)
  for (let w = GM.display.w_min; w <= GM.display.w_max; w++)
    if (s - w >= GM.display.m_min && s - w <= GM.display.m_max && !shownOverC.has(`${s},${w}`))
      gaps.push({ s, w, cs: inStem(EXT.motivic, s).filter((c) => inWeight(c, w)) });

/** The differentials and hidden extensions to the last stem of the file, and the groups that follow. Printed: `differentials`, `hidden_extensions`. */
const spectralSequence = (() => {
  const last = C_ADAMS.last_stem;
  const at = new Map(EXT.motivic.classes.map((c) => [c.key, c]));
  const exponents = new Map(C_ADAMS.rows);
  const inCell = (s, w) => exponents.get(s).find(([high, low]) => w <= high && (low === null || w >= low))?.[2] ?? [];
  let same = 0;
  for (const [cell, view] of shownOverC) {
    const [s, w] = cell.split(",").map(Number);
    const theirs = s >= 1 && s <= last ? twoExponents(view.x.plain) : null;
    if (!theirs) continue;
    if (theirs.join() !== inCell(s, w).join())
      throw new Error(`ext: E∞ over ℂ gives another group than the atlas in stem ${s}, weight ${w}`);
    if (!ownValue(view.cand)) same++; // what the atlas concludes from this page confirms nothing
  }
  for (const g of gaps) if (g.s <= last) g.group = groupText(inCell(g.s, g.w));
  const LOCATED = ["IsaksenWangXu2023", "Isaksen2019StableStems"];
  const sources = (kind) => LOCATED.map((id) => cite(id, C_ADAMS.locators[kind][id])).join("; ");
  /** A printed name, which leads to our class; the two differ by a relation or a power of τ. */
  const matched = (name, key) => {
    const c = at.get(key.join());
    return c.tower === 2 ? esc(classText(name)) : `<a href="#${c.id}">${esc(classText(name))}</a>`;
  };
  const row = (place, lead, from, to) =>
    `<tr><td>${lead}</td><th scope="row">${from}</th><td>${to}</td><td>(${place.join(", ")})</td></tr>`;
  const head = (lead, to) =>
    `<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">${lead}</th><th scope="col">Class</th><th scope="col">${to}</th><th scope="col">Stem, filtration, weight</th></tr></thead><tbody>`;
  const BY = { tau: "τ", 2: "2", eta: "η", nu: "ν" };
  // the chart of these stems alone: the parts of the whole chart have no differentials, so that none seems to be missing in the later stems
  const drawn = EXT.motivic.classes.map((c) => {
    const [e] = FATE.get(c.key)?.d ?? [];
    return e ? { ...c, d: [e.r, e.to.i] } : c;
  });
  const weights = (high, low) => (low === null ? `w ≤ ${high}` : low === high ? `w = ${high}` : `${low} ≤ w ≤ ${high}`);
  const survivors = (s) =>
    inStem(EXT.motivic, s).filter(
      (c) => c.tower < 2 && !FATE.get(c.key)?.d.length && (FATE.get(c.key)?.hit ?? []).every((e) => e.w < c.w),
    );
  return (
    `<h2 id="differentials">Differentials and hidden extensions to stem ${last}</h2>` +
    "<p>In these stems the whole Adams spectral sequence is known. From the sources are the two tables below, with the names as printed. " +
    "Computed by us are the classes the names stand for, the differentials on all other classes, and the last page.</p>" +
    extChart(drawn, 0, last) +
    '<p class="legend">As <a href="#chart">above</a>, with the differentials, which go one stem back: d₂ up by two (orange), d₃ up by three (blue, dashed), d₄ up by four (black, dotted). Of a class with several, on its multiples by τ, the first is drawn. Where an h₁-tower starts at both ends, the multiples have the same differential. ' +
    "Hidden extensions are not drawn.</p>" +
    `<h3 id="printed-differentials">The differentials</h3><p>From ${sources("d2")}, ${sources("d3")}, and ${sources("d4")}. On all other generators in these stems d₂, d₃ and d₄ are zero ` +
    `(${cite("IsaksenWangXu2023", "Theorems 5.1, 5.7 and 5.37 (v3, pp. 35, 36 and 43)")}), and the later ones start beyond these stems: the first d₅ in stem 56 (Theorem 5.58 and Table 8, pp. 47 and 115), the first d<sub>r</sub> with r ≥ 6 in stem 68 (Theorem 5.68 and Table 9, pp. 50 and 115). The rest follows, since d<sub>r</sub> commutes with τ, h₀, h₁ and h₂: ` +
    `d₃(h₀²h₄) = h₀²d₀, for example. The differentials from stem ${last + 1} are here because they end in stem ${last}. <a href="#stems">The list</a> has the fate of every class.</p>` +
    head("Page", "Differential") +
    C_ADAMS.differentials
      .map(([r, s, f, w, name, x, value, y]) =>
        row(
          [s, f, w],
          dr(r),
          name
            .split(" + ")
            .map((n, i) => matched(n, x[i]))
            .join(" + "),
          matched(value, y),
        ),
      )
      .join("") +
    "</tbody></table></div>" +
    '<h3 id="hidden">The hidden extensions</h3><p>A product of two elements can be nonzero although the product of their classes is zero on the last page; then its class has a higher filtration. ' +
    `By τ: ${sources("tau")}. By 2: ${sources("2")}. By η: ${sources("eta")}. By ν: ${sources("nu")}. Up to multiples by τ, there are no others by τ, 2, η or ν from these stems ` +
    `(${cite("Isaksen2019StableStems", "Propositions 4.1.8, 4.1.14, 4.1.19 and 4.1.24 (v2, pp. 51–54)")}). In these stems the two sources agree.</p>` +
    head("By", "Goes to") +
    C_ADAMS.hidden_extensions
      .map(([by, s, f, w, name, x, target, y]) => row([s, f, w], BY[by], matched(name, x), matched(target, y)))
      .join("") +
    "</tbody></table></div>" +
    "<p>Every name lies in the stem, filtration and weight of its class; a test checks this. In each of these places but three there is a single class, or the name is a product that our table has, so it can mean no other class. The exceptions are f₀, f₁ and Δh₃², which could also be f₀ + τh₁³h₄, f₁ + h₁²h₃h₅ and Δh₃² + τ²h₂²d₁; the differentials are the same on both. " +
    "The class h₀²g is h₀h₂e₀ in our table, since h₀g = h₂e₀, and h₀h₂²g is h₁³h₄c₀. The classes Δh₂², Δh₁h₃, Δh₃², Δh₁d₀ and Δh₀²e₀ are called r, q, y, u and z in the older source, and T is t in both.</p>" +
    '<h3 id="e-infinity">The last page and the groups</h3><p>Multiplication by h₀ on the last page and the hidden extensions by 2, which are in the stems 23 and 40 only, give the groups over ℂ, completed at 2. ' +
    "This step is our own, and nobody has refereed it. " +
    `They agree with the atlas in all ${same} cells of these stems in which it shows a finite group over ℂ that is not its own conclusion; the build checks this. ` +
    `The orders also fit the exact sequence that ties them to the groups of <a href="${MOD_TAU.path}">the cofibre of τ</a>, which another program computed. In stem 0 the tower stands for ℤ₂.</p>` +
    '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes that survive</th><th scope="col">Groups by weight, else 0</th></tr></thead><tbody>' +
    C_ADAMS.rows
      .map(
        ([s, gs]) =>
          `<tr><th scope="row"><a href="#stem-${s}">${s}</a></th><td>${survivors(s).map(linkedClass).join(", ") || "only multiples in h₁-towers"}</td>` +
          `<td>${gs.map(([high, low, g]) => `${weights(high, low)}: ${groupText(g)}`).join("<br>")}</td></tr>`,
      )
      .join("") +
    '</tbody></table></div><p>Download: <a href="/data/ext/motivic-c-adams-2.json" download>motivic-c-adams-2.json</a>.</p>\n'
  );
})();

const given = gaps.some((g) => g.group !== undefined);
const C_TITLE = "The Adams E₂ page over ℂ at 2: motivic classes and chart";
const C_DESC =
  `Ext over the ℂ-motivic Steenrod algebra at 2 up to stem ${LAST_STEM}: chart, and the classes with weight, τ-torsion and ` +
  "name, and their classical images.";
page(EXT.motivic.path, {
  sided: true,
  stems: true,
  above: SUB(EXT.motivic.path),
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
    '<p class="lede">Ext over the ℂ-motivic Steenrod algebra, a module over 𝔽₂[τ], in the stems 0 to ' +
    `${LAST_STEM}: the start of the spectral sequence that converges to the <a href="${atlasCanon(GM.id)}">motivic stable ` +
    "stems</a> over ℂ, completed at 2.</p>\n" +
    `${computedLine('The whole table is from <a href="/tools/#our-program">our program <code>cmot</code></a>.')}${leanLine("MotivicBitExt.lean", "the number of classes in each place and the power of τ that kills each, from the output of our program itself.", "Names, weights and products are not part of it.")}` +
    `${NOT_GROUPS}<p>Every class has a weight w, and τ lowers the weight by one: a free class of weight w counts in every ` +
    "weight up to w, a class killed by τᵏ only in the k weights from w down. " +
    "Setting τ = 1 kills the classes with torsion and turns the free ones into the " +
    `<a href="${EXT.classical.path}">classical page</a>. The classes with s + f = 2w are a second copy of the classical page, ` +
    `with degrees doubled (${cite("IsaksenWangXu2023", "Theorem 2.13")}).</p>` +
    `<p>To stem ${C_ADAMS.last_stem} this page also has <a href="#differentials">the differentials, the hidden extensions and the groups that follow</a>.</p>` +
    `${charts(EXT.motivic, true)}\n${spectralSequence}` +
    (gaps.length
      ? '<h2 id="gaps">Cells without a value</h2><p>In the stems 1 to ' +
        `${GAP_STEMS} the atlas has no value over ℂ, integral or completed at 2, for these ${gaps.length} cells. The classes there bound the group, ` +
        `completed at 2${given ? `; to stem ${C_ADAMS.last_stem} the last page gives it` : ""}:</p>` +
        '<div class="tablewrap"><table><thead><tr><th scope="col">Group</th><th scope="col">Classes</th>' +
        `<th scope="col">Order at most</th>${given ? '<th scope="col">By the last page</th>' : ""}</tr></thead><tbody>${gaps
          .map(
            ({ s, w, cs, group }) =>
              `<tr><th scope="row"><a href="${cellUrl(GM.id, null, {}, { s, w })}">π<sub>${s},${w}</sub></a></th><td>` +
              `${cs.map((c) => `${w < c.w ? `τ${c.w - w > 1 ? supNum(c.w - w) : ""}·` : ""}${c.tower < 2 ? `<a href="#${c.id}">${className(c)}</a>` : className(c)}`).join(", ") || "none"}` +
              `</td><td>${powerOf2(cs.length)}</td>${given ? `<td>${group ?? `beyond stem ${C_ADAMS.last_stem}`}</td>` : ""}</tr>`,
          )
          .join("")}</tbody></table></div>`
      : "") +
    '\n<h2 id="stems">Stem by stem</h2><div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th>' +
    '<th scope="col">Classes</th></tr></thead><tbody>' +
    stemRange(EXT.motivic)
      .map((k) => {
        const cs = inStem(EXT.motivic, k).filter((c) => c.tower < 2);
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
  const title = `Ext over ℂ at 2 up to stem + filtration ${LARGE.tmax}: download and bounds`;
  const description =
    `The Adams E₂ page over ℂ, computed for the atlas up to stem + filtration ${LARGE.tmax}: ${fmt(LARGE.classes)} classes to ` +
    `download, and a bound for every stable stem up to ${done.classical}.`;
  page(LARGE.path, {
    sided: true,
    stems: true,
    above: SUB(LARGE.path),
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
      computedLine('The table to download is from <a href="/tools/#our-program">our program <code>cmot</code></a>.') +
      `<p class="computed-line">${LEAN_COMPUTED_BADGE} for stem + filtration ≤ ${LEAN_TO} only, a small part of it: see <a href="${EXT.motivic.path}">the page over ℂ</a>.</p>\n` +
      `<p><a class="dl" href="/data/ext/${LARGE.table}" download>Download the table [CSV, gzip]</a> One line per class: stem, ` +
      "filtration, its number in that place, weight, the power of τ that kills it (empty if none does), and its products with " +
      "h₀, h₁, h₂, … as sums of τᵖ times a class of the target place. Classes have no names here; the " +
      `<a href="${EXT.classical.path}">classical page</a> and <a href="${EXT.motivic.path}">the page over ℂ</a> show the stems up to ` +
      `${LAST_STEM} with charts and names.</p>\n${NOT_GROUPS}` +
      `<h2 id="chart">All complete stems at a glance</h2><p>The classical classes in the stems 1 to ${done.classical}, all that there are.</p>` +
      `${dotChart(largeClassical(), done.classical)}<p class="legend">Across: the stem. Up: the Adams filtration. Lines: ` +
      "multiplication by h₀ (upright), h₁ (slope 1) and h₂ (slope 1/3, thin).</p>\n" +
      '<h2 id="stems">What each stem allows</h2><p>The first differentials, d₂, were computed by machine and published by ' +
      `${zenodo(8021736, "Beauvais-Feisthauer–Chatham–Chua")}. The classes they leave bound the 2-primary part of the stable stem; from stem ${BOUND_STEMS[0]} on, ` +
      '<a href="#bounds">longer differentials</a> lower the bound. ' +
      `For ${unknown.length} of these stems the atlas has no complete value at 2, and the group can be much smaller than the bound. Up to stem ${[...RANGES.keys()].at(-1)} ` +
      'the column “Order in the atlas” then has the order, or a range for it, <a href="#ranges">counted from the dataset of Lin, Wang and Xu</a>.</p>' +
      '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes</th>' +
      '<th scope="col">After d₂</th><th scope="col">2-primary order at most</th><th scope="col">Order in the atlas</th>' +
      '<th scope="col">Further classes over ℂ, killed by a power of τ</th></tr></thead><tbody>' +
      rows
        .map(({ stem, e2, e3, bound, torsion }) => {
          const url = stemUrl(stem);
          return (
            `<tr><th scope="row" id="stem-${stem}">${url ? `<a href="${url}#adams">${pi(stem)}</a>` : pi(stem)}</th><td>${e2}</td>` +
            `<td>${e3}</td><td>${powerOf2(bound)}</td><td>${orderCell(stem)}</td>` +
            `<td>${torsion ?? "not complete"}</td></tr>`
          );
        })
        .join("\n") +
      "</tbody></table></div>\n" +
      `<h2 id="bounds">The bounds for the stems ${BOUND_STEMS[0]} to ${BOUND_STEMS[1]}</h2><p>These are concluded here: no source ` +
      "states them. They hold if the tables they use are right. No group is determined by them.</p><ul>" +
      `<li><strong>d₃.</strong> The differentials d₃ up to stem 90 are known (${zenodo(6987157, "Isaksen–Wang–Xu")}). Beyond, the program ` +
      "looks for all d₃ that respect the products and the motivic weight, and counts what they have in common.</li>" +
      "<li><strong>Every length.</strong> A class that supports a differential in the motivic cofibre of τ does not survive in the sphere " +
      `either, if no class killed by a power of τ interferes. The differentials there were computed by machine and published (${zenodo(6987227, "Isaksen–Wang–Xu")}), ` +
      'and again, with more of them, by <a href="/tools/#algebraic-novikov">the atlas’s program <code>algnov</code></a>, whose table is used here; ' +
      "the table over ℂ on this page says where nothing interferes.</li>" +
      "<li><strong>tmf.</strong> The sphere maps to the spectrum of topological modular forms. A class that goes to a class with a differential there does not " +
      `survive in the sphere either. The map and the differentials of tmf were published by Lin, Wang and Xu (${zenodo(14272279, "Zenodo 14272279")}). This lowers ` +
      `every bound, by at most a factor ${powerOf2(Math.max(...[...BOUND_WITHOUT_TMF].map(([k, b]) => b - LARGE.stems.get(k).bound)))}.</li></ul>` +
      "<p>As a test the program was run with the known d₃ only up to stem 0, 30, 40, 60, 75 and 80. Up to stem 90 it never found a differential " +
      `that the published tables do not have. From stem 91 on nothing it found contradicts the dataset of Lin, Wang and Xu (${zenodo(14272279, "Zenodo 14272279")}): ` +
      "d₂ has the same rank in every place where they have it. d₃ has it in 1,259 of the 1,260 places where both decide it (in 358 it is not zero). In the last place, in stem 173, they list a d₃ whose target is already hit by a d₂ of the " +
      `${zenodo(8021736, "published table")}, which is undecided in theirs. And nowhere does the program find more differentials than their data allow. Their data end at stem + filtration 261 ` +
      '(<a href="https://arxiv.org/abs/2412.10876">arXiv 2412.10876</a>). No person has refereed the argument yet.</p>' +
      "<p>The table of <code>algnov</code> has all 2,436 differentials of the published machine table, each from the same place with the same length, and its E₂ is " +
      "what the table over ℂ predicts in all 42,293 degrees up to stem 180 that this table reaches. This compares numbers in each degree, not names of classes. The method is the one of the " +
      "published table, Guozhen Wang’s, and no person has reviewed the program.</p>" +
      "<p>What some of the bounds rest on. This list and the table below it are about the bounds without tmf, the column <code>bound</code> of the file; the pages show " +
      "<code>bound_with_tmf</code>.</p><ul>" +
      "<li><strong>94 and 95:</strong> two d₄ from stem 95, in filtrations 41 and 42. Isaksen, Wang and Xu published them, for the cofibre " +
      `(${zenodo(6987227, "Zenodo 6987227")}) and for the sphere (${zenodo(6987157, "Zenodo 6987157")}); only their machine table stops at filtration 40.</li>` +
      "<li><strong>110 and 111:</strong> two d₃ of the cofibre from stem 111, in filtrations 50 and 51. They come from <code>algnov</code> alone, and nobody has confirmed " +
      "them. That the two classes do not survive fits the known order 2⁵ of the group Ext¹ in which they lie. Without them the bounds are " +
      "2²⁵ and 2³³.</li>" +
      "<li><strong>111, 112, 116 and 117:</strong> differentials of the machine table beyond stem 110, where no curated chart confirms them. " +
      "<code>algnov</code> finds the same ones, with the limits just named.</li>" +
      "<li><strong>108 and 109:</strong> one d₅ of the cofibre that is missing from the published classical chart.</li>" +
      "<li><strong>126 and 127:</strong> the differentials of the cofibre on the tower of h₀ in stem 127. That all but eight of its 64 classes do not survive is " +
      "a theorem: the group Ext¹ there has order 2⁸. The lengths of the differentials come from <code>algnov</code>; Lin, Wang and Xu have the same ones " +
      "up to filtration 25. Without them the bounds are 2⁸⁰ and 2⁹⁴.</li>" +
      "<li><strong>158 and 159:</strong> in part on the tower of h₀ in stem 159, in the same way; there six of its classes survive, since Ext¹ has order 2⁶. Without the " +
      "differentials from this tower the bounds are 2⁷⁷ and 2⁸⁰.</li>" +
      "<li><strong>120, 121, 130 to 134, 139 to 144, 147 to 150, 152 to 166, 171, 172 and 174 to 176:</strong> differentials of the cofibre from stems beyond 120, from <code>algnov</code> alone. " +
      "The atlas knows no published table of the cofibre to compare them with. The next table names them. From 34 of its 38 places Lin, Wang and Xu have a differential of the same length in the sphere; " +
      "from stem 121 they have a shorter one, and in three places (stems 140, 166 and 172) theirs is undecided.</li>" +
      "<li><strong>123 to 125:</strong> a d₃ from stem 124, filtration 7, a d₄ from stem 125, filtration 6, and two d₃ from stem 126, filtrations 4 and 6. " +
      "Lin, Wang and Xu have differentials of the same length in the sphere from these places.</li></ul>" +
      "<p>The 38 places in the cofibre of τ whose differentials come from <code>algnov</code> alone and carry a bound beyond stem 117. Without any one of them the two bounds " +
      "in its row are higher by a factor 2. No other differential from <code>algnov</code> alone beyond stem 127 is needed, except on the " +
      "tower in stem 159.</p>" +
      '<div class="tablewrap"><table><thead><tr><th scope="col">From stem</th><th scope="col">Bounds</th>' +
      '<th scope="col">Filtration (weight): differentials</th></tr></thead><tbody>' +
      ALGNOV_ALONE.map(
        ([stem, bounds, places]) => `<tr><td>${stem}</td><td>${bounds}</td><td>${places}</td></tr>`,
      ).join("") +
      "</tbody></table></div><p>" +
      (REPO
        ? `<a href="${REPO}/blob/${B.version.commit}/research/stem-bounds.md">The argument</a> · ` +
          `<a href="${REPO}/blob/${B.version.commit}/scripts/tables/ext_bounds.py">the program</a> · `
        : "") +
      '<a href="/data/ext/stem-bounds-2.json" download>the bounds [JSON]</a></p>\n' +
      `<h2 id="ranges">The stems ${[...RANGES.keys()][0]} to ${[...RANGES.keys()].at(-1)} by the dataset of Lin, Wang and Xu</h2>` +
      "<p>Their machine proofs decide most differentials of the sphere in this range, far more than the program above. The table ends where theirs is no longer complete " +
      '(<a href="https://doi.org/10.5281/zenodo.14272279">Zenodo 14272279</a>, <a href="https://arxiv.org/abs/2412.10876">arXiv 2412.10876</a>). ' +
      "Counting what their table leaves gives a range for the order of the 2-primary part. The count is the atlas’s: the upper end takes every undecided class as " +
      "surviving unless it must die, the lower end lets every undecided differential hit a class where it can. It cannot hit the image of J or what topological " +
      `modular forms (tmf) see. Where these two parts together are larger, their order is the lower end (${cite("BrunerRognes2021", "Table 9.4 and Theorem 11.89")}; ` +
      `${cite("BehrensMahowaldQuigley2020", "Theorem 1.2")}). In stem 120 the element κ̄⁶ counts too (${cite("BehrensHillHopkinsMahowald2020", "Proposition 12.1")}), in stem 126 ` +
      "the element θ₆ and one more. In every stem up to 90 where the atlas has the group, the order lies in this range. " +
      `Where both ends agree the order is known; <a href="${itemUrl("classical_stable_pi_91_lwx")}">stem 91</a>, <a href="${itemUrl("classical_stable_pi_92_lwx")}">stem 92</a>, ` +
      `<a href="${itemUrl("classical_stable_pi_93_lwx")}">stem 93</a>, <a href="${itemUrl("classical_stable_pi_97_lwx")}">stem 97</a>, ` +
      [95, 98]
        .map((k) => `<a href="${itemUrl(`classical_stable_pi_${k}_two_primary_order`)}">stem ${k}</a>, `)
        .join("") +
      `<a href="${itemUrl("classical_stable_pi_101_two_primary")}">stem 101</a>, ` +
      [96, 102, 105, 108].map((k) => `<a href="${itemUrl(`classical_stable_pi_${k}`)}">stem ${k}</a>, `).join("") +
      `<a href="${itemUrl("classical_stable_pi_109_two_primary_lwx")}">stem 109</a> and ` +
      `<a href="${itemUrl("classical_stable_pi_110_two_primary_lwx")}">stem 110</a> have entries of their own. For stems 91 and 92 a lemma of Isaksen, Wang and Xu is used too, for 108 and 109 one differential of their table for the cofibre of τ. The orders in stems 94 to 96, 98, 101, 102, 105 and 108, and one end or both for 99, 100, 103, 106, 107, 112 to 117, 119 to 121, 124 to 129, 134 to 137, 141, 142, 144, 147 to 150, 160, 162, 165, 166, 168, 170, 172 and 173, rest on arguments of ours that nobody has refereed.</p>` +
      '<div class="tablewrap"><table><thead><tr><th scope="col">Stem</th><th scope="col">Order of the 2-primary part</th>' +
      '<th scope="col">Bound of the program above</th></tr></thead><tbody>' +
      [...RANGES.keys()]
        .map(
          (k) =>
            `<tr><td>${stemLink(k)}</td><td>${rangeText(k).replace(" elements", "")}</td><td>${powerOf2(LARGE.stems.get(k).bound)}</td></tr>`,
        )
        .join("") +
      '</tbody></table></div><p><a href="/data/ext/stem-ranges-lwx-2.json" download>The ranges [JSON]</a>, as exponents of 2</p>\n' +
      '<h2 id="sources">Where the table comes from</h2><p>Computed for the atlas with <a href="/tools/#our-program">its own ' +
      "program</a>, a part of its fork of sseq. The Tools page says how it works, what is new in it and whose work it builds on; " +
      `<a href="/ext/#method">the method</a> in general is on the overview. The table was made by <a href="${LARGE.program}">this ` +
      "version</a>.</p><p>What was checked: at τ = 1 the number of classes agrees in every place with the published classical " +
      `table (${zenodo(8021736, "Beauvais-Feisthauer–Chatham–Chua")}) up to stem 256, and up to stem + filtration 261 with that of Lin, Wang and Xu. Over ℂ the table agrees up to stem + filtration 132 with ` +
      `${zenodo(6987157, "Isaksen–Wang–Xu")}, the products with h₀ to h₃ included. Beyond that the atlas knows no published table over ℂ. ` +
      "There the classes with s + f = 2w form a copy of the classical page with degrees doubled, as they must " +
      `(${cite("IsaksenWangXu2023", "Theorem 2.13")}), and the program itself checks d² = 0 and exactness as it runs. Lean has checked ` +
      `its output for stem + filtration ≤ ${LEAN_TO}, and nothing beyond.</p><p>Complete are the classical stems 1 to ${done.classical} and the stems 1 to ${done.C} over ℂ; the ` +
      "table has classes beyond, but not all of them.</p>",
  });
}

// ---------- overview ----------
/** The general method; what is special to the atlas's program is on /tools/ (Konrad, 2026-12-22). */
const METHOD =
  "<p><strong>The spectral sequence.</strong> The cohomology of a space or spectrum with coefficients 𝔽₂ is a module over the " +
  "Steenrod algebra A, the algebra of all stable operations on it. The Adams spectral sequence starts from the algebra of these " +
  "modules, Ext<sub>A</sub>(𝔽₂, 𝔽₂), and ends at the stable stems, completed at 2. Its differentials d₂, d₃, … go from one stem to " +
  "the one below. Ext itself is linear algebra and a computer can do it; the differentials need further ideas.</p>" +
  "<p><strong>A minimal resolution.</strong> To compute Ext one covers 𝔽₂ by a free A-module, then the kernel of that map by " +
  "another, and so on, each with as few generators as possible: … → C₂ → C₁ → C₀ → 𝔽₂. Then each generator of C<sub>f</sub> is a " +
  "class of filtration f, and nothing more has to be computed. The f-th map says also how the classes multiply with h₀, h₁, h₂, … " +
  "In each degree this is a matrix over 𝔽₂, of which one needs the kernel and the image. The matrices grow quickly " +
  "with the degree, and this limits every such table.</p>" +
  "<p><strong>Over ℂ.</strong> The motivic Steenrod algebra over ℂ has one more grading, the weight, and its scalars are 𝔽₂[τ], " +
  "where τ has weight −1 and changes no other degree. Two values of τ are special. At τ = 1 it is the classical Steenrod algebra, " +
  `so the table over ℂ contains <a href="${EXT.classical.path}">the classical one</a>. At τ = 0 many products vanish, and the ` +
  "algebra is simpler. A resolution over ℂ can therefore be found in two steps: resolve at τ = 0, " +
  "then correct the maps by terms with τ, τ², …, until two maps in a row compose to zero again. The generators stay the same. The " +
  "corrected maps give Ext over ℂ as a module over 𝔽₂[τ]: a coefficient τᵏ in the dual complex makes a class that τᵏ kills.</p>" +
  "<p><strong>What the weight is good for.</strong> The classical differentials come from differentials over ℂ, and those respect the " +
  `weight. So the table over ℂ rules out differentials that the classical table alone would allow. <a href="${LARGE.path}#bounds">The ` +
  "bounds for the higher stems</a> use this.</p>";
page("/ext/", {
  sided: true,
  above: SUB("/ext/"),
  title: "How the stable groups are computed: Ext and the Adams E₂ page",
  description:
    "From Ext over the Steenrod algebra to the stable homotopy groups of spheres: the steps, which of them the atlas has, " +
    "and the tables, classical and over ℂ.",
  body:
    "<h1>How the groups are computed</h1>\n" +
    '<p class="lede">The atlases give the groups. Behind a stable group at the prime 2 stands a computation in four steps, and ' +
    "these pages show the first. What a spectral sequence is, and why a page of it gives a bound and not a group, is on " +
    '<a href="/ext/explainer/">In plain words</a>.</p>\n' +
    '<div class="tablewrap"><table><thead><tr><th scope="col">Step</th><th scope="col">What it is</th>' +
    '<th scope="col">In the atlas</th></tr></thead><tbody>' +
    '<tr><th scope="row">1. Ext</th><td>The E₂ page of the Adams spectral sequence: a finite computation in every degree</td>' +
    `<td><a href="${EXT.classical.path}">Classical</a> and <a href="${EXT.motivic.path}">over ℂ</a> to stem ${LAST_STEM}, ` +
    `with charts and names; <a href="/ext/motivic-r/classes/">over ℝ</a> and <a href="/ext/c2/">over C₂</a> to stem 30; <a href="${LARGE.path}">the whole table</a>, up to stem + filtration ${LARGE.tmax}, to download. ` +
    '<a href="/ext/odd/">At the odd primes 3 to 23</a>: the E₂ page of the Adams–Novikov spectral sequence</td></tr>' +
    '<tr><th scope="row">2. Differentials</th><td>Which classes cancel each other; what is left is the E<sub>∞</sub> page</td>' +
    `<td><a href="${EXT.motivic.path}#differentials">Over ℂ</a> to stem ${C_ADAMS.last_stem}; beyond, for the sphere, only what they leave at most in a stem, in <a href="${LARGE.path}#stems">the large table</a>; all of them for ` +
    `<a href="${MOD_TAU.path}">the cofibre of τ</a> and three small complexes over it, to stem ${MOD_TAU.last}; <a href="/ext/motivic-r/#adams">over ℝ</a> the published ones, to stem − weight 12, and those that follow</td></tr>` +
    '<tr><th scope="row">3. Extensions</th><td>How the classes left in a stem form a group: ℤ/4 or ℤ/2 ⊕ ℤ/2</td>' +
    `<td>to stem 28, with the generators on the page of each stem; in <a href="${stemUrl(23)}#generators">stem 23</a> one is hidden from the classes. ` +
    `Beyond that they are contained in the groups, which come from the literature; there is no table of them yet. <a href="/ext/motivic-c/#hidden">Over ℂ</a> the hidden ones by 2, η, ν and τ to stem ${C_ADAMS.last_stem}; <a href="/ext/motivic-r/#adams">over ℝ</a> the hidden ones by ρ, h and η that are published</td></tr>` +
    '<tr><th scope="row">4. Groups</th><td>The stable homotopy groups</td>' +
    `<td><a href="${atlasCanon("classical_stable")}">Classical stable</a>, <a href="${atlasCanon(GM.id)}">motivic stable</a></td></tr>` +
    "</tbody></table></div>\n" +
    `<h2 id="example">An example: stem 3</h2><p>The classical page has three classes in stem 3: h₂, h₀h₂ and h₀²h₂. No ` +
    `differential touches them, and multiplication by h₀ stands for multiplication by 2, so the 2-primary part of ` +
    `<a href="${stemUrl(3)}">${pi(3)}</a> = ℤ/24 is ℤ/8. In <a href="${EXT.classical.path}#stem-14">stem 14</a> five classes ` +
    `stand against a group of order 4: a differential from stem 15, d₂(h₄) = h₀h₃², is one of the reasons ` +
    `(${cite("Isaksen2019StableStems", "Table 8")}).</p>\n` +
    '<h2 id="labels">What our own computations are worth</h2><p>Most tables here come from our own programs, not from the literature. Two labels say so:</p>' +
    `<p>${COMPUTED_BADGE} One of our programs computed it. We compare it with published tables where there are any; the page says which. ` +
    "No person has reviewed the programs.</p>" +
    `<p>${LEAN_COMPUTED_BADGE} Lean has also checked the result, in the range named beside the label. So far that is ` +
    `<a href="${EXT.motivic.path}">Ext over ℂ</a>, <a href="${EXT.classical.path}">classical Ext</a> and the E₂ page of <a href="${MOD_TAU.path}">the cofibre of τ</a>, each for stem + filtration ≤ ${LEAN_TO}. ` +
    "There the check ran in Lean’s kernel, so the result is a theorem, proved in Lean. If we ever run our checker as a compiled program instead, one " +
    "must also trust Lean’s compiler; the page will then say so, and we shall not call the result proved.</p>" +
    "<p>Neither label speaks about a program beyond the range named, or about a stable stem. An argument of ours, not a computation, is marked " +
    `<a href="/conventions/#status-and-verification">concluded here</a>.</p>\n` +
    `<h2 id="method">How Ext is computed</h2>${METHOD}\n` +
    '<h2 id="hopf">The classes h₀, h₁, h₂, … and the Hopf maps</h2><p>The classes of filtration 1 are h₀, h₁, h₂, …: h<sub>j</sub> ' +
    "belongs to the Steenrod square Sq<sup>2<sup>j</sup></sup> and lies in stem 2<sup>j</sup> − 1. The first four stand for elements every " +
    `topologist knows (${cite("Isaksen2019StableStems", "Table 1")}, for η, ν and σ):</p>` +
    '<div class="tablewrap"><table><thead><tr><th scope="col">Class</th><th scope="col">Stem</th><th scope="col">Element it detects</th>' +
    '<th scope="col">Where it comes from</th></tr></thead><tbody>' +
    [
      ["h₀", 0, "2", "multiplication by 2"],
      ["h₁", 1, "η", "the Hopf fibration S³ → S², from the complex numbers"],
      ["h₂", 3, "ν", "the Hopf fibration S⁷ → S⁴, from the quaternions"],
      ["h₃", 7, "σ", "the Hopf fibration S¹⁵ → S⁸, from the octonions"],
    ]
      .map(
        ([h, k, x, from]) =>
          `<tr><th scope="row"><a href="${EXT.classical.path}#c-${k}-1">${h}</a></th><td><a href="${stemUrl(k)}">${k}</a></td><td>${x}</td><td>${from}</td></tr>`,
      )
      .join("") +
    "</tbody></table></div><p>There the list of Hopf maps ends. The class h<sub>j</sub> survives exactly if stem 2<sup>j</sup> − 1 has an element of " +
    '<a href="/open/solved/#problem-hopf_invariant_one">Hopf invariant one</a>, and Adams showed that it does not for j ≥ 4: ' +
    `d₂(h<sub>j</sub>) = h₀h<sub>j−1</sub>² ≠ 0 (${cite("BurklundXu2023", "Theorems 1.1 and 1.2, pp. 1–2")}). So h₄ in stem 15 is the first class of ` +
    "filtration 1 that stands for no element. The squares h<sub>j</sub>² belong in the same way to the " +
    '<a href="/open/solved/#problem-kervaire_invariant_problem">Kervaire invariant one problem</a>: they survive for j ≤ 6, and not for j ≥ 7 ' +
    `(${cite("BurklundXu2023", "Theorems 1.4 and 1.5, p. 2")}; for h₆², ${cite("LinWangXu2024", "Theorem 1.4")}, a recent preprint whose proofs were not checked here).</p>\n` +
    '<h2 id="bound">The bound as a check</h2><p>The build compares every 2-primary value of the stable atlases with the number of ' +
    `classes left, in the stems 1 to ${LARGE.complete_to_stem.classical} (over ℂ 1 to ${LARGE.complete_to_stem.C}), and fails if a group is too large.</p>\n` +
    '<p>The <a href="/tools/#our-program">atlas’s own program</a> and <a href="/tools/others/">others that compute such ' +
    "tables</a> are on the Tools page.</p>",
});
