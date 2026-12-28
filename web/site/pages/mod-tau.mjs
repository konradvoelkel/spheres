// /ext/mod-tau/ and below: the Adams spectral sequences of the cofibre of τ over ℂ, and of the cofibres of 2, η and ν modulo τ, with
// their differentials (SPEC §13.38). One template; the pages differ in the names and the text.
import { extChart, leanVerified, multiplied, placeOr, power, TOWER } from "../../lib/ext.mjs";
import { subNum, supNum } from "../../lib/groups.mjs";
import { esc } from "../../lib/md.mjs";
import { B } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { BOUND_STEMS, EXT, EXT_FILES, MOD_TAU, SMALL } from "../ext.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { arxiv, computedLine, crumbs, LEAN_MARK, leanLine, SUB, zenodo } from "./ext.mjs";

const FROM =
  'The classes and differentials are from <a href="/tools/#algebraic-novikov">our program <code>algnov</code></a>.';
const UNCHECKED = `${FROM} Lean has checked none of this.`;
/** Lean has the E₂ page of the cofibre of τ in low degrees, which are all on the first page. */
const LEAN =
  computedLine(FROM) +
  leanLine(
    "MotivicBitExtMore.lean",
    "the number of classes in each place of the E₂ page. It uses the output of our other program, <code>cmot</code>, and agrees with this table.",
    "Names, weights and differentials are not part of it, nor that this Ext is the E₂ page of the cofibre of τ.",
  );
/** The two pages of each complex: address, first and last stem, and the parts of the chart with the width of a stem, for the higher stems are crowded. */
const PAGES = [
  {
    slug: "",
    first: 0,
    last: 60,
    parts: [
      [0, 31, 32],
      [32, 47, 62],
      [48, 60, 76],
    ],
  },
  {
    slug: "higher/",
    first: 61,
    last: MOD_TAU.last,
    parts: [
      [61, 72, 84],
      [73, 84, 84],
      [85, MOD_TAU.last, 92],
    ],
  },
];
/** The line of a class, on this page or on the other one; `path`: the complex. */
const at = (path, stem) => `${path}${PAGES.find((p) => stem <= p.last).slug}`;
const sub = (r) => `d${subNum(r)}`;
const file = (path, text) => (REPO ? `<a href="${REPO}/blob/${B.version.commit}/${path}">${text}</a>` : text);

// ---------- names ----------
/** On S/τ: the classes over ℂ it comes from, with a bar over those that a lift goes to. */
const named = (c) => c.from.map((x) => `<span${x.lift ? ' class="bar"' : ""}>${esc(placeOr(x.c))}</span>`).join(" + ");
/** On a small complex: classes of S/τ with the dimension of the cell in brackets. */
const multiple = ({ c, k }) => multiplied({ c, k }) ?? power(k) + (k && c.from.length > 1 ? `(${named(c)})` : named(c));
const namedSmall = (n) => (c) =>
  c.from
    .map((x) => {
      const text = x.sum.map(multiple).join(" + ");
      return `${x.sum.length > 1 || x.sum[0].c.from.length > 1 ? `(${text})` : text}[${x.top ? n : 0}]`;
    })
    .join(" + ");

// ---------- where a class comes from ----------
/** A class on the page over ℂ. The multiples in an h₁-tower have no line there. */
const overC = ({ c }) =>
  c.tower === 2 ? esc(placeOr(c)) : `<a href="${EXT.motivic.path}#${c.id}">${esc(placeOr(c))}</a>`;
const tauPower = (m) => (m ? `τ${m > 1 ? supNum(m) : ""}·` : "");
function originOverC(c) {
  const images = c.from.filter((x) => !x.lift);
  const lifts = c.from.filter((x) => x.lift);
  return [
    images.length ? `from ${images.map(overC).join(" + ")} over ℂ` : "",
    lifts.length ? `goes to ${lifts.map((x) => tauPower(x.c.kill - 1) + overC(x)).join(" + ")} over ℂ` : "",
  ];
}
const onSphere = ({ c, k }) =>
  `${power(k)}<a href="${at(MOD_TAU.path, c.stem)}#${c.inf && c.f >= TOWER ? `stem-${c.stem}` : c.id}">${named(c)}</a>`;
function originOnCells(c) {
  const part = (top) => c.from.filter((x) => x.top === top).flatMap((x) => x.sum);
  const [bottom, top] = [part(false), part(true)];
  return [
    bottom.length ? `from ${bottom.map(onSphere).join(" + ")} on the bottom cell` : "",
    top.length ? `goes to ${top.map(onSphere).join(" + ")} on the top cell` : "",
  ];
}

// ---------- the template ----------
/** The classes on the page, and in the stem after it, whose longer differentials are not excluded. */
function notKnown(classes, first, last, linked) {
  const open = classes.filter((c) => c.through && c.stem >= first && c.stem <= last + 1);
  return open
    .map(
      (c) =>
        ` Not settled: ${linked(c)}, filtration ${c.f}, weight ${c.w}, has no differential up to ${sub(c.through)}; a longer one, to stem ${c.stem - 1} in the same weight, is not excluded.`,
    )
    .join("");
}
function table({ classes, path, last: end }, name, origin, { first, last }) {
  const linked = (c) =>
    c.stem > end
      ? `${name(c)} in stem ${c.stem}`
      : `<a href="${c.stem >= first && c.stem <= last ? "" : at(path, c.stem)}#${c.id}">${name(c)}</a>`;
  const checked = (c) => (path === MOD_TAU.path && leanVerified(c) ? ` · ${LEAN_MARK}` : "");
  const line = (c) => {
    const fate = c.d
      ? `<strong>${sub(c.d[0])}</strong> = ${linked(classes[c.d[1]])}`
      : c.hit
        ? `hit by <strong>${sub(c.hit.d[0])}</strong> of ${linked(c.hit)}`
        : c.through
          ? `${sub(2)} to ${sub(c.through)} vanish; whether a longer differential does is not known`
          : "survives";
    return (
      `<li id="${c.id}"><b>${name(c)}</b> <span class="legend">filtration ${c.f}, weight ${c.w}${c.tower ? ", start of an h₁-tower" : ""} · ` +
      `${origin(c).filter(Boolean).join(", ")}${checked(c)}</span> · ${fate}</li>`
    );
  };
  const rows = Array.from({ length: last - first + 1 }, (_, i) => first + i)
    .map((k) => [k, classes.filter((c) => c.stem === k)])
    .filter(([, cs]) => cs.length)
    .map(([k, cs]) => {
      const written = cs.filter((c) => !c.inf || c.f < TOWER);
      return (
        `<tr><th scope="row" id="stem-${k}">${k}</th><td><ul class="ext-classes">${written.map(line).join("")}</ul>` +
        `${written.length < cs.length ? '<p class="legend">and so on: the multiples by h₀ⁿ for every n</p>' : ""}</td></tr>`
      );
    });
  const shown = classes.filter((c) => c.stem >= first && c.stem <= last && (!c.inf || c.f < TOWER));
  const count = (r) => shown.filter((c) => c.d && c.d[0] === r).length;
  const pages = [...new Set(shown.filter((c) => c.d).map((c) => c.d[0]))].sort();
  const without = [
    shown.some((c) => c.tower) && "the multiples in h₁-towers",
    first === 0 && classes.some((c) => c.inf) && "the ends of the h₀-towers",
  ].filter(Boolean);
  return (
    '\n<h2 id="stems">Stem by stem</h2>' +
    `<p>${shown.length} classes${without.length ? `, besides ${without.join(" and ")}` : ""}: ${pages.map((r) => `${count(r)} support a ${sub(r)}`).join(", ")}, ` +
    `${shown.filter((c) => c.hit).length} are hit, ${shown.filter((c) => !c.d && !c.hit && !c.through).length} survive.${notKnown(classes, first, last, linked)}</p>` +
    '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes, and what becomes of them</th></tr></thead>' +
    `<tbody>${rows.join("\n")}</tbody></table></div>\n`
  );
}
const charts = ({ classes }, circles, { parts, first, last }) =>
  `<h2 id="chart">Chart</h2><p>In ${parts.length} parts: ${parts.map(([x, y]) => `<a href="#chart-${x}">stems ${x} to ${y}</a>`).join(", ")}.</p>` +
  '<p class="legend">Across: the stem. Up: the Adams filtration. Multiplication by h₀ (upright, black), h₁ (one stem on, one up, green) and h₂ (three stems on, ' +
  "one up, thin). Differentials go one stem back: d₂ up by two (orange), d₃ up by three (blue, dashed), " +
  `d₄${classes.some((c) => c.d?.[0] > 4 && c.stem >= first && c.stem <= last + 1) ? " and longer ones" : ""} (black, dotted). ${circles} ` +
  (classes.some((c) => c.tower)
    ? "An arrow: every multiple by a power of h₁ is a further class, with the same differential as the first; chart and table leave these out. "
    : "") +
  "Point at a circle for its name; it leads to its class in the table.</p>" +
  parts.map(([x, y, ux]) => `<h3 id="chart-${x}">Stems ${x} to ${y}</h3>${extChart(classes, x, y, ux)}`).join("\n");
const BASIS =
  "In each place the basis is chosen so that every differential goes from one circle to one circle; this is why some classes are sums. " +
  "A target is right up to the targets of shorter differentials.";
const download = ({ path, last }) =>
  "<p>No person has reviewed the programs, and nothing on this page is proved in Lean.</p>" +
  `<p>Download: <a href="/data/ext/${EXT_FILES[path]}" download>${EXT_FILES[path]}</a>, to stem ${last + 1}; the last stem is there for the differentials that come from it.</p>`;
const write = (t, { slug }, crumb, title, description, body) =>
  page(`${t.path}${slug}`, {
    sided: true,
    stems: true,
    above: SUB(`${t.path}${slug}`),
    title,
    description,
    ld: pageGraph({
      path: `${t.path}${slug}`,
      title,
      description,
      trail: [
        ["How the groups are computed", "/ext/"],
        [crumb, null],
      ],
    }),
    body: `${crumbs(crumb)}\n${body}`,
  });
/** The caveat of the first sentence, where a class is not settled; the paragraph above the table names it. */
const butFor = ({ classes }, { first, last }) =>
  classes.some((c) => c.through && c.stem >= first && c.stem <= last + 1)
    ? ', but for <a href="#stems">one class</a> whose fate is not settled'
    : "";
const range = (p) => `stems ${p.first} to ${p.last}`;
const ending = (p) => (p.first ? `, ${range(p)}` : "");

// ---------- the cofibre of τ ----------
for (const p of PAGES)
  write(
    MOD_TAU,
    p,
    `Modulo τ${ending(p)}`,
    `The cofibre of τ over ℂ at 2: Adams differentials, ${range(p)}`,
    `The motivic Adams spectral sequence of the cofibre of τ over ℂ at the prime 2, ${range(p)}: a chart with every ` +
      "differential, and the fate of every class.",
    `<h1>The cofibre of τ: the Adams spectral sequence modulo τ${ending(p)}</h1>\n` +
      `<p class="lede">Over ℂ, at the prime 2, in the ${range(p)}: the E₂ page, and what every differential does${butFor(MOD_TAU, p)}. ` +
      `The answer can be computed by machine.</p>\n${p.first ? computedLine(UNCHECKED) : LEAN}` +
      "<p>The cofibre S/τ is what remains of the motivic sphere over ℂ, completed at 2, when τ is set to zero. Its stable homotopy groups are " +
      "not those of the sphere: they are the E₂ page of the Adams–Novikov spectral sequence of the classical sphere " +
      `(${arxiv("1809.09290", "Gheorghe–Wang–Xu", "Theorem 1.18")}). A class that survives in stem n and weight w belongs to Adams–Novikov filtration 2w − n. ` +
      "The maps between the sphere and S/τ carry differentials from one to the other, and this is what the table is good for: " +
      '<a href="/ext/large/#bounds">the bounds for the stems ' +
      `${BOUND_STEMS[0]} to ${BOUND_STEMS[1]}` +
      "</a> use it. The chart alone determines no homotopy group of a sphere.</p>\n" +
      `<p>The same for three small complexes modulo τ: the cofibres of ${SMALL.map((x) => `<a href="${x.path}">${x.name}</a>`).join(", ")}.</p>\n` +
      charts(
        MOD_TAU,
        "A filled circle is the image of a class over ℂ, an open one goes to a class that a power of τ kills.",
        p,
      ) +
      table(MOD_TAU, named, originOverC, p) +
      '<h2 id="names">The names</h2><p>Classes here have two sources. A class x over ℂ has an image, written x too. And if τᵐ kills x over ℂ, there is a class one stem on and one ' +
      'filtration down that goes to τᵐ⁻¹x; it is written <span class="bar">x</span>, with a bar. It is one choice among the classes that go there. ' +
      `The names over ℂ are explained on <a href="${EXT.motivic.path}#names">the page over ℂ</a>, with the freedom they leave. ${BASIS}</p>` +
      '<h2 id="sources">Where the table comes from</h2><p>The atlas computed it with <a href="/tools/#algebraic-novikov">its program <code>algnov</code></a>, by the method of Guozhen Wang: ' +
      "the spectral sequence is isomorphic to the algebraic Novikov spectral sequence, which is algebra " +
      `(${arxiv("1809.09290", "Gheorghe–Wang–Xu", "Theorem 1.17")}). ` +
      `${file("scripts/tables/mod_tau_tables.py", "A program")} then chose the basis and the names, with the maps from and to <a href="${EXT.motivic.path}">Ext over ℂ</a>, which a second program computed. ` +
      `Isaksen, Wang and Xu published the first table of this kind (${zenodo(6987227, "Zenodo 6987227")}); ours finds all 2,436 differentials of their machine table. In three rows of their ` +
      'table of names, in the stems 82, 83 and 91, <a href="/corrections/iwx_cofibre_tau_products_82_83_91/">we do not understand the products</a>. ' +
      `${p.first ? "This page shows our result there." : "None of them is in the range of this page."}</p>` +
      download(MOD_TAU),
  );

// ---------- the cofibres of 2, η and ν modulo τ ----------
for (const t of SMALL) {
  const [n] = t.top_cell;
  const name = namedSmall(n);
  for (const p of PAGES)
    write(
      t,
      p,
      `Cofibre of ${t.name}, modulo τ${ending(p)}`,
      `The cofibre of ${t.name} modulo τ over ℂ at 2: Adams differentials, ${range(p)}`,
      `The motivic Adams spectral sequence of the cofibre of ${t.name} modulo τ over ℂ at 2, ${range(p)}: a chart with ` +
        "every differential, and the fate of every class.",
      `<h1>The cofibre of ${t.name} modulo τ${ending(p)}</h1>\n` +
        `<p class="lede">The motivic Adams spectral sequence of S/(${t.name}, τ) over ℂ at the prime 2, in the ${range(p)}: the E₂ page, and every differential${butFor(t, p)}.</p>\n${computedLine(UNCHECKED)}` +
        `<p>S/(${t.name}, τ) is made of two copies of <a href="${MOD_TAU.path}">the cofibre of τ</a>: one on the bottom cell, one on the top cell, ` +
        `${n === 1 ? "one stem" : `${n} stems`} higher, joined by multiplication with ${t.name}. It is not the classical cofibre of ${t.name}, and its homotopy groups are not those of a sphere. ` +
        "A map to or from it carries differentials: a class of the sphere whose fate S/τ does not decide can have an image here whose fate is known.</p>\n" +
        charts(t, "A filled circle comes from the bottom cell, an open one goes to the top cell.", p) +
        table(t, name, originOnCells, p) +
        `<h2 id="names">The names</h2><p>x[0] is the image of the class x of <a href="${MOD_TAU.path}">the cofibre of τ</a> from the bottom cell. x[${n}] is a class that goes to x on the top cell. ` +
        `There is one if ${{ 2: "h₀", η: "h₁", ν: "h₂" }[t.name]} times x is zero, and it is one choice among the classes that go there. Two classes on the bottom cell can have the same ` +
        `image here; then one of the names is used. A bar belongs to <a href="${MOD_TAU.path}#names">the names on the cofibre of τ</a>. ${BASIS}</p>` +
        '<h2 id="sources">Where the table comes from</h2><p>The atlas computed it with <a href="/tools/#algebraic-novikov">its program <code>algnov</code></a>, from the same ' +
        `resolution as the table for the cofibre of τ. That the result is the Adams spectral sequence of S/(${t.name}, τ) follows the proof of ${arxiv("1809.09290", "Gheorghe–Wang–Xu", "§9")} for S/τ; ` +
        'that this proof works here too is <a href="https://github.com/konradvoelkel/algnov/blob/main/NOTE.md">our own argument</a> (section 9 there), and no expert has read it. We know of no published table to compare with. ' +
        "What was checked: the classes fit together with those of the two cells, and both maps carry differentials to differentials.</p>" +
        download(t),
    );
}
