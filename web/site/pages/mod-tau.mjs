// /ext/mod-tau/: the Adams spectral sequence of the cofibre of τ over ℂ, with its differentials (SPEC §13.38).
import { extChart, TOWER } from "../../lib/ext.mjs";
import { esc } from "../../lib/md.mjs";
import { B } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { EXT, MOD_TAU } from "../ext.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { arxiv, crumbs, SUB, zenodo } from "./ext.mjs";

const { classes, last } = MOD_TAU;
const shown = classes.filter((c) => c.stem <= last);
const PARTS = [
  [0, 31],
  [32, last],
];
const sub = (r) => `d${String.fromCharCode(8320 + r)}`;
/** The name: the classes over ℂ it comes from, with a bar over those that a lift goes to. */
const named = (c) =>
  c.from.map((x) => `<span${x.lift ? ' class="bar"' : ""}>${esc(x.c.label ?? `(${x.c.stem}, ${x.c.f}, ${x.c.w})`)}</span>`).join(" + ");
const linked = (c) => (c.stem > last ? `${named(c)} in stem ${c.stem}` : `<a href="#${c.id}">${named(c)}</a>`);
/** Where a class comes from or goes to on the page over ℂ. The multiples in an h₁-tower have no line there. */
const overC = ({ c }) => (c.tower === 2 ? esc(c.label ?? `(${c.stem}, ${c.f}, ${c.w})`) : `<a href="${EXT.motivic.path}#${c.id}">${esc(c.label ?? `(${c.stem}, ${c.f}, ${c.w})`)}</a>`);

function line(c) {
  const images = c.from.filter((x) => !x.lift);
  const lifts = c.from.filter((x) => x.lift);
  const origin = [
    images.length ? `from ${images.map(overC).join(" + ")} over ℂ` : "",
    lifts.length ? `goes to ${lifts.map((x) => (x.c.kill > 1 ? `τ${x.c.kill > 2 ? `<sup>${x.c.kill - 1}</sup>` : ""}·` : "") + overC(x)).join(" + ")} over ℂ` : "",
  ].filter(Boolean);
  const fate = c.d
    ? `<strong>${sub(c.d[0])}</strong> = ${linked(classes[c.d[1]])}`
    : c.hit
      ? `hit by <strong>${sub(c.hit.d[0])}</strong> of ${linked(c.hit)}`
      : "survives";
  return (
    `<li id="${c.id}"><b>${named(c)}</b> <span class="legend">filtration ${c.f}, weight ${c.w}${c.tower ? ", start of an h₁-tower" : ""} · ` +
    `${origin.join(", ")}</span> · ${fate}</li>`
  );
}
const list = (cs) => `<ul class="ext-classes">${cs.map(line).join("")}</ul>`;
const rows = Array.from({ length: last + 1 }, (_, k) => [k, shown.filter((c) => c.stem === k)])
  .filter(([, cs]) => cs.length)
  .map(
    ([k, cs]) =>
      `<tr><th scope="row" id="stem-${k}">${k}</th><td>${k ? list(cs) : `${list(cs.slice(0, TOWER))}<p class="legend">and so on: h₀ⁿ for every n</p>`}</td></tr>`,
  );
const count = (r) => shown.filter((c) => c.d && c.d[0] === r).length;
const pages = [...new Set(shown.filter((c) => c.d).map((c) => c.d[0]))].sort();
const file = (path, text) => (REPO ? `<a href="${REPO}/blob/${B.version.commit}/${path}">${text}</a>` : text);

const TITLE = "The cofibre of τ over ℂ at 2: Adams differentials, classes and chart";
const DESC =
  `The motivic Adams spectral sequence of the cofibre of τ over ℂ at the prime 2, up to stem ${last}: a chart with every ` +
  "differential, and the fate of every class.";
page(MOD_TAU.path, {
  sub: SUB(MOD_TAU.path),
  title: TITLE,
  description: DESC,
  ld: pageGraph({
    path: MOD_TAU.path,
    title: TITLE,
    description: DESC,
    trail: [
      ["How the groups are computed", "/ext/"],
      ["The cofibre of τ", null],
    ],
  }),
  body:
    `${crumbs("Modulo τ")}\n<h1>The cofibre of τ: the Adams spectral sequence modulo τ</h1>\n` +
    `<p class="lede">Over ℂ, at the prime 2, in the stems 0 to ${last}: the E₂ page, and what every differential does. All of them are ` +
    "known here, because the answer can be computed by machine.</p>\n" +
    "<p>The cofibre S/τ is what remains of the motivic sphere over ℂ, completed at 2, when τ is set to zero. Its stable homotopy groups are " +
    "not those of the sphere: they are the E₂ page of the Adams–Novikov spectral sequence of the classical sphere " +
    `(${arxiv("1809.09290", "Gheorghe–Wang–Xu", "Theorem 1.18")}). A class that survives in stem n and weight w belongs to Adams–Novikov filtration 2w − n. ` +
    "The maps between the sphere and S/τ carry differentials from one to the other, and this is what the table is good for: " +
    '<a href="/ext/large/#bounds">the bounds for the stems 91 to 152</a> use it. The chart alone determines no homotopy group of a sphere.</p>\n' +
    `<h2 id="chart">Chart</h2><p>In two parts: ${PARTS.map(([x, y]) => `<a href="#chart-${x}">stems ${x} to ${y}</a>`).join(", ")}.</p>` +
    '<p class="legend">Across: the stem. Up: the Adams filtration. Multiplication by h₀ (upright, black), h₁ (one stem on, one up, green) and h₂ (three stems on, ' +
    "one up, thin). Differentials go one stem back: d₂ up by two (orange), d₃ up by three (blue, dashed), " +
    `d₄${pages.at(-1) > 4 ? " and longer ones" : ""} (black, dotted). A filled circle is the image of a class over ℂ, an open one goes to a class that a power of τ kills. ` +
    "An arrow: every multiple by a power of h₁ is a further class, with the same differential as the first; chart and table leave these out. " +
    "Point at a circle for its name; it leads to its class in the table.</p>" +
    PARTS.map(([x, y]) => `<h3 id="chart-${x}">Stems ${x} to ${y}</h3>${extChart(classes, x, y)}`).join("\n") +
    '\n<h2 id="stems">Stem by stem</h2>' +
    `<p>${shown.length} classes, besides the multiples in h₁-towers: ${pages.map((r) => `${count(r)} support a ${sub(r)}`).join(", ")}, ` +
    `${shown.filter((c) => c.hit).length} are hit, ${shown.filter((c) => !c.d && !c.hit).length} survive.</p>` +
    '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes, and what becomes of them</th></tr></thead>' +
    `<tbody>${rows.join("\n")}</tbody></table></div>\n` +
    '<h2 id="names">The names</h2><p>Classes here have two sources. A class x over ℂ has an image, written x too. And if τᵐ kills x over ℂ, there is a class one stem on and one ' +
    'filtration down that goes to τᵐ⁻¹x; it is written <span class="bar">x</span>, with a bar. It is one choice among the classes that go there. ' +
    `The names over ℂ are explained on <a href="${EXT.motivic.path}#names">the page over ℂ</a>, with the freedom they leave. In each place the basis is chosen so that every ` +
    "differential goes from one circle to one circle; this is why some classes are sums. A target is right up to the targets of shorter differentials.</p>" +
    '<h2 id="sources">Where the table comes from</h2><p>The atlas computed it with <a href="/tools/#algebraic-novikov">its program <code>algnov</code></a>, by the method of Guozhen Wang: ' +
    "the spectral sequence is isomorphic to the algebraic Novikov spectral sequence, which is algebra " +
    `(${arxiv("1809.09290", "Gheorghe–Wang–Xu", "Theorem 1.17")}). ` +
    `${file("scripts/mod_tau_tables.py", "A program")} then chose the basis and the names, with the maps from and to <a href="${EXT.motivic.path}">Ext over ℂ</a>, which a second program computed. ` +
    `Isaksen, Wang and Xu published the first table of this kind (${zenodo(6987227, "Zenodo 6987227")}); ours finds all 2,436 differentials of their machine table. In three rows of their ` +
    'table of names, in the stems 82, 83 and 91, <a href="/dissent/#iwx_cofibre_tau_products_82_83_91">we do not understand the products</a>. None of them is in the range of this page.</p>' +
    "<p>No person has reviewed the programs, and nothing on this page is proved in Lean.</p>" +
    `<p>Download: <a href="/data/ext/mod-tau-2.json" download>mod-tau-2.json</a>, to stem ${last + 1}; the last stem is there for the differentials that come from it.</p>`,
});
