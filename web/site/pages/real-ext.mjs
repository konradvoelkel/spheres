// /ext/motivic-r/classes/: Ext over ℝ, computed by scripts/ext_motivic_r.py, as charts by coweight and a list of classes (SPEC §13.58).
import { extChart, extName } from "../../lib/ext.mjs";
import { supNum } from "../../lib/groups.mjs";
import { esc } from "../../lib/md.mjs";
import { atlasCanon } from "../group-index.mjs";
import { REAL_CLASSES as T } from "../ext.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { cite, computedLine, crumbs, SUB, zenodo } from "./ext.mjs";

const PATH = "/ext/motivic-r/classes/";
/** The charts show the filtrations below this one; higher there are only towers. */
const CUT = 16;
/** The classes over stem 0 that are written out; the tower goes on. */
const TOWER = 4;
const at = Object.fromEntries(T.columns.map((c, i) => [c, i]));
const power = (letter, k) => (k ? letter + (k > 1 ? supNum(k) : "") : "");
/** "t^2 h1 c0" -> "τ²h₁c₀" */
const written = (name) => {
  const [, tau, k, rest] = name.match(/^(t(?:\^(\d+))?(?: |$))?(.*)$/);
  return power("τ", tau ? Number(k ?? 1) : 0) + (rest ? extName(rest) : "");
};
const all = T.rows.map((r) => ({
  coweight: r[at.coweight],
  stem: r[at.stem],
  f: r[at.f],
  w: r[at.stem] - r[at.coweight],
  number: r[at.number],
  killed: r[at.killed_by_rho_to_the],
  names: r[at.names].map(written),
  products: [r[at.h0], r[at.h1]],
  id: `r${r[at.coweight]}-${r[at.stem]}-${r[at.f]}${r[at.number] ? `-${r[at.number] + 1}` : ""}`,
}));
const key = (c, stem, f, n) => `${c},${stem},${f},${n}`;
const byPlace = new Map(all.map((c) => [key(c.coweight, c.stem, c.f, c.number), c]));
const label = (c) => c.names.join(" or ") + (c.names.length > 1 ? ` (${c.number + 1})` : "");
const COWEIGHTS = Array.from({ length: T.coweight_to + 1 }, (_, c) => c);

/** The generators of one coweight in the form that extChart draws. */
function drawn(c) {
  const cs = all.filter((x) => x.coweight === c && x.f < CUT);
  const index = new Map(cs.map((x, i) => [x.id, i]));
  return cs.map((x, i) => {
    const h = x.products.map((terms) =>
      terms.flatMap(([stem, n, k]) => {
        const j = index.get(byPlace.get(key(c, stem, x.f + 1, n))?.id);
        return j === undefined ? [] : [[j, k]];
      }),
    );
    return {
      i,
      ...x,
      label: `${label(x)}${x.killed === null ? "" : `, killed by ${power("ρ", x.killed)}`}`,
      kill: null,
      open: x.killed !== null,
      tower: x.f === CUT - 1 && x.products[1].length ? 1 : 0,
      h: [...h, []],
    };
  });
}
const product = (c, h) =>
  c.products[h]
    .map(([stem, n, k]) => {
      const y = byPlace.get(key(c.coweight, stem, c.f + 1, n));
      const text = y ? label(y) : `(${stem}, ${c.f + 1}, ${stem - c.coweight})`;
      return power("ρ", k) + (k && y?.names.length > 1 ? `·[${esc(text)}]` : (k ? "·" : "") + esc(text));
    })
    .join(" + ") || "0";
const list = (c) => {
  const cs = all.filter((x) => x.coweight === c && !(x.stem === 0 && x.f >= TOWER));
  return (
    '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Class</th><th scope="col">Stem, filtration, weight</th>' +
    '<th scope="col">Killed by</th><th scope="col">times h₀</th><th scope="col">times h₁</th></tr></thead><tbody>' +
    cs
      .map(
        (x) =>
          `<tr id="${x.id}"><th scope="row">${esc(label(x))}</th><td>(${x.stem}, ${x.f}, ${x.w})</td>`.replaceAll("-", (m, i, s) => (/\(\d+, \d+, $/.test(s.slice(0, i)) ? "−" : m)) +
          `<td>${x.killed === null ? "no power of ρ" : power("ρ", x.killed)}</td><td>${product(x, 0)}</td><td>${product(x, 1)}</td></tr>`,
      )
      .join("") +
    "</tbody></table></div>"
  );
};
const free = all.filter((c) => c.killed === null && c.coweight > 0);
const title = "Ext over ℝ at the prime 2: classes and charts";
const description = `Ext over the ℝ-motivic Steenrod algebra at 2 as a module over 𝔽₂[ρ], computed for the atlas to stem ${T.stems_to} and stem − weight ${T.coweight_to}: charts, names, ρ-torsion, products with h₀ and h₁.`;
page(PATH, {
  sided: true,
  above: SUB(PATH),
  title,
  description,
  ld: pageGraph({
    path: PATH,
    title,
    description,
    trail: [
      ["How the groups are computed", "/ext/"],
      ["Over ℝ", "/ext/motivic-r/"],
      ["Classes", null],
    ],
  }),
  body:
    `${crumbs("Ext over ℝ")}\n<h1>Ext over ℝ: classes and charts</h1>\n` +
    '<p class="lede">The E₂ page of the Adams spectral sequence of the ℝ-motivic sphere at the prime 2, one chart for each coweight (stem minus weight). ' +
    `It converges to the <a href="${atlasCanon("motivic_stable")}">motivic stable stems</a> over ℝ, completed at 2.</p>\n` +
    computedLine(
      `<code>scripts/ext_motivic_r.py</code> builds a minimal resolution over the ℝ-motivic Steenrod algebra. The table has all generators in stems 0 to ${T.stems_to} with stem + filtration below ${T.stem_plus_filtration_below} and coweight at most ${T.coweight_to}. ` +
        "Runs to a larger range give the same table.",
    ) +
    '<h2 id="reading">How to read the charts</h2><p>Ext over ℝ is a module over 𝔽₂[ρ], and ρ lies in stem −1, weight −1 and filtration 0, so it does not change the coweight. A circle is a generator x of this module; its multiples ρx, ρ²x, … lie to its left ' +
    "in the same row, and the charts leave them out. A filled circle generates a free module, an open one is killed by the power of ρ in the list. To find the classes of a degree, take every generator in the row to the right of it whose power of ρ reaches that far.</p>" +
    '<p class="legend">Across: the stem. Up: the Adams filtration. Lines: multiplication by h₀ (upright) and h₁ (one stem on, one up); a dashed line leads to y when the product is a multiple of y by a power of ρ. An arrow: the tower goes on. ' +
    `The charts stop at filtration ${CUT - 1}. Point at a circle for its name; it leads to its class in the list.</p>\n` +
    `<p id="stem-0">In every even coweight 2k there is a tower τ<sup>2k</sup>h₀ⁿ over stem 0, without end; the lists give its first classes. Multiplication by 2 is detected by h₀ + ρh₁, not by h₀.</p>\n` +
    `<h2 id="names">The names</h2><p>Modulo ρ a generator becomes a class over ℂ, and it has the name of that class (${zenodo(6987157, "Isaksen–Wang–Xu")}). So a name fixes it only up to multiples of ρ; a product or a hidden extension can depend on the choice, ` +
    `and here it is the one the program makes. In ${all.filter((c) => c.names.length > 1).length} cases two classes over ℂ have the same degree and both names are given. Belmont and Isaksen use other names for some classes; ` +
    'their tables, with the differentials from here on, are on the page <a href="/ext/motivic-r/">Over ℝ</a>.</p>\n' +
    `<h2 id="free">The free generators</h2><p>In coweight 0 they are the powers of h₁. In the other coweights: ${free.map((c) => `<a href="#${c.id}">${esc(label(c))}</a>`).join(", ")}. ` +
    "With ρ inverted they give Ext over the classical Steenrod algebra, with h<sub>i+1</sub> in the place of h<sub>i</sub> " +
    `(${cite("DuggerIsaksen2017MW", "Theorem 4.1")}).</p>\n` +
    `<h2 id="chart">Charts</h2><p>${COWEIGHTS.map((c) => `<a href="#coweight-${c}">Coweight ${c}</a>`).join(", ")}.</p>\n` +
    COWEIGHTS.map(
      (c) => `<h3 id="coweight-${c}">Coweight ${c}</h3>${extChart(drawn(c), 0, T.stems_to)}<details><summary>The classes of coweight ${c}</summary>${list(c)}</details>`,
    ).join("\n") +
    `\n<h2 id="checks">Checks</h2><p>Modulo ρ the resolution has the generators of our table over ℂ. All printed Bockstein differentials and hidden extensions of ${cite("BelmontIsaksen2022", "Tables 4, 5, 7 and 8")} occur in their degrees. ` +
    "In coweights 4, 5 and 8 to 12 the order of Ext equals the order of the C₂-equivariant group of Araki and Iriye in every stem from 1 to 13 where realization is an isomorphism and we know it. None of this is proved in Lean.</p>\n" +
    '<p>Download: <a href="/data/ext/motivic-r-generators-2.json" download>motivic-r-generators-2.json</a>.</p>',
});
