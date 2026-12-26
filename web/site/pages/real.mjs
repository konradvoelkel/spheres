// /ext/motivic-r/: differentials and hidden extensions over ℝ, as Belmont and Isaksen print them (SPEC §13.58).
import { tex } from "../../lib/md.mjs";
import { refs } from "../bundle.mjs";
import { REAL, REAL_COMPUTED as COMPUTED } from "../ext.mjs";
import { page } from "../frame.mjs";
import { atlasCanon } from "../group-index.mjs";
import { itemUrl } from "../links.mjs";
import { pageGraph } from "../jsonld.mjs";
import { cite, crumbs, SUB } from "./ext.mjs";

const REF = REAL.ref;
if (!refs[REF]) throw new Error(`ext: no reference ${REF}`);
const read = (locator) => cite(REF, locator);
const PATH = "/ext/motivic-r/";
const m = (src) => tex(src, false, PATH);
/** What each table claims to be complete for; the wording follows the statements named in `locator`. */
const CLAIM = {
  4: (t) => `All differentials that stay when h₁ is inverted, to coweight ${t.coweight_to}.`,
  5: (t) => `On all other multiplicative generators of the pages the differentials vanish, to coweight ${t.coweight_to}.`,
  7: (t) => `All that are not products of others, to coweight ${t.coweight_to}.`,
  8: (t) => `All that are not products of others, to coweight ${t.coweight_to}.`,
  12: (t) => `On all other multiplicative generators of E₂ it is zero, to coweight ${t.coweight_to}.`,
  13: (t) => `On all other multiplicative generators of E₃ it is zero, to coweight ${t.coweight_to}, and there are no longer differentials.`,
  14: (t) => `All, to coweight ${t.coweight_to}.`,
  15: (t) => `All, to coweight ${t.coweight_to}. Here h = 2 + ρη is the element that h₀ detects.`,
  16: (t) => `To coweight ${t.coweight_to}. The theorem says “some”; the section announces all, and its proof excludes the others.`,
  17: (t) => `All, to coweight ${t.coweight_to}. The target is a class over ℂ.`,
};
const HEAD = { source: "Class", target: "Goes to", page: "Page", proof: "Proof" };
const table = (t) => {
  const at = Object.fromEntries(t.columns.map((c, i) => [c, i]));
  const differential = t.kind === "differential";
  const target = (r) => {
    const y = r[at.target];
    if (at.page === undefined) return m(y);
    const k = r[at.page]; // the paper leaves the power of ρ out
    return m(`${k > 1 ? `\\rho^{${k}}` : "\\rho"} ${y}`);
  };
  const name = (r) => (t.families?.[t.rows.indexOf(r)] ? `${m("\\rho^3 h_1^{k+2} e_0")}, k ≥ 0` : m(r[at.source]));
  const goal = (r) => (t.families?.[t.rows.indexOf(r)] ? m("P h_1^k c_0") : target(r));
  const place = (r) => (t.families?.[t.rows.indexOf(r)] ? `(${r[0]}+k, ${r[1]}+k, ${r[2]}+k)` : `(${r.slice(0, 3).join(", ")})`.replaceAll("-", "−"));
  return (
    `<h3 id="table-${t.table}">${t.title}</h3><p>${CLAIM[t.table](t)} ${read(t.locator)}.</p>` +
    `<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem, filtration, weight</th><th scope="col">${HEAD.source}</th>` +
    `${at.page === undefined ? "" : `<th scope="col">${HEAD.page}</th>`}<th scope="col">${differential ? "Differential" : HEAD.target}</th>` +
    `${at.proof === undefined ? "" : `<th scope="col">${HEAD.proof}</th>`}</tr></thead><tbody>` +
    t.rows
      .map(
        (r) =>
          `<tr><td>${place(r)}</td><th scope="row">${name(r)}</th>${at.page === undefined ? "" : `<td>${r[at.page]}</td>`}<td>${goal(r)}</td>` +
          `${at.proof === undefined ? "" : `<td>${r[at.proof]}</td>`}</tr>`,
      )
      .join("") +
    "</tbody></table></div>\n"
  );
};
const part = (ss) => REAL.tables.filter((t) => t.spectral_sequence === ss);
const title = "Over ℝ: differentials and hidden extensions of the Adams spectral sequence";
const description = "The printed tables of Belmont and Isaksen for the ℝ-motivic sphere at the prime 2: Bockstein and Adams differentials, hidden extensions by ρ, h and η.";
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
      ["Over ℝ", null],
    ],
  }),
  body:
    `${crumbs("Over ℝ")}\n<h1>Over ℝ: differentials and hidden extensions</h1>\n` +
    `<p class="lede">Two spectral sequences lead from Ext over ℂ to the stable groups over ℝ, completed at 2: the ρ-Bockstein spectral sequence to Ext over ℝ, and the Adams ` +
    `spectral sequence from there to the <a href="${atlasCanon("motivic_stable")}">motivic stable stems</a>. These are the tables that Belmont and Isaksen print for both.</p>\n` +
    `<p>The coweight is the stem minus the weight, and ρ, in stem −1 and weight −1, has coweight 0. <a href="/ext/motivic-r/classes/">Ext over ℝ</a>, computed by us, has its own page with charts. The E<sub>∞</sub> page is not here: the paper shows it only in charts, ` +
    `which the atlas does not read off. The groups the atlas knows are in <a href="${atlasCanon("motivic_stable")}">the atlas of the motivic stable stems</a>.</p>\n` +
    `<p>We typed the tables from arXiv version 1 of ${read("Tables 4, 5, 7, 8 and 12 to 17")}, and compared them with the pages. A test checks that every class and every target has the degree its row asks for. ` +
    `It found <a href="${itemUrl("belmont_isaksen_table_7_tau_power")}">one misprint</a>, corrected here. The mathematics is theirs; none of it is proved in Lean.</p>\n` +
    `<p>Tables 4, 5, 7 and 8 we also checked by a computation of our own, a minimal resolution over the ℝ-motivic Steenrod algebra to stem + filtration ${COMPUTED.stem_plus_filtration_of_the_target_to}: every printed differential occurs in its degree with its length, ` +
    "and every printed hidden extension is divisible by exactly the printed power of ρ. The comparison is by degrees, not by names, and it does not test the statements that there are no others. For the Adams spectral sequence there is no such check. " +
    'The differentials that the program finds, by degree: <a href="/data/ext/motivic-r-2.json" download>motivic-r-2.json</a>.</p>\n' +
    `<h2 id="bockstein">From ℂ to ℝ: the ρ-Bockstein spectral sequence</h2><p>It starts with Ext over ℂ and a polynomial variable ρ. The paper leaves out the factor ρ<sup>r</sup> of a differential d<sub>r</sub>; here it is written.</p>\n` +
    part("rho_bockstein").map(table).join("") +
    '<h2 id="adams">The Adams spectral sequence over ℝ</h2>\n' +
    part("adams").map(table).join("") +
    '<p>Download: <a href="/data/ext/motivic-r-belmont-isaksen.json" download>motivic-r-belmont-isaksen.json</a>.</p>',
});
