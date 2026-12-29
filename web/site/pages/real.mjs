// /ext/motivic-r/: differentials and hidden extensions over ℝ, as Belmont and Isaksen print them (SPEC §6.2).
import { esc, tex } from "../../lib/md.mjs";
import { B, refs, tables } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { classText, groupText } from "../../lib/ext.mjs";
import { REAL, REAL_ADAMS as ADAMS, REAL_CLASSES, REAL_COMPUTED as COMPUTED } from "../ext.mjs";
import { page } from "../frame.mjs";
import { atlasCanon } from "../group-index.mjs";
import { cellUrl, idUrl, itemUrl } from "../links.mjs";
import { pageGraph } from "../jsonld.mjs";
import { COMPUTED_BADGE } from "../badges.mjs";
import { cite, crumbs, SUB } from "./ext.mjs";

const REF = REAL.ref;
if (!refs[REF]) throw new Error(`ext: no reference ${REF}`);
const read = (locator) => cite(REF, locator);
const PATH = "/ext/motivic-r/";
const m = (src) => tex(src, false, PATH);
/** What each table claims to be complete for; the wording follows the statements named in `locator`. */
const CLAIM = {
  4: (t) => `All differentials that stay when h₁ is inverted, to coweight ${t.coweight_to}.`,
  5: (t) =>
    `On all other multiplicative generators of the pages the differentials vanish, to coweight ${t.coweight_to}.`,
  7: (t) => `All that are not products of others, to coweight ${t.coweight_to}.`,
  8: (t) => `All that are not products of others, to coweight ${t.coweight_to}.`,
  12: (t) => `On all other multiplicative generators of E₂ it is zero, to coweight ${t.coweight_to}.`,
  13: (t) =>
    `On all other multiplicative generators of E₃ it is zero, to coweight ${t.coweight_to}, and there are no longer differentials.`,
  14: (t) => `All, to coweight ${t.coweight_to}.`,
  15: (t) => `All, to coweight ${t.coweight_to}. Here h = 2 + ρη is the element that h₀ detects.`,
  16: (t) =>
    `To coweight ${t.coweight_to}. The theorem says “some”; the section announces all, and its proof excludes the others.`,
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
  const place = (r) =>
    t.families?.[t.rows.indexOf(r)]
      ? `(${r[0]}+k, ${r[1]}+k, ${r[2]}+k)`
      : `(${r.slice(0, 3).join(", ")})`.replaceAll("-", "−");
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

// ---------- the Adams spectral sequence on all classes, and the groups (scripts/tables/ext_motivic_r_adams.py) ----------
const DCOL = Object.fromEntries(ADAMS.differential_columns.map((c, i) => [c, i]));
const known = new Set(REAL_CLASSES.rows.map((r) => r.slice(0, 4).join()));
/** A generator has its line on the page of the classes. */
const generator = (r) => {
  const [c, s, f, n] = [r[DCOL.coweight], r[DCOL.stem], r[DCOL.filtration], r[DCOL.number]];
  const text = esc(classText(r[DCOL.class]));
  return n !== null && known.has([c, s, f, n].join())
    ? `<a href="/ext/motivic-r/classes/#r${c}-${s}-${f}${n ? `-${n + 1}` : ""}">${text}</a>`
    : text;
};
const differentialTable = (page) =>
  `<h3 id="d${page}">d<sub>${page}</sub></h3><div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Class</th><th scope="col">Differential</th><th scope="col">Stem, filtration, weight</th></tr></thead><tbody>` +
  ADAMS.differentials
    .filter((r) => r[DCOL.page] === page)
    .map(
      (r) =>
        `<tr><th scope="row">${generator(r)}</th><td>${esc(classText(r[DCOL.value]))}</td><td>(${r[DCOL.stem]}, ${r[DCOL.filtration]}, ${r[DCOL.stem] - r[DCOL.coweight]})</td></tr>`,
    )
    .join("") +
  "</tbody></table></div>\n";
const GCOL = Object.fromEntries(ADAMS.columns.map((c, i) => [c, i]));
const COWEIGHTS = [...new Set(ADAMS.rows.map((r) => r[GCOL.coweight]))];
const rowOf = new Map(ADAMS.rows.map((r) => [`${r[GCOL.coweight]},${r[GCOL.stem]}`, r]));
const groupOf = (r) => r[GCOL.possible].map(groupText).join(" or ");
const cell = (c, s) => {
  const r = rowOf.get(`${c},${s}`);
  if (!r) return "<td></td>";
  const url = cellUrl("motivic_stable", null, {}, { s, w: s - c }).replace("#", "?base=R#");
  return `<td><a href="${url}">${groupOf(r)}</a></td>`;
};
const LAST = Math.max(...ADAMS.rows.map((r) => r[GCOL.stem]));
const undecided = ADAMS.rows.filter((r) => r[GCOL.possible].length > 1);
const groupsTable =
  '<div class="tablewrap"><table><thead><tr><th scope="col">Stem</th>' +
  COWEIGHTS.map((c) => `<th scope="col">Coweight ${c}</th>`).join("") +
  "</tr></thead><tbody>" +
  Array.from({ length: LAST }, (_, i) => i + 1)
    .map((s) => `<tr><th scope="row">${s}</th>${COWEIGHTS.map((c) => cell(c, s)).join("")}</tr>`)
    .join("") +
  "</tbody></table></div>\n";
/** The classes behind the groups, one coweight at a time. */
const lastPage = (c) =>
  `<details><summary>The last page in coweight ${c}</summary><div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes, by filtration</th><th scope="col">Order</th></tr></thead><tbody>` +
  ADAMS.rows
    .filter((r) => r[GCOL.coweight] === c && r[GCOL.classes].length)
    .map((r) => {
      const byFiltration = Map.groupBy(r[GCOL.classes], ([f]) => f);
      const classes = [...byFiltration]
        .map(([f, xs]) => `<b>${f}:</b> ${xs.map(([, x]) => esc(classText(x))).join(", ")}`)
        .join("; ");
      return `<tr><th scope="row">${r[GCOL.stem]}</th><td>${classes}</td><td>2<sup>${r[GCOL.log2_order]}</sup></td></tr>`;
    })
    .join("") +
  "</tbody></table></div></details>\n";
const following =
  `<h2 id="differentials">The differentials on all classes</h2><p class="computed-line">${COMPUTED_BADGE} Computed by us from the printed Tables 12 and 13.</p>` +
  "<p>We have computed all products in Ext over ℝ in this range. The maps of the degree of d₂ that satisfy the Leibniz rule and commute with ρ form a space of dimension " +
  `${ADAMS.derivations_2}, those for d₃ one of dimension ${ADAMS.derivations_3}. The printed values single out one map in each. Every row of the two tables agrees with it, also those that the others imply. ` +
  "There are no longer differentials to coweight 12 " +
  `(${read("Theorem 8.13")}), so the page after d₃ is the last one.</p>` +
  "<p>The tables list the generators over 𝔽₂[ρ] of the E₂ and the E₃ page in the stems to 30 on which the differential is not zero. For a multiple, d(ρx) = ρ d(x). We went to stem + filtration 39 and filtration 16; the multiples by h₁ go on beyond. " +
  'The names are those of <a href="/ext/motivic-r/classes/#names">our list of classes</a>, so each holds up to multiples of ρ; the values of d₃ hold up to the targets of d₂.</p>\n' +
  differentialTable(2) +
  differentialTable(3) +
  '<h2 id="groups">Which groups follow</h2><p><strong>The step from the last page to the groups is our own argument.</strong> Claude has read it twice with the task to refute it; nobody has refereed it. The last page gives the order of each group. For its structure we use 2 = h + ρη, ' +
  `where h is detected by h₀. We read Table 14 as the complete list of hidden extensions by ρ, as the paper states, and use single rows of Tables 15 and 16. This bounds the subgroups 2ⁿM and M[2ⁿ] of each group M. In ${ADAMS.rows.length - undecided.length} of ${ADAMS.rows.length} places one group is left, in ${undecided.length} two. ` +
  `The numbered proofs are in ${REPO ? `<a href="${REPO}/blob/${B.version.commit}/proofs/ext-r-groups.md">a note</a>` : "the note <code>proofs/ext-r-groups.md</code>"}.</p>` +
  "<p>As a test we compared the result with the 95 groups in coweights 4 to 11 that the atlas has in another way, from the C₂-equivariant stems. None is excluded, and 92 are the only group left. These groups do not test every rule. A second test uses none of the rules: multiplication by ρ ties the groups over ℝ to those over ℂ in a long exact sequence, and all our groups fit it. " +
  `The ${tables.r_stems_adams_8_11.cells.length} groups in coweights 8 to 11 from stem 14 on have no other source: they entered the atlas from here, as <a href="${itemUrl("r_stems_adams_8_11")}">an item of its own</a>.</p>` +
  `<p>With Ext computed further, to stem + filtration 65, the same rules give one group in each place of these coweights to the stem 30, listed in <a href="/data/ext/motivic-r-adams-long-2.json" download>motivic-r-adams-long-2.json</a>. The ${tables.r_stems_adams_further.cells.length} of them up to weight 18, where the atlas's window ends, are <a href="${itemUrl("r_stems_adams_further")}">an item of its own</a>.</p>` +
  "<p>The groups are completed at 2. Each leads to its place in the atlas, whose value counts where two groups are left here; an empty place was not computed.</p>" +
  groupsTable +
  '<h3 id="last-page">The last page</h3><p>For each stem a basis over 𝔽₂. Where a name says “or”, two classes over ℂ have the same degree.</p>\n' +
  COWEIGHTS.map(lastPage).join("");
const title = "Over ℝ: differentials and hidden extensions of the Adams spectral sequence";
const description =
  "The printed tables of Belmont and Isaksen for the ℝ-motivic sphere at the prime 2: Bockstein and Adams differentials, hidden extensions, and the groups.";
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
    `spectral sequence from there to the <a href="${atlasCanon("motivic_stable")}">motivic stable stems</a>. Here are the tables that Belmont and Isaksen print for both, then <a href="#differentials">what follows for all classes</a> and <a href="#groups">for the groups</a>.</p>\n` +
    `<p>The coweight is the stem minus the weight, and ρ, in stem −1 and weight −1, has coweight 0. <a href="/ext/motivic-r/classes/">Ext over ℝ</a>, computed by us, has its own page with charts. The paper shows the E<sub>∞</sub> page only in charts, which the atlas does not read off; ` +
    `<a href="#last-page">ours</a> is computed from the tables. The groups the atlas knows are in <a href="${atlasCanon("motivic_stable")}">the atlas of the motivic stable stems</a>.</p>\n` +
    `<p>We typed the tables from arXiv version 1 of ${read("Tables 4, 5, 7, 8 and 12 to 17")}, and compared them with the pages. A test checks that every class and every target has the degree its row asks for. ` +
    `It found <a href="${idUrl("belmont_isaksen_table_7_tau_power")}">one misprint</a>, corrected here. The mathematics is theirs; none of it is proved in Lean.</p>\n` +
    `<p>Tables 4, 5, 7 and 8 we also checked by a computation of our own, a minimal resolution over the ℝ-motivic Steenrod algebra to stem + filtration ${COMPUTED.stem_plus_filtration_of_the_target_to}: every printed differential occurs in its degree with its length, ` +
    'and every printed hidden extension is divisible by exactly the printed power of ρ. The comparison is by degrees, not by names, and it does not test the statements that there are no others. The Adams differentials we do not find without the printed values; <a href="#differentials">below</a> we check these against each other. ' +
    'The differentials that the program finds, by degree: <a href="/data/ext/motivic-r-2.json" download>motivic-r-2.json</a>.</p>\n' +
    `<h2 id="bockstein">From ℂ to ℝ: the ρ-Bockstein spectral sequence</h2><p>It starts with Ext over ℂ and a polynomial variable ρ. The paper leaves out the factor ρ<sup>r</sup> of a differential d<sub>r</sub>; here it is written.</p>\n` +
    part("rho_bockstein").map(table).join("") +
    '<h2 id="adams">The Adams spectral sequence over ℝ</h2>\n' +
    part("adams").map(table).join("") +
    following +
    '<p>Download: the printed tables, <a href="/data/ext/motivic-r-belmont-isaksen.json" download>motivic-r-belmont-isaksen.json</a>; our differentials, last page and groups, <a href="/data/ext/motivic-r-adams-2.json" download>motivic-r-adams-2.json</a>.</p>',
});
