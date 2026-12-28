// /ext/c2/: Ext over the C₂-equivariant Steenrod algebra: Ext over ℝ and the part of the negative cone, computed by scripts/tables/ext_c2.py; then the Adams spectral sequence and the groups, by ext_c2_groups.py (SPEC §13.58).
import { classText, extChart, groupText, twoExponents, twoLength } from "../../lib/ext.mjs";
import { cellValues, supNum } from "../../lib/groups.mjs";
import { esc, tex } from "../../lib/md.mjs";
import { COMPUTED_BADGE } from "../badges.mjs";
import { atlases, B, refs, tables } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { BASE_LOC, atlasCanon } from "../group-index.mjs";
import { C2_ADAMS as ADAMS, C2_CONE as T, C2_PRINTED as PRINTED, powerOf2, stemGroup, stemLength } from "../ext.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { cellUrl, idUrl, itemUrl } from "../links.mjs";
import { arxiv, cite, computedLine, crumbs, SUB, zenodo } from "./ext.mjs";

const PATH = "/ext/c2/";
const TABLES_PATH = "/ext/c2/tables/";
const REF = PRINTED.ref;
if (!refs[REF]) throw new Error(`ext: no reference ${REF}`);
const read = (locator) => cite(REF, locator);
const m = (src) => tex(src, false, PATH);
const minus = (n) => String(n).replace("-", "−");
/** The charts show the filtrations below this one; higher there is little but the tower of h₁. */
const CUT = 16;
/** The classes over stem 0 that are written out; the tower goes on. */
const TOWER = 4;

// ---------- the classes of the negative cone ----------
const at = Object.fromEntries(T.columns.map((c, i) => [c, i]));
const power = (letter, k) => (k ? letter + (k > 1 ? supNum(k) : "") : "");
/** "g/t^3 h0^3 h3" -> "γ/τ³·h₀³h₃", "Q(h1^4)" -> "Q·h₁⁴"; divided by ρʲ: "γ/(ρ²τ³)·h₀³h₃", "Q/ρ²·h₁⁴" */
function coneText(name, j = 0) {
  const [, q] = /^Q\((.*)\)$/.exec(name) ?? [];
  if (q !== undefined) return `Q${j ? `/${power("ρ", j)}` : ""}·${classText(q)}`;
  const [, k, x] = /^g\/t(?:\^(\d+))? ?(.*)$/.exec(name) ?? [];
  if (x === undefined) throw new Error(`ext: the name ${name}`);
  const tau = power("τ", +(k ?? 1));
  return `γ/${j ? `(${power("ρ", j)}${tau})` : tau}${x && x !== "1" ? `·${classText(x)}` : ""}`;
}
/** A class of both parts, as ext_c2_groups.py writes it: "g/t^3 h0 h3^2 /r^4 + rho^2 h1^6 d0"; "(A or B) /r" has two possible names. */
const termText = (term) => {
  const [, name, divided, k] = /^(.*?)( \/r(?:\^(\d+))?)?$/.exec(term);
  if (!/g\/t|Q\(/.test(name)) return classText(term);
  const names = /^\((.*)\)$/.exec(name)?.[1].split(" or ") ?? [name];
  return names.map((x) => coneText(x, divided ? +(k ?? 1) : 0)).join(" or ");
};
const anyText = (s) => s.split(" + ").map(termText).join(" + ");
const either = (names) => [...new Set(names.map(coneText))].join(" or ");
const all = T.rows.map((r) => {
  const [coweight, stem, f, number] = ["coweight", "stem", "f", "number"].map((k) => r[at[k]]);
  return {
    coweight,
    stem,
    f,
    w: stem - coweight,
    number,
    length: r[at.length],
    name: either(r[at.names]),
    target: either(r[at.target]),
    products: [r[at.h0], r[at.h1]],
    id: `n${coweight}-${stem}-${f}${number ? `-${number + 1}` : ""}`,
  };
});
const key = (c, stem, f, n) => `${c},${stem},${f},${n}`;
const byPlace = new Map(all.map((c) => [key(c.coweight, c.stem, c.f, c.number), c]));
const several = Map.groupBy(all, (c) => key(c.coweight, c.stem, c.f, ""));
const label = (c) => c.name + (several.get(key(c.coweight, c.stem, c.f, "")).length > 1 ? ` (${c.number + 1})` : "");
const COWEIGHTS = [...new Set(all.map((c) => c.coweight))];

/** The classes x of one coweight in the form that extChart draws; the quotients x/ρʲ are left out. */
function drawn(c) {
  const cs = all.filter((x) => x.coweight === c && x.f < CUT);
  const index = new Map(cs.map((x, i) => [x.id, i]));
  return cs.map((x, i) => ({
    i,
    ...x,
    label: `${label(x)}, ${x.length === null ? "divisible by more powers of ρ than we computed" : x.length > 1 ? `divisible by ${power("ρ", x.length - 1)}` : "not divisible by ρ"}`,
    kill: null,
    open: x.length !== null,
    inf: x.stem === 0,
    tower: x.f === CUT - 1 && x.products[1].length ? 1 : 0,
    h: [
      ...x.products.map((terms) =>
        terms.flatMap(([stem, n, k]) => {
          const j = index.get(byPlace.get(key(c, stem, x.f + 1, n))?.id);
          return j === undefined ? [] : [[j, k]];
        }),
      ),
      [],
    ],
  }));
}
const product = (c, h) =>
  c.products[h]
    .map(([stem, n, k]) => {
      const y = byPlace.get(key(c.coweight, stem, c.f + 1, n));
      return `${esc(y ? label(y) : `(${stem}, ${c.f + 1}, ${stem - c.coweight})`)}${k ? ` <small>from x/${power("ρ", k)}</small>` : ""}`;
    })
    .join("; ") || "0";
const list = (c) =>
  '<div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Class x</th><th scope="col">Stem, filtration, weight</th>' +
  '<th scope="col">Divided by ρ</th><th scope="col">What ends it</th><th scope="col">times h₀</th><th scope="col">times h₁</th></tr></thead><tbody>' +
  all
    .filter((x) => x.coweight === c)
    .map((x) => {
      const r = x.length;
      const parts =
        r === null
          ? "x/ρ, x/ρ², … (end not computed)"
          : r === 1
            ? "—"
            : r === 2
              ? "x/ρ"
              : r === 3
                ? "x/ρ, x/ρ²"
                : `x/ρ, …, x/${power("ρ", r - 1)}`;
      return (
        `<tr id="${x.id}"><th scope="row">${esc(label(x))}</th><td>(${x.stem}, ${x.f}, ${minus(x.w)})</td><td>${parts}</td>` +
        `<td>${r === null ? "" : `d<sub>${r}</sub>(x/${power("ρ", r)}) = ${esc(x.target)}`}</td><td>${product(x, 0)}</td><td>${product(x, 1)}</td></tr>`
      );
    })
    .join("") +
  "</tbody></table></div>";

// ---------- the number of classes, beside the groups of the atlas ----------
const A = atlases.c2_stable;
if (!A) throw new Error("ext: no atlas c2_stable");
const counted = new Map(T.counts.map(([c, s, r, n]) => [`${s},${c}`, [r, n]]));
const COUNT_COWEIGHTS = [...new Set(T.counts.map(([c]) => c))];
const LAST = Math.max(...T.counts.map(([, s]) => s));
/** The length of the 2-primary part of a group in plain text, the classical stems π^s_k written out; null if it is infinite or not such a sum. */
function groupLength(plain) {
  let n = 0;
  for (const part of plain.split(" + ")) {
    const [, k] = /^pi\^s_(\d+)$/.exec(part.trim()) ?? [];
    const e = k === undefined ? twoLength(part) : stemLength(+k);
    if (e === null) return null;
    n += e;
  }
  return n;
}
const lengths = new Map();
/** The item with the groups that entered the atlas from this page. */
const ENTERED = "c2_stems_adams";
/** The item with the groups that need elements on the cells of projective spaces as well. */
const ON_CELLS = "c2_stems_on_cells";
/** What the values rest on: Araki and Iriye, the charts of Guillou and Isaksen alone, our groups over ℝ, the last page below, that page with elements on the cells of projective spaces, or an entry for one group. */
const origins = { iriye: 0, charts: 0, real: 0, adams: 0, cells: 0, single: 0 };
for (const cell of A.pages.flatMap((p) => p.cells)) {
  const { s, w } = cell.source;
  const bound = counted.get(`${s},${s - w}`);
  if (!bound || bound.includes(null)) continue;
  for (const v of cellValues(cell, ["C2"], BASE_LOC)) {
    if (!["proved", "announced"].includes(v.x.status) || (v.key !== "Z" && v.key !== "completion:2")) continue;
    const n = groupLength(v.x.plain);
    if (n === null) continue;
    if (n > bound[0] + bound[1])
      throw new Error(`ext: the C₂-equivariant group in (${s}, ${w}) is larger than Ext allows`);
    lengths.set(`${s},${s - w}`, n);
    // a lower bound from elsewhere (status open_unknown) is not where the value comes from
    const from = cell.cands
      .filter((x) => x.status !== "open_unknown" && (x.localization?.kind ?? "completion") === "completion")
      .map((x) => x.root ?? x.origin_id);
    if (from.some((id) => id.includes("iriye"))) origins.iriye += 1;
    else if (from.some((id) => id.startsWith("r_stems_") || id === "c2_stems_adams_8_11")) origins.real += 1;
    else if (from.every((id) => id === ENTERED)) origins.adams += 1;
    else if (from.every((id) => id === ON_CELLS)) origins.cells += 1;
    else if (from.every((id) => id === "gi_c2_stable_stems")) origins.charts += 1;
    else if (from.every((id) => id.startsWith("c2_stable_pi_"))) origins.single += 1;
    else throw new Error(`ext: where does the C₂-equivariant group in (${s}, ${w}) come from: ${from.join(", ")}?`);
    break;
  }
}
const compared = lengths.size;
const equal = [...lengths].filter(([k, n]) => n === counted.get(k)[0] + counted.get(k)[1]).length;
if (compared < 200) throw new Error(`ext: only ${compared} C₂-equivariant groups to compare`);
const count = (s, c) => {
  const [r, n] = counted.get(`${s},${c}`);
  const text = `${r ?? "∞"} + ${n ?? "∞"}`;
  const known = lengths.get(`${s},${c}`);
  if (known === undefined) return `<td>${text}</td>`;
  const url = cellUrl("c2_stable", null, {}, { s, w: s - c });
  return `<td><a href="${url}">${known === r + n ? `<b>${text}</b>` : text}</a></td>`;
};
const countTable = (cs) =>
  '<div class="tablewrap"><table><thead><tr><th scope="col">Stem</th>' +
  cs.map((c) => `<th scope="col"><abbr title="coweight ${minus(c)}">${minus(c)}</abbr></th>`).join("") +
  "</tr></thead><tbody>" +
  Array.from(
    { length: LAST + 1 },
    (_, s) => `<tr><th scope="row">${s}</th>${cs.map((c) => count(s, c)).join("")}</tr>`,
  ).join("") +
  "</tbody></table></div>\n";

// ---------- the Adams spectral sequence and the groups ----------
const DCOL = Object.fromEntries(ADAMS.differential_columns.map((c, i) => [c, i]));
const GCOL = Object.fromEntries(ADAMS.columns.map((c, i) => [c, i]));
const field = (r, name) => r[GCOL[name]];
const ADAMS_COWEIGHTS = [...new Set(ADAMS.rows.map((r) => field(r, "coweight")))];
const GROUP_COWEIGHTS = ADAMS_COWEIGHTS.filter((c) => c < 8);
const rowOf = new Map(ADAMS.rows.map((r) => [`${field(r, "stem")},${field(r, "coweight")}`, r]));
/** The exponents of the finite 2-primary summands of a group in plain text, largest first, the classical stems π^s_k written out; null if it is no such sum. */
function exponents(plain) {
  const out = [];
  for (const part of plain.split(" + ").map((x) => x.trim())) {
    if (["0", "Z", "Z_2"].includes(part)) continue;
    const [, stem] = /^pi\^s_(\d+)$/.exec(part) ?? [];
    if (stem !== undefined) {
      const g = exponents(stemGroup(+stem) ?? "?");
      if (!g) return null;
      out.push(...g);
      continue;
    }
    const some = twoExponents(part);
    if (!some) return null;
    out.push(...some);
  }
  return out.sort((a, b) => b - a);
}
/** The groups of the atlas against those that are left: the build fails if one is excluded. */
const inAtlas = new Set();
const tested = { forced: 0, among: 0 };
for (const cell of A.pages.flatMap((p) => p.cells)) {
  const { s, w } = cell.source;
  const at_ = `${s},${s - w}`;
  const r = rowOf.get(at_);
  if (!r) continue;
  for (const v of cellValues(cell, ["C2"], BASE_LOC)) {
    if (!["proved", "announced"].includes(v.x.status) || (v.key !== "Z" && v.key !== "completion:2")) continue;
    inAtlas.add(at_);
    const known = exponents(v.x.plain);
    const possible = field(r, "possible");
    if (!known || !possible) continue;
    if (!possible.some((g) => g.join() === known.join()))
      throw new Error(`ext: the last page over C₂ excludes the group of the atlas in (${s}, ${w})`);
    if (cell.cands.some((x) => [ENTERED, ON_CELLS].includes(x.root ?? x.origin_id))) continue;
    tested[possible.length === 1 ? "forced" : "among"] += 1;
    break;
  }
}
if (tested.forced < 100) throw new Error(`ext: only ${tested.forced} groups over C₂ to compare with the last page`);
const SHOWN = 3;
const groupCell = (s, c) => {
  const r = rowOf.get(`${s},${c}`);
  if (!r) return "<td></td>";
  const free = field(r, "rank") ? "ℤ₂" : "";
  const sum = (g) => (free ? (g.length ? `${free} ⊕ ${groupText(g)}` : free) : groupText(g));
  const possible = field(r, "possible");
  const text =
    possible.length > SHOWN
      ? `${possible.length} groups of order 2${supNum(field(r, "log2_order"))}`
      : possible.map(sum).join(" or ");
  return inAtlas.has(`${s},${c}`)
    ? `<td><a href="${cellUrl("c2_stable", null, {}, { s, w: s - c })}">${text}</a></td>`
    : `<td>${text}</td>`;
};
const GROUP_STEMS = [...new Set(ADAMS.rows.map((r) => field(r, "stem")))].sort((a, b) => a - b);
const groupTable = (cs) =>
  '<div class="tablewrap"><table><thead><tr><th scope="col">Stem</th>' +
  cs.map((c) => `<th scope="col">Coweight ${minus(c)}</th>`).join("") +
  "</tr></thead><tbody>" +
  GROUP_STEMS.map((s) => `<tr><th scope="row">${s}</th>${cs.map((c) => groupCell(s, c)).join("")}</tr>`).join("") +
  "</tbody></table></div>\n";
const forced = ADAMS.rows.filter((r) => field(r, "possible")?.length === 1).length;
const judged = ADAMS.rows.filter((r) => field(r, "possible")).length;
const degree = (c, s, f) => `(${s}, ${f}, ${minus(s - c)})`;
const differentialTable = (c) => {
  const rows = ADAMS.differentials.filter((r) => r[DCOL.coweight] === c);
  if (!rows.length) return "";
  return (
    `<details><summary>Coweight ${minus(c)}: ${rows.length} differential${rows.length > 1 ? "s" : ""}</summary><div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem, filtration, weight</th><th scope="col">Class</th><th scope="col">Page</th><th scope="col">Differential</th></tr></thead><tbody>` +
    rows
      .map(
        (r) =>
          `<tr><td>${degree(c, r[DCOL.stem], r[DCOL.f])}</td><th scope="row">${esc(anyText(r[DCOL.class]))}</th><td>${r[DCOL.page]}</td><td>${esc(anyText(r[DCOL.value]))}</td></tr>`,
      )
      .join("") +
    "</tbody></table></div></details>\n"
  );
};
const lastPage = (c) =>
  `<details><summary>The last page in coweight ${minus(c)}</summary><div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem</th><th scope="col">Classes, by filtration</th><th scope="col">Order</th></tr></thead><tbody>` +
  ADAMS.rows
    .filter((r) => field(r, "coweight") === c && field(r, "classes").length)
    .map((r) => {
      const classes = [...Map.groupBy(field(r, "classes"), ([f]) => f)]
        .map(([f, xs]) => `<b>${f}:</b> ${xs.map(([, x]) => esc(anyText(x))).join(", ")}`)
        .join("; ");
      return `<tr><th scope="row">${field(r, "stem")}</th><td>${classes}</td><td>2<sup>${field(r, "log2_order")}</sup></td></tr>`;
    })
    .join("") +
  "</tbody></table></div></details>\n";
const open = ADAMS.decided
  .map(
    ([page_, c, s, f, x, y]) =>
      `<li>d<sub>${page_}</sub> of ${esc(anyText(x))} in ${degree(c, s, f)} has no term ${esc(anyText(y))}</li>`,
  )
  .join("");
const note = REPO
  ? `<a href="${REPO}/blob/${B.version.commit}/research/ext-c2-groups.md">a note</a>`
  : "the note <code>research/ext-c2-groups.md</code>";
const adamsPart =
  `<h2 id="adams">The Adams spectral sequence</h2><p class="computed-line">${COMPUTED_BADGE} Computed by us in coweights −1 to 8 and stems 1 to 25, with values and theorems from two papers. Nobody has refereed it.</p>` +
  "<p>A differential d<sub>r</sub> is one linear map on both parts together. It commutes with ρ, with the map to the classical spectral sequence and with the transfer back from it, and it satisfies the Leibniz rule for products with Ext over ℝ, where " +
  `<a href="/ext/motivic-r/#differentials">all differentials</a> are known. These conditions leave few choices. Two values go in that follow from rows of Table 11.3, d₂ of Q·Ph₁⁴ and Q·P²h₁⁴. ${ADAMS.decided.length} more choices are settled because Guillou and Isaksen say which differentials there are ` +
  `(${read("Theorems 11.7, 11.10 and 11.14, pp. 46–51")}). All other rows of Tables 11.3 and 11.4 in stems up to 28 then come out as printed. There is no differential after d₃.</p>` +
  `<details><summary>The ${ADAMS.decided.length} choices that these theorems settle</summary><ul>${open}</ul></details>\n` +
  '<h3 id="differentials">The differentials that are not zero</h3><p>For each coweight a basis of the classes that support one, multiples and quotients by ρ included. A class of Ext over ℝ has its name from <a href="/ext/motivic-r/classes/#names">our list there</a>. The values of d₃ hold up to the targets of d₂.</p>\n' +
  ADAMS_COWEIGHTS.map(differentialTable).join("") +
  '<h3 id="last-page">What stays</h3><p>For each stem a basis over 𝔽₂ of the last page. In coweight 0 the endless tower is left out; it is the ℤ₂ in the group.</p>\n' +
  ADAMS_COWEIGHTS.map(lastPage).join("") +
  '<h2 id="groups">Which groups follow</h2><p><strong>The step from the last page to the groups is our own argument, which nobody has refereed.</strong> The last page gives the order. For the structure we use 2 = h − ρη and the hidden extensions by ρ, h and η, which Guillou and Isaksen list completely in this range (Tables 12.1, 13.1 and 13.2 of <a href="/ext/c2/tables/#table-12.1">the printed tables</a>). ' +
  `They bound the subgroups 2ⁿM and M[2ⁿ] of each group M. For some places we also use elements on the cells of stunted projective spectra (section 8 of the note). In ${forced} of ${judged} places one group is left. The numbered proofs are in ${note}.</p>` +
  `<p>We compared the result with the groups that the atlas has from other sources: ${tested.forced} are the only group left, ${tested.among} are among several, and none is excluded; the build fails if one is. In stems 12 and higher most of them come from the charts of the same paper, so they do not test its tables. ` +
  `The ${tables[ENTERED].cells.length} groups that the atlas did not have entered it from here, as <a href="${itemUrl(ENTERED)}">an item of its own</a>; ${tables[ON_CELLS].cells.length} more needed the elements on the cells and are <a href="${itemUrl(ON_CELLS)}">a second item</a>. In coweight 8 the lists of hidden extensions end, and we have only the order.</p>` +
  "<p>The groups are completed at 2. A link leads to the place in the atlas; its value counts where several groups are left here. In coweight 0 the splitting is shown only for stems 6 to 17.</p>" +
  groupTable(GROUP_COWEIGHTS.filter((c) => c < 4)) +
  groupTable(GROUP_COWEIGHTS.filter((c) => c >= 4));

// ---------- the printed tables ----------
/** The rows with a misprint, by table: the row, the item, the target as it should be. */
const MISPRINTS = {
  11.3: ["(30, 15, 8)", "guillou_isaksen_table_11_3_p_h1", "\\rho h_1^{13} e_0 + \\frac{Q}{\\rho} P h_1^{11} c_0"],
  12.1: ["(15, 3, 3)", "guillou_isaksen_table_12_1_c_0", "\\frac{Q}{\\rho^2} h_1^3 c_0"],
};
/** What an extension multiplies with. */
const FACTOR = { 10.1: "h₀", 10.2: "h₁", 12.1: "ρ", 13.1: "h", 13.2: "η" };
const FOUND = {
  9.1: "Our computation has each of these differentials, with this length and this target.",
  10.1: "Here h₀ times the class is not zero, though the names do not show it. In the first four rows k ≥ 0 is any number. Our computation has each extension that lies in its range.",
  10.2: "Here h₁ times the class is not zero, though the names do not show it. Our computation has all of them.",
  11.3: 'The theorem says that no other generator of the part of the negative cone supports a d₂ in stems below 31 and coweights −1 to 8. Rows in stems up to 28 come out of <a href="/ext/c2/#adams">our computation</a>, but two of them are its input.',
  11.4: 'All rows in stems up to 28 come out of <a href="/ext/c2/#adams">our computation</a>.',
  12.1: "On the last page ρ times the class is zero, but ρ times an element that it detects is not. The theorem says that these are all in stems below 26 and coweights −1 to 7; we use the list as complete. In the family k ≥ 0 is any number.",
  13.1: "The same for the element h = 2 + ρη, which h₀ detects. All in stems below 26 and coweights −1 to 7.",
  13.2: "The same for η. All with a source in stems below 25 and coweights −1 to 7.",
};
const printed = (t) => {
  const col = Object.fromEntries(t.columns.map((c, i) => [c, i]));
  const page_ = col.page !== undefined;
  const misprint = MISPRINTS[t.table];
  return (
    `<h3 id="table-${t.table}">${t.title}</h3><p>${read(t.locator)}. ${FOUND[t.table]}` +
    (misprint
      ? ` The row ${misprint[0]} is shown as printed; it has <a href="${idUrl(misprint[1])}">a misprint</a>, and the target should be ${m(misprint[2])}.`
      : "") +
    '</p><div class="tablewrap"><table class="ext-stems"><thead><tr><th scope="col">Stem, filtration, coweight</th><th scope="col">Class</th>' +
    `${page_ ? '<th scope="col">Page</th>' : ""}<th scope="col">${t.kind === "extension" ? `Times ${FACTOR[t.table]}` : "Differential"}</th></tr></thead><tbody>` +
    t.rows
      .map((r, i) => {
        const [place, x, y] = t.families?.[i] ?? [`(${r.slice(0, 3).join(", ")})`, r[col.source], r[col.target]];
        return `<tr><td>${place.replaceAll("-", "−")}</td><th scope="row">${m(x)}</th>${page_ ? `<td>${r[col.page]}</td>` : ""}<td>${m(y)}</td></tr>`;
      })
      .join("") +
    "</tbody></table></div>\n"
  );
};

const [low, high] = [COWEIGHTS[0], COWEIGHTS.at(-1)];
const endless = all.filter((c) => c.length === null);
const title = "C₂-equivariant Ext at the prime 2: the negative cone";
const description = `C₂-equivariant Ext at 2: Ext over ℝ plus the part of the negative cone, with charts to stem ${T.stems_to}, the Adams differentials, the last page and the groups.`;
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
      ["Over C₂", null],
    ],
  }),
  body:
    `${crumbs("C₂-equivariant Ext")}\n<h1>C₂-equivariant Ext and the negative cone</h1>\n` +
    '<p class="lede">The E₂ page of the Adams spectral sequence of the C₂-equivariant sphere at the prime 2 has two parts. One is <a href="/ext/motivic-r/classes/">Ext over ℝ</a>, which has its own page. ' +
    `The other comes from the negative cone and is here, one chart for each coweight (stem minus weight). Together they lead to the <a href="${atlasCanon("c2_stable")}">C₂-equivariant stable stems</a>, completed at 2.</p>\n` +
    computedLine(
      `<code>scripts/tables/ext_c2.py</code> takes the minimal resolution over the ℝ-motivic Steenrod algebra behind our table over ℝ, and computes with coefficients in the negative cone. The range: stems 0 to ${T.stems_to}, coweights ${minus(T.coweights[0])} to ${T.coweights[1]}, ` +
        `stem + filtration at most ${T.stem_plus_filtration_to}. Coweight ${T.coweights[1]} has no class in this range. Outside it we claim nothing.`,
    ) +
    '<h2 id="parts">The two parts</h2><p>The C₂-equivariant cohomology of a point is 𝔽₂[τ, ρ], as over ℝ, plus the negative cone NC. This has one class γ/(ρʲτᵏ) for each j ≥ 0 and k ≥ 1, in stem j and coweight −1 − k. ' +
    "Multiplication by ρ or τ lowers j or k, and gives 0 when that is no longer possible.</p>" +
    `<p><strong>Ext over C₂ is the direct sum of Ext over ℝ and Ext<sub>NC</sub>, and no connecting map is needed.</strong> The sum is one of modules over Ext over ℝ, not only of vector spaces, and even one of algebras, where the product of two classes of Ext<sub>NC</sub> is 0 ` +
    `(${arxiv("1708.09568", "Guillou–Hill–Isaksen–Ravenel", "Proposition 2.2, pp. 7–8 of version 2")}; ${read("§4, p. 12")}). The reason is that the cohomology of a point splits already as a module over the Steenrod algebra. ` +
    "That follows from the degrees. An operation of positive degree lowers the coweight, which is at least 0 on the first part and at most −2 on the second, so it cannot lead from the second part to the first. It also lowers the stem, which is ≤ 0 on the first part and ≥ 0 on the second, so it cannot lead from the first to the second. (This argument is ours; the papers take the splitting as known.)</p>" +
    `<p>The Adams spectral sequence does not split. Some differentials and extensions lead from one part to the other (${read("§8, p. 30")}); it is <a href="#adams">below</a>.</p>\n` +
    '<h2 id="reading">How to read the charts</h2><p>Every class of Ext<sub>NC</sub> is killed by a power of ρ. A circle is a class x with ρx = 0. To its right in the same row, where the chart leaves them out, lie the classes x/ρ, x/ρ², … as far as they exist: ρ has stem −1, so x/ρʲ is j stems further on. ' +
    "The list says how many there are. If x/ρʳ does not exist, that is because of a differential d<sub>r</sub>(x/ρʳ) in the ρ-Bockstein spectral sequence, and the list gives its value. An open circle: we have found this end. " +
    `A filled one (${endless.length} classes in all): the end lies beyond the computation.</p>` +
    '<p class="legend">Across: the stem. Up: the Adams filtration. Lines: multiplication by h₀ (upright) and h₁ (one stem on, one up); a dashed line leads from x to y when h(x/ρᵏ) = y for some k > 0, a hidden extension for most of these. ' +
    `The charts stop at filtration ${CUT - 1}, the lists do not. Point at a circle for its name; it leads to its class in the list.</p>\n` +
    `<p id="stem-0">In the even negative coweights there is a tower of h₀ over stem 0, without end; the lists give its first ${TOWER} classes. Multiplication by 2 is detected by h₀ + ρh₁, not by h₀.</p>\n` +
    `<h2 id="names">The names</h2><p>As in ${read("§§4–5")}: γ/τᵏ·x for a class x over ℂ, and Q·y for a class y over ℂ that a power of τ kills; Q·y lies one stem above y and one filtration below. The names of x and y are those of ${zenodo(6987157, "Isaksen–Wang–Xu")}. ` +
    "So a name says where the class starts in the ρ-Bockstein spectral sequence, and holds only up to classes that are divisible by a higher power of ρ. Where two names are possible, both are given.</p>\n" +
    `<h2 id="counts">How many classes there are</h2><p>For each stem and coweight the number of classes in Ext over ℝ + the number in Ext<sub>NC</sub>, all multiples and quotients by ρ included. With n classes the group, completed at 2, has at most 2ⁿ elements, since the Adams spectral sequence converges ` +
    '(<a href="https://doi.org/10.1016/S0040-9383(99)00065-8">Hu–Kriz, Topology 40 (2001)</a>, Corollary 6.47, p. 386). ' +
    `The build compares this with every finite group that <a href="${atlasCanon("c2_stable")}">the atlas</a> has in this range, ${compared} of them, and fails if one is too large. In ${equal} the order is exactly 2ⁿ (in bold); in the others there must be differentials. ` +
    `For example stem 15 in coweight 1 has ${counted.get("15,1").join(" + ")} classes and a group of order ${powerOf2(lengths.get("15,1"))}. A sign ∞ stands for a tower without end.</p>\n` +
    `<p>The comparison is not independent in every place. In ${origins.iriye} of the ${compared} the atlas has a value of Araki and Iriye, found by other methods. In ${origins.charts} the group rests only on the charts of the same paper (${read("Figure 14.5")}). ` +
    `In ${origins.real} it comes from the groups over ℝ that we found ourselves with Ext over ℝ, ${origins.adams} are read off the last page <a href="#groups">below</a>, ${origins.cells} follow from it with elements on the cells of projective spaces, and ${origins.single} are entries of their own.</p>\n` +
    `<h3 id="counts-negative">Coweights ${minus(COUNT_COWEIGHTS[0])} to 1</h3>${countTable(COUNT_COWEIGHTS.filter((c) => c < 2))}` +
    `<h3 id="counts-positive">Coweights 2 to ${COUNT_COWEIGHTS.at(-1)}</h3>${countTable(COUNT_COWEIGHTS.filter((c) => c >= 2))}` +
    `<h2 id="chart">Charts</h2><p>${COWEIGHTS.map((c) => `<a href="#coweight-${c}">Coweight ${minus(c)}</a>`).join(", ")}.</p>\n` +
    COWEIGHTS.map(
      (c) =>
        `<h3 id="coweight-${c}">Coweight ${minus(c)}</h3>${extChart(drawn(c), 0, T.stems_to)}<details><summary>The classes of coweight ${minus(c)}</summary>${list(c)}</details>`,
    ).join("\n") +
    `\n${adamsPart}<h2 id="printed">The printed tables</h2><p>The tables of Guillou and Isaksen that we compared with, typed from their paper, are on <a href="${TABLES_PATH}">a page of their own</a>:</p>` +
    // the anchors of the tables stay here, for links from outside
    `<ul>${PRINTED.tables.map((t) => `<li id="table-${t.table}"><a href="${TABLES_PATH}#table-${t.table}">${t.title}</a> <span class="legend">${esc(t.locator)}</span></li>`).join("")}</ul>\n` +
    `<h2 id="decided">Two points the paper leaves open</h2><p>Both are about Ext<sub>NC</sub>, and our computation decides them. No person has reviewed the program; a second one gives the same ranks (<a href="#checks">below</a>).</p><ul>` +
    `<li>Does d₉ of ${m("\\frac{\\gamma}{\\rho^9\\tau} h_2 c_1")} hit ${m("\\frac{\\gamma}{\\tau^7} h_0^3 h_4^2")} in stem 30, coweight 6 (${read("§9, p. 31")})? No: ` +
    `${m("\\frac{\\gamma}{\\rho^9\\tau} h_2 c_1")} survives, and ${m("\\frac{\\gamma}{\\rho^{10}\\tau} h_2 c_1")} supports a <a href="#n7-22-4">d₁₀</a>. The other class <a href="#n6-30-5">survives</a> too.</li>` +
    `<li>Are there hidden h₁-extensions from stem 29, filtration 4, in coweights −2 and 6 (${read("Theorem 10.8, p. 40")})? Yes, in both, for the class that ρ⁸ kills (in coweight −2 the degree has a second class): ${m("h_1\\cdot\\frac{\\gamma}{\\rho^7\\tau^{10}} h_2 c_1 = \\frac{\\gamma}{\\tau^{15}} h_0^3 h_4^2")} and ` +
    `${m("h_1\\cdot\\frac{\\gamma}{\\rho^7\\tau^2} h_2 c_1 = \\frac{\\gamma}{\\tau^7} h_0^3 h_4^2")}.</li></ul>\n` +
    '<h2 id="checks">Checks</h2><ul><li>A second program, written separately by another instance of Claude without code of the first, gives the same dimensions and the same ranks of ρ, h₀ and h₁ in the whole range. It finds the operations over ℝ from the classical ones, on Borel cohomology. It is not in our repository.</li><li>All rows of the printed Tables 9.1, 10.1 and 10.2 in our range agree with the computation, and the differentials of Tables 11.3 and 11.4 in stems up to 28 with the result of ours, but for the one misprint.</li>' +
    "<li>The number of classes on the first page of the ρ-Bockstein spectral sequence agrees with what our table over ℂ predicts, in every degree that we compared.</li>" +
    "<li>In coweights below −1 the part of the negative cone must be a shifted copy of the ρ-torsion over ℝ; we compared the two in a smaller range.</li>" +
    "<li>By the cofibre of ρ, the last page and Table 12.1 give the orders of the classical stems. They are right in coweights 2 to 7 and stems up to 24.</li>" +
    "<li>No group of the atlas is larger than the number of classes allows, as above.</li></ul><p>None of this is proved in Lean.</p>\n" +
    '<p>Download: our table, <a href="/data/ext/c2-2.json" download>c2-2.json</a>; the Adams spectral sequence and the groups, <a href="/data/ext/c2-adams-2.json" download>c2-adams-2.json</a>; the printed ones, <a href="/data/ext/c2-guillou-isaksen.json" download>c2-guillou-isaksen.json</a>.</p>',
});
const tablesTitle = "C₂-equivariant Ext: the printed tables of Guillou and Isaksen";
const tablesDescription =
  "Bockstein and Adams differentials and hidden extensions in the negative cone of C₂-equivariant Ext at 2, typed from Guillou–Isaksen 2024.";
page(TABLES_PATH, {
  sided: true,
  above: SUB(TABLES_PATH),
  title: tablesTitle,
  description: tablesDescription,
  ld: pageGraph({
    path: TABLES_PATH,
    title: tablesTitle,
    description: tablesDescription,
    trail: [
      ["How the groups are computed", "/ext/"],
      ["Over C₂", PATH],
      ["The printed tables", null],
    ],
  }),
  body:
    `${crumbs("C₂-equivariant Ext: the printed tables")}\n<h1>The printed tables of Guillou and Isaksen</h1>\n` +
    `<p class="lede">Guillou and Isaksen worked out the part of the negative cone in coweights −2 to 8 and stems to 30, and in coweights −9 to −2 in stems below 8 (${read("Theorem 10.8, p. 40")}). We typed these tables from arXiv version 1 and compared them with the pages; the mathematics is theirs. ` +
    `The rest of their result is in charts, which we have not read off here. Tables 9.1 to 10.2 are about Ext, the others about the Adams spectral sequence. Our own computation is on <a href="${PATH}">the page about Ext over C₂</a>.</p>\n` +
    PRINTED.tables.map(printed).join("").replaceAll("<h3 ", "<h2 ").replaceAll("</h3>", "</h2>"),
});
