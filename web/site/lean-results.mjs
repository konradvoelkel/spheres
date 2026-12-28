// What is proved in Lean, as results a reader can quote ("π₃(S²) ≅ ℤ") instead of declarations: general theorems first,
// then the single groups that none of them covers; the cells a general theorem covers go into a fold.
import { leanAnchor } from "../lib/lean.mjs";
import { esc, inline, tex } from "../lib/md.mjs";
import { atlases, CELL_OF, cellId, tables } from "./bundle.mjs";
import { leanHref } from "./links.mjs";
import { plural } from "./text.mjs";

const SUBJECTS = [
  ["Spheres", (a) => ["classical_unstable", "classical_stable"].includes(a)],
  ["Groups acting on spheres", (a) => /^(classical_(su|so|sp)|exceptional)$/.test(a)],
  ["C₂-equivariant", (a) => a.startsWith("c2_")],
  ["Motivic, over a perfect field", (a) => a.startsWith("motivic_")],
];
/** The proved general statements in one formula each, in the order shown. The formula says what the Lean statement says,
 *  no more; a statement without a formula here is shown at the end of its subject, by its title. */
export const RESULTS = {
  classical_vanishing: "$\\pi_i(S^n)=0$ for $i<n$",
  classical_degree: "$\\pi_n(S^n)\\cong\\mathbb{Z}$ for $n\\geq1$",
  serre_stem_1: "$\\pi_{n+1}(S^n)\\cong\\mathbb{Z}/2$ for $n\\geq3$",
  serre_stem_2: "$\\pi_{n+2}(S^n)\\cong\\mathbb{Z}/2$ for $n\\geq3$",
  pi_i_s1_vanishing: "$\\pi_i(S^1)=0$ for $i\\geq2$",
  classical_hopf_iso: "$\\pi_i(S^2)\\cong\\pi_i(S^3)$ for $i\\geq3$",
  hopf_splitting_s4_s8: "$\\pi_i(S^n)\\cong\\pi_{i-1}(S^{n-1})\\oplus\\pi_i(S^{2n-1})$ for $n=4,8$",
  freudenthal_iso: "$\\pi_i(S^n)\\to\\pi^s_{i-n}$ is an isomorphism for $i<2n-1$ (Freudenthal)",
  freudenthal_edge: "$\\pi_i(S^n)\\to\\pi^s_{i-n}$ is onto for $i=2n-1$ (Freudenthal)",
  hopf_edge_suspension_iso: "$\\pi_{2n-1}(S^n)\\to\\pi^s_{n-1}$ is an isomorphism for $n=1,3,7$",
  freudenthal_even_sphere_2n_surjective: "$\\pi_{2n}(S^n)\\to\\pi^s_n$ is onto for even $n\\geq2$",
  classical_stable_vanishing: "$\\pi^s_k=0$ for $k<0$",
  serre_rational_stable_q: "$\\pi^s_0\\otimes\\mathbb{Q}\\cong\\mathbb{Q}$",
  su2_is_s3: "$\\pi_i(\\operatorname{SU}(2))\\cong\\pi_i(S^3)$",
  sp1_is_s3: "$\\pi_i(\\operatorname{Sp}(1))\\cong\\pi_i(S^3)$",
  so2_circle: "$\\pi_1(\\operatorname{SO}(2))\\cong\\mathbb{Z}$",
  so2_circle_zero: "$\\pi_i(\\operatorname{SO}(2))=0$ for $i\\geq2$",
  so4_splitting: "$\\pi_i(\\operatorname{SO}(4))\\cong\\pi_i(S^3)\\oplus\\pi_i(S^3)$ for $i\\geq2$",
  so8_splitting: "$\\pi_i(\\operatorname{SO}(8))\\cong\\pi_i(\\operatorname{SO}(7))\\oplus\\pi_i(S^7)$ for $i\\geq2$",
  stab_su_iso: "$\\pi_i(\\operatorname{SU}(n))\\to\\pi_i(\\operatorname{SU})$ is an isomorphism for $i<2n$",
  stab_su_edge: "$\\pi_i(\\operatorname{SU}(n))\\to\\pi_i(\\operatorname{SU})$ is onto for $i=2n$",
  stab_so_iso: "$\\pi_i(\\operatorname{SO}(n))\\to\\pi_i(\\operatorname{SO})$ is an isomorphism for $i<n-1$",
  stab_so_edge: "$\\pi_i(\\operatorname{SO}(n))\\to\\pi_i(\\operatorname{SO})$ is onto for $i=n-1$",
  stab_sp_iso: "$\\pi_i(\\operatorname{Sp}(n))\\to\\pi_i(\\operatorname{Sp})$ is an isomorphism for $i<4n+2$",
  stab_sp_edge: "$\\pi_i(\\operatorname{Sp}(n))\\to\\pi_i(\\operatorname{Sp})$ is onto for $i=4n+2$",
  spin_cover_sp_iso:
    "$\\pi_i(\\operatorname{Sp}(1))\\cong\\pi_i(\\operatorname{SO}(3))$ and " +
    "$\\pi_i(\\operatorname{Sp}(2))\\cong\\pi_i(\\operatorname{SO}(5))$ for $i\\geq2$",
  spin_cover_su_iso: "$\\pi_i(\\operatorname{SU}(4))\\cong\\pi_i(\\operatorname{SO}(6))$ for $i\\geq2$",
  c2_unstable_vanishing: "$\\pi^{C_2}_{a,b}(S^{p,q})=0$ for $a<p$, $a-b<p-q$",
  c2_equivariant_degree: "$\\pi^{C_2}_{p,q}(S^{p,q})\\cong\\mathbb{Z}\\oplus\\mathbb{Z}$ for $p-q\\geq2$, $q\\geq2$",
  c2_sign_suspended_self_maps: "$\\pi^{C_2}_{p,1}(S^{p,1})\\cong\\mathbb{Z}\\oplus\\mathbb{Z}$ for $p\\geq4$",
  c2_trivial_target_sign_row: "$\\pi^{C_2}_{a,1}(S^{p,0})=0$ for $a\\geq2$",
  c2_trivial_target_two_sign_row: "$\\pi^{C_2}_{a,2}(S^{p,0})\\cong\\pi_a(S^p)$ for $a\\geq3$",
  c2_unstable_sign_target_vanishing: "$\\pi^{C_2}_{a,b}(S^{q,q})=0$ for $a-b\\geq1$ and $b=0$ or $a<q$",
  c2_fixed_points_trivial_source: "$\\pi^{C_2}_{a,0}(S^{p,q})\\to\\pi_a(S^{p-q})$ is an isomorphism",
  c2_fixed_points_below_underlying: "$\\pi^{C_2}_{a,b}(S^{p,q})\\to\\pi_{a-b}(S^{p-q})$ is an isomorphism for $a<p$",
  c2_fixed_points_underlying_edge: "$\\pi^{C_2}_{p,b}(S^{p,q})\\to\\pi_{p-b}(S^{p-q})$ is onto",
  c2_freudenthal_iso:
    "$\\pi^{C_2}_{a,b}(S^{p,q})\\to\\pi^{C_2}_{a-p,b-q}$ is an isomorphism for $a\\leq2p-2$, $a-b\\leq2(p-q)-2$, $a-b\\leq p-2$",
  c2_freudenthal_edge:
    "$\\pi^{C_2}_{a,b}(S^{p,q})\\to\\pi^{C_2}_{a-p,b-q}$ is onto for $a\\leq2p-1$, $a-b\\leq2(p-q)-1$, $a-b\\leq p-1$",
  fixed_points_negative: "$\\pi^{C_2}_{s,w}\\to\\pi^s_{s-w}$ is an isomorphism for $s<0$",
  c2_stable_negative_vanishing: "$\\pi^{C_2}_{s,w}=0$ for $s<0$, $s<w$",
  heller_ormsby_rational_c2_zero: "$\\pi^{C_2}_{0,0}\\otimes\\mathbb{Q}\\cong\\mathbb{Q}\\oplus\\mathbb{Q}$",
  gm_pi_0_0: "$\\pi^{\\mathbb{A}^1}_0(\\mathbb{G}_m)\\cong\\mathbb{G}_m$",
  gm_pi_1_1: "$\\pi_{1,1}(\\mathbb{G}_m)\\cong\\mathbb{Z}$",
  gm_higher_contractions: "$\\pi_{b,b}(\\mathbb{G}_m)=0$ for $b\\geq2$",
  gm_discrete_vanishing: "$\\pi_{s+b,b}(\\mathbb{G}_m)=0$ for $s\\geq1$, $b\\geq0$",
};
const RANK = new Map(Object.keys(RESULTS).map((id, i) => [id, i]));
const rank = (s) => RANK.get(s.item) ?? RANK.size;

const cellOf = (s) =>
  s.cell && CELL_OF.get(`${s.atlas}#${cellId(s.cell.target || {}, s.cell.source || {}, atlases[s.atlas])}`);
/** A proved cell as TeX, `\pi_{3}(S^{2})\cong\mathbb{Z}`, or null where the table has no such value. */
export function cellResult(s) {
  const key = (c) => JSON.stringify([c.target || {}, c.source || {}]);
  const v = s.cell && tables[s.item]?.cells_rendered?.find((c) => key(c) === key(s.cell));
  if (!v?.group_tex || !v.latex) return null;
  // a p-primary table: the Lean statement is about the group tensored with the p-adic integers
  const p = /TensorProduct ℤ[\s\S]*ℤ_\[(\d+)\]/.exec(s.head)?.[1];
  const group = v.group_tex + (p ? `\\otimes\\mathbb{Z}_{${p}}` : "");
  return `${group}${v.latex === "0" ? "=" : "\\cong "}${v.latex}`;
}
/** Whether a proved general statement gives the cell: a family or rule with the integral value, or the isomorphism of
 *  geometric fixed points where the value is written as a classical stem. */
function covered(s, general) {
  const c = cellOf(s);
  if (!c || /TensorProduct/.test(s.head)) return false;
  return (
    c.cands.some((x) => general.has(x.origin_id) && !x.localization) ||
    (general.has("fixed_points_negative") &&
      /^\\pi\^C_2|^\\pi\^\{C_2\}/.test(c.group_tex) &&
      (s.cell.source?.s ?? 0) < 0)
  );
}
export function provedGroups(statements) {
  const general = statements.filter((s) => s.kind !== "table");
  const ids = new Set(general.map((s) => s.item));
  const cells = statements.filter((s) => s.kind === "table");
  return {
    general: general.sort((a, b) => rank(a) - rank(b)),
    single: cells.filter((s) => !covered(s, ids)),
    instances: cells.filter((s) => covered(s, ids)),
  };
}
const bySubject = (ss, one) => {
  const named = SUBJECTS.map(([name, is]) => [name, ss.filter((s) => is(s.atlas))]);
  const rest = ss.filter((s) => !SUBJECTS.some(([, is]) => is(s.atlas)));
  return [...named, ["Other", rest]]
    .filter(([, xs]) => xs.length)
    .map(
      ([name, xs]) => `<h4>${name}</h4>\n<ul class="proved-list">${xs.map((x) => `<li>${one(x)}</li>`).join("")}</ul>`,
    )
    .join("\n");
};
const url = (s) => esc(leanHref(s.item, leanAnchor(s.key)));
const cellLink = (s) => {
  const t = cellResult(s);
  return `<a href="${url(s)}" title="${esc(s.decl)}">${t ? tex(t, false, `/lean/ ${s.decl}`) : `<code>${esc(s.key)}</code>`}</a>`;
};
// the cells of one table in one line
const byTable = (ss) =>
  Object.values(Object.groupBy(ss, (s) => s.item)).map((cells) => ({ atlas: cells[0].atlas, cells }));
const cellLine = (row) => row.cells.map(cellLink).join(", ");
/** `title(id)`: the item's title as HTML. */
export function provedResultsHtml(statements, title) {
  const { general, single, instances } = provedGroups(statements);
  const line = (s) =>
    RESULTS[s.item]
      ? `${inline(RESULTS[s.item], s.item)} <a class="legend" href="${url(s)}" title="${esc(s.decl)}">${title(s.item)}</a>`
      : `<a href="${url(s)}" title="${esc(s.decl)}">${title(s.item)}</a>`;
  return (
    `<h3 id="proved-general">General theorems <span class="legend">(${general.length})</span></h3>\n` +
    `${bySubject(general, line)}\n` +
    `<h3 id="proved-single">Single groups <span class="legend">(${single.length})</span></h3>\n` +
    "<p>Groups that no theorem above gives by itself.</p>\n" +
    `${bySubject(byTable(single), cellLine)}\n` +
    (instances.length
      ? `<details class="lean" id="proved-instances"><summary>${plural(instances.length, "more table cell")} that ` +
        `the theorems above cover</summary>${bySubject(byTable(instances), cellLine)}</details>`
      : "")
  );
}
