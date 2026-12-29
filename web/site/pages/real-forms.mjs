// /real-forms/: the real forms of the simple groups, each with its maximal compact subgroup, and their homotopy groups read
// off the atlases of the compact groups (SPEC §3.17). A page, not an atlas: it holds no value of its own.
import { inline, tex } from "../../lib/md.mjs";
import { fundamentalGroup, groupTex, knownSum, sameGroup } from "../../lib/real-forms.mjs";
import { statusBadge, verifBadge } from "../badges.mjs";
import { atlases, B, bases } from "../bundle.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { atlasPath, crumbsNav } from "../links.mjs";
import { citeList } from "../sources.mjs";

const PATH = "/real-forms/";
const WHERE = "real forms";
const LAST = 23;
const [EXCEPTIONAL, CLASSICAL] = ["exceptional_real_forms", "classical_real_forms"].map((id) =>
  B.real_forms.find((t) => t.id === id),
);
const T = (s) => tex(s, false, WHERE);

// ---- the values: cells of the compact atlases, integral and at 2 and 3
const CELLS = new Map();
for (const aid of ["classical_su", "classical_so", "classical_sp", "classical_exceptional"])
  for (const pg of atlases[aid].pages) for (const c of pg.cells) CELLS.set(`${aid} ${c.target.n} ${c.source.i}`, c);

/** π_i of a compact group for i ≥ 2, as knownSum wants it; only proved values count. */
function groupsOf({ atlas, n }, i) {
  if (atlas === "classical_so" && n === 1) return { integral: [0, []] };
  const out = {};
  const views = CELLS.get(`${atlas} ${n} ${i}`)?.view.sections ?? {};
  for (const [base, v] of Object.entries(views)) {
    if (!v.fg || v.status !== "proved") continue;
    const loc = bases[base].localization;
    const key = !loc ? "integral" : loc.kind === "completion" ? loc.at : null;
    if (key) out[key] ??= v.fg;
  }
  return out;
}
const homotopy = (form, i) =>
  i === 1 ? { integral: fundamentalGroup(form) } : knownSum(form.factors.map((f) => groupsOf(f, i)));

function valueHtml(v) {
  if (v.integral) return T(groupTex(v.integral));
  const at = [2, 3].filter((p) => v[p]).map((p) => `<span class="legend">at ${p}:</span> ${T(groupTex(v[p]))}`);
  return at.join("<br>") || '<span class="legend">not known here</span>';
}

// The split forms are on the C₂ floor as well: weight 0 there is the homotopy of K. The two must agree.
for (const form of EXCEPTIONAL.forms.filter((f) => f.split)) {
  const pg = atlases.c2_exceptional.pages.find((p) => p.target.n === form.compact.n);
  for (const c of pg.cells.filter((x) => x.source.b === 0 && x.source.a >= 1)) {
    const there = c.view.sections.C2;
    const here = homotopy(form, c.source.a).integral;
    if (there?.fg && there.status === "proved" && here && !sameGroup(there.fg, here))
      throw new Error(
        `real forms: π_${c.source.a} of ${form.name} is ${groupTex(here)}, in c2_exceptional ${there.latex}`,
      );
  }
}

// ---- the tables
const head = (cols) => `<thead><tr>${cols.map((c) => `<th scope="col">${c}</th>`).join("")}</tr></thead>`;
const table = (cols, rows) =>
  `<div class="tablewrap"><table>${head(cols)}<tbody>${rows.join("")}</tbody></table></div>\n`;
const compactName = (n) => `${{ 2: "G", 4: "F" }[n] ?? "E"}_{${n}}`;
const kind = (f) => (f.compactForm ? "compact" : f.split ? "split" : f.circles ? "Hermitian" : "");
const TYPES = [2, 4, 6, 7, 8].map((n) => ({
  n,
  tex: compactName(n),
  forms: [
    {
      name: compactName(n),
      subgroup: compactName(n),
      factors: [{ atlas: "classical_exceptional", n }],
      compactForm: true,
    },
    ...EXCEPTIONAL.forms.filter((f) => f.compact.n === n),
  ],
}));

const listRow = (t) => (f, j) =>
  `<tr>${j ? "" : `<th scope="row" rowspan="${t.forms.length}"><a href="#type-${t.n}">${T(t.tex)}</a></th>`}` +
  `<td>${T(f.name)}</td><td>${f.compactForm ? "the group itself" : T(f.subgroup)}</td><td>${f.euclidean ?? 0}</td><td>${f.real_rank ?? 0}</td>` +
  `<td>${kind(f)}</td></tr>`;

const homotopyTable = (forms, last = LAST) =>
  table(
    [T("i"), ...forms.map((f) => T(f.name))],
    Array.from({ length: last }, (_, k) => k + 1).map(
      (i) => `<tr><th scope="row">${i}</th>${forms.map((f) => `<td>${valueHtml(homotopy(f, i))}</td>`).join("")}</tr>`,
    ),
  );

const FAMILY = { classical_su: "SU", classical_so: "SO", classical_sp: "Sp" };
const factorTex = (f) => `\\pi_i(\\operatorname{${FAMILY[f.atlas]}}(${f.n}))`;
const classicalRow = (f) =>
  `<tr><th scope="row">${T(f.name)}</th><td>${T(`\\operatorname{${FAMILY[f.compact.atlas]}}(${f.compact.n})`)}</td><td>${T(f.subgroup)}</td>` +
  `<td><a href="${atlasPath(f.factors[0].atlas)}">${T(f.factors.map(factorTex).join("\\oplus "))}</a></td><td>${[f.split && "split", f.note && inline(f.note, WHERE)].filter(Boolean).join("; ")}</td></tr>`;

// SO(8): the smallest orthogonal group with all kinds of forms; SO₀(p, q) has the homotopy of SO(p) × SO(q).
const SO8 = [
  { name: "\\operatorname{SO}(8)", factors: [{ atlas: "classical_so", n: 8 }] },
  ...[1, 2, 3, 4].map((q) => ({
    name: `\\operatorname{SO}_0(${8 - q},${q})`,
    factors: [
      { atlas: "classical_so", n: 8 - q },
      { atlas: "classical_so", n: q },
    ],
  })),
  { name: "\\operatorname{SO}^*(8)", factors: [{ atlas: "classical_su", n: 4 }], circles: 1 },
];
// degree 1 is a cell of the atlas here, since SO(p) is not simply connected and SO(2) is a circle; the circle of U(4) adds a ℤ
const so8Value = (f, i) =>
  knownSum([...f.factors.map((x) => groupsOf(x, i)), ...(f.circles && i === 1 ? [{ integral: [f.circles, []] }] : [])]);
const so8Table = table(
  [T("i"), ...SO8.map((f) => T(f.name))],
  Array.from({ length: LAST }, (_, k) => k + 1).map(
    (i) => `<tr><th scope="row">${i}</th>${SO8.map((f) => `<td>${valueHtml(so8Value(f, i))}</td>`).join("")}</tr>`,
  ),
);

const sources = (t) => `<p>${statusBadge(t.status)} ${verifBadge(t.verification)}</p>${citeList(t.citations, t.id)}`;
const c2 = (id, text) => `<a href="${atlasPath(id)}">${text}</a>`;

const TITLE = "Real forms of the simple Lie groups and their homotopy groups";
const DESCRIPTION =
  "The 17 real forms of G2, F4, E6, E7 and E8 and the classical families, with their maximal compact subgroups and homotopy groups.";
page(PATH, {
  sided: true,
  title: TITLE,
  description: DESCRIPTION,
  ld: pageGraph({
    path: PATH,
    title: TITLE,
    description: DESCRIPTION,
    trail: [
      ["Atlases", "/"],
      ["Real forms", null],
    ],
  }),
  body:
    `${crumbsNav('<a href="/">Atlases</a>', "Real forms")}\n<h1>Real forms of the simple groups</h1>\n` +
    `<p class="lede">One complex group can have several groups of real points: ${T("\\operatorname{SL}_n(\\mathbb{R})")} and ${T("\\operatorname{SU}(n)")} are both real forms of ` +
    `${T("\\operatorname{SL}_n(\\mathbb{C})")}. As a space, each is a compact group ${T("K")} times a Euclidean space. So its homotopy groups are those of ${T("K")}, and this page reads them off the ` +
    "atlases of the compact groups.</p>\n" +
    `<h2 id="exceptional">The exceptional groups</h2><p>There are 17 real forms, 12 of them not compact. All are the real points of a simply connected complex group, and all are connected. ` +
    `The number in the name is ${T("d-\\dim K")}, where the group is homeomorphic to ${T("K\\times\\mathbb{R}^d")}. ` +
    `“Hermitian” means that ${T("K")} contains a circle in its centre. ${T("\\mathbb{Z}_n")} is a cyclic subgroup of the centre.</p>` +
    table(
      ["Type", "Real form", `Maximal compact subgroup ${T("K")}`, T("d"), "Real rank", "Kind"],
      TYPES.flatMap((t) => t.forms.map(listRow(t))),
    ) +
    sources(EXCEPTIONAL) +
    `<h2 id="homotopy">Their homotopy groups</h2><p>The groups ${T("\\pi_i")} for ${T(`1\\leq i\\leq${LAST}`)}. In degrees ${T("i\\geq2")} they are the direct sum over the simple factors of ` +
    `${T("K")}. In degree 1 they follow from the finite quotient; this step is ours. Where a factor is not known integrally, the parts at the primes 2 and 3 are given as far as the atlas has them ` +
    `(${T("\\mathbb{Z}_p")} is then the ${T("p")}-adic integers).</p>` +
    TYPES.map((t) => `<h3 id="type-${t.n}">Type ${T(t.tex)}</h3>${homotopyTable(t.forms)}`).join("") +
    `<h2 id="classical">The classical groups</h2><p>The homotopy groups in degrees ${T("i\\geq2")} are those of the simple factors of ${T("K")}, for every size. Each formula links to the atlas with the values.</p>` +
    table(["Real form", "Compact form", T("K"), T("\\pi_i,\\ i\\geq2"), "Remark"], CLASSICAL.forms.map(classicalRow)) +
    `<p>A complex group, taken as a real one, has the homotopy of its compact form: ${T("\\operatorname{SL}_n(\\mathbb{C})\\simeq\\operatorname{SU}(n)")}.</p>` +
    sources(CLASSICAL) +
    `<h2 id="so8">An example: the forms of ${T("\\operatorname{SO}(8)")}</h2><p>${T("\\operatorname{SO}_0(p,q)")} is the component of the identity of ${T("\\operatorname{SO}(p,q)")}, homotopy equivalent to ` +
    `${T("\\operatorname{SO}(p)\\times\\operatorname{SO}(q)")}. The last form, ${T("\\operatorname{SO}^*(8)")}, has ${T("K=\\operatorname{U}(4)")}.</p>${so8Table}` +
    `<h2 id="involutions">Real forms as involutions</h2><p>A real form is also an involution on the compact form ${T("U")}, and ${T("K")} is the group of its fixed points. The compact form has the trivial ` +
    `involution. So all forms of one type agree as spaces and differ as ${T("C_2")}-spaces. The atlas has the split forms as ${T("C_2")}-spaces: ` +
    `${c2("c2_su", T("\\operatorname{SU}(n)"))}, ${c2("c2_spin", T("\\operatorname{Spin}(n)"))}, ${c2("c2_sp", T("\\operatorname{Sp}(n)"))} and ` +
    `${c2("c2_exceptional", "the exceptional groups")}. Their groups in weight 0 are the groups of the split forms here.</p>`,
});
