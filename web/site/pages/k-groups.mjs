// /k-kq-kw/: algebraic K-groups, hermitian K-groups and Witt groups of the bases, side by side. No value is written here:
// each cell is the value that the grid of the motivic K-theory spectra shows for that base, linked to its item.
// K_n is pi_{n,0}(kgl), KQ_n is pi_{n,0}(kq), and KW_n is pi_{n+w,w}(kq) with w = n + 1, where eta acts invertibly.
import { inline, tex } from "../../lib/md.mjs";
import { atlases, CELL_OF, cellId, V } from "../bundle.mjs";
import { locMark } from "../console.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { atlasPath, baseLabel, itemUrl } from "../links.mjs";
import { plainLabel } from "../text.mjs";

const PATH = "/k-kq-kw/";
const A = atlases.motivic_spectra;
const N = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const THEORIES = [
  ["K", (n) => [2, n, 0]],
  ["KQ", (n) => [1, n, 0]],
  ["KW", (n) => [1, 2 * n + 1, n + 1]],
];

const GENERAL = new Set(["perfect_field", "char0_field", "number_field", "p_adic_field"]);

const found = (base, [e, s, w]) => {
  const c = CELL_OF.get(`motivic_spectra#${cellId({ e }, { s, w }, A)}`);
  if (!c) throw new Error(`k-groups: no cell (${e}, ${s}, ${w}) in the grid`);
  // For a class of fields the value of the sheaf, which holds for all of them: a value on its groups of sections can rest on
  // a further hypothesis (the residue field of a p-adic field).
  const views = GENERAL.has(base) ? [c.view.sheaf, c.view.sections] : [c.view.sections, c.view.sheaf];
  const v = views.map((x) => x?.[base]).find(Boolean);
  return v ? { v, cand: c.cands[v.c] } : null;
};

const value = (hit) => {
  if (!hit) return '<td class="pg-none">–</td>';
  const { v, cand } = hit;
  const mark = locMark(cand.localization);
  const sub = mark ? `<sup title="${mark.note ?? ""}">${mark.m}</sup>` : "";
  const needs = (v.requires ?? []).map((r) => plainLabel(V.requirements.find((q) => q.id === r).label)).join(", ");
  const dagger = needs ? `<sup title="only with: ${needs}">†</sup>` : "";
  return `<td><a href="${itemUrl(cand.origin_id)}">${tex(v.latex)}</a>${sub}${dagger}</td>`;
};

const empty = [];
const rows = A.bases.flatMap((base) => {
  const lines = THEORIES.map(([name, at]) => [name, N.map((n) => found(base, at(n)))]);
  if (lines.every(([, hits]) => hits.every((h) => !h))) {
    empty.push(base);
    return [];
  }
  return lines.map(
    ([name, hits], i) =>
      "<tr>" +
      (i ? "" : `<th scope="rowgroup" rowspan="3">${baseLabel(base)}</th>`) +
      `<th scope="row">${tex(`\\mathrm{${name}}_n`)}</th>${hits.map(value).join("")}</tr>`,
  );
});

const TITLE = "K-groups, hermitian K-groups and Witt groups of the bases";
const DESCRIPTION =
  "Algebraic K-theory K_n, hermitian K-theory KQ_n and Witt groups KW_n of fields, side by side, with the source of each value.";

const body =
  `<h1>${TITLE}</h1>` +
  `<p class="lede">${inline(
    "For each base of the [motivic K-theory spectra](" +
      atlasPath("motivic_spectra") +
      ") the groups $\\mathrm{K}_n$, $\\mathrm{KQ}_n$ and $\\mathrm{KW}_n$, $0\\leq n\\leq11$, as far as the atlas has them.",
    "k-groups",
  )}</p>` +
  `<p>${inline(
    "$\\mathrm{K}_n=\\pi_{n,0}(\\mathbf{kgl})$ and $\\mathrm{KQ}_n=\\pi_{n,0}(\\mathbf{kq})$. $\\mathrm{KW}_n$ is read off as $\\pi_{2n+1,n+1}(\\mathbf{kq})$, where $\\eta$ is invertible. Each value links to the item it comes from, with its hypotheses and sources. A $?$ is a group that an item calls open. A † marks a value that needs more of the field than its row says; the mark names it. A dash means that the atlas has no value there; it does not say that the group is unknown or zero.",
    "k-groups",
  )}</p>` +
  `<div class="tablewrap"><table class="pg-numbers"><thead><tr><th scope="col">Base</th><th></th>${N.map((n) => `<th scope="col">${tex(`{n=${n}}`)}</th>`).join("")}</tr></thead><tbody>${rows.join("")}</tbody></table></div>` +
  (empty.length ? `<p>No value yet over: ${empty.map(baseLabel).join(", ")}.</p>` : "");

page(PATH, {
  title: TITLE,
  searchTitle: "K-groups and Witt groups of fields: K, KQ and KW in one table",
  description: DESCRIPTION,
  text: true,
  ld: pageGraph({ path: PATH, title: TITLE, description: DESCRIPTION, trail: [[TITLE, null]] }),
  body,
});
