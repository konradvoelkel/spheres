// /new-results/: what the atlas concludes itself, for homotopy theorists (Konrad, 2026-12-27, SPEC §9.18).
// The text is web/content/new-results.md. Every count, group and list in it comes from the data. Which items count as new
// is sorted by hand in web/content/new-results.json; an item it does not place stops the build, and so does a stem that the
// prose names and the data no longer have.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { blocks, inline } from "../../lib/md.mjs";
import { leanProved } from "../badges.mjs";
import { B, ERRATA, LIT_NUMBERS } from "../bundle.mjs";
import { ROOT } from "../config.mjs";
import { erratumUrl } from "../errata.mjs";
import { BOUND_STEMS, LARGE, MOD_TAU, ODD, RANGES } from "../ext.mjs";
import { foldAll, foldRow, page } from "../frame.mjs";
import { STEM_CELLS, stemUrl } from "../group-index.mjs";
import { pageGraph } from "../jsonld.mjs";
import { itemLink } from "../links.mjs";
import { fmtN, plural } from "../text.mjs";

const PATH = "/new-results/";
const fail = (why) => {
  throw new Error(`new-results: ${why}`);
};

// --- which item is in which group ---
const SORTED = JSON.parse(readFileSync(join(ROOT, "web/content/new-results.json"), "utf8")).groups;
const OURS = [...B.entries, ...B.families, ...B.tables].filter((x) => x.conclusion === "atlas");
const byId = new Map(OURS.map((x) => [x.id, x]));
const placeOf = new Map(SORTED.flatMap((g) => (g.items ?? []).map((id) => [id, g.key])));
const defaultOf = new Map(SORTED.flatMap((g) => (g.atlases ?? []).map((a) => [a, g.key])));
for (const id of placeOf.keys())
  if (!byId.has(id)) fail(`${id} is not an item with "conclusion: atlas"; take it out of new-results.json`);
const members = new Map(SORTED.map((g) => [g.key, []]));
// a value that a later one of ours replaces is not listed beside it
const replaced = new Set(OURS.map((x) => x.supersedes).filter(Boolean));
for (const x of OURS) {
  const key = placeOf.get(x.id) ?? defaultOf.get(x.atlas);
  if (!key) fail(`${x.id} is concluded by the atlas and has no place in new-results.json`);
  if (!replaced.has(x.id)) members.get(key).push(x);
}

// --- counts: a table counts its cells, each group once; an entry is one, and so is a family, whose cells are only the
// ones that the grid happens to show ---
const isTable = new Set(B.tables.map((x) => x.id));
const place = (x, c) => `${x.atlas} ${JSON.stringify([c.target, c.source])}`;
const isEntry = new Set(B.entries.map((x) => x.id));
const places = (x) => (isTable.has(x.id) ? x.cells.map((c) => place(x, c)) : [isEntry.has(x.id) ? place(x, x) : x.id]);
const count = (...items) => new Set(items.flat().flatMap(places)).size;
const inGroups = (...keys) => keys.flatMap((k) => members.get(k) ?? fail(`no group ${k}`));
// cells that only combine published theorems, or that an older table already prints, are listed but not counted
const left = (key, why) => Object.values(SORTED.find((g) => g.key === key)?.[why] ?? {}).reduce((a, b) => a + b, 0);
for (const g of SORTED)
  for (const id of Object.keys({ ...g.combined, ...g.printed, ...g.open }))
    if (placeOf.get(id) !== g.key) fail(`${id} is not in the group ${g.key}`);
// cells of a group that are worked out from the literature (class 2) and so are not called new
const group = (key) => SORTED.find((g) => g.key === key) ?? fail(`no group ${key}`);
const workedItems = (key) => (group(key).worked_items ?? []).map((id) => item(id));
for (const g of SORTED)
  for (const id of g.worked_items ?? [])
    if (placeOf.get(id) !== g.key && defaultOf.get(byId.get(id)?.atlas) !== g.key)
      fail(`${id} is not in the group ${g.key}`);
const workedIn = (g) =>
  g.kind === "worked"
    ? count(members.get(g.key)) - left(g.key, "printed")
    : (g.worked ?? 0) + count(workedItems(g.key)) + left(g.key, "combined");
const newIn = (key) => count(inGroups(key)) - left(key, "printed") - left(key, "open") - workedIn(group(key));
const n = (key) => fmtN(newIn(key));
const item = (id) => byId.get(id) ?? fail(`no item ${id}`);
const newItems = (...keys) =>
  keys.flatMap((k) => inGroups(k).filter((x) => !(SORTED.find((g) => g.key === k).worked_items ?? []).includes(x.id)));

const same = (a, b) => Object.keys(b).every((k) => a?.[k] === b[k]);
/** The value of one cell of a table, as LaTeX. */
function cell(id, target, source) {
  const c = item(id).cells.find((x) => same(x.target ?? {}, target) && same(x.source, source));
  return c?.value.latex ?? fail(`${id} has no cell ${JSON.stringify([target, source])}`);
}

// --- the stable stems ---
const stems = members.get("stems").filter((x) => x.status === "proved");
const whole = new Map(stems.filter((x) => x.base.id === "integral").map((x) => [x.coords.k, x]));
const atTwo = stems.filter((x) => x.base.id === "two_primary" && !whole.has(x.coords.k));
const open = members.get("stems").filter((x) => x.status !== "proved" && !whole.has(x.coords.k));
const wholeStems = [...whole.keys()].sort((a, b) => a - b);
if (
  wholeStems.join() !== "84,85,86,90,91,92,93,94,96,97,101,102,105,108,109,110" ||
  atTwo.length ||
  open.map((x) => x.coords.k).join() !== "95,98,106"
)
  fail(
    `the stems are now ${wholeStems}; at 2 ${atTwo.map((x) => x.coords.k)}; open ${open.map((x) => x.coords.k)}. Rewrite the page`,
  );
const workedStems = new Set(workedItems("stems").map((x) => x.coords?.k ?? x.source.k));
const newStems = wholeStems.filter((k) => !workedStems.has(k));
const gap = [...STEM_CELLS.keys()].sort((a, b) => a - b).find((k) => k > 90 && !whole.has(k));
const runs = (ks) => {
  const out = [];
  for (const k of ks) out.at(-1)?.at(-1) === k - 1 ? out.at(-1).push(k) : out.push([k]);
  const parts = out.map((r) => (r.length > 2 ? `${r[0]} to ${r.at(-1)}` : r.join(", ")));
  return `${parts.slice(0, -1).join(", ")} and ${parts.at(-1)}`;
};
const stemsTable =
  '<div class="tablewrap"><table><thead><tr><th scope="col">Stem</th><th scope="col">Group</th></tr></thead><tbody>' +
  newStems
    .map(
      (k) =>
        `<tr><td><a href="${stemUrl(k)}">${k}</a></td><td>${inline(`$${whole.get(k).value.latex}$`, PATH)}</td></tr>`,
    )
    .join("") +
  "</tbody></table></div>";

// --- the folded lists ---
const itemRow = (x) => `<li>${itemLink(x.id)}${isTable.has(x.id) ? `: ${plural(x.cells.length, "group")}` : ""}</li>`;
const list = (key) => {
  const g = SORTED.find((x) => x.key === key) ?? fail(`no group ${key}`);
  const worked = new Set(g.worked_items ?? []);
  const items = members.get(key).filter((x) => !worked.has(x.id));
  return foldRow({
    id: `list-${key.replaceAll("_", "-")}`,
    title: `The entries: ${inline(g.title, PATH)}`,
    tags: plural(items.length, "entry", "entries"),
    h: g.area === "spheres" ? "h4" : "h3", // only that section has subsections
    body: `<ul>${items.map(itemRow).join("")}</ul>`,
  });
};

// --- corrections that rest on our own argument ---
const settledByUs = ERRATA.filter((e) => e.resolution.state === "resolved" && e.resolution.basis === "atlas");
const NAMED = [
  [
    "mahowald_1982_theorem_1_5_range",
    "Mahowald 1982: a map to J-homology is not onto in the whole range that Theorem 1.5 claims",
  ],
  [
    "thomeier_1966_4_2",
    "Thomeier 1966: the second of two formulas for $\\pi_{8l+4}(S^{4l+2})$ fails in the stems 6, 14, 30 and 62 (the last by a group of ours)",
  ],
  [
    "mimura_toda_1991_pi_23_e8",
    "Mimura and Toda 1991: $\\pi_{23}(E_8)$ is $\\mathbb{Z}\\oplus\\mathbb{Z}/2$, not $\\mathbb{Z}$; Kachi's table of 1968 has it right at 2",
  ],
  [
    "wendt_2018_proposition_a_3_even",
    "Wendt 2018: for even $n$ the sheaf in the exact sequence for $\\pi_{n-2}(\\operatorname{SO}(2n-1))$ is a different one",
  ],
  [
    "abh_2023_thm_7_2_2_part_3_small_d",
    "Asok, Bachmann and Hopkins 2023: part (3) of Theorem 7.2.2 is false for $d=2$; Jean Fasel had told us that the sequence is not of this form there, the argument is ours",
  ],
  [
    "behrens_shah_thm_7_4_period",
    "Behrens and Shah: the period of the $a$-torsion of the $C_2$-equivariant stems is too small in most stems up to 12; Bredon and Guillou and Isaksen state the right one",
  ],
  ["miller_1981_corollary_4_10", "Miller 1981: Corollary 4.10 fails at every odd prime"],
  [
    "burklund_senger_2020_coker_j_23",
    "Burklund and Senger 2020: a summand $\\mathbb{Z}/3$ is missing in the cokernel of J in stem 23",
  ],
  [
    "davies_2026_corollary_4_4_gap",
    "Davies 2026: a gap in the proof of Corollary 4.4; by our argument the statement fails in stem 130",
  ],
];
for (const [id] of NAMED)
  if (!settledByUs.some((e) => e.id === id)) fail(`${id} is not a correction settled by the atlas`);
const kind = (k) => settledByUs.filter((e) => e.kind === k).length;

// --- Lean: one sentence ---
const own = SORTED.filter((g) => g.kind === "own" || g.kind === "order").flatMap((g) => members.get(g.key));
const proved = own.filter((x) => leanProved(x.id)).length;

const ids = (re) => [...OURS].filter((x) => re.test(x.id) && !replaced.has(x.id));
const rest = SORTED.filter((g) => g.kind === "worked");
// Konrad, 2026-12-27: first on the page, and not to be overlooked
const caveat =
  '<div class="caveat" role="note" aria-label="Caveat">' +
  '<p class="caveat-big">This is not refereed work.</p>' +
  "<p>The arguments were found and written by Claude, a language model. No mathematician has checked them, and some may well be wrong.</p>" +
  "<p><strong>We make no claim of originality.</strong> “New” only means that we found no source; the result may well be known.</p>" +
  "<p><strong>Take this page as a pointer for researchers to what may deserve a closer look.</strong> " +
  "Do not cite these values as established, and do not build on one without proving it yourself.</p></div>";

const vars = {
  caveat: { html: caveat },
  stems_n: newStems.length,
  stems: runs(newStems),
  worked_stems: runs([...workedStems].sort((a, b) => a - b)),
  worked_stems_n: workedStems.size,
  lists: "95 and 98",
  g85: whole.get(85).value.latex,
  gap,
  stems_table: { html: stemsTable },
  baer_n: n("baer"),
  baer_stems: "33 to 50",
  whole_n: n("whole"),
  orders_n: n("orders"),
  near_n: n("near"),
  near_stems: "35 to 89",
  theta_n: fmtN(count(item("metastable_groups_stems_61_67"))),
  three_n: n("three"),
  split_n: count(item("metastable_groups_by_splitting")),
  near_late: fmtN(
    new Set(inGroups("near").flatMap((x) => x.cells.filter((c) => c.target.n >= 40).map((c) => place(x, c)))).size,
  ),
  three_toda: left("three", "combined"),
  baer_printed: left("baer", "printed"),
  near_printed: left("near", "printed"),
  orders_printed: left("orders", "printed"),
  s4_50: cell("integral_unstable_stems_43_50", { n: 4 }, { i: 50 }),
  s63_125: cell("near_stable_groups_stems_35_87", { n: 63 }, { i: 125 }),
  s9_65: item("toda_pi_65_s_9_three_primary").value.latex,
  lie_n: n("lie"),
  sp3_29: cell("sp3_degree_29_two_part_order", { n: 3 }, { i: 29 }).includes("\\mathbb{Z}/8 \\oplus")
    ? "\\mathbb{Z}/72 \\oplus (\\mathbb{Z}/2)^{2}"
    : fail("the 2-primary part of pi_29(Sp(3)) changed. Rewrite the page"),
  so_odd_n: count(item("so_7_to_10_degrees_33_34_odd_part")),
  f4_23: item("f4_degree_23").value?.latex ?? item("f4_degree_23").cells[0].value.latex,
  so_meta_n: count(item("so_metastable_stunted_projective")),
  su5_31: cell("su_5_6_degrees_31_35_odd_part", { n: 5 }, { i: 31 }),
  c2u_n: n("c2_unstable"),
  c2_15_8: item("c2_stable_pi_15_8").value.latex,
  motivic_items: newItems("motivic_groups", "motivic_spheres").length,
  du_n: newItems("motivic_groups", "motivic_spheres").filter((x) =>
    x.citations.some((c) => c.ref === "Du2026SheavesSimplicialDimensionOne"),
  ).length,
  away_n: inGroups("motivic_away").length,
  rmot_n: count(ids(/^r_stems_adams_(8_11|further)$/)), // not counted as new
  c2_real_n: count(item("c2_stems_adams_8_11")), // the same groups over C_2, not counted either
  ext_max: LARGE.tmax,
  ext_c: LARGE.complete_to_stem.C,
  modtau: MOD_TAU.last,
  odd3: ODD.find((t) => t.prime === 3)?.complete_to_stem ?? fail("no table at 3"),
  bound_first: BOUND_STEMS[0],
  bound_last: BOUND_STEMS.at(-1),
  range_first: [...RANGES.keys()][0],
  range_last: [...RANGES.keys()].at(-1),
  corr_n: settledByUs.length,
  corr_all: ERRATA.filter((e) => e.resolution.state === "resolved").length,
  corr_err: kind("error"),
  corr_mis: kind("misprint"),
  corr_list: {
    html: `<ul>${NAMED.map(([id, t]) => `<li><a href="${erratumUrl(id)}">${inline(t, id)}</a></li>`).join("")}</ul>`,
  },
  lean: proved
    ? `${plural(proved, "item")} counted here ${proved === 1 ? "is" : "are"} proved in [Lean](/lean/), the others are not.`
    : "None of the values counted here is proved in [Lean](/lean/).",
  worked_n: fmtN(SORTED.reduce((a, g) => a + workedIn(g), 0)),
  near_worked: fmtN(group("near").worked),
  baer_worked: group("baer").worked,
  whole_worked: group("whole").worked,
  three_worked: group("three").worked,
  cmot_worked: fmtN(workedIn(group("motivic_stems"))),
  c2s_worked: workedIn(group("c2_stable_adams")),
  int_n: fmtN(count(item("integral_unstable_stems_23_24"), item("integral_unstable_stems_25_31"))),
  list_rest: {
    html:
      rest.map((g) => list(g.key)).join("") +
      `<ul>${SORTED.flatMap((g) => workedItems(g.key))
        .map(itemRow)
        .join("")}</ul>`,
  },
  lit_judged: fmtN(LIT_NUMBERS.judged),
  lit_read: fmtN(LIT_NUMBERS.read),
  lit_date: LIT_NUMBERS.as_of,
  tell: "/about/#contributing",
  ...Object.fromEntries(SORTED.filter((g) => !rest.includes(g)).map((g) => [`list_${g.key}`, { html: list(g.key) }])),
};

const TITLE = "New results";
const DESCRIPTION =
  "Not refereed, no claim of originality: homotopy groups for which the Atlas of Spheres found no source, as pointers for " +
  "researchers.";
const text = readFileSync(join(ROOT, "web/content/new-results.md"), "utf8");

page(PATH, {
  title: TITLE,
  searchTitle: "New results on homotopy groups of spheres",
  description: DESCRIPTION,
  sided: true,
  text: true,
  ld: pageGraph({ path: PATH, title: TITLE, description: DESCRIPTION, trail: [[TITLE, null]] }),
  body: `<h1>${TITLE}</h1>\n${blocks(text, "new-results", vars).replace('<h2 id="stable-stems">', `${foldAll}<h2 id="stable-stems">`)}`,
});
