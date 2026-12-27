// The data the site is built from: the bundle, the Lean report and the reading list, with their indexes by id.
import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { byItem } from "../lib/lean.mjs";
import { BUNDLE, ROOT } from "./config.mjs";

export const B = JSON.parse(readFileSync(BUNDLE, "utf8"));
export const V = B.vocabularies;
const byId = (xs) => Object.fromEntries(xs.map((x) => [x.id, x]));
export const bases = byId(V.bases),
  techniques = byId(V.techniques),
  maps = byId(V.maps),
  refs = byId(B.references);
export const atlases = byId(B.atlases),
  entries = byId(B.entries),
  families = byId(B.families),
  rules = byId(B.rules);
export const tables = byId(B.tables),
  mapRules = byId(B.map_rules),
  sequences = byId(B.sequences);
// An entry that a newer one `supersedes` (SPEC §13): out of the grids already (scripts/atlas/model.py active_entries);
// its page stays, says so under its heading and stays out of search (SEO audit 2026-12-07: "π₈₂ˢ not determined" was
// indexed with no pointer to the complete value).
export const SUPERSEDED_BY = Object.fromEntries(B.entries.filter((e) => e.supersedes).map((e) => [e.supersedes, e.id]));
export const VERSION = `${B.version.commit}${B.version.dirty ? "+dirty" : ""}`;
export const VDATE = B.version.date || "";
// The release tag ("v1.0.0", or "v1.0.0+3" for a build 3 commits after it); "unreleased" before the first one.
export const RELEASE = B.version.release || "";
// The Lean track (scripts/atlas/lean_report.py), written beside the bundle by build_browser_data.py.
const LEANF = join(dirname(BUNDLE), "lean.json");
if (!existsSync(LEANF))
  throw new Error(`build: ${LEANF} missing; scripts/build_browser_data.py writes it beside the bundle`);
export const LN = JSON.parse(readFileSync(LEANF, "utf8"));
// what rests on each work: work -> atlas -> [cells, those for which nothing else is cited] (export_cells.resting)
export const RESTING = JSON.parse(readFileSync(join(dirname(BUNDLE), "resting.json"), "utf8"));
/** The item of a statement: an entry, family, rule, table or map rule. */
export const statedItem = (id) => entries[id] || families[id] || rules[id] || tables[id] || mapRules[id];
// the status of the item a statement is about, for the label of a missing proof (proofLabel)
for (const s of LN.statements) s.status = statedItem(s.item)?.status;
export const LEAN_BY = byItem(LN);

// A table's Lean statements, one per value, have a page of their own, <table page>/lean/ (SEO audit 2026-12-07: they were
// 83–96 % of a table page's text, 222 theorems on Toda's); every other item shows its statements under #lean.
export const LEAN_PAGE = new Set(B.tables.filter((t) => (LEAN_BY.statements[t.id] || []).length).map((t) => t.id));

// An open item that carries bounds but gives the value of none of its cells (another item gives the group there):
// it states a bound, so "open" would mislead (M10: the image of J in stems 15–87, where the groups are known).
// Its badge says "bound only"; /open/ does not list it.
export const BOUND_ONLY = new Set(
  [...B.entries, ...B.families, ...B.tables]
    .filter(
      (it) => it.status === "open_unknown" && it.value?.bounds && !B.open_cells.some((c) => c.origin_id === it.id),
    )
    .map((it) => it.id),
);

export const cellId = (t, s, a) =>
  [...a.target_keys.map((k) => t[k]), "_", ...a.source_keys.map((k) => s[k])].join(".").replace("._.", "_");

// ---------- the console: LCARS-inspired button rows above every explorer (Konrad, 2026-12-04) ----------
// Classical unstable first: it is where readers start (the home page shows it).
export const ATLAS_ORDER = [
  "classical_unstable",
  "classical_stable",
  "motivic_unstable",
  "motivic_stable",
  "eta_periodic",
  "c2_unstable",
  "c2_stable",
  "etale",
].filter((id) => atlases[id]);
for (const a of B.atlases) if (!ATLAS_ORDER.includes(a.id)) ATLAS_ORDER.push(a.id);

// The cells with a row on /open/ (open or conjectured over some base): their drawer links to it, #cell-<atlas>-<id>.
export const OPEN_IDS = new Set(B.open_cells.map((c) => `${c.atlas}#${cellId(c.target, c.source, atlases[c.atlas])}`));

export const CELL_OF = new Map(
  B.atlases.flatMap((a) =>
    a.pages.flatMap((pg) => pg.cells.map((c) => [`${a.id}#${cellId(c.target, c.source, a)}`, c])),
  ),
);

// ---------- notes (SPEC §13.9): numerology and interpretation, attached to cells ----------
export const NOTES = B.notes || [];
export const NOTES_BY_ID = byId(NOTES);

// ---------- problems (SPEC §13.13): no cell of their own, a dated history; on /open/ and in the drawer ----------
export const PROBLEMS = B.problems || [];
export const PROBLEMS_BY_ID = byId(PROBLEMS);

// ---------- errata (SPEC §13.14): mistakes in the literature, attached to cells ----------
export const ERRATA = B.errata || [];
export const ERRATA_BY_ID = byId(ERRATA);

// ---------- group pages: one per classical sphere, one per stable stem (SEO audit 2026-12-07, item 5) ----------
// No page stated a single classical group: its value lived only in the grid, behind #cell=. Now /classical-unstable/s/<n>/
// lists π_{n+k}(S^n) for every k, /classical-stable/stem/<k>/ the stem π_k^s, each value with status and source. Every
// stem has its page, a stem with entries of its own too, which it lists (SEO audit 2026-12-07, second pass: π₆₁ˢ and
// the Kervaire stems had none). Here the addresses (the explorer links them); the pages are written after the item pages.
export const GU = atlases.classical_unstable,
  GS = atlases.classical_stable;

// ---------- efforts (SPEC §13.17): formalizations elsewhere and computational tools ----------
export const EFFORTS = B.efforts || [];

// The literature campaign's leftovers as a download for helpers and their agents (Konrad, 2026-12-07: a data file,
// not a page, temporary, not part of the data package); written by scripts/literature/reading_list.py, shown only if present.
export const READING_LIST_FILE = join(ROOT, "web/contribute/reading-list.json");
export const READING_LIST = !existsSync(READING_LIST_FILE) ? null : JSON.parse(readFileSync(READING_LIST_FILE, "utf8"));

// How much literature stands behind the atlas: the literature campaign's counts (scripts/literature_numbers.py).
export const LIT_NUMBERS = JSON.parse(readFileSync(join(ROOT, "web/literature-numbers.json"), "utf8"));
