// The Ext tables (data/ext/, SPEC §13.38) as the pages use them: the classes, the classes of a stem, the group beside them.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { gunzipSync } from "node:zlib";
import { atTauOne, classesModTau, classesOverC, classesSmall, twoLength } from "../lib/ext.mjs";
import { cellValues, supNum } from "../lib/groups.mjs";
import { esc } from "../lib/md.mjs";
import { ROOT } from "./config.mjs";
import { GS } from "./bundle.mjs";
import { BASE_LOC, STEM_CELLS } from "./group-index.mjs";

const load = (name) => JSON.parse(readFileSync(join(ROOT, "data/ext", `${name}.json`), "utf8"));
/** The large table (scripts/tables/ext_large.py): the classes per stem, where the stem is complete, and the whole table as CSV. */
const L = load("large-2");
export const CSV = gunzipSync(readFileSync(join(ROOT, "data/ext", L.table))).toString("utf8");
/** Its names (scripts/tables/ext_names.py), and the stems with a page: those with names. */
const NAMES = load("names-c-2");
export const LAST_STEM = NAMES.last_stem;
const overC = classesOverC(CSV, NAMES.rows, LAST_STEM);
const classical = atTauOne(overC);
for (const c of classical) c.over.under = c;
if (LAST_STEM > Math.min(...Object.values(L.complete_to_stem)))
  throw new Error("ext: the charts go beyond the complete stems");

/** The odd primes (scripts/tables/odd_prime_tables.py): the Adams–Novikov E₂ term for s ≥ 2. */
export const ODD = [3, 5, 7, 11, 13, 17, 19, 23].map((p) => ({
  ...load(`adams-novikov-${p}`),
  path: `/ext/odd/${p}/`,
}));
/** The printed tables over ℝ (Belmont–Isaksen). */
export const REAL = load("motivic-r-belmont-isaksen");
/** The rho-Bockstein differentials by degree, computed by scripts/tables/ext_motivic_r.py. */
export const REAL_COMPUTED = load("motivic-r-2");
/** The generators of Ext over ℝ with names and products, by the same program. */
export const REAL_CLASSES = load("motivic-r-generators-2");
/** The Adams differentials over ℝ, the last page and what it says about the groups (scripts/tables/ext_motivic_r_adams.py). */
export const REAL_ADAMS = load("motivic-r-adams-2");
/** The part of the negative cone in Ext over C₂ (scripts/tables/ext_c2.py), and the printed tables of Guillou and Isaksen about it. */
export const C2_CONE = load("c2-2");
export const C2_PRINTED = load("c2-guillou-isaksen");
export const C2_ADAMS = load("c2-adams-2");
/** The printed differentials and hidden extensions over ℂ to its `last_stem`, and what follows (scripts/tables/ext_motivic_c_adams.py). */
export const C_ADAMS = load("motivic-c-adams-2");
/** The files under /data/ext/, by the page they belong to. */
export const EXT_FILES = {
  "/ext/classical/": "names-c-2.json",
  "/ext/motivic-c/": "names-c-2.json",
  "/ext/large/": "large-2.json",
  "/ext/motivic-r/": "motivic-r-belmont-isaksen.json",
  "/ext/motivic-r/classes/": "motivic-r-generators-2.json",
  "/ext/c2/": "c2-2.json",
  "/ext/c2/tables/": "c2-guillou-isaksen.json",
  ...Object.fromEntries(ODD.map((t) => [t.path, `adams-novikov-${t.prime}.json`])),
  ...Object.fromEntries(
    [
      ["", "2"],
      ["2/", "cofibre-2"],
      ["eta/", "cofibre-eta"],
      ["nu/", "cofibre-nu"],
    ].flatMap(([p, f]) => ["", "higher/"].map((h) => [`/ext/mod-tau/${p}${h}`, `mod-tau-${f}.json`])),
  ),
};
/** Bounds from differentials of every length (scripts/tables/ext_bounds.py, research/stem-bounds.md): the atlas's conclusion. */
const BOUNDS = load("stem-bounds-2");
const sharper = new Map(BOUNDS.rows.map(([stem, , , bound]) => [stem, bound]));
/** The same bounds before tmf is used: what the page says about single differentials is about these. */
export const BOUND_WITHOUT_TMF = new Map(BOUNDS.rows.map(([stem, , bound]) => [stem, bound]));
export const BOUND_STEMS = [BOUNDS.rows[0][0], BOUNDS.rows.at(-1)[0]];
/** Ranges for the order from the data set of Lin, Wang and Xu (scripts/tables/ext_published_ranges.py): stem -> exponents [at least, at most]. */
export const RANGES = new Map(load("stem-ranges-lwx-2").rows.map(([stem, low, high]) => [stem, [low, high]]));
for (const [stem, [low, high]] of RANGES)
  if (low > high || high > sharper.get(stem)) throw new Error(`ext: the range of stem ${stem}`);
/** "exactly 2⁵ elements", "between 2⁶ and 2⁷ elements" or "at most 2⁸ elements" for a stem of RANGES. */
export function rangeText(stem) {
  const [low, high] = RANGES.get(stem);
  if (low === high) return `exactly ${powerOf2(low)} elements`;
  return low ? `between ${powerOf2(low)} and ${powerOf2(high)} elements` : `at most ${powerOf2(high)} elements`;
}
/** What the program that made the large table costs, by stem. */
export const TIMING = load("cmot-timing");
export const NOVIKOV_TIMING = load("algnov-timing");
export const EXT = {
  classical: { path: "/ext/classical/", classes: classical },
  motivic: { path: "/ext/motivic-c/", classes: overC },
};
/** The parts the charts are drawn in: first and last stem. */
export const PARTS = [0, 1, 2].map((i) => [i * 32, Math.min(LAST_STEM, i * 32 + 31)]);
/** The cofibre of τ with its differentials (scripts/tables/mod_tau_tables.py). The file has one stem more than the page: what hits the last one. */
const T = load("mod-tau-2");
if (T.last_stem !== LAST_STEM + 1) throw new Error("ext: the table modulo τ does not end one stem after the names");
/** With that stem, where the classes over ℂ have no published names. */
const oneMore = classesOverC(CSV, NAMES.rows, T.last_stem).filter((c) => c.stem > LAST_STEM);
export const MOD_TAU = {
  ...T,
  path: "/ext/mod-tau/",
  last: T.last_stem - 1,
  classes: classesModTau(T, [...overC, ...oneMore]),
};
/** The cofibres of 2, η and ν modulo τ, on the same stems. */
export const SMALL = [
  ["2", "2"],
  ["eta", "η"],
  ["nu", "ν"],
].map(([slug, name]) => {
  const t = load(`mod-tau-cofibre-${slug}`);
  if (t.last_stem !== T.last_stem) throw new Error("ext: the tables modulo τ have different ranges");
  return { ...t, name, path: `${MOD_TAU.path}${slug}/`, last: MOD_TAU.last, classes: classesSmall(t, MOD_TAU.classes) };
});
export const LARGE = {
  ...L,
  path: "/ext/large/",
  stems: new Map(
    L.rows.map(([stem, e2, e3, torsion]) => [stem, { stem, e2, e3, torsion, bound: sharper.get(stem) ?? e3 }]),
  ),
};
/** Its classical classes (the free part at τ = 1) in the complete stems, with the products h₀, h₁, h₂, for the chart. */
export function largeClassical() {
  const [head, ...lines] = CSV.trim().split("\n");
  const at = Object.fromEntries(head.split(",").map((c, i) => [c, i]));
  const cs = [];
  const index = new Map();
  for (const line of lines) {
    const r = line.split(",");
    if (r[at.tau_torsion] !== "" || +r[at.stem] > L.complete_to_stem.classical) continue;
    index.set(`${r[at.stem]},${r[at.filtration]},${r[at.index]}`, cs.length);
    cs.push({ i: cs.length, stem: +r[at.stem], f: +r[at.filtration], w: null, kill: null, r });
  }
  for (const c of cs) {
    c.h = [0, 1, 3].map((d, i) =>
      (c.r[at[`h${i}`]] || "")
        .split("+")
        .map((t) => index.get(`${c.stem + d},${c.f + 1},${t.split("*").pop()}`))
        .filter((t) => t !== undefined)
        .map((t) => [t, 0]),
    );
    delete c.r;
  }
  return cs;
}
/** What becomes of a class over ℂ on the way to E∞, by `key`: { d: [{ r, from, to, w }], hit: the same }, where d_r of the sum of the classes `from` is the
 * class `to`, each times its power of τ in the weight w, and so for the multiples by τ below. */
export const FATE = new Map();
{
  const at = new Map(overC.map((c) => [c.key, c]));
  const of = (c) => FATE.get(c.key) ?? FATE.set(c.key, { d: [], hit: [] }).get(c.key);
  for (const [xs, r, y, w] of C_ADAMS.moved) {
    const e = { r, from: xs.map((x) => at.get(x.join())), to: at.get(y.join()), w };
    for (const c of e.from) of(c).d.push(e);
    of(e.to).hit.push(e);
  }
}
export const inStem = (table, k) => table.classes.filter((c) => c.stem === k);

/** "2⁴", and "1" for 2⁰ */
export const powerOf2 = (n) => (n ? `2${n > 1 ? supNum(n) : ""}` : "1");
/** A class by its name, else by its place. */
export const className = (c) => esc(c.label ?? `(${[c.stem, c.f, c.w].filter((x) => x !== null).join(", ")})`);

/** The k-th stable stem in plain text as the atlas has it (a proved value that is finite at 2); null if it has none. */
export function stemGroup(k) {
  const cell = STEM_CELLS.get(k);
  if (!cell) return null;
  for (const v of cellValues(cell, GS.bases, BASE_LOC))
    if (v.x.status === "proved" && (v.key === "Z" || v.key === "completion:2") && twoLength(v.x.plain) !== null)
      return v.x.plain;
  return null;
}
/** The length of its 2-primary part. */
export const stemLength = (k) => twoLength(stemGroup(k) ?? "");
