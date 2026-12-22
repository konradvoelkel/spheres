// The Ext tables (data/ext/, SPEC §13.38) as the pages use them: the classes, the classes of a stem, the group beside them.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { extClasses, namedByTau, twoLength } from "../lib/ext.mjs";
import { cellValues, supNum } from "../lib/groups.mjs";
import { esc } from "../lib/md.mjs";
import { ROOT } from "./config.mjs";
import { GS } from "./bundle.mjs";
import { BASE_LOC, STEM_CELLS } from "./group-index.mjs";

const load = (name) => JSON.parse(readFileSync(join(ROOT, "data/ext", `${name}.json`), "utf8"));
const C = load("motivic-c-2");
const CL = load("classical-2");
const overC = extClasses(C, load("iwx-motivic-c-e2-2"));
const classical = namedByTau(extClasses(CL, load("iwx-classical-e2-2")), overC);
for (const c of classical) c.over.under = c;

/** The files under /data/ext/, by the page they belong to. */
export const EXT_FILES = { "/ext/classical/": "classical-2.json", "/ext/motivic-c/": "motivic-c-2.json" };
export const EXT = {
  classical: { path: "/ext/classical/", classes: classical, tmax: CL.tmax, complete: CL.complete_to_stem },
  motivic: { path: "/ext/motivic-c/", classes: overC, tmax: C.tmax, complete: C.complete_to_stem },
};
export const LAST_STEM = Math.max(...classical.map((c) => c.stem));
export const inStem = (table, k) => table.classes.filter((c) => c.stem === k);

/** "2⁴", and "1" for 2⁰ */
export const powerOf2 = (n) => (n ? `2${n > 1 ? supNum(n) : ""}` : "1");
/** A class by its name, else by its place. */
export const className = (c) => esc(c.label ?? `(${[c.stem, c.f, c.w].filter((x) => x !== null).join(", ")})`);

/** The length of the 2-primary part of the k-th stable stem as the atlas has it (a proved value); null if it has none. */
export function stemLength(k) {
  const cell = STEM_CELLS.get(k);
  if (!cell) return null;
  for (const v of cellValues(cell, GS.bases, BASE_LOC))
    if (v.x.status === "proved" && (v.key === "Z" || v.key === "completion:2")) {
      const n = twoLength(v.x.plain);
      if (n !== null) return n;
    }
  return null;
}
