// The words and marks the grid and the drawer use for a value's status, origin and localization.

import { concludedHere } from "./grid-core.js";

// announced (SPEC §2.2.1): stated without a published proof
export const GLYPH = { proved: "✓", announced: "✓*", conditional: "◐", conjecture: "◇", open_unknown: "?" };
/** The mark of a value concluded here (SPEC §13.43): "therefore". */
export const OWN = "∴";
export const STATUS_LABEL = {
  proved: "proved in the literature",
  announced: "announced (no proof published)",
  conditional: "conditional",
  conjecture: "conjecture",
  open_unknown: "open / unknown",
};
/** A value's status in words; one concluded here is stated by no source read (SPEC §13.43). */
export const statusWords = (v) => (concludedHere(v) ? "concluded here from the sources cited" : STATUS_LABEL[v.st]);
export const ORIGIN = {
  entry: "entry",
  table: "table",
  family: "family",
  rule_iso: "isomorphism rule",
  rule_sum: "direct-sum rule",
  rule_vanishing: "vanishing rule",
  transport: "carried over from another atlas or base",
};
const DERIVED = {
  evaluation: "value on the base, from the sheaf by a cited evaluation",
  formal: "sections of the sheaf over the base (not evaluated further)",
  constant: "constant sheaf: same group over every base",
  zero: "zero sheaf",
};
/** How a value was derived, or undefined. An atlas without sheaves (classical, C₂, étale) has no "zero sheaf" (UX review
 *  2026-12-06). */
export const derivedWords = (d, levels) =>
  d === "zero" && !levels.includes("sheaf") ? "zero (a vanishing statement)" : DERIVED[d];

/** The mark a localized value carries before it where it stands beside a group ("⊗ℚ: K…", UX review 2026-12-06). */
export const valueMark = (lz) => (lz.k === "rationalization" ? "⊗ℚ" : lz.m);

/** The glyph of a value: its status, after ↔ where it was carried over. */
export const glyphText = (v) => (v.o === "transport" ? "↔" : "") + (concludedHere(v) ? OWN : GLYPH[v.st]);

/** The hypotheses on the base an item needs and the base shown lacks (π_{6,4}(S^{3,2}) = ℤ/3 needs char ≠ 2 and k
 *  nonreal; UX review 2026-12-06), in words; "" for none. */
export const hypWords = (D, v) => (v.rq || []).map((r) => D.req?.[r]?.[1] || r).join(", ");
