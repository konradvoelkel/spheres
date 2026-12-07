// The group pages (SEO audit 2026-12-07, item 5): one page per classical sphere S^n and one per stable stem, stating
// each group with its value, status and source. Pure helpers here; web/build.mjs writes the pages.

const SUP_DIGITS = "⁰¹²³⁴⁵⁶⁷⁸⁹";
const SUB_DIGITS = "₀₁₂₃₄₅₆₇₈₉";
/** 10 -> "¹⁰", -1 -> "⁻¹" */
export const supNum = (n) => [...String(n)].map((c) => (c === "-" ? "⁻" : SUP_DIGITS[+c])).join("");
/** 17 -> "₁₇", -1 -> "₋₁" */
export const subNum = (n) => [...String(n)].map((c) => (c === "-" ? "₋" : SUB_DIGITS[+c])).join("");
/** 1 -> "1st", 2 -> "2nd", 11 -> "11th", 23 -> "23rd" */
export function ordinal(n) {
  const s = ["th", "st", "nd", "rd"], v = n % 100;
  return n + (s[(v - 20) % 10] || s[v] || s[0]);
}
/** "the circle" for n = 1, else "the n-sphere". */
export const sphereWords = (n) => (n === 1 ? "the circle" : `the ${n}-sphere`);

/** A localization as a class key: "Z" for none, "Q" for rationalization, "completion:2" and the like otherwise. */
export const locKey = (loc) => (!loc ? "Z" : loc.kind === "rationalization" ? "Q" : `${loc.kind}:${loc.at ?? ""}`);

/**
 * The values a group page shows for one cell of the bundle: per localization class (integral, each prime, rational) the
 * best value the bundle knows on the given bases, in the bundle's order (best first), at the given level.
 *  - an integral value that is proved says it all: it is shown alone;
 *  - otherwise the integral value (if any, open or not), then the values at each prime, by prime, then the rational
 *    value, the last only when no integral value is known (it then says at least that the group is finite or not).
 * baseLoc: base id -> the localization the base itself carries (the 2-primary base), for values that do not name one.
 * Returns [{x, cand, loc, key, base}], x the bundle's shown value (latex, plain, status, verification), cand its
 * candidate (origin, origin_id, root, citations, bounds).
 */
export function cellValues(cell, baseIds, baseLoc = {}, level = "sections") {
  const seen = new Map();
  for (const b of baseIds) {
    const s = cell.view?.[level]?.[b];
    if (!s) continue;
    for (const x of [s, ...(s.others || [])]) {
      const cand = cell.cands[x.c];
      if (!cand) continue;
      const loc = cand.localization || baseLoc[b] || null;
      const key = locKey(loc);
      if (!seen.has(key)) seen.set(key, { x, cand, loc, key, base: b });
    }
  }
  const z = seen.get("Z");
  if (z && z.x.status === "proved") return [z];
  const at = (v) => (Number.isFinite(v.loc?.at) ? v.loc.at : Infinity);
  const local = [...seen.values()].filter((v) => v.key !== "Z" && v.key !== "Q").sort((p, q) => at(p) - at(q) || p.key.localeCompare(q.key));
  const q = seen.get("Q");
  return [...(z ? [z] : []), ...local, ...(q && (!z || z.x.status === "open_unknown") ? [q] : [])];
}

/** A value that says nothing beyond the vanishing range: zero by a vanishing rule, or only rational information. */
export const thinValue = (v) => v.cand.origin === "rule_vanishing" || v.key === "Q";
/** A page whose rows have nothing beyond the vanishing range (Konrad 2026-12-07: noindex, out of the sitemap). */
export const thinPage = (rows) => rows.every((vals) => vals.every(thinValue));

/** How much of a group is known, for a page's summary line: "integral" (proved integral value), "local" (a value at some
 *  prime that is not open), "rational" (only rational), "open" (otherwise: open, conditional, conjectured), "none". */
export function knownKind(vals) {
  if (!vals.length) return "none";
  const z = vals.find((v) => v.key === "Z");
  if (z && z.x.status === "proved") return "integral";
  if (vals.some((v) => v.key !== "Z" && v.key !== "Q" && v.x.status !== "open_unknown")) return "local";
  if (!z && vals.every((v) => v.key === "Q")) return "rational";
  return "open";
}

/**
 * head + as many items as fit, joined by ", ", + tail, at most max characters. Items stop at the first that does not
 * fit (so the list never skips one), and a cut list ends in ", …". Never cuts an item.
 */
export function fitList(head, items, tail, max = 160) {
  let s = head;
  let n = 0;
  for (const it of items) {
    const next = s + (n ? ", " : "") + it;
    const more = n + 1 < items.length ? ", …" : "";
    if ((next + more + tail).length > max) break;
    s = next;
    n++;
  }
  return s + (n < items.length && n ? ", …" : "") + tail;
}
