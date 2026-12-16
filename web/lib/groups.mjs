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
  const s = ["th", "st", "nd", "rd"];
  const v = n % 100;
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
  const local = [...seen.values()]
    .filter((v) => v.key !== "Z" && v.key !== "Q")
    .sort((p, q) => at(p) - at(q) || p.key.localeCompare(q.key));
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

export const CYCLIC = /^\s*\\mathbb\{Z\}\/(\d+)\s*$/;
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
/** 1365 -> [3, 5, 7, 13]; 72 -> [8, 9]: the prime powers of n, in increasing order of the prime. */
export function primePowers(n) {
  const out = [];
  for (let p = 2; n > 1; p++) {
    if (p * p > n) {
      out.push(n);
      break;
    }
    let q = 1;
    while (n % p === 0) {
      n /= p;
      q *= p;
    }
    if (q > 1) out.push(q);
  }
  return out;
}
/**
 * Where several results each bound an open group from below by a cyclic group at one prime (Toda's α families: ℤ/3, ℤ/5,
 * ℤ/7, ℤ/13 in π₂₆(S²)), the bound they give together (audit B2, 2026-12-08). An abelian group with elements of orders
 * a and b has one of order lcm(a, b), so it contains ℤ/N, N the lcm of the orders; ℤ/N ≅ ⊕ ℤ/q over the prime powers q
 * of N. Only the open values ("?") without a localization or a hypothesis on the base and level, of abelian groups, and only
 * when the shown value is one of them. Returns null unless two or more bounds combine to a group larger than each; else
 * { latex: "\mathbb{Z}/N", parts: "\mathbb{Z}/q₁\oplus…", by: [the items, as each value names its origin] }.
 */
export function combinedBound(cell, base, level = "sections") {
  const s = cell.view?.[level]?.[base];
  if (!s) return null;
  // a value that needs a hypothesis on the base (char ≠ 2, …) is left out: the bound would hold only under it
  const open = (c) =>
    c &&
    !c.localization &&
    c.status === "open_unknown" &&
    String(c.plain).trim() === "?" &&
    c.group_kind === "abelian" &&
    !(c.hypotheses || []).length;
  if (!open(cell.cands[s.c])) return null;
  const orders = [];
  const by = [];
  for (const x of [s, ...(s.others || [])]) {
    const c = cell.cands[x.c];
    if (!open(c)) continue;
    for (const g of c.bounds?.contains || []) {
      const m = CYCLIC.exec(g);
      if (!m || +m[1] < 2) continue;
      orders.push(+m[1]);
      const id = c.via || c.origin_id;
      if (!by.includes(id)) by.push(id);
    }
  }
  if (orders.length < 2) return null;
  const n = orders.reduce((a, b) => (a / gcd(a, b)) * b);
  if (n === Math.max(...orders)) return null;
  return {
    latex: `\\mathbb{Z}/${n}`,
    parts: primePowers(n)
      .map((q) => `\\mathbb{Z}/${q}`)
      .join("\\oplus"),
    by,
  };
}

/** A value's own bounds with what a combined bound (combinedBound) took over left out: its cyclic "contains", and its note
 *  when nothing else of it is left (the note of a ℤ/3 bound does not describe ℤ/1365). */
export function absorbed(bounds, cb) {
  if (!cb || !bounds) return bounds;
  const contains = (bounds.contains || []).filter((g) => !CYCLIC.test(g));
  const rest = bounds.nonzero || contains.length || bounds.surjects_onto?.length;
  return { ...bounds, contains, ...(rest ? {} : { note: undefined }) };
}

/** A group's TeX as the plain-text form people type into a search box: `\pi_{9,5}(S^{6,3})` -> `pi_{9,5}(S^{6,3})`,
 *  `\pi^s_{86}` -> `pi^s_{86}`, `\pi_{0,0}(\mathbb{1})` -> `pi_{0,0}(1)`; no backslash is left. */
export function asciiTex(tex) {
  return String(tex)
    .replace(/\\(?:mathbb|mathbf|mathrm|mathcal|operatorname)\{([^{}]*)\}/g, "$1")
    .replace(/\\[,;:! ]/g, " ")
    .replace(/\\([A-Za-z]+)/g, "$1")
    .replace(/\s+/g, " ")
    .trim();
}

/** A title within `max` characters for a search result (the report of 2026-12-09: 190 titles were over 70): whole, else cut
 *  where a clause ends (", ", " over ", " in ", ": ", never inside brackets), the longest start that fits and keeps at least
 *  25 characters, else the whole title: never cut inside a clause, never an ellipsis (a title over 70 characters is
 *  better than one that loses its claim). The page's heading keeps the whole title. */
export function shortTitle(t, max = 70) {
  if (t.length <= max) return t;
  let depth = 0;
  let cut = -1;
  for (let i = 0; i < max; i++) {
    const c = t[i];
    if ("([{".includes(c)) depth++;
    else if (")]}".includes(c)) depth--;
    else if (
      !depth &&
      i >= 25 &&
      (/^(, |: )/.test(t.slice(i, i + 2)) || /^ (over|in|for|at|and|with|after) /.test(t.slice(i, i + 9)))
    )
      cut = i;
  }
  return cut > 0 ? t.slice(0, cut) : t;
}
