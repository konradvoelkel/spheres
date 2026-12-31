// Wild guesses (a cell's drawer, /open/): what another atlas says at the corresponding cell, as if the map between were an
// isomorphism. A guess is not mathematics, but it never contradicts what the atlas knows of the same group (Konrad,
// 2026-12-16: π₂₇(S⁴) "contains ℤ/1365" and was guessed ℤ/4 ⊕ ℤ/8). Pure; web/build.mjs calls guessFor for every open cell
// and stops when contradiction() finds anything.
import { primePowers } from "./groups.mjs";

const primeOf = (q) => {
  let p = 2;
  while (q % p) p++;
  return p;
};
const desc = (x, y) => y - x;

/** [rank, torsion as prime powers] of a plain group in TeX (0, ℤ, ℤ_p, ℚ, ℤ/n, their powers and ⊕), else null. ℤ_p and ℚ
 *  count as rank 1: they are what a ℤ becomes in a completed or rationalized value. */
export function fgOfTex(latex) {
  const s = String(latex)
    .replace(/\s+/g, "")
    .replace(/\\left|\\right/g, "");
  if (!s) return null;
  let r = 0;
  const t = [];
  for (const part of s.split("\\oplus")) {
    let m;
    if (part === "0") continue;
    if ((m = /^\(?\\mathbb\{[ZQ]\}(?:_\{?\(?\d+\)?\}?)?\)?(?:\^\{?(\d+)\}?)?$/.exec(part))) {
      r += Number(m[1] || 1);
      continue;
    }
    if (
      (m = /^\(?\\mathbb\{Z\}\/\{?(\d+)\}?\)?(?:\^\{?(\d+)\}?)?$/.exec(part)) &&
      +m[1] > 0 &&
      (!m[2] || part.startsWith("("))
    ) {
      for (let k = 0; k < Number(m[2] || 1); k++) t.push(...primePowers(Number(m[1])));
      continue;
    }
    return null;
  }
  return [r, t];
}
const part = (fg, p) => fg[1].filter((q) => q % p === 0).sort(desc);
const primesOf = (...fgs) => new Set(fgs.flatMap((fg) => fg[1].map(primeOf)));
const same = (a, b) => a.length === b.length && a.every((q, i) => q === b[i]);
// p-groups as their orders in decreasing order: A embeds in B, and B maps onto A, exactly when each is at most B's
const covers = (b, a) => a.every((q, i) => q <= (b[i] ?? 1));
const join = (a, b) => Array.from({ length: Math.max(a.length, b.length) }, (_, i) => Math.max(a[i] ?? 1, b[i] ?? 1));

/** TeX of [rank, torsion], the largest orders first at each prime, as the atlas writes its values. `at`: the prime of a
 *  completed base, where a ℤ is ℤ_p. */
export function texOfFg([r, t], at = null) {
  const out = [];
  const z = at ? `\\mathbb{Z}_{${at}}` : "\\mathbb{Z}";
  if (r) out.push(r === 1 ? z : at ? `(${z})^{${r}}` : `${z}^{${r}}`);
  for (const p of [...primesOf([0, t])].sort((x, y) => x - y)) {
    const n = new Map();
    for (const q of part([0, t], p)) n.set(q, (n.get(q) || 0) + 1);
    for (const [q, k] of n) out.push(k === 1 ? `\\mathbb{Z}/${q}` : `(\\mathbb{Z}/${q})^{${k}}`);
  }
  return out.join("\\oplus ") || "0";
}

/**
 * What the atlas knows of a cell's group over a base, from every value and bound recorded there, the exponent rules and
 * the proved suspensions. at: the prime when the base itself means a p-primary part (then only that part counts);
 * exact: p -> its p-primary part; rank; contains, onto: groups it contains or maps onto; exponents: [primes, e]; nonzero;
 * orders: [p, least, greatest log_p of the order of the p-primary torsion];
 * opaque: facts in a form that cannot be compared with a guess (sheaves, K-groups); bounds: those of them that are
 * bounds.
 * `primeAt(base)`: the prime p of a base that is the p-primary part of the others, else null.
 */
export function factsOf(cell, base, primeAt) {
  const at = primeAt(base);
  const f = {
    at,
    exact: new Map(),
    rank: null,
    contains: [],
    onto: [],
    exponents: [],
    nonzero: false,
    orders: [],
    opaque: [],
    bounds: new Set(),
  };
  const exact = (p, fg) => {
    f.exact.set(p, part(fg, p));
    f.rank ??= fg[0];
  };
  const bound = (list, latex, p) => {
    const fg = fgOfTex(latex);
    if (!fg) {
      f.opaque.push(latex);
      f.bounds.add(latex);
    } else list.push([fg[0], p ? part(fg, p) : fg[1]]);
  };
  for (const x of cell.cands || []) {
    // the same base, or one that is this one's p-primary part, or the base whose p-primary part this one is
    let p = null;
    if (!x.bases.includes(base)) {
      const b = x.bases.find((y) => (at ? primeAt(y) === null && y === "integral" : base === "integral" && primeAt(y)));
      if (!b) continue;
      p = at || primeAt(b);
    } else p = at;
    const lz = x.localization;
    if (lz?.eta) continue; // another sphere's group, not a part of this one
    if (x.status === "open_unknown") {
      const q = p || (["completion", "localization"].includes(lz?.kind) ? lz.at : null);
      if (lz && !q) {
        if (x.bounds) f.opaque.push(x.latex);
        continue;
      }
      for (const g of x.bounds?.contains || []) bound(f.contains, g, q);
      for (const g of x.bounds?.surjects_onto || []) bound(f.onto, g, q);
      const o = x.bounds?.order;
      if (o && (!at || at === o.p)) f.orders.push([o.p, o.log_min ?? 0, o.log_max ?? Infinity]);
      if (x.bounds?.nonzero && !(at && !x.bases.includes(base))) f.nonzero = true;
      continue;
    }
    if (x.status !== "proved") continue;
    const fg = fgOfTex(x.latex);
    if (!fg) {
      f.opaque.push(x.latex);
      continue;
    }
    if (lz?.kind === "rationalization") f.rank ??= fg[0];
    else if (lz?.kind === "inversion" && Array.isArray(lz.at))
      continue; // fixed primes inverted (SPEC §2.6): no guess rests on it yet
    else if (lz?.kind === "inversion")
      f.inverted = fg; // equal away from one prime, the characteristic
    else if (p || lz?.at) {
      if (!at || !lz?.at || lz.at === at) exact(p || lz.at, fg);
    }
  }
  for (const k of cell.constraints || []) {
    if (k.e && k.status === "proved" && k.bases.includes(at ? "integral" : base)) f.exponents.push([k.primes, k.e]);
  }
  for (const l of cell.links || []) {
    if (
      !l.map.startsWith("stab") ||
      l.at_base !== base ||
      !l.value ||
      l.value === "?" ||
      l.requires ||
      l.value_localization ||
      l.value_status !== "proved"
    )
      continue;
    const fg = fgOfTex(l.value);
    if (!fg) continue;
    for (const pr of l.props || []) {
      if (pr.status !== "proved" || pr.localization) continue;
      // out: this group maps to the other one; in: the other one maps to this
      if (pr.property === "iso" || (/surjective$/.test(pr.property) && l.dir === "out")) f.onto.push(fg);
      if (pr.property === "iso" || (pr.property === "injective" && l.dir === "in")) f.contains.push(fg);
    }
  }
  return f;
}
const expAt = (f, p) =>
  Math.min(
    Infinity,
    ...f.exponents.filter(([ps]) => ps === "all" || (ps === "odd" ? p > 2 : ps.includes(p))).map(([, e]) => p ** e),
  );

/** Why a group [rank, torsion] cannot be the cell's, given its facts; null when nothing is against it. */
export function contradiction(fg, f) {
  const [r] = fg;
  if (f.rank !== null && r !== f.rank) return `rank ${r}, known ${f.rank}`;
  if (f.nonzero && !r && !fg[1].length) return "0, known to be nonzero";
  const ps = primesOf(fg, ...f.contains, ...f.onto);
  for (const p of f.exact.keys()) ps.add(p);
  let off = 0;
  for (const p of ps) {
    const t = part(fg, p);
    if (f.at && p !== f.at) {
      if (t.length) return `${p}-torsion in a ${f.at}-primary part`;
      continue;
    }
    if (f.exact.has(p) && !same(t, f.exact.get(p)))
      return `${p}-primary part ${t.join("+") || 0}, known ${f.exact.get(p).join("+") || 0}`;
    if (t[0] > expAt(f, p)) return `order ${t[0]}, killed by ${expAt(f, p)}`;
    for (const h of f.contains) if (!covers(t, part(h, p))) return `does not contain ${texOfFg(h)}`;
    for (const h of f.onto)
      if (!covers([...Array(Math.max(0, r - h[0])).fill(Infinity), ...t], part(h, p)))
        return `does not map onto ${texOfFg(h)}`;
  }
  for (const [p, lo, hi] of f.orders) {
    const n = logOf(part(fg, p), p);
    if (n < lo || n > hi) return `${p}-primary torsion of order ${p}^${n}, known ${lo} to ${hi}`;
  }
  for (const h of [...f.contains, ...f.onto]) if (h[0] > r) return `rank ${r}, at least ${h[0]}`;
  if (f.inverted) {
    if (r !== f.inverted[0]) return "rank away from the characteristic";
    for (const p of primesOf(fg, f.inverted)) if (!same(part(fg, p), part(f.inverted, p))) off++;
    if (off > 1) return "differs at two primes from the value away from the characteristic";
  }
  return null;
}

/** log_p of the order of a p-group given by the orders of its cyclic summands. */
const logOf = (t, p) => t.reduce((n, q) => n + Math.round(Math.log(q) / Math.log(p)), 0);

/** A p-group t brought to an order the facts allow: ℤ/p added while it is too small; while it is too large, its largest
 *  summand cut by p where it stays at least `floor` (what the group is known to contain and to map onto). */
function sized(t, p, f, floor) {
  const out = [...t].sort(desc);
  for (const [q, lo, hi] of f.orders) {
    if (q !== p) continue;
    while (logOf(out, p) < lo) out.push(p);
    while (logOf(out, p) > hi) {
      let i = -1;
      out.forEach((x, k) => {
        if (x > 1 && x / p >= (floor[k] ?? 1) && (i < 0 || x >= out[i])) i = k;
      });
      if (i < 0) break; // the facts themselves do not fit together
      out[i] /= p;
    }
  }
  return out.filter((x) => x > 1);
}

/** The group nearest to fg that agrees with the facts: at each prime the known part, or fg's own, cut down to the known
 *  exponent and enlarged by what the group is known to contain and to map onto. */
export function corrected(fg, f) {
  const bounds = [...f.contains, ...f.onto];
  const r = f.rank ?? Math.max(fg[0], ...bounds.map((h) => h[0]));
  const ps = primesOf(fg, ...bounds);
  for (const p of f.exact.keys()) ps.add(p);
  for (const [p] of f.orders) ps.add(p);
  const t = [];
  for (const p of [...ps].sort((x, y) => x - y)) {
    if (f.at && p !== f.at) continue;
    if (f.exact.has(p)) {
      t.push(...f.exact.get(p));
      continue;
    }
    const least = bounds.reduce((a, h) => join(a, part(h, p)), []);
    t.push(
      ...sized(
        join(
          part(fg, p).map((q) => Math.min(q, expAt(f, p))),
          least,
        ),
        p,
        f,
        least,
      ),
    );
  }
  if (f.nonzero && !r && !t.length) t.push(f.at || [2, 3, 5, 7, 11].find((p) => !f.exact.has(p)));
  return [r, t];
}
const anything = (f) =>
  f.rank !== null ||
  f.nonzero ||
  f.orders.length ||
  f.exact.size ||
  f.contains.length ||
  f.onto.length ||
  f.exponents.length ||
  f.inverted;

/**
 * The guess for a cell: { latex, link, how } or null when the atlas knows something here that no guess can be compared
 * with. `links`: the other atlases' values, best first. how: "link" (its value as it is), "corrected" (its value with
 * what is known here put in), "known" (only what is known), "common" (ℤ/2), "bound" (the one group it maps onto or
 * contains, where that cannot be compared with anything).
 */
export function guessOf(links, f) {
  const free = !anything(f) && !f.opaque.length && !f.at;
  const fits = (fg) => fg && !f.opaque.length && !contradiction(fg, f);
  const read = links.map((l) => ({ l, fg: fgOfTex(l.value) }));
  // a value in no comparable form (GW(k), an extension) only where nothing is known to compare it with
  const whole = read.find(({ l, fg }) => !l.value_localization && (fg ? fits(fg) : free));
  if (whole) return { latex: whole.fg && f.at ? texOfFg(whole.fg, f.at) : whole.l.value, link: whole.l, how: "link" };
  if (f.opaque.length) {
    // the one group it maps onto or contains, unless only a part of it (⊗ ℚ, [1/p]) or a formula with a free letter
    const only =
      f.bounds.size === 1 && f.opaque.every((x) => f.bounds.has(x)) && !anything(f) && !f.at && [...f.bounds][0];
    return only && !/\\otimes|\[1\/|[_^]\{?[a-z]|\?/.test(only) ? { latex: only, link: null, how: "bound" } : null;
  }
  const near = read.find(({ l, fg }) => fg && l.value_localization?.kind !== "rationalization");
  const z2 = [0, [2]];
  if (!near && fits(z2)) return { latex: "\\mathbb{Z}/2", link: null, how: "common" };
  const fg = corrected(near ? near.fg : [0, []], f);
  if (contradiction(fg, f)) return null;
  // a value at one prime, or over a completed base, may already be the whole of it
  const asIs = near && texOfFg(fg) === texOfFg(f.at ? [near.fg[0], part(near.fg, f.at)] : near.fg);
  return { latex: texOfFg(fg, f.at), link: near?.l || null, how: asIs ? "link" : near ? "corrected" : "known" };
}
