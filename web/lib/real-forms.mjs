// The homotopy groups of a product of compact groups, for /real-forms/ (SPEC §13.59). A group is given as the bundle's `fg`:
// [rank, orders of the cyclic summands, primes p of the summands ℤ_p]. Pure; web/site/pages/real-forms.mjs draws the page.
import { primePowers } from "./groups.mjs";

const orders = (ns) => ns.flatMap((n) => primePowers(n)).filter((n) => n > 1);

export const sumGroups = (gs) => [
  gs.reduce((s, g) => s + g[0], 0),
  gs.flatMap((g) => g[1]),
  gs.flatMap((g) => g[2] ?? []),
];

/** The p-completion of a finitely generated group. */
export const partAt = ([rank, torsion, complete = []], p) => [
  0,
  orders(torsion).filter((n) => n % p === 0),
  [...complete.filter((q) => q === p), ...Array(rank).fill(p)],
];

/** The invariant factors, the largest first: [2, 3, 4] -> [12, 2]. */
export function invariantFactors(torsion) {
  const by = new Map();
  for (const n of orders(torsion)) {
    const p = smallestPrime(n);
    by.set(p, [...(by.get(p) ?? []), n]);
  }
  const out = [];
  for (const ns of by.values()) ns.sort((a, b) => b - a).forEach((n, i) => (out[i] = (out[i] ?? 1) * n));
  return out;
}

const smallestPrime = (n) => {
  for (let p = 2; p * p <= n; p++) if (n % p === 0) return p;
  return n;
};
const power = (x, n) => (n === 1 ? x : `${x}^{${n}}`);
/** LaTeX as the atlas writes a group: ℤ² ⊕ ℤ/12 ⊕ (ℤ/2)². */
export function groupTex([rank, torsion, complete = []]) {
  const parts = rank ? [power("\\mathbb{Z}", rank)] : [];
  for (const p of [...new Set(complete)])
    parts.push(power(`\\mathbb{Z}_{${p}}`, complete.filter((q) => q === p).length));
  const count = new Map();
  for (const n of invariantFactors(torsion)) count.set(n, (count.get(n) ?? 0) + 1);
  for (const [n, k] of count) parts.push(k === 1 ? `\\mathbb{Z}/${n}` : `(\\mathbb{Z}/${n})^{${k}}`);
  return parts.join("\\oplus ") || "0";
}
export const sameGroup = (a, b) => groupTex(a) === groupTex(b);

/**
 * What is known of a direct sum, each summand given as {integral?, 2?, 3?} (groups): {integral} if every summand is known
 * integrally, else the parts at 2 and 3 that are known of every summand, else {}.
 */
export function knownSum(summands) {
  if (summands.every((s) => s.integral)) return { integral: sumGroups(summands.map((s) => s.integral)) };
  const out = {};
  for (const p of [2, 3]) {
    const parts = summands.map((s) => (s.integral ? partAt(s.integral, p) : s[p]));
    if (parts.every(Boolean)) out[p] = sumGroups(parts);
  }
  return out;
}

/** π₁(K) for K = (simply connected × T^circles)/cyclic: ℤ for a circle that the cyclic group embeds in, else cyclic. */
export const fundamentalGroup = ({ circles = 0, quotient = 1 }) => [
  circles,
  circles || quotient === 1 ? [] : [quotient],
];
