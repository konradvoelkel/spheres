// The orders of the image of J in the stems 4n − 1, by the two rules of Hatcher's Vector Bundles and K-Theory (p. 107).

/** The exponent of the prime p in n. */
export function valuation(p, n) {
  let e = 0;
  for (; n % p === 0; n /= p) e++;
  return e;
}

/** The exponent of the prime p in a_n, the order of the image of J in stem 4n − 1. */
export function exponentInJ(p, n) {
  if (p === 2) return valuation(2, n) + 3;
  return (2 * n) % (p - 1) === 0 ? valuation(p, n) + 1 : 0;
}

const isPrime = (m) => m > 1 && ![...Array(m).keys()].some((d) => d > 1 && d * d <= m && m % d === 0);

/** a_n as [[prime, exponent], …]. A prime p divides a_n only if p − 1 divides 2n. */
export function factorsOfJ(n) {
  const out = [];
  for (let p = 2; p <= 2 * n + 1; p++) if (isPrime(p) && exponentInJ(p, n)) out.push([p, exponentInJ(p, n)]);
  return out;
}
export const orderOfJ = (n) => factorsOfJ(n).reduce((x, [p, e]) => x * p ** e, 1);
