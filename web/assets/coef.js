// The coefficients view (SPEC §13.15): the groups of a grid with coefficients other than ℤ. Pure, no DOM; shared by the
// browser (app.js), the site build and the Node tests.
//
// A value's structured form `fg` comes from the bundle (scripts/atlas/coefficients.py fg_form): [rank, torsion prime
// powers] or, for a value with p-adic summands, [rank, torsion, primes of the ℤ_p]. Only such explicit finitely generated
// groups are computed from; everything else (GW(k), K^MW_n(k), extensions, `?`) is not.

export const COEFS = ["Z", "Q", "loc", "comp", "inv"];
// Konrad, 2026-12-04: "a toggle to rationalize, localize and complete the groups at primes". The prime matters for these.
export const NEEDS_PRIME = new Set(["loc", "comp"]);

const SUB = "₀₁₂₃₄₅₆₇₈₉";
const sub = (n) => [...String(n)].map((d) => SUB[+d]).join("");

/** The short label of a view: its console button and the mark in a cell. */
export function coefMark(coef, p) {
  return { Z: "ℤ", Q: "ℚ", loc: `ℤ₍${sub(p)}₎`, comp: `∧${sub(p)}`, inv: "[1/p]" }[coef];
}

/** The view in words, for the drawer and screen readers. */
export function coefWords(coef, p) {
  return {
    Z: "integral groups",
    Q: "rationalized: ⊗ ℚ",
    loc: `localized at ${p}: ${tensorWords(coef, p)}`,
    comp: `completed at ${p}: ${tensorWords(coef, p)}`,
    inv: "with the characteristic of the base inverted: ⊗ ℤ[1/p]",
  }[coef];
}

/** The functor alone: ⊗ ℚ, ⊗ ℤ₍₂₎, ⊗ ℤ₂, ⊗ ℤ[1/p]. */
export function tensorWords(coef, p) {
  return { Z: "", Q: "⊗ ℚ", loc: `⊗ ℤ₍${sub(p)}₎`, comp: `⊗ ℤ${sub(p)}`, inv: "⊗ ℤ[1/p]" }[coef];
}

const primeOf = (q) => {
  let p = 2;
  while (q % p) p++;
  return p;
};

/**
 * The group functor applied to an explicit integral group, or null where the atlas does not compute (SPEC §13.15):
 * ⊗ℚ kills torsion; ⊗ℤ_(p) and ⊗ℤ_p (= p-completion for finitely generated groups) keep the p-primary torsion;
 * [1/char] inverts the characteristic the base fixes (`ch`: [exact, atLeast], exact 1 for characteristic 0).
 * Result: {ring, r, t} with ring "Z", "Q", "Z_(p)", "Z_p", "Z[1/c]" (c a prime) or "Z[1/p]" (p unknown), r the rank
 * of the free part over that ring and t the torsion prime powers.
 */
export function applyCoef(fg, coef, p, ch) {
  if (!fg || (fg[2] && fg[2].length)) return null; // not explicit, or not integral
  const [r, t] = fg;
  const pp = (q) => q % p === 0;
  switch (coef) {
    case "Z":
      return { ring: "Z", r, t: [...t] };
    case "Q":
      return { ring: "Q", r, t: [] };
    case "loc":
      return { ring: `Z_(${p})`, r, t: t.filter(pp) };
    case "comp":
      return { ring: `Z_${p}`, r, t: t.filter(pp) };
    case "inv": {
      if (!ch) return null; // the base does not fix its characteristic
      const [exact, atLeast] = ch;
      if (exact === 1) return { ring: "Z", r, t: [...t] }; // characteristic 0: nothing is inverted
      if (exact) return { ring: `Z[1/${exact}]`, r, t: t.filter((q) => q % exact) };
      if (t.some((q) => primeOf(q) >= atLeast)) return null; // depends on which prime p is
      return { ring: "Z[1/p]", r, t: [...t] };
    }
    default:
      return null;
  }
}

/** Why applyCoef gave nothing, in words (the drawer). */
export function whyNot(fg, coef, ch) {
  if (!fg)
    return "the integral value is not a finitely generated group given explicitly, so the atlas computes nothing";
  if (fg[2] && fg[2].length) return "the value is not integral";
  if (coef === "inv" && !ch) return "the base does not fix its characteristic";
  if (coef === "inv") return "the answer depends on which prime the characteristic is";
  return "nothing to compute";
}

/** Invariant factors n₁ | n₂ | … of a finite group given by its prime powers. */
export function invariantFactors(t) {
  const byP = new Map();
  for (const q of t) {
    const p = primeOf(q);
    if (!byP.has(p)) byP.set(p, []);
    byP.get(p).push(q);
  }
  for (const qs of byP.values()) qs.sort((a, b) => b - a);
  const n = Math.max(0, ...[...byP.values()].map((qs) => qs.length));
  const out = [];
  for (let i = 0; i < n; i++) out.push([...byP.values()].reduce((m, qs) => m * (qs[i] || 1), 1));
  return out.reverse();
}

const RING_HTML = { Z: "ℤ", Q: "ℚ" };
function ringHtml(ring) {
  if (RING_HTML[ring]) return RING_HTML[ring];
  let m = /^Z_\((\d+)\)$/.exec(ring);
  if (m) return `ℤ<sub>(${m[1]})</sub>`;
  m = /^Z_(\d+)$/.exec(ring);
  if (m) return `ℤ<sub>${m[1]}</sub>`;
  m = /^Z\[1\/(\w+)\]$/.exec(ring);
  if (m) return `ℤ[1/${m[1]}]`;
  throw new Error(`ring ${ring}`);
}
const power = (base, k, paren) => (k === 1 ? base : `${paren ? `(${base})` : base}<sup>${k}</sup>`);

/** A computed group as HTML (numbers and fixed symbols only, nothing from the data): ℤ₂ ⊕ ℤ/8, (ℤ/2)², ℚ, 0. */
export function groupHtml(g) {
  const parts = [];
  if (g.r) parts.push(power(ringHtml(g.ring), g.r, false));
  const inv = invariantFactors(g.t);
  for (let i = 0; i < inv.length;) {
    let j = i;
    while (j < inv.length && inv[j] === inv[i]) j++;
    parts.push(power(`ℤ/${inv[i]}`, j - i, true));
    i = j;
  }
  return parts.length ? parts.join(" ⊕ ") : "0";
}

/** The computed group as a structured form, to compare with a proved value's (the W068 rule). */
export function asFg(g, coef, p) {
  const t = [...g.t].sort((a, b) => a - b);
  if (coef === "comp") return [0, t, Array(g.r).fill(p)];
  return [g.r, t, []];
}

const sameFg = (a, b) =>
  a[0] === b[0] &&
  JSON.stringify([...a[1]].sort((x, y) => x - y)) === JSON.stringify([...b[1]].sort((x, y) => x - y)) &&
  JSON.stringify([...(a[2] || [])].sort()) === JSON.stringify([...(b[2] || [])].sort());

/** Does a value's localization mark (lz, web/site/console.mjs locMark: k "completion" | "inversion" | "rationalization",
 *  at) say it is proved for this view? */
export function markMatches(lz, coef, p) {
  if (!lz) return false;
  // a value completed at p and η is not a value of the ∧ₚ view (SPEC §13.29)
  if (coef === "comp") return lz.k === "completion" && lz.at === p && !lz.eta;
  // the view with the characteristic inverted; fixed primes inverted (SPEC §13.41) are not that view
  if (coef === "inv") return lz.k === "inversion" && !Array.isArray(lz.at);
  if (coef === "Q") return lz.k === "rationalization";
  return false; // no data marker for ⊗ℤ_(p) (yet)
}

/**
 * What a cell shows in a coefficients view (SPEC §13.15), from its variant (main value v and the others v.al):
 *  - {kind: "proved", x, computed?, warn}: a value proved for this localization (marker matches); `warn` when the atlas's
 *    own computation from the integral value disagrees with it;
 *  - {kind: "computed", x (the integral value it comes from), g}: computed by the atlas from an explicit integral value;
 *  - {kind: "none", x, why}: nothing computed; the integral (or best) value is shown, with the reason.
 * In the integral view, null.
 */
export function coefView(v, coef, p, ch) {
  if (!v || coef === "Z") return null;
  const all = [v, ...(v.al || [])];
  const integral = all.find((x) => !x.lz) || null;
  const g = integral ? applyCoef(integral.fg, coef, p, ch) : null;
  const proved = all.filter((x) => markMatches(x.lz, coef, p));
  if (proved.length) {
    const x = proved[0];
    const warn = !!(g && proved.some((y) => y.fg && !sameFg(asFg(g, coef, p), y.fg)));
    return { kind: "proved", x, computed: g, from: integral, warn };
  }
  if (g) return { kind: "computed", x: integral, g };
  if (integral) return { kind: "none", x: integral, why: whyNot(integral.fg, coef, ch) };
  // No integral value: a value localized otherwise (2-complete, say) is not shown as if it were one; the cell shows
  // nothing in this view (Konrad, 2026-12-06: a grey (ℤ/2)² under ℚ "doesn't make sense").
  const loc = all.find((x) => x.lz);
  return {
    kind: "none",
    x: null,
    why: loc
      ? `the cell has no integral value, only a ${(loc.lz.w || "localized value").split(/[:,]/)[0]}`
      : "no integral value is known here",
  };
}
