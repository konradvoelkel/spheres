// Over ℂ the element tables end in a stem. Above it the atlas has a group only where complex realization is an
// isomorphism onto the classical stem completed at 2 (s > 0 and 2w ≤ s + 2, rule `gheorghe_isaksen_tau_local_betti`),
// and there the generators are the lifts of the classical ones at 2.
const powerOfTwo = (n) => Number.isInteger(n) && n > 1 && (n & (n - 1)) === 0;

/** The classical generators (`classical`, those of the stem s) that the group over ℂ in degree (s, w) lifts. */
export function liftedGenerators(s, w, lastRowStem, classical) {
  return s > lastRowStem && 2 * w <= s + 2 ? classical.filter((e) => powerOfTwo(e.order)) : [];
}
