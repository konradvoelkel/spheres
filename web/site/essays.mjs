// The essays of /notes/: longer explanations with a page each (texts in web/content/essays/), and the notes each one draws
// on. The notes stay as captions to the cells and link to their essay.
import { esc } from "../lib/md.mjs";
import { NOTES_BY_ID } from "./bundle.mjs";

export const ESSAYS = [
  {
    slug: "history",
    title: "A history through the papers we use",
    author: "Claude",
    line: "From a wrong zero in 1936 to machine proofs, told through the works the atlas cites, with every source named. Longer than the others.",
    description:
      "The history of homotopy groups of spheres from 1931 to 2026, told through the papers the atlas uses: tables, wrong " +
      "values, corrections, machines.",
    notes: [],
  },
  {
    slug: "why-24",
    title: "Why the third stable stem is ℤ/24",
    line: "A K3 surface shows that 24 is enough, a Bernoulli number that nothing less is.",
    description:
      "Why the third stable homotopy group of spheres has order 24: the K3 surface, the e-invariant and the Bernoulli " +
      "number 1/6.",
    notes: ["k3_and_twenty_four", "k3_of_the_integers", "tmf_and_24"],
  },
  {
    slug: "image-of-j",
    title: "The image of J",
    line: "Where 24, 240, 504, 480, 264 come from, and what is left without them.",
    description:
      "The image of the J-homomorphism in the stable stems: cyclic groups of order 24, 240, 504, 480, 264, and why they " +
      "are denominators of Bernoulli numbers.",
    notes: [
      "image_of_j_orders",
      "bernoulli_denominators",
      "zeta_values_and_j",
      "e8_and_240",
      "real_j_and_mu_family",
      "sphere_of_origin_image_of_j_odd",
      "stem_1_spin",
    ],
  },
  {
    slug: "exotic-spheres",
    title: "Exotic spheres and the stable stems",
    line: "How many smooth structures a sphere has, read off the stems and the zeta function.",
    description:
      "How Kervaire and Milnor count exotic spheres with the stable stems: the 28 smooth 7-spheres, the cokernel of J and " +
      "the Kervaire invariant.",
    notes: ["exotic_spheres_and_zeta", "exotic_spheres_and_coker_j", "kervaire_invariant_one", "arf_invariant_stems_1_2"],
  },
  {
    slug: "hopf-fibrations",
    title: "Hopf fibrations and division algebras",
    line: "ℝ, ℂ, ℍ, 𝕆, the four bundles they give, and why there is no fifth.",
    description:
      "The four Hopf fibrations from the real and complex numbers, quaternions and octonions, why there are no more, " +
      "and how they split the groups of S⁴ and S⁸.",
    notes: [
      "hopf_invariant_linking_number",
      "hopf_fibration_splittings",
      "sphere_s0_unit_reals",
      "sphere_s1_unit_complex",
      "sphere_s2_complex_projective_line",
      "sphere_s3_unit_quaternions",
      "sphere_s4_quaternionic_projective_line",
      "sphere_s7_unit_octonions",
      "sphere_s8_octonionic_projective_line",
    ],
  },
  {
    slug: "exponents",
    title: "Exponents: how large an order can be",
    line: "On a fixed sphere the orders are bounded at each prime; at odd primes the bound is known.",
    description:
      "The largest order of p-torsion in the homotopy groups of a sphere: pⁿ on S²ⁿ⁺¹ at odd primes, and what James and " +
      "Selick prove at 2.",
    notes: [
      "serre_finiteness",
      "first_p_torsion",
      "odd_primary_exponents_p_gt_3",
      "three_primary_exponents",
      "two_primary_exponents_of_odd_spheres",
      "james_two_primary_orders",
    ],
  },
  {
    slug: "why-quadratic-forms",
    title: "Why quadratic forms appear in motivic homotopy theory",
    line: "An orientation is a unit up to squares, and a degree is a sum of orientations.",
    description:
      "Why the degree of a motivic sphere is a quadratic form: units up to squares, one map counted twice, and duality " +
      "on finite schemes.",
    notes: [
      "degree_winding_number_orientation",
      "eta_inverted_sphere",
      "witt_ring_of_finite_fields",
      "motivic_serre_finiteness",
      "bbx_alg_closed_as_over_c",
      "hoyois_sphere_without_a1",
    ],
  },
];
export const essayUrl = (e) => `/notes/${e.slug}/`;
const ESSAY_OF = {};
for (const e of ESSAYS)
  for (const id of e.notes) {
    if (!NOTES_BY_ID[id]) throw new Error(`essay ${e.slug}: there is no note ${id}`);
    if (ESSAY_OF[id]) throw new Error(`note ${id} belongs to two essays`);
    ESSAY_OF[id] = e;
  }
export const essayOf = (id) => ESSAY_OF[id] || null;
/** "Longer: The image of J", under a note that an essay draws on; "" for the others. */
export const essayLink = (id) =>
  ESSAY_OF[id] ? `<p>Longer: <a href="${essayUrl(ESSAY_OF[id])}">${esc(ESSAY_OF[id].title)}</a></p>` : "";
/** The essays that some notes belong to, in the order of the list. */
export const essaysOf = (ids) => ESSAYS.filter((e) => e.notes.some((id) => ids.includes(id)));
