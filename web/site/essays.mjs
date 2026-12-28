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
    notes: [
      "exotic_spheres_and_zeta",
      "exotic_spheres_and_coker_j",
      "kervaire_invariant_one",
      "arf_invariant_stems_1_2",
    ],
  },
  {
    slug: "hopf-fibrations",
    technique: "hopf_fiber_sequences", // its page links here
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
    slug: "the-part-that-repeats",
    title: "The part that repeats",
    line: "On every sphere a part of the homotopy groups is periodic, and this part is completely known.",
    description:
      "The periodic part of the homotopy groups of each odd sphere and of SU(n), after Mahowald, Thompson and Davis, " +
      "held against our tables.",
    notes: [],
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
  {
    slug: "what-a-weight-is",
    title: "What a weight is",
    line: "Why motivic spheres have two indices, what the second one counts, and how to translate between papers.",
    description:
      "The weight of a motivic sphere counts its punctured lines. One cell of the atlas, the Hopf map ν, written in the " +
      "indexings of eight conventions.",
    notes: [],
  },
  {
    slug: "what-tau-is",
    title: "What τ is",
    line: "Invert τ and motivic stems over ℂ become topology; set it to zero and they become algebra.",
    description:
      "Why ℂ-motivic stable stems are classical stems with weights and τ-torsion, why the cofibre of τ is algebraic, and " +
      "how that computes stems.",
    notes: [],
  },
  {
    slug: "reading-an-ext-chart",
    title: "How to read an Ext chart",
    line: "Circles, lines, differentials and a hidden product, worked through on the classical chart in stems 0 to 20.",
    description:
      "What the circles and lines of an Adams chart mean, how differentials remove circles, and how the 2-primary stable " +
      "stems 0 to 20 are read off.",
    notes: ["two_primary_outside_j_to_stem_20"],
  },
  {
    slug: "maps-between-the-atlases",
    title: "The maps between the atlases",
    line: "What the maps do to the Hopf map η, and what a map can and cannot prove about a cell.",
    description:
      "Complex and real points, fixed points, stabilization and completion applied to η, and what each kind of map proves " +
      "about a cell of the atlas.",
    notes: ["bredon_fixed_and_underlying_images", "bredon_two_cases_from_araki_iriye"],
  },
  {
    slug: "the-base-field",
    title: "The base field as a parameter",
    line: "What the first stable stems of motivic spheres look like over ℂ, ℝ, finite fields, ℚ₅ and ℚ, and why.",
    description:
      "Motivic stable stems change with the base field: ν and the classical η stay, units and symbols multiply them. Three " +
      "groups over five fields.",
    notes: ["beyond_real_closed_fields", "beyond_characteristic_p_at_p", "beyond_number_rings_localized"],
  },
  {
    slug: "homotopy-sheaves",
    title: "Why unstable motivic homotopy groups are sheaves",
    line: "A motivic sphere is tested on families of points, and from π₁ on it is enough to test on fields.",
    description:
      "What a cell of the unstable motivic atlas is: homotopy sheaves, contractions, strong and strict 𝔸¹-invariance, and " +
      "why fields suffice.",
    notes: [],
  },
  {
    slug: "eta-is-not-nilpotent",
    title: "η is not nilpotent",
    line: "In topology η⁴ = 0. Over every field all powers of the motivic η are nonzero, because 1 has odd rank.",
    description:
      "Why no power of the motivic Hopf map η vanishes over any field, what the Witt ring has to do with it, " +
      "and what is left when η is inverted.",
    notes: ["beyond_eta_periodic_stems", "beyond_eta_periodic_z_half", "unstable_null_hopf_relations"],
  },
  {
    slug: "from-unstable-to-stable",
    title: "From unstable to stable",
    line: "How the groups of a stem settle as the sphere grows, followed in stem 7 from S² to S⁹.",
    description:
      "The Freudenthal range, the EHP sequence at 2 and at odd primes, spheres of origin, stem 7 step by step, " +
      "and the motivic stable range.",
    notes: ["kahn_priddy_stems_from_rp_infinity"],
  },
  {
    slug: "braids",
    title: "Braids and the homotopy groups of S²",
    line: "Every element of πₖ(S²) is a braid that falls apart when a strand is removed. For η it closes to the Borromean rings.",
    description:
      "How Brunnian braids on the sphere give the homotopy groups of S², why the Hopf map is the Borromean rings, and how " +
      "braids build the spectrum of 𝔽₂.",
    notes: [],
  },
  {
    slug: "families-of-maps",
    title: "Families of maps, and one point",
    line: "Which elements a point can trace while a sphere is mapped to itself, and why gauge groups come in 6, 8 or 16 kinds.",
    description:
      "Gottlieb groups of spheres, checked against the tables of the atlas, and the numbers 12, 24, 40, 60 and 120 behind " +
      "gauge groups over the 4-sphere.",
    notes: [],
  },
  {
    slug: "a-logarithm-for-units",
    title: "A logarithm for units",
    line: "It kills Eisenstein series and multiplies the discriminant by 2073: Rezk's logarithm, with an example by hand.",
    description:
      "Rezk's logarithm from the units of a ring spectrum, on K-theory and on modular forms: Euler factors that nobody put " +
      "in, computed by hand.",
    notes: [],
  },
  {
    slug: "spheres-from-discs",
    title: "Exotic spheres from families of discs",
    line: "How an exotic sphere is glued, what two of its points know, and what it does to the symmetries of other manifolds.",
    description:
      "The Gromoll filtration, a Toda bracket that makes exotic spheres, mapping class groups read off from the stable " +
      "stems, and the exception in dimension 23.",
    notes: [],
  },
  {
    slug: "stretching-spheres",
    title: "How far must a sphere stretch?",
    line: "Hopf invariant d² costs only a stretching of about √d, and η can shrink all volumes from some dimension on. For the third stem this is open.",
    description:
      "The size of a homotopy class: Lipschitz constants and the Hopf invariant, " +
      "maps that shrink volumes, and how long a contraction takes.",
    notes: [],
  },
  {
    slug: "polynomial-maps",
    title: "Which maps between spheres are polynomial?",
    line: "Real polynomials miss the suspension of the Hopf map, complex ones reach every class. For η the matrix can be written down.",
    description:
      "Real, complex and holomorphic representatives of homotopy classes of spheres, with an explicit integral matrix " +
      "for the generator of π₄(S³).",
    notes: [],
  },
  {
    slug: "combing-spheres",
    title: "Combing a sphere over a field",
    line: "The hairy ball theorem fails over ℂ, over the 2-adic numbers and over finite fields. What counts is how many squares add up to −1.",
    description:
      "Vector fields without zeros on the sphere x² + y² + z² = 1 over other fields, " +
      "and why vector fields on real spheres are elements of a stem with symmetry.",
    notes: [],
  },
  {
    slug: "stems-in-physics",
    title: "Stems in physics",
    line: "Phases of matter see η and η², a string on the three-sphere sees ν: what is theorem, what is conjecture, what is physical argument.",
    description:
      "Why physicists find the groups Z/2, Z/16 and Z/24: phases of matter and the Anderson dual of the sphere, " +
      "and a string on S³ with flux k.",
    notes: [],
  },
  {
    slug: "knots",
    title: "Knots and the Steenrod square",
    line: "A knot has a stable homotopy type. Most small knots need only multiplication by 2, the first one that needs η has eight crossings.",
    description:
      "How a knot gives a spectrum, why the torus knot T(3,4) needs the Hopf map η, " +
      "and two knots that only the Steenrod square can tell apart.",
    notes: [],
  },
  {
    slug: "four-manifolds",
    title: "Four-manifolds and the stems",
    line: "The K3 surface is η, a twist of two of them is 12ν, and which intersection forms are possible is a question about maps between spheres.",
    description:
      "The K3 surface is η: how equations on four-manifolds become maps between spheres, " +
      "what this says about the 11/8 conjecture, and a Dehn twist that is 12ν.",
    notes: [],
  },
  {
    slug: "kinds-of-commutativity",
    title: "Kinds of commutativity",
    line: "With a symmetry there is more than one way to be commutative: two for a reflection, five for a quarter turn, and a Catalan number for each cyclic group of prime power order.",
    description:
      "Norms, transfers and four rules: how many kinds of commutative ring spectra there are for a finite group, " +
      "and why Catalan numbers count them.",
    notes: [],
  },
  {
    slug: "prime-ideals",
    title: "The primes of the stable homotopy category",
    line: "Finite complexes have prime ideals as numbers have: a ladder over each prime, two pictures with a symmetry, and one prime that only algebra sees.",
    description:
      "Prime ideals of finite spectra: the ladder over each prime number, the picture for a group with p elements, " +
      "and what is known over a field.",
    notes: [],
  },
  {
    slug: "how-big-are-the-stems",
    title: "How big are the stable stems?",
    line: "Height, width and size of the groups: what is proved, what the tables show, and two conjectures that cannot both be true.",
    description:
      "Bounds for the orders and the number of generators of the stable stems, from Adams to a theorem of 2026, next to " +
      "what our tables show.",
    notes: [],
  },
  {
    slug: "commutators",
    title: "Homotopy groups as commutators",
    line: "Words that become trivial when any letter is removed, modulo the obvious ones: that is πₙ(S²).",
    description:
      "Wu's formula for the homotopy groups of the 2-sphere in a free group, with an element of order 2 in π₄ and one of " +
      "order 3 in π₆.",
    notes: [],
  },
  {
    slug: "permutations",
    title: "Permutations and the first stems",
    line: "A transposition is η, two commuting permutations are η², and a group with 24 elements gives ν.",
    description:
      "How the theorem of Barratt, Priddy and Quillen gives the stable stems 1, 2 and 3 as homology of the symmetric " +
      "group, the alternating group and its double cover.",
    notes: [],
  },
  {
    slug: "degrees-with-symmetry",
    title: "Degrees with symmetry",
    line: "A map that respects a group has one degree for each subgroup. Which lists of numbers occur?",
    description:
      "Degrees of equivariant maps between spheres: congruences for a reflection, a triangle and the icosahedron, " +
      "and a map that no degree sees.",
    notes: [],
  },
  {
    slug: "matrices-over-the-sphere",
    title: "Matrices over the sphere",
    line: "K-theory with stable maps as entries contains the stems once more, and the diffeomorphisms of discs.",
    description:
      "Waldhausen's K-theory of the sphere spectrum: the stable stems as a summand, a new class from the Hopf map, " +
      "and all groups up to degree 18.",
    notes: [],
  },
  {
    slug: "from-the-sphere-to-the-integers",
    title: "From the sphere to the integers",
    line: "Points without an order lead from the stable stems to the integers, and at each step everything dies.",
    description:
      "Symmetric products of spheres: Whitehead's conjecture, proved by Kuhn, the spectra that resolve the stable stems, " +
      "and the way with a finite group acting.",
    notes: [],
  },
  {
    slug: "the-root-invariant",
    title: "The root invariant",
    line: "Projective spaces turn 2 into η, η into ν, ν into σ and σ into σ².",
    description:
      "Mahowald's root invariant: its definition by Lin's theorem, R(2) by hand, the values on powers of 2 and on the " +
      "image of J, and what it has to do with height.",
    notes: [],
  },
  {
    slug: "two-halves-of-zeta",
    title: "The two halves of zeta",
    line: "Zeta at negative numbers gives the image of J, zeta at 3, 5, 7, … the rational motivic stems over ℤ.",
    description:
      "Zeta at negative numbers gives the image of J; its values at 3, 5, 7, … belong to rational motivic stems over " +
      "ℤ. Two theorems and an analogy.",
    notes: [],
  },
  {
    slug: "odd-primes",
    title: "The odd primes",
    line: "Where p-torsion begins, the 3-primary stems 1 to 40 read off one page, and for which p the families exist.",
    description:
      "Why the first p-torsion is in stem 2p-3, how the 3-primary stable stems to 40 are read off one page, and " +
      "for which primes α, β and γ survive.",
    notes: [
      "serre_odd_primes_even_and_odd_spheres",
      "odd_torsion_outside_image_of_j",
      "three_primary_classes_stems_31_80",
    ],
  },
  {
    slug: "toda-brackets",
    title: "Toda brackets",
    line: "What a bracket is, one computed with its indeterminacy, and how brackets name elements and decide extensions.",
    description:
      "The Toda bracket ⟨η,2,η⟩ computed in full, with conventions, and how brackets name elements of the " +
      "stable stems and settle extensions.",
    notes: ["two_primary_outside_j_21_to_28"],
  },
  {
    slug: "the-chromatic-picture",
    title: "The chromatic picture",
    line: "Why torsion in the stems repeats with fixed steps, which heights a class can have, and what the telescope conjecture was about.",
    description:
      "Periodic families in the stable stems, heights and how they are glued, a lowest height for each class at odd " +
      "primes, and the telescope conjecture.",
    notes: ["telescope_conjecture", "nilpotence", "beyond_k2_local_sphere"],
  },
  {
    slug: "kervaire-invariant-one",
    title: "Kervaire invariant one",
    line: "One bit on the stable stems, nonzero in just six dimensions; the last one, 126, rests on a preprint.",
    description:
      "What the Kervaire invariant is, how the Adams filtration shows it, why it is nonzero only in dimensions " +
      "2 to 126, and where the case 126 stands.",
    notes: ["eta_j_family"],
  },
  {
    slug: "the-motivic-sign",
    title: "The sign in motivic commutativity",
    line: "Exchanging two factors 𝔾ₘ gives ε = −⟨−1⟩ instead of −1; the rule for all bidegrees, checked on η².",
    description:
      "Why swapping two punctured lines gives −⟨−1⟩ and not −1, the commutativity rule for motivic stable " +
      "stems, and a check on η² over ℂ and ℝ.",
    notes: [],
  },
  {
    slug: "slices-and-lines",
    title: "Slices and the first lines",
    line: "How the slice filtration computes the first motivic stable stems over a general field.",
    description:
      "The slices of the motivic sphere are motivic cohomology with Adams–Novikov coefficients. What lines 0, 1 " +
      "and 2 see of them, and how 24 becomes 12 · 2.",
    notes: [],
  },
  {
    slug: "vector-bundles",
    title: "Vector bundles and unstable motivic groups",
    line: "Splitting a line off an algebraic vector bundle is a question about the first homotopy sheaves of 𝔸ⁿ∖0.",
    description:
      "How maps into a motivic space classify vector bundles on smooth affine varieties, and why splitting off " +
      "a line needs unstable groups of 𝔸ⁿ∖0.",
    notes: [],
  },
  {
    slug: "bott-periodicity",
    title: "Bott periodicity, classical and algebraic",
    line: "The stable ranges of SU, SO and Sp, and the periods (2,1) of KGL and (8,4) of KQ, read off the tables.",
    description:
      "Where the homotopy groups of SU(n), SO(n), Sp(n) repeat, where they stop, and how the periods 2 and 8 " +
      "become the bidegrees (2,1) and (8,4).",
    notes: [],
  },
  {
    slug: "exceptional-groups",
    title: "The exceptional groups",
    line: "Why their homotopy groups begin with long gaps, and how a fibration over S⁶ gives those of G₂.",
    description:
      "Homotopy groups of G₂ to E₈: rational degrees, the gaps at the start, π₅ to π₉ of G₂ from its fibration " +
      "over S⁶, and the split motivic form.",
    notes: [],
  },
  {
    slug: "c2-and-real-motivic",
    title: "C₂-equivariant and ℝ-motivic",
    line: "In low weights the two atlases agree after completion; above that, the equivariant groups have more.",
    description:
      "How ℝ-motivic and C₂-equivariant stable stems are related: ρ and τ, the range of the isomorphism, the " +
      "negative cone, and how values pass.",
    notes: ["segal_c2_weight_zero_splitting", "beyond_c2_a_torsion_period", "c2_stems_modulo_nilpotents"],
  },
  {
    slug: "segals-conjecture",
    title: "Segal's conjecture in the table",
    line: "The C₂-equivariant stems of weight 0 are the cohomotopy of the infinite projective space.",
    description:
      "Segal's Burnside ring conjecture for the group with two elements, Lin's theorem, and how the C₂-equivariant " +
      "stable stems of weight 0 show it.",
    notes: [],
  },
];
/** The essays in groups, for the list on /notes/; every essay stands in exactly one. */
export const ESSAY_GROUPS = [
  [
    "Reading the atlas",
    [
      "what-a-weight-is",
      "reading-an-ext-chart",
      "maps-between-the-atlases",
      "the-base-field",
      "homotopy-sheaves",
      "the-motivic-sign",
    ],
  ],
  [
    "Why the groups look as they do",
    [
      "why-24",
      "permutations",
      "matrices-over-the-sphere",
      "from-the-sphere-to-the-integers",
      "why-quadratic-forms",
      "eta-is-not-nilpotent",
      "what-tau-is",
      "c2-and-real-motivic",
      "degrees-with-symmetry",
      "kinds-of-commutativity",
      "segals-conjecture",
      "slices-and-lines",
      "from-unstable-to-stable",
      "braids",
      "commutators",
      "families-of-maps",
      "stretching-spheres",
      "polynomial-maps",
      "a-logarithm-for-units",
      "two-halves-of-zeta",
    ],
  ],
  [
    "Classical stems",
    [
      "hopf-fibrations",
      "image-of-j",
      "toda-brackets",
      "odd-primes",
      "exponents",
      "how-big-are-the-stems",
      "the-part-that-repeats",
      "the-chromatic-picture",
      "prime-ideals",
      "the-root-invariant",
    ],
  ],
  [
    "Groups, bundles and manifolds",
    [
      "bott-periodicity",
      "exceptional-groups",
      "vector-bundles",
      "combing-spheres",
      "exotic-spheres",
      "spheres-from-discs",
      "four-manifolds",
      "knots",
      "stems-in-physics",
      "kervaire-invariant-one",
    ],
  ],
].map(([label, slugs]) => [
  label,
  slugs.map((slug) => {
    const e = ESSAYS.find((x) => x.slug === slug);
    if (!e) throw new Error(`essay group ${label}: there is no essay ${slug}`);
    return e;
  }),
]);
{
  const grouped = ESSAY_GROUPS.flatMap(([, es]) => es.map((e) => e.slug));
  const twice = grouped.filter((x, i) => grouped.indexOf(x) !== i);
  const none = ESSAYS.map((e) => e.slug).filter((x) => x !== "history" && !grouped.includes(x));
  if (twice.length || none.length) throw new Error(`essay groups: twice ${twice}, in none ${none}`);
}
const bySlug = (slug, where) => {
  const e = ESSAYS.find((x) => x.slug === slug);
  if (!e) throw new Error(`${where}: there is no essay ${slug}`);
  return e;
};
/** The history stands above the groups: it goes through the same subjects in the order of time. */
export const HISTORY = bySlug("history", "essays");
/** Ways through the essays for readers who come from different places; an essay may be on several. */
export const ESSAY_PATHS = [
  ["From algebraic geometry", ["homotopy-sheaves", "why-quadratic-forms", "the-base-field", "vector-bundles"]],
  ["From topology", ["what-a-weight-is", "what-tau-is", "eta-is-not-nilpotent", "c2-and-real-motivic"]],
  [
    "Classical stems",
    ["reading-an-ext-chart", "toda-brackets", "from-unstable-to-stable", "odd-primes", "the-chromatic-picture"],
  ],
].map(([label, slugs]) => [label, slugs.map((slug) => bySlug(slug, `essay path ${label}`))]);
/** Chapters of the history (their headings) and the essays on the same matter; the links go both ways. */
export const HISTORY_CHAPTERS = [
  ["A zero that lasted fourteen years", ["hopf-fibrations", "stretching-spheres"]],
  ["The path space", ["why-24", "from-unstable-to-stable", "braids", "commutators", "families-of-maps"]],
  [
    "The groups that act",
    [
      "image-of-j",
      "permutations",
      "matrices-over-the-sphere",
      "from-the-sphere-to-the-integers",
      "two-halves-of-zeta",
      "bott-periodicity",
      "exotic-spheres",
      "spheres-from-discs",
    ],
  ],
  ["Tables", ["toda-brackets", "exceptional-groups"]],
  ["One prime at a time", ["odd-primes", "eta-is-not-nilpotent", "exponents"]],
  [
    "Colours",
    [
      "the-chromatic-picture",
      "prime-ideals",
      "a-logarithm-for-units",
      "the-root-invariant",
      "the-part-that-repeats",
      "stems-in-physics",
    ],
  ],
  ["The machine", ["reading-an-ext-chart", "how-big-are-the-stems", "knots"]],
  [
    "An involution enters",
    ["c2-and-real-motivic", "degrees-with-symmetry", "kinds-of-commutativity", "segals-conjecture"],
  ],
  [
    "Spheres over a field",
    [
      "why-quadratic-forms",
      "the-motivic-sign",
      "the-base-field",
      "slices-and-lines",
      "vector-bundles",
      "combing-spheres",
      "polynomial-maps",
      "what-a-weight-is",
      "what-tau-is",
      "maps-between-the-atlases",
    ],
  ],
  ["The quadratic form comes back", ["kervaire-invariant-one", "four-manifolds"]],
  ["What a space is", ["homotopy-sheaves"]],
].map(([label, slugs]) => [label, slugs.map((slug) => bySlug(slug, `history, ${label}`))]);
{
  const told = HISTORY_CHAPTERS.flatMap(([, es]) => es);
  const twice = told.filter((e, i) => told.indexOf(e) !== i).map((e) => e.slug);
  const none = ESSAYS.filter((e) => e !== HISTORY && !told.includes(e)).map((e) => e.slug);
  if (twice.length || none.length) throw new Error(`chapters of the history: twice ${twice}, in none ${none}`);
}
/** The essay after this one in its group, or null. */
export const nextInGroup = (e) => {
  const [label, es] = ESSAY_GROUPS.find(([, xs]) => xs.includes(e)) || [];
  const next = es?.[es.indexOf(e) + 1];
  return next ? [label, next] : null;
};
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
