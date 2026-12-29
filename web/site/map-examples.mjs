// Worked examples for /maps/: what a map does to a group the reader knows. Every group an example names is listed in
// `cells` with the value the atlas gives it, and the build fails when the two differ; `by` names the items it rests on.
import { atlases, B, cellId } from "./bundle.mjs";
import { itemLink, kindOf } from "./links.mjs";
import { inline } from "../lib/md.mjs";

const cs = (k, plain) => ["classical_stable", {}, { k }, "integral", plain];
const cu = (n, i, plain) => ["classical_unstable", { n }, { i }, "integral", plain];
const su = (n, i, plain) => ["classical_su", { n }, { i }, "integral", plain];
const so = (n, i, plain) => ["classical_so", { n }, { i }, "integral", plain];
const sp = (n, i, plain) => ["classical_sp", { n }, { i }, "integral", plain];
const ex = (n, i, plain) => ["classical_exceptional", { n }, { i }, "integral", plain];
const mu = (p, q, a, b, base, plain) => ["motivic_unstable", { p, q }, { a, b }, base, plain];
const ms = (base, plain) => ["motivic_stable", {}, { s: 0, w: 0 }, base, plain];
const sl = (n, a, b, base, plain) => ["motivic_sl", { n }, { a, b }, base, plain];
const ssp = (n, a, b, base, plain) => ["motivic_sp", { n }, { a, b }, base, plain];
const spin = (n, a, b, base, plain) => ["motivic_spin", { n }, { a, b }, base, plain];
// π^{C₂}_{i+bσ} of a group with its involution
const c2g = (atlas, n, i, b, plain) => [atlas, { n }, { a: i + b, b }, "C2", plain];
const sex = (n, a, b, base, plain) => ["motivic_exceptional", { n }, { a, b }, base, plain];
const C2 = ["c2_stable", {}, { s: 0, w: 0 }, "C2", "Z + pi^s_0"];
const mspec = (e, s, w, base, plain) => ["motivic_spectra", { e }, { s, w }, base, plain];
const spec = (e, k, plain) => ["classical_spectra", { e }, { k }, "integral", plain];
const DEGREE = ["c2_unstable", { p: 4, q: 2 }, { a: 4, b: 2 }, "C2", "(Z)^2"];

export const EXAMPLES = {
  complex_unstable: {
    text:
      "Over $\\mathbb{C}$ the map $\\pi_{6,4}(S^{3,2})=\\mathbb{Z}/12\\to\\pi_6(S^3)=\\mathbb{Z}/12$ is an isomorphism. On " +
      "$\\pi_{p,q}(S^{p,q})=\\mathrm{GW}(\\mathbb{C})=\\mathbb{Z}$ the map is the rank of a form, the degree of a self-map " +
      "of $S^p$.",
    cells: [mu(3, 2, 6, 4, "C", "Z/12"), cu(3, 6, "Z/12"), mu(4, 2, 4, 2, "C", "Z")],
    by: ["pi_6_4_of_s_3_2_c", "complex_realization_morel_diagonal"],
  },
  real_unstable: {
    text:
      "On $\\pi_{3,2}(\\mathbb{A}^2\\smallsetminus0)(\\mathbb{R})=\\mathrm{GW}(\\mathbb{R})=\\mathbb{Z}^2\\to\\pi_1(S^1)=" +
      "\\mathbb{Z}$ the map is the signature. It is onto, and it kills the hyperbolic plane. One weight higher, " +
      "$\\pi_{4,3}=\\mathrm{W}(\\mathbb{R})=\\mathbb{Z}\\to\\mathbb{Z}$ has image $2\\mathbb{Z}$, because $\\eta$ goes to $-2$.",
    cells: [mu(3, 2, 3, 2, "R", "(Z)^2"), mu(3, 2, 4, 3, "R", "Z"), cu(1, 1, "Z")],
    by: ["afw_real_mw_line"],
  },
  c2_unstable_realization: {
    text:
      "$\\mathbb{P}^1=S^{2,1}$ goes to the Riemann sphere with complex conjugation. Its underlying space is $S^2$, and its " +
      "fixed points are the real points, a circle.",
  },
  etale_unstable: {
    text:
      "The identity of $S^{p,q}$ goes to $1\\in\\mathbb{Z}_\\ell=\\pi_p((S^p)^\\wedge_\\ell)$. The weight $q$ is no longer visible. " +
      "Here $\\ell$ is a prime different from the characteristic.",
  },
  stab_motivic: {
    text:
      "For $p-q\\geq2$ and $q\\geq2$ the map $\\pi_{p,q}(S^{p,q})=\\mathrm{GW}(k)\\to\\pi_{0,0}(\\mathbb{1})=\\mathrm{GW}(k)$ is an " +
      "isomorphism: the degree of a self-map is a quadratic form and does not change under suspension.",
    cells: [mu(4, 2, 4, 2, "perfect_field", "GW(perfect_field)"), ms("perfect_field", "GW(perfect_field)")],
    by: ["abh_p1_freudenthal_iso", "morel_stable_zero_line"],
  },
  complex_stable: {
    text:
      "In degree $0$ over $\\mathbb{C}$ the map is the rank, $\\mathrm{GW}(\\mathbb{C})=\\mathbb{Z}\\to\\pi^s_0=\\mathbb{Z}$, an " +
      "isomorphism. In weight $0$ it is an isomorphism in every stem.",
    cells: [ms("C", "Z"), cs(0, "Z")],
    by: ["levine_betti_weight_zero"],
  },
  real_stable: {
    text:
      "In degree $0$ the map is the signature, $\\mathrm{GW}(\\mathbb{R})=\\mathbb{Z}^2\\to\\pi^s_0=\\mathbb{Z}$: the form " +
      "$\\langle1\\rangle$ goes to $1$ and $\\langle-1\\rangle$ to $-1$. What remains after inverting $\\rho\\in\\pi_{-1,-1}$ is " +
      "exactly the classical stable stems (Bachmann, cited below).",
    cells: [ms("R", "(Z)^2"), cs(0, "Z")],
    by: ["afw_real_mw_line"],
  },
  c2_stable_realization: {
    text:
      "In degree $0$ the map $\\mathrm{GW}(\\mathbb{R})\\to A(C_2)$ from the forms over $\\mathbb{R}$ to the Burnside ring is an " +
      "isomorphism. Both groups are $\\mathbb{Z}^2$; rank and signature of a form become the number of points and of fixed " +
      "points of a $C_2$-set.",
    cells: [ms("R", "(Z)^2"), C2],
    by: ["bhs_c2_weight_zero"],
  },
  stab_classical: {
    text:
      "$\\pi_3(S^2)=\\mathbb{Z}\\to\\pi^s_1=\\mathbb{Z}/2$ is onto: the Hopf map has infinite order, its suspension has order $2$. " +
      "$\\pi_6(S^3)=\\mathbb{Z}/12\\to\\pi^s_3=\\mathbb{Z}/24$ is one-to-one with image of index $2$. (The first suspension, to " +
      "$\\pi_7(S^4)$, is one-to-one. The second is one-to-one on classes of Hopf invariant $0$, which suspensions are. " +
      "$\\pi_8(S^5)$ is stable.)",
    cells: [cu(2, 3, "Z"), cs(1, "Z/2"), cu(3, 6, "Z/12"), cu(5, 8, "Z/24"), cs(3, "Z/24")],
    by: ["freudenthal_edge", "hopf_edge_suspension_iso"],
  },
  stab_c2: {
    text:
      "A $C_2$-map $f\\colon S^{4,2}\\to S^{4,2}$ is given by two integers of the same parity, the degree of $f$ and the degree of " +
      "$f$ on the fixed points. Stabilization keeps both, and the pairs form the Burnside ring $A(C_2)=\\pi^{C_2}_{0,0}$.",
    cells: [DEGREE, C2],
    by: ["c2_equivariant_degree"],
  },
  fixed_points_c2_stable: {
    text:
      "On $\\pi^{C_2}_{0,0}=A(C_2)$ the map counts the fixed points of a $C_2$-set: a single point goes to $1$, a free orbit to $0$. " +
      "These are the geometric fixed points, which extend the fixed points of spaces; the group $\\pi^{C_2}_{*,0}$ itself is " +
      "the homotopy of another spectrum, the categorical fixed points.",
    cells: [C2, cs(0, "Z")],
    by: ["c2_equivariant_degree"],
  },
  fixed_points_c2_unstable: {
    text:
      "On $\\pi^{C_2}_{4,2}(S^{4,2})$, the pairs $(\\deg f,\\deg f^{C_2})$ of integers of the same parity, the map to " +
      "$\\pi_2(S^2)=\\mathbb{Z}$ is the second number.",
    cells: [DEGREE],
    by: ["c2_equivariant_degree"],
  },
  underlying_c2_stable: {
    text: "On $\\pi^{C_2}_{0,0}=A(C_2)$ the map counts all points of a $C_2$-set: a single point goes to $1$, a free orbit to $2$.",
    cells: [C2, cs(0, "Z")],
    by: ["c2_equivariant_degree"],
  },
  underlying_c2_unstable: {
    text:
      "On $\\pi^{C_2}_{4,2}(S^{4,2})$, the pairs $(\\deg f,\\deg f^{C_2})$ of integers of the same parity, the map to " +
      "$\\pi_4(S^4)=\\mathbb{Z}$ is the first number.",
    cells: [DEGREE],
    by: ["c2_equivariant_degree"],
  },
  completion: {
    text:
      "$\\pi_6(S^3)=\\mathbb{Z}/12$ becomes $\\mathbb{Z}/4$ for $\\ell=2$, $\\mathbb{Z}/3$ for $\\ell=3$ and $0$ for every other " +
      "$\\ell$. A group $\\mathbb{Z}$ becomes $\\mathbb{Z}_\\ell$.",
    cells: [cu(3, 6, "Z/12")],
    by: ["bousfield_kan_completion"],
  },
  eta_periodization: {
    text:
      "In degree $0$ the map is $\\mathrm{GW}(k)\\to\\mathrm{W}(k)$, forms modulo hyperbolic planes. Over $\\mathbb{C}$ this is " +
      "$\\mathbb{Z}\\to\\mathbb{Z}/2$, the rank modulo $2$.",
    cells: [ms("C", "Z"), ["eta_periodic", {}, { m: 0 }, "C", "Z/2"]],
    by: ["bh_eta_periodic_stem_0"],
  },
  eval_su: {
    text:
      "$\\operatorname{SU}(2)\\to S^3$ is a homeomorphism. $\\pi_5(\\operatorname{SU}(3))=\\mathbb{Z}\\to\\pi_5(S^5)=\\mathbb{Z}$ has " +
      "image $2\\mathbb{Z}$, since the next groups in the exact sequence are $\\pi_4(\\operatorname{SU}(2))=\\mathbb{Z}/2$ and " +
      "$\\pi_4(\\operatorname{SU}(3))=0$.",
    cells: [su(3, 5, "Z"), cu(5, 5, "Z"), su(2, 4, "Z/2"), su(3, 4, "0")],
    by: ["su2_is_s3", "su_fibration"],
  },
  eval_so: {
    text:
      "$\\pi_3(\\operatorname{SO}(3))=\\mathbb{Z}\\to\\pi_3(S^2)=\\mathbb{Z}$ is an isomorphism, since the fibre " +
      "$\\operatorname{SO}(2)$ is a circle. Composed with the covering $S^3\\to\\operatorname{SO}(3)$ it is the Hopf map, up to sign.",
    cells: [so(3, 3, "Z"), cu(2, 3, "Z"), so(2, 3, "0"), so(2, 2, "0")],
    by: ["so_fibration", "spin_cover_sp_iso"],
  },
  eval_sp: {
    text:
      "$\\operatorname{Sp}(1)\\to S^3$ is a homeomorphism. $\\pi_7(\\operatorname{Sp}(2))=\\mathbb{Z}\\to\\pi_7(S^7)=\\mathbb{Z}$ has " +
      "image $12\\mathbb{Z}$, since the next groups in the exact sequence are $\\pi_6(\\operatorname{Sp}(1))=\\mathbb{Z}/12$ and " +
      "$\\pi_6(\\operatorname{Sp}(2))=0$.",
    cells: [sp(2, 7, "Z"), cu(7, 7, "Z"), sp(1, 6, "Z/12"), sp(2, 6, "0")],
    by: ["sp1_is_s3", "sp_fibration"],
  },
  eval_g2: {
    text: "$\\pi_6(G_2)=\\mathbb{Z}/3\\to\\pi_6(S^6)=\\mathbb{Z}$ is zero, since a finite group has no other map to $\\mathbb{Z}$.",
    cells: [ex(2, 6, "Z/3"), cu(6, 6, "Z")],
  },
  j_homomorphism: {
    text:
      "$\\pi_1(\\operatorname{SO}(3))=\\mathbb{Z}/2\\to\\pi_4(S^3)=\\mathbb{Z}/2$ is an isomorphism: the full turn of space gives " +
      "the suspended Hopf map.",
    cells: [so(3, 1, "Z/2"), cu(3, 4, "Z/2")],
    by: ["j_stable_injective", "j_stable_surjective"],
  },
  j_stable: {
    text:
      "$\\pi_3(\\operatorname{SO})=\\mathbb{Z}\\to\\pi^s_3=\\mathbb{Z}/24$ is onto: every class in the third stem comes from a " +
      "family of rotations.",
    cells: [so("inf", 3, "Z"), cs(3, "Z/24")],
    by: ["j_so_surjective"],
  },
  stab_su: {
    text:
      "$\\pi_4(\\operatorname{SU}(2))=\\mathbb{Z}/2\\to\\pi_4(\\operatorname{SU})=0$: at the edge of the stable range the map is onto " +
      "and need not be one-to-one.",
    cells: [su(2, 4, "Z/2"), su("inf", 4, "0")],
    by: ["stab_su_edge"],
  },
  stab_so: {
    text:
      "$\\pi_1(\\operatorname{SO}(2))=\\mathbb{Z}\\to\\pi_1(\\operatorname{SO})=\\mathbb{Z}/2$ is onto: turning the plane twice can be " +
      "undone as soon as there is a third dimension.",
    cells: [so(2, 1, "Z"), so("inf", 1, "Z/2")],
    by: ["stab_so_edge"],
  },
  stab_sp: {
    text:
      "$\\pi_6(\\operatorname{Sp}(1))=\\mathbb{Z}/12\\to\\pi_6(\\operatorname{Sp})=0$: the $\\mathbb{Z}/12$ of $S^3$ disappears in the " +
      "larger groups.",
    cells: [sp(1, 6, "Z/12"), sp("inf", 6, "0")],
    by: ["stab_sp_edge"],
  },
  spin_cover_sp: {
    text:
      "$\\pi_3(\\operatorname{Sp}(1))=\\mathbb{Z}\\to\\pi_3(\\operatorname{SO}(3))=\\mathbb{Z}$ is an isomorphism. A double covering " +
      "changes only $\\pi_1$, here from $0$ to $\\mathbb{Z}/2$.",
    cells: [sp(1, 3, "Z"), so(3, 3, "Z"), so(3, 1, "Z/2")],
    by: ["spin_cover_sp_iso"],
  },
  spin_cover_su: {
    text: "$\\pi_5(\\operatorname{SU}(4))=\\mathbb{Z}\\to\\pi_5(\\operatorname{SO}(6))=\\mathbb{Z}$ is an isomorphism.",
    cells: [su(4, 5, "Z"), so(6, 5, "Z")],
    by: ["spin_cover_su_iso"],
  },
  su3_in_g2: {
    text:
      "$\\pi_3(\\operatorname{SU}(3))=\\mathbb{Z}\\to\\pi_3(G_2)=\\mathbb{Z}$ is an isomorphism, since $\\pi_4(S^6)=\\pi_3(S^6)=0$. " +
      "$\\pi_5(\\operatorname{SU}(3))=\\mathbb{Z}\\to\\pi_5(G_2)=0$ is zero.",
    cells: [su(3, 3, "Z"), ex(2, 3, "Z"), su(3, 5, "Z"), ex(2, 5, "0")],
    by: ["g2_fibration"],
  },
  g2_in_spin7: {
    text: "$\\pi_3(G_2)=\\mathbb{Z}\\to\\pi_3(\\operatorname{SO}(7))=\\mathbb{Z}$ is an isomorphism, since $\\pi_4(S^7)=\\pi_3(S^7)=0$.",
    cells: [ex(2, 3, "Z"), so(7, 3, "Z")],
    by: ["spin7_g2_fibration"],
  },
  spin9_in_f4: {
    text: "$\\pi_3(\\operatorname{SO}(9))=\\mathbb{Z}\\to\\pi_3(F_4)=\\mathbb{Z}$ is an isomorphism.",
    cells: [so(9, 3, "Z"), ex(4, 3, "Z")],
    by: ["spin9_f4_iso"],
  },
  complex_msl: {
    text:
      "Over $\\mathbb{C}$ the map $\\pi_{6,4}(\\operatorname{SL}_3)=\\mathbb{Z}/6\\to\\pi_6(\\operatorname{SU}(3))=\\mathbb{Z}/6$ is an " +
      "isomorphism.",
    cells: [sl(3, 6, 4, "C", "Z/6"), su(3, 6, "Z/6")],
    by: ["complex_msl_iso"],
  },
  complex_msp: {
    text:
      "Over $\\mathbb{C}$ the map $\\pi_{10,6}(\\operatorname{Sp}_4)=\\mathbb{Z}/120\\to\\pi_{10}(\\operatorname{Sp}(2))=\\mathbb{Z}/120$ is " +
      "an isomorphism.",
    cells: [ssp(4, 10, 6, "C", "Z/120"), sp(2, 10, "Z/120")],
    by: ["complex_msp_iso"],
  },
  complex_mexc: {
    text: "Over $\\mathbb{C}$ the map $\\pi_{6,4}(G_2)=\\mathbb{Z}/3\\to\\pi_6(G_2)=\\mathbb{Z}/3$ is an isomorphism.",
    cells: [sex(2, 6, 4, "C", "Z/3"), ex(2, 6, "Z/3")],
    by: ["complex_mexc_g2_iso"],
  },
  complex_mspin: {
    text:
      "Over $\\mathbb{C}$ the group $\\pi_{7,4}(\\operatorname{Spin}_{10})$ is $\\mathrm{GW}(\\mathbb{C})=\\mathbb{Z}$, and " +
      "$\\pi_7(\\operatorname{SO}(10))$ is $\\mathbb{Z}$ too. We have no source for the map between them.",
    cells: [spin(10, 7, 4, "C", "Z"), so(10, 7, "Z")],
    by: ["mspin_stable_weight_gw"],
  },
  stab_mspin: {
    text:
      "$\\pi_{3,2}(\\operatorname{Spin}_6)=\\mathbb{Z}\\to\\pi_{3,2}(\\operatorname{Spin})=\\mathbb{Z}$ over $\\mathbb{C}$ is an " +
      "isomorphism.",
    cells: [spin(6, 3, 2, "C", "Z"), spin("inf", 3, 2, "C", "Z")],
    by: ["stab_mspin_iso"],
  },
  eval_mspin: {
    text:
      "$\\operatorname{Spin}_8\\to S^{7,4}$ has a section, multiplication by octonions of norm $1$. So " +
      "$\\pi_{7,4}(S^{7,4})=\\mathbb{Z}$ over $\\mathbb{C}$ is a summand of $\\pi_{7,4}(\\operatorname{Spin}_8)$.",
    cells: [mu(7, 4, 7, 4, "C", "Z")],
    by: ["mspin_8_splitting"],
  },
  msl_in_mspin: {
    text: "$\\operatorname{SL}_2=\\operatorname{Spin}_3$: over $\\mathbb{C}$ both have $\\pi_{6,4}=\\mathbb{Z}/12$.",
    cells: [sl(2, 6, 4, "C", "Z/12"), spin(3, 6, 4, "C", "Z/12")],
    by: ["msl_in_mspin_iso"],
  },
  msp_in_mspin: {
    text: "$\\operatorname{Sp}_4=\\operatorname{Spin}_5$: over $\\mathbb{C}$ both have $\\pi_{10,6}=\\mathbb{Z}/120$.",
    cells: [ssp(4, 10, 6, "C", "Z/120"), spin(5, 10, 6, "C", "Z/120")],
    by: ["msp_in_mspin_iso"],
  },
  mg2_in_mspin: {
    text:
      "$\\pi_{3,2}(G_2)=\\mathbb{Z}\\to\\pi_{3,2}(\\operatorname{Spin}_7)=\\mathbb{Z}$ over $\\mathbb{C}$ is an isomorphism, since " +
      "$S^{7,4}=\\operatorname{Spin}_7/G_2$ is $2$-connected.",
    cells: [sex(2, 3, 2, "C", "Z"), spin(7, 3, 2, "C", "Z")],
    by: ["mg2_in_mspin_iso"],
  },
  c2_msl: {
    text: "$\\operatorname{SL}_4$ over $\\mathbb{R}$ goes to $\\operatorname{SU}(4)$ with complex conjugation, where $\\pi^{C_2}_{1+2\\sigma}=\\mathbb{Z}$.",
    cells: [c2g("c2_su", 4, 1, 2, "Z")],
    by: ["c2su_stable_z"],
  },
  c2_mspin: {
    text: "$\\operatorname{Spin}_7$ over $\\mathbb{R}$ goes to $\\operatorname{Spin}(7)$ with an involution, where $\\pi^{C_2}_{1+\\sigma}=\\mathbb{Z}/2$.",
    cells: [c2g("c2_spin", 7, 1, 1, "Z/2")],
    by: ["c2spin_pi1"],
  },
  c2_msp: {
    text: "$\\operatorname{Sp}_4$ over $\\mathbb{R}$ goes to $\\operatorname{Sp}(2)$ with an involution, where $\\pi^{C_2}_{1+\\sigma}=\\mathbb{Z}$.",
    cells: [c2g("c2_sp", 2, 1, 1, "Z")],
    by: ["c2sp_pi1"],
  },
  c2_mexc: {
    text: "The split $G_2$ over $\\mathbb{R}$ goes to the compact $G_2$ with an involution, where $\\pi^{C_2}_{1+\\sigma}=\\mathbb{Z}/2$.",
    cells: [c2g("c2_exceptional", 2, 1, 1, "Z/2")],
    by: ["c2exc_pi1"],
  },
  underlying_c2su: {
    text: "The groups $\\pi^{C_2}_{1+2\\sigma}(\\operatorname{SU}(4))$ and $\\pi_3(\\operatorname{SU}(4))$ are both $\\mathbb{Z}$. We have no source for the map between them.",
    cells: [c2g("c2_su", 4, 1, 2, "Z"), su(4, 3, "Z")],
    by: ["c2su_stable_z"],
  },
  underlying_c2spin: {
    text: "$\\pi^{C_2}_{7}(\\operatorname{Spin})=\\mathbb{Z}\\oplus\\mathbb{Z}$ comes from the fixed points $\\operatorname{SO}\\times\\operatorname{SO}$; without the action, $\\pi_7(\\operatorname{SO})=\\mathbb{Z}$.",
    cells: [c2g("c2_spin", "inf", 7, 0, "(Z)^2"), so("inf", 7, "Z")],
    by: ["c2spin_stable_weight_0"],
  },
  underlying_c2sp: {
    text: "$\\pi^{C_2}_5(\\operatorname{Sp}(3))=\\mathbb{Z}$ comes from the fixed points $\\operatorname{U}(3)$; without the action, $\\pi_5(\\operatorname{Sp}(3))=\\mathbb{Z}/2$.",
    cells: [c2g("c2_sp", 3, 5, 0, "Z"), sp(3, 5, "Z/2")],
    by: ["c2sp_fixed_iso"],
  },
  underlying_c2exc: {
    text: "$\\pi^{C_2}_3(G_2)=\\mathbb{Z}\\oplus\\mathbb{Z}$ comes from the fixed points $\\operatorname{SO}(4)$; without the action, $\\pi_3(G_2)=\\mathbb{Z}$.",
    cells: [c2g("c2_exceptional", 2, 3, 0, "(Z)^2"), ex(2, 3, "Z")],
    by: ["c2exc_g2_weight_0"],
  },
  fixed_points_c2su: {
    text: "$\\pi^{C_2}_3(\\operatorname{SU}(5))=\\pi_3(\\operatorname{SO}(5))=\\mathbb{Z}$: in weight $0$ only the fixed points count.",
    cells: [c2g("c2_su", 5, 3, 0, "Z"), so(5, 3, "Z")],
    by: ["c2su_fixed_iso"],
  },
  fixed_points_c2sp: {
    text: "$\\pi^{C_2}_4(\\operatorname{Sp}(2))=\\pi_4(\\operatorname{SU}(2))=\\mathbb{Z}/2$, since the fixed points of $\\operatorname{Sp}(2)$ are $\\operatorname{U}(2)$.",
    cells: [c2g("c2_sp", 2, 4, 0, "Z/2")],
    by: ["c2sp_fixed_iso"],
  },
  stab_c2su: {
    text: "$\\pi^{C_2}_{1+2\\sigma}(\\operatorname{SU}(3))=\\mathbb{Z}\\to\\pi^{C_2}_{1+2\\sigma}(\\operatorname{SU})=\\mathbb{Z}$ is an isomorphism.",
    cells: [c2g("c2_su", 3, 1, 2, "Z"), c2g("c2_su", "inf", 1, 2, "Z")],
    by: ["stab_c2su_iso"],
  },
  stab_c2spin: {
    text: "$\\pi^{C_2}_{1+\\sigma}(\\operatorname{Spin}(7))=\\mathbb{Z}/2$ is already the group of the stable $\\operatorname{Spin}$.",
    cells: [c2g("c2_spin", 7, 1, 1, "Z/2"), c2g("c2_spin", "inf", 1, 1, "Z/2")],
    by: ["stab_c2spin_iso"],
  },
  stab_c2sp: {
    text: "$\\pi^{C_2}_3(\\operatorname{Sp}(2))=\\mathbb{Z}\\to\\pi^{C_2}_3(\\operatorname{Sp})=\\mathbb{Z}$ is an isomorphism.",
    cells: [c2g("c2_sp", 2, 3, 0, "Z"), c2g("c2_sp", "inf", 3, 0, "Z")],
    by: ["stab_c2sp_iso"],
  },
  eval_c2su: {
    text: "$\\operatorname{SU}(2)$ with conjugation is $S^{1+2\\sigma}$, so $\\pi^{C_2}_{1+\\sigma}(S^{1+2\\sigma})=\\pi_1(\\operatorname{SO}(2))=\\mathbb{Z}$.",
    cells: [c2g("c2_su", 2, 1, 1, "Z")],
    by: ["eval_c2su_iso"],
  },
  eval_c2sp: {
    text: "$\\operatorname{Sp}(1)$ with its involution is $S^{1+2\\sigma}$, with $\\pi^{C_2}_{1+\\sigma}=\\mathbb{Z}$.",
    cells: [c2g("c2_sp", 1, 1, 1, "Z")],
    by: ["eval_c2sp_iso"],
  },
  c2su_in_c2spin: {
    text: "$\\operatorname{SU}(4)=\\operatorname{Spin}(6)$ with their involutions: both have $\\pi^{C_2}_{2+3\\sigma}=\\mathbb{Z}$.",
    cells: [c2g("c2_su", 4, 2, 3, "Z"), c2g("c2_spin", 6, 2, 3, "Z")],
    by: ["c2su_in_c2spin_iso"],
  },
  c2sp_in_c2spin: {
    text: "$\\operatorname{Sp}(2)=\\operatorname{Spin}(5)$ with their involutions: both have $\\pi^{C_2}_4=\\mathbb{Z}/2$.",
    cells: [c2g("c2_sp", 2, 4, 0, "Z/2"), c2g("c2_spin", 5, 4, 0, "Z/2")],
    by: ["c2sp_in_c2spin_iso"],
  },
  eval_msl: {
    text:
      "A matrix of determinant $1$ and size $2$ is its first column and one free parameter, so " +
      "$\\operatorname{SL}_2\\to\\mathbb{A}^2\\smallsetminus0$ is an equivalence. Over $\\mathbb{C}$ both have $\\pi_{6,4}=\\mathbb{Z}/12$.",
    cells: [sl(2, 6, 4, "C", "Z/12"), mu(3, 2, 6, 4, "C", "Z/12")],
    by: ["eval_msl_2_iso"],
  },
  eval_msp: {
    text:
      "$\\operatorname{Sp}_2=\\operatorname{SL}_2$, so the map is an equivalence for matrices of size $2$. Over $\\mathbb{C}$ both sides " +
      "have $\\pi_{6,4}=\\mathbb{Z}/12$.",
    cells: [ssp(2, 6, 4, "C", "Z/12"), mu(3, 2, 6, 4, "C", "Z/12")],
    by: ["eval_msp_2_iso"],
  },
  eval_mexc: {
    text:
      "$\\pi_{6,4}(G_2)=\\mathbb{Z}/3\\to\\pi_{6,4}(S^{6,3})=0$ over $\\mathbb{C}$: the elements of order $3$ come from " +
      "$\\pi_{6,4}(\\operatorname{SL}_3)=\\mathbb{Z}/6$.",
    cells: [sex(2, 6, 4, "C", "Z/3"), mu(6, 3, 6, 4, "C", "0"), sl(3, 6, 4, "C", "Z/6")],
    by: ["mexc_g2_pi2_weight_4"],
  },
  stab_msl: {
    text:
      "$\\pi_{6,4}(\\operatorname{SL}_3)=\\mathbb{Z}/6\\to\\pi_{6,4}(\\operatorname{SL})=0$ over $\\mathbb{C}$: at the edge of the stable " +
      "range the map is onto and need not be one-to-one.",
    cells: [sl(3, 6, 4, "C", "Z/6"), sl("inf", 6, 4, "C", "0")],
    by: ["stab_msl_edge"],
  },
  stab_msp: {
    text:
      "$\\pi_{3,2}(\\operatorname{Sp}_2)=\\mathbb{Z}\\to\\pi_{3,2}(\\operatorname{Sp})=\\mathbb{Z}$ over $\\mathbb{C}$ is an isomorphism: the " +
      "stable range of the symplectic groups starts at once.",
    cells: [ssp(2, 3, 2, "C", "Z"), ssp("inf", 3, 2, "C", "Z")],
    by: ["stab_msp_iso"],
  },
  unit_ko: {
    text:
      "$\\pi^s_9=(\\mathbb{Z}/2)^3\\to\\pi_9(\\mathrm{ko})=\\mathbb{Z}/2$ is onto, and split: the element $\\mu_9$ of order $2$ goes to the " +
      "generator $\\eta B$. $\\pi^s_3=\\mathbb{Z}/24$ goes to $\\pi_3(\\mathrm{ko})=0$.",
    cells: [cs(9, "(Z/2)^3"), spec(1, 9, "Z/2"), cs(3, "Z/24"), spec(1, 3, "0")],
    by: ["unit_ko_mu"],
  },
  unit_ku: {
    text:
      "In degree $0$ the map is an isomorphism $\\mathbb{Z}\\to\\mathbb{Z}$. In every other degree it is zero: $\\eta\\in\\pi^s_1$ goes to " +
      "$\\pi_1(\\mathrm{ku})=0$, and $\\eta^2\\in\\pi^s_2=\\mathbb{Z}/2$ to $0$ in $\\pi_2(\\mathrm{ku})=\\mathbb{Z}$.",
    cells: [cs(0, "Z"), spec(2, 0, "Z"), spec(2, 1, "0"), cs(2, "Z/2"), spec(2, 2, "Z")],
    by: ["unit_ku_zero_stem"],
  },
  unit_tmf: {
    text:
      "$\\pi^s_3=\\mathbb{Z}/24\\to\\pi_3(\\mathrm{tmf})=\\mathbb{Z}/24$ is an isomorphism: $\\mathrm{tmf}$ sees $\\nu$, which $\\mathrm{ko}$ does not. " +
      "It does not see $\\sigma\\in\\pi^s_7=\\mathbb{Z}/240$, as $\\pi_7(\\mathrm{tmf})=0$. $\\pi^s_{14}=(\\mathbb{Z}/2)^2\\to\\pi_{14}(\\mathrm{tmf})=" +
      "\\mathbb{Z}/2$ sends $\\kappa$ to the generator.",
    cells: [cs(3, "Z/24"), spec(3, 3, "Z/24"), cs(7, "Z/240"), spec(3, 7, "0"), cs(14, "(Z/2)^2"), spec(3, 14, "Z/2")],
    by: ["unit_tmf_low", "unit_tmf_onto_2"],
  },
  unit_k1_2: {
    text: "$\\pi^s_7=\\mathbb{Z}/240\\to\\pi_7(L_{K(1)}\\mathbb{S})=\\mathbb{Z}/16$ is onto: the $2$-primary part of the image of $J$. In stem $6$, $\\nu^2$ goes to $0$: it is not $v_1$-periodic.",
    cells: [cs(7, "Z/240"), spec(102, 7, "Z/16"), cs(6, "Z/2"), spec(102, 6, "0")],
    by: ["unit_k1_2_onto"],
  },
  unit_k1_3: {
    text: "$\\pi^s_3=\\mathbb{Z}/24\\to\\pi_3(L_{K(1)}\\mathbb{S})=\\mathbb{Z}/3$ is onto and sends $\\nu$ to a generator. The $3$-primary element $\\beta_1$ in $\\pi^s_{10}=\\mathbb{Z}/6$ goes to $0$.",
    cells: [cs(3, "Z/24"), spec(103, 3, "Z/3"), cs(10, "Z/6"), spec(103, 10, "0")],
    by: ["unit_k1_3_onto"],
  },
  unit_k1_5: {
    text: "$\\pi^s_7=\\mathbb{Z}/240\\to\\pi_7(L_{K(1)}\\mathbb{S})=\\mathbb{Z}/5$ is onto. In degree $39$ the group is $\\mathbb{Z}/25$, as $40=8\\cdot5$.",
    cells: [cs(7, "Z/240"), spec(105, 7, "Z/5"), spec(105, 39, "Z/25")],
    by: ["unit_k1_5_onto"],
  },
  unit_k1_7: {
    text: "$\\pi^s_{11}=\\mathbb{Z}/504\\to\\pi_{11}(L_{K(1)}\\mathbb{S})=\\mathbb{Z}/7$ is onto. In degree $7$ the target is $0$, as $8$ is not divisible by $12$.",
    cells: [cs(11, "Z/504"), spec(107, 11, "Z/7"), spec(107, 7, "0")],
    by: ["unit_k1_7_onto"],
  },
  complexification: {
    text:
      "$\\pi_4(\\mathrm{ko})=\\mathbb{Z}\\to\\pi_4(\\mathrm{ku})=\\mathbb{Z}$ has image $2\\mathbb{Z}$, and $\\pi_8(\\mathrm{ko})\\to\\pi_8(\\mathrm{ku})$ is an " +
      "isomorphism. $\\eta\\in\\pi_1(\\mathrm{ko})=\\mathbb{Z}/2$ goes to $0$.",
    cells: [spec(1, 4, "Z"), spec(2, 4, "Z"), spec(1, 8, "Z"), spec(2, 8, "Z"), spec(1, 1, "Z/2"), spec(2, 1, "0")],
    by: ["complexification_twice", "complexification_iso"],
  },
  tmf_to_ko: {
    text:
      "$\\pi_8(\\mathrm{tmf})=\\mathbb{Z}\\oplus\\mathbb{Z}/2\\to\\pi_8(\\mathrm{ko})=\\mathbb{Z}$ sends $B$ to the Bott class and $\\epsilon$ to $0$; at the " +
      "prime $2$ it is onto. $\\pi_4(\\mathrm{tmf})=0$, so the generator of $\\pi_4(\\mathrm{ko})=\\mathbb{Z}$ is not in the image.",
    cells: [spec(3, 8, "Z + Z/2"), spec(1, 8, "Z"), spec(3, 4, "0"), spec(1, 4, "Z")],
    by: ["tmf_to_ko_onto"],
  },
  unit_kq: {
    text:
      "On the 0-line the map is an isomorphism: $\\pi_{0,0}$ is $\\mathrm{GW}(\\mathbb{C})=\\mathbb{Z}$ on both sides, and $\\pi_{1,1}$ is " +
      "$\\mathrm{W}(\\mathbb{C})=\\mathbb{Z}/2$, generated by $\\eta$.",
    cells: [mspec(1, 0, 0, "C", "Z"), mspec(1, 1, 1, "C", "Z/2")],
    by: ["unit_kq_zero_line"],
  },
  forgetful_kq: {
    text:
      "$\\pi_{0,0}(\\mathbf{kq})=\\mathrm{GW}(k)\\to\\pi_{0,0}(\\mathbf{kgl})=\\mathbb{Z}$ is the rank of a form. The class $\\eta$ in " +
      "$\\pi_{1,1}(\\mathbf{kq})$ goes to $0$, since $\\pi_{1,1}(\\mathbf{kgl})=0$.",
    cells: [mspec(1, 0, 0, "C", "Z"), mspec(2, 1, 1, "C", "0")],
    by: ["forgetful_kq_rank"],
  },
  complex_spectra: {
    text:
      "$\\mathbf{kq}$ goes to $\\mathrm{ko}$ and $\\mathbf{kgl}$ to $\\mathrm{ku}$. The class $\\eta^3$ in $\\pi_{3,3}(\\mathbf{kq})=\\mathbb{Z}/2$ " +
      "goes to $0$, since $\\pi_3(\\mathrm{ko})=0$.",
    cells: [mspec(1, 3, 3, "C", "Z/2"), spec(1, 3, "0")],
  },
};

const CELLS = new Map(
  B.atlases.flatMap((a) =>
    a.pages.flatMap((pg) => pg.cells.map((c) => [`${a.id}#${cellId(c.target, c.source, a)}`, c])),
  ),
);
for (const [map, { cells = [], by = [] }] of Object.entries(EXAMPLES)) {
  for (const [atlas, target, source, base, plain] of cells) {
    const id = `${atlas}#${cellId(target, source, atlases[atlas])}`;
    const found = CELLS.get(id)?.view.sections?.[base]?.plain;
    if (found !== plain)
      throw new Error(`map-examples: ${map} says ${id} over ${base} is ${plain}, the atlas ${found ?? "has no value"}`);
  }
  for (const id of by) if (!kindOf(id)[0]) throw new Error(`map-examples: ${map} names an unknown item ${id}`);
}

/** The example of a map as a paragraph, with the items it rests on. */
export function exampleHtml(id) {
  const x = EXAMPLES[id];
  if (!x) return "";
  const from = x.by ? ` <span class="legend">From: ${x.by.map(itemLink).join("; ")}.</span>` : "";
  return `<p class="map-example"><strong>Example.</strong> ${inline(x.text, `example of ${id}`)}${from}</p>`;
}
