import AtlasOfSpheres.SimplyConnectedCW
import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The homology of the fibre of a Serre fibration in the first degree

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.
-/

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex AlgebraicTopology TauCeti TauCeti.TopCat

namespace AtlasOfSpheres.FibreHomology

variable {E B : TopCat.{u}} (p : E ⟶ B) (R : Type u) [Ring R]

/-- The map induced by `p` on the relative homology of the preimages of two subsets `s ⊆ t` of the
base, `Hₖ(p⁻¹(t), p⁻¹(s)) ⟶ Hₖ(t, s)`; the target is written with preimages under the identity. -/
abbrev relMap {s t : Set B} (hst : s ⊆ t) (k : ℕ) :=
  TopPair.singularHomologyMap (TopCat.Hom.preimagePairMap p (Category.comp_id p) hst)
    (ModuleCat.of R R) k

/-- The map induced by `p` on triples of preimages. -/
def tripleMap {s t w : Set B} (hst : s ⊆ t) (htw : t ⊆ w) :
    TopTriple.ofInclusions (X := E) (preimage_mono (f := p) hst) (preimage_mono (f := p) htw) ⟶
      TopTriple.ofInclusions (X := B) (preimage_mono (f := 𝟙 B) hst)
        (preimage_mono (f := 𝟙 B) htw) :=
  TopTriple.homMk (p.preimageMap (Category.comp_id p) s) (p.preimageMap (Category.comp_id p) t)
    (p.preimageMap (Category.comp_id p) w) (by ext x; rfl) (by ext x; rfl)

/-- The five lemma for the triple of preimages of `s ⊆ t ⊆ w`. -/
theorem isIso_relMap_of_triple {s t w : Set B} (hst : s ⊆ t) (htw : t ⊆ w) (k : ℕ)
    (h₁ : Epi (relMap p R htw (k + 1))) (h₂ : IsIso (relMap p R hst k))
    (h₃ : IsIso (relMap p R htw k)) (h₄ : ∀ j, j + 1 = k → Mono (relMap p R hst j)) :
    IsIso (relMap p R (hst.trans htw) k) :=
  HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂
    (TopTriple.singularChainComplexShortComplexMap (tripleMap p hst htw) (ModuleCat.of R R))
    (TopTriple.shortExact_singularChainComplexShortComplex _ _)
    (TopTriple.shortExact_singularChainComplexShortComplex _ _) k
    (fun i hi ↦ by obtain rfl : k + 1 = i := hi; exact h₁) h₂ h₃ fun j hj ↦ h₄ j hj

/-! ### The cells -/

section Cells

variable {p R} {m : ℕ}

/-- If the fibre over `b` is path-connected, and has no homology in the degrees `1, …, m - 1`, then
the map from the fibre to the point `b` is an isomorphism on homology below degree `m`. -/
theorem isIso_fibre {b : B} (hc : PathConnectedSpace (p ⁻¹' {b}))
    (hz : ∀ q, q ≠ 0 → q < m → IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).obj (TopCat.of (p ⁻¹' {b})))) {q : ℕ} (hq : q < m) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      (p.preimageMap (Category.comp_id p) {b})) := by
  have hu : Unique ((𝟙 B : B ⟶ B) ⁻¹' {b}) :=
    ⟨⟨⟨b, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  have : ContractibleSpace ((𝟙 B : B ⟶ B) ⁻¹' {b}) := inferInstance
  rcases eq_or_ne q 0 with rfl | hq0
  · exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε (ModuleCat.of R R) _)
  · exact (hz q hq0 hq).isIso (isZero_singularHomologyFunctor_of_contractibleSpace _
      (TopCat.of ((𝟙 B : B ⟶ B) ⁻¹' {b})) hq0) _

variable [T2Space B] {C D : Set B} [RelCWComplex C D] (hp : serreFibrations p)
  (hc : ∀ b, PathConnectedSpace (p ⁻¹' {b}))
  (hz : ∀ b, ∀ q, q ≠ 0 → q < m → IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).obj (TopCat.of (p ⁻¹' {b}))))
include hp hc hz

/-- On the pair of consecutive skeleta, `p` is an isomorphism on `Hₖ` for `k < m + n`. -/
theorem isIso_cells {n k : ℕ} (hk : k < m + n) :
    IsIso (relMap p R (skeletonLT_subset_skeletonLT_succ C n) k) :=
  isIso_singularHomologyMap_preimagePairMap hp (MorphismProperty.id_mem _ _) R
    (Category.comp_id p) n k fun _ q hq ↦ isIso_fibre (hc _) (hz _) (by omega)

/-- On the pair of consecutive skeleta, `p` is onto on `Hₖ` for `k ≤ m + n`, if `m ≠ 0`. -/
theorem epi_cells (hm : m ≠ 0) {n k : ℕ} (hk : k ≤ m + n) :
    Epi (relMap p R (skeletonLT_subset_skeletonLT_succ C n) k) := by
  rcases hk.lt_or_eq with hk | rfl
  · have := isIso_cells (C := C) hp hc hz hk
    infer_instance
  · -- In degree `m + n` the target is a sum of groups `Hₘ` of points.
    have h0 : IsZero ((preimageSkeletonPair (𝟙 B) C n).singularHomology
        (ModuleCat.of R R) (m + n)) := by
      refine IsZero.of_iso ?_ (preimageSkeletonPairSingularHomologyIsoSigma C
        (MorphismProperty.id_mem _ _) R n m)
      rw [IsZero.iff_id_eq_zero]
      refine Sigma.hom_ext _ _ fun j ↦ ?_
      have hu : Unique ((𝟙 B : B ⟶ B) ⁻¹' {map n j 0}) :=
        ⟨⟨⟨_, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
      exact (isZero_singularHomologyFunctor_of_contractibleSpace _
        (TopCat.of ((𝟙 B : B ⟶ B) ⁻¹' {map n j 0})) hm).eq_of_src _ _
    exact ⟨fun _ _ _ ↦ h0.eq_of_src _ _⟩

/-- Relative to the skeleton of the cells of dimension at most one, `p` is an isomorphism on `Hₖ`
for `k ≤ m + 1` over every skeleton. -/
theorem isIso_skeleton (hm : m ≠ 0) (n : ℕ) : ∀ k ≤ m + 1,
    IsIso (relMap p R (skeletonLT_mono (C := C)
      (by exact_mod_cast Nat.le_add_left 2 n : ((2 : ℕ) : ℕ∞) ≤ ((n + 2 : ℕ) : ℕ∞))) k) := by
  induction n with
  | zero =>
    intro k _
    exact (TopPair.isZero_singularHomology_ofInclusion_self _ _ k).isIso
      (TopPair.isZero_singularHomology_ofInclusion_self _ _ k) _
  | succ n ih =>
    intro k hk
    exact isIso_relMap_of_triple p R
      (skeletonLT_mono (by exact_mod_cast Nat.le_add_left 2 n))
      (skeletonLT_subset_skeletonLT_succ C (n + 2)) k (epi_cells hp hc hz hm (by omega)) (ih k hk)
      (isIso_cells hp hc hz (by omega)) fun j hj ↦ (ih j (by omega)).mono_of_iso

/-- The same over the whole complex. -/
theorem isIso_complex (hm : m ≠ 0) {k : ℕ} (hk : k ≤ m + 1) :
    IsIso (relMap p R (skeletonLT_mono (C := C) (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)) k) := by
  have hN : ((m + 2 : ℕ) + 1 : ℕ∞) ≤ ⊤ := le_top
  have hid : serreFibrations (𝟙 B) := MorphismProperty.id_mem _ _
  have h0 (j : ℕ) (hj : j ≤ m + 2) : IsIso (relMap p R (skeletonLT_mono (C := C) hN) j) :=
    (isZero_singularHomology_preimage_skeletonLT hp R hN hj).isIso
      (isZero_singularHomology_preimage_skeletonLT hid R hN hj) _
  have h1 := isIso_skeleton (C := C) hp hc hz hm (m + 1)
  exact isIso_relMap_of_triple p R
    (skeletonLT_mono (by exact_mod_cast Nat.le_add_left 2 (m + 1))) (skeletonLT_mono hN) k
    (h0 (k + 1) (by omega)).epi_of_iso (h1 k hk) (h0 k (by omega))
    fun j hj ↦ (h1 j (by omega)).mono_of_iso

end Cells

/-! ### From the total space and the base to the fibre -/

/-- The four lemma for the subspaces of a map of pairs `(X, A) ⟶ (X', A')`. -/
theorem mono_homologyMap_snd {P P' : TopPair.{u}} (f : P ⟶ P') (M : ModuleCat.{u} R) (n : ℕ)
    (h₁ : Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) M (n + 1)))
    (h₂ : Mono (TopPair.singularHomologyMap f M (n + 1)))
    (h₃ : Mono (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) M n)) :
    Mono (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) M n) :=
  HomologicalComplex.HomologySequence.mono_homologyMap_τ₁
    (SSetPair.chainComplexShortComplexMap (TopPair.toSSetPair.map f) M)
    ((TopPair.toSSetPair.obj P).shortExact_chainComplexShortComplex M)
    ((TopPair.toSSetPair.obj P').shortExact_chainComplexShortComplex M) n
    (fun i hi ↦ by obtain rfl : n + 1 = i := hi; exact h₁)
    (fun i hi ↦ by obtain rfl : n + 1 = i := hi; exact h₂) h₃

end AtlasOfSpheres.FibreHomology
