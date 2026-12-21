module

public import AtlasOfSpheres.Theory.Foundations.SimplyConnectedCW
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The homology of the fibre of a Serre fibration in the first degree

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `p : E ⟶ B` be a Serre fibration over a simply connected base, with path-connected fibres that
have no homology in the degrees `1, …, m - 1`. If `p` is injective on `Hₘ` and onto on `Hₘ₊₁`, then
the fibres have no homology in degree `m` either (`isZero_fibre`).

The proof replaces `B` by a CW complex with one `0`-cell `w` and no `1`-cells
(`AtlasOfSpheres.HighCW`). There the map `Hₖ(E, p⁻¹(w)) ⟶ Hₖ(B, w)` is an isomorphism for
`k ≤ m + 1` (`isIso_complex`): over two consecutive skeleta this is TauCeti's comparison of
fibrations, applied to `p` and the identity of `B`, and the five lemma for triples does the rest.
The usual argument reads the same off the Serre spectral sequence, which is not needed here.

The same five-lemma induction relative to the `s`-skeleton gives the isomorphism for `k < m + s`
over the whole complex (`isIso_complex_of_lt`); `AtlasOfSpheres.SuspensionKernel` uses it for the
path fibration above the cells of the first dimension.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex AlgebraicTopology
open TauCeti TauCeti.TopCat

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
    (p.preimageMap (Category.comp_id p) w)
    (by
      ext x
      apply Subtype.ext
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        TopCat.Hom.coe_preimageMap_apply]
      exact (TopCat.Hom.coe_preimageMap_apply p (Category.comp_id p) s x).symm)
    (by
      ext x
      apply Subtype.ext
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        TopCat.Hom.coe_preimageMap_apply]
      exact (TopCat.Hom.coe_preimageMap_apply p (Category.comp_id p) t x).symm)

/-- The pair of inner subspaces of `tripleMap` is the map of pairs over `s ⊆ t`. -/
lemma innerPair_map_tripleMap {s t w : Set B} (hst : s ⊆ t) (htw : t ⊆ w) :
    TopTriple.innerPair.map (tripleMap p hst htw) =
      TopCat.Hom.preimagePairMap p (Category.comp_id p) hst :=
  TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst _ _ _).symm

/-- The total pair of `tripleMap` is the map of pairs over `s ⊆ w`. -/
lemma totalPair_map_tripleMap {s t w : Set B} (hst : s ⊆ t) (htw : t ⊆ w) :
    TopTriple.totalPair.map (tripleMap p hst htw) =
      TopCat.Hom.preimagePairMap p (Category.comp_id p) (hst.trans htw) :=
  TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst _ _ _).symm

/-- The pair of outer subspaces of `tripleMap` is the map of pairs over `t ⊆ w`. -/
lemma outerPair_map_tripleMap {s t w : Set B} (hst : s ⊆ t) (htw : t ⊆ w) :
    TopTriple.outerPair.map (tripleMap p hst htw) =
      TopCat.Hom.preimagePairMap p (Category.comp_id p) htw :=
  TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst _ _ _).symm

/-- The five lemma for the triple of preimages of `s ⊆ t ⊆ w`. -/
theorem isIso_relMap_of_triple {s t w : Set B} (hst : s ⊆ t) (htw : t ⊆ w) (k : ℕ)
    (h₁ : Epi (relMap p R htw (k + 1))) (h₂ : IsIso (relMap p R hst k))
    (h₃ : IsIso (relMap p R htw k)) (h₄ : ∀ j, j + 1 = k → Mono (relMap p R hst j)) :
    IsIso (relMap p R (hst.trans htw) k) := by
  have := HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂
    (TopTriple.singularChainComplexShortComplexMap (tripleMap p hst htw) (ModuleCat.of R R))
    (TopTriple.shortExact_singularChainComplexShortComplex _ _)
    (TopTriple.shortExact_singularChainComplexShortComplex _ _) k
    (fun i hi ↦ by
      obtain rfl : k + 1 = i := hi
      rwa [TopTriple.singularChainComplexShortComplexMap_τ₃, outerPair_map_tripleMap])
    (by rwa [TopTriple.singularChainComplexShortComplexMap_τ₁, innerPair_map_tripleMap])
    (by rwa [TopTriple.singularChainComplexShortComplexMap_τ₃, outerPair_map_tripleMap])
    fun j hj ↦ by
      have := h₄ j hj
      rwa [TopTriple.singularChainComplexShortComplexMap_τ₁, innerPair_map_tripleMap]
  rwa [TopTriple.singularChainComplexShortComplexMap_τ₂, totalPair_map_tripleMap] at this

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

/-- Relative to the `s`-skeleton, `p` is an isomorphism on `Hₖ` for `k < m + s` over every larger
skeleton. -/
theorem isIso_skeleton_of_lt (hm : m ≠ 0) (s j : ℕ) : ∀ k < m + s,
    IsIso (relMap p R (skeletonLT_mono (C := C)
      (by exact_mod_cast Nat.le_add_right s j : ((s : ℕ) : ℕ∞) ≤ ((s + j : ℕ) : ℕ∞))) k) := by
  induction j with
  | zero =>
    intro k _
    exact (TopPair.isZero_singularHomology_ofInclusion_self _ _ k).isIso
      (TopPair.isZero_singularHomology_ofInclusion_self _ _ k) _
  | succ j ih =>
    intro k hk
    exact isIso_relMap_of_triple p R (skeletonLT_mono (by exact_mod_cast Nat.le_add_right s j))
      (skeletonLT_subset_skeletonLT_succ C (s + j)) k (epi_cells hp hc hz hm (by omega)) (ih k hk)
      (isIso_cells hp hc hz (by omega)) fun i hi ↦ (ih i (by omega)).mono_of_iso

/-- Relative to the `s`-skeleton, `p` is an isomorphism on `Hₖ` for `k < m + s` over the whole
complex. -/
theorem isIso_complex_of_lt (hm : m ≠ 0) (s : ℕ) {k : ℕ} (hk : k < m + s) :
    IsIso (relMap p R (skeletonLT_mono (C := C) (le_top : ((s : ℕ) : ℕ∞) ≤ ⊤)) k) := by
  have hN : ((s + m : ℕ) + 1 : ℕ∞) ≤ ⊤ := le_top
  have hid : serreFibrations (𝟙 B) := MorphismProperty.id_mem _ _
  have h0 (j : ℕ) (hj : j ≤ s + m) : IsIso (relMap p R (skeletonLT_mono (C := C) hN) j) :=
    (isZero_singularHomology_preimage_skeletonLT hp R hN hj).isIso
      (isZero_singularHomology_preimage_skeletonLT hid R hN hj) _
  have h1 := isIso_skeleton_of_lt (C := C) hp hc hz hm s (m + 1)
  exact isIso_relMap_of_triple p R
    (skeletonLT_mono (by exact_mod_cast Nat.le_add_right s (m + 1))) (skeletonLT_mono hN) k
    (h0 (k + 1) (by omega)).epi_of_iso (h1 k hk) (h0 k (by omega))
    fun j hj ↦ (h1 j (by omega)).mono_of_iso

end Cells

/-! ### From the total space and the base to the fibre -/

/-- The four lemma for the subspaces of a map of pairs `(X, A) ⟶ (X', A')`. -/
theorem mono_homologyMap_snd {P P' : TopPair.{u}} (f : P ⟶ P') (M : ModuleCat.{u} R) (n : ℕ)
    (h₁ : Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) M (n + 1)))
    (h₂ : Mono (TopPair.singularHomologyMap f M (n + 1)))
    (h₃ : Mono (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) M n)) :
    Mono (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) M n) := by
  have := HomologicalComplex.HomologySequence.mono_homologyMap_τ₁
    (SSetPair.chainComplexShortComplexMap (TopPair.toSSetPair.map f) M)
    ((TopPair.toSSetPair.obj P).shortExact_chainComplexShortComplex M)
    ((TopPair.toSSetPair.obj P').shortExact_chainComplexShortComplex M) n
    (fun i hi ↦ by
      obtain rfl : n + 1 = i := hi
      rwa [SSetPair.chainComplexShortComplexMap_τ₂, TopPair.toSSetPair_map_right])
    (fun i hi ↦ by
      obtain rfl : n + 1 = i := hi
      rwa [SSetPair.chainComplexShortComplexMap_τ₃])
    (by rwa [SSetPair.chainComplexShortComplexMap_τ₂, TopPair.toSSetPair_map_right])
  rwa [SSetPair.chainComplexShortComplexMap_τ₁, TopPair.toSSetPair_map_left] at this

/-- Singular homology with coefficients in `R`. -/
abbrev H (R : Type u) [Ring R] (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} R :=
  (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)

/-- The preimage of the whole base is the total space. -/
def preimageUnivIso : TopCat.of (p ⁻¹' univ) ≅ E :=
  TopCat.isoOfHomeo ((Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ E))

/-- Over the whole base, the map of preimages is $p$ itself, up to the two identifications
`preimageUnivIso`. -/
lemma preimageMap_univ : p.preimageMap (Category.comp_id p) univ =
    (preimageUnivIso p).hom ≫ p ≫ (preimageUnivIso (𝟙 B)).inv := by
  ext x; rw [TopCat.Hom.coe_preimageMap_apply]; rfl

variable {p R}

/-- If `p` is injective on `Hₘ₊₁(E, p⁻¹(w)) ⟶ Hₘ₊₁(B, w)`, the fibre over `w` inherits the vanishing
of `Hₘ` from a comparison of total space and base. -/
theorem isZero_fibre_of_relMap {w : B} {m : ℕ} (hm : m ≠ 0)
    (h : Mono (relMap p R (subset_univ {w}) (m + 1)))
    (h₁ : Mono ((H R m).map p)) (h₂ : Epi ((H R (m + 1)).map p)) :
    IsZero ((H R m).obj (TopCat.of (p ⁻¹' {w}))) := by
  have e₁ : Mono ((H R m).map (p.preimageMap (Category.comp_id p) univ)) := by
    rw [preimageMap_univ, Functor.map_comp, Functor.map_comp]; infer_instance
  have e₂ : Epi ((H R (m + 1)).map (p.preimageMap (Category.comp_id p) univ)) := by
    rw [preimageMap_univ, Functor.map_comp, Functor.map_comp]; infer_instance
  have key : Mono ((H R m).map (p.preimageMap (Category.comp_id p) {w})) := by
    have := mono_homologyMap_snd R
      (TopCat.Hom.preimagePairMap p (Category.comp_id p) (subset_univ {w})) (ModuleCat.of R R) m
      (by rwa [TopCat.Hom.preimagePairMap_fst, ← singularHomologyFunctor_obj_map]) h
      (by rwa [TopCat.Hom.preimagePairMap_fst, ← singularHomologyFunctor_obj_map])
    rwa [TopCat.Hom.preimagePairMap_snd, ← singularHomologyFunctor_obj_map] at this
  have hu : Unique ((𝟙 B : B ⟶ B) ⁻¹' {w}) := ⟨⟨⟨w, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  exact IsZero.of_mono ((H R m).map (p.preimageMap (Category.comp_id p) {w}))
    (isZero_singularHomologyFunctor_of_contractibleSpace _
      (TopCat.of ((𝟙 B : B ⟶ B) ⁻¹' {w})) hm)

/-- **The first homology group of the fibres**, over a relative CW complex on a point `w` without
cells of dimension `0` and `1`.

Proof: over such a base $H_{m+1}(E, p^{-1}(w)) \to H_{m+1}(B, w)$ is an isomorphism
(`isIso_complex`), and then the fibre over $w$ has no homology in degree $m$
(`isZero_fibre_of_relMap`). -/
theorem isZero_fibre_of_cw [T2Space B] {w : B} {D : Set B} [RelCWComplex (univ : Set B) D]
    (hD : D = {w}) (hcell : ∀ k < 2, IsEmpty (cell (univ : Set B) k)) (hp : serreFibrations p)
    (hc : ∀ b, PathConnectedSpace (p ⁻¹' {b})) {m : ℕ} (hm : m ≠ 0)
    (hz : ∀ b, ∀ q, q ≠ 0 → q < m → IsZero ((H R q).obj (TopCat.of (p ⁻¹' {b}))))
    (h₁ : Mono ((H R m).map p)) (h₂ : Epi ((H R (m + 1)).map p)) :
    IsZero ((H R m).obj (TopCat.of (p ⁻¹' {w}))) := by
  have key := isIso_complex (C := (univ : Set B)) hp hc hz hm le_rfl
  have aux : ∀ (s t : Set B) (hst : s ⊆ t), s = {w} → t = univ → IsIso (relMap p R hst (m + 1)) →
      IsIso (relMap p R (subset_univ {w}) (m + 1)) := by
    rintro _ _ _ rfl rfl h; exact h
  have := aux _ _ _ ((skeletonLT_eq_base_of_isEmpty_cell (univ : Set B) 2 hcell).trans hD)
    (by simp) key
  exact isZero_fibre_of_relMap hm inferInstance h₁ h₂

/-- **The first homology group of the fibres of a Serre fibration over a simply connected base**:
if the fibres are path-connected without homology in the degrees `1, …, m - 1`, and `p` is injective
on `Hₘ` and onto on `Hₘ₊₁`, then the fibres have no homology in degree `m` either.

Proof: let $g \colon W \to B$ be the CW approximation of `AtlasOfSpheres.HighCW` over the point
$b$: a weak homotopy equivalence (`HighCW.map_isWeakHomotopyEquivalence`) from a complex with one
$0$-cell $w$ over $b$ and no $1$-cells (`HighCW.isEmpty_attachCells`). The pullback $p'$ of $p$
along $g$ is a Serre fibration with the same fibres, and the same maps on homology up to
isomorphisms, because the map of total spaces is a weak homotopy equivalence too (TauCeti). So
`isZero_fibre_of_cw` applies to $p'$, and its fibre over $w$ is the fibre of $p$ over $b$. -/
theorem isZero_fibre [SimplyConnectedSpace B] (hp : serreFibrations p)
    (hc : ∀ b, PathConnectedSpace (p ⁻¹' {b})) {m : ℕ} (hm : m ≠ 0)
    (hz : ∀ b, ∀ q, q ≠ 0 → q < m → IsZero ((H R q).obj (TopCat.of (p ⁻¹' {b}))))
    (h₁ : Mono ((H R m).map p)) (h₂ : Epi ((H R (m + 1)).map p)) (b : B) :
    IsZero ((H R m).obj (TopCat.of (p ⁻¹' {b}))) := by
  let Z : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let f : Z ⟶ B := TopCat.ofHom (ContinuousMap.const _ b)
  let z : Z := PUnit.unit
  have hf : Function.Surjective (HomotopyGroup.map (N := Fin 1) (x := z) f.hom rfl) := by
    have : Subsingleton (HomotopyGroup (Fin 1) B (f z)) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    exact Function.surjective_to_subsingleton _
  let g := HighCW.map f z
  have hg : g.hom.IsWeakHomotopyEquivalence := HighCW.map_isWeakHomotopyEquivalence f z hf
  let w := HighCW.incl f z z
  have hgw : g w = b := ConcreteCategory.congr_hom (HighCW.incl_comp_map f z) z
  let c := HighCW.relativeCWComplex f z
  let _ := c.toRelCWComplex
  let p' := TopCat.pullbackFst g p
  have hfib (x : HighCW.space f z) : TopCat.of (p' ⁻¹' {x}) ≅ TopCat.of (p ⁻¹' {g x}) :=
    p.fiberPullbackFstIso g x
  have hsq : TopCat.pullbackSnd g p ≫ p = p' ≫ g := (TopCat.pullbackCone g p).condition.symm
  have i₁ (k : ℕ) : IsIso ((H R k).map g) := hg.isIso_singularHomologyMap _ k
  have i₂ (k : ℕ) : IsIso ((H R k).map (TopCat.pullbackSnd g p)) :=
    (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap _ k
  have hmap (k : ℕ) : (H R k).map p' =
      (H R k).map (TopCat.pullbackSnd g p) ≫ (H R k).map p ≫ inv ((H R k).map g) := by
    rw [← Category.assoc, ← Functor.map_comp, hsq, Functor.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have key : IsZero ((H R m).obj (TopCat.of (p' ⁻¹' {w}))) := by
    refine isZero_fibre_of_cw (R := R) (D := range (HighCW.incl f z)) ?_ (fun k hk ↦
      (c.toRelCWComplexCellEquiv k).isEmpty_congr.2 (HighCW.isEmpty_attachCells f z k hk))
      (mem_serreFibrations_pullbackFst hp g) (fun x ↦ ?_) hm (fun x q h0 hq ↦ ?_) ?_ ?_
    · ext y
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · rintro rfl; exact ⟨z, rfl⟩
    · have := hc (g x)
      exact (TopCat.homeoOfIso (hfib x)).symm.surjective.pathConnectedSpace
        (TopCat.homeoOfIso (hfib x)).symm.continuous
    · exact (hz (g x) q h0 hq).of_iso ((H R q).mapIso (hfib x))
    · rw [hmap]; infer_instance
    · rw [hmap]; infer_instance
  have := key.of_iso ((H R m).mapIso (hfib w)).symm
  rwa [hgw] at this

end AtlasOfSpheres.FibreHomology
