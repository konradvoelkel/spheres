import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Comparison
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import Mathlib.RingTheory.Spectrum.Maximal.Localization

/-!
# When a homomorphism of Chevalley groups over `ℤ` is an isomorphism

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

TauCeti's Chevalley groups are given by Chevalley data: a faithful representation of the Lie algebra
with an admissible lattice. This file compares the groups of two data of the same type whose weights
span the whole weight lattice.

## Main results

* `universalPoint_mem`: a condition on matrices that is detected by
  injective ring homomorphisms and holds for the elements of the simple root subgroups holds for the
  universal point, so for all points. This is the density of the big cell, which TauCeti proves.
* `bijective_of_root`: *a homomorphism of point functors that is the identity on the simple root
  subgroups is bijective, over every commutative ring.* Over a field it is injective, because
  TauCeti's comparison of the two groups is inverse to it. Over a local ring it is surjective,
  because the root subgroups generate. Then the universal point over the coordinate ring `O` lifts
  over every localization of `O` at a maximal ideal, the lifts agree in the fraction field, and the
  intersection of the localizations is `O`.

## Generality

Every valid Dynkin type, both data with weight lattice `⊤` (the simply connected form), every
commutative ring.

## References

None was read for this file.
-/

universe u

open TauCeti TauCeti.DynkinType TauCeti.DynkinType.ChevalleyDatum

noncomputable section

namespace AtlasOfSpheres.Chevalley

variable {t : DynkinType} {ht : t.Valid}

/-- The element of a simple root subgroup, or of its opposite, with a given parameter. -/
def sr (D : ChevalleyDatum t ht) (A : Type*) [CommRing A] :
    Fin t.rank ⊕ Fin t.rank → Multiplicative A →* D.points A
  | .inl i => D.rootSubgroupPoints (t.simpleIndex ht i) A
  | .inr i => D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) A

/-- The map of points that a ring homomorphism induces. -/
def pmap (D : ChevalleyDatum t ht) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    D.points A →* D.points B :=
  (D.pointsPresentation A).map (D.pointsPresentation B) f

section Basic

variable (D : ChevalleyDatum t ht) {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

lemma coe_pmap (f : A →+* B) (g : D.points A) :
    (pmap D f g : Matrix.GeneralLinearGroup (Fin D.dim) B) =
      Matrix.GeneralLinearGroup.map f g :=
  (D.pointsPresentation A).coe_map (D.pointsPresentation B) f g

lemma pmap_injective {f : A →+* B} (hf : Function.Injective f) : Function.Injective (pmap D f) :=
  (D.pointsPresentation A).map_injective (D.pointsPresentation B) hf

lemma pmap_comp (f : A →+* B) (g : B →+* C) (x : D.points A) :
    pmap D (g.comp f) x = pmap D g (pmap D f x) :=
  DFunLike.congr_fun ((D.pointsPresentation A).map_comp (D.pointsPresentation B)
    (D.pointsPresentation C) f g) x

lemma pmap_id (x : D.points A) : pmap D (RingHom.id A) x = x :=
  DFunLike.congr_fun (D.pointsPresentation A).map_id x

lemma pmap_eval (g : D.points A) : pmap D (D.evalRingHom g) D.universalPoint = g :=
  D.map_evalRingHom_universalPoint g

/-- A matrix is a point if it is one after an injective ring homomorphism. -/
lemma mem_points_of_map {f : A →+* B} (hf : Function.Injective f)
    {g : Matrix.GeneralLinearGroup (Fin D.dim) A}
    (h : Matrix.GeneralLinearGroup.map f g ∈ D.points B) : g ∈ D.points A := by
  obtain ⟨x, hx⟩ := ((D.pointsPresentation B).mem_range_map_iff (D.pointsPresentation A) hf
    (x := ⟨_, h⟩)).2 ⟨g, rfl⟩
  have e : Matrix.GeneralLinearGroup.map f (x : Matrix.GeneralLinearGroup (Fin D.dim) A) =
      Matrix.GeneralLinearGroup.map f g :=
    (coe_pmap D f x).symm.trans (congrArg Subtype.val hx)
  have hi : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin D.dim) f) :=
    Matrix.GeneralLinearGroup.map_injective hf
  rw [← hi e]
  exact x.2

lemma map_mem_points (f : A →+* B) {g : Matrix.GeneralLinearGroup (Fin D.dim) A}
    (h : g ∈ D.points A) : Matrix.GeneralLinearGroup.map f g ∈ D.points B := by
  rw [← coe_pmap D f ⟨g, h⟩]
  exact (pmap D f ⟨g, h⟩).2

lemma pmap_sr (f : A →+* B) (k) (a : Multiplicative A) :
    pmap D f (sr D A k a) = sr D B k (Multiplicative.ofAdd (f a.toAdd)) := by
  rcases k with i | i
  · exact D.map_rootSubgroupPoints f _ a
  · exact D.map_rootSubgroupPoints f _ a

/-- The elements of the simple root subgroups and their opposites generate the elementary
subgroup. -/
lemma elementary_le {H : Subgroup (D.points A)} (h : ∀ k a, sr D A k a ∈ H) :
    D.elementarySubgroup A ≤ H := by
  rw [D.elementarySubgroup_eq_closure_simpleRootPair, Subgroup.closure_le]
  rintro _ hg
  obtain ⟨i, ⟨a, rfl⟩ | ⟨a, rfl⟩⟩ := Set.mem_iUnion.1 hg
  · exact h (.inl i) a
  · exact h (.inr i) a

end Basic

section Universal

variable (D : ChevalleyDatum t ht) (hD : D.weightLattice = ⊤)

lemma eval_generic_injective : Function.Injective (D.evalRingHom D.genericBigCellPoint) := by
  rw [D.evalRingHom_eq_mulEquiv_symm]
  exact D.ofConv_symm_genericBigCellPoint_injective

include hD in
lemma generic_mem : D.genericBigCellPoint ∈ D.elementarySubgroup t.BigCellCoordinateRing := by
  obtain ⟨l, l', -, -, -, -, e, -⟩ :=
    exists_list_prod_eq_genericBigCellPoint.{0} D
  have h (l : List (Fin t.numRoots)) : (l.map fun γ ↦ D.rootSubgroupPoints γ _
      (Multiplicative.ofAdd (t.bigCellRootCoordinate γ))).prod ∈
        D.elementarySubgroup t.BigCellCoordinateRing :=
    Subgroup.list_prod_mem _ fun x hx ↦ by
      obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hx
      exact D.rootSubgroupPoints_mem_elementarySubgroup _ _ _
  rw [e]
  exact mul_mem (mul_mem (h l)
    (D.range_torusPoints_le_elementarySubgroup_of_weightLattice_eq_top _ hD ⟨_, rfl⟩)) (h l')

include hD in
/-- *Conditions on the points are checked on the simple root subgroups.* -/
theorem universalPoint_mem
    (Q : ∀ (A : Type) [CommRing A], Subgroup (Matrix.GeneralLinearGroup (Fin D.dim) A))
    (hQ : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B), Function.Injective f →
      ∀ g, Matrix.GeneralLinearGroup.map f g ∈ Q B → g ∈ Q A)
    (hr : ∀ (A : Type) [CommRing A] (k a),
      (sr D A k a : Matrix.GeneralLinearGroup (Fin D.dim) A) ∈ Q A) :
    (D.universalPoint : Matrix.GeneralLinearGroup (Fin D.dim) _) ∈ Q D.coordinateHopfAlgebra := by
  refine hQ _ _ (D.evalRingHom D.genericBigCellPoint) (eval_generic_injective D) _ ?_
  rw [← coe_pmap, pmap_eval]
  exact elementary_le D (H := (Q _).comap (D.points _).subtype) (fun k a ↦ hr _ k a)
    (generic_mem D hD)

end Universal

section Rigid

variable (S D : ChevalleyDatum t ht) (hS : S.weightLattice = ⊤) (hD : D.weightLattice = ⊤)

section Zero

variable (p : ∀ (A : Type) [CommRing A], S.points A →* D.points A)
  (hp : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (g : S.points A),
    p B (pmap S f g) = pmap D f (p A g))
  (hr : ∀ (A : Type) [CommRing A] (k a), p A (sr S A k a) = sr D A k a)

include hS hD hr in
/-- Over a field the comparison of TauCeti is inverse to the homomorphism. -/
lemma injective_field (K : Type) [Field K] : Function.Injective (p K) := by
  have h : S.weightLattice ≤ D.weightLattice := hD ▸ le_top
  let j : S.elementarySubgroup K →* D.elementarySubgroup K :=
    ((p K).comp (S.elementarySubgroup K).subtype).codRestrict _ fun x ↦ by
      rw [D.elementarySubgroup_eq_top_of_weightLattice_eq_top K hD]
      exact Subgroup.mem_top _
  have e : (elementaryComparison K S h).comp j = (S.elementarySubgroup K).subtype := by
    refine S.elementarySubgroup_hom_ext K (fun i a ↦ ?_) fun i a ↦ ?_
    · refine Eq.trans (congrArg (elementaryComparison K S h)
        (Subtype.ext (hr K (.inl i) a) :
          _ = ⟨sr D K (.inl i) a, D.rootSubgroupPoints_mem_elementarySubgroup _ _ _⟩))
        (elementaryComparison_rootSubgroupPoints S h _ a)
    · refine Eq.trans (congrArg (elementaryComparison K S h)
        (Subtype.ext (hr K (.inr i) a) :
          _ = ⟨sr D K (.inr i) a, D.rootSubgroupPoints_mem_elementarySubgroup _ _ _⟩))
        (elementaryComparison_rootSubgroupPoints S h _ a)
  intro x y hxy
  have m (z : S.points K) : z ∈ S.elementarySubgroup K := by
    rw [S.elementarySubgroup_eq_top_of_weightLattice_eq_top K hS]
    exact Subgroup.mem_top _
  have k : j ⟨x, m x⟩ = j ⟨y, m y⟩ := Subtype.ext hxy
  exact (DFunLike.congr_fun e ⟨x, m x⟩).symm.trans
    ((congrArg (elementaryComparison K S h) k).trans (DFunLike.congr_fun e ⟨y, m y⟩))

include hD hr in
/-- Over a local ring the root subgroups generate. -/
lemma surjective_local (A : Type) [CommRing A] [IsLocalRing A] : Function.Surjective (p A) := by
  intro x
  have h := elementary_le D (H := (p A).range) fun k a ↦ ⟨_, hr A k a⟩
  rw [D.elementarySubgroup_eq_top_of_weightLattice_eq_top A hD] at h
  exact h (Subgroup.mem_top x)

include hS hD hp hr in
/-- The points over a domain lift. -/
lemma surjective_domain (R : Type) [CommRing R] [IsDomain R] : Function.Surjective (p R) := by
  intro x
  let K := FractionRing R
  let i : R →+* K := algebraMap R K
  have hi : Function.Injective i := IsFractionRing.injective R K
  obtain ⟨z, hz⟩ := surjective_local S D hD p hr K (pmap D i x)
  have key : ∀ v : MaximalSpectrum R, ∀ a b,
      (z : Matrix.GeneralLinearGroup (Fin S.dim) K) a b ∈
        Localization.subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors ∧
      ((z : Matrix.GeneralLinearGroup (Fin S.dim) K)⁻¹ :
          Matrix.GeneralLinearGroup (Fin S.dim) K) a b ∈
        Localization.subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors := by
    intro v a b
    let O := Localization.subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors
    have : IsLocalization.AtPrime O v.asIdeal :=
      Localization.subalgebra.isLocalization_ofField K _ _
    have : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O v.asIdeal
    obtain ⟨w, hw⟩ := surjective_local S D hD p hr O (pmap D (algebraMap R O) x)
    have e : pmap S O.val.toRingHom w = z := by
      refine injective_field S D hS hD p hr K ?_
      rw [hp, hw, hz, ← pmap_comp]
      rfl
    rw [← e, coe_pmap, ← map_inv]
    exact ⟨(w.1 a b).2, (w.1⁻¹ a b).2⟩
  have bot {c : K} (h : ∀ v : MaximalSpectrum R, c ∈
      Localization.subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) :
      c ∈ i.range := by
    have := Algebra.mem_iInf.2 h
    rw [MaximalSpectrum.iInf_localization_eq_bot R K] at this
    exact Algebra.mem_bot.1 this
  have hz' : (z : Matrix.GeneralLinearGroup (Fin S.dim) K) ∈
      (Matrix.GeneralLinearGroup.map (n := Fin S.dim) i).range :=
    (Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective hi).2
      ⟨fun a b ↦ bot fun v ↦ (key v a b).1, fun a b ↦ bot fun v ↦ (key v a b).2⟩
  obtain ⟨y, hy⟩ := ((S.pointsPresentation K).mem_range_map_iff (S.pointsPresentation R) hi).2 hz'
  refine ⟨y, pmap_injective D hi ?_⟩
  rw [← hp, ← hz]
  exact congrArg _ hy

end Zero

variable (p : ∀ (A : Type) [CommRing A], S.points A →* D.points A)
  (hp : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (g : S.points A),
    p B (pmap S f g) = pmap D f (p A g))
  (hr : ∀ (A : Type) [CommRing A] (k a), p A (sr S A k a) = sr D A k a)
  {A : Type u} [CommRing A] (q : S.points A →* D.points A)
  (hq : ∀ (B : Type) [CommRing B] (f : B →+* A) (g : S.points B), q (pmap S f g) = pmap D f (p B g))

include hS hD hp hr hq in
/-- *A homomorphism that is the identity on the simple root subgroups is bijective.* The
homomorphism is given over the rings in `Type` and, compatibly, over `A`. -/
theorem bijective_of_root : Function.Bijective q := by
  obtain ⟨s, hs⟩ := surjective_domain S D hS hD p hp hr D.coordinateHopfAlgebra D.universalPoint
  -- the universal point of `S` comes from `s`
  let φ := D.evalRingHom (p _ S.universalPoint)
  have hφ : pmap S φ s = S.universalPoint := by
    let K := FractionRing S.coordinateHopfAlgebra
    let i : S.coordinateHopfAlgebra →+* K := algebraMap _ K
    have hi : Function.Injective i := IsFractionRing.injective _ K
    refine pmap_injective S hi (injective_field S D hS hD p hr K ?_)
    rw [hp, hp, hp, hs, pmap_eval]
  constructor
  · intro x y h
    have e (x : S.points A) : D.evalRingHom (q x) = (S.evalRingHom x).comp φ := by
      refine D.coordinateHopfAlgebra_ringHom_ext ?_
      change pmap D _ _ = pmap D _ _
      rw [pmap_eval, pmap_comp, pmap_eval, ← hq, pmap_eval]
    have e' : (S.evalRingHom x).comp φ = (S.evalRingHom y).comp φ := by rw [← e, ← e, h]
    rw [← pmap_eval S x, ← pmap_eval S y, ← hφ, ← pmap_comp, ← pmap_comp, e']
  · intro x
    exact ⟨pmap S (D.evalRingHom x) s, by rw [hq, hs, pmap_eval]⟩

end Rigid

end AtlasOfSpheres.Chevalley
