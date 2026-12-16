/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.RingTheory.RegularLocalRing.Parameters
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Unramified.LocalRing
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.RegularLocalRing.Flat
public import TauCeti.RingTheory.RegularLocalRing.Smooth
public import TauCeti.RingTheory.Smooth.Regular

/-!
# Étale coordinates at a regular point with separable residue field

Let `k₀` be a field and `A` a local `k₀`-algebra, essentially of finite type, whose residue field
`κ` is separably generated over `k₀`.

* `CoefficientExtension k₀ A`: a local `A`-algebra `A'`, essentially étale over `A` (flat, formally
  étale, essentially of finite type) with the same residue field, that contains a copy of `κ` over
  `k₀` lifting the residue field.
* `nonempty_coefficientExtension`: it exists. A separating transcendence basis of `κ` over `k₀`
  lifts to `A` (`exists_lift_adjoin`), so `A` is an algebra over `K = k₀(basis)`, and `A'` is the
  localization of `A ⊗[K] κ` at the kernel of the multiplication to `κ`. No primitive element is
  needed.
* For `A` regular of dimension `d`: `A'` is regular of dimension `d`, a regular system of
  parameters of `A` is one of `A'`, and `A'` is formally smooth over `κ` and over `k₀`.
* `formallyEtale_of_isRegularParameters`: for a regular local ring `S`, essentially of finite type
  over a field `κ` that maps onto its residue field, and a regular system of parameters
  `x₁, …, x_d`, the map `κ[T₁, …, T_d]_(T) → S`, `Tᵢ ↦ xᵢ`, is formally étale.
-/

@[expose] public section

universe u v

open IsLocalRing TensorProduct

noncomputable section

namespace TauCeti

/-! ### The local ring of affine space at the origin -/

/-- The ideal of the origin in `κ[T₁, …, T_d]`: the polynomials without constant term. -/
abbrev originIdeal (κ : Type u) [CommRing κ] (d : ℕ) : Ideal (MvPolynomial (Fin d) κ) :=
  RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin d) κ →+* κ)

instance originIdeal.isPrime (κ : Type u) [CommRing κ] [IsDomain κ] (d : ℕ) :
    (originIdeal κ d).IsPrime :=
  RingHom.ker_isPrime _

/-- The local ring `κ[T₁, …, T_d]_(T₁, …, T_d)` of affine space at the origin. -/
abbrev OriginLocalRing (κ : Type u) [Field κ] (d : ℕ) : Type u :=
  Localization.AtPrime (originIdeal κ d)

theorem originIdeal_eq_span (κ : Type u) [CommRing κ] (d : ℕ) :
    originIdeal κ d = Ideal.span (Set.range MvPolynomial.X) := by
  ext p
  rw [RingHom.mem_ker, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image,
    MvPolynomial.constantCoeff_eq]
  constructor
  · intro h m hm
    have hm0 : m ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.1 hm (h0 ▸ h)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
    exact ⟨i, Set.mem_univ _, hi⟩
  · intro h
    by_contra h0
    obtain ⟨i, -, hi⟩ := h 0 (MvPolynomial.mem_support_iff.2 h0)
    exact hi rfl

/-! ### Coordinates at the origin -/

section Coordinates

variable {κ S : Type u} [Field κ] [CommRing S] [IsLocalRing S] [Algebra κ S] {d : ℕ}
  (x : Fin d → S)

/-- A polynomial that does not vanish at the origin is a unit at `Tᵢ = xᵢ`, for `xᵢ` in the
maximal ideal. -/
theorem isUnit_aeval_of_notMem_originIdeal (hx : ∀ i, x i ∈ maximalIdeal S)
    (p : (originIdeal κ d).primeCompl) : IsUnit (MvPolynomial.aeval x (p : MvPolynomial _ κ)) := by
  obtain ⟨p, hp⟩ := p
  replace hp : MvPolynomial.constantCoeff p ≠ 0 := hp
  have hmem : p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ originIdeal κ d := by
    simp [RingHom.mem_ker]
  have h : MvPolynomial.aeval x (p - MvPolynomial.C (MvPolynomial.constantCoeff p))
      ∈ maximalIdeal S := by
    have hle : originIdeal κ d ≤ (maximalIdeal S).comap (MvPolynomial.aeval x) := by
      rw [originIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simpa using hx i
    exact hle hmem
  rw [map_sub, MvPolynomial.aeval_C] at h
  refine notMem_maximalIdeal.1 fun h' ↦ ?_
  have := sub_mem h' h
  rw [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal S).ne_top
    (Ideal.eq_top_of_isUnit_mem _ this ((isUnit_iff_ne_zero.2 hp).map _))

/-- **The coordinate map** `κ[T₁, …, T_d]_(T) → S`, `Tᵢ ↦ xᵢ`, for `xᵢ` in the maximal ideal. -/
def coordinateMap (hx : ∀ i, x i ∈ maximalIdeal S) : OriginLocalRing κ d →ₐ[κ] S :=
  IsLocalization.liftAlgHom (M := (originIdeal κ d).primeCompl) (f := MvPolynomial.aeval x)
    (isUnit_aeval_of_notMem_originIdeal x hx)

theorem coordinateMap_algebraMap (hx : ∀ i, x i ∈ maximalIdeal S) (p : MvPolynomial (Fin d) κ) :
    coordinateMap x hx (algebraMap (MvPolynomial (Fin d) κ) (OriginLocalRing κ d) p) =
      MvPolynomial.aeval x p := by
  simp [coordinateMap, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

@[simp]
theorem coordinateMap_X (hx : ∀ i, x i ∈ maximalIdeal S) (i : Fin d) :
    coordinateMap x hx (algebraMap (MvPolynomial (Fin d) κ) (OriginLocalRing κ d)
      (MvPolynomial.X i)) = x i := by
  rw [coordinateMap_algebraMap, MvPolynomial.aeval_X]

/-- At a point with residue field `κ` the differentials over `κ` map onto the cotangent space:
`ds ↦ s - s(0)`. Hence the rank of `Ω[S⁄κ]`, if it is free, is at least the dimension of the
cotangent space. -/
theorem finrank_cotangentSpace_le [Module.Finite S (Ω[S⁄κ])]
    (hres : Function.Bijective (algebraMap κ (ResidueField S))) :
    Module.finrank (ResidueField S) (CotangentSpace S) ≤
      Module.finrank (ResidueField S) (ResidueField S ⊗[S] Ω[S⁄κ]) := by
  let e : κ ≃ₐ[κ] ResidueField S := AlgEquiv.ofBijective (Algebra.ofId κ _) hres
  let c : S → S := fun s ↦ s - algebraMap κ S (e.symm (residue S s))
  have hc : ∀ s, c s ∈ maximalIdeal S := fun s ↦ by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact (e.apply_symm_apply (residue S s)).symm
  let δ : S → CotangentSpace S := fun s ↦ (maximalIdeal S).toCotangent ⟨c s, hc s⟩
  have hsmul : ∀ (s : S) (m : maximalIdeal S),
      s • (maximalIdeal S).toCotangent m =
        algebraMap κ S (e.symm (residue S s)) • (maximalIdeal S).toCotangent m := by
    intro s m
    rw [← sub_eq_zero, ← sub_smul, ← map_smul, Ideal.toCotangent_eq_zero, pow_two]
    exact Ideal.mul_mem_mul (hc s) m.2
  have hadd : ∀ a b, δ (a + b) = δ a + δ b := fun a b ↦ by
    simp only [δ, ← map_add]
    congr 1
    ext
    simp only [c, map_add, Submodule.coe_add]
    ring
  have hzero : ∀ r : κ, δ (algebraMap κ S r) = 0 := fun r ↦ by
    have : e.symm (residue S (algebraMap κ S r)) = r := e.symm_apply_apply r
    simp only [δ, Ideal.toCotangent_eq_zero]
    simp only [c, this, sub_self, zero_mem]
  have hmul : ∀ a b, δ (a * b) = a • δ b + b • δ a := by
    intro a b
    simp only [δ]
    rw [hsmul a, hsmul b, algebraMap_smul, algebraMap_smul, ← LinearMap.map_smul_of_tower,
      ← LinearMap.map_smul_of_tower, ← map_add, Ideal.toCotangent_eq, pow_two]
    have : c (a * b) - (e.symm (residue S a) • c b + e.symm (residue S b) • c a) = c a * c b := by
      simp only [c, map_mul, Algebra.smul_def]
      ring
    simp only [Submodule.coe_add, SetLike.val_smul_of_tower]
    rw [this]
    exact Ideal.mul_mem_mul (hc a) (hc b)
  let D : Derivation κ S (CotangentSpace S) :=
    { toFun := δ
      map_add' := hadd
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, hmul, hzero, smul_zero, add_zero,
          algebraMap_smul]
      map_one_eq_zero' := by
        change δ 1 = 0
        rw [← map_one (algebraMap κ S), hzero]
      leibniz' := hmul }
  let f : ResidueField S ⊗[S] Ω[S⁄κ] →ₗ[ResidueField S] CotangentSpace S :=
    D.liftKaehlerDifferential.liftBaseChange (ResidueField S)
  refine LinearMap.finrank_le_finrank_of_surjective (f := f) fun z ↦ ?_
  obtain ⟨m, rfl⟩ := (maximalIdeal S).toCotangent_surjective z
  refine ⟨1 ⊗ₜ KaehlerDifferential.D κ S m, ?_⟩
  have h0 : residue S (m : S) = 0 := (residue_eq_zero_iff _).2 m.2
  simp only [f, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D]
  change δ m = _
  simp only [δ]
  congr 1
  ext
  simp [c, h0]

end Coordinates

section RegularCoordinates

variable {κ S : Type u} [Field κ] [CommRing S] [IsRegularLocalRing S] [Algebra κ S] {d : ℕ}
  (x : Fin d → S)

/-- **A regular system of parameters is a system of étale coordinates.** Let `S` be a regular local
ring, essentially of finite type over a field `κ` that maps isomorphically to its residue field.
Then `S` is formally étale over `κ[T₁, …, T_d]` by `Tᵢ ↦ xᵢ`. -/
theorem formallyEtale_aeval_of_isRegularParameters
    [Algebra.EssFiniteType κ S] (hres : Function.Bijective (algebraMap κ (ResidueField S)))
    (hx : IsRegularParameters x) :
    (MvPolynomial.aeval (R := κ) x).toRingHom.FormallyEtale := by
  let P := MvPolynomial (Fin d) κ
  let R := OriginLocalRing κ d
  let φ := coordinateMap (κ := κ) x hx.mem_maximalIdeal
  let : Algebra P S := (MvPolynomial.aeval (R := κ) x).toRingHom.toAlgebra
  let : Algebra R S := φ.toRingHom.toAlgebra
  have : IsScalarTower κ P S := .of_algebraMap_eq fun a ↦
    ((MvPolynomial.aeval (R := κ) x).commutes a).symm
  have : IsScalarTower κ R S := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have : IsScalarTower P R S := .of_algebraMap_eq fun p ↦
    (coordinateMap_algebraMap x hx.mem_maximalIdeal p).symm
  have : Algebra.EssFiniteType R S := .of_comp κ R S
  have hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (originIdeal κ d) R, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, originIdeal_eq_span, Ideal.map_span, ← hx.span_eq,
      ← Set.range_comp]
    congr 2
    funext i
    exact MvPolynomial.aeval_X x i
  have : IsLocalHom (algebraMap R S) :=
    ((local_hom_tfae (algebraMap R S)).out 1 3).mpr hmax.le
  have : Algebra.IsSeparable (ResidueField R) (ResidueField S) := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hres.2 z
    have : algebraMap κ (ResidueField S) a =
        algebraMap (ResidueField R) (ResidueField S) (residue R (algebraMap κ R a)) := by
      change residue S (algebraMap κ S a) = residue S (φ (algebraMap κ R a))
      rw [φ.commutes]
    rw [this]
    exact isSeparable_algebraMap _
  have : Algebra.FormallyUnramified R S := .of_map_maximalIdeal hmax
  have : Algebra.FormallyUnramified P R := .of_isLocalization (originIdeal κ d).primeCompl
  have : Algebra.FormallyUnramified P S := .comp P R S
  have : Algebra.FormallySmooth κ (ResidueField S) :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId κ (ResidueField S)) hres)
  have : Algebra.FormallySmooth κ S := formallySmooth_of_isRegularLocalRing
  -- `Ω[S⁄κ]` is free of rank at least `d`, and the `d xᵢ` generate it
  have : Module.Free S (Ω[S⁄κ]) := Module.free_of_flat_of_isLocalRing
  let b := (KaehlerDifferential.mvPolynomialBasis κ (Fin d)).baseChange S
  let g := KaehlerDifferential.mapBaseChange κ P S
  have hg : Function.Surjective g := fun z ↦
    (KaehlerDifferential.exact_mapBaseChange_map κ P S z).1 (Subsingleton.elim _ _)
  have hrank : d ≤ Module.finrank S (Ω[S⁄κ]) := by
    have h1 : Module.finrank (ResidueField S) (CotangentSpace S) = d := by
      have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := S)).1 inferInstance
      rw [hx.ringKrullDim_eq] at h
      exact_mod_cast h
    have h2 := finrank_cotangentSpace_le (κ := κ) (S := S) hres
    rwa [h1, Module.finrank_baseChange] at h2
  let h := g ∘ₗ b.equivFun.symm.toLinearMap
  have hh : Function.Surjective h := hg.comp b.equivFun.symm.surjective
  have hinj : Function.Injective g := by
    have hr : Module.finrank S (Ω[S⁄κ]) = d := by
      refine le_antisymm ?_ hrank
      have := LinearMap.finrank_le_finrank_of_surjective hh
      rwa [Module.finrank_fin_fun] at this
    let ε : Ω[S⁄κ] ≃ₗ[S] (Fin d → S) :=
      (Module.finBasisOfFinrankEq S (Ω[S⁄κ]) hr).equivFun
    have hε : Function.Injective (ε.toLinearMap ∘ₗ h) :=
      OrzechProperty.injective_of_surjective_endomorphism _ (ε.surjective.comp hh)
    intro y z hyz
    obtain ⟨y', rfl⟩ := b.equivFun.symm.surjective y
    obtain ⟨z', rfl⟩ := b.equivFun.symm.surjective z
    exact congrArg _ (hε (congrArg ε hyz))
  -- Jacobi–Zariski: `H₁(S⁄κ) → H₁(S⁄P) → S ⊗ Ω[P⁄κ] → Ω[S⁄κ]`
  have : Subsingleton (Algebra.H1Cotangent P S) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    have hδ : Algebra.H1Cotangent.δ κ P S y = 0 := by
      refine hinj ?_
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange κ P S).apply_apply_eq_zero y
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ κ P S y).1 hδ
    rw [Subsingleton.elim w 0, map_zero]
  have : Algebra.FormallySmooth P S := ⟨inferInstance, inferInstance⟩
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth (R := P) (A := S)

/-- **The coordinate map `κ[T₁, …, T_d]_(T) → S` at a regular system of parameters is essentially
étale**: it is formally étale and essentially of finite type. -/
theorem formallyEtale_of_isRegularParameters [Algebra.EssFiniteType κ S]
    (hres : Function.Bijective (algebraMap κ (ResidueField S))) (hx : IsRegularParameters x) :
    (coordinateMap (κ := κ) x hx.mem_maximalIdeal).toRingHom.FormallyEtale ∧
      (coordinateMap (κ := κ) x hx.mem_maximalIdeal).toRingHom.EssFiniteType := by
  let P := MvPolynomial (Fin d) κ
  let R := OriginLocalRing κ d
  let φ := coordinateMap (κ := κ) x hx.mem_maximalIdeal
  let : Algebra P S := (MvPolynomial.aeval (R := κ) x).toRingHom.toAlgebra
  let : Algebra R S := φ.toRingHom.toAlgebra
  have : IsScalarTower κ R S := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have : IsScalarTower P R S := .of_algebraMap_eq fun p ↦
    (coordinateMap_algebraMap x hx.mem_maximalIdeal p).symm
  have : Algebra.FormallyEtale P S := formallyEtale_aeval_of_isRegularParameters x hres hx
  have : Algebra.FormallyEtale R S :=
    .localization_base (originIdeal κ d).primeCompl
  have : Algebra.EssFiniteType R S := .of_comp κ R S
  exact ⟨‹Algebra.FormallyEtale R S›, ‹Algebra.EssFiniteType R S›⟩

end RegularCoordinates

/-! ### An étale extension with a coefficient field -/

/-- A separably generated residue field has a subfield `k₀(basis)`, over which it is separable,
that lifts to the local ring. -/
theorem exists_lift_adjoin (k₀ : Type v) (A : Type u) [Field k₀] [CommRing A] [IsLocalRing A]
    [Algebra k₀ A] [Algebra.IsSeparablyGenerated k₀ (ResidueField A)] :
    ∃ (K : IntermediateField k₀ (ResidueField A)) (j : K →ₐ[k₀] A),
      (∀ a, residue A (j a) = (a : ResidueField A)) ∧ Algebra.IsSeparable K (ResidueField A) := by
  obtain ⟨s, hs, hsep⟩ :=
    Algebra.IsSeparablyGenerated.isSeparable (k := k₀) (K := ResidueField A)
  let y : s → ResidueField A := (↑)
  have hy : AlgebraicIndependent k₀ y := hs.1
  choose a ha using fun i : s ↦ residue_surjective (R := A) (y i)
  have hcomp : ∀ p : MvPolynomial s k₀,
      residue A (MvPolynomial.aeval a p) = MvPolynomial.aeval y p := fun p ↦ by
    have h : (IsScalarTower.toAlgHom k₀ A (ResidueField A)).comp (MvPolynomial.aeval a) =
        MvPolynomial.aeval y := MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact ha i
    exact AlgHom.congr_fun h p
  have hu : ∀ p : nonZeroDivisors (MvPolynomial s k₀),
      IsUnit (MvPolynomial.aeval a (p : MvPolynomial s k₀)) := fun ⟨p, hp⟩ ↦ by
    refine (residue_ne_zero_iff_isUnit _).1 ?_
    rw [hcomp]
    intro h
    exact nonZeroDivisors.ne_zero hp
      (algebraicIndependent_iff.1 hy p h)
  let l : FractionRing (MvPolynomial s k₀) →ₐ[k₀] A :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial s k₀))
      (f := MvPolynomial.aeval a) hu
  have hr : IntermediateField.adjoin k₀ (Set.range y) = IntermediateField.adjoin k₀ s := by
    rw [show Set.range y = s from Subtype.range_coe]
  let ε := hy.aevalEquivField
  let j : IntermediateField.adjoin k₀ (Set.range y) →ₐ[k₀] A := l.comp ε.symm.toAlgHom
  have hj : (IsScalarTower.toAlgHom k₀ A (ResidueField A)).comp l =
      (IntermediateField.adjoin k₀ (Set.range y)).val.comp ε.toAlgHom := by
    refine IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial s k₀)) ?_
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change residue A (l (algebraMap _ _ (MvPolynomial.X i))) =
      (ε (algebraMap _ _ (MvPolynomial.X i)) : ResidueField A)
    rw [show l (algebraMap _ _ (MvPolynomial.X i)) = MvPolynomial.aeval a (MvPolynomial.X i) from
      IsLocalization.lift_eq _ _, MvPolynomial.aeval_X, ha,
      AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  refine ⟨_, j, fun b ↦ ?_, hr ▸ hsep⟩
  have := AlgHom.congr_fun hj (ε.symm b)
  change residue A (l (ε.symm b)) = (ε (ε.symm b) : ResidueField A) at this
  rwa [ε.apply_symm_apply] at this

/-- **An essentially étale local extension of `A` with the same residue field that contains a copy
of it.** -/
structure CoefficientExtension (k₀ : Type v) (A : Type u) [Field k₀] [CommRing A] [IsLocalRing A]
    [Algebra k₀ A] where
  /-- The local ring `A'`. -/
  ring : Type u
  [commRing : CommRing ring]
  [isLocalRing : IsLocalRing ring]
  [algebra : Algebra A ring]
  [algebraBase : Algebra k₀ ring]
  /-- The copy of the residue field of `A`. -/
  [algebraResidue : Algebra (ResidueField A) ring]
  [towerBase : IsScalarTower k₀ A ring]
  [towerResidue : IsScalarTower k₀ (ResidueField A) ring]
  [isLocalHom : IsLocalHom (algebraMap A ring)]
  [flat : Module.Flat A ring]
  [essFiniteType : Algebra.EssFiniteType A ring]
  [formallyEtale : Algebra.FormallyEtale A ring]
  /-- The copy of the residue field lifts the residue field: `κ → A' → κ(A')` is the map induced
  by `A → A'`. -/
  residue_algebraMap : ∀ a : ResidueField A,
    residue ring (algebraMap (ResidueField A) ring a) = ResidueField.map (algebraMap A ring) a
  /-- `A → A'` is an isomorphism on residue fields. -/
  residueMap_bijective : Function.Bijective (ResidueField.map (algebraMap A ring))

attribute [instance] CoefficientExtension.commRing CoefficientExtension.isLocalRing
  CoefficientExtension.algebra CoefficientExtension.algebraBase
  CoefficientExtension.algebraResidue CoefficientExtension.towerBase
  CoefficientExtension.towerResidue CoefficientExtension.isLocalHom CoefficientExtension.flat
  CoefficientExtension.essFiniteType CoefficientExtension.formallyEtale

/-- The second half of the construction, for any essentially étale `A`-algebra `B` with a map
`m : B → κ` onto the residue field and a section `σ` of it over `k₀`: localize at `ker m`. -/
theorem nonempty_coefficientExtension_of_section (k₀ : Type v) (A : Type u) [Field k₀]
    [CommRing A] [IsLocalRing A] [Algebra k₀ A] (B : Type u) [CommRing B] [Algebra A B]
    [Algebra k₀ B] [IsScalarTower k₀ A B] [Module.Flat A B] [Algebra.EssFiniteType A B]
    [Algebra.FormallyEtale A B] (m : B →+* ResidueField A) (σ : ResidueField A →+* B)
    (hmA : ∀ a : A, m (algebraMap A B a) = residue A a) (hmσ : ∀ x, m (σ x) = x)
    (hσ : ∀ a : k₀, σ (algebraMap k₀ (ResidueField A) a) = algebraMap k₀ B a) :
    Nonempty (CoefficientExtension k₀ A) := by
  have hm : Function.Surjective m := fun x ↦ ⟨_, hmσ x⟩
  let 𝔫 : Ideal B := RingHom.ker m
  have : 𝔫.IsMaximal := RingHom.ker_isMaximal_of_surjective m hm
  let A' := Localization.AtPrime 𝔫
  -- `e : A' → κ`, the residue map of `A'`
  let e : A' →+* ResidueField A := IsLocalization.lift (M := 𝔫.primeCompl) (g := m)
    fun s ↦ isUnit_iff_ne_zero.2 s.2
  have he : ∀ b : B, e (algebraMap B A' b) = m b := fun b ↦ IsLocalization.lift_eq _ _
  have heA : ∀ a : A, e (algebraMap A A' a) = residue A a := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A B A', he, hmA]
  let : Algebra (ResidueField A) A' := ((algebraMap B A').comp σ).toAlgebra
  have heσ : ∀ x, e (algebraMap (ResidueField A) A' x) = x := fun x ↦ by
    change e (algebraMap B A' (σ x)) = x
    rw [he, hmσ]
  have hesurj : Function.Surjective e := fun x ↦ ⟨_, heσ x⟩
  have hker : RingHom.ker e = maximalIdeal A' :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective e hesurj)
  have hres : ∀ z w : A', e z = e w → residue A' z = residue A' w := fun z w h ↦ by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← hker, RingHom.mem_ker, map_sub, h,
      sub_self]
  have : IsLocalHom (algebraMap A A') := by
    refine ((local_hom_tfae (algebraMap A A')).out 3 1).mp ?_
    refine Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_
    rw [Ideal.mem_comap, ← hker, RingHom.mem_ker, heA, residue_eq_zero_iff]
    exact ha
  have : IsScalarTower k₀ (ResidueField A) A' := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k₀ B A', ← hσ]
    rfl
  have : Module.Flat B A' := IsLocalization.flat A' 𝔫.primeCompl
  have : Module.Flat A A' := .trans A B A'
  have : Algebra.EssFiniteType B A' := .of_isLocalization A' 𝔫.primeCompl
  have : Algebra.EssFiniteType A A' := .comp A B A'
  have : Algebra.FormallyEtale B A' := .of_isLocalization 𝔫.primeCompl
  have : Algebra.FormallyEtale A A' := .comp A B A'
  have hmap : ∀ a : A, ResidueField.map (algebraMap A A') (residue A a) =
      residue A' (algebraMap A A' a) := fun _ ↦ rfl
  have hsec : ∀ x, residue A' (algebraMap (ResidueField A) A' x) =
      ResidueField.map (algebraMap A A') x := fun x ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective (R := A) x
    rw [hmap]
    exact hres _ _ ((heσ _).trans (heA a).symm)
  refine ⟨{ ring := A', residue_algebraMap := hsec, residueMap_bijective :=
    ⟨(ResidueField.map (algebraMap A A')).injective, fun z ↦ ?_⟩ }⟩
  obtain ⟨z, rfl⟩ := residue_surjective (R := A') z
  refine ⟨e z, ?_⟩
  rw [← hsec]
  exact hres _ _ (heσ _)

/-- **The extension exists**, if the residue field of `A` is separably generated over `k₀`. -/
theorem nonempty_coefficientExtension (k₀ : Type v) (A : Type u) [Field k₀] [CommRing A]
    [IsLocalRing A] [Algebra k₀ A] [Algebra.EssFiniteType k₀ A]
    [Algebra.IsSeparablyGenerated k₀ (ResidueField A)] :
    Nonempty (CoefficientExtension k₀ A) := by
  obtain ⟨K, j, hj, hsep⟩ := exists_lift_adjoin k₀ A
  let : Algebra K A := j.toRingHom.toAlgebra
  have : IsScalarTower k₀ K A := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  have : IsScalarTower K A (ResidueField A) := .of_algebraMap_eq fun a ↦ (hj a).symm
  have : Algebra.EssFiniteType k₀ (ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k₀ A (ResidueField A))
      (residue_surjective (R := A))
  have : Algebra.EssFiniteType K (ResidueField A) := .of_comp k₀ K (ResidueField A)
  have : Module.Finite K (ResidueField A) := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.FormallyEtale K (ResidueField A) := .of_isSeparable K (ResidueField A)
  -- `B = A ⊗[K] κ`, finite étale over `A`, and the multiplication `m : B → κ`
  let m : A ⊗[K] ResidueField A →ₐ[K] ResidueField A :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K A (ResidueField A))
      (AlgHom.id K (ResidueField A)) fun _ _ ↦ Commute.all _ _
  let σ : ResidueField A →ₐ[K] A ⊗[K] ResidueField A := Algebra.TensorProduct.includeRight
  refine nonempty_coefficientExtension_of_section k₀ A (A ⊗[K] ResidueField A) m.toRingHom
    σ.toRingHom (fun a ↦ ?_) (fun x ↦ ?_) (fun a ↦ ?_)
  · change m (a ⊗ₜ 1) = residue A a
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  · change m (1 ⊗ₜ x) = x
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  · change (1 : A) ⊗ₜ[K] (algebraMap k₀ (ResidueField A) a) = (algebraMap k₀ A a) ⊗ₜ[K] 1
    rw [IsScalarTower.algebraMap_apply k₀ K A, IsScalarTower.algebraMap_apply k₀ K
      (ResidueField A), Algebra.algebraMap_eq_smul_one (algebraMap k₀ K a),
      Algebra.algebraMap_eq_smul_one (algebraMap k₀ K a), smul_tmul]

namespace CoefficientExtension

section IsLocalRing

variable {k₀ : Type v} {A : Type u} [Field k₀] [CommRing A] [IsLocalRing A] [Algebra k₀ A]
  (C : CoefficientExtension k₀ A)

/-- `κ` maps isomorphically to the residue field of `A'`. -/
theorem bijective_residue_algebraMap :
    Function.Bijective fun a : ResidueField A ↦
      residue C.ring (algebraMap (ResidueField A) C.ring a) := by
  rw [funext C.residue_algebraMap]
  exact C.residueMap_bijective

/-- `A'` is essentially of finite type over the copy of the residue field. -/
theorem essFiniteType_residueField [Algebra.EssFiniteType k₀ A] :
    Algebra.EssFiniteType (ResidueField A) C.ring := by
  have : Algebra.EssFiniteType k₀ C.ring := .comp k₀ A C.ring
  exact .of_comp k₀ (ResidueField A) C.ring

/-- `𝔪_A` generates the maximal ideal of `A'`. -/
theorem map_maximalIdeal :
    (maximalIdeal A).map (algebraMap A C.ring) = maximalIdeal C.ring :=
  Algebra.FormallyUnramified.map_maximalIdeal

theorem ringKrullDim_eq [IsNoetherianRing A] :
    ringKrullDim C.ring = ringKrullDim A :=
  have := Algebra.EssFiniteType.isNoetherianRing A C.ring
  TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq C.map_maximalIdeal

/-- A regular system of parameters of `A` is one of `A'`. -/
theorem isRegularParameters [IsNoetherianRing A] {d : ℕ} {x : Fin d → A}
    (hx : IsRegularParameters x) :
    IsRegularParameters fun i ↦ algebraMap A C.ring (x i) where
  span_eq := by
    rw [← C.map_maximalIdeal, ← hx.span_eq, Ideal.map_span, ← Set.range_comp]
    rfl
  ringKrullDim_eq := C.ringKrullDim_eq.trans hx.ringKrullDim_eq

/-- The coordinate map `κ[T₁, …, T_d]_(T) → A'`, `Tᵢ ↦ πᵢ`, of a regular system of parameters
of `A`. -/
def coordinates [IsNoetherianRing A] {d : ℕ} {x : Fin d → A} (hx : IsRegularParameters x) :
    OriginLocalRing (ResidueField A) d →ₐ[ResidueField A] C.ring :=
  coordinateMap (fun i ↦ algebraMap A C.ring (x i)) (C.isRegularParameters hx).mem_maximalIdeal

@[simp]
theorem coordinates_X [IsNoetherianRing A] {d : ℕ} {x : Fin d → A} (hx : IsRegularParameters x)
    (i : Fin d) :
    C.coordinates hx (algebraMap (MvPolynomial (Fin d) (ResidueField A))
      (OriginLocalRing (ResidueField A) d) (MvPolynomial.X i)) = algebraMap A C.ring (x i) :=
  coordinateMap_X _ _ i

end IsLocalRing

section IsRegularLocalRing

variable {k₀ : Type v} {A : Type u} [Field k₀] [CommRing A] [IsRegularLocalRing A]
  [Algebra k₀ A] (C : CoefficientExtension k₀ A)

/-- `A'` is regular when `A` is. -/
theorem isRegularLocalRing : IsRegularLocalRing C.ring :=
  TauCeti.IsRegularLocalRing.of_flat_of_formallyUnramified (R := A)

/-- `A'` is formally smooth over its coefficient field. -/
theorem formallySmooth_residueField [Algebra.EssFiniteType k₀ A] :
    Algebra.FormallySmooth (ResidueField A) C.ring :=
  have := C.isRegularLocalRing
  have := C.essFiniteType_residueField
  letI : Algebra (ResidueField A) (ResidueField C.ring) := ResidueField.algebra C.ring
  have : Algebra.FormallySmooth (ResidueField A) (ResidueField C.ring) :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId (ResidueField A) (ResidueField C.ring))
      C.bijective_residue_algebraMap)
  formallySmooth_of_isRegularLocalRing

/-- `A'` is formally smooth over `k₀`. -/
theorem formallySmooth [Algebra.EssFiniteType k₀ A]
    [Algebra.IsSeparablyGenerated k₀ (ResidueField A)] :
    Algebra.FormallySmooth k₀ C.ring := by
  have : Algebra.FormallySmooth k₀ (ResidueField A) := by
    obtain ⟨s, hs, hsep⟩ :=
      Algebra.IsSeparablyGenerated.isSeparable (k := k₀) (K := ResidueField A)
    have : Algebra.IsSeparable
        (IntermediateField.adjoin k₀ (Set.range ((↑) : s → ResidueField A))) (ResidueField A) := by
      rw [Subtype.range_coe]
      exact hsep
    exact .of_algebraicIndependent_of_isSeparable hs.1
  have := C.formallySmooth_residueField
  exact .comp k₀ (ResidueField A) C.ring

/-- **The coordinate map is essentially étale**: formally étale and essentially of finite type. -/
theorem formallyEtale_coordinates [Algebra.EssFiniteType k₀ A] {d : ℕ}
    {x : Fin d → A} (hx : IsRegularParameters x) :
    (C.coordinates hx).toRingHom.FormallyEtale ∧ (C.coordinates hx).toRingHom.EssFiniteType := by
  have := C.isRegularLocalRing
  have := C.essFiniteType_residueField
  exact formallyEtale_of_isRegularParameters _ C.bijective_residue_algebraMap
    (C.isRegularParameters hx)

end IsRegularLocalRing

end CoefficientExtension

end TauCeti
