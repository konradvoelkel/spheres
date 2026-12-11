import AtlasOfSpheres.SmoothNisnevich
import TauCeti.RingTheory.MilnorK.Grading
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The sheaf of Milnor symbols on smooth schemes, and why it is not `𝐊^M_n` over `𝔽₂`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

**The sheaf.** For a scheme `S` and `n : ℕ`, the presheaf of symbols on `Sm/S` is
`U ↦ K^M_n(Γ(U, 𝒪_U))`, with TauCeti's Milnor K-theory of a commutative ring (the tensor algebra of
the units modulo the Steinberg products: the naive Milnor K-theory) and its functoriality in the
ring (`milnorSymbolsPresheaf`). Its Nisnevich sheafification is `KMSymbolsOn S n`; over a ring `k`,
`KMSymbols k n`. This is the definition of the Milnor K-sheaf in Kerz, *The Gersten conjecture for
Milnor K-theory* (Invent. Math. 175, 2009), Definition 2.1, there for the Zariski topology; by his
Gersten theorem it is the unramified sheaf of the atlas's sources over an infinite field. It is
**not** the placeholder `KM` of `Core.lean`, which stays an axiom, and no comparison with an
unramified sheaf is stated here: there is no unramified sheaf in Lean yet.

Proved about it: in degree `0` the presheaf is the constant presheaf `ℤ` and the sheaf is `ZSheaf`
(`kmSymbolsZeroIso`); in degree `1` the presheaf is the presheaf of units and the sheaf is `GmSheaf`
(`kmSymbolsOneIso`).

**The lemma over `𝔽₂`.** Three statements about rings, no sheaves:

* `add_ne_one_of_card_eq_two`: a commutative ring with a homomorphism to a ring of two elements has
  no two units `a`, `b` with `a + b = 1`; so a local ring with residue field `𝔽₂` has none
  (`IsLocalRing.add_ne_one_of_card_residueField_eq_two`).
* `milnorK_mk_bijective`: for such a ring there are no Steinberg products, and Milnor K-theory is
  the whole tensor algebra of the units.
* `exists_mem_degree_two_ne_zero_map_eq_zero`: let `R` be a commutative ring with a homomorphism to
  the dual numbers `𝔽₂[ε]` (a tangent vector at an `𝔽₂`-point) and a unit `a` whose image has
  non-zero `ε`-part. Then `{a, a} ≠ 0` in `K^M_2(R)`, while `{a, a} = {a, -1} = 0` in `K^M_2` of
  every field of characteristic `2` that `R` maps to. The instance
  `exists_symbol_affineLine_ne_zero_map_eq_zero`: `R = 𝔽₂[t, (1+t)⁻¹]`, the functions on the affine
  line without the point `1`, with `a = 1 + t`, the tangent vector at `0` and the function field
  `𝔽₂(t)`.

The failure is in the literature: Kerz, *Milnor K-theory of local rings with finite residue fields*
(J. Algebraic Geom. 19, 2010), says in the introduction that the naive Milnor K-theory of local
rings does not satisfy the Gersten conjecture, with the example `𝔽₂[t]_(t)` in Remark 11, where the
naive `K^M_2` is not `K_2`. The proofs here are elementary and independent of it.

What this says about the sheaf, and what is not formalized: the hypothesis holds for the functions
on every étale neighbourhood of the origin of the affine line over `𝔽₂` that has an `𝔽₂`-point
above the origin, so the class of `{1+t, 1+t}` is not zero in the stalk of the sheaf of symbols at
the origin, and it vanishes at the generic point. A stalk of an unramified sheaf injects into its
generic stalk. The passage to the stalk (a filtered colimit) is not in Lean.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### The sheaf of symbols -/

/-- The degree-`n` Milnor K-group of a commutative ring (TauCeti's naive Milnor K-theory), as a
functor to abelian groups. -/
def milnorKDegree (n : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (MilnorK.degree R n)
  map f := AddCommGrpCat.ofHom (MilnorK.degreeMap f.hom n).toAddMonoidHom
  map_id R := by
    ext x
    exact congr($(MilnorK.degreeMap_id R n) x)
  map_comp f g := by
    ext x
    exact congr($(MilnorK.degreeMap_comp g.hom f.hom n) x)

/-- The forgetful functor from smooth `S`-schemes to schemes. -/
abbrev SmSite.toScheme (S : Scheme.{u}) : SmSite S ⥤ Scheme.{u} :=
  MorphismProperty.Over.forget @Smooth ⊤ S ⋙ Over.forget S

/-- **The presheaf of symbols** `U ↦ K^M_n(Γ(U, 𝒪_U))` on smooth `S`-schemes. -/
def milnorSymbolsPresheaf (S : Scheme.{u}) (n : ℕ) : (SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (SmSite.toScheme S).op ⋙ Scheme.Γ ⋙ milnorKDegree n

/-- **The sheaf of symbols** on smooth `S`-schemes: the Nisnevich sheafification of the presheaf
`U ↦ K^M_n(Γ(U, 𝒪_U))`. -/
def KMSymbolsOn (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  (presheafToSheaf _ _).obj (milnorSymbolsPresheaf S n)

/-- The sheaf of symbols on smooth `k`-schemes (Kerz 2009, Definition 2.1, for the Nisnevich
topology). Over an infinite field it is the unramified Milnor K-sheaf by Kerz's Gersten theorem;
over `𝔽₂` it is not (`exists_mem_degree_two_ne_zero_map_eq_zero`). -/
def KMSymbols (k : Type u) [CommRing k] (n : ℕ) : AbSheaf k :=
  KMSymbolsOn (Spec (CommRingCat.of k)) n

/-- The identification `ℤ ≃ K^M_0(R)` is natural in the ring. -/
theorem degreeMap_degreeZeroEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℤ) :
    MilnorK.degreeMap f 0 (MilnorK.degreeZeroEquiv m) = MilnorK.degreeZeroEquiv m :=
  Subtype.ext (by
    rw [MilnorK.coe_degreeMap, MilnorK.coe_degreeZeroEquiv, MilnorK.coe_degreeZeroEquiv,
      map_intCast])

/-- The identification `Rˣ ≃ K^M_1(R)` is natural in the ring. -/
theorem degreeMap_degreeOneEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Additive Rˣ) :
    MilnorK.degreeMap f 1 (MilnorK.degreeOneEquiv a) =
      MilnorK.degreeOneEquiv (Additive.ofMul (Units.map (f : R →* S) a.toMul)) :=
  Subtype.ext (by
    rw [MilnorK.coe_degreeMap, MilnorK.coe_degreeOneEquiv, MilnorK.coe_degreeOneEquiv,
      MilnorK.map_ofUnit]
    rfl)

/-- In degree `0` the presheaf of symbols is the constant presheaf `ℤ`. -/
def milnorSymbolsPresheafZeroIso (S : Scheme.{u}) :
    (Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅ milnorSymbolsPresheaf S 0 :=
  NatIso.ofComponents
    (fun U ↦ (AddEquiv.ulift.trans (MilnorK.degreeZeroEquiv
      (R := Γ((SmSite.toScheme S).obj U.unop, ⊤))).toAddEquiv).toAddCommGrpIso)
    fun f ↦ by
      ext x
      exact (degreeMap_degreeZeroEquiv _ x.down).symm

/-- In degree `0` the sheaf of symbols is the constant sheaf `ℤ`. -/
def kmSymbolsZeroIso (k : Type u) [CommRing k] : ZSheaf k ≅ KMSymbols k 0 :=
  (presheafToSheaf _ _).mapIso (milnorSymbolsPresheafZeroIso _)

/-- In degree `1` the presheaf of symbols is the presheaf of units. -/
def milnorSymbolsPresheafOneIso (S : Scheme.{u}) :
    (MorphismProperty.Over.forget @Smooth ⊤ S).op ⋙ (Scheme.Gm S).obj ≅
      milnorSymbolsPresheaf S 1 :=
  NatIso.ofComponents
    (fun U ↦ (MilnorK.degreeOneEquiv
      (R := Γ((SmSite.toScheme S).obj U.unop, ⊤))).toAddEquiv.toAddCommGrpIso)
    fun {U V} f ↦ by
      ext x
      exact (degreeMap_degreeOneEquiv (R := Γ((SmSite.toScheme S).obj U.unop, ⊤))
        (S := Γ((SmSite.toScheme S).obj V.unop, ⊤))
        ((SmSite.toScheme S).map f.unop).appTop.hom x).symm

/-- In degree `1` the sheaf of symbols is `𝔾ₘ`. -/
def kmSymbolsOneIso (k : Type u) [CommRing k] : GmSheaf k ≅ KMSymbols k 1 :=
  (presheafToSheaf _ _).mapIso (milnorSymbolsPresheafOneIso _)

/-! ### Rings without Steinberg pairs -/

/-- In a ring of two elements every unit is `1`. -/
theorem Units.val_eq_one_of_card_eq_two {κ : Type*} [CommRing κ] [Nontrivial κ]
    (hκ : Nat.card κ = 2) (u : κˣ) : (u : κ) = 1 := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (0 : κ)).1 hκ
  rw [hy u u.ne_zero, hy 1 one_ne_zero]

/-- A commutative ring with a homomorphism to a ring of two elements has no two units with sum
`1`: no Steinberg pairs. -/
theorem add_ne_one_of_card_eq_two {R κ : Type*} [CommRing R] [CommRing κ] [Nontrivial κ]
    (π : R →+* κ) (hκ : Nat.card κ = 2) (a b : Rˣ) : (a : R) + b ≠ 1 := by
  intro h
  have ha : π a = 1 := Units.val_eq_one_of_card_eq_two hκ (Units.map (π : R →* κ) a)
  have hb : π b = 1 := Units.val_eq_one_of_card_eq_two hκ (Units.map (π : R →* κ) b)
  have h' := congrArg π h
  rw [map_add, map_one, ha, hb] at h'
  simp at h'

/-- A local ring with residue field `𝔽₂` has no Steinberg pairs. -/
theorem IsLocalRing.add_ne_one_of_card_residueField_eq_two {R : Type*} [CommRing R]
    [IsLocalRing R] (h : Nat.card (IsLocalRing.ResidueField R) = 2) (a b : Rˣ) :
    (a : R) + b ≠ 1 :=
  add_ne_one_of_card_eq_two (IsLocalRing.residue R) h a b

/-- **Without Steinberg pairs, Milnor K-theory is the tensor algebra of the units.** -/
theorem milnorK_mk_bijective {R : Type*} [CommRing R] (h : ∀ a b : Rˣ, (a : R) + b ≠ 1) :
    Function.Bijective (MilnorK.mk (R := R)) := by
  refine ⟨?_, MilnorK.mk_surjective⟩
  let g : MilnorK R →+* TensorAlgebra ℤ (Additive Rˣ) :=
    MilnorK.lift (TensorAlgebra.ι ℤ).toAddMonoidHom fun a b hab ↦ (h a b hab).elim
  have key : (g.comp MilnorK.mk).toIntAlgHom = AlgHom.id ℤ _ :=
    TensorAlgebra.hom_ext (LinearMap.ext fun x ↦ by
      change g (MilnorK.mk (TensorAlgebra.ι ℤ x)) = TensorAlgebra.ι ℤ x
      rw [MilnorK.mk_ι]
      exact MilnorK.lift_ofUnit _ _ _)
  intro s t hst
  have hs : g (MilnorK.mk s) = s := congr($key s)
  have ht : g (MilnorK.mk t) = t := congr($key t)
  rw [← hs, ← ht, hst]

/-! ### The symbol `{a, a}` near an `𝔽₂`-point -/

/-- The constant part of a dual number over `𝔽₂`, as a ring homomorphism. -/
def dualNumberFst : DualNumber (ZMod 2) →+* ZMod 2 :=
  (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom

/-- The constant part of a unit of `𝔽₂[ε]` is `1`. -/
theorem dualNumber_fst_unit (u : (DualNumber (ZMod 2))ˣ) :
    TrivSqZeroExt.fst (u : DualNumber (ZMod 2)) = 1 :=
  Units.val_eq_one_of_card_eq_two (Nat.card_zmod 2)
    (Units.map (dualNumberFst : DualNumber (ZMod 2) →* ZMod 2) u)

/-- The `ε`-part of a unit of the dual numbers `𝔽₂[ε]`, additive in the unit: the logarithmic
derivative (the constant part of a unit is `1`). -/
def dualNumberDlog : Additive (DualNumber (ZMod 2))ˣ →+ ZMod 2 where
  toFun u := TrivSqZeroExt.snd (u.toMul : DualNumber (ZMod 2))
  map_zero' := by simp
  map_add' u v := by
    change TrivSqZeroExt.snd ((u.toMul * v.toMul : (DualNumber (ZMod 2))ˣ) :
      DualNumber (ZMod 2)) = _
    rw [Units.val_mul, TrivSqZeroExt.snd_mul]
    simp [dualNumber_fst_unit, add_comm]

/-- The dual numbers `𝔽₂[ε]` have no Steinberg pairs. -/
theorem dualNumber_add_ne_one (a b : (DualNumber (ZMod 2))ˣ) :
    (a : DualNumber (ZMod 2)) + b ≠ 1 :=
  add_ne_one_of_card_eq_two dualNumberFst (Nat.card_zmod 2) a b

/-- **`{a, a} ≠ 0` near an `𝔽₂`-point.** If `R` has a homomorphism to the dual numbers `𝔽₂[ε]`
under which the unit `a` has non-zero `ε`-part, then `{a, a} ≠ 0` in the Milnor K-theory of `R`. -/
theorem milnorK_ofUnit_mul_self_ne_zero {R : Type*} [CommRing R]
    (ψ : R →+* DualNumber (ZMod 2)) (a : Rˣ) (ha : TrivSqZeroExt.snd (ψ a) ≠ 0) :
    MilnorK.ofUnit a * MilnorK.ofUnit a ≠ 0 := by
  intro h
  have h' := congrArg (fun x ↦ MilnorK.lift dualNumberDlog
    (fun a b hab ↦ (dualNumber_add_ne_one a b hab).elim) (MilnorK.map ψ x)) h
  simp only [map_mul, MilnorK.map_ofUnit, MilnorK.lift_ofUnit, map_zero] at h'
  exact ha (mul_self_eq_zero.1 h')

/-- In characteristic `2`, `{a, a} = {a, -1} = 0` in the Milnor K-theory of a field. -/
theorem milnorK_ofUnit_mul_self_eq_zero {F : Type*} [Field F] [CharP F 2] (a : Fˣ) :
    MilnorK.ofUnit a * MilnorK.ofUnit a = 0 := by
  have h : (-1 : Fˣ) = 1 := Units.ext (by simp [CharTwo.neg_eq])
  rw [MilnorK.ofUnit_mul_ofUnit_self, h, MilnorK.ofUnit_one, mul_zero]

/-- **The naive `K^M_2` does not inject into the generic point near an `𝔽₂`-point.** Let `R` have a
homomorphism to the dual numbers `𝔽₂[ε]` under which the unit `a` has non-zero `ε`-part, and a
homomorphism to a field `F` of characteristic `2`. Then `{a, a}` is a non-zero element of
`K^M_2(R)` that vanishes in `K^M_2(F)`. -/
theorem exists_mem_degree_two_ne_zero_map_eq_zero {R F : Type*} [CommRing R] [Field F] [CharP F 2]
    (ψ : R →+* DualNumber (ZMod 2)) (φ : R →+* F) (a : Rˣ) (ha : TrivSqZeroExt.snd (ψ a) ≠ 0) :
    ∃ x ∈ MilnorK.degree R 2, x ≠ 0 ∧ MilnorK.map φ x = 0 :=
  ⟨MilnorK.ofUnit a * MilnorK.ofUnit a, by simpa [pow_two] using MilnorK.ofUnit_pow_mem_degree a 2,
    milnorK_ofUnit_mul_self_ne_zero ψ a ha, by
      rw [map_mul, MilnorK.map_ofUnit]
      exact milnorK_ofUnit_mul_self_eq_zero _⟩

open Polynomial in
/-- **The instance on the affine line over `𝔽₂`.** On `R = 𝔽₂[t, (1+t)⁻¹]`, the functions on the
affine line without the point `1`, the symbol `{1+t, 1+t}` is a non-zero element of `K^M_2(R)` that
vanishes in `K^M_2` of the function field `𝔽₂(t)`. -/
theorem exists_symbol_affineLine_ne_zero_map_eq_zero :
    ∃ φ : Localization.Away (X + 1 : (ZMod 2)[X]) →+* RatFunc (ZMod 2),
      (∀ p : (ZMod 2)[X], φ (algebraMap _ _ p) = algebraMap _ _ p) ∧
      ∃ x ∈ MilnorK.degree (Localization.Away (X + 1 : (ZMod 2)[X])) 2,
        x ≠ 0 ∧ MilnorK.map φ x = 0 := by
  have : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have hX : (X + 1 : (ZMod 2)[X]) ≠ 0 := fun h ↦ by simpa using congrArg (Polynomial.eval 0) h
  have hφ : IsUnit (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (X + 1)) :=
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hX))
  let e : (ZMod 2)[X] →+* DualNumber (ZMod 2) :=
    (Polynomial.aeval (R := ZMod 2) (DualNumber.eps : DualNumber (ZMod 2))).toRingHom
  have hψ : IsUnit (e (X + 1)) := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simp [e])
  let a : (Localization.Away (X + 1 : (ZMod 2)[X]))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (X + 1 : (ZMod 2)[X])).unit
  refine ⟨IsLocalization.Away.lift (X + 1) hφ, fun p ↦ IsLocalization.Away.lift_eq _ hφ p,
    exists_mem_degree_two_ne_zero_map_eq_zero (IsLocalization.Away.lift (X + 1) hψ) _ a ?_⟩
  have ha : IsLocalization.Away.lift (X + 1) hψ (a : Localization.Away (X + 1 : (ZMod 2)[X])) =
      e (X + 1) := IsLocalization.Away.lift_eq _ hψ _
  rw [ha]
  simp [e]

end AtlasOfSpheres

end
