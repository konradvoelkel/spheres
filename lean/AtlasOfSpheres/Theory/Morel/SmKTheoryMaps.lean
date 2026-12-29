import AtlasOfSpheres.Theory.Morel.SmKTheory

/-!
# Multiplication on Milnor–Witt K-theory and the powers of the fundamental ideal

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A map of unramified data (homomorphisms of the groups of all fields that commute with the maps of
fields, keep the unramified classes and commute with the specializations) induces a map of Morel's
sheaves on all morphisms of smooth schemes. The multiplication of Milnor–Witt K-theory by a
homogeneous element of `K^{MW}_*(ℤ)` is one.

## Main results

* `UnramifiedDatum.smSheafHom`: the map of sheaves of a map of unramified data.
* `KMWSm.mulConst k c`: the multiplication by `c ∈ K^{MW}_m(ℤ)`, a map from `K^{MW}_n` to
  `K^{MW}_{n+m}` over a perfect field `k`.
* `KMWSm.etaPowToWitt k n`: the multiplication by `η^{n+1}`, from `K^{MW}_n` to `𝐖 = K^{MW}_{-1}`.
* `FundamentalIdealPow k n`: its image, the sheaf `𝐈ⁿ`.
* `KMWMod6h k n`, `KMWMod12h k n`: the cokernels `K^{MW}_n/6h` and `K^{MW}_n/12h` of the
  multiplications by `6h` and by `12h`.

## Generality

Any perfect field `k`; `smSheafHom` is for any two `UnramifiedDatum`s over it.

## References

Morel, _`𝔸¹`-algebraic topology over a field_, manuscript: Lemma 1.12 for the sheaves. That `𝐈¹` is
`K^{MW}_1/h`, where 2 is invertible, is proved in `FundamentalIdealOne.lean`; for `n ≥ 2` the
corresponding statement is not proved. The formulation of the maps is ours.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti IsLocalRing
open TauCeti.AlgebraicGeometry.Scheme

open scoped WithZero

-- `[IsRegularLocalRing A]` next to the `[IsDomain A]` that the types already need.
set_option linter.overlappingInstances false

noncomputable section

namespace AtlasOfSpheres

/-! ## Maps of unramified data -/

namespace UnramifiedDatum

variable {k : Type u} [Field k]

/-- *A map of unramified data*: homomorphisms of the groups of all fields, natural in the field,
that keep the unramified classes and commute with the specializations. -/
structure Hom (S S' : UnramifiedDatum k) : Type (u + 1) where
  /-- The homomorphism of the groups of a field. -/
  app : ∀ (F : Type u) [Field F], S.obj F →+ S'.obj F
  app_map : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) (x : S.obj F),
    app E (S.map φ x) = S'.map φ (app F x)
  app_mem : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) {x : S.obj F},
    x ∈ S.unramified v → app F x ∈ S'.unramified v
  app_specialization : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    (hv : ∃ t : Fˣ, v.ord (t : F) = 1) (x : S.unramified v),
    app _ (S.specialization v hv x) = S'.specialization v hv ⟨app F x.val, app_mem v x.property⟩

namespace Hom

variable {S S' : UnramifiedDatum k} (e : Hom S S')

/-- A map of data keeps the classes of `M(A)`. -/
theorem app_mem_unramifiedOn {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] {x : S.obj F} (hx : x ∈ S.unramifiedOn A F) :
    e.app F x ∈ S'.unramifiedOn A F :=
  (S'.mem_unramifiedOn_iff _).2 fun y ↦ e.app_mem _ ((S.mem_unramifiedOn_iff _).1 hx y)

/-- A map of data commutes with the restriction to a smooth divisor. -/
theorem app_restrict {A : Type u} [CommRing A] [IsDomain A] (y : HeightOnePoint A) (F : Type u)
    [Field F] [Algebra A F] [IsFractionRing A F] {A' : Type u} [CommRing A'] (f : A →+* A')
    (hker : RingHom.ker f = y.asIdeal) (K : Type u) [Field K] [Algebra A' K]
    [IsFractionRing A' K] (α : S.unramifiedOn A F) :
    e.app K (S.restrict y F f hker K α) =
      S'.restrict y F f hker K ⟨e.app F α.val, e.app_mem_unramifiedOn α.property⟩ :=
  (e.app_map _ _).trans (congrArg _ (e.app_specialization _ _ _))

variable [PerfectField k]

/-- A map of data commutes with the restriction along a flag. -/
theorem app_flag {n : ℕ} : ∀ {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (x : Fin n → A) (hx : IsRegularParameters x)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K] (χ : A →+* K)
    (hχ : Function.Surjective χ) (α : S.unramifiedOn A F),
    e.app K (S.flag x hx F χ hχ α) =
      S'.flag x hx F χ hχ ⟨e.app F α.val, e.app_mem_unramifiedOn α.property⟩ := by
  induction n with
  | zero =>
    intro A _ _ _ _ _ x hx F _ _ _ K _ χ hχ α
    simp only [flag]
    exact e.app_map _ _
  | succ n ih =>
    intro A _ _ _ _ _ x hx F _ _ _ K _ χ hχ α
    obtain ⟨_, hx'⟩ := hx.quotient
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    let g := Ideal.Quotient.mk (Ideal.span {x 0})
    have hg : ∀ a ∈ Ideal.span {x 0}, χ a = 0 := fun a ha ↦ by
      have h : Ideal.span {x 0} ≤ RingHom.ker χ := by
        rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
        exact (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)
      exact h ha
    rw [S.flag_succ x hx F χ hχ g Ideal.Quotient.mk_surjective Ideal.mk_ker
        (FractionRing (A ⧸ Ideal.span {x 0})) (Ideal.Quotient.lift _ χ hg)
        (Ideal.Quotient.lift_surjective_of_surjective _ _ hχ) (fun _ ↦ rfl),
      S'.flag_succ x hx F χ hχ g Ideal.Quotient.mk_surjective Ideal.mk_ker
        (FractionRing (A ⧸ Ideal.span {x 0})) (Ideal.Quotient.lift _ χ hg)
        (Ideal.Quotient.lift_surjective_of_surjective _ _ hχ) (fun _ ↦ rfl), ih]
    exact congrArg _ (Subtype.ext (e.app_restrict _ _ _ _ _ _))

/-- A map of data commutes with the restriction along a surjection of regular local rings. -/
theorem app_restrictAlong {A B : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing B] [IsDomain B] (f : A →+* B)
    (hf : Function.Surjective f) (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K] (α : S.unramifiedOn A F) :
    e.app K (S.restrictAlong f hf F K α) =
      S'.restrictAlong f hf F K ⟨e.app F α.val, e.app_mem_unramifiedOn α.property⟩ := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let := localizationAlgebra (F := F) (RingHom.ker f)
  have := localization_isScalarTower (F := F) (RingHom.ker f)
  have := localization_isFractionRing (F := F) (RingHom.ker f)
  have : Algebra.EssFiniteType k (Localization.AtPrime (RingHom.ker f)) :=
    Algebra.EssFiniteType.comp k A _
  have hx := (exists_isRegularParameters
    (Localization.AtPrime (RingHom.ker f))).choose_spec.choose_spec
  have hχ := (exists_residueMap f hf (Localization.AtPrime (RingHom.ker f)) K (RingHom.ker f)
    rfl).choose_spec
  rw [S.restrictAlong_eq f hf F K (RingHom.ker f) rfl _ hχ.1 hχ.2 _ hx,
    S'.restrictAlong_eq f hf F K (RingHom.ker f) rfl _ hχ.1 hχ.2 _ hx]
  exact e.app_flag _ hx F _ hχ.1 _

variable {X Y : SmSite (Spec (CommRingCat.of k))}

/-- The map on the sections of a scheme. -/
def sections (X : Scheme.{u}) : S.sections X →+ S'.sections X :=
  UnramifiedTheory.sectionsHom e.app e.app_mem X

/-- A map of data commutes with the value of a section at a point. -/
theorem app_value (x : X.left) (α : S.sections X.left) :
    e.app _ (S.value x α) = S'.value x (e.sections X.left α) := by
  let := (generizationHom (genericBelow_specializes X x)).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero (genericBelow X x).property
    (genericBelow_specializes X x)
  exact e.app_restrictAlong (X.left.residue x).hom (X.left.residue_surjective x)
    (X.left.residueField (genericBelow X x)) (X.left.residueField x)
    ⟨α.val (genericBelow X x),
      S.sections_mem_unramifiedOn α _ (genericBelow_specializes X x) rfl⟩

/-- *The map of sheaves of a map of unramified data*, on all morphisms of smooth schemes. -/
def smSheafHom : S.sheafSm ⟶ S'.sheafSm :=
  ObjectProperty.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom (e.sections X.unop.left)
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦
        Subtype.ext (funext fun ζ ↦ (e.app_map _ _).trans
          (congrArg _ (e.app_value (f.unop.left ζ) α)))) }

end Hom

end UnramifiedDatum

/-! ## Multiplication by a constant of Milnor–Witt K-theory -/

namespace MilnorWittK

variable {m : ℤ} (c : degree ℤ m)

/-- The class of `c ∈ K^{MW}_m(ℤ)` in the Milnor–Witt K-theory of a ring. -/
def const (R : Type*) [CommRing R] : MilnorWittK R := map (Int.castRingHom R) (c : MilnorWittK ℤ)

/-- The maps of rings keep the constants. -/
theorem map_const {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') :
    map f (const c R) = const c R' := by
  rw [const, map_map, const, RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom R')]

/-- The multiplication by `c` on `K^{MW}_n(R)`. -/
def mulConst (R : Type*) [CommRing R] (n : ℤ) : degree R n →+ degree R (m + n) where
  toFun x := ⟨const c R * x, mul_mem_degree (map_mem_degree _ c.property) x.property⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)

/-- On a constant, Serre's map is the constant: it is defined over the valuation ring. -/
theorem milnorWittTheta_const {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) : milnorWittTheta v t ht (const c F) = SerreExt.C (const c _) := by
  rw [← map_const c v.valuationSubring.subtype, milnorWittTheta_map_subtype v t ht, map_const]

/-- The multiplication by a constant keeps the unramified classes. -/
theorem mulConst_mem {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {n : ℤ} {x : degree F n}
    (hx : x ∈ milnorWittUnramified v n) : mulConst c F n x ∈ milnorWittUnramified v (m + n) := by
  intro t ht
  have h := hx t ht
  rw [milnorWittResidue_apply] at h ⊢
  change (milnorWittTheta v t ht (const c F * x)).snd = 0
  rw [map_mul, milnorWittTheta_const, SerreExt.snd_mul, h]
  simp

/-- The specialization of a constant is the constant. -/
theorem milnorWittSpecialization_const {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) : milnorWittSpecialization v t ht (const c F) = const c _ := by
  change (milnorWittTheta v t ht (const c F)).fst = _
  rw [milnorWittTheta_const]
  rfl

/-- The multiplication by a constant commutes with the specialization of unramified classes. -/
theorem mulConst_specialization {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {n : ℤ} (x : degree F n) (hx : x ∈ milnorWittUnramified v n) :
    mulConst c _ n (milnorWittResidueTheory.specialization v t ht n x) =
      milnorWittResidueTheory.specialization v t ht (m + n) (mulConst c F n x) := by
  refine Subtype.ext ?_
  rw [show Subtype.val (mulConst c _ n (milnorWittResidueTheory.specialization v t ht n x)) =
      const c _ * Subtype.val (show degree (ResidueField v.valuationSubring) n from
        milnorWittResidueTheory.specialization v t ht n x) from rfl,
    coe_milnorWittResidueTheory_specialization v t ht x hx]
  refine Eq.trans ?_ (coe_milnorWittResidueTheory_specialization v t ht _
    (mulConst_mem c v hx)).symm
  rw [show ((mulConst c F n x : degree F (m + n)) : MilnorWittK F) = const c F * x from rfl,
    map_mul, milnorWittSpecialization_const]

end MilnorWittK

open MilnorWittK

variable (k : Type u) [Field k] [PerfectField k]

/-- The datum of `K^{MW}_n` with all axioms over a perfect field. -/
def milnorWittDatum (n : ℤ) : UnramifiedDatum k :=
  ⟨milnorWittSpecializationTheory n, milnorWittResidueTheory.a4_of_B5 n
    (milnorWittResidueTheory_specializationCommutes n)
    (milnorWittResidueTheory.specializationOfConstants_of_HA milnorWittResidueTheory.HA n)
    (milnorWittResidueTheory_B5 k)⟩

/-- The multiplication by a constant, as a map of unramified data. -/
def mulConstHom {m : ℤ} (c : degree ℤ m) (n : ℤ) :
    (milnorWittDatum k n).Hom (milnorWittDatum k (m + n)) where
  app F _ := mulConst c F n
  app_map φ x := Subtype.ext (by
    change const c _ * MilnorWittK.map φ _ = MilnorWittK.map φ (const c _ * _)
    rw [map_mul, map_const])
  app_mem v x hx := (milnorWittResidueTheory_mem_unramified_iff v _).2
    (mulConst_mem c v ((milnorWittResidueTheory_mem_unramified_iff v _).1 hx))
  app_specialization v hv x := mulConst_specialization c v hv.choose hv.choose_spec x.val
    ((milnorWittResidueTheory_mem_unramified_iff v _).1 x.property)

/-- *The multiplication by `c ∈ K^{MW}_m(ℤ)`* on the sheaves `K^{MW}_n`. -/
def KMWSm.mulConst {m : ℤ} (c : degree ℤ m) (n : ℤ) : KMWSm k n ⟶ KMWSm k (m + n) :=
  (mulConstHom k c n).smSheafHom

/-! ## The powers of the fundamental ideal -/

/-- `ηᵐ` as a constant of degree `-m`. -/
def etaPow (m : ℕ) : degree ℤ (-m : ℤ) :=
  ⟨eta ℤ ^ m, by simpa using eta_pow_mul_prod_mem_degree (R := ℤ) (n := -m) m [] (by simp)⟩

/-- `6h` as a constant of degree zero, `h = 1 + ⟨-1⟩`. -/
def sixHyp : degree ℤ 0 :=
  6 • ⟨hyp ℤ, add_mem one_mem_degree (form_mem_degree (-1))⟩

/-- The multiplication by `η^{n+1}`, from `K^{MW}_n` to the Witt sheaf. On a field it sends
`[a₁]⋯[aₙ]` to the class of the Pfister form `(⟨a₁⟩ - 1)⋯(⟨aₙ⟩ - 1)`. -/
def KMWSm.etaPowToWitt (n : ℕ) : KMWSm k n ⟶ WittSheafSm k :=
  KMWSm.mulConst k (etaPow (n + 1)) n ≫ eqToHom (congrArg (KMWSm k) (by push_cast; ring))

/-- *The sheaf `𝐈ⁿ`*, the `n`-th power of the fundamental ideal of the Witt sheaf: the image of
the multiplication by `η^{n+1}` from `K^{MW}_n` to `𝐖`; `𝐈⁰ = 𝐖`. -/
def FundamentalIdealPow (n : ℕ) : AbSheaf k := image (KMWSm.etaPowToWitt k n)

/-- The inclusion `𝐈ⁿ ⟶ 𝐖`. -/
def FundamentalIdealPow.ι (n : ℕ) : FundamentalIdealPow k n ⟶ WittSheafSm k :=
  image.ι (KMWSm.etaPowToWitt k n)

/-- *The sheaf `K^{MW}_n/6h`*: the cokernel of the multiplication by `6h`. -/
def KMWMod6h (n : ℤ) : AbSheaf k :=
  cokernel (KMWSm.mulConst k sixHyp n ≫ eqToHom (congrArg (KMWSm k) (zero_add n)))

/-- `12h` as a constant of degree zero, `h = 1 + ⟨-1⟩`. -/
def twelveHyp : degree ℤ 0 :=
  12 • ⟨hyp ℤ, add_mem one_mem_degree (form_mem_degree (-1))⟩

/-- *The sheaf `K^{MW}_n/12h`*: the cokernel of the multiplication by `12h`. -/
def KMWMod12h (n : ℤ) : AbSheaf k :=
  cokernel (KMWSm.mulConst k twelveHyp n ≫ eqToHom (congrArg (KMWSm k) (zero_add n)))

end AtlasOfSpheres

end
