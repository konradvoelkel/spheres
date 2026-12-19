import AtlasOfSpheres.Theory.Motivic.LocalizedSheaves
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.GroupTheory.OrderOfElement

/-!
# Locally torsion sheaves of groups: "rationally 0" for now

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A presheaf `P` of groups on a site is **locally torsion** (`IsLocallyTorsion J P`) when every section
is locally of finite order: for each section `x` over `U` the maps `f : V ⟶ U` along which `x`
becomes of finite order form a covering sieve (`torsionSieve`). Nothing here needs the groups to be
commutative, and no localization of groups is used.

## The present reading of "rationally 0"

The atlas reads "rationally 0" on a sheaf of groups that need not be abelian (the cells `a = b + 1`
of the motivic unstable atlas, `π_{a,b}` a sheaf of groups) as `GrpSheaf.IsLocallyTorsion`
(decision 36 of `research/lean-track-plan.md`, Konrad, 2026-12-19). This is the present reading,
not the definition of a rationalization: a real rationalization of sheaves of nilpotent groups (and
of sheaves of pointed sets, whose cells `a = b` have no statement) is planned (`TODO.md`), and this
property is then to become a lemma about it, "`G_ℚ` is trivial". Mathlib has no localization of
nilpotent groups yet.

On sheaves of abelian groups the reading agrees with the one the atlas already uses there:
`AbSheaf.isZero_tensor_rat_iff` proves `F ⊗ ℚ = 0 ↔ F` locally torsion, through mathlib's
description of sheafification by locally bijective maps (`WEqualsLocallyBijective`), carried from
the small site of affine smooth schemes to `Sm/S`.

## Not here

The rationalization itself; that for a sheaf of nilpotent groups being locally torsion is the
vanishing of its rationalization; anything about pointed sets.
-/

universe w v u

open CategoryTheory Limits Opposite TensorProduct ZeroObject

noncomputable section

namespace AtlasOfSpheres

section General

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The sieve of the maps `f : V ⟶ U` along which a section `x` of a presheaf of groups becomes of
finite order. -/
@[simps]
def torsionSieve (P : Cᵒᵖ ⥤ AddGrpCat.{w}) {U : C} (x : P.obj (op U)) : Sieve U where
  arrows _ f := IsOfFinAddOrder (P.map f.op x)
  downward_closed {_ _} f hf g := by
    simpa only [op_comp, Functor.map_comp, AddGrpCat.hom_comp, AddMonoidHom.coe_comp,
      Function.comp_apply] using (P.map g.op).hom.isOfFinAddOrder hf

/-- **A presheaf of groups is locally torsion** for the topology `J`: every section is locally of
finite order, that is, `torsionSieve P x` covers for every section `x`. For a sheaf of groups this
is the atlas's present reading of "rationally 0" (decision 36); see the module docstring. -/
def IsLocallyTorsion (P : Cᵒᵖ ⥤ AddGrpCat.{w}) : Prop :=
  ∀ ⦃U : C⦄ (x : P.obj (op U)), torsionSieve P x ∈ J U

variable {J} in
/-- A presheaf of torsion groups is locally torsion. -/
theorem isLocallyTorsion_of_isOfFinAddOrder (P : Cᵒᵖ ⥤ AddGrpCat.{w})
    (h : ∀ (U : C) (x : P.obj (op U)), IsOfFinAddOrder x) : IsLocallyTorsion J P := by
  intro U x
  refine J.superset_covering (fun V f _ ↦ h V (P.map f.op x)) (J.top_mem U)

/-- **The sheaf of a presheaf of abelian groups is zero exactly when every section is locally zero**,
for a topology on which the morphisms inverted by sheafification are the locally bijective ones. -/
theorem isZero_presheafToSheaf_iff [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    IsZero ((presheafToSheaf J AddCommGrpCat.{w}).obj P) ↔
      ∀ ⦃U : C⦄ (x : P.obj (op U)), Presheaf.equalizerSieve (F := P) (X := op U) x 0 ∈ J U := by
  let φ : P ⟶ 0 := 0
  have h0 : IsZero ((presheafToSheaf J AddCommGrpCat.{w}).obj 0) :=
    (presheafToSheaf J AddCommGrpCat.{w}).map_isZero (isZero_zero _)
  have hsub (X : Cᵒᵖ) : Subsingleton ((0 : Cᵒᵖ ⥤ AddCommGrpCat.{w}).obj X) :=
    AddCommGrpCat.isZero_iff_subsingleton.1 ((isZero_zero _).obj X)
  have hiso : IsZero ((presheafToSheaf J AddCommGrpCat.{w}).obj P) ↔
      IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map φ) := by
    constructor
    · intro hP
      have : (presheafToSheaf J AddCommGrpCat.{w}).map φ = (hP.iso h0).hom := hP.eq_of_src _ _
      rw [this]
      infer_instance
    · intro _
      exact h0.of_iso (asIso ((presheafToSheaf J AddCommGrpCat.{w}).map φ))
  rw [hiso, ← GrothendieckTopology.W_iff, GrothendieckTopology.W_iff_isLocallyBijective]
  have hsurj : Presheaf.IsLocallySurjective J φ := ⟨fun {X} s ↦ by
    refine J.superset_covering (fun V f _ ↦ ⟨0, Subsingleton.elim _ _⟩) (J.top_mem _)⟩
  simp only [hsurj, and_true]
  constructor
  · intro h U x
    exact Presheaf.equalizerSieve_mem J φ x 0 (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun {X} x y _ ↦ J.superset_covering (fun V f hf ↦ ?_) (h (x - y))⟩
    have hf : P.map f.op (x - y) = P.map f.op 0 := hf
    simp only [map_sub, map_zero, sub_eq_zero] at hf
    exact hf

end General

/-! ### On the smooth Nisnevich site -/

instance AffSmSite.wEqualsLocallyBijective (S : AlgebraicGeometry.Scheme.{u}) :
    (AffSmSite.nisnevichTopology S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u} _

/-- On `Sm/S` the morphisms of presheaves of abelian groups inverted by sheafification are the
locally bijective ones: carried from the essentially small site of affine smooth `S`-schemes. -/
instance smNisnevich_wEqualsLocallyBijective (S : AlgebraicGeometry.Scheme.{u}) :
    (smNisnevichTopology S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.transport (smNisnevichTopology S)
    (AffSmSite.nisnevichTopology S) (AffSmSite.toSm S) (Functor.IsDenseSubsite.coverPreserving _ _ _)

variable {k : Type u} [CommRing k]

/-- **A sheaf of groups on smooth `k`-schemes is locally torsion**: every section is locally of
finite order (`IsLocallyTorsion`). This is the atlas's present reading of "rationally 0" on a sheaf
of groups (decision 36): a real rationalization of sheaves of nilpotent groups is planned, with this
property as a lemma about it. On sheaves of abelian groups it is `F ⊗ ℚ = 0`
(`AbSheaf.isZero_tensor_rat_iff`). -/
def GrpSheaf.IsLocallyTorsion (F : GrpSheaf k) : Prop :=
  AtlasOfSpheres.IsLocallyTorsion (smNisnevichTopology _) F.obj

/-- In an abelian group, `m ⊗ 1` vanishes in `M ⊗ ℚ` exactly when `m` has finite order. -/
theorem tmul_one_rat_eq_zero_iff {M : Type*} [AddCommGroup M] (m : M) :
    m ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔ IsOfFinAddOrder m := by
  have e : m ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔ TensorProduct.mk ℤ ℚ M 1 m = 0 := by
    rw [TensorProduct.mk_apply, ← (TensorProduct.comm ℤ M ℚ).map_eq_zero_iff,
      TensorProduct.comm_tmul]
  rw [e, IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ), isOfFinAddOrder_iff_zsmul_eq_zero]
  constructor
  · rintro ⟨⟨n, hn⟩, h⟩
    exact ⟨n, nonZeroDivisors.ne_zero hn, h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, h⟩

/-- In an abelian group, an element of finite order dies in `M ⊗ ℚ`. -/
theorem tmul_rat_eq_zero_of_isOfFinAddOrder {M : Type*} [AddCommGroup M] {m : M}
    (hm : IsOfFinAddOrder m) (q : ℚ) : m ⊗ₜ[ℤ] q = 0 := by
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 hm
  have : q = n • (q / n) := by
    rw [zsmul_eq_mul]
    field_simp
  rw [this, TensorProduct.tmul_smul, TensorProduct.smul_tmul', h, TensorProduct.zero_tmul]

namespace AbSheaf

/-- The presheaf `U ↦ F(U) ⊗ A` on a pure tensor. -/
theorem tensorPresheaf_map_tmul (F : AbSheaf k) (A : Type) [AddCommGroup A] {U V}
    (f : U ⟶ V) (a : F.obj.obj U) (q : A) :
    (tensorPresheaf F A).map f (a ⊗ₜ q) = F.obj.map f a ⊗ₜ q :=
  rfl

/-- **`F ⊗ ℚ = 0` exactly when `F` is locally torsion**, for a sheaf `F` of abelian groups on smooth
`k`-schemes: the present reading of "rationally 0" on sheaves of groups (`GrpSheaf.IsLocallyTorsion`)
agrees on abelian sheaves with the one the atlas uses there. -/
theorem isZero_tensor_rat_iff (F : AbSheaf k) :
    IsZero (tensor F ℚ) ↔ GrpSheaf.IsLocallyTorsion F.toGrp := by
  rw [tensor, isZero_presheafToSheaf_iff]
  constructor
  · intro h U (x : F.obj.obj (op U))
    refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_) (h (x ⊗ₜ[ℤ] (1 : ℚ)))
    have hf : (tensorPresheaf F ℚ).map f.op (x ⊗ₜ (1 : ℚ)) = (tensorPresheaf F ℚ).map f.op 0 := hf
    rw [tensorPresheaf_map_tmul, map_zero] at hf
    exact (tmul_one_rat_eq_zero_iff (F.obj.map f.op x)).1 hf
  · intro h U z
    induction z using TensorProduct.inductionOn with
    | tmul a q =>
      refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_) (h a)
      have hf : IsOfFinAddOrder (F.obj.map f.op a) := hf
      show (tensorPresheaf F ℚ).map f.op (a ⊗ₜ q) = (tensorPresheaf F ℚ).map f.op 0
      rw [tensorPresheaf_map_tmul, map_zero]
      exact tmul_rat_eq_zero_of_isOfFinAddOrder hf q
    | add z₁ z₂ h₁ h₂ =>
      refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_)
        (GrothendieckTopology.intersection_covering _ h₁ h₂)
      obtain ⟨hf₁, hf₂⟩ := hf
      have hf₁ : (tensorPresheaf F ℚ).map f.op z₁ = (tensorPresheaf F ℚ).map f.op 0 := hf₁
      have hf₂ : (tensorPresheaf F ℚ).map f.op z₂ = (tensorPresheaf F ℚ).map f.op 0 := hf₂
      let g := ConcreteCategory.hom ((tensorPresheaf F ℚ).map f.op)
      show g (z₁ + z₂) = g 0
      exact (g.map_add z₁ z₂).trans ((congrArg₂ (· + ·) hf₁ hf₂).trans
        ((g.map_add 0 0).symm.trans (congrArg g (add_zero 0))))

end AbSheaf

end AtlasOfSpheres
