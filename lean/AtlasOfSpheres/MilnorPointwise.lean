import AtlasOfSpheres.MilnorUnramified
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Milnor symbols up to pointwise vanishing

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A third sheaf of Milnor K-theory, between the sheaf of symbols `KMSymbols` (`MilnorSymbols.lean`)
and the unramified classes (`MilnorUnramified.lean`). It is not the placeholder `KM` of
`Core.lean`, which stays an axiom: whether `KM` is to be defined by it is not decided.

**The presheaf.** `milnorVanishing X n` is the subgroup of `K^M_n(Γ(X, 𝒪_X))` of the classes whose
image in `K^M_n` of the residue field of every point of `X` is zero, and
`milnorPointwisePresheaf n` is the quotient `X ↦ K^M_n(Γ(X, 𝒪_X)) / milnorVanishing X n`. It is a
presheaf on all schemes and all morphisms, closed immersions included, with nothing to prove beyond
the naturality of evaluation at a point (`degreeMap_appTop_mem_milnorVanishing`): a morphism sends a
point to a point and pulls back along the map of residue fields.

**The sheaf.** `KMPointwise k n` is its Nisnevich sheafification on the smooth schemes over `k`,
and `kmSymbolsToPointwise k n : KMSymbols k n ⟶ KMPointwise k n`, the sheafified projection, is an
epimorphism of sheaves (`epi_kmSymbolsToPointwise`).

**To the unramified classes.** On an integral scheme a class that vanishes at every point vanishes
in the function field, the residue field of the generic point, so the map from the symbols factors
as `pointwiseToUnramified X n : K^M_n(Γ(X, 𝒪_X)) / milnorVanishing X n →+ unramifiedMilnorK X n`,
compatibly with the restrictions (`unramifiedMilnorKMap_pointwiseToUnramified`).

**Over `𝔽₂`.** The symbol `{a, a}` of a unit vanishes at every point of a scheme whose residue
fields have characteristic `2` (`ofUnit_mul_self_mem_milnorVanishing`), so the class that makes
`KMSymbols` the wrong sheaf over `𝔽₂` is zero here.

**The step of the induction.** For a ring `R` mapping to the valuation ring of a discrete valuation
`v` on a field `F`, the reduction `K^M_*(R) → K^M_*(κ(v))` is the map to `K^M_*(F)` followed by the
specialization (`map_residue_comp_eq_milnorSpecialization_comp`), so a class that is zero in
`K^M_*(F)` is zero in `K^M_*(κ(v))` (`map_residue_comp_eq_zero`).

Not formalized, and the reason to consider this sheaf: on a regular local ring `A` with fraction
field `F`, a class of `K^M_n(A)` that is zero in `K^M_n(F)` is zero in `K^M_n` of every residue
field (by induction on the dimension, with the step above at a regular parameter), so the quotient
is the image of `K^M_n(A)` in `K^M_n(F)`; and for `A` containing a field that image is the group of
unramified classes (Kerz, *Milnor K-theory of local rings with finite residue fields*, Theorem 13
and Proposition 10 (8)). With both, `pointwiseToUnramified` is an isomorphism on the local rings of
smooth schemes over any field.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Classes that vanish at every point -/

section Vanishing

variable (X : Scheme.{u}) (n : ℕ)

/-- **The classes of `K^M_n(Γ(X, 𝒪_X))` that vanish at every point**: those with image zero in
`K^M_n` of the residue field of each point of `X`. -/
def milnorVanishing : AddSubgroup (MilnorK.degree Γ(X, ⊤) n) :=
  ⨅ x : X, (MilnorK.degreeMap (X.Γevaluation x).hom n).toAddMonoidHom.ker

variable {X n}

theorem mem_milnorVanishing_iff (α : MilnorK.degree Γ(X, ⊤) n) :
    α ∈ milnorVanishing X n ↔ ∀ x : X, MilnorK.degreeMap (X.Γevaluation x).hom n α = 0 := by
  simp [milnorVanishing, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-- Pulling back along any morphism of schemes preserves the classes that vanish at every
point. -/
theorem degreeMap_appTop_mem_milnorVanishing {Y : Scheme.{u}} (f : X ⟶ Y)
    {α : MilnorK.degree Γ(Y, ⊤) n} (hα : α ∈ milnorVanishing Y n) :
    MilnorK.degreeMap f.appTop.hom n α ∈ milnorVanishing X n := by
  rw [mem_milnorVanishing_iff] at hα ⊢
  intro x
  have h : (X.Γevaluation x).hom.comp f.appTop.hom =
      (f.residueFieldMap x).hom.comp (Y.Γevaluation (f x)).hom :=
    congr($(Scheme.Γevaluation_naturality f x).hom).symm
  rw [← LinearMap.comp_apply, ← MilnorK.degreeMap_comp, h, MilnorK.degreeMap_comp,
    LinearMap.comp_apply, hα (f x), map_zero]

end Vanishing

/-! ### The presheaf on all schemes -/

/-- **Milnor symbols up to pointwise vanishing**: the presheaf
`X ↦ K^M_n(Γ(X, 𝒪_X)) / (classes that vanish at every point of X)` on all schemes, functorial
for every morphism. -/
def milnorPointwisePresheaf (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (MilnorK.degree Γ(X.unop, ⊤) n ⧸ milnorVanishing X.unop n)
  map f := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _
    (MilnorK.degreeMap f.unop.appTop.hom n).toAddMonoidHom
    fun _ hα ↦ degreeMap_appTop_mem_milnorVanishing f.unop hα)
  map_id X := by
    ext α
    exact congrArg _ congr($(MilnorK.degreeMap_id Γ(X.unop, ⊤) n) α)
  map_comp f g := by
    ext α
    exact congrArg _ congr($(MilnorK.degreeMap_comp g.unop.appTop.hom f.unop.appTop.hom n) α)

/-- The projection from the symbols. -/
def milnorSymbolsToPointwise (n : ℕ) :
    Scheme.Γ ⋙ milnorKDegree n ⟶ milnorPointwisePresheaf.{u} n where
  app X := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (milnorVanishing X.unop n))
  naturality _ _ _ := rfl

/-! ### The sheaf on smooth schemes -/

/-- The presheaf on the smooth schemes over `S`. -/
def milnorPointwisePresheafOn (S : Scheme.{u}) (n : ℕ) : (SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (SmSite.toScheme S).op ⋙ milnorPointwisePresheaf n

/-- **The Nisnevich sheaf of Milnor symbols up to pointwise vanishing** on the smooth schemes
over `S`. -/
def KMPointwiseOn (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  (presheafToSheaf _ _).obj (milnorPointwisePresheafOn S n)

/-- The sheaf of Milnor symbols up to pointwise vanishing on the smooth schemes over a ring. -/
def KMPointwise (k : Type u) [CommRing k] (n : ℕ) : AbSheaf k :=
  KMPointwiseOn (Spec (CommRingCat.of k)) n

/-- The projection of presheaves on the smooth schemes over `S`. -/
def milnorSymbolsToPointwiseOn (S : Scheme.{u}) (n : ℕ) :
    milnorSymbolsPresheaf S n ⟶ milnorPointwisePresheafOn S n :=
  Functor.whiskerLeft (SmSite.toScheme S).op (milnorSymbolsToPointwise n)

instance epi_milnorSymbolsToPointwiseOn (S : Scheme.{u}) (n : ℕ) :
    Epi (milnorSymbolsToPointwiseOn S n) :=
  have : ∀ X, Epi ((milnorSymbolsToPointwiseOn S n).app X) := fun X ↦
    (AddCommGrpCat.epi_iff_surjective _).2
      (QuotientAddGroup.mk'_surjective (milnorVanishing ((SmSite.toScheme S).obj X.unop) n))
  NatTrans.epi_of_epi_app _

/-- **The comparison from the sheaf of symbols**: the sheafified projection. -/
def kmSymbolsToPointwise (k : Type u) [CommRing k] (n : ℕ) : KMSymbols k n ⟶ KMPointwise k n :=
  (presheafToSheaf _ _).map (milnorSymbolsToPointwiseOn (Spec (CommRingCat.of k)) n)

/-- The comparison from the sheaf of symbols is an epimorphism of sheaves. -/
instance epi_kmSymbolsToPointwise (k : Type u) [CommRing k] (n : ℕ) :
    Epi (kmSymbolsToPointwise k n) := by
  have := Functor.preservesEpimorphisms_of_adjunction
    (sheafificationAdjunction (smNisnevichTopology (Spec (CommRingCat.of k))) AddCommGrpCat.{u})
  exact Functor.map_epi (presheafToSheaf _ _)
    (milnorSymbolsToPointwiseOn (Spec (CommRingCat.of k)) n)

/-! ### To the unramified classes -/

section Unramified

variable (X : Scheme.{u}) [IsIntegral X] (n : ℕ)

/-- A class that vanishes at every point vanishes in the function field: the function field is
the residue field of the generic point. -/
theorem symbolToUnramified_eq_zero_of_mem_milnorVanishing {α : MilnorK.degree Γ(X, ⊤) n}
    (hα : α ∈ milnorVanishing X n) : symbolToUnramified X n α = 0 := by
  apply Subtype.ext
  change MilnorK.degreeMap (X.germToFunctionField ⊤).hom n α = 0
  have h0 := (mem_milnorVanishing_iff α).1 hα (genericPoint X)
  let e : X.functionField ≃+* X.residueField (genericPoint X) :=
    RingEquiv.ofBijective (X.residue (genericPoint X)).hom
      ⟨(X.residue (genericPoint X)).hom.injective, IsLocalRing.residue_surjective⟩
  have h1 : (X.Γevaluation (genericPoint X)).hom =
      (e : X.functionField →+* X.residueField (genericPoint X)).comp
        (X.germToFunctionField ⊤).hom := rfl
  rw [h1, MilnorK.degreeMap_comp, LinearMap.comp_apply] at h0
  have h2 := congrArg (MilnorK.degreeMap (e.symm : _ →+* X.functionField) n) h0
  rw [map_zero, ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp] at h2
  have h3 : (e.symm : X.residueField (genericPoint X) →+* X.functionField).comp
      (e : X.functionField →+* X.residueField (genericPoint X)) = RingHom.id _ := by
    ext a
    simp
  rwa [h3, MilnorK.degreeMap_id] at h2

/-- **From the symbols up to pointwise vanishing to the unramified classes** of an integral
scheme. On a regular local ring containing a field it is an isomorphism by Kerz's theorems (not
formalized). -/
def pointwiseToUnramified :
    MilnorK.degree Γ(X, ⊤) n ⧸ milnorVanishing X n →+ unramifiedMilnorK X n :=
  QuotientAddGroup.lift _ (symbolToUnramified X n) fun _ hα ↦
    symbolToUnramified_eq_zero_of_mem_milnorVanishing X n hα

@[simp]
theorem pointwiseToUnramified_mk (α : MilnorK.degree Γ(X, ⊤) n) :
    pointwiseToUnramified X n (QuotientAddGroup.mk α) = symbolToUnramified X n α :=
  rfl

/-- The map to the unramified classes is compatible with the restrictions. -/
theorem unramifiedMilnorKMap_pointwiseToUnramified {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (hf : KeepsCodimLEOne f) (n : ℕ)
    (α : MilnorK.degree Γ(Y, ⊤) n ⧸ milnorVanishing Y n) :
    unramifiedMilnorKMap f hf n (pointwiseToUnramified Y n α) =
      pointwiseToUnramified X n ((milnorPointwisePresheaf n).map f.op α) := by
  induction α using QuotientAddGroup.induction_on with
  | H α => exact unramifiedMilnorKMap_symbolToUnramified f hf n α

end Unramified

/-! ### From the field to the residue field, at a discrete valuation -/

section Specialization

open scoped WithZero

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)

/-- **Reduction is specialization on a ring inside the valuation ring.** For a ring `R` mapping to
the valuation ring of `v`, the map `K^M_*(R) → K^M_*(κ(v))` of the reduction is the map to
`K^M_*(F)` followed by the specialization at any uniformizer. -/
theorem map_residue_comp_eq_milnorSpecialization_comp {R : Type*} [CommRing R]
    (φ : R →+* v.valuationSubring) :
    MilnorK.map ((IsLocalRing.residue v.valuationSubring).comp φ) =
      (v.milnorSpecialization t ht).comp (MilnorK.map (v.valuationSubring.subtype.comp φ)) := by
  refine MilnorK.ringHom_ext fun a ↦ ?_
  rw [MilnorK.map_ofUnit, RingHom.comp_apply, MilnorK.map_ofUnit,
    v.milnorSpecialization_ofUnit t ht]
  congr 1
  have hf : Units.map (v.valuationSubring.subtype.comp φ : R →* F) a ∈
      v.valuationSubring.unitGroup := by
    rw [ValuationSubring.mem_unitGroup_iff]
    exact v.valuationSubring.valuation_unit (Units.map (φ : R →* v.valuationSubring) a)
  rw [show Units.map (v.valuationSubring.subtype.comp φ : R →* F) a =
    ((⟨_, hf⟩ : v.valuationSubring.unitGroup) : Fˣ) from rfl, v.unitPartResidue_coe t ht]
  ext
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  rfl

/-- **A class that vanishes in the field vanishes in the residue field.** -/
theorem map_residue_comp_eq_zero (t : Fˣ) (ht : v.ord (t : F) = 1) {R : Type*} [CommRing R]
    (φ : R →+* v.valuationSubring) {x : MilnorK R}
    (hx : MilnorK.map (v.valuationSubring.subtype.comp φ) x = 0) :
    MilnorK.map ((IsLocalRing.residue v.valuationSubring).comp φ) x = 0 := by
  rw [map_residue_comp_eq_milnorSpecialization_comp v t ht φ, RingHom.comp_apply, hx, map_zero]

end Specialization

/-! ### Over `𝔽₂` -/

/-- **The symbol `{a, a}` of a unit vanishes at every point** of a scheme whose residue fields have
characteristic `2`, although it need not be zero in `K^M_2` of the ring
(`milnorK_ofUnit_mul_self_ne_zero`): the obstruction of `MilnorSymbols.lean` dies in the
quotient. -/
theorem ofUnit_mul_self_mem_milnorVanishing (X : Scheme.{u})
    (h : ∀ x : X, CharP (X.residueField x) 2) (a : Γ(X, ⊤)ˣ) :
    (⟨MilnorK.ofUnit a * MilnorK.ofUnit a,
      by simpa [pow_two] using MilnorK.ofUnit_pow_mem_degree a 2⟩ : MilnorK.degree Γ(X, ⊤) 2) ∈
      milnorVanishing X 2 := by
  rw [mem_milnorVanishing_iff]
  intro x
  have := h x
  apply Subtype.ext
  rw [MilnorK.coe_degreeMap]
  change MilnorK.map _ (MilnorK.ofUnit a * MilnorK.ofUnit a) = 0
  rw [map_mul, MilnorK.map_ofUnit]
  exact milnorK_ofUnit_mul_self_eq_zero _

end AtlasOfSpheres

end
