import AtlasOfSpheres.Theory.MilnorWitt.MilnorUnramified

/-!
# Milnor symbols up to pointwise vanishing

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A third sheaf of Milnor K-theory, between the sheaf of symbols `KMSymbols` (`MilnorSymbols.lean`)
and the unramified classes (`MilnorUnramified.lean`). It is not `KM` and not its definition:
`KM` is Morel's unramified sheaf (`MilnorKM.lean`).

**The presheaf.** `milnorVanishing X n` is the subgroup of `K^M_n(Γ(X, 𝒪_X))` of the classes whose
image in `K^M_n` of the residue field of every point of `X` is zero, and
`milnorPointwisePresheaf n` is the quotient `X ↦ K^M_n(Γ(X, 𝒪_X)) / milnorVanishing X n`. It is a
presheaf on all schemes and all morphisms, closed immersions included, with nothing to prove beyond
the naturality of evaluation at a point (`degreeMap_appTop_mem_milnorVanishing`): a morphism sends a
point to a point and pulls back along the map of residue fields.

**The sheaf.** `KMPointwise k n` is its Nisnevich sheafification on the smooth schemes over `k`,
and `kmSymbolsToPointwise k n : KMSymbols k n ⟶ KMPointwise k n`, the sheafified projection, is an
epimorphism of sheaves (`epi_kmSymbolsToPointwise`).

**To the unramified classes.** A class that vanishes at every point vanishes at the generic points,
so the map from the symbols to the unramified sections factors as
`pointwiseToUnramified X n : K^M_n(Γ(X, 𝒪_X)) / milnorVanishing X n →+ (milnorTheory n).sections X`,
compatibly with the restrictions (`sectionsMap_pointwiseToUnramified`).

**Over `𝔽₂`.** The symbol `{a, a}` of a unit vanishes at every point of a scheme whose residue
fields have characteristic `2` (`ofUnit_mul_self_mem_milnorVanishing`), so the class that makes
`KMSymbols` the wrong sheaf over `𝔽₂` is zero here.

**The step of the induction.** For a ring `R` mapping to the valuation ring of a discrete valuation
`v` on a field `F`, the reduction `K^M_*(R) → K^M_*(κ(v))` is the map to `K^M_*(F)` followed by the
specialization (`map_residue_comp_eq_milnorSpecialization_comp`), so a class that is zero in
`K^M_*(F)` is zero in `K^M_*(κ(v))` (`map_residue_comp_eq_zero`).

Not formalized, and the reason to keep this sheaf: on a regular local ring `A` with fraction
field `F`, a class of `K^M_n(A)` that is zero in `K^M_n(F)` is zero in `K^M_n` of every residue
field (by induction on the dimension, with the step above at a regular parameter), so the quotient
is the image of `K^M_n(A)` in `K^M_n(F)`; and for `A` containing a field that image is the group of
unramified classes (Kerz, *Milnor K-theory of local rings with finite residue fields*, Theorem 13
and Proposition 10 (8)). With both, `pointwiseToUnramified` is an isomorphism on the local rings of
smooth schemes over any field.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti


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

/-- **From the symbols up to pointwise vanishing to the unramified sections**: a class that
vanishes at every point vanishes at the generic points. On a regular local ring containing a field
it is an isomorphism by Kerz's theorems (not formalized). -/
def pointwiseToUnramified (X : Scheme.{u}) (n : ℕ) :
    MilnorK.degree Γ(X, ⊤) n ⧸ milnorVanishing X n →+ (milnorTheory n).sections X :=
  QuotientAddGroup.lift _ (symbolToSections X n) fun α hα ↦
    Subtype.ext (funext fun η ↦ (mem_milnorVanishing_iff α).1 hα η)

@[simp]
theorem pointwiseToUnramified_mk (X : Scheme.{u}) (n : ℕ) (α : MilnorK.degree Γ(X, ⊤) n) :
    pointwiseToUnramified X n (QuotientAddGroup.mk α) = symbolToSections X n α :=
  rfl

/-- The map to the unramified sections is compatible with the restrictions. -/
theorem sectionsMap_pointwiseToUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : KeepsCodimLEOnePoints f) (n : ℕ)
    (α : MilnorK.degree Γ(Y, ⊤) n ⧸ milnorVanishing Y n) :
    (milnorTheory n).sectionsMap f hf (pointwiseToUnramified Y n α) =
      pointwiseToUnramified X n ((milnorPointwisePresheaf n).map f.op α) := by
  induction α using QuotientAddGroup.induction_on with
  | H α => exact sectionsMap_symbolToSections n f hf α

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
      (v.milnorSpecialization t ht).comp (MilnorK.map (v.valuationSubring.subtype.comp φ)) :=
  RingHom.ext fun x ↦ (milnorSpecialization_map_of_forall_le_one v
    (v.valuationSubring.subtype.comp φ) (fun r ↦ (φ r).2) t ht x).symm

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
