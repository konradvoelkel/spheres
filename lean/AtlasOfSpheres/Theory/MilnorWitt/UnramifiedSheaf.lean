import AtlasOfSpheres.Theory.MilnorWitt.SmFlatSite

/-!
# The unramified sheaf of a theory of unramified classes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's Proposition 1.8 (*`𝔸¹`-algebraic topology over a field*, §1.1) for any theory of
unramified classes, not only for Milnor K-theory: `UnramifiedTheory` is a functor from fields to
abelian groups with a subgroup of unramified classes for every valuation with values in `ℤ`, and
three properties (classes from a field on which the valuation is trivial are unramified;
unramified classes stay unramified along extensions of valuations; they descend along extensions
of index one with the same residue field). These are the parts of his axioms for an unramified
datum that involve flat morphisms only, with the valuations of all discrete valuation rings in
place of his geometric ones.

For such a theory `T`:

* `T.sections X`: the families of classes of the residue fields of the generic points of the
  components of `X`, unramified at every point below one of them whose local ring is a discrete
  valuation ring; `T.sectionsMap`, the restriction along a morphism that keeps the points of
  codimension at most one, functorial.
* `T.presheaf k`, on the smooth `k`-schemes with flat morphisms; `T.isSheaf_presheaf`, it is a
  Nisnevich sheaf; `T.sheaf k : FlatAbSheaf k`.
* `T.sectionsEquiv k : (T.sheaf k).sections ≃+ T.obj k`.
* `sheafHom`: maps of the groups that are natural in the field and preserve unramified classes give
  a map of the sheaves; `sheafCongr`, the same for isomorphisms.

The lemmas on schemes and valuations are in `CodimOnePoints.lean`, the site in `SmFlatSite.lean`.
Used for Milnor K-theory (`MilnorUnramified.lean`, `MilnorKM.lean`) and Milnor–Witt K-theory
(`MilnorWittSheaf.lean`).

**The sheaf condition.** A section over `X` is determined by its restrictions to a Nisnevich
covering, because every generic point of `X` has a point over it with the same residue field
(`sections_ext_of_isNisnevichCovering`). Sections over the members that agree on the fibre products
glue (`exists_sections_of_isNisnevichCovering`): the class at a generic point is read off at a
chosen point over it with the same residue field; it restricts to the given sections because a fibre
product has a point over two given points, with the residue field of the second if the first has
that of the base (TauCeti); it is unramified by the descent along an étale neighbourhood
(`mem_unramified_of_etale`).

Not here: the extension to all morphisms of smooth schemes (Morel's Theorem 1.11), which needs his
further axioms (`MorelSheafSm.lean`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti IsLocalRing
open TauCeti.AlgebraicGeometry.Scheme

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-- **A theory of unramified classes**: a functor from fields to abelian groups with, for every
valuation with values in `ℤ`, a subgroup of unramified classes, such that

* classes from a field on which the valuation is trivial are unramified,
* unramified classes stay unramified along an extension of valuations,
* unramified classes descend along an extension of valuations of index one with the same residue
  field.

These are the parts of Morel's axioms for an unramified datum that involve flat morphisms only
(*`𝔸¹`-algebraic topology over a field*, §1.1, (D1), (D2), (A1), (A2) in part); they are what his
Proposition 1.8 uses. -/
structure UnramifiedTheory : Type (u + 1) where
  /-- The group of a field. -/
  obj : (F : Type u) → [Field F] → AddCommGrpCat.{u}
  /-- The map of a homomorphism of fields. -/
  map : ∀ {F E : Type u} [Field F] [Field E], (F →+* E) → (obj F →+ obj E)
  map_id : ∀ (F : Type u) [Field F], map (RingHom.id F) = AddMonoidHom.id (obj F)
  map_comp : ∀ {F E L : Type u} [Field F] [Field E] [Field L] (g : E →+* L) (f : F →+* E),
    map (g.comp f) = (map g).comp (map f)
  /-- The classes unramified at a valuation. -/
  unramified : ∀ {F : Type u} [Field F], Valuation F ℤᵐ⁰ → AddSubgroup (obj F)
  map_mem_of_ord_eq_zero : ∀ {K F : Type u} [Field K] [Field F] (φ : K →+* F)
    (v : Valuation F ℤᵐ⁰), (∀ u : Kˣ, v.ord (φ u) = 0) → ∀ x : obj K, map φ x ∈ unramified v
  map_mem : ∀ {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
    (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (t : Fˣ), v.ord (t : F) = 1 →
    ∀ {α : obj F}, α ∈ unramified v → map (algebraMap F E) α ∈ unramified w
  descent : ∀ {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
    (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (t : Fˣ), v.ord (t : F) = 1 →
    w.ord (algebraMap F E (t : F)) = 1 →
    Function.Bijective (algebraMap (ResidueField v.valuationSubring)
      (ResidueField w.valuationSubring)) →
    ∀ {α : obj F}, map (algebraMap F E) α ∈ unramified w → α ∈ unramified v

namespace UnramifiedTheory

variable (T : UnramifiedTheory.{u})

theorem map_map {F E L : Type u} [Field F] [Field E] [Field L] (g : E →+* L) (f : F →+* E)
    (x : T.obj F) : T.map g (T.map f x) = T.map (g.comp f) x := by
  rw [T.map_comp]
  rfl

theorem map_id_apply {F : Type u} [Field F] (x : T.obj F) : T.map (RingHom.id F) x = x := by
  rw [T.map_id]
  rfl

/-- A bijective homomorphism of fields induces a bijection. -/
theorem map_bijective {F E : Type u} [Field F] [Field E] (φ : F →+* E)
    (hφ : Function.Bijective φ) : Function.Bijective (T.map φ) := by
  let e := RingEquiv.ofBijective φ hφ
  have h₁ : ∀ x, T.map e.symm.toRingHom (T.map φ x) = x := fun x ↦ by
    rw [T.map_map, show e.symm.toRingHom.comp φ = RingHom.id F from
      e.symm_toRingHom_comp_toRingHom, T.map_id_apply]
  have h₂ : ∀ x, T.map φ (T.map e.symm.toRingHom x) = x := fun x ↦ by
    rw [T.map_map, show φ.comp e.symm.toRingHom = RingHom.id E from
      e.toRingHom_comp_symm_toRingHom, T.map_id_apply]
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

/-! ### Pullback at one point -/

section Generization

variable {X Y : Scheme.{u}} {η y : X} (hy : IsDVRPoint X y) (h : η ⤳ y) (hne : η ≠ y)

/-- **Pullback of unramified classes, at one point**: the pullback along the map of residue
fields is unramified at `y` if `y` and `η` have the same image, or if the image of `y` has a
discrete valuation ring at which the class is unramified. -/
theorem map_residueFieldMap_mem (f : X ⟶ Y) {α : T.obj (Y.residueField (f η))}
    (hα : f η = f y ∨ ∃ (hy' : IsDVRPoint Y (f y)) (hne' : f η ≠ f y),
      α ∈ T.unramified (generizationValuation hy' (f.base.hom.map_specializes h) hne')) :
    T.map (f.residueFieldMap η).hom α ∈ T.unramified (generizationValuation hy h hne) := by
  rcases hα with e | ⟨hy', hne', hα⟩
  · refine T.map_mem_of_ord_eq_zero _ _ (fun u ↦ ?_) α
    refine Valuation.ord_eq_zero_of_forall_le_one _ _ (fun r ↦ ?_) u
    obtain ⟨b, rfl⟩ := generizationHom_surjective_of_eq (f.base.hom.map_specializes h) e r
    rw [residueFieldMap_generizationHom f h b]
    exact (generizationValuation_le_one_iff hy h hne _).2 ⟨_, rfl⟩
  · let := (f.residueFieldMap η).hom.toAlgebra
    have := hasExtension_generizationValuation hy h hne f hy' hne'
    obtain ⟨t, ht⟩ :=
      exists_ord_generizationValuation_eq_one hy' (f.base.hom.map_specializes h) hne'
    exact T.map_mem _ (generizationValuation hy h hne) t ht hα

end Generization

/-! ### Sections on a scheme -/

section Sections

variable (X : Scheme.{u})

/-- **The unramified sections over a scheme**: the families of classes of the residue fields of
the generic points of the irreducible components, unramified at every point below one of them
whose local ring is a discrete valuation ring. On a smooth scheme over a field this is Morel's
product over the components. -/
def sections : AddSubgroup (∀ η : MinimalPoint X, T.obj (X.residueField η)) where
  carrier := {α | ∀ (η : MinimalPoint X) (y : X) (hy : IsDVRPoint X y) (h : (η : X) ⤳ y)
    (hne : (η : X) ≠ y), α η ∈ T.unramified (generizationValuation hy h hne)}
  zero_mem' := fun _ _ _ _ _ ↦ zero_mem _
  add_mem' := fun ha hb η y hy h hne ↦ add_mem (ha η y hy h hne) (hb η y hy h hne)
  neg_mem' := fun ha η y hy h hne ↦ neg_mem (ha η y hy h hne)

variable {X Y Z : Scheme.{u}}

/-- **The restriction of unramified sections** along a morphism that keeps the points of
codimension at most one. -/
def sectionsMap (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f) : T.sections Y →+ T.sections X where
  toFun α := ⟨fun η ↦ T.map (f.residueFieldMap η).hom (α.1 ⟨f η, hf.minimal η η.2⟩),
    fun η y hy h hne ↦ by
      refine T.map_residueFieldMap_mem hy h hne f ?_
      rcases hf.dvr y hy with h0 | hy'
      · exact Or.inl (eq_of_specializes_of_coheight_eq_zero (f.base.hom.map_specializes h) h0)
      · by_cases e : f η = f y
        · exact Or.inl e
        · exact Or.inr ⟨hy', e, α.2 ⟨f η, hf.minimal η η.2⟩ (f y) hy' _ e⟩⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

@[simp]
theorem coe_sectionsMap (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f) (α : T.sections Y)
    (η : MinimalPoint X) :
    (T.sectionsMap f hf α : ∀ η : MinimalPoint X, T.obj (X.residueField η)) η =
      T.map (f.residueFieldMap η).hom (α.1 ⟨f η, hf.minimal η η.2⟩) :=
  rfl

theorem sectionsMap_id (α : T.sections X) :
    T.sectionsMap (𝟙 X) keepsCodimLEOnePoints_id α = α := by
  refine Subtype.ext (funext fun η ↦ ?_)
  change T.map ((𝟙 X : X ⟶ X).residueFieldMap η).hom (α.1 η) = α.1 η
  rw [Scheme.residueFieldMap_id]
  exact T.map_id_apply (α.1 η)

theorem sectionsMap_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : KeepsCodimLEOnePoints f)
    (hg : KeepsCodimLEOnePoints g) (α : T.sections Z) :
    T.sectionsMap (f ≫ g) (hf.comp hg) α = T.sectionsMap f hf (T.sectionsMap g hg α) := by
  refine Subtype.ext (funext fun η ↦ ?_)
  have e : ((f ≫ g).residueFieldMap η).hom =
      (f.residueFieldMap η).hom.comp (g.residueFieldMap (f η)).hom :=
    congr($(Scheme.residueFieldMap_comp f g η).hom)
  exact (congrArg (fun φ ↦ T.map φ (α.1 ⟨g (f η), hg.minimal _ (hf.minimal η η.2)⟩)) e).trans
    (T.map_map _ _ _).symm

end Sections

/-! ### The presheaf on smooth schemes with flat morphisms -/

/-- **The presheaf of unramified sections** on the smooth schemes over a field, with the flat
morphisms. -/
def presheaf (k : Type u) [Field k] :
    (SmFlat (Spec (CommRingCat.of k)))ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (T.sections X.unop.left)
  map f := AddCommGrpCat.ofHom
    (T.sectionsMap f.unop.left (SmFlat.keepsCodimLEOnePoints k f.unop))
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)
    exact T.sectionsMap_id α
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)
    exact T.sectionsMap_comp (SmFlat.keepsCodimLEOnePoints k g.unop)
      (SmFlat.keepsCodimLEOnePoints k f.unop) α

/-! ### Descent along an étale neighbourhood -/

section Etale

variable {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]

/-- **Unramified classes descend along an étale neighbourhood with the same residue field**: at a
point `y'` whose residue field is that of its image, a class over `κ(f η')` whose pullback is
unramified at `y'` is unramified at `f y'`. The second half of Morel's axiom (A1). -/
theorem mem_unramified_of_etale {η' y' : U} (hy' : IsDVRPoint U y') (h' : η' ⤳ y')
    (hne' : η' ≠ y') (hy : IsDVRPoint X (f y')) (hne : f η' ≠ f y')
    [IsIso (f.residueFieldMap y')] {α : T.obj (X.residueField (f η'))}
    (hα : T.map (f.residueFieldMap η').hom α ∈
      T.unramified (generizationValuation hy' h' hne')) :
    α ∈ T.unramified (generizationValuation hy (f.base.hom.map_specializes h') hne) := by
  have := hy.isDomain
  have := hy.isDiscreteValuationRing
  let := (f.residueFieldMap η').hom.toAlgebra
  have := hasExtension_generizationValuation hy' h' hne' f hy hne
  have hf : f η' ⤳ f y' := f.base.hom.map_specializes h'
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (f y'))
  have hπ0 : generizationHom hf π ≠ 0 :=
    (map_ne_zero_iff _ (generizationHom_injective hy hf hne)).2 hπ.ne_zero
  have ht : (generizationValuation hy hf hne).ord ((Units.mk0 _ hπ0 : (X.residueField (f η'))ˣ) :
      X.residueField (f η')) = 1 :=
    ord_generizationHom_of_maximalIdeal_eq_span hy hf hne π hπ.maximalIdeal_eq
  have hw : (generizationValuation hy' h' hne').ord (algebraMap (X.residueField (f η'))
      (U.residueField η') ((Units.mk0 _ hπ0 : (X.residueField (f η'))ˣ) :
        X.residueField (f η'))) = 1 := by
    change (generizationValuation hy' h' hne').ord
      ((f.residueFieldMap η').hom (generizationHom hf π)) = 1
    rw [residueFieldMap_generizationHom f h' π]
    refine ord_generizationHom_of_maximalIdeal_eq_span hy' h' hne' _ ?_
    rw [← f.map_maximalIdeal_stalkMap_of_formallyUnramified y', hπ.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  refine T.descent _ _ _ ht hw ?_ hα
  exact ⟨(algebraMap (ResidueField (generizationValuation hy hf hne).valuationSubring)
      (ResidueField (generizationValuation hy' h' hne').valuationSubring)).injective,
    residueField_algebraMap_surjective_of_etale f hy' h' hne' hy hne
      (ConcreteCategory.bijective_of_isIso (f.residueFieldMap y')).2⟩

end Etale

/-! ### Separatedness and gluing over a Nisnevich covering -/

section Covering

variable {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
  [∀ i (u : U i), IsRegularLocalRing ((U i).presheaf.stalk u)]

omit [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] in
/-- Two sections that agree on the fibre product agree at two generic points over the same point
of the base, one of them with the residue field of the base. -/
theorem map_residueFieldMap_eq_of_pullback [∀ i, Etale (f i)] {i j : ι} (ξ : U i)
    (ζ : U j) (e : f i ξ = f j ζ) (hiso : IsIso ((f i).residueFieldMap ξ))
    (hξ0 : Order.coheight ξ = 0) (hζ0 : Order.coheight ζ = 0)
    (s : ∀ i, T.sections (U i))
    (h₁ : KeepsCodimLEOnePoints (pullback.fst (f i) (f j)))
    (h₂ : KeepsCodimLEOnePoints (pullback.snd (f i) (f j)))
    (hs : T.sectionsMap _ h₁ (s i) = T.sectionsMap _ h₂ (s j)) :
    T.map ((f j).residueFieldMap ζ).hom
      (T.map ((X.residueFieldCongr e).hom.hom.comp
        (haveI := hiso; inv ((f i).residueFieldMap ξ)).hom) ((s i).1 ⟨ξ, hξ0⟩)) =
      (s j).1 ⟨ζ, hζ0⟩ := by
  obtain ⟨z, hz₁, hz₂⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := f i) (g := f j) ξ ζ e
  subst hz₁ hz₂
  have := hiso
  have : IsIso ((pullback.snd (f i) (f j)).residueFieldMap z) :=
    AlgebraicGeometry.Scheme.Pullback.isIso_residueFieldMap_snd z
  have hz0 : Order.coheight z = 0 := coheight_eq_zero_of_etale (pullback.snd (f i) (f j)) z hζ0
  have key := congrFun (congrArg Subtype.val hs) ⟨z, hz0⟩
  apply (T.map_bijective _ (ConcreteCategory.bijective_of_isIso
    ((pullback.snd (f i) (f j)).residueFieldMap z))).1
  refine Eq.trans ?_ key
  have hcat : inv ((f i).residueFieldMap (pullback.fst (f i) (f j) z)) ≫
      (X.residueFieldCongr e).hom ≫ (f j).residueFieldMap (pullback.snd (f i) (f j) z) ≫
        (pullback.snd (f i) (f j)).residueFieldMap z =
      (pullback.fst (f i) (f j)).residueFieldMap z := by
    rw [IsIso.inv_comp_eq, ← Scheme.residueFieldMap_comp, ← Scheme.residueFieldMap_comp]
    exact (residueFieldMap_eq_of_eq pullback.condition z).symm
  rw [T.map_map, T.map_map]
  exact congrArg (fun φ ↦ T.map φ ((s i).1 ⟨pullback.fst (f i) (f j) z, hξ0⟩))
    (congrArg CommRingCat.Hom.hom hcat)

variable {f} (hf : IsNisnevichCovering f)

include hf

omit [∀ i (u : U i), IsRegularLocalRing ((U i).presheaf.stalk u)] in
/-- **The unramified sections are separated for Nisnevich coverings** of schemes with regular
local rings. -/
theorem sections_ext_of_isNisnevichCovering {α β : T.sections X}
    (h : ∀ i (hi : KeepsCodimLEOnePoints (f i)),
      T.sectionsMap (f i) hi α = T.sectionsMap (f i) hi β) :
    α = β := by
  refine Subtype.ext (funext fun η ↦ ?_)
  obtain ⟨η, hη⟩ := η
  obtain ⟨i, ξ, rfl, hiso⟩ := hf.exists_isIso η
  have := hf.etale i
  have hξ0 : Order.coheight ξ = 0 := coheight_eq_zero_of_etale (f i) ξ hη
  have key := congrFun (congrArg Subtype.val (h i (keepsCodimLEOnePoints_of_flat (f i))))
    ⟨ξ, hξ0⟩
  exact (T.map_bijective _
    (ConcreteCategory.bijective_of_isIso ((f i).residueFieldMap ξ))).1 key

/-- **The unramified sections glue over Nisnevich coverings** of schemes with regular local
rings (Morel's Proposition 1.8). -/
theorem exists_sections_of_isNisnevichCovering (s : ∀ i, T.sections (U i))
    (hs : ∀ i j (h₁ : KeepsCodimLEOnePoints (pullback.fst (f i) (f j)))
      (h₂ : KeepsCodimLEOnePoints (pullback.snd (f i) (f j))),
      T.sectionsMap _ h₁ (s i) = T.sectionsMap _ h₂ (s j)) :
    ∃ α : T.sections X, ∀ i (hi : KeepsCodimLEOnePoints (f i)),
      T.sectionsMap (f i) hi α = s i := by
  have hE : ∀ i, Etale (f i) := hf.etale
  have hex : ∀ η : MinimalPoint X, ∃ (i : ι) (ξ : U i),
      f i ξ = η.1 ∧ IsIso ((f i).residueFieldMap ξ) := fun η ↦ hf.exists_isIso η.1
  choose I Ξ hΞ hIso using hex
  have hΞ0 : ∀ η, Order.coheight (Ξ η) = 0 := fun η ↦
    coheight_eq_zero_of_etale (f (I η)) (Ξ η) ((hΞ η).symm ▸ η.2)
  let a : ∀ η : MinimalPoint X, T.obj (X.residueField η) := fun η ↦
    T.map ((X.residueFieldCongr (hΞ η)).hom.hom.comp
      (haveI := hIso η; inv ((f (I η)).residueFieldMap (Ξ η))).hom)
      ((s (I η)).1 ⟨Ξ η, hΞ0 η⟩)
  have hC : ∀ (j : ι) (ζ : U j) (hζ0 : Order.coheight ζ = 0)
      (hmin : Order.coheight (f j ζ) = 0),
      T.map ((f j).residueFieldMap ζ).hom (a ⟨f j ζ, hmin⟩) = (s j).1 ⟨ζ, hζ0⟩ :=
    fun j ζ hζ0 hmin ↦ T.map_residueFieldMap_eq_of_pullback f (Ξ ⟨f j ζ, hmin⟩) ζ (hΞ _)
      (hIso _) (hΞ0 _) hζ0 s (keepsCodimLEOnePoints_of_flat _) (keepsCodimLEOnePoints_of_flat _)
      (hs _ _ _ _)
  refine ⟨⟨a, ?_⟩, fun i hi ↦ Subtype.ext (funext fun ζ ↦ hC i ζ ζ.2 _)⟩
  intro η y hy h hne
  obtain ⟨η, hη⟩ := η
  obtain ⟨j, y', rfl, hiso⟩ := hf.exists_isIso y
  have hy' : IsDVRPoint (U j) y' := isDVRPoint_of_etale (f j) y' hy
  obtain ⟨η', hη'0, h', hne'⟩ := hy'.exists_generization
  have hmin : Order.coheight (f j η') = 0 :=
    (keepsCodimLEOnePoints_of_flat (f j)).minimal η' hη'0
  have hne'' : f j η' ≠ f j y' := fun e ↦
    hne (eq_of_specializes_of_coheight_eq_zero h (e ▸ hmin))
  obtain rfl : f j η' = η :=
    hy.generization_unique ((f j).base.hom.map_specializes h') hne'' h hne
  refine T.mem_unramified_of_etale (f j) hy' h' hne' hy hne'' ?_
  rw [hC j η' hη'0 hη]
  exact (s j).2 ⟨η', hη'0⟩ y' hy' h' hne'

end Covering

/-! ### The sheaf -/

variable (k : Type u) [Field k]

/-- **The unramified sections form a Nisnevich sheaf on the smooth schemes over a field with the
flat morphisms** (Morel's Proposition 1.8). -/
theorem isSheaf_presheaf :
    Presheaf.IsSheaf (smFlatNisnevichTopology (Spec (CommRingCat.of k))) (T.presheaf k) := by
  intro E
  rw [smFlatNisnevichTopology, Presieve.isSheaf_coverage]
  rintro X R ⟨ι, U, f, rfl, hf⟩
  have hE : ∀ i, Etale (f i).left := hf.etale
  have hX : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) :=
    have : Smooth X.hom := X.prop
    isRegularLocalRing_stalk_of_smooth_field X.hom
  have hU : ∀ i (u : (U i).left), IsRegularLocalRing ((U i).left.presheaf.stalk u) := fun i ↦
    have : Smooth (U i).hom := (U i).prop
    isRegularLocalRing_stalk_of_smooth_field (U i).hom
  refine isSheafFor_coyoneda_of_existsUnique _ f (fun s hs ↦ ?_) E
  obtain ⟨α, hα⟩ := T.exists_sections_of_isNisnevichCovering hf s
    fun i j h₁ h₂ ↦ hs i j (SmFlat.pullbackObj (f i) (f j)) (SmFlat.pullbackFst (f i) (f j))
      (SmFlat.pullbackSnd (f i) (f j)) (SmFlat.pullback_condition (f i) (f j))
  exact ⟨α, fun i ↦ hα i (SmFlat.keepsCodimLEOnePoints k (f i)), fun β hβ ↦
    T.sections_ext_of_isNisnevichCovering hf fun i hi ↦ (hβ i).trans (hα i hi).symm⟩

/-- **The unramified sheaf of a theory** on the smooth schemes over a field with the flat
morphisms. -/
def sheaf : FlatAbSheaf k :=
  ⟨T.presheaf k, T.isSheaf_presheaf k⟩

/-! ### Maps of theories -/

section Maps

variable {T} {T' : UnramifiedTheory.{u}}

/-- Maps of the groups of fields that preserve unramified classes, on the sections. -/
def sectionsHom (e : ∀ (F : Type u) [Field F], T.obj F →+ T'.obj F)
    (hunr : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) {x : T.obj F},
      x ∈ T.unramified v → e F x ∈ T'.unramified v) (X : Scheme.{u}) :
    T.sections X →+ T'.sections X where
  toFun α := ⟨fun η ↦ e _ (α.1 η), fun η y hy h hne ↦ hunr _ (α.2 η y hy h hne)⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

/-- **The map of sheaves of a map of theories**: maps of the groups of fields, natural in the
field, that preserve unramified classes. -/
def sheafHom (e : ∀ (F : Type u) [Field F], T.obj F →+ T'.obj F)
    (hmap : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) (x : T.obj F),
      e E (T.map φ x) = T'.map φ (e F x))
    (hunr : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) {x : T.obj F},
      x ∈ T.unramified v → e F x ∈ T'.unramified v) : T.sheaf k ⟶ T'.sheaf k :=
  ObjectProperty.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom (sectionsHom e hunr X.unop.left)
      naturality := fun _ _ _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
        Subtype.ext (funext fun _ ↦ hmap _ _)) }

/-- **Two theories with the same classes, maps and unramified classes have the same sheaf.** -/
def sheafCongr (e : ∀ (F : Type u) [Field F], T.obj F ≃+ T'.obj F)
    (hmap : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) (x : T.obj F),
      e E (T.map φ x) = T'.map φ (e F x))
    (hunr : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (x : T.obj F),
      x ∈ T.unramified v ↔ e F x ∈ T'.unramified v) : T.sheaf k ≅ T'.sheaf k where
  hom := sheafHom k (fun F _ ↦ (e F).toAddMonoidHom) hmap fun v _ ↦ (hunr v _).1
  inv := sheafHom k (fun F _ ↦ (e F).symm.toAddMonoidHom)
    (fun φ x ↦ (e _).symm_apply_eq.2 (by
      rw [hmap]
      exact congrArg _ ((e _).apply_symm_apply x).symm))
    fun v x hx ↦ (hunr v _).2 (by
      rw [show e _ ((e _).symm.toAddMonoidHom x) = x from (e _).apply_symm_apply x]
      exact hx)
  hom_inv_id := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ (e _).symm_apply_apply _)
  inv_hom_id := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ (e _).apply_symm_apply _)

end Maps

/-! ### The sections over the base field -/

/-- The residue field of the point of `Spec k` is `k`. -/
def residueFieldSpecEquiv :
    k ≃+* (Spec (CommRingCat.of k)).residueField
      (default : MinimalPoint (Spec (CommRingCat.of k))).1 :=
  (functionFieldSpecEquiv k).trans (functionFieldEquivResidueField (Spec (CommRingCat.of k)))

/-- On `Spec k` every family is unramified: there is no point of codimension one. -/
theorem sections_spec_eq_top : T.sections (Spec (CommRingCat.of k)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim

/-- The unramified sections over `Spec k` are the group of the field `k`. -/
def sectionsSpecEquiv : T.sections (Spec (CommRingCat.of k)) ≃+ T.obj k where
  toFun α := T.map (residueFieldSpecEquiv k).symm.toRingHom (α.1 default)
  invFun β := ⟨uniqueElim
      (α := fun η : MinimalPoint (Spec (CommRingCat.of k)) ↦
        T.obj ((Spec (CommRingCat.of k)).residueField η))
      (T.map (residueFieldSpecEquiv k).toRingHom β), by
    rw [T.sections_spec_eq_top k]
    trivial⟩
  left_inv α := by
    refine Subtype.ext (funext fun η ↦ ?_)
    obtain rfl : η = default := Subsingleton.elim _ _
    change uniqueElim
      (α := fun η : MinimalPoint (Spec (CommRingCat.of k)) ↦
        T.obj ((Spec (CommRingCat.of k)).residueField η))
      (T.map (residueFieldSpecEquiv k).toRingHom
        (T.map (residueFieldSpecEquiv k).symm.toRingHom (α.1 default))) default = α.1 default
    rw [uniqueElim_default, T.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, T.map_id_apply]
  right_inv β := by
    change T.map (residueFieldSpecEquiv k).symm.toRingHom
      (uniqueElim (α := fun η : MinimalPoint (Spec (CommRingCat.of k)) ↦
        T.obj ((Spec (CommRingCat.of k)).residueField η))
        (T.map (residueFieldSpecEquiv k).toRingHom β) default) = β
    rw [uniqueElim_default, T.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, T.map_id_apply]
  map_add' α β := map_add _ _ _

/-- **The sections of the unramified sheaf over `Spec k` are the group of the field `k`.** -/
def sectionsEquiv : (T.sheaf k).sections ≃+ T.obj k :=
  T.sectionsSpecEquiv k

end UnramifiedTheory

end AtlasOfSpheres
