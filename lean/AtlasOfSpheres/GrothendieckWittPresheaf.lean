import AtlasOfSpheres.GrothendieckWittFunctor

/-!
# The Grothendieck–Witt and Witt presheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* Identities and composites of morphisms of dualities and of exact form functors; the maps of
  `GW0` and `W0` respect them (`mapGW0_id`, `mapGW0_comp`).
* `DualityData.Hom.Iso`: an isomorphism of the functors compatible with the comparisons of the
  duals. Isomorphic exact form functors induce the same maps (`mapGW0_eq_of_iso`), by the relation
  (2) of Definition 1.39 along the isomorphism (Schlichting, arXiv:1209.0848v3, p. 26).
* Pullback of vector bundles along the identity and along a composite is isomorphic to the
  identity and to the composite as a morphism of dualities (TauCeti's `pullbackDualIso_hom_id`,
  `pullbackDualIso_hom_comp`), so `GW0Shifted.map` and `WShifted.map` respect identities and
  composites, and `gw0ShiftedPresheaf j`, `wShiftedPresheaf j` are presheaves on all schemes.

Not here: these groups are `u`-small (the presheaves take values in `AddCommGrpCat.{u + 1}`), so
not yet the Nisnevich sheaves.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

/-! ## Identities, composites and isomorphisms of morphisms of dualities -/

namespace DualityData

variable {C : Type u} [Category.{v} C] [Preadditive C] {C' : Type u} [Category.{v} C']
  [Preadditive C'] {C'' : Type u} [Category.{v} C''] [Preadditive C'']
  {δ : DualityData C} {δ' : DualityData C'} {δ'' : DualityData C''}

/-- The identity morphism of a duality. -/
noncomputable def Hom.id (δ : DualityData C) : Hom δ δ where
  F := 𝟭 C
  φ := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp
  compat X := by simp

@[simp]
theorem Hom.id_φX (δ : DualityData C) (X : C) : ((Hom.id δ).φX X).hom = 𝟙 _ :=
  rfl

/-- The composite of morphisms of dualities. -/
noncomputable def Hom.comp (G : Hom δ δ') (H : Hom δ' δ'') : Hom δ δ'' where
  F := G.F ⋙ H.F
  φ := NatIso.ofComponents (fun X ↦ H.F.mapIso (G.φ.app X) ≪≫ H.φ.app (op (G.F.obj X.unop)))
    fun {X Y} f ↦ by
      have h₁ := G.φ.hom.naturality f
      have h₂ := H.φ.hom.naturality (G.F.map f.unop).op
      dsimp at h₁ h₂ ⊢
      rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
  compat X := by
    have hG := G.compat_φX X
    have hH := H.compat_φX (G.F.obj X)
    have hn := H.φX_naturality (G.φX X).hom
    change δ''.η.hom.app (H.F.obj (G.F.obj X)) ≫
        δ''.D.map (H.F.map (G.φX X).hom ≫ (H.φX (G.F.obj X)).hom).op =
      H.F.map (G.F.map (δ.η.hom.app X)) ≫ H.F.map (G.φX (δ.D.obj (op X))).hom ≫
        (H.φX (G.F.obj (δ.D.obj (op X)))).hom
    rw [op_comp, Functor.map_comp, ← Category.assoc, hH, Category.assoc, ← hn,
      ← Category.assoc, ← Functor.map_comp, hG, Functor.map_comp, Category.assoc]

@[simp]
theorem Hom.comp_φX (G : Hom δ δ') (H : Hom δ' δ'') (X : C) :
    ((G.comp H).φX X).hom = H.F.map (G.φX X).hom ≫ (H.φX (G.F.obj X)).hom :=
  rfl

/-- An isomorphism of morphisms of dualities: an isomorphism of the functors compatible with the
comparisons of the duals. -/
structure Hom.Iso (G H : Hom δ δ') where
  /-- The isomorphism of the functors. -/
  θ : G.F ≅ H.F
  compat : ∀ X : C, (G.φX X).hom =
    θ.hom.app (δ.D.obj (op X)) ≫ (H.φX X).hom ≫ δ'.D.map (θ.hom.app X).op

namespace Hom.Iso

/-- Composite of isomorphisms of morphisms of dualities. -/
def trans {G H K : Hom δ δ'} (e : Hom.Iso G H) (e' : Hom.Iso H K) : Hom.Iso G K where
  θ := e.θ ≪≫ e'.θ
  compat X := by
    rw [e.compat, e'.compat]
    simp only [Iso.trans_hom, NatTrans.comp_app, op_comp, Functor.map_comp, Category.assoc]

variable {G H : Hom δ δ'}

/-- An isomorphism of morphisms of dualities induces one of the shifted dualities of
complexes. -/
noncomputable def shifted (e : Hom.Iso G H) (j : ℤ) : Hom.Iso (G.shifted j) (H.shifted j) where
  θ := NatIso.mapHomologicalComplex e.θ _
  compat E := by
    ext n
    exact e.compat (E.X (-j - n))

/-- An isomorphism of morphisms of dualities from the compatibility with the inverse. -/
def mk' {G H : Hom δ δ'} (θ : G.F ≅ H.F)
    (h : ∀ X : C, (G.φX X).hom ≫ δ'.D.map (θ.inv.app X).op = θ.hom.app (δ.D.obj (op X)) ≫ (H.φX X).hom) :
    Hom.Iso G H where
  θ := θ
  compat X := by
    rw [← Category.assoc, ← h X, Category.assoc, ← Functor.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

end Hom.Iso

/-- The shifted duality of the identity is the identity. -/
noncomputable def Hom.shiftedIdIso (δ : DualityData C) (j : ℤ) :
    Hom.Iso ((Hom.id δ).shifted j) (Hom.id (δ.shifted j)) where
  θ := Functor.mapHomologicalComplexIdIso C _
  compat E := by
    ext n
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ δ.D.map (𝟙 _).op
    simp

/-- The shifted duality of a composite is the composite. -/
noncomputable def Hom.shiftedCompIso (G : Hom δ δ') (H : Hom δ' δ'') (j : ℤ) :
    Hom.Iso ((G.comp H).shifted j) ((G.shifted j).comp (H.shifted j)) where
  θ := (Functor.mapHomologicalComplexCompIso (Iso.refl (G.F ⋙ H.F)) _).symm
  compat E := by
    ext n
    change H.F.map (G.φX (E.X (-j - n))).hom ≫ (H.φX (G.F.obj (E.X (-j - n)))).hom =
      𝟙 _ ≫ (H.F.map (G.φX (E.X (-j - n))).hom ≫ (H.φX (G.F.obj (E.X (-j - n)))).hom) ≫
        δ''.D.map (𝟙 _).op
    simp

end DualityData

/-! ## Identities and composites of exact form functors -/

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [HasBinaryBiproducts C']
  {C'' : Type u} [Category.{v} C''] [Preadditive C''] [HasBinaryBiproducts C'']

namespace FormFunctor

/-- The identity exact form functor. -/
noncomputable def id (𝓔 : FormCategory C) : FormFunctor 𝓔 𝓔 where
  G := DualityData.Hom.id 𝓔.duality
  obj _ h := h
  w _ _ _ _ _ h := h
  conf _ h _ _ _ := h

/-- The composite of exact form functors. -/
noncomputable def comp {𝓔 : FormCategory C} {𝓔' : FormCategory C'} {𝓔'' : FormCategory C''}
    (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') : FormFunctor 𝓔 𝓔'' where
  G := Φ.G.comp Ψ.G
  obj X h := Ψ.obj _ (Φ.obj X h)
  w X Y f hX hY h := Ψ.w _ (Φ.obj X hX) (Φ.obj Y hY) (Φ.w f hX hY h)
  conf S h h₁ h₂ h₃ := Ψ.conf _ (Φ.conf S h h₁ h₂ h₃) (Φ.obj _ h₁) (Φ.obj _ h₂) (Φ.obj _ h₃)

variable {𝓔 : FormCategory C} {𝓔' : FormCategory C'} {𝓔'' : FormCategory C''}

omit [HasBinaryBiproducts C] in
theorem mapSpace_id [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities]
    [𝓔.obj.IsClosedUnderIsomorphisms] (hD : 𝓔.IsDualClosed) (p : 𝓔.SymmetricSpace) :
    (FormFunctor.id 𝓔).mapSpace hD p = p :=
  Subtype.ext (congrArg (Sigma.mk _) (Category.comp_id _))

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] [HasBinaryBiproducts C''] in
theorem mapSpace_comp [𝓔'.w.RespectsIso] [𝓔'.w.ContainsIdentities]
    [𝓔'.obj.IsClosedUnderIsomorphisms] [𝓔''.w.RespectsIso] [𝓔''.w.ContainsIdentities]
    [𝓔''.obj.IsClosedUnderIsomorphisms] (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'')
    (hD : 𝓔.IsDualClosed) (hD' : 𝓔'.IsDualClosed) (p : 𝓔.SymmetricSpace) :
    (Φ.comp Ψ).mapSpace hD p = Ψ.mapSpace hD' (Φ.mapSpace hD p) :=
  Subtype.ext (congrArg (Sigma.mk _) (by
    change Ψ.G.F.map (Φ.G.F.map p.1.2) ≫ Ψ.G.F.map (Φ.G.φX p.1.1).hom ≫
        (Ψ.G.φX (Φ.G.F.obj p.1.1)).hom =
      Ψ.G.F.map (Φ.G.F.map p.1.2 ≫ (Φ.G.φX p.1.1).hom) ≫ (Ψ.G.φX (Φ.G.F.obj p.1.1)).hom
    rw [Functor.map_comp, Category.assoc]))

section Maps

variable [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities] [𝓔.obj.IsClosedUnderIsomorphisms]
  [𝓔'.w.RespectsIso] [𝓔'.w.ContainsIdentities] [𝓔'.obj.IsClosedUnderIsomorphisms]
  [𝓔''.w.RespectsIso] [𝓔''.w.ContainsIdentities] [𝓔''.obj.IsClosedUnderIsomorphisms]
  (hD : 𝓔.IsDualClosed) (hD' : 𝓔'.IsDualClosed)

theorem mapGW0_id : (FormFunctor.id 𝓔).mapGW0 hD = AddMonoidHom.id _ := by
  ext p
  simp [mapGW0_mk, mapSpace_id]

theorem mapW0_id : (FormFunctor.id 𝓔).mapW0 hD = AddMonoidHom.id _ := by
  ext p
  simp [mapW0_mk, mapSpace_id]

omit [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities] [𝓔.obj.IsClosedUnderIsomorphisms] in
theorem mapGW0_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') :
    (Φ.comp Ψ).mapGW0 hD = (Ψ.mapGW0 hD').comp (Φ.mapGW0 hD) := by
  ext p
  simp [mapGW0_mk, mapSpace_comp _ _ hD hD']

omit [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities] [𝓔.obj.IsClosedUnderIsomorphisms] in
theorem mapW0_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') :
    (Φ.comp Ψ).mapW0 hD = (Ψ.mapW0 hD').comp (Φ.mapW0 hD) := by
  ext p
  simp [mapW0_mk, mapSpace_comp _ _ hD hD']

omit [HasBinaryBiproducts C] [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities]
  [𝓔.obj.IsClosedUnderIsomorphisms] [𝓔'.obj.IsClosedUnderIsomorphisms] in
/-- The images of a symmetric space under isomorphic form functors differ by a relation (2). -/
theorem mapSpace_sub_mem_of_iso (Φ Ψ : FormFunctor 𝓔 𝓔') (e : DualityData.Hom.Iso Φ.G Ψ.G)
    (p : 𝓔.SymmetricSpace) :
    FreeAddCommGroup.of (Ψ.mapSpace hD p) - FreeAddCommGroup.of (Φ.mapSpace hD p) ∈
      𝓔'.relations₁₂ := by
  refine Or.inr ⟨Φ.mapSpace hD p, Ψ.mapSpace hD p, e.θ.hom.app p.1.1,
    MorphismProperty.of_isIso _ _, ?_, rfl⟩
  refine congrArg (Sigma.mk _) ?_
  change Φ.G.F.map p.1.2 ≫ (Φ.G.φX p.1.1).hom = e.θ.hom.app p.1.1 ≫
    (Ψ.G.F.map p.1.2 ≫ (Ψ.G.φX p.1.1).hom) ≫ 𝓔'.duality.D.map (e.θ.hom.app p.1.1).op
  rw [e.compat, ← Category.assoc, e.θ.hom.naturality]
  simp only [Category.assoc]

omit [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities] [𝓔.obj.IsClosedUnderIsomorphisms] in
/-- **Isomorphic exact form functors induce the same map of Grothendieck–Witt groups.** -/
theorem mapGW0_eq_of_iso (Φ Ψ : FormFunctor 𝓔 𝓔') (e : DualityData.Hom.Iso Φ.G Ψ.G) :
    Φ.mapGW0 hD = Ψ.mapGW0 hD := by
  ext p
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  exact ((QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure
    (Or.inl (Φ.mapSpace_sub_mem_of_iso hD Ψ e p)))).symm

omit [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities] [𝓔.obj.IsClosedUnderIsomorphisms] in
/-- **Isomorphic exact form functors induce the same map of Witt groups.** -/
theorem mapW0_eq_of_iso (Φ Ψ : FormFunctor 𝓔 𝓔') (e : DualityData.Hom.Iso Φ.G Ψ.G) :
    Φ.mapW0 hD = Ψ.mapW0 hD := by
  ext p
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  exact ((QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure
    (Or.inl (Φ.mapSpace_sub_mem_of_iso hD Ψ e p)))).symm

end Maps

end FormFunctor

end FormCategory

/-! ## Pullback of vector bundles: identities and composites -/

section VectorBundles

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

@[simp]
theorem vectorBundleDualityPullback_φX {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    ((vectorBundleDualityPullback f).φX E).hom = (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom :=
  rfl

/-- Pullback along the identity is the identity, as morphisms of dualities. -/
noncomputable def vectorBundleDualityPullbackIdIso (X : Scheme.{u}) :
    DualityData.Hom.Iso (vectorBundleDualityPullback (𝟙 X))
      (DualityData.Hom.id (vectorBundleDuality X)) :=
  DualityData.Hom.Iso.mk' (FiniteLocallyFreeSheaf.pullbackId X) fun E ↦ by
    rw [vectorBundleDualityPullback_φX, DualityData.Hom.id_φX]
    exact (FiniteLocallyFreeSheaf.pullbackDualIso_hom_id E).trans (Category.comp_id _).symm

/-- Pullback along a composite is the composite of the pullbacks, as morphisms of dualities. -/
noncomputable def vectorBundleDualityPullbackCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    DualityData.Hom.Iso (vectorBundleDualityPullback (f ≫ g))
      ((vectorBundleDualityPullback g).comp (vectorBundleDualityPullback f)) :=
  DualityData.Hom.Iso.mk' (FiniteLocallyFreeSheaf.pullbackComp f g).symm fun E ↦ by
    rw [vectorBundleDualityPullback_φX, DualityData.Hom.comp_φX, vectorBundleDualityPullback_φX,
      vectorBundleDualityPullback_φX, Iso.symm_inv, Iso.symm_hom]
    exact FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp f g E

variable {X Y Z : Scheme.{u}}

/-- **`GW^{[j]}_0` respects the identity.** -/
theorem GW0Shifted.map_id (X : Scheme.{u}) (j : ℤ) :
    GW0Shifted.map (𝟙 X) j = AddMonoidHom.id _ := by
  rw [GW0Shifted.map, FormCategory.FormFunctor.mapGW0_eq_of_iso _ _ (FormCategory.FormFunctor.id _)
    (((vectorBundleDualityPullbackIdIso X).shifted j).trans
      (DualityData.Hom.shiftedIdIso _ j)),
    FormCategory.FormFunctor.mapGW0_id]

/-- **`W^{[j]}` respects the identity.** -/
theorem WShifted.map_id (X : Scheme.{u}) (j : ℤ) :
    WShifted.map (𝟙 X) j = AddMonoidHom.id _ := by
  rw [WShifted.map, FormCategory.FormFunctor.mapW0_eq_of_iso _ _ (FormCategory.FormFunctor.id _)
    (((vectorBundleDualityPullbackIdIso X).shifted j).trans
      (DualityData.Hom.shiftedIdIso _ j)),
    FormCategory.FormFunctor.mapW0_id]

/-- **`GW^{[j]}_0` respects composites.** -/
theorem GW0Shifted.map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℤ) :
    GW0Shifted.map (f ≫ g) j = (GW0Shifted.map f j).comp (GW0Shifted.map g j) := by
  rw [GW0Shifted.map, FormCategory.FormFunctor.mapGW0_eq_of_iso _ _
    ((sPerfPullback g j).comp (sPerfPullback f j))
    (((vectorBundleDualityPullbackCompIso f g).shifted j).trans
      (DualityData.Hom.shiftedCompIso _ _ j)),
    FormCategory.FormFunctor.mapGW0_comp (sPerf_isDualClosed Z j) (sPerf_isDualClosed Y j)]
  rfl

/-- **`W^{[j]}` respects composites.** -/
theorem WShifted.map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℤ) :
    WShifted.map (f ≫ g) j = (WShifted.map f j).comp (WShifted.map g j) := by
  rw [WShifted.map, FormCategory.FormFunctor.mapW0_eq_of_iso _ _
    ((sPerfPullback g j).comp (sPerfPullback f j))
    (((vectorBundleDualityPullbackCompIso f g).shifted j).trans
      (DualityData.Hom.shiftedCompIso _ _ j)),
    FormCategory.FormFunctor.mapW0_comp (sPerf_isDualClosed Z j) (sPerf_isDualClosed Y j)]
  rfl

/-- **`X ↦ GW^{[j]}_0(X)`**, a presheaf of abelian groups on all schemes, in the universe one up
(its smallness is not proved here). -/
noncomputable def gw0ShiftedPresheaf (j : ℤ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj X := AddCommGrpCat.of (GW0Shifted X.unop j)
  map f := AddCommGrpCat.ofHom (GW0Shifted.map f.unop j)
  map_id X := by
    ext x
    simp [GW0Shifted.map_id]
  map_comp f g := by
    ext x
    simp [GW0Shifted.map_comp]

/-- **`X ↦ W^{[j]}(X)`**, a presheaf of abelian groups on all schemes, in the universe one up. -/
noncomputable def wShiftedPresheaf (j : ℤ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj X := AddCommGrpCat.of (WShifted X.unop j)
  map f := AddCommGrpCat.ofHom (WShifted.map f.unop j)
  map_id X := by
    ext x
    simp [WShifted.map_id]
  map_comp f g := by
    ext x
    simp [WShifted.map_comp]

end VectorBundles

end AtlasOfSpheres
