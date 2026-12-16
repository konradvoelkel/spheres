import AtlasOfSpheres.HomotopyFibrePi
import AtlasOfSpheres.GrothendieckWittOne

/-!
# `GW^{[j]}_n` of schemes for `n ≥ 2`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

The functoriality of `GWGroup 𝓔 x n = π_n` of the Grothendieck–Witt space (the homotopy fibre of
`|(wR• 𝓔)_h| → |wS• 𝓔|`) at a zero space `x`. Every flag on `[0]` is a zero object, so `wS₀ 𝓔` has the
image of `x` as a terminal object, and `HomotopyFibrePi.lean` applies.

* `FormFunctor.mapGWGroup`, with `mapGWGroup_id`, `mapGWGroup_comp`, `mapGWGroup_eq_of_iso`;
  `small_GWGroup`.
* `GWShifted X j n`, the presheaf `gwShiftedPresheaf j n` of `GW^{[j]}_{n+2}` and its Nisnevich sheaf
  `gwShiftedSheaf S j n`.
* `gwSheaf S j n`: the sheaf `𝐆𝐖^j_n` for all integers `j`, `n`.
-/

open CategoryTheory Limits Opposite Simplicial
open TauCeti TauCeti.CategoryTheory
open scoped Topology

namespace AtlasOfSpheres

universe w v u

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [HasBinaryBiproducts C']
  {C'' : Type u} [Category.{v} C''] [Preadditive C''] [HasBinaryBiproducts C'']

omit [HasBinaryBiproducts C] in
/-- Maps of flags are equal if their components are. -/
theorem flagCat_hom_ext {𝓔 : FormCategory C} [𝓔.w.IsMultiplicative] {P : Type*} [Preorder P]
    {A B : flagCat 𝓔 P} {f g : A ⟶ B} (h : ∀ x, f.1.hom.app x = g.1.hom.app x) : f = g := by
  ext1
  ext1
  ext x
  exact h x

omit [HasBinaryBiproducts C] in
/-- Every flag on `[0]` is a zero object. -/
theorem isZero_flag_zero {𝓔 : FormCategory C} (A : Arr (Fin (0 + 1)) ⥤ C) (hA : IsFlag 𝓔 A) :
    IsZero A :=
  Functor.isZero _ fun x ↦ by
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have h : x = Arr.mk 0 0 le_rfl :=
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    rw [h]
    exact hA.zero 0

omit [HasBinaryBiproducts C] in
/-- **Every object of `wS₀ 𝓔` is terminal.** -/
theorem nonempty_isTerminal_waldhausenS_zero (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative]
    [𝓔.w.RespectsIso] (A : flagCat 𝓔 (Fin (0 + 1))) : Nonempty (IsTerminal A) := by
  have hA := isZero_flag_zero A.obj.obj A.obj.property
  refine ⟨IsTerminal.ofUniqueHom (fun B ↦ ⟨ObjectProperty.homMk
    ((isZero_flag_zero B.obj.obj B.obj.property).iso hA).hom,
      fun x ↦ MorphismProperty.of_isIso 𝓔.w
        (((isZero_flag_zero B.obj.obj B.obj.property).iso hA).hom.app x)⟩) fun B f ↦ ?_⟩
  ext1
  ext1
  exact hA.eq_of_tgt _ _

/-- The homotopy groups of the Grothendieck–Witt space as those of the homotopy pullback. -/
noncomputable def gwPiEquiv (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative] [𝓔.w.RespectsIso]
    (x : 𝓔.ZeroSpace) (n : ℕ) :
    π_ (n + 1) (gwSpace 𝓔 x.1) (gwSpace.basepoint 𝓔 x.1) ≃*
      HomotopyGroup (Fin (n + 1)) (sqPullback (hermitianRForget 𝓔)) (sqVertex _ x.1) :=
  fibrePiEquiv (hermitianRForget 𝓔) x.1 (nonempty_isTerminal_waldhausenS_zero 𝓔 _).some

namespace FormFunctor

variable {𝓔 : FormCategory C} {𝓔' : FormCategory C'} {𝓔'' : FormCategory C''}
  [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative] [𝓔''.w.IsMultiplicative]
  [𝓔.w.RespectsIso] [𝓔'.w.RespectsIso] [𝓔''.w.RespectsIso]

/-! ## Cells on `wS•` -/

/-- The cell on `wS•` of an isomorphism of form functors. -/
def cellOfIsoS (Φ Ψ : FormFunctor 𝓔 𝓔') (e : DualityData.Hom.Iso Φ.G Ψ.G) :
    SimplicialCell Φ.mapWaldhausenS Ψ.mapWaldhausenS where
  app n :=
    { app := fun (A : flagCat 𝓔 (Fin (n.unop.len + 1))) ↦
        ⟨ObjectProperty.homMk (Functor.whiskerLeft A.obj.obj e.θ.hom),
          fun x ↦ MorphismProperty.of_isIso 𝓔'.w (e.θ.hom.app (A.obj.obj.obj x))⟩
      naturality := fun _ _ _ ↦ flagCat_hom_ext fun _ ↦ e.θ.hom.naturality _ }
  naturality _ := rfl

/-- The cell on `wS•` of the identity. -/
noncomputable def cellIdS : SimplicialCell (FormFunctor.id 𝓔).mapWaldhausenS (𝟙 (waldhausenS 𝓔)) where
  app n :=
    { app := fun (A : flagCat 𝓔 (Fin (n.unop.len + 1))) ↦
        ⟨ObjectProperty.homMk (𝟙 A.obj.obj), fun _ ↦ 𝓔.w.id_mem _⟩
      naturality := fun _ _ _ ↦ flagCat_hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }
  naturality _ := rfl

/-- The cell on `wS•` of a composite. -/
noncomputable def cellCompS (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') :
    SimplicialCell (Φ.comp Ψ).mapWaldhausenS (Φ.mapWaldhausenS ≫ Ψ.mapWaldhausenS) where
  app n :=
    { app := fun (A : flagCat 𝓔 (Fin (n.unop.len + 1))) ↦
        ⟨ObjectProperty.homMk (𝟙 ((A.obj.obj ⋙ Φ.G.F) ⋙ Ψ.G.F)), fun _ ↦ 𝓔''.w.id_mem _⟩
      naturality := fun _ _ _ ↦ flagCat_hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }
  naturality _ := rfl

/-! ## The map of `GW_n` -/

/-- The map of homotopy groups of the homotopy pullbacks. -/
noncomputable def mapSqPi (Φ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed)
    (x : 𝓔.ZeroSpace) (y : 𝓔'.ZeroSpace) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (sqPullback (hermitianRForget 𝓔)) (sqVertex _ x.1) →*
      HomotopyGroup (Fin (n + 1)) (sqPullback (hermitianRForget 𝓔')) (sqVertex _ y.1) :=
  sqPiMap (Φ.mapHermitianR hD hc) Φ.mapWaldhausenS (Φ.hermitianRForget_comp_mapWaldhausenS hD hc)
    (ZeroSpace.isometry _ (Φ.isZero_mapHermitianR hD hc x) y)

omit [𝓔.w.RespectsIso] in
theorem mapSqPi_eq_of_iso (Φ Ψ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (e : DualityData.Hom.Iso Φ.G Ψ.G) (x : 𝓔.ZeroSpace) (y : 𝓔'.ZeroSpace)
    (n : ℕ) : Φ.mapSqPi hD hc x y n = Ψ.mapSqPi hD hc x y n := by
  have h := sqPiMap_cell (N := Fin (n + 1)) (Φ.hermitianRForget_comp_mapWaldhausenS hD hc)
    (Ψ.hermitianRForget_comp_mapWaldhausenS hD hc) (Φ.cellOfIso Ψ hD hc e) (Φ.cellOfIsoS Ψ e)
    (fun _ ↦ rfl) (c := x.1) (d := y.1)
    (ZeroSpace.isometry _ (Ψ.isZero_mapHermitianR hD hc x) y)
  exact (congrArg _ (ZeroSpace.hom_eq _ _ _)).trans h

theorem mapSqPi_id (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) (x : 𝓔.ZeroSpace) (n : ℕ) :
    (FormFunctor.id 𝓔).mapSqPi hD hc x x n = MonoidHom.id _ := by
  have h := sqPiMap_cell (N := Fin (n + 1))
    ((FormFunctor.id 𝓔).hermitianRForget_comp_mapWaldhausenS hD hc)
    (show hermitianRForget 𝓔 ≫ 𝟙 _ = 𝟙 _ ≫ hermitianRForget 𝓔 from rfl) (cellId hD hc) cellIdS
    (fun _ ↦ rfl) (c := x.1) (d := x.1) (𝟙 (x.1 : (hermitianRForm 𝓔 0).SymmCat))
  exact (congrArg _ (ZeroSpace.hom_eq _ _ _)).trans (h.trans (sqPiMap_id _ _ _))

omit [𝓔.w.RespectsIso] in
theorem mapSqPi_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (hD' : 𝓔'.IsDualClosed) (hc' : 𝓔'.ConfDualClosed) (x : 𝓔.ZeroSpace)
    (y : 𝓔'.ZeroSpace) (z : 𝓔''.ZeroSpace) (n : ℕ) :
    (Φ.comp Ψ).mapSqPi hD hc x z n =
      (Ψ.mapSqPi hD' hc' y z n).comp (Φ.mapSqPi hD hc x y n) := by
  have hsq : hermitianRForget 𝓔 ≫ Φ.mapWaldhausenS ≫ Ψ.mapWaldhausenS =
      (Φ.mapHermitianR hD hc ≫ Ψ.mapHermitianR hD' hc') ≫ hermitianRForget 𝓔'' := rfl
  have h₁ := sqPiMap_comp (N := Fin (n + 1)) (Φ.mapHermitianR hD hc) Φ.mapWaldhausenS
    (Φ.hermitianRForget_comp_mapWaldhausenS hD hc) (Ψ.mapHermitianR hD' hc') Ψ.mapWaldhausenS
    (Ψ.hermitianRForget_comp_mapWaldhausenS hD' hc') hsq
    (ZeroSpace.isometry _ (Φ.isZero_mapHermitianR hD hc x) y)
    (ZeroSpace.isometry _ (Ψ.isZero_mapHermitianR hD' hc' y) z)
  have h₂ := sqPiMap_cell (N := Fin (n + 1))
    ((Φ.comp Ψ).hermitianRForget_comp_mapWaldhausenS hD hc) hsq (Φ.cellComp Ψ hD hc hD' hc')
    (Φ.cellCompS Ψ) (fun _ ↦ rfl) (c := x.1) (d := z.1)
    (((Ψ.mapHermitianR hD' hc').app (op ⦋0⦌)).toFunctor.map
      (ZeroSpace.isometry _ (Φ.isZero_mapHermitianR hD hc x) y) ≫
        ZeroSpace.isometry _ (Ψ.isZero_mapHermitianR hD' hc' y) z)
  exact (congrArg _ (ZeroSpace.hom_eq _ _ _)).trans (h₂.trans h₁.symm)

/-- **The map `GW_{n+1}(𝓔) → GW_{n+1}(𝓔')`** of an exact form functor, on `π_{n+1}` of the
Grothendieck–Witt spaces. -/
noncomputable def mapGWGroup (Φ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed)
    (x : 𝓔.ZeroSpace) (y : 𝓔'.ZeroSpace) (n : ℕ) :
    GWGroup 𝓔 x.1 (n + 1) →+ GWGroup 𝓔' y.1 (n + 1) :=
  MonoidHom.toAdditive ((gwPiEquiv 𝓔' y n).symm.toMonoidHom.comp
    ((Φ.mapSqPi hD hc x y n).comp (gwPiEquiv 𝓔 x n).toMonoidHom))

theorem mapGWGroup_eq_of_iso (Φ Ψ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (e : DualityData.Hom.Iso Φ.G Ψ.G) (x : 𝓔.ZeroSpace) (y : 𝓔'.ZeroSpace)
    (n : ℕ) : Φ.mapGWGroup hD hc x y n = Ψ.mapGWGroup hD hc x y n := by
  rw [mapGWGroup, mapGWGroup, mapSqPi_eq_of_iso Φ Ψ hD hc e]

theorem mapGWGroup_id (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) (x : 𝓔.ZeroSpace) (n : ℕ) :
    (FormFunctor.id 𝓔).mapGWGroup hD hc x x n = AddMonoidHom.id _ := by
  rw [mapGWGroup, mapSqPi_id]
  ext a
  exact (gwPiEquiv 𝓔 x n).symm_apply_apply a

theorem mapGWGroup_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (hD' : 𝓔'.IsDualClosed) (hc' : 𝓔'.ConfDualClosed) (x : 𝓔.ZeroSpace)
    (y : 𝓔'.ZeroSpace) (z : 𝓔''.ZeroSpace) (n : ℕ) :
    (Φ.comp Ψ).mapGWGroup hD hc x z n =
      (Ψ.mapGWGroup hD' hc' y z n).comp (Φ.mapGWGroup hD hc x y n) := by
  rw [mapGWGroup, mapSqPi_comp Φ Ψ hD hc hD' hc' x y z]
  ext a
  exact congrArg (fun b ↦ (gwPiEquiv 𝓔'' z n).symm (Ψ.mapSqPi hD' hc' y z n b))
    ((gwPiEquiv 𝓔' y n).apply_symm_apply _).symm

end FormFunctor

/-! ## Smallness -/

section Small

variable [EssentiallySmall.{w} C] (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative] [𝓔.w.RespectsIso]
  [𝓔.obj.IsClosedUnderIsomorphisms]

omit [HasBinaryBiproducts C] [𝓔.w.RespectsIso] [𝓔.obj.IsClosedUnderIsomorphisms] in
/-- The categories of flags are locally small. -/
theorem locallySmall_flagCat (P : Type) [Preorder P] : LocallySmall.{w} (flagCat 𝓔 P) where
  hom_small A B := small_of_injective (β := ∀ x, A.obj.obj.obj x ⟶ B.obj.obj.obj x)
    (f := fun f ↦ f.1.hom.app) fun _ _ h ↦ flagCat_hom_ext fun x ↦ congrFun h x

/-- **The groups `GW_{n+1}` of an essentially small form category are small.** -/
theorem small_GWGroup (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) (hi : 𝓔.ConfIsoClosed)
    (x : 𝓔.ZeroSpace) (n : ℕ) : Small.{w} (GWGroup 𝓔 x.1 (n + 1)) := by
  let e := equivSmallModel.{w} C
  have : (e.functor ⋙ e.inverse).Additive := Functor.additive_of_iso e.unitIso
  let Φ := FormFunctor.ofIso hi e.unitIso
  let iso := DualityData.Hom.ofIsoIso 𝓔.duality e.unitIso
  have hΦ := Φ.hermitianRForget_comp_mapWaldhausenS hD hc
  have hid := (FormFunctor.id 𝓔).hermitianRForget_comp_mapWaldhausenS hD hc
  have H₁ := sqHomotopy hid hΦ ((FormFunctor.id 𝓔).cellOfIso Φ hD hc iso)
    ((FormFunctor.id 𝓔).cellOfIsoS Φ iso) (fun _ ↦ rfl)
  have H₂ := sqHomotopy hid (show hermitianRForget 𝓔 ≫ 𝟙 _ = 𝟙 _ ≫ hermitianRForget 𝓔 from rfl)
    (FormFunctor.cellId hD hc) FormFunctor.cellIdS (fun _ ↦ rfl)
  have hR : Small.{w} (Set.range (simplicialRealizationMap (Φ.mapHermitianR hD hc)).hom) :=
    small_range_toTop _ (Φ.small_range_mapHermitianR hD hc e rfl)
  have hS (m : ℕ) : Small.{w} (Set.range ((Φ.mapWaldhausenS.app (op ⦋m⦌)).toFunctor.obj)) := by
    let T' := {B : Arr (Fin (m + 1)) ⥤ SmallModel.{w} C // IsFlag 𝓔 (B ⋙ e.inverse)}
    have h₁ : Small.{w} (Arr (Fin (m + 1)) ⥤ SmallModel.{w} C) := small_self _
    have h₂ : Small.{w} T' := small_subtype _ _
    let g : T' → flagCat 𝓔 (Fin (m + 1)) := fun B ↦ ⟨⟨B.1 ⋙ e.inverse, B.2⟩⟩
    have h₃ : Small.{w} (Set.range g) := small_range g
    suffices h : Set.range ((Φ.mapWaldhausenS.app (op ⦋m⦌)).toFunctor.obj) ⊆ Set.range g
      from @small_subset _ _ _ h h₃
    rintro _ ⟨A, rfl⟩
    exact ⟨⟨A.obj.obj ⋙ e.functor, Φ.isFlag_comp A.obj.property⟩, rfl⟩
  have hl (m : ℕ) : LocallySmall.{w} ((waldhausenS 𝓔).obj (op ⦋m⦌)) :=
    locallySmall_flagCat 𝓔 (Fin (m + 1))
  have hK : Small.{w} (Set.range (simplicialRealizationMap Φ.mapWaldhausenS).hom) :=
    small_range_toTop _ fun m ↦
      small_range_comp.{w} (J := Fin (m + 1)) (Φ.mapWaldhausenS.app (op ⦋m⦌)).toFunctor
  have hZ : Small.{w} (Set.range
      (Φ.mapWaldhausenS.app (op ⦋0⦌)).toFunctor.classifyingSpaceMap.hom) :=
    small_range_toTop _ fun m ↦
      small_range_comp.{w} (J := Fin (m + 1)) (Φ.mapWaldhausenS.app (op ⦋0⦌)).toFunctor
  have hT : Small.{w} (Set.range (sqMap (Φ.mapHermitianR hD hc) Φ.mapWaldhausenS hΦ)) :=
    small_range_hPullbackMap _ _ _ _ _
  have := small_homotopyGroup_of_homotopic.{w} (N := Fin (n + 1))
    (sqMap (Φ.mapHermitianR hD hc) Φ.mapWaldhausenS hΦ)
    (ContinuousMap.Homotopic.trans ⟨H₁.symm⟩ (sqMap_id (hermitianRForget 𝓔) rfl ▸ ⟨H₂⟩))
    (sqVertex _ x.1)
  exact small_of_injective (gwPiEquiv 𝓔 x n).injective

end Small

end FormCategory

/-! ## Schemes -/

section sPerf

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

/-- **`GW^{[j]}_{n+2}(X)`**: the homotopy group `π_{n+2}` of the Grothendieck–Witt space of `sPerf(X)` with
the duality `[-, 𝒪_X[j]]` (Schlichting, arXiv:1209.0848v3, §4.4 and §9.1). -/
def GWShifted (X : Scheme.{u}) (j : ℤ) (n : ℕ) : Type (u + 1) :=
  GWGroup (sPerf X j) (sPerfZero X j).1 (n + 2)

noncomputable instance (X : Scheme.{u}) (j : ℤ) (n : ℕ) : AddCommGroup (GWShifted X j n) :=
  inferInstanceAs (AddCommGroup (GWGroup _ _ (n + 2)))

variable {X Y Z : Scheme.{u}}

/-- **The pullback `GW^{[j]}_{n+2}(Y) ⟶ GW^{[j]}_{n+2}(X)`.** -/
noncomputable def GWShifted.map (f : X ⟶ Y) (j : ℤ) (n : ℕ) : GWShifted Y j n →+ GWShifted X j n :=
  (sPerfPullback f j).mapGWGroup (sPerf_isDualClosed Y j) (sPerf_confDualClosed Y j) _ _ (n + 1)

theorem GWShifted.map_id (X : Scheme.{u}) (j : ℤ) (n : ℕ) :
    GWShifted.map (𝟙 X) j n = AddMonoidHom.id _ :=
  (FormCategory.FormFunctor.mapGWGroup_eq_of_iso _ (FormCategory.FormFunctor.id _) _ _
    (((vectorBundleDualityPullbackIdIso X).shifted j).trans
      (DualityData.Hom.shiftedIdIso _ j)) _ _ (n + 1)).trans
    (FormCategory.FormFunctor.mapGWGroup_id _ _ _ (n + 1))

theorem GWShifted.map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℤ) (n : ℕ) :
    GWShifted.map (f ≫ g) j n = (GWShifted.map f j n).comp (GWShifted.map g j n) :=
  (FormCategory.FormFunctor.mapGWGroup_eq_of_iso _
    ((sPerfPullback g j).comp (sPerfPullback f j)) _ _
    (((vectorBundleDualityPullbackCompIso f g).shifted j).trans
      (DualityData.Hom.shiftedCompIso _ _ j)) _ _ (n + 1)).trans
    (FormCategory.FormFunctor.mapGWGroup_comp _ _ _ _ (sPerf_isDualClosed Y j)
      (sPerf_confDualClosed Y j) _ (sPerfZero Y j) _ (n + 1))

/-- **`X ↦ GW^{[j]}_{n+2}(X)`**, a presheaf of abelian groups on all schemes, one universe up. -/
noncomputable def gwShiftedPresheaf (j : ℤ) (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj X := AddCommGrpCat.of (GWShifted X.unop j n)
  map f := AddCommGrpCat.ofHom (GWShifted.map f.unop j n)
  map_id X := by
    ext x
    simp [GWShifted.map_id]
  map_comp f g := by
    ext x
    simp [GWShifted.map_comp]

instance small_GWShifted (X : Scheme.{u}) (j : ℤ) (n : ℕ) : Small.{u} (GWShifted X j n) :=
  FormCategory.small_GWGroup _ (sPerf_isDualClosed X j) (sPerf_confDualClosed X j)
    (sPerf_confIsoClosed X j) _ (n + 1)

instance (j : ℤ) (n : ℕ) (X : Scheme.{u}ᵒᵖ) : Small.{u} ((gwShiftedPresheaf j n).obj X) :=
  small_GWShifted X.unop j n

-- As in `SmoothNisnevich.lean`: needed for the category instance of `SmSite S`.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The sheaf `𝐆𝐖^{[j]}_{n+2}`**: the Nisnevich sheaf on the smooth `S`-schemes associated to
`X ↦ GW^{[j]}_{n+2}(X)`. -/
noncomputable def gwShiftedSheaf (S : Scheme.{u}) (j : ℤ) (n : ℕ) : AbSheafOn S :=
  (presheafToSheaf (smNisnevichTopology S) AddCommGrpCat.{u}).obj
    ((SmSite.toScheme S).op ⋙ shrinkPresheaf (gwShiftedPresheaf j n))

/-- **The sheaf `𝐆𝐖^j_n`**, for all integers `j`, `n`: the Nisnevich sheaf on the smooth `S`-schemes of

* `π_n` of the Grothendieck–Witt space of `sPerf` with the duality `[-, 𝒪[j]]`, for `n ≥ 2`
  (Schlichting, arXiv:1209.0848v3, §4.4 and §9.1);
* `π_2` of the next space of his spectrum, for `n = 1` (`GW1Shifted`; that this is `π_1` when `2` is
  invertible is the statement `GW1Comparison`, not proved here);
* the Grothendieck–Witt group `GW^{[j]}_0` of symmetric complexes, for `n = 0`;
* the Witt group `W^{[j-n]}`, for `n < 0`: a definition, see `gwSheafNonpos`. -/
noncomputable def gwSheaf (S : Scheme.{u}) (j n : ℤ) : AbSheafOn S :=
  if n ≤ 0 then gwSheafNonpos S j n
  else if n = 1 then gw1ShiftedSheaf S j
  else gwShiftedSheaf S j (n - 2).toNat

theorem gwSheaf_of_nonpos (S : Scheme.{u}) (j : ℤ) {n : ℤ} (hn : n ≤ 0) :
    gwSheaf S j n = gwSheafNonpos S j n := by
  simp [gwSheaf, hn]

theorem gwSheaf_one (S : Scheme.{u}) (j : ℤ) : gwSheaf S j 1 = gw1ShiftedSheaf S j := by
  simp [gwSheaf]

theorem gwSheaf_natCast_add_two (S : Scheme.{u}) (j : ℤ) (n : ℕ) :
    gwSheaf S j (n + 2) = gwShiftedSheaf S j n := by
  have h₁ : ¬ ((n : ℤ) + 2 ≤ 0) := by omega
  have h₂ : (n : ℤ) + 2 ≠ 1 := by omega
  simp [gwSheaf, h₁, h₂]

end sPerf

end AtlasOfSpheres
