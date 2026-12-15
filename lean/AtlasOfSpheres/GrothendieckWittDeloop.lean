import AtlasOfSpheres.GrothendieckWittSpaceFunctor
import AtlasOfSpheres.SimplicialCategoryPi
import AtlasOfSpheres.GrothendieckWittPresheaf

/-!
# The homotopy groups of `|(wR• 𝓔)_h|`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

`(wR• 𝓔)_h` for `𝓔` with the once shifted duality is the first space of Schlichting's
Grothendieck–Witt spectrum ((5.1), p. 49 of arXiv:1209.0848v3), and the Grothendieck–Witt space is
its loop space when `2` is invertible (Theorem 5.5 and Proposition 5.6, pp. 53–54). So its
`π_{n+1}` is `GW_n` for `n ≥ 1`, and abelian by construction, also for `n = 1`.

* `FormCategory.ZeroSpace 𝓔`: the symmetric spaces of `R₀ 𝓔` on a zero object; between two of them
  there is exactly one isometry, so the base point does not matter.
* `GWDeloop 𝓔 x n = π_{n+1} |(wR• 𝓔)_h|` at such a base point.
* `FormFunctor.mapDeloop`: the map of an exact form functor, with `mapDeloop_id`, `mapDeloop_comp` and
  `mapDeloop_eq_of_iso` (isomorphic form functors induce the same map).
* `small_GWDeloop`: the groups are small over an essentially small category.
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

/-! ## The zero spaces -/

section Zero

variable (𝓔 : FormCategory C)

/-- The symmetric spaces of `R₀ 𝓔` on a zero object. -/
def ZeroSpace : Type (max u v) :=
  {x : (hermitianRForm 𝓔 0).SymmetricSpace // IsZero x.1.1}

variable {𝓔} [𝓔.w.IsMultiplicative]

omit [HasBinaryBiproducts C] in
theorem ZeroSpace.hom_eq (y : 𝓔.ZeroSpace) {p : (hermitianRForm 𝓔 0).SymmCat}
    (f g : p ⟶ (y.1 : (hermitianRForm 𝓔 0).SymmCat)) : f = g :=
  SymmCat.hom_ext _ (y.2.eq_of_tgt _ _)

/-- **The isometry between two zero spaces.** -/
noncomputable def ZeroSpace.isometry [𝓔.w.RespectsIso] (p : (hermitianRForm 𝓔 0).SymmCat) (hp : IsZero p.1.1)
    (y : 𝓔.ZeroSpace) : p ⟶ (y.1 : (hermitianRForm 𝓔 0).SymmCat) :=
  ⟨(hp.iso y.2).hom, MorphismProperty.of_isIso _ _, hp.eq_of_src _ _⟩

end Zero

/-! ## The groups -/

section Groups

variable (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative]

/-- **`π_{n+1} |(wR• 𝓔)_h|`** at a zero space, written additively. With the once shifted duality this
is `GW_n` for `n ≥ 1` if `2` is invertible (Schlichting, arXiv:1209.0848v3, Theorem 5.5 and
Proposition 5.6); here it is a definition. -/
def GWDeloop (x : 𝓔.ZeroSpace) (n : ℕ) : Type (max u v) :=
  Additive (π_ (n + 1) (simplicialRealization (hermitianR 𝓔)) (gwVertex 𝓔 x.1))

noncomputable instance (x : 𝓔.ZeroSpace) (n : ℕ) : AddGroup (GWDeloop 𝓔 x n) :=
  inferInstanceAs (AddGroup (Additive (π_ (n + 1) _ _)))

noncomputable instance (x : 𝓔.ZeroSpace) (n : ℕ) : AddCommGroup (GWDeloop 𝓔 x (n + 1)) :=
  inferInstanceAs (AddCommGroup (Additive (π_ (n + 2) _ _)))

end Groups

namespace FormFunctor

variable {𝓔 : FormCategory C} {𝓔' : FormCategory C'} {𝓔'' : FormCategory C''}
  [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative] [𝓔''.w.IsMultiplicative]
  [𝓔.w.RespectsIso] [𝓔'.w.RespectsIso] [𝓔''.w.RespectsIso]

omit [𝓔.w.RespectsIso] in
/-- The image of a zero space lies on a zero object. -/
theorem isZero_mapHermitianR (Φ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed)
    (x : 𝓔.ZeroSpace) :
    IsZero (((Φ.mapHermitianR hD hc).app (op ⦋0⦌)).toFunctor.obj x.1).1.1 :=
  ((Functor.whiskeringRight (Arr (Dbl 0)) C C').obj Φ.G.F).map_isZero x.2

/-- **The map `π_{n+1} |(wR• 𝓔)_h| → π_{n+1} |(wR• 𝓔')_h|`** of an exact form functor. -/
noncomputable def mapDeloop (Φ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed)
    (x : 𝓔.ZeroSpace) (y : 𝓔'.ZeroSpace) (n : ℕ) : GWDeloop 𝓔 x n →+ GWDeloop 𝓔' y n :=
  MonoidHom.toAdditive (realizationPiMap (Φ.mapHermitianR hD hc)
    (ZeroSpace.isometry _ (Φ.isZero_mapHermitianR hD hc x) y))

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] [𝓔.w.IsMultiplicative]
  [𝓔'.w.IsMultiplicative] [𝓔.w.RespectsIso] [𝓔'.w.RespectsIso] in
/-- An isomorphism of form functors is an isometry on forms. -/
theorem isometry_of_iso (Φ Ψ : FormFunctor 𝓔 𝓔') (e : DualityData.Hom.Iso Φ.G Ψ.G) {X Y : C}
    (φ : X ⟶ 𝓔.duality.D.obj (op Y)) :
    e.θ.hom.app X ≫ (Ψ.G.F.map φ ≫ (Ψ.G.φX Y).hom) ≫ 𝓔'.duality.D.map (e.θ.hom.app Y).op =
      Φ.G.F.map φ ≫ (Φ.G.φX Y).hom := by
  rw [e.compat, ← Category.assoc, ← Category.assoc, ← e.θ.hom.naturality]
  simp only [Category.assoc]

/-- The cell of an isomorphism of form functors. -/
def cellOfIso (Φ Ψ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed)
    (e : DualityData.Hom.Iso Φ.G Ψ.G) :
    SimplicialCell (Φ.mapHermitianR hD hc) (Ψ.mapHermitianR hD hc) where
  app n :=
    { app := fun (p : (hermitianRForm 𝓔 n.unop.len).SymmCat) ↦
        ⟨Functor.whiskerLeft p.1.1 e.θ.hom,
          fun x ↦ MorphismProperty.of_isIso 𝓔'.w (e.θ.hom.app (p.1.1.obj x)), by
            ext x
            exact isometry_of_iso Φ Ψ e (p.1.2.app x)⟩
      naturality := fun p q f ↦ SymmCat.hom_ext _ (by
        ext x
        exact e.θ.hom.naturality _) }
  naturality _ := rfl

omit [𝓔.w.RespectsIso] in
/-- **Isomorphic exact form functors induce the same map.** -/
theorem mapDeloop_eq_of_iso (Φ Ψ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (e : DualityData.Hom.Iso Φ.G Ψ.G) (x : 𝓔.ZeroSpace) (y : 𝓔'.ZeroSpace)
    (n : ℕ) : Φ.mapDeloop hD hc x y n = Ψ.mapDeloop hD hc x y n := by
  have h := realizationPiMap_cell (N := Fin (n + 1)) (Φ.cellOfIso Ψ hD hc e) (c := x.1) (d := y.1)
    (ZeroSpace.isometry _ (Ψ.isZero_mapHermitianR hD hc x) y)
  exact congrArg MonoidHom.toAdditive ((congrArg _ (ZeroSpace.hom_eq _ _ _)).trans h)

omit [HasBinaryBiproducts C] [𝓔.w.IsMultiplicative] [𝓔.w.RespectsIso] in
theorem isometry_id {X Y : C} (φ : X ⟶ 𝓔.duality.D.obj (op Y)) :
    𝟙 X ≫ φ ≫ 𝓔.duality.D.map (𝟙 Y).op = φ ≫ 𝟙 _ := by
  simp

/-- The cell from the map of the identity to the identity. -/
def cellId (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) :
    SimplicialCell ((FormFunctor.id 𝓔).mapHermitianR hD hc) (𝟙 (hermitianR 𝓔)) where
  app n :=
    { app := fun (p : (hermitianRForm 𝓔 n.unop.len).SymmCat) ↦ ⟨𝟙 p.1.1, fun _ ↦ 𝓔.w.id_mem _, by
        ext x
        exact isometry_id (p.1.2.app x)⟩
      naturality := fun p q f ↦ SymmCat.hom_ext _ (by
        ext x
        exact (Category.comp_id _).trans (Category.id_comp _).symm) }
  naturality _ := rfl

theorem mapDeloop_id (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) (x : 𝓔.ZeroSpace) (n : ℕ) :
    (FormFunctor.id 𝓔).mapDeloop hD hc x x n = AddMonoidHom.id _ := by
  have h := realizationPiMap_cell (N := Fin (n + 1)) (cellId hD hc) (c := x.1) (d := x.1)
    (𝟙 (x.1 : (hermitianRForm 𝓔 0).SymmCat))
  exact congrArg MonoidHom.toAdditive ((congrArg _ (ZeroSpace.hom_eq _ _ _)).trans
    (h.trans (realizationPiMap_id _)))

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] [HasBinaryBiproducts C'']
  [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative] [𝓔''.w.IsMultiplicative]
  [𝓔.w.RespectsIso] [𝓔'.w.RespectsIso] [𝓔''.w.RespectsIso] in
theorem isometry_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') {X Y : C}
    (φ : X ⟶ 𝓔.duality.D.obj (op Y)) :
    𝟙 _ ≫ (Ψ.G.F.map (Φ.G.F.map φ ≫ (Φ.G.φX Y).hom) ≫ (Ψ.G.φX (Φ.G.F.obj Y)).hom) ≫
        𝓔''.duality.D.map (𝟙 (Ψ.G.F.obj (Φ.G.F.obj Y))).op =
      Ψ.G.F.map (Φ.G.F.map φ) ≫ Ψ.G.F.map (Φ.G.φX Y).hom ≫ (Ψ.G.φX (Φ.G.F.obj Y)).hom := by
  simp

/-- The cell from the map of a composite to the composite of the maps. -/
def cellComp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (hD' : 𝓔'.IsDualClosed) (hc' : 𝓔'.ConfDualClosed) :
    SimplicialCell ((Φ.comp Ψ).mapHermitianR hD hc)
      (Φ.mapHermitianR hD hc ≫ Ψ.mapHermitianR hD' hc') where
  app n :=
    { app := fun (p : (hermitianRForm 𝓔 n.unop.len).SymmCat) ↦ ⟨𝟙 ((p.1.1 ⋙ Φ.G.F) ⋙ Ψ.G.F), fun _ ↦ 𝓔''.w.id_mem _, by
        ext x
        exact isometry_comp Φ Ψ (p.1.2.app x)⟩
      naturality := fun p q f ↦ SymmCat.hom_ext _ (by
        ext x
        exact (Category.comp_id _).trans (Category.id_comp _).symm) }
  naturality _ := rfl

omit [𝓔.w.RespectsIso] in
theorem mapDeloop_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (hD' : 𝓔'.IsDualClosed) (hc' : 𝓔'.ConfDualClosed) (x : 𝓔.ZeroSpace)
    (y : 𝓔'.ZeroSpace) (z : 𝓔''.ZeroSpace) (n : ℕ) :
    (Φ.comp Ψ).mapDeloop hD hc x z n =
      (Ψ.mapDeloop hD' hc' y z n).comp (Φ.mapDeloop hD hc x y n) := by
  have h₁ := realizationPiMap_comp (N := Fin (n + 1)) (Φ.mapHermitianR hD hc)
    (Ψ.mapHermitianR hD' hc') (ZeroSpace.isometry _ (Φ.isZero_mapHermitianR hD hc x) y)
    (ZeroSpace.isometry _ (Ψ.isZero_mapHermitianR hD' hc' y) z)
  have h₂ := realizationPiMap_cell (N := Fin (n + 1)) (Φ.cellComp Ψ hD hc hD' hc') (c := x.1)
    (d := z.1) (((Ψ.mapHermitianR hD' hc').app (op ⦋0⦌)).toFunctor.map
      (ZeroSpace.isometry _ (Φ.isZero_mapHermitianR hD hc x) y) ≫
        ZeroSpace.isometry _ (Ψ.isZero_mapHermitianR hD' hc' y) z)
  exact congrArg MonoidHom.toAdditive ((congrArg _ (ZeroSpace.hom_eq _ _ _)).trans
    (h₂.trans h₁.symm))

end FormFunctor

/-! ## Smallness -/

/-- The conflations are closed under isomorphism. -/
def ConfIsoClosed (𝓔 : FormCategory C) : Prop :=
  ∀ S S' : ShortComplex C, (S ≅ S') → 𝓔.conf S → 𝓔.conf S'

end FormCategory

/-- A functor isomorphic to the identity, as a morphism of dualities. -/
def DualityData.Hom.ofIso {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C)
    {r : C ⥤ C} [r.Additive] (θ : 𝟭 C ≅ r) : DualityData.Hom δ δ where
  F := r
  φ := NatIso.ofComponents (fun X ↦ (θ.app (δ.D.obj X)).symm ≪≫
      δ.D.mapIso (θ.app X.unop).symm.op) fun {X Y} f ↦ by
    have h₁ : r.map (δ.D.map f) ≫ θ.inv.app (δ.D.obj Y) = θ.inv.app (δ.D.obj X) ≫ δ.D.map f :=
      θ.inv.naturality (δ.D.map f)
    have h₂ : r.map f.unop ≫ θ.inv.app X.unop = θ.inv.app Y.unop ≫ f.unop :=
      θ.inv.naturality f.unop
    change r.map (δ.D.map f) ≫ θ.inv.app (δ.D.obj Y) ≫ δ.D.map (θ.inv.app Y.unop).op =
      (θ.inv.app (δ.D.obj X) ≫ δ.D.map (θ.inv.app X.unop).op) ≫ δ.D.map (r.map f.unop).op
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc, ← δ.D.map_comp, ← δ.D.map_comp,
      ← op_comp, h₂]
    rfl
  compat X := by
    have h₁ : r.map (δ.η.hom.app X) ≫ θ.inv.app _ = θ.inv.app X ≫ δ.η.hom.app X :=
      θ.inv.naturality (δ.η.hom.app X)
    have h₂ : θ.inv.app X ≫ δ.η.hom.app X =
        δ.η.hom.app (r.obj X) ≫ δ.D.map (δ.D.map (θ.inv.app X).op).op :=
      δ.η.hom.naturality (θ.inv.app X)
    change δ.η.hom.app (r.obj X) ≫
        δ.D.map (θ.inv.app (δ.D.obj (op X)) ≫ δ.D.map (θ.inv.app X).op).op =
      r.map (δ.η.hom.app X) ≫ θ.inv.app _ ≫ δ.D.map (θ.inv.app (δ.D.obj (op X))).op
    rw [op_comp, δ.D.map_comp, ← Category.assoc, ← h₂, ← Category.assoc, h₁]

/-- The isomorphism from the identity. -/
def DualityData.Hom.ofIsoIso {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C)
    {r : C ⥤ C} [r.Additive] (θ : 𝟭 C ≅ r) :
    DualityData.Hom.Iso (DualityData.Hom.id δ) (DualityData.Hom.ofIso δ θ) where
  θ := θ
  compat X := by
    change 𝟙 _ = θ.hom.app (δ.D.obj (op X)) ≫ (θ.inv.app (δ.D.obj (op X)) ≫
      δ.D.map (θ.inv.app X).op) ≫ δ.D.map (θ.hom.app X).op
    rw [Category.assoc, ← δ.D.map_comp, ← op_comp, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
    exact (δ.D.map_id _).symm

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] {𝓔 : FormCategory C}

/-- **A functor isomorphic to the identity, as an exact form functor.** -/
def FormFunctor.ofIso [𝓔.w.RespectsIso] [𝓔.obj.IsClosedUnderIsomorphisms] (hi : 𝓔.ConfIsoClosed)
    {r : C ⥤ C} [r.Additive] (θ : 𝟭 C ≅ r) : FormFunctor 𝓔 𝓔 where
  G := DualityData.Hom.ofIso 𝓔.duality θ
  obj X hX := 𝓔.obj.prop_of_iso (θ.app X) hX
  w _ _ f _ _ hf := (𝓔.w.arrow_mk_iso_iff
    (Arrow.isoMk (θ.app _) (θ.app _) (θ.hom.naturality f).symm)).1 hf
  conf S hS _ _ _ := hi _ _ (ShortComplex.isoMk (θ.app _) (θ.app _) (θ.app _)
    (θ.hom.naturality S.f).symm (θ.hom.naturality S.g).symm) hS

end FormCategory

section Small

/-- The strings of `B` that come from `A` are small if the objects that come from `A` are. -/
theorem small_range_comp {J : Type} [SmallCategory J] {A B : Type*} [Category A] [Category B]
    [LocallySmall.{w} B] (F : A ⥤ B) [Small.{w} (Set.range F.obj)] :
    Small.{w} (Set.range fun s : J ⥤ A ↦ s ⋙ F) := by
  let T := Σ o : J → Set.range F.obj, ∀ i j : J, (i ⟶ j) → ((o i).1 ⟶ (o j).1)
  have : Small.{w} T := inferInstance
  let T' := {t : T // (∀ i, t.2 i i (𝟙 i) = 𝟙 _) ∧
    ∀ i j k (f : i ⟶ j) (g : j ⟶ k), t.2 i k (f ≫ g) = t.2 i j f ≫ t.2 j k g}
  let g : T' → (J ⥤ B) := fun t ↦
    { obj := fun i ↦ (t.1.1 i).1
      map := fun {i j} f ↦ t.1.2 i j f
      map_id := t.2.1
      map_comp := fun f g ↦ t.2.2 _ _ _ f g }
  suffices h : (Set.range fun s : J ⥤ A ↦ s ⋙ F) ⊆ Set.range g from small_subset h
  rintro _ ⟨s, rfl⟩
  exact ⟨⟨⟨fun i ↦ ⟨F.obj (s.obj i), _, rfl⟩, fun _ _ f ↦ F.map (s.map f)⟩,
    fun i ↦ (s ⋙ F).map_id i, fun _ _ _ f g ↦ (s ⋙ F).map_comp f g⟩, rfl⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

instance {P : Type} [Preorder P] : LocallySmall.{w} (Arr P ⥤ C) where
  hom_small A B := small_of_injective (β := ∀ x, A.obj x ⟶ B.obj x) (f := fun f ↦ f.app)
    fun _ _ h ↦ NatTrans.ext h

instance {D : Type*} [Category D] [Preadditive D] [LocallySmall.{w} D] (𝓕 : FormCategory D)
    [𝓕.w.IsMultiplicative] : LocallySmall.{w} 𝓕.SymmCat where
  hom_small p q := small_of_injective (β := p.1.1 ⟶ q.1.1) (f := fun f ↦ f.hom)
    fun _ _ h ↦ FormCategory.SymmCat.hom_ext _ h

namespace FormCategory

variable [HasBinaryBiproducts C] (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative] [𝓔.w.RespectsIso]
  [𝓔.obj.IsClosedUnderIsomorphisms]

omit [𝓔.obj.IsClosedUnderIsomorphisms] in
variable {𝓔} in
/-- The map of `(wR•)_h` of a form functor that factors through a small model has levelwise small
image. -/
theorem FormFunctor.small_range_mapHermitianR (Φ : FormFunctor 𝓔 𝓔) (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (e : C ≌ SmallModel.{w} C) (he : Φ.G.F = e.functor ⋙ e.inverse)
    (m : ℕ) : Small.{w} (Set.range ((diagNerveMap (Φ.mapHermitianR hD hc)).app (op ⦋m⦌))) := by
  have : Small.{w} (Set.range ((Φ.hermitianRFunctor m).mapSymm
      (hermitianRForm_isDualClosed 𝓔 hD hc m)).obj) := by
    let T := Σ B : Arr (Dbl m) ⥤ SmallModel.{w} C,
      (B ⋙ e.inverse ⟶ (hermitianRForm 𝓔 m).duality.D.obj (op (B ⋙ e.inverse)))
    let T' := {t : T // (hermitianRForm 𝓔 m).IsSymmetricSpace ⟨t.1 ⋙ e.inverse, t.2⟩}
    have h₁ : Small.{w} (Arr (Dbl m) ⥤ SmallModel.{w} C) := small_self _
    have h₂ : ∀ B : Arr (Dbl m) ⥤ SmallModel.{w} C, Small.{w}
        (B ⋙ e.inverse ⟶ (hermitianRForm 𝓔 m).duality.D.obj (op (B ⋙ e.inverse))) :=
      fun _ ↦ LocallySmall.hom_small _ _
    have h₃ : Small.{w} T := small_sigma _
    have h₄ : Small.{w} T' := small_subtype _ _
    let g : T' → (hermitianRForm 𝓔 m).SymmCat := fun t ↦ ⟨⟨t.1.1 ⋙ e.inverse, t.1.2⟩, t.2⟩
    have h₅ : Small.{w} (Set.range g) := small_range g
    suffices h : Set.range ((Φ.hermitianRFunctor m).mapSymm
        (hermitianRForm_isDualClosed 𝓔 hD hc m)).obj ⊆ Set.range g from small_subset h
    rintro _ ⟨p, rfl⟩
    have key : ∀ q : (hermitianRForm 𝓔 m).SymmCat,
        q.1.1 = (p.1.1 ⋙ e.functor) ⋙ e.inverse → q ∈ Set.range g := by
      rintro ⟨⟨A, φ⟩, hq⟩ h
      obtain rfl : A = (p.1.1 ⋙ e.functor) ⋙ e.inverse := h
      exact ⟨⟨⟨p.1.1 ⋙ e.functor, φ⟩, hq⟩, rfl⟩
    exact key _ (congrArg (p.1.1 ⋙ ·) he)
  exact small_range_comp.{w} (J := Fin (m + 1)) ((Φ.hermitianRFunctor m).mapSymm
      (hermitianRForm_isDualClosed 𝓔 hD hc m))

/-- **The groups `π_{n+1} |(wR• 𝓔)_h|` of an essentially small form category are small.** -/
theorem small_GWDeloop (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) (hi : 𝓔.ConfIsoClosed)
    (x : 𝓔.ZeroSpace) (n : ℕ) : Small.{w} (GWDeloop 𝓔 x n) := by
  let e := equivSmallModel.{w} C
  have : (e.functor ⋙ e.inverse).Additive := Functor.additive_of_iso e.unitIso
  let Φ := FormFunctor.ofIso hi e.unitIso
  have H₁ := (FormFunctor.cellOfIso (FormFunctor.id 𝓔) Φ hD hc
    (DualityData.Hom.ofIsoIso 𝓔.duality e.unitIso)).homotopy
  have H₂ := (FormFunctor.cellId hD hc).homotopy
  have H₃ : (simplicialRealizationMap (𝟙 (hermitianR 𝓔))).hom = ContinuousMap.id _ := by
    rw [simplicialRealizationMap_id]
    rfl
  exact small_homotopyGroup_toTop (N := Fin (n + 1)) _ (diagNerveMap (Φ.mapHermitianR hD hc))
    (ContinuousMap.Homotopic.trans ⟨H₁.symm⟩ (H₃ ▸ ⟨H₂⟩))
    (Φ.small_range_mapHermitianR hD hc e rfl) _

end FormCategory

end Small

end AtlasOfSpheres
