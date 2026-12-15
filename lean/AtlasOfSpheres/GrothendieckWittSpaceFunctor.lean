import AtlasOfSpheres.GrothendieckWittSpace

/-!
# Functoriality of the Grothendieck–Witt space along exact form functors

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `DualityData.Hom.funDual G`: a morphism of dualities `δ ⟶ δ'` induces one of the dualities on
  `Arr P ⥤ C` and `Arr P ⥤ C'`, by postcomposition.
* `FormCategory.ConfDualClosed`: the duality is exact; then the dual of a flag on `n̄` is a flag
  (`hermitianRForm_isDualClosed`).
* `FormFunctor.mapSymm`: `(w𝓔)_h ⥤ (w𝓔')_h`; `FormFunctor.hermitianRFunctor Φ n`: the exact form
  functor `R_n 𝓔 ⟶ R_n 𝓔'`; `mapWaldhausenS`, `mapHermitianR`: the maps of simplicial categories,
  which commute strictly with the map (4.1) (`hermitianRForget_comp_mapWaldhausenS`, by `rfl`).
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

namespace DualityData.Hom

variable {P : Type*} [Preorder P] (σ : P → P) (hσ : Antitone σ) (hσσ : ∀ p, σ (σ p) = p)
  {C : Type u} [Category.{v} C] [Preadditive C] {C' : Type u} [Category.{v} C'] [Preadditive C']
  {δ : DualityData C} {δ' : DualityData C'} (G : Hom δ δ')

/-- Postcomposition with an additive functor is additive. -/
instance postcomp_additive : ((Functor.whiskeringRight (Arr P) C C').obj G.F).Additive where
  map_add {A B f g} := by
    ext x
    exact G.F.map_add

/-- The comparison `F (A^*) ≅ (F A)^*` of the duals of functors. -/
def funDualComparison (A : Arr P ⥤ C) :
    (funDual σ hσ δ).obj (op A) ⋙ G.F ≅ (funDual σ hσ δ').obj (op (A ⋙ G.F)) :=
  NatIso.ofComponents (fun x ↦ G.φX (A.obj ((Arr.rev σ hσ).obj x).unop)) fun _ ↦
    G.φX_naturality _

/-- **A morphism of dualities induces one of the dualities of functors out of `Arr P`.** -/
def funDual : Hom (funDuality σ hσ hσσ δ) (funDuality σ hσ hσσ δ') where
  F := (Functor.whiskeringRight (Arr P) C C').obj G.F
  φ := NatIso.ofComponents (fun A ↦ funDualComparison σ hσ G A.unop) fun {A B} f ↦ by
    ext x
    exact G.φX_naturality (f.unop.app ((Arr.rev σ hσ).obj x).unop)
  compat A := by
    ext x
    let a := A.map (eqToHom (Arr.rev_rev σ hσ hσσ x))
    have h₁ : δ'.η.hom.app (G.F.obj (A.obj x)) ≫ dd δ' (G.F.map a) =
        G.F.map a ≫ δ'.η.hom.app _ := (δ'.η.hom.naturality (G.F.map a)).symm
    have h₂ : δ.η.hom.app (A.obj x) ≫ dd δ a = a ≫ δ.η.hom.app _ :=
      (δ.η.hom.naturality a).symm
    have h₃ := G.compat_φX (A.obj (Arr.rr σ hσ x))
    change (δ'.η.hom.app (G.F.obj (A.obj x)) ≫ dd δ' (G.F.map a)) ≫
        δ'.D.map (G.φX (A.obj (Arr.rr σ hσ x))).hom.op =
      G.F.map (δ.η.hom.app (A.obj x) ≫ dd δ a) ≫
        (G.φX (δ.D.obj (op (A.obj (Arr.rr σ hσ x))))).hom
    rw [h₁, h₂, G.F.map_comp, Category.assoc, Category.assoc, h₃]

end DualityData.Hom

/-! ## Dual-closed form categories, and the duals of flags -/

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] (𝓔 : FormCategory C)

/-- The conflations are closed under the duality (the duality is exact). -/
def ConfDualClosed : Prop :=
  ∀ S : ShortComplex C, 𝓔.conf S → 𝓔.conf (S.op.map 𝓔.duality.D)

/-- **The dual of a flag on `n̄` is a flag.** -/
theorem hermitianRForm_isDualClosed (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) (n : ℕ) :
    (hermitianRForm 𝓔 n).IsDualClosed := fun _ hA ↦
  { zero := fun p ↦ 𝓔.duality.D.map_isZero (hA.zero (Dbl.dual p)).op
    obj := fun _ ↦ hD _ (hA.obj _)
    conf := fun _ _ _ hpq hqr ↦ hc _ (hA.conf (Dbl.dual_antitone hqr) (Dbl.dual_antitone hpq)) }

/-! ## The functor of an exact form functor on symmetric spaces -/

variable {C' : Type u} [Category.{v} C'] [Preadditive C'] {𝓔} {𝓔' : FormCategory C'}
  [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative] [𝓔'.w.RespectsIso]

/-- An exact form functor maps `(w𝓔)_h` to `(w𝓔')_h`. -/
def FormFunctor.mapSymm [HasBinaryBiproducts C] [HasBinaryBiproducts C'] (Φ : FormFunctor 𝓔 𝓔')
    (hD : 𝓔.IsDualClosed) : 𝓔.SymmCat ⥤ 𝓔'.SymmCat where
  obj p := ⟨Φ.mapForm p.1, Φ.isSymmetricSpace_mapForm hD p⟩
  map {p q} f := ⟨Φ.G.F.map f.hom, Φ.w f.hom p.2.1 q.2.1 f.w, by
    change Φ.G.F.map f.hom ≫ (Φ.G.F.map q.1.2 ≫ (Φ.G.φX q.1.1).hom) ≫
        𝓔'.duality.D.map (Φ.G.F.map f.hom).op = Φ.G.F.map p.1.2 ≫ (Φ.G.φX p.1.1).hom
    rw [← f.isom, Φ.G.F.map_comp, Φ.G.F.map_comp]
    simp only [Category.assoc]
    rw [Φ.G.φX_naturality]⟩
  map_id p := SymmCat.hom_ext _ (Φ.G.F.map_id _)
  map_comp f g := SymmCat.hom_ext _ (Φ.G.F.map_comp _ _)

end FormCategory

/-! ## The simplicial maps of an exact form functor -/

instance {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] {P : Type*}
    [Preorder P] : HasBinaryBiproducts (Arr P ⥤ C) :=
  HasBinaryBiproducts.of_hasBinaryProducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [HasBinaryBiproducts C']
  {𝓔 : FormCategory C} {𝓔' : FormCategory C'}

instance [𝓔.w.RespectsIso] (n : ℕ) : (hermitianRForm 𝓔 n).w.RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e hf x ↦
    (𝓔.w.arrow_mk_iso_iff (((evaluation _ C).obj x).mapArrow.mapIso e)).1 (hf x)

namespace FormCategory.FormFunctor

variable (Φ : FormFunctor 𝓔 𝓔')

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] in
/-- An exact form functor keeps flags. -/
theorem isFlag_comp {P : Type*} [Preorder P] {A : Arr P ⥤ C} (hA : IsFlag 𝓔 A) :
    IsFlag 𝓔' (A ⋙ Φ.G.F) where
  zero p := Φ.G.F.map_isZero (hA.zero p)
  obj x := Φ.obj _ (hA.obj x)
  conf _ _ _ hpq hqr := Φ.conf _ (hA.conf hpq hqr) (hA.obj _) (hA.obj _) (hA.obj _)

/-- **The exact form functor `R_n 𝓔 ⟶ R_n 𝓔'`** of an exact form functor. -/
def hermitianRFunctor (n : ℕ) : FormFunctor (hermitianRForm 𝓔 n) (hermitianRForm 𝓔' n) where
  G := Φ.G.funDual Dbl.dual Dbl.dual_antitone Dbl.dual_dual
  obj _ hA := Φ.isFlag_comp hA
  w _ _ f hA hB hf x := Φ.w (f.app x) (hA.obj x) (hB.obj x) (hf x)
  conf _ hS h₁ h₂ h₃ x := Φ.conf _ (hS x) (h₁.obj x) (h₂.obj x) (h₃.obj x)

variable [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative]

/-- The map `wS• 𝓔 ⟶ wS• 𝓔'`. -/
def mapWaldhausenS : waldhausenS 𝓔 ⟶ waldhausenS 𝓔' where
  app n := Functor.toCatHom
    { obj := fun A ↦ ⟨⟨A.obj.obj ⋙ Φ.G.F, Φ.isFlag_comp A.obj.property⟩⟩
      map := fun {A B} f ↦ ⟨ObjectProperty.homMk (Functor.whiskerRight f.1.hom Φ.G.F),
        fun x ↦ Φ.w _ (A.obj.property.obj x) (B.obj.property.obj x) (f.2 x)⟩ }
  naturality _ _ _ := rfl

variable [𝓔'.w.RespectsIso] (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed)

/-- The map `(wR• 𝓔)_h ⟶ (wR• 𝓔')_h`. -/
def mapHermitianR : hermitianR 𝓔 ⟶ hermitianR 𝓔' where
  app n := ((Φ.hermitianRFunctor n.unop.len).mapSymm
    (hermitianRForm_isDualClosed 𝓔 hD hc _)).toCatHom
  naturality _ _ _ := rfl

/-- The maps commute strictly with (4.1). -/
theorem hermitianRForget_comp_mapWaldhausenS :
    hermitianRForget 𝓔 ≫ Φ.mapWaldhausenS = Φ.mapHermitianR hD hc ≫ hermitianRForget 𝓔' :=
  rfl

end FormCategory.FormFunctor

end AtlasOfSpheres
