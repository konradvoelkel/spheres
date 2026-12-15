import AtlasOfSpheres.BottForm

/-!
# Equalities of form functors

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`DualityData.Hom.eq_of_iso`: an isomorphism of morphisms of dualities whose components are
identities is an equality. With it, the maps that an exact form functor induces on the hermitian and
the Waldhausen construction are strictly functorial (`FormFunctor.mapHermitianR_comp`,
`FormFunctor.mapWaldhausenS_comp`).
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

namespace DualityData.Hom

variable {C : Type u} [Category.{v} C] [Preadditive C] {C' : Type u} [Category.{v} C']
  [Preadditive C'] {δ : DualityData C} {δ' : DualityData C'}

/-- An isomorphism of morphisms of dualities with identities as components is an equality. -/
theorem eq_of_iso {G H : Hom δ δ'} (e : Hom.Iso G H) (h₀ : ∀ X, G.F.obj X = H.F.obj X)
    (h : ∀ X, e.θ.hom.app X = eqToHom (h₀ X)) : G = H := by
  have hF : G.F = H.F := CategoryTheory.Functor.ext h₀ fun X Y f ↦ by
    have hn : G.F.map f ≫ e.θ.hom.app Y = e.θ.hom.app X ≫ H.F.map f := e.θ.hom.naturality f
    rw [← h X, ← Category.assoc, ← hn, h Y, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  obtain ⟨F, φ, hφ⟩ := G
  obtain ⟨F', φ', hφ'⟩ := H
  obtain ⟨θ, hθ⟩ := e
  dsimp at hF
  subst hF
  have : φ = φ' := by
    ext X
    have h₁ := hθ X.unop
    have h₂ : ∀ Y, θ.hom.app Y = 𝟙 _ := fun Y ↦ (h Y).trans (eqToHom_refl _ _)
    rw [h₂, h₂, op_id, δ'.D.map_id, Category.comp_id, Category.id_comp] at h₁
    exact h₁
  subst this
  rfl

/-- The same for complexes, degree by degree. -/
theorem eq_of_iso_complex {C C' : Type u} [Category.{v} C] [Preadditive C] [Category.{v} C']
    [Preadditive C'] {δ : DualityData (CochainComplex C ℤ)} {δ' : DualityData (CochainComplex C' ℤ)}
    {G H : Hom δ δ'} (e : Hom.Iso G H) (h₀ : ∀ E i, (G.F.obj E).X i = (H.F.obj E).X i)
    (h : ∀ E i, (e.θ.hom.app E).f i = eqToHom (h₀ E i)) : G = H :=
  eq_of_iso e (fun E ↦ HomologicalComplex.ext_of_iso (e.θ.app E) (h₀ E) (h E)) fun E ↦ by
    ext i
    rw [h, HomologicalComplex.eqToHom_f]

/-- `G` followed by the identity. -/
noncomputable def compIdIso (G : Hom δ δ') : Hom.Iso (G.comp (Hom.id δ')) G where
  θ := Iso.refl _
  compat X := by
    change (G.φX X).hom ≫ 𝟙 _ = 𝟙 _ ≫ (G.φX X).hom ≫ δ'.D.map (𝟙 _).op
    rw [op_id, δ'.D.map_id, Category.id_comp]

/-- The identity followed by `G`. -/
noncomputable def idCompIso (G : Hom δ δ') : Hom.Iso ((Hom.id δ).comp G) G where
  θ := Iso.refl _
  compat X := by
    change G.F.map (𝟙 _) ≫ (G.φX X).hom = 𝟙 _ ≫ (G.φX X).hom ≫ δ'.D.map (𝟙 _).op
    rw [op_id, δ'.D.map_id, Category.comp_id, CategoryTheory.Functor.map_id]

theorem comp_id (G : Hom δ δ') : G.comp (Hom.id δ') = G :=
  eq_of_iso (compIdIso G) (fun _ ↦ rfl) fun _ ↦ rfl

theorem id_comp (G : Hom δ δ') : (Hom.id δ).comp G = G :=
  eq_of_iso (idCompIso G) (fun _ ↦ rfl) fun _ ↦ rfl

end DualityData.Hom

namespace FormCategory

section SymmCat

variable {C : Type u} [Category.{v} C] [Preadditive C] {𝓕 : FormCategory C} [𝓕.w.IsMultiplicative]

theorem SymmCat.hom_heq {p q p' q' : 𝓕.SymmCat} (hp : p = p') (hq : q = q') (f : p ⟶ q)
    (g : p' ⟶ q') (h : HEq (Isometry.hom f) (Isometry.hom g)) : HEq f g := by
  subst hp hq
  exact heq_of_eq (SymmCat.hom_ext _ (eq_of_heq h))

theorem SymmCat.functor_ext {D : Type*} [Category D] (T T' : D ⥤ 𝓕.SymmCat)
    (h₀ : ∀ X, (T.obj X).1 = (T'.obj X).1)
    (h₁ : ∀ {X Y} (f : X ⟶ Y), HEq (Isometry.hom (T.map f)) (Isometry.hom (T'.map f))) : T = T' :=
  Functor.hext (fun X ↦ Subtype.ext (h₀ X)) fun _ _ f ↦
    SymmCat.hom_heq (Subtype.ext (h₀ _)) (Subtype.ext (h₀ _)) _ _ (h₁ f)

end SymmCat

namespace FormFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [HasBinaryBiproducts C']
  {C'' : Type u} [Category.{v} C''] [Preadditive C''] [HasBinaryBiproducts C'']
  {𝓔 : FormCategory C} {𝓔' : FormCategory C'} {𝓔'' : FormCategory C''}

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] in
theorem ext_G {Φ Ψ : FormFunctor 𝓔 𝓔'} (h : Φ.G = Ψ.G) : Φ = Ψ := by
  cases Φ; cases Ψ; cases h; rfl

variable [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative] [𝓔''.w.IsMultiplicative]
  [𝓔.w.RespectsIso] [𝓔'.w.RespectsIso] [𝓔''.w.RespectsIso]

omit [HasBinaryBiproducts C] [𝓔.w.RespectsIso] in
theorem mapWaldhausenS_id : (FormFunctor.id 𝓔).mapWaldhausenS = 𝟙 _ := rfl

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] [HasBinaryBiproducts C'']
  [𝓔.w.RespectsIso] [𝓔'.w.RespectsIso] [𝓔''.w.RespectsIso] in
theorem mapWaldhausenS_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') :
    (Φ.comp Ψ).mapWaldhausenS = Φ.mapWaldhausenS ≫ Ψ.mapWaldhausenS := rfl

theorem mapHermitianR_id (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) :
    (FormFunctor.id 𝓔).mapHermitianR hD hc = 𝟙 _ := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  refine congrArg Functor.toCatHom (a₁ := ((FormFunctor.id 𝓔).hermitianRFunctor n.unop.len).mapSymm
    (hermitianRForm_isDualClosed 𝓔 hD hc _)) (a₂ := 𝟭 _)
    (SymmCat.functor_ext (D := (hermitianRForm 𝓔 n.unop.len).SymmCat)
      (𝓕 := hermitianRForm 𝓔 n.unop.len) _ _ (fun p ↦ ?_) fun _ ↦ HEq.rfl)
  refine congrArg (Sigma.mk _) ?_
  ext x
  exact Category.comp_id _

omit [𝓔.w.RespectsIso] in
theorem mapHermitianR_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (hD' : 𝓔'.IsDualClosed) (hc' : 𝓔'.ConfDualClosed) :
    (Φ.comp Ψ).mapHermitianR hD hc = Φ.mapHermitianR hD hc ≫ Ψ.mapHermitianR hD' hc' := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  refine congrArg Functor.toCatHom (a₁ := ((Φ.comp Ψ).hermitianRFunctor n.unop.len).mapSymm
    (hermitianRForm_isDualClosed 𝓔 hD hc _))
    (a₂ := (Φ.hermitianRFunctor n.unop.len).mapSymm (hermitianRForm_isDualClosed 𝓔 hD hc _) ⋙
      (Ψ.hermitianRFunctor n.unop.len).mapSymm (hermitianRForm_isDualClosed 𝓔' hD' hc' _))
    (SymmCat.functor_ext (D := (hermitianRForm 𝓔 n.unop.len).SymmCat)
      (𝓕 := hermitianRForm 𝓔'' n.unop.len) _ _ (fun p ↦ ?_) fun _ ↦ HEq.rfl)
  refine congrArg (Sigma.mk _) ?_
  ext x
  change Ψ.G.F.map (Φ.G.F.map (p.1.2.app x)) ≫ Ψ.G.F.map (Φ.G.φX _).hom ≫ (Ψ.G.φX _).hom =
    Ψ.G.F.map (Φ.G.F.map (p.1.2.app x) ≫ (Φ.G.φX _).hom) ≫ (Ψ.G.φX _).hom
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Ψ.G.F.map_comp _ _).symm)

end FormFunctor
end FormCategory
end AtlasOfSpheres
