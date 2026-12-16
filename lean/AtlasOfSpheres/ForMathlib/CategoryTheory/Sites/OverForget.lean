/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.CommaSites

/-!
# The forgetful functor `P.Over ⊤ S ⥤ Over S` is continuous

Let `K` be a precoverage on `C` whose members satisfy a morphism property `P` that is stable under
composition and base change. Then the forgetful functor `P.Over ⊤ S ⥤ Over S` is continuous for the
topologies that `K` induces: sheaves on `Over S` restrict to sheaves on `P.Over ⊤ S`.

Mathlib's `MorphismProperty.isContinuous_comap_forget` needs `P.HasOfPostcompProperty P`, which
makes `P.Over ⊤ S` have all pullbacks. This holds for étale morphisms of schemes, but not for smooth
ones. Here only the pullbacks along the members of the coverings are used, and these exist
in `P.Over ⊤ S`.

## Main results

* `CategoryTheory.MorphismProperty.Over.exists_isPullback`: a cospan in `P.Over ⊤ S` with one leg in
  `P` has a pullback, which is the pullback in `C`.
* `CategoryTheory.MorphismProperty.isContinuous_comap_forget_of_le`: the continuity.
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty

open Limits Opposite

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C} {S : C}

section Pullback

variable [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]

/-- A cospan in `P.Over ⊤ S` with one leg in `P` has a pullback, which is the pullback in `C`. -/
theorem Over.exists_isPullback {A B X : P.Over ⊤ S} (f : A ⟶ X) (g : B ⟶ X)
    [HasPullback f.left g.left] (hf : P f.left) :
    ∃ (Q : P.Over ⊤ S) (p : Q ⟶ A) (q : Q ⟶ B), IsPullback p q f g ∧
      IsPullback p.left q.left f.left g.left := by
  let Q : P.Over ⊤ S := Over.mk ⊤ (pullback.snd f.left g.left ≫ B.hom)
    (P.comp_mem _ _ (P.pullback_snd _ _ hf) B.prop)
  have w : pullback.fst f.left g.left ≫ A.hom = pullback.snd f.left g.left ≫ B.hom := by
    rw [← Over.w f, ← Over.w g, pullback.condition_assoc]
  let fst : Q ⟶ A := Over.homMk (pullback.fst f.left g.left) w
  let snd : Q ⟶ B := Over.homMk (pullback.snd f.left g.left)
  exact ⟨Q, fst, snd, IsPullback.of_map (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)
      (by ext; exact pullback.condition) (IsPullback.of_hasPullback f.left g.left),
      IsPullback.of_hasPullback f.left g.left⟩

/-- A pullback square in `P.Over ⊤ S` along a morphism in `P` is a pullback square in `C`. -/
theorem Over.isPullback_left {Q A B X : P.Over ⊤ S} {p : Q ⟶ A} {q : Q ⟶ B} {f : A ⟶ X}
    {g : B ⟶ X} [HasPullback f.left g.left] (hf : P f.left) (h : IsPullback p q f g) :
    IsPullback p.left q.left f.left g.left := by
  obtain ⟨Q', p', q', h', h''⟩ := Over.exists_isPullback f g hf
  let F := Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S
  exact IsPullback.of_iso h'' (F.mapIso (h'.isoIsPullback _ _ h)) (Iso.refl _) (Iso.refl _)
    (Iso.refl _)
    ((Category.comp_id _).trans (congrArg F.map (h'.isoIsPullback_hom_fst _ _ h)).symm)
    ((Category.comp_id _).trans (congrArg F.map (h'.isoIsPullback_hom_snd _ _ h)).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end Pullback

variable (K : Precoverage C) [K.IsStableUnderBaseChange] [K.HasPullbacks]
  [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]

/-- **The forgetful functor `P.Over ⊤ S ⥤ Over S` is continuous** for the topologies that a
precoverage `K` with members in `P` induces. -/
theorem isContinuous_comap_forget_of_le (H : K ≤ P.precoverage) :
    (Over.forget P ⊤ S).IsContinuous
      (K.comap (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
      (K.toGrothendieck.over S) where
  op_comp_isSheaf_of_types G := by
    let L := Over.forget P ⊤ S
    let K' := K.comap (L ⋙ CategoryTheory.Over.forget S)
    have hP : ∀ {X : P.Over ⊤ S} {R : Presieve X}, R ∈ K' X → ∀ {Y} (f : Y ⟶ X), R f →
        P f.left := fun {X R} hR Y f hf ↦ H _ hR (Presieve.map_map hf)
    have hpb : ∀ {X : P.Over ⊤ S} {R : Presieve X}, R ∈ K' X → ∀ {Y Z} (f : Y ⟶ X) (g : Z ⟶ X),
        R f → HasPullback f.left g.left := fun {X R} hR Y Z f g hf ↦
      (Precoverage.hasPullbacks_of_mem g.left hR).hasPullback (Presieve.map_map hf)
    have h1 : K'.HasPullbacks := ⟨fun {X Y R} f hR ↦ ⟨fun {Z} g hg ↦ by
      have := hpb hR g f hg
      obtain ⟨_, _, _, h, _⟩ := Over.exists_isPullback g f (hP hR g hg)
      exact h.hasPullback⟩⟩
    have h2 : K'.IsStableUnderBaseChange := ⟨fun {ι X U} f hR Y g Q p₁ p₂ h ↦ by
      have hR' : Presieve.map _ _ ∈ K _ := hR
      rw [Presieve.map_ofArrows] at hR'
      change Presieve.map _ _ ∈ K _
      rw [Presieve.map_ofArrows]
      refine Precoverage.mem_coverings_of_isPullback _ hR' g.left _ (fun i ↦ (p₂ i).left) fun i ↦ ?_
      have := hpb hR (f i) g ⟨i⟩
      exact (Over.isPullback_left (hP hR (f i) ⟨i⟩) (h i).flip).flip⟩
    rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
    intro X R hR
    obtain ⟨ι, U, f, rfl⟩ := R.exists_eq_ofArrows
    have hG : (Presieve.ofArrows _ fun i ↦ L.map (f i)).IsSheafFor G.obj := by
      refine ((isSheaf_iff_isSheaf_of_type _ _).1 G.property).isSheafFor _ ?_
      rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
      refine Precoverage.generate_mem_toGrothendieck
        (R := Presieve.ofArrows (fun i ↦ L.obj (U i)) fun i ↦ L.map (f i)) ?_
      have hR' : Presieve.map _ _ ∈ K _ := hR
      change Presieve.map _ _ ∈ K _
      rw [Presieve.map_ofArrows] at hR' ⊢
      exact hR'
    rw [Presieve.isSheafFor_arrows_iff] at hG ⊢
    intro x hx
    refine hG x fun i j Z gi gj w ↦ ?_
    have := hpb hR (f i) (f j) ⟨i⟩
    obtain ⟨Q, p, q, h, h'⟩ := Over.exists_isPullback (f i) (f j) (hP hR (f i) ⟨i⟩)
    let l : Z ⟶ L.obj Q := CategoryTheory.Over.homMk
      (h'.lift gi.left gj.left (congrArg CommaMorphism.left w)) (by
        change _ ≫ Q.hom = _
        rw [← Over.w p]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (U i).hom) (h'.lift_fst _ _ _)).trans (CategoryTheory.Over.w gi)))
    have e1 : gi = l ≫ L.map p := by ext; exact (h'.lift_fst _ _ _).symm
    have e2 : gj = l ≫ L.map q := by ext; exact (h'.lift_snd _ _ _).symm
    have := congrArg (G.obj.map l.op) (hx i j Q p q h.w)
    rw [e1, e2, op_comp, op_comp, G.obj.map_comp, G.obj.map_comp]
    exact this

end CategoryTheory.MorphismProperty
