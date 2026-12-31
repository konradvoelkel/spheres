import AtlasOfSpheres.Theory.Motivic.MotivicLeftProper
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Countable unions of A¹-equivalences

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `isA1Equiv_ι_zero`. Let `F 0 ⟶ F 1 ⟶ ⋯` be simplicial presheaves whose transition maps
are monomorphisms and A¹-equivalences. Then `F 0` maps to the colimit by an A¹-equivalence.

The proof replaces the sequence by a sequence of motivically fibrant presheaves
`R (n + 1) = R (R n ∪_{F n} F (n + 1))`. Its transition maps are objectwise anodyne, and the map of
colimits has the left lifting property against the maps that have the right one against `J`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet

noncomputable section

namespace AtlasOfSpheres.SPsh

variable {S : Scheme.{u}}

/-- An A¹-equivalence of motivically fibrant presheaves is an objectwise equivalence. -/
lemma objectwise_of_isA1Equiv {Z W : SPsh S} {w : Z ⟶ W} (h : IsA1Equiv w) (hZ : IsMotivicFibrant Z)
    (hW : IsMotivicFibrant W) (V : (SmFtSite S)ᵒᵖ) : IsWeakHomotopyEquivalence (w.app V) := by
  have h₁ := isWeakHomotopyEquivalence_toFibrantReplacement hZ V
  have h₂ := isWeakHomotopyEquivalence_toFibrantReplacement hW V
  have h₃ : IsWeakHomotopyEquivalence (((fibrantReplacement S).map w).app V) := h V
  have e : w.app V ≫ ((toFibrantReplacement S).app W).app V =
      ((toFibrantReplacement S).app Z).app V ≫ ((fibrantReplacement S).map w).app V := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    exact congrArg (fun t ↦ t.app V) ((toFibrantReplacement S).naturality w)
  have : IsWeakHomotopyEquivalence (w.app V ≫ ((toFibrantReplacement S).app W).app V) := by
    rw [e]
    infer_instance
  exact .of_postcomp (w.app V) (((toFibrantReplacement S).app W).app V)

namespace Sequence

variable (F : ℕ → SPsh S) (f : ∀ n, F n ⟶ F (n + 1))

/-- A stage of the fibrant sequence. -/
structure Stage (n : ℕ) where
  /-- The fibrant presheaf. -/
  R : SPsh S
  /-- The map from the given sequence. -/
  r : F n ⟶ R
  fibrant : IsMotivicFibrant R
  llp : (motivicJ S).rlp.llp r

variable {F}

/-- `R n ∪_{F n} F (n + 1)`. -/
abbrev Stage.glue {n : ℕ} (s : Stage F n) : SPsh S := pushout (f n) s.r

/-- The map of `R n ∪_{F n} F (n + 1)` to its fibrant replacement. -/
def Stage.corner {n : ℕ} (s : Stage F n) : s.glue f ⟶ (fibrantReplacement S).obj (s.glue f) :=
  (toFibrantReplacement S).app (s.glue f)

lemma Stage.corner_llp {n : ℕ} (s : Stage F n) : (motivicJ S).rlp.llp (s.corner f) :=
  toFibrantReplacement_mem _

/-- The next stage. -/
def Stage.next {n : ℕ} (s : Stage F n) : Stage F (n + 1) where
  R := (fibrantReplacement S).obj (s.glue f)
  r := pushout.inl (f n) s.r ≫ s.corner f
  fibrant := isMotivicFibrant_fibrantReplacement _
  llp := MorphismProperty.comp_mem _ _ _
    (MorphismProperty.of_isPushout (IsPushout.of_hasPushout (f n) s.r) s.llp) (s.corner_llp f)

/-- The transition map. -/
def Stage.map {n : ℕ} (s : Stage F n) : s.R ⟶ (s.next f).R :=
  pushout.inr (f n) s.r ≫ s.corner f

lemma Stage.w {n : ℕ} (s : Stage F n) : f n ≫ (s.next f).r = s.r ≫ s.map f :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.corner f)
    (pushout.condition (f := f n) (g := s.r))).trans (Category.assoc _ _ _))

/-- Lifting on the next stage. -/
lemma Stage.exists_lift {n : ℕ} (s : Stage F n) {E B : SPsh S} {p : E ⟶ B}
    (hp : (motivicJ S).rlp p) (x : F (n + 1) ⟶ E) (l : s.R ⟶ E) (y : (s.next f).R ⟶ B)
    (h : f n ≫ x = s.r ≫ l) (hx : x ≫ p = (s.next f).r ≫ y) (hl : l ≫ p = s.map f ≫ y) :
    ∃ l' : (s.next f).R ⟶ E, (s.next f).r ≫ l' = x ∧ l' ≫ p = y ∧ s.map f ≫ l' = l := by
  have : HasLiftingProperty (s.corner f) p := s.corner_llp f p hp
  let y' : (fibrantReplacement S).obj (s.glue f) ⟶ B := y
  have sq : CommSq (pushout.desc x l h) (s.corner f) p y' := ⟨by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, hx]
      exact Category.assoc _ _ _
    · rw [pushout.inr_desc_assoc, hl]
      exact Category.assoc _ _ _⟩
  refine ⟨sq.lift, ?_, sq.fac_right, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (pushout.inl (f n) s.r ≫ ·) sq.fac_left).trans
      (pushout.inl_desc _ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (pushout.inr (f n) s.r ≫ ·) sq.fac_left).trans
      (pushout.inr_desc _ _ _))

lemma Stage.mono_map_app {n : ℕ} (s : Stage F n) (V : (SmFtSite S)ᵒᵖ) (h : Mono ((f n).app V)) :
    Mono ((s.map f).app V) := by
  have i₁ : Mono (((evaluation _ _).obj V).map (f n)) := h
  have i₂ : Mono ((pushout.inr (f n) s.r).app V) :=
    Adhesive.mono_of_isPushout_of_mono_left
      ((IsPushout.of_hasPushout (f n) s.r).map ((evaluation _ _).obj V))
  have i₃ : Mono ((s.corner f).app V) := mono_app_of_llp (s.corner_llp f) V
  exact mono_comp ((pushout.inr (f n) s.r).app V) ((s.corner f).app V)

/-- The stages. -/
def stage (n : ℕ) : Stage F n :=
  Nat.rec ⟨(fibrantReplacement S).obj (F 0), (toFibrantReplacement S).app (F 0),
    isMotivicFibrant_fibrantReplacement _, toFibrantReplacement_mem _⟩ (fun _ s ↦ s.next f) n

variable {f}

lemma anodyne_map (hm : ∀ n V, Mono ((f n).app V)) (ha : ∀ n, IsA1Equiv (f n)) (n : ℕ)
    (V : (SmFtSite S)ᵒᵖ) : anodyneExtensions (((stage f n).map f).app V) := by
  let s := stage f n
  have h₁ : IsA1Equiv (s.map f) := by
    refine (isA1Equiv_of_llp s.llp).of_precomp ?_
    rw [← s.w f]
    exact (ha n).comp (isA1Equiv_of_llp (s.next f).llp)
  have h₂ : Mono ((s.map f).app V) := s.mono_map_app f V (hm n V)
  have h₃ : KanComplex ((s.next f).R.obj V) := (s.next f).fibrant.kanComplex V.unop
  exact (anodyneExtensions_iff_isWeakHomotopyEquivalence _).2
    (objectwise_of_isA1Equiv h₁ s.fibrant (s.next f).fibrant V)

variable (f)

/-- The fibrant sequence. -/
def fibSeq : ℕ ⥤ SPsh S := Functor.ofSequence fun n ↦ (stage f n).map f

lemma fibSeq_map (n : ℕ) :
    (fibSeq f).map (homOfLE (Nat.le_add_right n 1)) = (stage f n).map f :=
  Functor.ofSequence_map_homOfLE_succ (fun n ↦ (stage f n).map f) n

/-- The map of sequences. -/
def toFibSeq : Functor.ofSequence f ⟶ fibSeq f :=
  NatTrans.ofSequence (fun n ↦ (stage f n).r) fun n ↦ by
    rw [fibSeq_map, Functor.ofSequence_map_homOfLE_succ]
    exact (stage f n).w f

/-- The map of colimits has the left lifting property. -/
lemma llp_colimMap {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c)
    {d : Cocone (fibSeq f)} (hd : IsColimit d) :
    (motivicJ S).rlp.llp (hc.map d (toFibSeq f)) := by
  intro E B p hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- the lifts on the stages
  let L (n : ℕ) := {l : (stage f n).R ⟶ E // (stage f n).r ≫ l = c.ι.app n ≫ a ∧
    l ≫ p = d.ι.app n ≫ b}
  have cw (n : ℕ) : f n ≫ c.ι.app (n + 1) = c.ι.app n := by
    have := c.w (homOfLE (Nat.le_add_right n 1))
    rwa [Functor.ofSequence_map_homOfLE_succ] at this
  have dw (n : ℕ) : (stage f n).map f ≫ d.ι.app (n + 1) = d.ι.app n := by
    have := d.w (homOfLE (Nat.le_add_right n 1))
    rwa [fibSeq_map] at this
  have rz (n : ℕ) : (stage f n).r ≫ d.ι.app n = c.ι.app n ≫ hc.map d (toFibSeq f) :=
    (hc.ι_map d (toFibSeq f) n).symm
  have step (n : ℕ) (l : L n) : ∃ l' : L (n + 1), (stage f n).map f ≫ l'.1 = l.1 := by
    obtain ⟨l', h₁, h₂, h₃⟩ := (stage f n).exists_lift f hp (c.ι.app (n + 1) ≫ a) l.1
      (d.ι.app (n + 1) ≫ b) (by rw [← Category.assoc, cw, l.2.1]) (by
        rw [Category.assoc, sq.w, ← Category.assoc, ← rz (n + 1)]
        exact Category.assoc _ _ _) (by
        rw [l.2.2, ← dw n]
        exact Category.assoc _ _ _)
    exact ⟨⟨l', h₁, h₂⟩, h₃⟩
  have start : Nonempty (L 0) := by
    have := (stage f 0).llp p hp
    have sq₀ : CommSq (c.ι.app 0 ≫ a) (stage f 0).r p (d.ι.app 0 ≫ b) := ⟨by
      rw [Category.assoc, sq.w, ← Category.assoc, ← rz 0]
      exact Category.assoc _ _ _⟩
    exact ⟨⟨sq₀.lift, sq₀.fac_left, sq₀.fac_right⟩⟩
  choose nxt hn using step
  let l (n : ℕ) : L n := Nat.rec start.some (fun n l ↦ nxt n l) n
  have hl (n : ℕ) : (stage f n).map f ≫ (l (n + 1)).1 = (l n).1 := hn n (l n)
  let e : Cocone (fibSeq f) := ⟨E, NatTrans.ofSequence (fun n ↦ (l n).1) fun n ↦ by
    rw [fibSeq_map]
    exact (hl n).trans (Category.comp_id _).symm⟩
  refine ⟨⟨hd.desc e, ?_, ?_⟩⟩
  · refine hc.hom_ext fun n ↦ ?_
    rw [hc.ι_map_assoc, hd.fac]
    exact (l n).2.1
  · refine hd.hom_ext fun n ↦ ?_
    rw [hd.fac_assoc]
    exact (l n).2.2

end Sequence

open Sequence in
/-- *A countable union of monomorphic A¹-equivalences*: the first term maps to the colimit by an
A¹-equivalence. -/
theorem isA1Equiv_ι_zero {F : ℕ → SPsh S} (f : ∀ n, F n ⟶ F (n + 1))
    (hm : ∀ n V, Mono ((f n).app V)) (ha : ∀ n, IsA1Equiv (f n))
    {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c) : IsA1Equiv (c.ι.app 0) := by
  let d := colimit.cocone (fibSeq f)
  have hd : IsColimit d := colimit.isColimit _
  have h₁ : IsA1Equiv (hc.map d (toFibSeq f)) := isA1Equiv_of_llp (llp_colimMap f hc hd)
  have h₂ : IsA1Equiv (d.ι.app 0) := by
    refine isA1Equiv_of_objectwise _ fun V ↦ ?_
    have h : anodyneExtensions ((d.ι.app 0).app V) := by
      refine anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _ ⟨?_⟩
      exact
        { F := fibSeq f ⋙ (evaluation _ _).obj V
          isoBot := Iso.refl _
          incl := (((evaluation _ _).obj V).mapCocone d).ι
          isColimit := isColimitOfPreserves ((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V) hd
          fac := Category.id_comp _
          map_mem := fun n _ ↦ by
            have e : (fibSeq f).map (homOfLE (Order.le_succ n)) = (stage f n).map f :=
              fibSeq_map f n
            change anodyneExtensions (((fibSeq f).map (homOfLE (Order.le_succ n))).app V)
            rw [e]
            exact anodyne_map hm ha n V }
    exact h.isWeakHomotopyEquivalence
  refine h₁.of_postcomp ?_
  rw [hc.ι_map]
  exact (isA1Equiv_of_llp (stage f 0).llp).comp h₂

end AtlasOfSpheres.SPsh

end
