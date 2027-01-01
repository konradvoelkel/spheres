import AtlasOfSpheres.Theory.Motivic.MotivicGm
import AtlasOfSpheres.Theory.Motivic.MotivicLeftProper
import AtlasOfSpheres.Theory.Motivic.SuspensionCover

/-!
# Not every map is an A¹-equivalence

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A theorem that says that a map is an A¹-equivalence (`IsA1Equiv`) has a content only if some maps are
not. Here is the basic example: the multiplicative group is not contractible.

* `bijective_of_isA1Equiv`: an A¹-equivalence between local discrete spaces, that is sheaves of sets
  that are A¹-invariant, is bijective on the points over every scheme.
* `not_a1Contr_gm`: over a reduced base with some scheme that has an invertible function other than
  `1`, the presheaf of points of `𝔾ₘ` is not A¹-equivalent to the point.
* `not_a1Contr_gm_int`: this holds over `Spec ℤ`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpaceFtOn

/-- The map of a local discrete space to its fibrant replacement is an objectwise weak
equivalence. -/
lemma isWeakHomotopyEquivalence_toFibrantReplacement (X : MotSpaceFtOn S) [X.IsLocalDiscrete]
    (V : (SmFtSite S)ᵒᵖ) :
    SSet.IsWeakHomotopyEquivalence (X.toFibrantReplacement.app V).right := by
  have := SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_discreteRetraction X V)
  have : SSet.IsWeakHomotopyEquivalence
      ((X.toFibrantReplacement.app V).right ≫ ((discreteRetraction X).app V).right) := by
    have e : (X.toFibrantReplacement.app V).right ≫ ((discreteRetraction X).app V).right = 𝟙 _ :=
      congrArg (fun t ↦ (t.app V).right) (toFibrantReplacement_discreteRetraction X)
    rw [e]
    infer_instance
  exact .of_postcomp _ ((discreteRetraction X).app V).right

/-- *An A¹-equivalence of local discrete spaces is bijective on points.* -/
theorem bijective_of_isA1Equiv {X Y : MotSpaceFtOn S} [X.IsLocalDiscrete] [Y.IsLocalDiscrete]
    (f : X ⟶ Y) (hf : IsA1Equiv ((forget S).map f)) (V : (SmFtSite S)ᵒᵖ) :
    Function.Bijective ((f.app V).right.app (op ⦋0⦌)) := by
  have hX := isWeakHomotopyEquivalence_toFibrantReplacement X V
  have hY := isWeakHomotopyEquivalence_toFibrantReplacement Y V
  have hR : SSet.IsWeakHomotopyEquivalence ((fibrantReplacementMap f).app V).right := hf V
  have e : (X.toFibrantReplacement.app V).right ≫ ((fibrantReplacementMap f).app V).right =
      (f.app V).right ≫ (Y.toFibrantReplacement.app V).right :=
    congrArg (fun t ↦ (t.app V).right) (toFibrantReplacement_naturality f)
  have h : SSet.IsWeakHomotopyEquivalence
      ((f.app V).right ≫ (Y.toFibrantReplacement.app V).right) := by
    rw [← e]
    infer_instance
  have hfV : SSet.IsWeakHomotopyEquivalence (f.app V).right :=
    .of_postcomp _ (Y.toFibrantReplacement.app V).right
  have hb := SSet.IsWeakHomotopyEquivalence.bijective_mapπ₀ (f.app V).right
  have e' : SSet.mapπ₀ (f.app V).right ∘ SSet.π₀.mk =
      SSet.π₀.mk ∘ (f.app V).right.app (op ⦋0⦌) := rfl
  exact (Function.Bijective.of_comp_iff' (bijective_π₀_mk (Y.obj V).right) _).1
    (e' ▸ hb.comp (bijective_π₀_mk (X.obj V).right))

end MotSpaceFtOn

open MotSpaceFtOn

variable (S) in
/-- The presheaf of points of `𝔾ₘ`. -/
def gmP : Pts S := pointsFt (gmSm S)

variable (S) in
/-- The unit section of `𝔾ₘ`. -/
def gmPt : ptP S ⟶ gmP S where
  app V := TypeCat.ofHom fun _ ↦ ((MotSpaceFtOn.gm S).obj V).point (op ⦋0⦌)
  naturality _ _ f := typ_ext fun _ ↦
    (PointedSSet.app_point ((MotSpaceFtOn.gm S).map f) (op ⦋0⦌)).symm

/-- *The multiplicative group is not contractible*: over a reduced scheme, if some `V` has an
invertible function other than `1`. -/
theorem not_a1Contr_gm [AlgebraicGeometry.IsReduced S] (V : SmFtSite S) (x : Γ(V.scheme, ⊤)ˣ)
    (hx : x ≠ 1) : ¬ A1Contr (gmP S) := by
  intro h
  -- the constant endomorphism of `𝔾ₘ` factors through the point
  let c : MotSpaceFtOn.gm S ⟶ MotSpaceFtOn.gm S := 0
  have hs : IsA1Equiv (dis.map (gmPt S)) := by
    refine IsA1Equiv.of_postcomp h ?_
    rw [← Functor.map_comp, show gmPt S ≫ toPtP (gmP S) = 𝟙 _ from rfl]
    exact isA1Equiv_of_isIso _
  have hc : IsA1Equiv ((forget S).map c) := by
    have e : (forget S).map c = dis.map (toPtP (gmP S)) ≫ dis.map (gmPt S) := rfl
    rw [e]
    exact h.comp hs
  have hb := (bijective_of_isA1Equiv c hc (op V)).1
  let v := gmVertexIso S
  have h₁ := hb (a₁ := (v.equiv (op V)).symm x) (a₂ := (v.equiv (op V)).symm 1) rfl
  exact hx ((v.equiv (op V)).symm.injective h₁)

/-- *Over `Spec ℤ` the multiplicative group is not contractible*: `-1 ≠ 1`. -/
theorem not_a1Contr_gm_int : ¬ A1Contr (gmP (Spec (.of ℤ))) := by
  refine not_a1Contr_gm (SmFtSite.mk' (𝟙 (Spec (.of ℤ)))) (-1) fun h ↦ ?_
  have h' : (-1 : Γ(Spec (.of ℤ), ⊤)) = 1 := congrArg Units.val h
  have h₂ := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom h'
  rw [map_neg, map_one] at h₂
  exact absurd (show (-1 : ℤ) = 1 from h₂) (by decide)

end AtlasOfSpheres
