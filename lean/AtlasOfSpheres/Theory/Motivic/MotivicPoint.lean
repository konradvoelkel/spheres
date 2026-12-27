import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet

/-!
# A first value: the homotopy sheaves of the point are trivial

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A check of the definitions of `MotivicHomotopy.lean` on the one space whose homotopy sheaves need
no computation. The fibrant replacement `R pt` of the point is not the point (it is built by the
small object argument), so there is something to prove.

* `MotSpaceFtOn.piGrp_fibrantReplacement_point_eq_one`: `π_{n+1}(R pt(V))` is trivial. The
  identity of `R pt` and the constant map `R pt ⟶ pt ⟶ R pt` agree on `pt`, so they induce the
  same map on homotopy groups (`MotivicLiftUnique.lean`), and the second factors through
  `π_{n+1}(Δ[0])`.
* `motivicPiPresheaf_point_eq_one`: the presheaf of groups behind `π_{n+1+w, w}(pt)` is trivial
  (kernels of trivial groups), and `subsingleton_motivicPiSetPresheaf_point` for the presheaf of
  sets behind the set level, in the same degrees.
* `isZero_motivicPiAb_point`: the sheaf of abelian groups `π_{n+1+w, w}(pt)` is zero.

Not proved: the degrees `a = b` (the connected components of `Ω_{𝔾ₘ}^w R pt`; for `w = 0` that two
homotopic maps agree on `π₀`, for `w ≥ 1` the end of the long exact sequence of the homotopy
fibre), and that the sheaves of groups and of sets of the point are trivial as sheaves (only the
presheaves, and the abelian sheaf).
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}


namespace MotSpaceFtOn

variable (S) in
/-- The point: the constant pointed space `Δ[0]`. -/
def point : MotSpaceFtOn S := (Functor.const _).obj (Under.mk (𝟙 (Δ[0] : SSet.{u})))

/-- The map to the point. -/
def toPoint (Z : MotSpaceFtOn S) : Z ⟶ point S where
  app V := Under.homMk (SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  naturality V W f := by
    ext : 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

lemma hom_point_ext {Z : MotSpaceFtOn S} (f g : Z ⟶ point S) : f = g := by
  ext V : 3
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable (S) in
/-- The point is a zero object. -/
lemma isZero_point : IsZero (point S) :=
  (IsZero.iff_id_eq_zero _).2 (hom_point_ext _ _)

/-- The homotopy sets of `Δ[0]` are points. -/
lemma pi_stdSimplex_zero_eq_one {n : ℕ} {x : (Δ[0] : SSet.{u}) _⦋0⦌} (a : π n Δ[0] x) : a = 1 := by
  induction a with | mk p
  exact congrArg π.mk (SSet.RelativeMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- *The homotopy groups of the fibrant replacement of the point are trivial*: the identity of
`R pt` and the constant map `R pt ⟶ pt ⟶ R pt` agree on the point, so on homotopy groups. -/
theorem piGrp_fibrantReplacement_point_eq_one (n : ℕ) (V : (SmFtSite S)ᵒᵖ)
    (a : (piGrp (point S).fibrantReplacement n).obj V) : a = 1 := by
  have h : (point S).toFibrantReplacement ≫ 𝟙 _ = (point S).toFibrantReplacement ≫
      (toPoint (point S).fibrantReplacement ≫ (point S).toFibrantReplacement) := by
    rw [Category.comp_id, ← Category.assoc, hom_point_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  have e := congrArg (fun φ ↦ (φ.app V).hom a)
    (piGrpMap_eq_of_toFibrantReplacement_comp_eq (𝟙 _) _ h n)
  have e₁ : ((piGrpMap (𝟙 (point S).fibrantReplacement) n).app V).hom a = a :=
    congrArg (fun φ ↦ (φ.app V).hom a) (piGrpMap_id _ n)
  have e₂ : ((piGrpMap (toPoint (point S).fibrantReplacement ≫
      (point S).toFibrantReplacement) n).app V).hom a = 1 :=
    (π.map_map ((toPoint (point S).fibrantReplacement).app V).right
      (PointedSSet.app_point ((toPoint (point S).fibrantReplacement).app V) _)
      (((point S).toFibrantReplacement).app V).right
      (PointedSSet.app_point (((point S).toFibrantReplacement).app V) _) a).symm.trans
      ((congrArg _ (pi_stdSimplex_zero_eq_one _)).trans (π.map_one _ _))
  exact e₁.symm.trans (e.trans e₂)

end MotSpaceFtOn

/-- The `𝔾ₘ`-loops of a presheaf of trivial groups are trivial. -/
lemma gmLoops_eq_one {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (h : ∀ V (a : P.obj V), a = 1)
    (V : (SmFtSite S)ᵒᵖ) (a : (gmLoops P).obj V) : a = 1 :=
  Subtype.ext (h _ a.val)

/-- The iterated `𝔾ₘ`-loops of a presheaf of trivial groups are trivial. -/
lemma gmLoops_iterate_eq_one : ∀ (w : ℕ) {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}}
    (_ : ∀ V (a : P.obj V), a = 1) (V : (SmFtSite S)ᵒᵖ) (a : (gmLoopsIter w P).obj V), a = 1
  | 0, _, h, V, a => h V a
  | w + 1, _, h, V, a => gmLoops_iterate_eq_one w (gmLoops_eq_one h) V a

/-- *The presheaf behind `π_{n+1+w, w}` of the point is trivial.* -/
theorem motivicPiPresheaf_point_eq_one (n w : ℕ) (V : (SmFtSite S)ᵒᵖ)
    (a : (motivicPiPresheaf (MotSpaceFtOn.point S) n w).obj V) : a = 1 :=
  gmLoops_iterate_eq_one w (MotSpaceFtOn.piGrp_fibrantReplacement_point_eq_one n) V a


/-- The presheaf of sets behind `π_{n+1+w, w}` of the point has one element at every scheme. -/
theorem subsingleton_motivicPiSetPresheaf_point (n w : ℕ) (V : (SmFtSite S)ᵒᵖ) :
    Subsingleton ((MotSpaceFtOn.motivicPiSetPresheaf (MotSpaceFtOn.point S) (n + 1) w).obj V) :=
  have : Subsingleton ((motivicPiPresheaf (MotSpaceFtOn.point S) n w ⋙
      forget GrpCat.{u}).obj V) :=
    ⟨fun a b ↦ (motivicPiPresheaf_point_eq_one n w V a).trans
      (motivicPiPresheaf_point_eq_one n w V b).symm⟩
  ((MotSpaceFtOn.motivicPiPresheafForgetIso (MotSpaceFtOn.point S) n
    w).app V).toEquiv.symm.subsingleton

/-- The sheaf of abelian groups of a presheaf of trivial groups is zero. -/
theorem isZero_abSheafify {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (h : ∀ V (a : P.obj V), a = 1) :
    IsZero (abSheafify P) := by
  have hQ : IsZero
      ((AffSmSite.toSmFt S).op ⋙ P ⋙ GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp) := by
    refine Functor.isZero _ fun V ↦ ?_
    have hs : ∀ a : Group.Abelianization (P.obj ((AffSmSite.toSmFt S).op.obj V)), a = 1 := by
      intro a
      obtain ⟨a, rfl⟩ := Group.Abelianization.surjective_of _ a
      rw [h _ a, map_one]
    have : Subsingleton (((AffSmSite.toSmFt S).op ⋙ P ⋙ GrpCat.abelianize ⋙
        CommGrpCat.toAddCommGrp).obj V) := ⟨fun a b ↦ (hs a).trans (hs b).symm⟩
    exact AddCommGrpCat.isZero_of_subsingleton _
  have := Functor.preservesZeroMorphisms_of_full
    ((AffSmSite.toSm S).sheafPushforwardContinuous AddCommGrpCat.{u}
      (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).inv
  exact Functor.map_isZero ((AffSmSite.toSm S).sheafPushforwardContinuous AddCommGrpCat.{u}
      (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).inv
    (Functor.map_isZero (presheafToSheaf _ _) hQ)

/-- *`π_{a,b}` of the point is zero* (the abelian level, `a ≥ b + 2`). -/
theorem isZero_motivicPiAb_point (n w : ℕ) : IsZero (motivicPiAb (MotSpaceFtOn.point S) n w) :=
  isZero_abSheafify (motivicPiPresheaf_point_eq_one n w)

end AtlasOfSpheres
