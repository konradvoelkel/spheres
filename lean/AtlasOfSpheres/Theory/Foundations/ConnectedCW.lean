import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Relative
import TauCeti.Topology.CWComplex.Abstract.Classical

/-!
# Relative CW approximation without cells of dimension at most `c + 1`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `f : Z → X` be a map of path-connected spaces, `Z` Hausdorff, which is bijective on `πⱼ` for
`1 ≤ j ≤ c` and onto on `π_{c+1}`. TauCeti's relative CW approximation
(`TauCeti.relCWApproximation`) attaches to `Z` a circle for every loop of `X`, and cells in every
dimension after that. Here the inductive step (`TauCeti.cwApproximationStep`) is started in degree
`c + 1`: the result `W` is a relative CW complex over `Z` whose cells all have dimension at least
`c + 2`, with a weak homotopy equivalence to `X` that extends `f`
(`ConnectedCW.map_isWeakHomotopyEquivalence`). For `c = 0` this is `AtlasOfSpheres.HighCW`.

For `Z` a point and `X` `(c + 1)`-connected, `W` is a CW approximation of `X` with a single
`0`-cell and no cells in the dimensions `1, …, c + 1`: its `(c + 1)`-skeleton is a point.

The tower of the relative CW complex has to attach `m`-cells at its step `m`. It is the sequence
of stages (`ConnectedCW.stages`, stage `k + 1` attaching `(c + k + 2)`-cells to stage `k`),
reindexed along `i ↦ i - (c + 2)` (`ConnectedCW.shift`), so that its first `c + 2` steps are
identities.

## Main definitions

* `AtlasOfSpheres.ConnectedCW.space f z c`: the space `W`, with the inclusion `incl f z c` of `Z`
  and the map `map f z c` to `X`.
* `AtlasOfSpheres.ConnectedCW.relativeCWComplex f z c`: its structure of a relative CW complex
  over `Z`.

## Main results

* `AtlasOfSpheres.ConnectedCW.isEmpty_attachCells`: no cells of dimension less than `c + 2`.
* `AtlasOfSpheres.ConnectedCW.map_isWeakHomotopyEquivalence`: the map to `X` is a weak homotopy
  equivalence.
-/

noncomputable section

universe u

open CategoryTheory Limits Topology HomotopicalAlgebra
open scoped Topology.Homotopy unitInterval

namespace AtlasOfSpheres.ConnectedCW

open TauCeti

variable {Z X : TopCat.{u}} (f : Z ⟶ X) (z : Z) (c : ℕ)

/-- The stages, each with a base point and a map to `X`: stage `0` is `Z`, and stage `k + 1`
attaches `(c + k + 2)`-cells to stage `k` (TauCeti's inductive step in degree `c + k + 1`). -/
def stage : ℕ → Σ Y : TopCat.{u}, Y × (Y ⟶ X)
  | 0 => ⟨Z, z, f⟩
  | k + 1 =>
    let s := stage k
    ⟨cwApproximationStep s.2.2 s.2.1 (c + k + 1), cwApproximationStepIncl _ _ _ s.2.1,
      cwApproximationStepMap _ _ _⟩

/-- The inclusion of each stage into the next. -/
abbrev stageIncl (k : ℕ) : (stage f z c k).1 ⟶ (stage f z c (k + 1)).1 :=
  cwApproximationStepIncl _ _ _

/-- The inclusion of a stage keeps the base point. -/
lemma stageIncl_basepoint (k : ℕ) :
    stageIncl f z c k (stage f z c k).2.1 = (stage f z c (k + 1)).2.1 := rfl

/-- The inclusion of a stage commutes with the maps to `X`. -/
lemma stageIncl_comp (k : ℕ) :
    stageIncl f z c k ≫ (stage f z c (k + 1)).2.2 = (stage f z c k).2.2 :=
  cwApproximationStepIncl_comp_cwApproximationStepMap _ _ _

/-- Every stage is Hausdorff when `Z` is. -/
instance instT2SpaceStage [T2Space Z] (k : ℕ) : T2Space (stage f z c k).1 := by
  induction k with
  | zero => assumption
  | succ k ih => exact instT2SpaceCellAttachment (X := (stage f z c k).1) _

/-- The sequence of the stages. -/
def stages : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun k ↦ (stage f z c k).1) (stageIncl f z c)

/-- The map of the sequence from stage `k` to stage `k + 1` is the inclusion. -/
lemma stages_map_succ (k : ℕ) :
    (stages f z c).map (homOfLE (Order.le_succ k)) = stageIncl f z c k :=
  Functor.ofSequence_map_homOfLE_succ _ k

/-- The maps of the stages to `X`, as a cocone. -/
def stagesCocone : Cocone (stages f z c) where
  pt := X
  ι := NatTrans.ofSequence (fun k ↦ (stage f z c k).2.2) fun k ↦ by
    refine (congrArg (· ≫ (stage f z c (k + 1)).2.2) (stages_map_succ f z c k)).trans ?_
    exact (stageIncl_comp f z c k).trans (Category.comp_id _).symm

/-- The base points of the stages, as a natural transformation from the point. -/
def stagesBasepoint : (Functor.const ℕ).obj (TopCat.of PUnit.{u + 1}) ⟶ stages f z c :=
  NatTrans.ofSequence (fun k ↦ TopCat.ofHom (ContinuousMap.const _ (stage f z c k).2.1)) fun k ↦ by
    ext
    exact (ConcreteCategory.congr_hom (stages_map_succ f z c k) (stage f z c k).2.1).symm

/-- The maps of the sequence of stages preserve the base points. -/
lemma stages_map_basepoint {a b : ℕ} (h : a ≤ b) :
    (stages f z c).map (homOfLE h) (stage f z c a).2.1 = (stage f z c b).2.1 :=
  (ConcreteCategory.congr_hom ((stagesBasepoint f z c).naturality (homOfLE h)) PUnit.unit).symm

/-- The reindexing `i ↦ i - (c + 2)`. -/
def shift : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun i : ℕ ↦ i - (c + 2)) fun _ _ h ↦ Nat.sub_le_sub_right h _

/-- The tower: the stages, reindexed so that step `m` attaches `m`-cells and the first `c + 2`
steps are identities. -/
def tower : ℕ ⥤ TopCat.{u} := shift c ⋙ stages f z c

/-- The CW approximation: the colimit of the tower. -/
abbrev space : TopCat.{u} := colimit (tower f z c)

/-- The bottom of the tower is `Z`. -/
def isoBot : (tower f z c).obj ⊥ ≅ Z := (stages f z c).mapIso (eqToIso (Nat.zero_sub _))

/-- The inclusion of `Z`. -/
def incl : Z ⟶ space f z c := (isoBot f z c).inv ≫ colimit.ι (tower f z c) ⊥

/-- The map of the CW approximation to `X`, induced by the maps of the stages. -/
def map : space f z c ⟶ X := colimit.desc _ ((stagesCocone f z c).whisker (shift c))

/-- On step `i` of the tower, the map to `X` is the map of stage `i - (c + 2)`. -/
lemma colimit_ι_map (i : ℕ) :
    colimit.ι (tower f z c) i ≫ map f z c = (stage f z c (i - (c + 2))).2.2 :=
  colimit.ι_desc _ _

/-- The map to `X` extends `f`. -/
theorem incl_comp_map : incl f z c ≫ map f z c = f := by
  change (isoBot f z c).inv ≫ (colimit.ι (tower f z c) 0 ≫ map f z c) = f
  rw [colimit_ι_map]
  exact (stagesCocone f z c).w (eqToHom (Nat.zero_sub _).symm)

/-- In the colimit, the base point of every stage is the image of the base point `z`. -/
lemma colimit_ι_basepoint (i : ℕ) :
    colimit.ι (tower f z c) i (stage f z c (i - (c + 2))).2.1 = incl f z c z := by
  have h := colimit.w_apply (F := tower f z c) (homOfLE (Nat.zero_le i))
    (stage f z c (0 - (c + 2))).2.1
  have h₁ : (tower f z c).map (homOfLE (Nat.zero_le i)) (stage f z c (0 - (c + 2))).2.1 =
      (stage f z c (i - (c + 2))).2.1 :=
    stages_map_basepoint f z c (Nat.sub_le_sub_right (Nat.zero_le i) _)
  have h₂ : (isoBot f z c).inv z = (stage f z c (0 - (c + 2))).2.1 :=
    stages_map_basepoint f z c (Nat.zero_le _)
  rw [h₁] at h
  rw [h, incl, ConcreteCategory.comp_apply, h₂]
  rfl

/-- The first `c + 2` steps of the tower are isomorphisms. -/
lemma isIso_tower_map_of_lt {i : ℕ} (hi : i < c + 2) :
    IsIso ((tower f z c).map (homOfLE (Order.le_succ i))) := by
  have : IsIso ((shift c).map (homOfLE (Order.le_succ i))) :=
    ⟨⟨homOfLE (show i + 1 - (c + 2) ≤ i - (c + 2) by omega), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩⟩
  exact Functor.map_isIso (stages f z c) ((shift c).map (homOfLE (Order.le_succ i)))

/-- Step `c + k + 2` of the tower is the attachment of the cells of stage `k + 1`. -/
def attachCellsHigh (k : ℕ) :
    AttachCells.{u} (TopCat.RelativeCWComplex.basicCell (c + k + 1 + 1))
      ((tower f z c).map (homOfLE (Order.le_succ (c + k + 1 + 1)))) :=
  (cellAttachmentAttachCells _).ofArrowIso
    (Arrow.isoMk ((stages f z c).mapIso (eqToIso (show k = c + k + 1 + 1 - (c + 2) by omega)))
      ((stages f z c).mapIso (eqToIso (show k + 1 = c + k + 1 + 1 + 1 - (c + 2) by omega))) (by
        change (stages f z c).map (eqToHom (show k = c + k + 1 + 1 - (c + 2) by omega)) ≫
            (stages f z c).map (homOfLE (show c + k + 1 + 1 - (c + 2) ≤
              c + k + 1 + 1 + 1 - (c + 2) by omega)) =
          stageIncl f z c k ≫
            (stages f z c).map (eqToHom (show k + 1 = c + k + 1 + 1 + 1 - (c + 2) by omega))
        rw [show stageIncl f z c k = (stages f z c).map (homOfLE (show k ≤ k + 1 by omega)) from
          (stages_map_succ f z c k).symm, ← Functor.map_comp]
        exact (congrArg (stages f z c).map (Subsingleton.elim _ _)).trans
          ((stages f z c).map_comp _ _)))

/-- Step `m` of the tower attaches `m`-cells: none for `m < c + 2`. -/
def towerAttachCells (m : ℕ) :
    AttachCells.{u} (TopCat.RelativeCWComplex.basicCell m)
      ((tower f z c).map (homOfLE (Order.le_succ m))) :=
  if hm : m < c + 2 then
    haveI := isIso_tower_map_of_lt f z c hm
    AttachCells.ofIsIso _ _
  else
    (show m = c + (m - (c + 2)) + 1 + 1 by omega).symm ▸ attachCellsHigh f z c (m - (c + 2))

/-- The structure of a relative CW complex over `Z`. -/
def relativeCWComplex : TopCat.RelativeCWComplex (incl f z c) where
  F := tower f z c
  isoBot := isoBot f z c
  incl := (colimit.cocone (tower f z c)).ι
  isColimit := colimit.isColimit _
  fac := rfl
  attachCells m _ := towerAttachCells f z c m

/-- There are no cells of dimension less than `c + 2`. -/
theorem isEmpty_attachCells (m : ℕ) (hm : m < c + 2) :
    IsEmpty ((relativeCWComplex f z c).attachCells m (not_isMax m)).ι := by
  change IsEmpty (towerAttachCells f z c m).ι
  rw [towerAttachCells, dite_eq_left_of_eq_true (eq_true hm)]
  exact inferInstanceAs (IsEmpty PEmpty)

/-- The CW approximation is Hausdorff when `Z` is. -/
instance instT2SpaceSpace [T2Space Z] : T2Space (space f z c) :=
  (relativeCWComplex f z c).t2Space

/-- The CW approximation is path-connected when `Z` is: it has no `0`-cells over `Z`. -/
instance instPathConnectedSpaceSpace [T2Space Z] [PathConnectedSpace Z] :
    PathConnectedSpace (space f z c) :=
  (relativeCWComplex f z c).pathConnectedSpace (isEmpty_attachCells f z c 0 (by omega))

/-! ### Homotopy groups -/

/-- Stage `k` maps onto `π_{c+k+1}(X)`: stage `0` by hypothesis, the others by their spheres. -/
theorem surjective_stage
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (c + 1)) (x := z) f.hom rfl)) (k : ℕ)
    {b : X} (h : (stage f z c k).2.2 (stage f z c k).2.1 = b) :
    Function.Surjective (HomotopyGroup.map (N := Fin (c + k + 1)) (stage f z c k).2.2.hom h) := by
  cases k with
  | zero =>
    obtain rfl := h
    exact hs
  | succ k =>
    obtain rfl := h.symm.trans (cwApproximationStepMap_cwApproximationStepIncl_apply _ _ _ _)
    exact surjective_homotopyGroupMap_cwApproximationStepMap_succ _ _ _

/-- Stage `k + 1` maps onto `π_{c+k+1}(X)` as well, since stage `k` does and its map to `X`
factors through stage `k + 1`. -/
theorem surjective_stage_succ
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (c + 1)) (x := z) f.hom rfl)) (k : ℕ)
    {b : X} (h : (stage f z c (k + 1)).2.2 (stage f z c (k + 1)).2.1 = b) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin (c + k + 1)) (stage f z c (k + 1)).2.2.hom h) := by
  have h' : (stage f z c k).2.2 (stage f z c k).2.1 = b :=
    (ConcreteCategory.congr_hom (stageIncl_comp f z c k) _).symm.trans h
  have hcomp :
      HomotopyGroup.map (N := Fin (c + k + 1)) (stage f z c (k + 1)).2.2.hom h ∘
        HomotopyGroup.map (stageIncl f z c k).hom (stageIncl_basepoint f z c k) =
      HomotopyGroup.map (stage f z c k).2.2.hom h' :=
    HomotopyGroup.map_comp_map_of_comp_eq (congrArg TopCat.Hom.hom (stageIncl_comp f z c k)) _ _ _
  exact Function.Surjective.of_comp (hcomp ▸ surjective_stage f z c hs k h')

/-- Stage `k + 1` is injective on `π_{c+k+1}`: its cells kill the kernel of stage `k`. -/
theorem injective_stage [T2Space Z] (k : ℕ) {b : X}
    (h : (stage f z c (k + 1)).2.2 (stage f z c (k + 1)).2.1 = b) :
    Function.Injective
      (HomotopyGroup.map (N := Fin (c + k + 1)) (stage f z c (k + 1)).2.2.hom h) := by
  obtain rfl := h.symm.trans (cwApproximationStepMap_cwApproximationStepIncl_apply _ _ _ _)
  exact injective_homotopyGroupMap_cwApproximationStepMap _ _ _

/-- The map of the CW approximation to `X` is bijective on `π_{j+1}` for every `j`: for `j < c`
by the hypothesis on `f`, as the cells have dimension at least `c + 2`; above, stage `k + 1` is
bijective on `π_{c+k+1}` and the later cells do not change it (TauCeti). -/
theorem bijective_map [T2Space Z]
    (hb : ∀ j < c, Function.Bijective (HomotopyGroup.map (N := Fin (j + 1)) (x := z) f.hom rfl))
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (c + 1)) (x := z) f.hom rfl)) (j : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin (j + 1)) (map f z c).hom
      (rfl : (map f z c).hom (incl f z c z) = _)) := by
  rcases lt_or_ge j c with hj | hj
  · rw [← colimit_ι_basepoint f z c (c + 1)]
    refine (relativeCWComplex f z c).bijective_homotopyGroupMap_of_incl_app_comp
      (N := Fin (j + 1)) (n := c) _ (colimit_ι_map f z c (c + 1)) (by simp; omega) _ ?_
    have : ∀ a, a = 0 → ∀ {b : X} (h : (stage f z c a).2.2 (stage f z c a).2.1 = b),
        Function.Bijective (HomotopyGroup.map (N := Fin (j + 1)) (stage f z c a).2.2.hom h) := by
      rintro a rfl b rfl; exact hb j hj
    exact this (c + 1 - (c + 2)) (by omega) _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← colimit_ι_basepoint f z c (c + k + 3)]
    refine (relativeCWComplex f z c).bijective_homotopyGroupMap_of_incl_app_comp
      (N := Fin (c + k + 1)) (n := c + k + 2) _ (colimit_ι_map f z c (c + k + 3)) (by simp) _ ?_
    have : ∀ a, a = k + 1 → ∀ {b : X} (h : (stage f z c a).2.2 (stage f z c a).2.1 = b),
        Function.Bijective
          (HomotopyGroup.map (N := Fin (c + k + 1)) (stage f z c a).2.2.hom h) := by
      rintro a rfl b h; exact ⟨injective_stage f z c k h, surjective_stage_succ f z c hs k h⟩
    exact this (c + k + 3 - (c + 2)) (by omega) _

/-- **The map to `X` is a weak homotopy equivalence**, if `f` is bijective on `πⱼ` for
`1 ≤ j ≤ c` and onto on `π_{c+1}`. -/
theorem map_isWeakHomotopyEquivalence [T2Space Z] [PathConnectedSpace Z] [PathConnectedSpace X]
    (hb : ∀ j < c, Function.Bijective (HomotopyGroup.map (N := Fin (j + 1)) (x := z) f.hom rfl))
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (c + 1)) (x := z) f.hom rfl)) :
    (map f z c).hom.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ rfl (bijective_map f z c hb hs)

end AtlasOfSpheres.ConnectedCW
