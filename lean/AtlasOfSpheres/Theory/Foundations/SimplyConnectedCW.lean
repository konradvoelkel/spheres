module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Relative
public import TauCeti.Topology.CWComplex.Abstract.Classical

/-!
# Relative CW approximation without cells of dimension 0 and 1

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `f : Z → X` be a map of path-connected spaces, `Z` Hausdorff, which is onto on `π₁`. TauCeti's
relative CW approximation (`TauCeti.relCWApproximation`) attaches to `Z` a circle for every loop of
`X`. Here this first step is left out, as `f` does not need it: the result `W` is a relative CW
complex over `Z` whose cells all have dimension at least two, with a weak homotopy equivalence to
`X` that extends `f` (`HighCW.map_isWeakHomotopyEquivalence`). The construction and the proofs
follow TauCeti's file `AlgebraicTopology/Homotopy/CWApproximation/Relative.lean`.

For `Z` a point, this is a CW approximation of a simply connected space with a single `0`-cell and
no `1`-cells. Over such a base, the homology of the fibre of a Serre fibration is compared with that
of the total space in `AtlasOfSpheres.FibreHomology`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Topology HomotopicalAlgebra
open scoped Topology.Homotopy unitInterval

namespace AtlasOfSpheres.HighCW

open TauCeti

variable {Z X : TopCat.{u}} (f : Z ⟶ X) (z : Z)

/-- The stages of the tower, each with a base point and a map to `X`: stage `0` is `Z`, and stage
`k + 1` attaches `(k + 2)`-cells to stage `k` (TauCeti's inductive step). -/
def stage : ℕ → Σ Y : TopCat.{u}, Y × (Y ⟶ X)
  | 0 => ⟨Z, z, f⟩
  | k + 1 =>
    let s := stage k
    ⟨cwApproximationStep s.2.2 s.2.1 (k + 1), cwApproximationStepIncl _ _ _ s.2.1,
      cwApproximationStepMap _ _ _⟩

/-- The inclusion of each stage into the next. -/
abbrev stageIncl (m : ℕ) : (stage f z m).1 ⟶ (stage f z (m + 1)).1 :=
  cwApproximationStepIncl _ _ _

/-- The inclusion of a stage into the next preserves the base points. -/
lemma stageIncl_basepoint (m : ℕ) :
    stageIncl f z m (stage f z m).2.1 = (stage f z (m + 1)).2.1 := rfl

/-- The maps of the stages to $`X` are compatible with the inclusions. -/
lemma stageIncl_comp (m : ℕ) :
    stageIncl f z m ≫ (stage f z (m + 1)).2.2 = (stage f z m).2.2 :=
  cwApproximationStepIncl_comp_cwApproximationStepMap _ _ _

/-- The map of every stage to $`X` sends the base point to $`f(z)`. -/
lemma stage_map_basepoint (m : ℕ) : (stage f z m).2.2 (stage f z m).2.1 = f z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← stageIncl_basepoint, ← ConcreteCategory.comp_apply, stageIncl_comp, ih]

/-- Every stage is Hausdorff, if $`Z` is. -/
instance instT2SpaceStage [T2Space Z] (m : ℕ) : T2Space (stage f z m).1 := by
  induction m with
  | zero => assumption
  | succ m ih => exact instT2SpaceCellAttachment (X := (stage f z m).1) _

/-- The tower: `Z` three times, then the stages. Step `m` attaches `m`-cells, and none for
`m = 0, 1`. -/
def tower : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun | 0 => Z | 1 => Z | m + 2 => (stage f z m).1)
    fun
    | 0 => 𝟙 Z
    | 1 => 𝟙 Z
    | m + 2 => stageIncl f z m

/-- The first map of the tower is the identity of $`Z`. -/
lemma tower_map_zero : (tower f z).map (homOfLE (Order.le_succ 0)) = 𝟙 Z :=
  Functor.ofSequence_map_homOfLE_succ _ 0

/-- The second map of the tower is the identity of $`Z`. -/
lemma tower_map_one : (tower f z).map (homOfLE (Order.le_succ 1)) = 𝟙 Z :=
  Functor.ofSequence_map_homOfLE_succ _ 1

/-- From its third map on, the tower consists of the inclusions of the stages. -/
lemma tower_map_succ (m : ℕ) :
    (tower f z).map (homOfLE (Order.le_succ (m + 2))) = stageIncl f z m :=
  Functor.ofSequence_map_homOfLE_succ _ (m + 2)

/-- The CW approximation: the colimit of the tower. -/
def space : TopCat.{u} := colimit (tower f z)

/-- The inclusion of `Z`. -/
def incl : Z ⟶ space f z := colimit.ι (tower f z) 0

/-- The step $`1` of the tower maps to the colimit by the inclusion of $`Z`. -/
lemma colimit_ι_one : colimit.ι (tower f z) 1 = incl f z := by
  have h := colimit.w (tower f z) (homOfLE (Order.le_succ 0))
  rw [tower_map_zero] at h
  exact (Category.id_comp _).symm.trans h

/-- The step $`2` of the tower maps to the colimit by the inclusion of $`Z`. -/
lemma colimit_ι_two : colimit.ι (tower f z) 2 = incl f z := by
  have h := colimit.w (tower f z) (homOfLE (Order.le_succ 1))
  rw [tower_map_one, colimit_ι_one] at h
  exact (Category.id_comp _).symm.trans h

/-- The maps of the tower to `X`. -/
def towerToX : (m : ℕ) → ((tower f z).obj m ⟶ X)
  | 0 => f
  | 1 => f
  | m + 2 => (stage f z m).2.2

/-- The maps of the tower to `X`, as a cocone. -/
def towerCocone : Cocone (tower f z) where
  pt := X
  ι := NatTrans.ofSequence (towerToX f z) fun m ↦ by
    match m with
    | 0 =>
      refine (congrArg (· ≫ towerToX f z 1) (tower_map_zero f z)).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | 1 =>
      refine (congrArg (· ≫ towerToX f z 2) (tower_map_one f z)).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | m + 2 =>
      refine (congrArg (· ≫ towerToX f z (m + 3)) (tower_map_succ f z m)).trans ?_
      exact (stageIncl_comp f z m).trans (Category.comp_id _).symm

/-- The map of the CW approximation to $`X`, induced by the maps of the stages. -/
def map : space f z ⟶ X := colimit.desc _ (towerCocone f z)

/-- On the stage $`m`, the map of the CW approximation to $`X` is the map of that stage. -/
lemma colimit_ι_map (m : ℕ) : colimit.ι (tower f z) (m + 2) ≫ map f z = (stage f z m).2.2 :=
  colimit.ι_desc (towerCocone f z) (m + 2)

/-- The map to `X` extends `f`. -/
theorem incl_comp_map : incl f z ≫ map f z = f :=
  colimit.ι_desc (towerCocone f z) 0

/-- The first map of the tower is an isomorphism. -/
instance isIso_tower_map_zero : IsIso ((tower f z).map (homOfLE (Order.le_succ 0))) := by
  rw [tower_map_zero]
  exact IsIso.id Z

/-- The second map of the tower is an isomorphism. -/
instance isIso_tower_map_one : IsIso ((tower f z).map (homOfLE (Order.le_succ 1))) := by
  rw [tower_map_one]
  exact IsIso.id Z

/-- Step `m` of the tower attaches `m`-cells: none for `m = 0, 1`. -/
def towerAttachCells : (m : ℕ) →
    AttachCells.{u} (TopCat.RelativeCWComplex.basicCell m)
      ((tower f z).map (homOfLE (Order.le_succ m)))
  | 0 => AttachCells.ofIsIso _ _
  | 1 => AttachCells.ofIsIso _ _
  | k + 2 => (cellAttachmentAttachCells _).ofArrowIso
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
        rw [tower_map_succ]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))

/-- The structure of a relative CW complex over `Z`. -/
def relativeCWComplex : TopCat.RelativeCWComplex (incl f z) where
  F := tower f z
  isoBot := Iso.refl _
  incl := (colimit.cocone (tower f z)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  attachCells m _ := towerAttachCells f z m

/-- There are no cells of dimension less than two. -/
theorem isEmpty_attachCells : ∀ m < 2,
    IsEmpty ((relativeCWComplex f z).attachCells m (not_isMax m)).ι
  | 0, _ => inferInstanceAs (IsEmpty (AttachCells.ofIsIso (TopCat.RelativeCWComplex.basicCell 0)
      ((tower f z).map (homOfLE (Order.le_succ 0)))).ι)
  | 1, _ => inferInstanceAs (IsEmpty (AttachCells.ofIsIso (TopCat.RelativeCWComplex.basicCell 1)
      ((tower f z).map (homOfLE (Order.le_succ 1)))).ι)

/-- The CW approximation is Hausdorff, if $`Z` is. -/
instance instT2SpaceSpace [T2Space Z] : T2Space (space f z) :=
  (relativeCWComplex f z).t2Space

/-- The CW approximation is path-connected, if $`Z` is: it has no cells of dimension $`0` over
$`Z`. -/
instance instPathConnectedSpaceSpace [T2Space Z] [PathConnectedSpace Z] :
    PathConnectedSpace (space f z) :=
  (relativeCWComplex f z).pathConnectedSpace (isEmpty_attachCells f z 0 (by omega))

/-- In the colimit, the base point of every stage is the image of the base point $`z` of $`Z`. -/
lemma colimit_ι_stage_basepoint (m : ℕ) :
    colimit.ι (tower f z) (m + 2) (stage f z m).2.1 = incl f z z := by
  induction m with
  | zero => exact ConcreteCategory.congr_hom (colimit_ι_two f z) z
  | succ m ih =>
    have h := colimit.w_apply (F := tower f z) (homOfLE (Order.le_succ (m + 2))) (stage f z m).2.1
    rw [tower_map_succ] at h
    exact h.trans ih

/-- Stage `k` maps onto `πₖ₊₁(X)`: stage `0` by hypothesis, the others by their spheres. -/
theorem surjective_stage
    (hf : Function.Surjective (HomotopyGroup.map (N := Fin 1) (x := z) f.hom rfl)) (k : ℕ) {b : X}
    (h : (stage f z k).2.2 (stage f z k).2.1 = b) :
    Function.Surjective (HomotopyGroup.map (N := Fin (k + 1)) (stage f z k).2.2.hom h) := by
  cases k with
  | zero =>
    obtain rfl := h
    exact hf
  | succ k =>
    obtain rfl := h.symm.trans (cwApproximationStepMap_cwApproximationStepIncl_apply _ _ _ _)
    exact surjective_homotopyGroupMap_cwApproximationStepMap_succ _ _ _

/-- Stage $`k + 1` maps onto $`\pi_{k+1}(X)` as well, because stage $`k` does (`surjective_stage`)
and its map to $`X` factors through stage $`k + 1`. -/
theorem surjective_stage_succ
    (hf : Function.Surjective (HomotopyGroup.map (N := Fin 1) (x := z) f.hom rfl)) (k : ℕ) {b : X}
    (h : (stage f z (k + 1)).2.2 (stage f z (k + 1)).2.1 = b) :
    Function.Surjective (HomotopyGroup.map (N := Fin (k + 1)) (stage f z (k + 1)).2.2.hom h) := by
  have h' : (stage f z k).2.2 (stage f z k).2.1 = b :=
    (ConcreteCategory.congr_hom (stageIncl_comp f z k) _).symm.trans h
  have hcomp :
      HomotopyGroup.map (N := Fin (k + 1)) (stage f z (k + 1)).2.2.hom h ∘
        HomotopyGroup.map (stageIncl f z k).hom (stageIncl_basepoint f z k) =
      HomotopyGroup.map (stage f z k).2.2.hom h' :=
    HomotopyGroup.map_comp_map_of_comp_eq (congrArg TopCat.Hom.hom (stageIncl_comp f z k)) _ _ _
  exact Function.Surjective.of_comp (hcomp ▸ surjective_stage f z hf k h')

/-- Stage $`k + 1` is injective on $`\pi_{k+1}`: its cells of dimension $`k + 2` kill the kernel
of stage $`k` (TauCeti's inductive step). -/
theorem injective_stage [T2Space Z] (k : ℕ) {b : X}
    (h : (stage f z (k + 1)).2.2 (stage f z (k + 1)).2.1 = b) :
    Function.Injective (HomotopyGroup.map (N := Fin (k + 1)) (stage f z (k + 1)).2.2.hom h) := by
  obtain rfl := h.symm.trans (cwApproximationStepMap_cwApproximationStepIncl_apply _ _ _ _)
  exact injective_homotopyGroupMap_cwApproximationStepMap _ _ _

/-- The map of the CW approximation to $`X` is bijective on $`\pi_{k+1}` for every $`k`, if $`f` is
onto on $`\pi_1`: stage $`k + 1` is bijective on $`\pi_{k+1}` (`injective_stage`,
`surjective_stage_succ`), and the later cells, of dimension at least $`k + 3`, do not change
$`\pi_{k+1}` (TauCeti). -/
theorem bijective_map [T2Space Z]
    (hf : Function.Surjective (HomotopyGroup.map (N := Fin 1) (x := z) f.hom rfl)) (k : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) (map f z).hom
      (rfl : (map f z).hom (incl f z z) = _)) := by
  rw [← colimit_ι_stage_basepoint f z (k + 1)]
  exact (relativeCWComplex f z).bijective_homotopyGroupMap_of_incl_app_comp
    (n := k + 2) _ (colimit_ι_map f z (k + 1)) (by simp) _
    ⟨injective_stage f z k _, surjective_stage_succ f z hf k _⟩

/-- *The map to `X` is a weak homotopy equivalence*, if `f` is onto on `π₁`. -/
theorem map_isWeakHomotopyEquivalence [T2Space Z] [PathConnectedSpace Z] [PathConnectedSpace X]
    (hf : Function.Surjective (HomotopyGroup.map (N := Fin 1) (x := z) f.hom rfl)) :
    (map f z).hom.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ rfl (bijective_map f z hf)

end AtlasOfSpheres.HighCW
