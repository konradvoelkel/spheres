import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype
import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Theory.Classical.CoverOfSphere
import TauCeti.Topology.PathSpace.Moore.Comparison.Between
import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# A model of the `3`-connected cover of `S³` inside a CW complex

TauCeti's `3`-connected cover `S³⟨3⟩` (`TauCeti.nConnectedCover 3`) is the homotopy fibre of the
inclusion `j : S³ → K`, `K = TauCeti.killHomotopyGroups 4 S³`, a `K(ℤ, 3)` obtained from `S³` by
attaching cells of dimension at least five. With the CW structure on `S³` of one `0`-cell, the
pole, and one `3`-cell (`TauCeti.sphereSpaceCWComplex`), `K` is a CW complex
(`TauCeti.killHomotopyGroupsCWComplex`) whose cells of dimension at most four are those of `S³`.
So its `2`-skeleton is the pole and its `4`-skeleton is `S³` (`skeletonLT_three`,
`skeletonLT_four`): the Moore paths in `K` from the pole that end in `S³` are a model of the cover
over which the computation of the boundary loops of cells
(`AtlasOfSpheres.SuspensionKernel`, `TauCeti.isColimitCofanCellCubePathPullbackPairι`) applies.

The model (`model`) is homotopy equivalent to TauCeti's cover at the pole (`modelHomotopyEquiv`):
Moore paths and unit paths with constrained end points are fibre homotopy equivalent
(`TauCeti.MoorePath.fiberHomotopyEquivPathsBetween`), and a unit path from the pole into `S³`,
reversed, is a point of the cover. So `π₅(S³) ≠ 0` follows from `H₆(model; 𝔽₂) = 0`
(`not_subsingleton_spherePi_three_five_of_isZero_model`), which is what is left of step (a3).

## Main results

* `skeletonLT_killHomotopyGroupsCWComplex`: below dimension `n + 1`, the skeleta of
  `killHomotopyGroups n X x` are the images of those of `X`.
* `skeletonLT_three`, `skeletonLT_four`: for `S³`, the `2`-skeleton of `K` is the pole and the
  `4`-skeleton is `S³`.
* `modelHomotopyEquiv`: the model is homotopy equivalent to `nConnectedCover 3 S³` at the pole.
* `not_subsingleton_spherePi_three_five_of_isZero_model`: `π₅(S³) ≠ 0` if `H₆(model; 𝔽₂) = 0`.

No source was read for this file.
-/

noncomputable section

universe u

open Set Topology Topology.RelCWComplex TauCeti unitInterval

namespace AtlasOfSpheres.CoverModel

section General

variable (n : ℕ) [NeZero n] (X : TopCat.{u}) (x : X) [T2Space X] [CWComplex (univ : Set X)]
  (hX : ∀ m, n < m → IsEmpty (cell (univ : Set X) m))

include hX in
/-- **The skeleta of `killHomotopyGroups n X x` below dimension `n + 1`** are the images of the
skeleta of `X`: the cells of the tower have dimension greater than `n`, and a cell of `X`, as a cell
of the colimit, has the characteristic map of `X` followed by the inclusion. -/
theorem skeletonLT_killHomotopyGroupsCWComplex {k : ℕ} (hk : k ≤ n + 1) :
    letI := killHomotopyGroupsCWComplex n X x hX
    (skeletonLT (univ : Set (killHomotopyGroups n X x)) k : Set (killHomotopyGroups n X x)) =
      killHomotopyGroupsIncl n X x '' (skeletonLT (univ : Set X) k : Set X) := by
  let _ := killHomotopyGroupsCWComplex n X x hX
  let e := killHomotopyGroupsCWComplexCellEquiv n X x hX
  ext y
  rw [mem_image]
  simp only [coe_skeletonLT, empty_union, mem_iUnion]
  constructor
  · rintro ⟨m, hm, i, hy⟩
    have hmn : m ≤ n := by
      have : m < k := by exact_mod_cast hm
      omega
    obtain ⟨i', rfl⟩ : ∃ i', (e m).symm (.inl i') = i := by
      rcases h : e m i with i' | i'
      · exact ⟨i', by rw [← h, Equiv.symm_apply_apply]⟩
      · exact (isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι n X x hmn).elim i'
    obtain ⟨z, hz, rfl⟩ := hy
    rw [coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl] at *
    exact ⟨map m i' z, ⟨m, hm, i', z, hz, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨m, hm, i, w, hw, rfl⟩, rfl⟩
    refine ⟨m, hm, (e m).symm (.inl i), w, hw, ?_⟩
    rw [coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl]
    rfl

end General

section Sphere

/-- `S³` as an object of `TopCat`. -/
abbrev S3 : TopCat.{0} := TopCat.of (Sphere 3)

/-- `S³` is the unit sphere in a space of dimension `3 + 1`. -/
lemma card_fin : Fintype.card (Fin (3 + 1)) = 3 + 1 := rfl

/-- The CW structure on `S³`: the pole and one `3`-cell. -/
@[instance_reducible]
def s3CWComplex : CWComplex (univ : Set S3) := sphereSpaceCWComplex card_fin

attribute [local instance] s3CWComplex

/-- The pole of `S³`, the `0`-cell. -/
abbrev pole : S3 := spherePolePoint card_fin

/-- `S³` has no cells of dimension above `4`. -/
lemma isEmpty_cell (m : ℕ) (hm : 4 < m) : IsEmpty (cell (univ : Set S3) m) :=
  isEmpty_cell_sphereSpaceCWComplex card_fin (by omega)

/-- The `K(ℤ, 3)` containing `S³`: TauCeti's `killHomotopyGroups 4 S³`, at the pole. -/
abbrev K : TopCat.{0} := killHomotopyGroups 4 S3 pole

/-- The inclusion `S³ → K`. -/
abbrev j : S3 ⟶ K := killHomotopyGroupsIncl 4 S3 pole

/-- The CW structure on `K`: the cells of `S³` and the cells of the tower. -/
@[instance_reducible]
def kCWComplex : CWComplex (univ : Set K) := killHomotopyGroupsCWComplex 4 S3 pole isEmpty_cell

attribute [local instance] kCWComplex

/-- **The `2`-skeleton of `K` is the pole.** -/
theorem skeletonLT_three :
    (skeletonLT (univ : Set K) ((1 + 1 + 1 : ℕ) : ℕ∞) : Set K) = {j pole} := by
  rw [skeletonLT_killHomotopyGroupsCWComplex 4 S3 pole isEmpty_cell (by norm_num),
    skeletonLT_sphereSpaceCWComplex card_fin (by norm_num) (by norm_num), image_singleton]

/-- **The `4`-skeleton of `K` is `S³`.** -/
theorem skeletonLT_four :
    (skeletonLT (univ : Set K) ((1 + 1 + 1 + 1 : ℕ) : ℕ∞) : Set K) = range j := by
  rw [skeletonLT_killHomotopyGroupsCWComplex 4 S3 pole isEmpty_cell (by norm_num),
    skeletonLT_sphereSpaceCWComplex_eq_univ card_fin, image_univ]

section Model

open AtlasOfSpheres.SuspensionKernel CategoryTheory Limits MonoidalCategory

/-- **The model of the cover**: the Moore paths in `K` from the pole that end in `S³`. -/
abbrev model : Set (MoorePathFrom K (j pole)) := pathsInto (K : Type) (j pole) (range j)

/-- The model, as the Moore paths between the pole and `S³`. -/
def modelHomeomorphPathsBetween :
    model ≃ₜ MoorePath.pathsBetween ({j pole} : Set K) (range j) where
  toFun ω := ⟨ω.val.val, MoorePath.mem_pathsBetween.2 ⟨ω.val.property, ω.property⟩⟩
  invFun γ := ⟨⟨γ.val, (MoorePath.mem_pathsBetween.1 γ.property).1⟩,
    (MoorePath.mem_pathsBetween.1 γ.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- The reversal `t ↦ 1 - t` of the unit interval, as a continuous map. -/
def σc : C(I, I) := ⟨σ, continuous_symm⟩

/-- `S³` is homeomorphic to its image in `K`. -/
def jHomeomorph : S3 ≃ₜ range j :=
  (isClosedEmbedding_killHomotopyGroupsIncl 4 S3 pole).isEmbedding.toHomeomorph

/-- The unit paths from the pole into `S³`, reversed, are TauCeti's cover: a point of the cover is
a point `z` of `S³` with a path from `j z` to the pole. -/
def unitPathsHomeomorphCover :
    unitPathsBetween ({j pole} : Set K) (range j) ≃ₜ nConnectedCover 3 S3 pole where
  toFun p := ⟨(jHomeomorph.symm ⟨p.val 1, p.property.2⟩, p.val.comp σc), by
    refine ⟨?_, ?_⟩
    · change p.val (σ 0) = j (jHomeomorph.symm ⟨p.val 1, p.property.2⟩)
      rw [symm_zero]
      exact (congrArg Subtype.val (jHomeomorph.apply_symm_apply ⟨p.val 1, p.property.2⟩)).symm
    · change p.val (σ 1) = j pole
      rw [symm_one]
      exact p.property.1⟩
  invFun q := ⟨q.val.2.comp σc, by
    refine ⟨?_, ?_⟩
    · change q.val.2 (σ 0) ∈ ({j pole} : Set K)
      rw [symm_zero]
      exact q.property.2
    · change q.val.2 (σ 1) ∈ range j
      rw [symm_one, q.property.1]
      exact mem_range_self _⟩
  left_inv p := by
    apply Subtype.ext
    ext t
    change p.val (σ (σ t)) = p.val t
    rw [symm_symm]
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change jHomeomorph.symm ⟨q.val.2 (σ 1), _⟩ = q.val.1
      have h : (⟨q.val.2 (σ 1), by rw [symm_one, q.property.1]; exact mem_range_self _⟩ : range j) =
          jHomeomorph q.val.1 := by
        apply Subtype.ext
        change q.val.2 (σ 1) = j q.val.1
        rw [symm_one, q.property.1]
      rw [h, Homeomorph.symm_apply_apply]
    · ext t
      change q.val.2 (σ (σ t)) = q.val.2 t
      rw [symm_symm]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact jHomeomorph.symm.continuous.comp
        (((continuous_eval_const (1 : I)).comp continuous_subtypeVal).subtype_mk _)
    · exact (ContinuousMap.continuous_precomp σc).comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (ContinuousMap.continuous_precomp σc).comp (continuous_snd.comp continuous_subtypeVal)

/-- **The model is homotopy equivalent to TauCeti's `3`-connected cover of `S³`** (at the pole):
Moore paths and unit paths with constrained end points are fibre homotopy equivalent
(`TauCeti.MoorePath.fiberHomotopyEquivPathsBetween`), and reversing a unit path from the pole into
`S³` gives a point of the cover. -/
def modelHomotopyEquiv : ContinuousMap.HomotopyEquiv model (nConnectedCover 3 S3 pole) :=
  (modelHomeomorphPathsBetween.toHomotopyEquiv.trans
    (MoorePath.fiberHomotopyEquivPathsBetween _ _).toHomotopyEquiv).trans
    unitPathsHomeomorphCover.toHomotopyEquiv

/-- The model and the cover have the same homology. -/
theorem isZero_homology_cover_of_isZero_model (k : Type) [CommRing k] (n : ℕ)
    (h : IsZero (LoopCup.Hom' k n (TopCat.of model))) :
    IsZero (LoopCup.Hom' k n (nConnectedCover 3 S3 pole)) := by
  have hw := ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence modelHomotopyEquiv
  have := hw.isIso_singularHomologyMap (R := k) (𝟙_ (ModuleCat.{0} k)) n
  exact h.of_iso (asIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
    (𝟙_ _)).map (TopCat.ofHom modelHomotopyEquiv.toFun))).symm

/-- **`π₅(S³) ≠ 0` if `H₆(model; 𝔽₂) = 0`**: the model has the homology of TauCeti's cover
(`isZero_homology_cover_of_isZero_model`), and
`CoverOfSphere.not_subsingleton_spherePi_three_five_of_isZero_at` applies at the pole. This is
the form in which step (a3) is left: `H₆` of the Moore paths in `K` from the pole that end in its
`4`-skeleton `S³`. -/
theorem not_subsingleton_spherePi_three_five_of_isZero_model
    (h₆ : IsZero (LoopCup.Hom' (ZMod 2) 6 (TopCat.of model))) :
    ¬ Subsingleton (SpherePi 3 5) :=
  CoverOfSphere.not_subsingleton_spherePi_three_five_of_isZero_at pole
    (isZero_homology_cover_of_isZero_model (ZMod 2) 6 h₆)

end Model

end Sphere

end AtlasOfSpheres.CoverModel
