import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype
import AtlasOfSpheres.TauCeti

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

## Main results

* `skeletonLT_killHomotopyGroupsCWComplex`: below dimension `n + 1`, the skeleta of
  `killHomotopyGroups n X x` are the images of those of `X`.
* `skeletonLT_three`, `skeletonLT_four`: for `S³`, the `2`-skeleton of `K` is the pole and the
  `4`-skeleton is `S³`.

No source was read for this file.
-/

noncomputable section

universe u

open Set Topology Topology.RelCWComplex TauCeti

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

lemma card_fin : Fintype.card (Fin (3 + 1)) = 3 + 1 := rfl

/-- The CW structure on `S³`: the pole and one `3`-cell. -/
@[instance_reducible]
def s3CWComplex : CWComplex (univ : Set S3) := sphereSpaceCWComplex card_fin

attribute [local instance] s3CWComplex

/-- The pole of `S³`, the `0`-cell. -/
abbrev pole : S3 := spherePolePoint card_fin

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

end Sphere

end AtlasOfSpheres.CoverModel
