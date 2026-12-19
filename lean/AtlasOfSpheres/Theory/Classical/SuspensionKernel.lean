import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Suspension
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Wang
import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Pontryagin
import AtlasOfSpheres.Theory.Foundations.FibreHomology

/-!
# The kernel of the homology suspension and the boundary loops of cells

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `b` be a point of a space `X`, and let `f_j : I^{m+2} → X`, `j ∈ J`, be a family of cubes
sending the boundary of the cube to `b`, each with a cube of Moore paths `τ_j` from `b` to the
points of `f_j` (in a CW model: the characteristic maps of the `(m+2)`-cells, read on cubes). The
boundary of `τ_j` is a cycle `y_j` of degree `m + 1` of the Moore loops `Ω_b X`
(`TauCeti.MoorePathPullback.boundaryLoopCycle`).

The **homology suspension** `s : H_{q+m+1}(Ω_b X) ⟶ H_{q+m+2}(X, b)` is the inverse of the
connecting isomorphism of the pair `(P_b X, Ω_b X)`, followed by the end point
(`TauCeti.MoorePathFrom.cubicalHomologySuspension`). This file reduces the computation of its
kernel to one statement about the pair `(P_b X, Ω_b X)`: if every class of
`H_{q+m+2}(P_b X, Ω_b X)` that the end point sends to zero is a sum of classes coming from the
pullbacks of the path fibration over the cubes `f_j`, then every class `ξ` with `s ξ = 0` is a sum
of Pontryagin products `z · y_j`, `z` of degree `q`
(`mem_boundaryLoopProducts_of_cubicalHomologySuspension_eq_zero`). The step is TauCeti's
computation of the Wang map of a cube (`TauCeti.MoorePathPullback.wangMap_homologyπ`): the class of
the pullback over `f_j` that corresponds to `[z]` goes, under the connecting morphism, to
`± [z · y_j]` (`wangMap_mem_boundaryLoopProducts`).

The hypothesis splits along the triple `(P_b X, P_b X|_A, Ω_b X)`, `A ∋ b` a subset of `X`
(`mem_boundaryLoopProducts_of_triple`): it holds if the classes of `(P_b X|_A, Ω_b X)` come from the
cubes and the end point `H(P_b X, P_b X|_A) ⟶ H(X, A)` is injective, by the exact sequence of the
triple. For a CW complex `X` relative to `D` whose `(m + 1)`-skeleton is `b`, with `A` the
`(m + 2)`-skeleton:

* with exactly one `(m + 2)`-cell, the first fact holds in every degree
  (`homologyMap_innerToTotal_mem_span`): TauCeti computes the skeletal filtration of a Serre
  fibration over the cells (`TauCeti.TopCat.isIso_singularHomologyMap_cellPullbackPairMap`), and
  the pullback over the disk of the cell is the pullback over its characteristic cube, as in
  TauCeti's file for the sphere (`TauCeti.isIso_singularHomologyMap_toPathFromLoopPair_sphere`);
* if the fibres of the end point are path-connected without homology in the degrees `1, …, m`,
  the second fact holds in the degrees `q + m + 2` with `q ≤ m + 1` (`injective_outerEndpoint`),
  by the comparison of the skeletal filtrations of `P_b X` and `X` above the `(m + 2)`-skeleton
  (`AtlasOfSpheres.FibreHomology.isIso_complex_of_lt`).

Together (`mem_boundaryLoopProducts_of_relCWComplex`): for such a complex with one `(m + 2)`-cell
and boundary loops `y`, the kernel of `s : H_{2m+2}(Ω_b X) ⟶ H_{2m+3}(X, b)` is
`{[z · y] : z ∈ H_{m+1}(Ω_b X)}`, the exactness at the middle of
`H_{m+1}(Ω) ⟶ H_{2m+2}(Ω) ⟶ H_{2m+3}(X, b)`, the first unstable homology of a loop space.

Not here: several cells of dimension `m + 2` (the pullback over all of them is a coproduct of the
pullbacks over each; TauCeti's additivity of relative homology,
`TauCeti.TopPair.isColimitCofanCubicalHomologyOfIsColimit`, is the tool), the fibre conditions for
an `(m + 1)`-connected `X`, and the passage from a CW model to an arbitrary space.

## Main definitions

* `AtlasOfSpheres.SuspensionKernel.boundaryLoopProducts`: the span of the products `z · y_j`.
* `AtlasOfSpheres.SuspensionKernel.loopTriple`: the triple `(P_b X, P_b X|_A, Ω_b X)`.
* `AtlasOfSpheres.SuspensionKernel.cellCube`: the characteristic map of the only `(m + 2)`-cell, on
  the cube.

## Main results

* `AtlasOfSpheres.SuspensionKernel.mem_boundaryLoopProducts_of_cubicalHomologySuspension_eq_zero`:
  the kernel of the homology suspension lies in that span, given the hypothesis on
  `(P_b X, Ω_b X)`.
* `AtlasOfSpheres.SuspensionKernel.mem_boundaryLoopProducts_of_triple`: the same from the two facts
  about the triple.
* `AtlasOfSpheres.SuspensionKernel.homologyMap_innerToTotal_mem_span`: the first fact over one
  cell.
* `AtlasOfSpheres.SuspensionKernel.injective_outerEndpoint`: the second fact above the cells.
* `AtlasOfSpheres.SuspensionKernel.mem_boundaryLoopProducts_of_relCWComplex`: the kernel of the
  homology suspension of a CW complex with one cell in the first dimension.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter IV.
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
* R. Bott, H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
-/

noncomputable section

open CategoryTheory HomologicalComplex Topology Metric Set Topology.RelCWComplex
open scoped unitInterval

namespace AtlasOfSpheres.SuspensionKernel

open TauCeti

section Cubes

variable {X : Type} [TopologicalSpace X] {b : X} {m : ℕ} {J : Type*}
  {f : J → C(Fin (m + 1 + 1) → I, X)} (hf : ∀ j, ∀ d ∈ Cube.boundary (Fin (m + 1 + 1)), f j d = b)
  (τ : J → C(Fin (m + 1 + 1) → I, MoorePath X)) (h₀ : ∀ j d, (τ j d).source = b)
  (h₁ : ∀ j d, (τ j d).target = f j d) (k : Type) [CommRing k]

/-- The span of the Pontryagin products `z · y_j` in `H_{q+m+1}(Ω_b X)`, for `z` a cycle of degree
`q` and `y_j` the cycle of boundary loops of the cube `f_j`. -/
def boundaryLoopProducts (q : ℕ) :
    Submodule k (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).homology (q + (m + 1))) :=
  Submodule.span k (⋃ j, Set.range fun z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).cycles q ↦
    (((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homologyπ
      (q + (m + 1))).hom (NormalizedCubicalChain.mulCycles k z
        (MoorePathPullback.boundaryLoopCycle (hf j) (τ j) (h₀ j) (h₁ j) k)))

/-- **The Wang map of each cube lands in the span of the boundary loop products**: it is
`[z] ↦ (-1)^q [z · y_j]` (`TauCeti.MoorePathPullback.wangMap_homologyπ`). -/
theorem wangMap_mem_boundaryLoopProducts (j : J) (q : ℕ)
    (x : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homology q) :
    MoorePathPullback.wangMap (hf j) (τ j) (h₀ j) (h₁ j) k q x ∈
      boundaryLoopProducts hf τ h₀ h₁ k q := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi
    (((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homologyπ q)) x
  rw [MoorePathPullback.wangMap_homologyπ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨j, z, rfl⟩))

/-- **The kernel of the homology suspension is spanned by the boundary loop products**, given
that the classes of `H_{q+m+2}(P_b X, Ω_b X)` killed by the end point come from the pullbacks of the
path fibration over the cubes. Proof: lift `ξ` through the connecting isomorphism; the lift is
killed by the end point, so it is a sum of classes from the cubes, and the connecting morphism
sends these to values of the Wang maps of the cubes. -/
theorem mem_boundaryLoopProducts_of_cubicalHomologySuspension_eq_zero (q : ℕ)
    (hspan : ∀ x : ((MoorePathFrom.loopPair X b).cubicalChainComplex k).homology
        (q + (m + 1 + 1)),
      (homologyMap (TopPair.cubicalChainComplexMap k (MoorePathFrom.endpointPairHom X b))
        (q + (m + 1 + 1))).hom x = 0 →
      x ∈ Submodule.span k (⋃ j, Set.range (homologyMap (TopPair.cubicalChainComplexMap k
        (MoorePathPullback.toPathFromLoopPair (hf j))) (q + (m + 1 + 1))).hom))
    (ξ : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).homology (q + (m + 1)))
    (hξ : (MoorePathFrom.cubicalHomologySuspension X b k (q + m)).hom ξ = 0) :
    ξ ∈ boundaryLoopProducts hf τ h₀ h₁ k q := by
  set e := MoorePathFrom.loopPairCubicalHomologyδIso X b k (q + m)
  have hξe : ξ = e.hom.hom (e.inv.hom ξ) := by
    rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply]
  have hx := hspan (e.inv.hom ξ) (by
    rw [MoorePathFrom.cubicalHomologySuspension_def] at hξ
    exact hξ)
  rw [hξe]
  refine (Submodule.span_le (p := (boundaryLoopProducts hf τ h₀ h₁ k q).comap
    e.hom.hom)).2 (fun y hy ↦ ?_) hx
  obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 hy
  obtain ⟨z, rfl⟩ := (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (τ j) (h₀ j) (h₁ j) k
    q).surjective w
  exact wangMap_mem_boundaryLoopProducts hf τ h₀ h₁ k j q z

/-! ### The triple of loops, paths ending in a subset, and paths -/

section Triple

variable (X b) (A : Set X) (hbA : b ∈ A)

/-- The Moore paths from `b` that end in `A`. -/
abbrev pathsInto : Set (MoorePathFrom X b) := MoorePathFrom.endpoint X b ⁻¹' A

/-- The Moore loops at `b`, as paths from `b` ending in `A ∋ b`. -/
def loopsToPathsInto : TopCat.of (MooreLoopSpace X b) ⟶ TopCat.of (pathsInto X b A) :=
  TopCat.ofHom ⟨Set.codRestrict MooreLoopSpace.toMoorePathFrom _ fun ω ↦ by
      rw [Set.mem_preimage, MooreLoopSpace.endpoint_toMoorePathFrom]; exact hbA,
    MooreLoopSpace.toMoorePathFrom.continuous.codRestrict _⟩

/-- The triple `(P_b X, P_b X|_A, Ω_b X)` of the paths from `b`, those ending in `A`, and the
loops. -/
abbrev loopTriple : TopTriple.{0} :=
  TopTriple.of (loopsToPathsInto X b A hbA) (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (MooreLoopSpace.isEmbedding_toMoorePathFrom.codRestrict _ _) IsEmbedding.subtypeVal

/-- The total pair of `loopTriple` is the pair `(P_b X, Ω_b X)`, by definition. -/
theorem totalPair_obj_loopTriple :
    TopTriple.totalPair.obj (loopTriple X b A hbA) = MoorePathFrom.loopPair X b :=
  rfl

/-- The end point as a map of pairs `(P_b X, P_b X|_A) ⟶ (X, A)`. -/
def outerEndpoint :
    TopTriple.outerPair.obj (loopTriple X b A hbA) ⟶ TopPair.ofSubset (X := TopCat.of X) A :=
  TopPair.ofHom (TopCat.ofHom (MoorePathFrom.endpoint X b))
    (TopCat.ofHom ⟨fun γ ↦ ⟨MoorePathFrom.endpoint X b γ.val, γ.property⟩,
      ((MoorePathFrom.endpoint X b).continuous.comp continuous_subtypeVal).subtype_mk _⟩)
    (by ext; rfl)

include hbA in
/-- The identity of `X` sends `{b}` into `A ∋ b`. -/
theorem mapsTo_id_singleton : Set.MapsTo (𝟙 (TopCat.of X)) {b} A :=
  Set.mapsTo_singleton.2 hbA

/-- The end point `(P_b X, Ω_b X) ⟶ (X, b)`, with source the total pair of `loopTriple`. -/
abbrev totalEndpoint :
    TopTriple.totalPair.obj (loopTriple X b A hbA) ⟶ TopPair.ofSubset (X := TopCat.of X) {b} :=
  MoorePathFrom.endpointPairHom X b

/-- The end point commutes with the passage from `(P_b X, Ω_b X)` to `(P_b X, P_b X|_A)` and from
`(X, b)` to `(X, A)`. -/
theorem totalToOuter_comp_outerEndpoint :
    TopTriple.totalToOuter.app (loopTriple X b A hbA) ≫ outerEndpoint X b A hbA =
      totalEndpoint X b A hbA ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (mapsTo_id_singleton X b A hbA) :=
  TopPair.hom_ext_of_fst _ rfl

/-- **Exactness of a triple at the total pair, in cubical homology**: a class of `Hₙ(X, B)` killed
by `Hₙ(X, B) ⟶ Hₙ(X, A)` comes from `Hₙ(A, B)`. From the singular sequence of the triple and the
naturality of the comparison of cubical with singular homology. -/
theorem exists_homologyMap_innerToTotal_eq (T : TopTriple.{0}) (n : ℕ)
    (x : ((TopTriple.totalPair.obj T).cubicalChainComplex k).homology n)
    (hx : (homologyMap (TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app T)) n).hom x =
      0) :
    ∃ y, (homologyMap (TopPair.cubicalChainComplexMap k (TopTriple.innerToTotal.app T)) n).hom y =
      x := by
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (T.singularHomology_exact_total (ModuleCat.of k k) n)
    ((TopPair.singularCubicalHomologyIso k _ n).inv.hom x) (by
      dsimp only
      rw [← ModuleCat.comp_apply, ← TopPair.singularCubicalHomologyIso_inv_naturality,
        ModuleCat.comp_apply, hx, map_zero])
  refine ⟨(TopPair.singularCubicalHomologyIso k _ n).hom.hom y, ?_⟩
  rw [← ModuleCat.comp_apply, TopPair.singularCubicalHomologyIso_hom_naturality,
    ModuleCat.comp_apply]
  dsimp only at hy
  rw [hy, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

/-- **The classes killed by the end point come from the paths ending in `A`**: if
`Hₙ(P_b X, P_b X|_A) ⟶ Hₙ(X, A)` is injective, a class of `Hₙ(P_b X, Ω_b X)` that the end point
sends to zero in `Hₙ(X, b)` lies in every submodule containing the image of
`Hₙ(P_b X|_A, Ω_b X)`. -/
theorem mem_of_endpointPairHom_eq_zero (n : ℕ)
    (S : Submodule k (((TopTriple.totalPair.obj (loopTriple X b A hbA)).cubicalChainComplex
      k).homology n))
    (h₁ : ∀ y, (homologyMap (TopPair.cubicalChainComplexMap k
      (TopTriple.innerToTotal.app (loopTriple X b A hbA))) n).hom y ∈ S)
    (h₂ : Function.Injective
      (homologyMap (TopPair.cubicalChainComplexMap k (outerEndpoint X b A hbA)) n).hom)
    (x : ((TopTriple.totalPair.obj (loopTriple X b A hbA)).cubicalChainComplex k).homology n)
    (hx : (homologyMap (TopPair.cubicalChainComplexMap k (totalEndpoint X b A hbA)) n).hom x = 0) :
    x ∈ S := by
  have hsq := congrArg (fun φ ↦ homologyMap (TopPair.cubicalChainComplexMap k φ) n)
    (totalToOuter_comp_outerEndpoint X b A hbA)
  simp only [TopPair.cubicalChainComplexMap_comp, homologyMap_comp] at hsq
  have h0 : (homologyMap (TopPair.cubicalChainComplexMap k (outerEndpoint X b A hbA)) n).hom
      ((homologyMap (TopPair.cubicalChainComplexMap k
        (TopTriple.totalToOuter.app (loopTriple X b A hbA))) n).hom x) = 0 := by
    refine (congrArg (fun φ ↦ φ.hom x) hsq).trans ?_
    rw [ModuleCat.comp_apply, hx, map_zero]
  obtain ⟨y, rfl⟩ := exists_homologyMap_innerToTotal_eq k (loopTriple X b A hbA) n x
    (h₂ (h0.trans (map_zero _).symm))
  exact h₁ y

end Triple

/-! ### The kernel of the suspension from the triple -/

variable (A : Set X) (hbA : b ∈ A)

/-- **The kernel of the homology suspension from two facts about the path fibration.** Let
`A ∋ b` be a subset of `X` (in a CW model: the `(m + 2)`-skeleton). Suppose that in degree
`q + m + 2`

* the image of `H(P_b X|_A, Ω_b X)` in `H(P_b X, Ω_b X)` lies in the span of the images of the
  pullbacks of the path fibration over the cubes `f_j`, and
* the end point `H(P_b X, P_b X|_A) ⟶ H(X, A)` is injective.

Then a class `ξ` of `H_{q+m+1}(Ω_b X)` whose homology suspension vanishes is a sum of Pontryagin
products `z · y_j`. -/
theorem mem_boundaryLoopProducts_of_triple (q : ℕ)
    (hA₁ : ∀ y, (homologyMap (TopPair.cubicalChainComplexMap k
      (TopTriple.innerToTotal.app (loopTriple X b A hbA))) (q + (m + 1 + 1))).hom y ∈
        Submodule.span k (⋃ j, Set.range (homologyMap (TopPair.cubicalChainComplexMap k
          (MoorePathPullback.toPathFromLoopPair (hf j))) (q + (m + 1 + 1))).hom))
    (hA₂ : Function.Injective (homologyMap (TopPair.cubicalChainComplexMap k
      (outerEndpoint X b A hbA)) (q + (m + 1 + 1))).hom)
    (ξ : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).homology (q + (m + 1)))
    (hξ : (MoorePathFrom.cubicalHomologySuspension X b k (q + m)).hom ξ = 0) :
    ξ ∈ boundaryLoopProducts hf τ h₀ h₁ k q :=
  mem_boundaryLoopProducts_of_cubicalHomologySuspension_eq_zero hf τ h₀ h₁ k q
    (fun x hx ↦ mem_of_endpointPairHom_eq_zero X b k A hbA _ _ hA₁ hA₂ x hx) ξ hξ

end Cubes

/-! ### One cell -/

section OneCell

variable {X : Type} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D] {b : X}
  {m : ℕ} [Unique (cell C (m + 1 + 1))]

variable (C m) in
/-- The characteristic map of the only `(m + 2)`-cell, on the closed unit ball. -/
def cellBall : C(closedBall (0 : Fin (m + 1 + 1) → ℝ) 1, X) :=
  (sigmaCellMap C (m + 1 + 1)).comp ⟨fun v ↦ ⟨default, v⟩, continuous_sigmaMk.comp continuous_id⟩

variable (C m) in
/-- The characteristic map of the only `(m + 2)`-cell, read on the cube `I^{m+2}`. -/
def cellCube : C(Fin (m + 1 + 1) → I, X) :=
  (cellBall C m).comp (cubeHomeomorphClosedBall (Fin (m + 1 + 1))).toContinuousMap

variable (hskel : (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞) : Set X) = {b})
include hskel

/-- The cell is attached to `b`: its characteristic map sends the boundary of the cube to `b`. -/
theorem cellCube_of_mem_boundary {d : Fin (m + 1 + 1) → I} (hd : d ∈ Cube.boundary _) :
    cellCube C m d = b := by
  have hmem : cellCube C m d ∈ cellFrontier (C := C) (m + 1 + 1) default :=
    ⟨_, mem_sphere_zero_iff_norm.2 ((norm_cubeHomeomorphClosedBall_eq_one_iff _).2 hd),
      (sigmaCellMap_apply (C := C) (m + 1 + 1)
        ⟨default, cubeHomeomorphClosedBall (Fin (m + 1 + 1)) d⟩).symm⟩
  have := cellFrontier_subset_skeletonLT (C := C) (m + 1 + 1) default hmem
  rwa [hskel] at this

omit hskel in
/-- The pullback of the based path fibration over the cube is the pullback over the disk of the
cell, through the homeomorphism of the cube with the disk. -/
def cellPullbackHomeomorph :
    MoorePathPullback (cellCube C m) b ≃ₜ
      TopCat.cellPullback (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1) :=
  -- the only cell of dimension `m + 2` is `default`
  have hcell (v : Σ _ : cell C (m + 1 + 1), closedBall (0 : Fin (m + 1 + 1) → ℝ) 1) :
      v = ⟨default, v.2⟩ :=
    Sigma.ext (Subsingleton.elim _ _) HEq.rfl
  { toFun x := ⟨(⟨default, cubeHomeomorphClosedBall _ x.val.1⟩, x.val.2),
      x.property.symm.trans (MoorePathFrom.endpoint_apply x.val.2).symm⟩
    invFun y := ⟨((cubeHomeomorphClosedBall _).symm y.val.1.2, y.val.2), by
      have := y.property
      rw [hcell y.val.1] at this
      refine ((MoorePathFrom.endpoint_apply y.val.2).symm.trans this.symm).trans ?_
      exact congrArg (cellBall C m)
        ((cubeHomeomorphClosedBall _).apply_symm_apply y.val.1.2).symm⟩
    left_inv x := Subtype.ext (Prod.ext ((cubeHomeomorphClosedBall _).symm_apply_apply _) rfl)
    right_inv y := Subtype.ext (Prod.ext ((congrArg (Sigma.mk default)
      ((cubeHomeomorphClosedBall (Fin (m + 1 + 1))).apply_symm_apply y.val.1.2)).trans
        (hcell y.val.1).symm) rfl)
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact continuous_sigmaMk.comp ((cubeHomeomorphClosedBall _).continuous.comp
          (continuous_fst.comp continuous_subtypeVal))
      · exact continuous_snd.comp continuous_subtypeVal
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (cubeHomeomorphClosedBall _).symm.continuous.comp
          ((continuous_sigma fun _ ↦ continuous_id).comp
            (continuous_fst.comp continuous_subtypeVal))
      · exact continuous_snd.comp continuous_subtypeVal }

omit hskel in
/-- The pair of the pullback over the cube relative to the boundary of the cube is the pair of the
pullback over the disk of the cell relative to the boundary sphere. -/
def cellPairHom :
    TopPair.ofSubset (X := TopCat.of (MoorePathPullback (cellCube C m) b))
        (MoorePathPullback.proj (cellCube C m) b ⁻¹' Cube.boundary (Fin (m + 1 + 1))) ⟶
      TopCat.cellPullbackPair (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1) :=
  TopPair.ofHom (TopCat.ofHom (cellPullbackHomeomorph (C := C) (m := m) (b := b)).toContinuousMap)
    (TopCat.ofHom ⟨fun x ↦ ⟨cellPullbackHomeomorph x.val,
      (norm_cubeHomeomorphClosedBall_eq_one_iff _).2
        ((MoorePathPullback.point_def x.val) ▸ MoorePathPullback.point_mem_boundary x)⟩,
    ((cellPullbackHomeomorph (C := C) (m := m) (b := b)).continuous.comp
      continuous_subtypeVal).subtype_mk _⟩) rfl

omit [T2Space X] hskel in
theorem isIso_cellPairHom : IsIso (cellPairHom (C := C) (m := m) (b := b)) := by
  have : IsIso (TopPair.Hom.fst (cellPairHom (C := C) (m := m) (b := b))) :=
    (TopCat.isoOfHomeo (X := TopCat.of (MoorePathPullback (cellCube C m) b))
      (Y := TopCat.cellPullback (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1))
      cellPullbackHomeomorph).isIso_hom
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦
    ⟨⟨cellPullbackHomeomorph.symm y.val, ?_⟩,
      Subtype.ext (cellPullbackHomeomorph.apply_symm_apply y.val)⟩
  rw [Set.mem_preimage, MoorePathPullback.proj_apply, MoorePathPullback.point_def,
    ← norm_cubeHomeomorphClosedBall_eq_one_iff]
  exact (congrArg (fun v : closedBall (0 : Fin (m + 1 + 1) → ℝ) 1 ↦ ‖(v : Fin (m + 1 + 1) → ℝ)‖)
    ((cubeHomeomorphClosedBall (Fin (m + 1 + 1))).apply_symm_apply y.val.val.1.2)).trans
      y.property

omit hskel in
variable (C m) in
/-- The `(m + 2)`-skeleton `X^{(m+2)} = skeletonLT C (m + 3)`. -/
abbrev skel : Set X := skeletonLT C ((m + 1 + 1 + 1 : ℕ) : ℕ∞)

omit [Unique (cell C (m + 1 + 1))] in
/-- The point `b` lies in the `(m + 2)`-skeleton. -/
theorem mem_skel : b ∈ skel C m :=
  skeletonLT_mono (by exact_mod_cast Nat.le_succ _) (hskel.symm ▸ Set.mem_singleton b :
    b ∈ (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞) : Set X))

/-- The pair of consecutive preimages of skeleta of the based path fibration is the inner pair
`(P_b X|_{X^{(m+2)}}, Ω_b X)` of `loopTriple`. -/
def skeletonPairHom :
    TopCat.preimageSkeletonPair (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1) ⟶
      TopTriple.innerPair.obj (loopTriple X b (skel C m) (mem_skel hskel)) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.val.toMoorePath, x.val.source,
      (MoorePathFrom.endpoint_apply x.val).symm.trans ((Set.ext_iff.1 hskel _).1 x.property)⟩,
      continuous_induced_rng.2 (MoorePathFrom.continuous_toMoorePath.comp
        continuous_subtypeVal)⟩)
    (by
      ext x : 1
      exact Subtype.ext (MoorePathFrom.ext (MooreLoopSpace.toMoorePath_toMoorePathFrom _)))

omit [Unique (cell C (m + 1 + 1))] in
theorem isIso_skeletonPairHom : IsIso (skeletonPairHom hskel) := by
  have : IsIso (TopPair.Hom.fst (skeletonPairHom hskel)) :=
    ⟨⟨TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property⟩, by fun_prop⟩, by ext; rfl, by ext; rfl⟩⟩
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun ω ↦
    ⟨⟨MooreLoopSpace.toMoorePathFrom ω, ?_⟩,
      MooreLoopSpace.ext (MooreLoopSpace.toMoorePath_toMoorePathFrom ω)⟩
  rw [Set.mem_preimage, hskel]
  exact MooreLoopSpace.endpoint_toMoorePathFrom ω

/-- The projection of the pullback over the cell factors through the pullback over the disk of the
cell, the skeletal pair of the based path fibration and the inner pair of `loopTriple`. -/
theorem toPathFromLoopPair_eq :
    MoorePathPullback.toPathFromLoopPair (fun _ hd ↦ cellCube_of_mem_boundary hskel hd) =
      cellPairHom ≫ TopCat.cellPullbackPairMap (TopCat.ofHom (MoorePathFrom.endpoint X b)) C
        (m + 1 + 1) ≫ skeletonPairHom hskel ≫
          TopTriple.innerToTotal.app (loopTriple X b (skel C m) (mem_skel hskel)) :=
  TopPair.hom_ext_of_fst _ rfl

variable (k : Type) [CommRing k]

/-- **Over one cell, the classes of `(P_b X|_{X^{(m+2)}}, Ω_b X)` come from the cube**: in every
degree, the image of `H(P_b X|_{X^{(m+2)}}, Ω_b X)` in `H(P_b X, Ω_b X)` is the image of the
homology of the pullback over the characteristic cube of the cell, relative to its boundary.
From TauCeti's computation of the skeletal filtration of a Serre fibration over the cells
(`TauCeti.TopCat.isIso_singularHomologyMap_cellPullbackPairMap`). -/
theorem homologyMap_innerToTotal_mem_span (n : ℕ)
    (y : ((TopTriple.innerPair.obj (loopTriple X b (skel C m) (mem_skel hskel))).cubicalChainComplex
      k).homology n) :
    (homologyMap (TopPair.cubicalChainComplexMap k
      (TopTriple.innerToTotal.app (loopTriple X b (skel C m) (mem_skel hskel)))) n).hom y ∈
        Submodule.span k (⋃ _ : Unit, Set.range (homologyMap (TopPair.cubicalChainComplexMap k
          (MoorePathPullback.toPathFromLoopPair
            (fun _ hd ↦ cellCube_of_mem_boundary hskel hd))) n).hom) := by
  have hp := (MoorePathFrom.isHurewiczFibration_endpoint.{0} b).mem_serreFibrations
    (p := TopCat.ofHom (MoorePathFrom.endpoint X b))
  have := TopCat.isIso_singularHomologyMap_cellPullbackPairMap C hp k (m + 1 + 1) n
  have := isIso_cellPairHom (C := C) (m := m) (b := b)
  have := isIso_skeletonPairHom hskel
  have : IsIso (TopPair.singularHomologyMap (cellPairHom (C := C) (m := m) (b := b))
      (ModuleCat.of k k) n) :=
    (TopPair.singularHomologyMapIso (ModuleCat.of k k) (asIso cellPairHom) n).isIso_hom
  have : IsIso (TopPair.singularHomologyMap (skeletonPairHom hskel) (ModuleCat.of k k) n) :=
    (TopPair.singularHomologyMapIso (ModuleCat.of k k) (asIso (skeletonPairHom hskel)) n).isIso_hom
  have : IsIso (TopPair.singularHomologyMap (cellPairHom ≫ TopCat.cellPullbackPairMap
      (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1) ≫ skeletonPairHom hskel)
      (ModuleCat.of k k) n) := by
    rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
    infer_instance
  have := TopPair.isIso_homologyMap_cubicalChainComplexMap_of_isIso (k := k)
    (cellPairHom ≫ TopCat.cellPullbackPairMap (TopCat.ofHom (MoorePathFrom.endpoint X b)) C
      (m + 1 + 1) ≫ skeletonPairHom hskel) n
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (homologyMap
    (TopPair.cubicalChainComplexMap k (cellPairHom ≫ TopCat.cellPullbackPairMap
      (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1) ≫ skeletonPairHom hskel)) n)).2 y
  have key : (homologyMap (TopPair.cubicalChainComplexMap k (cellPairHom ≫
      TopCat.cellPullbackPairMap (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1) ≫
        skeletonPairHom hskel ≫
          TopTriple.innerToTotal.app (loopTriple X b (skel C m) (mem_skel hskel)))) n).hom w =
      (homologyMap (TopPair.cubicalChainComplexMap k
        (TopTriple.innerToTotal.app (loopTriple X b (skel C m) (mem_skel hskel)))) n).hom
        ((homologyMap (TopPair.cubicalChainComplexMap k (cellPairHom ≫ TopCat.cellPullbackPairMap
          (TopCat.ofHom (MoorePathFrom.endpoint X b)) C (m + 1 + 1) ≫ skeletonPairHom hskel))
            n).hom w) := by
    simp only [TopPair.cubicalChainComplexMap_comp, homologyMap_comp, ModuleCat.comp_apply]
  refine Submodule.subset_span (Set.mem_iUnion.2 ⟨(), w, ?_⟩)
  rw [toPathFromLoopPair_eq hskel]
  exact key

/-- **The kernel of the homology suspension over one cell.** Let `X` be a CW complex relative to
`D` whose `(m + 1)`-skeleton is the point `b` and which has exactly one `(m + 2)`-cell, with
characteristic cube `f` and a cube of Moore paths `τ` from `b` to the points of `f` (boundary
loops `y`). If the end point `H_{q+m+2}(P_b X, P_b X|_{X^{(m+2)}}) ⟶ H_{q+m+2}(X, X^{(m+2)})` is
injective, every class of `H_{q+m+1}(Ω_b X)` whose homology suspension vanishes lies in the span of
the products `z · y`, `z` of degree `q`. -/
theorem mem_boundaryLoopProducts_of_unique_cell (q : ℕ) (τ : C(Fin (m + 1 + 1) → I, MoorePath X))
    (h₀ : ∀ d, (τ d).source = b) (h₁ : ∀ d, (τ d).target = cellCube C m d)
    (hA₂ : Function.Injective (homologyMap (TopPair.cubicalChainComplexMap k
      (outerEndpoint X b (skel C m) (mem_skel hskel))) (q + (m + 1 + 1))).hom)
    (ξ : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).homology (q + (m + 1)))
    (hξ : (MoorePathFrom.cubicalHomologySuspension X b k (q + m)).hom ξ = 0) :
    ξ ∈ boundaryLoopProducts (J := Unit) (fun _ _ hd ↦ cellCube_of_mem_boundary hskel hd)
      (fun _ ↦ τ) (fun _ ↦ h₀) (fun _ ↦ h₁) k q :=
  mem_boundaryLoopProducts_of_triple (fun _ _ hd ↦ cellCube_of_mem_boundary hskel hd)
    (fun _ ↦ τ) (fun _ ↦ h₀) (fun _ ↦ h₁) k (skel C m) (mem_skel hskel) q
    (homologyMap_innerToTotal_mem_span hskel k _) hA₂ ξ hξ

end OneCell

/-! ### Above the cells: the end point over the higher skeleta -/

section Skeleta

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X} [RelCWComplex (univ : Set X) D]
  {b : X} {m : ℕ} (hbA : b ∈ skel (univ : Set X) m)

/-- The pair `(P_b X, P_b X|_{X^{(m+2)}})` is the pair of preimages of the whole complex and of
its `(m + 2)`-skeleton under the end point. -/
def outerToPreimage :
    TopTriple.outerPair.obj (loopTriple X b (skel (univ : Set X) m) hbA) ⟶
      TopPair.ofInclusion (X := TopCat.of (MoorePathFrom X b))
        (preimage_mono (f := TopCat.ofHom (MoorePathFrom.endpoint X b))
          (skeletonLT_mono (C := (univ : Set X)) (le_top : ((m + 1 + 1 + 1 : ℕ) : ℕ∞) ≤ ⊤))) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, by
      rw [Set.mem_preimage, RelCWComplex.skeletonLT_top]; exact Set.mem_univ _⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property⟩, by fun_prop⟩) (by ext; rfl)

/-- The pair `(X, X^{(m+2)})` is the pair of preimages under the identity. -/
def baseToPreimage :
    TopPair.ofSubset (X := TopCat.of X) (skel (univ : Set X) m) ⟶
      TopPair.ofInclusion (X := TopCat.of X) (preimage_mono (f := 𝟙 (TopCat.of X))
        (skeletonLT_mono (C := (univ : Set X)) (le_top : ((m + 1 + 1 + 1 : ℕ) : ℕ∞) ≤ ⊤))) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, by
      rw [Set.mem_preimage, RelCWComplex.skeletonLT_top]; exact Set.mem_univ _⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property⟩, by fun_prop⟩) (by ext; rfl)

theorem isIso_outerToPreimage : IsIso (outerToPreimage hbA) := by
  have : IsIso (TopPair.Hom.fst (outerToPreimage hbA)) :=
    ⟨⟨TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩, by ext; rfl, by ext; rfl⟩⟩
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ⟨⟨y.val, y.property⟩, rfl⟩

theorem isIso_baseToPreimage : IsIso (baseToPreimage (X := X) (D := D) (m := m)) := by
  have : IsIso (TopPair.Hom.fst (baseToPreimage (X := X) (D := D) (m := m))) :=
    ⟨⟨TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩, by ext; rfl, by ext; rfl⟩⟩
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ⟨⟨y.val, y.property⟩, rfl⟩

theorem outerEndpoint_comp_baseToPreimage :
    outerEndpoint X b _ hbA ≫ baseToPreimage (D := D) =
      outerToPreimage hbA ≫ TopCat.Hom.preimagePairMap
        (TopCat.ofHom (MoorePathFrom.endpoint X b)) (Category.comp_id _)
          (skeletonLT_mono (C := (univ : Set X)) (le_top : ((m + 1 + 1 + 1 : ℕ) : ℕ∞) ≤ ⊤)) :=
  TopPair.hom_ext_of_fst _ rfl

variable (k : Type) [CommRing k]

/-- **Above the cells of dimension `m + 2`, the end point is injective** on
`H_{q+m+2}(P_b X, P_b X|_{X^{(m+2)}}) ⟶ H_{q+m+2}(X, X^{(m+2)})` for `q ≤ m + 1`, if the fibres of
the end point are path-connected with no homology in the degrees `1, …, m`. From the comparison of
the skeletal filtrations (`AtlasOfSpheres.FibreHomology.isIso_complex_of_lt`). -/
theorem injective_outerEndpoint
    (hc : ∀ x, PathConnectedSpace (TopCat.ofHom (MoorePathFrom.endpoint X b) ⁻¹' {x}))
    (hz : ∀ x, ∀ q, q ≠ 0 → q < m + 1 → Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} k) q).obj (ModuleCat.of k k)).obj
        (TopCat.of (TopCat.ofHom (MoorePathFrom.endpoint X b) ⁻¹' {x}))))
    (q : ℕ) (hq : q < m + 1 + 1) :
    Function.Injective (homologyMap (TopPair.cubicalChainComplexMap k
      (outerEndpoint X b _ hbA)) (q + (m + 1 + 1))).hom := by
  have hp := (MoorePathFrom.isHurewiczFibration_endpoint.{0} b).mem_serreFibrations
    (p := TopCat.ofHom (MoorePathFrom.endpoint X b))
  have := FibreHomology.isIso_complex_of_lt (C := (univ : Set X)) (R := k) hp hc hz
    (m := m + 1) (by omega) (m + 1 + 1 + 1) (k := q + (m + 1 + 1)) (by omega)
  have := isIso_outerToPreimage hbA
  have := isIso_baseToPreimage (X := X) (D := D) (m := m)
  have : IsIso (TopPair.singularHomologyMap (outerToPreimage hbA) (ModuleCat.of k k)
      (q + (m + 1 + 1))) :=
    (TopPair.singularHomologyMapIso (ModuleCat.of k k) (asIso (outerToPreimage hbA)) _).isIso_hom
  have : IsIso (TopPair.singularHomologyMap (baseToPreimage (X := X) (D := D) (m := m))
      (ModuleCat.of k k) (q + (m + 1 + 1))) :=
    (TopPair.singularHomologyMapIso (ModuleCat.of k k) (asIso baseToPreimage) _).isIso_hom
  have : IsIso (TopPair.singularHomologyMap (outerEndpoint X b _ hbA) (ModuleCat.of k k)
      (q + (m + 1 + 1)) ≫ TopPair.singularHomologyMap (baseToPreimage (X := X) (D := D) (m := m))
        (ModuleCat.of k k) (q + (m + 1 + 1))) := by
    rw [← TopPair.singularHomologyMap_comp, outerEndpoint_comp_baseToPreimage,
      TopPair.singularHomologyMap_comp]
    infer_instance
  have := IsIso.of_isIso_comp_right (TopPair.singularHomologyMap (outerEndpoint X b _ hbA)
    (ModuleCat.of k k) (q + (m + 1 + 1))) (TopPair.singularHomologyMap
      (baseToPreimage (X := X) (D := D) (m := m)) (ModuleCat.of k k) (q + (m + 1 + 1)))
  have := TopPair.isIso_homologyMap_cubicalChainComplexMap_of_isIso (k := k)
    (outerEndpoint X b _ hbA) (q + (m + 1 + 1))
  exact (ConcreteCategory.bijective_of_isIso _).1

end Skeleta

/-! ### A CW complex with one cell in the first dimension -/

/-- **The kernel of the homology suspension of a CW complex with one cell in the first dimension
(Serre).** Let `X` be a CW complex relative to `D` whose `(m + 1)`-skeleton is the point `b` and
which has exactly one `(m + 2)`-cell, with characteristic cube `f`, a cube of Moore paths `τ` from
`b` to the points of `f`, and boundary loops `y`. Suppose the fibres of the end point
`P_b X → X` are path-connected without homology in the degrees `1, …, m` (as for `X`
`(m + 1)`-connected, where they are homotopy equivalent to `Ω_b X`). Then for `q ≤ m + 1`, every
class `ξ` of `H_{q+m+1}(Ω_b X)` whose homology suspension in `H_{q+m+2}(X, b)` vanishes lies in the
span of the products `z · y`, `z` of degree `q`. For `q = m + 1` this is exactness of
`H_{m+1}(Ω) ⟶ H_{2m+2}(Ω) ⟶ H_{2m+3}(X, b)` at the middle, the first map `z ↦ z · y`. -/
theorem mem_boundaryLoopProducts_of_relCWComplex {X : Type} [TopologicalSpace X] [T2Space X]
    {D : Set X} [RelCWComplex (univ : Set X) D] {b : X} {m : ℕ}
    [Unique (cell (univ : Set X) (m + 1 + 1))]
    (hskel : (skeletonLT (univ : Set X) ((m + 1 + 1 : ℕ) : ℕ∞) : Set X) = {b})
    (hc : ∀ x, PathConnectedSpace (TopCat.ofHom (MoorePathFrom.endpoint X b) ⁻¹' {x}))
    (k : Type) [CommRing k]
    (hz : ∀ x, ∀ q, q ≠ 0 → q < m + 1 → Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} k) q).obj (ModuleCat.of k k)).obj
        (TopCat.of (TopCat.ofHom (MoorePathFrom.endpoint X b) ⁻¹' {x}))))
    (q : ℕ) (hq : q < m + 1 + 1) (τ : C(Fin (m + 1 + 1) → I, MoorePath X))
    (h₀ : ∀ d, (τ d).source = b) (h₁ : ∀ d, (τ d).target = cellCube (univ : Set X) m d)
    (ξ : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).homology (q + (m + 1)))
    (hξ : (MoorePathFrom.cubicalHomologySuspension X b k (q + m)).hom ξ = 0) :
    ξ ∈ boundaryLoopProducts (J := Unit) (fun _ _ hd ↦ cellCube_of_mem_boundary hskel hd)
      (fun _ ↦ τ) (fun _ ↦ h₀) (fun _ ↦ h₁) k q :=
  mem_boundaryLoopProducts_of_unique_cell hskel k q τ h₀ h₁
    (injective_outerEndpoint (mem_skel hskel) k hc hz q hq) ξ hξ

end AtlasOfSpheres.SuspensionKernel
