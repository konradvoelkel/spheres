import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Suspension
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Wang
import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision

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

For `X` that is `(m + 1)`-connected, with a CW structure whose cells of positive dimension below
`m + 2` are absent and whose `(m + 2)`-cells are the `f_j`, the hypothesis holds in degree
`q = m + 1`: that is the content of the exact sequence
`H_{m+1}(Ω) ⊗ H_{m+1}(Ω) ⟶ H_{2m+2}(Ω) ⟶ H_{2m+3}(X) ⟶ 0`, the first unstable homology of a loop
space.

## Main definitions

* `AtlasOfSpheres.SuspensionKernel.boundaryLoopProducts`: the span of the products `z · y_j`.

## Main results

* `AtlasOfSpheres.SuspensionKernel.wangMap_mem_boundaryLoopProducts`: the Wang map of each cube
  lands in that span.
* `AtlasOfSpheres.SuspensionKernel.mem_boundaryLoopProducts_of_cubicalHomologySuspension_eq_zero`:
  the kernel of the homology suspension lies in that span, given the hypothesis on
  `(P_b X, Ω_b X)`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter IV.
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
* R. Bott, H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
-/

noncomputable section

open CategoryTheory HomologicalComplex Topology
open scoped unitInterval

namespace AtlasOfSpheres.SuspensionKernel

open TauCeti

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

end AtlasOfSpheres.SuspensionKernel
