import AtlasOfSpheres.Theory.Classical.CoverModel

/-!
# The homology of the paths into the first cells, and of the model of `S³⟨3⟩`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `X` be a CW complex relative to `D` whose `(m + 1)`-skeleton is the point `b`, and let
`A = X^{(m+2)}` be its `(m + 2)`-skeleton. The Moore paths from `b` that end in `A`
(`AtlasOfSpheres.SuspensionKernel.pathsInto`) contain the loops `Ω = Ω_b X`. Their homology in
degree `q + m + 1` (`q = p + 1`) vanishes as soon as

* `H_p(Ω) = 0`, and
* every class of `H_{q+m+1}(Ω)` is a sum of Pontryagin products `z · y_j`, `z` of degree `q`, with
  the boundary loops `y_j` of the `(m + 2)`-cells

(`isZero_homology_pathsInto`). Proof, by the exact sequence of the pair `(P_b X|_A, Ω)`:

* the relative homology `H_{q+m+1}(P_b X|_A, Ω)` is a sum of the relative homologies of the
  pullbacks of the path fibration over the cubes of the cells (TauCeti's computation of the skeletal
  filtration of a Serre fibration, as in `SuspensionKernel.homologyMap_innerToTotal_mem_span`), and
  each of these is `H_p(Ω) = 0` (`TauCeti.MoorePathPullback.cubicalHomologyCubeBoundaryEquiv`); so
  every class of the paths into `A` comes from `Ω`;
* each product `z · y_j` is, up to sign, the Wang map of the cube `j` applied to `[z]`
  (`TauCeti.MoorePathPullback.wangMap_homologyπ`), the connecting morphism of the pair `(P_b X, Ω)`
  applied to a class from the cube; that class factors through `(P_b X|_A, Ω)`, the connecting
  morphisms of the two pairs agree on it (`cubicalHomologyδ_naturality`), and the image of a
  connecting morphism dies in `P_b X|_A`.

For the model of `S³⟨3⟩` (`AtlasOfSpheres.CoverModel.model`: the Moore paths in `K` from the pole
ending in `S³`, the `4`-skeleton of `K = K(ℤ, 3)`, whose `2`-skeleton is the pole) this gives
`H₆(model; 𝔽₂) = 0` from two facts about `F = Ω K` (`isZero_homology_six_model_of`):
`H₃(F; 𝔽₂) = 0`, and `H₆(F; 𝔽₂)` is spanned by the products `z · y`, `z ∈ H₄(F; 𝔽₂)`, with `y` the
boundary loops of the `3`-cell. So `π₅(S³) ≠ 0` follows from these two facts
(`not_subsingleton_spherePi_three_five_of`).

## Main results

* `AtlasOfSpheres.CoverHomology.cubicalHomologyδ_naturality`: the connecting morphism of cubical
  homology is natural in the pair.
* `AtlasOfSpheres.CoverHomology.isZero_homology_innerPair`: the relative homology of the paths into
  the `(m + 2)`-skeleton vanishes where that of the cubes of the cells does.
* `AtlasOfSpheres.CoverHomology.isZero_homology_pathsInto`: the homology of the paths into the
  `(m + 2)`-skeleton from the two facts about the loops.
* `AtlasOfSpheres.CoverHomology.isZero_homology_six_model_of`: `H₆(model; 𝔽₂) = 0` from the two
  facts about `Ω K`.
* `AtlasOfSpheres.CoverHomology.not_subsingleton_spherePi_three_five_of`: `π₅(S³) ≠ 0` from them.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter IV.
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex Topology Set Topology.RelCWComplex
open scoped unitInterval

namespace AtlasOfSpheres.CoverHomology

open TauCeti SuspensionKernel

variable (k : Type) [CommRing k]

/-! ### Naturality of the connecting morphism -/

/-- **The connecting morphism of cubical homology is natural** in the pair: for a map of pairs
`φ : (X, A) ⟶ (Y, B)`, `δ ∘ φ_* = (φ|_A)_* ∘ δ`. -/
theorem cubicalHomologyδ_naturality {P Q : TopPair.{0}} (φ : P ⟶ Q) (n m : ℕ) (h : m + 1 = n) :
    P.cubicalHomologyδ k n m h ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopPair.Hom.snd φ)) m =
      homologyMap (TopPair.cubicalChainComplexMap k φ) n ≫ Q.cubicalHomologyδ k n m h := by
  let ψ : P.cubicalChainComplexShortComplex k ⟶ Q.cubicalChainComplexShortComplex k :=
    { τ₁ := (normalizedCubicalChainComplex k).map (TopPair.Hom.snd φ)
      τ₂ := (normalizedCubicalChainComplex k).map (TopPair.Hom.fst φ)
      τ₃ := TopPair.cubicalChainComplexMap k φ
      comm₁₂ := by
        dsimp
        rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]
      comm₂₃ := (TopPair.π_cubicalChainComplexMap k φ).symm }
  exact HomologySequence.δ_naturality ψ (TopPair.shortExact_cubicalChainComplexShortComplex k P)
    (TopPair.shortExact_cubicalChainComplexShortComplex k Q) n m h

/-! ### The paths into the first cells -/

section Cells

variable {X : Type} [TopologicalSpace X] [T2Space X] {b : X} {C D : Set X} [RelCWComplex C D]
  {m : ℕ} (hskel : (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞) : Set X) = {b})
include hskel

/-- The pullback over the disks of the `(m + 2)`-cells, relative to the spheres, computes the
relative homology of the paths into the `(m + 2)`-skeleton (TauCeti's skeletal filtration of a Serre
fibration). -/
theorem isIso_homologyMap_cellsToInner (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k (cellsToInner hskel)) n) := by
  have hp := (MoorePathFrom.isHurewiczFibration_endpoint.{0} b).mem_serreFibrations
    (p := TopCat.ofHom (MoorePathFrom.endpoint X b))
  have := TopCat.isIso_singularHomologyMap_cellPullbackPairMap C hp k (m + 1 + 1) n
  have := isIso_sigmaPairHom (b := b) (C := C) (m + 1 + 1)
  have := isIso_skeletonPairHom hskel
  have : IsIso (TopPair.singularHomologyMap (sigmaPairHom b C (m + 1 + 1))
      (ModuleCat.of k k) n) :=
    (TopPair.singularHomologyMapIso (ModuleCat.of k k) (asIso (sigmaPairHom b C _)) n).isIso_hom
  have : IsIso (TopPair.singularHomologyMap (skeletonPairHom hskel) (ModuleCat.of k k) n) :=
    (TopPair.singularHomologyMapIso (ModuleCat.of k k) (asIso (skeletonPairHom hskel)) n).isIso_hom
  have : IsIso (TopPair.singularHomologyMap (cellsToInner hskel) (ModuleCat.of k k) n) := by
    rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
    infer_instance
  exact TopPair.isIso_homologyMap_cubicalChainComplexMap_of_isIso (k := k) (cellsToInner hskel) n

/-- **The relative homology of the paths into the `(m + 2)`-skeleton vanishes where that of the
cubes of the cells does**: `H_n(P_b X|_{X^{(m+2)}}, Ω_b X)` is a sum of the homologies of the
pullbacks of the path fibration over the characteristic cubes of the `(m + 2)`-cells, relative to
their boundaries. -/
theorem isZero_homology_innerPair (n : ℕ)
    (h : ∀ j : cell C (m + 1 + 1),
      IsZero (((cellCubePathPullbackPair b C (m + 1 + 1) j).cubicalChainComplex k).homology n)) :
    IsZero (((TopTriple.innerPair.obj
      (loopTriple X b (skel C m) (mem_skel hskel))).cubicalChainComplex k).homology n) := by
  have := isIso_homologyMap_cellsToInner k hskel n
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun y y' ↦ ?_⟩
  suffices hy : ∀ y : ((TopTriple.innerPair.obj (loopTriple X b (skel C m)
      (mem_skel hskel))).cubicalChainComplex k).homology n, y = 0 by rw [hy y, hy y']
  intro y
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (homologyMap
    (TopPair.cubicalChainComplexMap k (cellsToInner hskel)) n)).2 y
  have hw := (Submodule.span_le (p := ⊥)).2 (fun z hz ↦ ?_)
    (mem_span_range_of_isColimit (TopPair.isColimitCofanCubicalHomologyOfIsColimit k
      (isColimitCofanCellCubePathPullbackPairι b C (m + 1 + 1)) n) w)
  · rw [(Submodule.mem_bot k).1 hw, map_zero]
  · obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.1 hz
    rw [show v = 0 from (ModuleCat.isZero_iff_subsingleton.1 (h j)).elim v 0, map_zero]
    exact Submodule.zero_mem _

variable (τ : cell C (m + 1 + 1) → C(Fin (m + 1 + 1) → I, MoorePath X))
  (h₀ : ∀ j d, (τ j d).source = b) (h₁ : ∀ j d, (τ j d).target = TauCeti.cellCube C _ j d)

/-- **The Wang map of a cell is the connecting morphism of the paths into the
`(m + 2)`-skeleton**: the class from the cube of the cell factors through
`(P_b X|_{X^{(m+2)}}, Ω_b X)`, and the connecting morphisms of this pair and of `(P_b X, Ω_b X)`
agree on it (`cubicalHomologyδ_naturality`). -/
theorem wangMap_eq_cubicalHomologyδ (j : cell C (m + 1 + 1)) (q : ℕ)
    (w : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homology q) :
    MoorePathPullback.wangMap (fun _ hd ↦ cellCube_of_mem_boundary hskel j hd) (τ j)
      (h₀ j) (h₁ j) k q w = ((TopTriple.innerPair.obj (loopTriple X b (skel C m)
        (mem_skel hskel))).cubicalHomologyδ k (q + (m + 1 + 1)) (q + (m + 1))).hom
          ((homologyMap (TopPair.cubicalChainComplexMap k
            (cellCubePathPullbackPairι b C (m + 1 + 1) j ≫ cellsToInner hskel))
              (q + (m + 1 + 1))).hom
            (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (τ j) (h₀ j) (h₁ j) k q w)) := by
  set T := loopTriple X b (skel C m) (mem_skel hskel)
  set v := (homologyMap (TopPair.cubicalChainComplexMap k
    (cellCubePathPullbackPairι b C (m + 1 + 1) j ≫ cellsToInner hskel)) (q + (m + 1 + 1))).hom
      (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (τ j) (h₀ j) (h₁ j) k q w)
  have hnat := ConcreteCategory.congr_hom (cubicalHomologyδ_naturality k
    (TopTriple.innerToTotal.app T) (q + (m + 1 + 1)) (q + (m + 1)) (by omega)) v
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hnat
  have hid : homologyMap ((normalizedCubicalChainComplex k).map
      (TopPair.Hom.snd (TopTriple.innerToTotal.app T))) (q + (m + 1)) = 𝟙 _ := by
    change homologyMap ((normalizedCubicalChainComplex k).map (𝟙 _)) (q + (m + 1)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, homologyMap_id]
  rw [hid, ModuleCat.id_apply] at hnat
  have hfac : homologyMap (TopPair.cubicalChainComplexMap k (MoorePathPullback.toPathFromLoopPair
      (fun _ hd ↦ cellCube_of_mem_boundary hskel j hd))) (q + (m + 1 + 1)) =
        homologyMap (TopPair.cubicalChainComplexMap k
          (cellCubePathPullbackPairι b C (m + 1 + 1) j ≫ cellsToInner hskel)) (q + (m + 1 + 1)) ≫
          homologyMap (TopPair.cubicalChainComplexMap k (TopTriple.innerToTotal.app T))
            (q + (m + 1 + 1)) := by
    rw [← homologyMap_comp, ← TopPair.cubicalChainComplexMap_comp]
    exact congrArg (homologyMap · _) (congrArg _ (TopPair.hom_ext_of_fst _ rfl))
  rw [hnat, MoorePathPullback.wangMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, hfac]
  rfl

/-- **The Wang map of a cell dies in the paths into the `(m + 2)`-skeleton**: it is the connecting
morphism of `(P_b X|_{X^{(m+2)}}, Ω_b X)` (`wangMap_eq_cubicalHomologyδ`), whose image dies in
`P_b X|_{X^{(m+2)}}`. -/
theorem wangMap_mem_ker (j : cell C (m + 1 + 1)) (q : ℕ)
    (w : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homology q) :
    (homologyMap ((normalizedCubicalChainComplex k).map
      (TopTriple.innerPair.obj (loopTriple X b (skel C m) (mem_skel hskel))).map) (q + (m + 1))).hom
        (MoorePathPullback.wangMap (fun _ hd ↦ cellCube_of_mem_boundary hskel j hd) (τ j) (h₀ j)
          (h₁ j) k q w) = 0 := by
  rw [wangMap_eq_cubicalHomologyδ k hskel τ h₀ h₁ j q w]
  exact ConcreteCategory.congr_hom ((TopTriple.innerPair.obj (loopTriple X b (skel C m)
    (mem_skel hskel))).cubicalHomologyδ_comp k (q + (m + 1 + 1)) (q + (m + 1))) _

/-- **Where the paths into the `(m + 2)`-skeleton have no homology, the products span the homology
of the loops**: if `H_{q+m+1}(P_b X|_{X^{(m+2)}}) = 0`, every class of `H_{q+m+1}(Ω_b X)` is a sum
of products `z · y_j`, `z` of degree `q`. It is the image of a class of
`H_{q+m+2}(P_b X|_{X^{(m+2)}}, Ω_b X)` under the connecting morphism; that class is a sum of classes
from the cubes of the cells, and the connecting morphism sends these to values of the Wang maps
(`wangMap_eq_cubicalHomologyδ`). -/
theorem mem_boundaryLoopProducts_of_isZero (q : ℕ)
    (h : IsZero (((normalizedCubicalChainComplex k).obj
      (TopCat.of (pathsInto X b (skel C m)))).homology (q + (m + 1))))
    (ξ : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).homology (q + (m + 1))) :
    ξ ∈ boundaryLoopProducts (fun j _ hd ↦ cellCube_of_mem_boundary hskel j hd) τ h₀ h₁ k q := by
  set P := TopTriple.innerPair.obj (loopTriple X b (skel C m) (mem_skel hskel))
  obtain ⟨w, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (P.cubicalHomology_exact_subspace k (q + (m + 1 + 1)) (q + (m + 1))) ξ
    ((ModuleCat.isZero_iff_subsingleton.1 h).elim _ _)
  have := isIso_homologyMap_cellsToInner k hskel (q + (m + 1 + 1))
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (homologyMap
    (TopPair.cubicalChainComplexMap k (cellsToInner hskel)) (q + (m + 1 + 1)))).2 w
  refine (Submodule.span_le (p := (boundaryLoopProducts
    (fun j _ hd ↦ cellCube_of_mem_boundary hskel j hd) τ h₀ h₁ k q).comap
      ((P.cubicalHomologyδ k (q + (m + 1 + 1)) (q + (m + 1))).hom ∘ₗ
        (homologyMap (TopPair.cubicalChainComplexMap k (cellsToInner hskel))
          (q + (m + 1 + 1))).hom))).2 (fun z hz ↦ ?_)
    (mem_span_range_of_isColimit (TopPair.isColimitCofanCubicalHomologyOfIsColimit k
      (isColimitCofanCellCubePathPullbackPairι b C (m + 1 + 1)) (q + (m + 1 + 1))) w)
  obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.1 hz
  obtain ⟨u, rfl⟩ := (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (τ j) (h₀ j) (h₁ j) k
    q).surjective v
  have hW := wangMap_mem_boundaryLoopProducts (fun j _ hd ↦ cellCube_of_mem_boundary hskel j hd) τ
    h₀ h₁ k j q u
  rw [wangMap_eq_cubicalHomologyδ k hskel τ h₀ h₁ j q u] at hW
  rw [TopPair.cubicalChainComplexMap_comp, homologyMap_comp, ModuleCat.hom_comp] at hW
  exact hW

/-- **The homology of the paths into the `(m + 2)`-skeleton (Serre).** Let `X` be a CW complex
relative to `D` whose `(m + 1)`-skeleton is the point `b`, with characteristic cubes `f_j` of its
`(m + 2)`-cells, cubes of Moore paths `τ_j` from `b` to the points of `f_j`, and boundary loops
`y_j`. If `H_p(Ω_b X) = 0` and `H_{p+1+m+1}(Ω_b X)` is spanned by the products `z · y_j`, `z` of
degree `p + 1`, then the Moore paths from `b` ending in `X^{(m+2)}` have no homology in degree
`p + 1 + m + 1`. -/
theorem isZero_homology_pathsInto (p : ℕ)
    (hp : IsZero (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace X b))).homology p))
    (hspan : ∀ ξ : ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace X b))).homology (p + 1 + (m + 1)),
      ξ ∈ boundaryLoopProducts (fun j _ hd ↦ cellCube_of_mem_boundary hskel j hd) τ h₀ h₁ k
        (p + 1)) :
    IsZero (((normalizedCubicalChainComplex k).obj
      (TopCat.of (pathsInto X b (skel C m)))).homology (p + 1 + (m + 1))) := by
  set P := TopTriple.innerPair.obj (loopTriple X b (skel C m) (mem_skel hskel))
  have hrel : IsZero ((P.cubicalChainComplex k).homology (p + 1 + (m + 1))) := by
    have e : p + 1 + (m + 1) = p + (m + 1 + 1) := by omega
    rw [e]
    refine isZero_homology_innerPair k hskel _ fun j ↦ ModuleCat.isZero_iff_subsingleton.2 ?_
    have := ModuleCat.isZero_iff_subsingleton.1 hp
    exact (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (τ j) (h₀ j) (h₁ j) k
      p).toEquiv.symm.subsingleton
  have hkill : ∀ ξ, ξ ∈ boundaryLoopProducts (fun j _ hd ↦ cellCube_of_mem_boundary hskel j hd)
      τ h₀ h₁ k (p + 1) → (homologyMap ((normalizedCubicalChainComplex k).map P.map)
        (p + 1 + (m + 1))).hom ξ = 0 := by
    intro ξ hξ
    refine (Submodule.span_le (p := LinearMap.ker (homologyMap
      ((normalizedCubicalChainComplex k).map P.map) (p + 1 + (m + 1))).hom)).2 ?_ hξ
    rintro _ hg
    obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.1 hg
    have hW := wangMap_mem_ker k hskel τ h₀ h₁ j (p + 1)
      ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homologyπ
        (p + 1)).hom z)
    rw [MoorePathPullback.wangMap_homologyπ, map_smul] at hW
    have hu : ((-1 : k) ^ (p + 1)) * (-1 : k) ^ (p + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h2 := congrArg (((-1 : k) ^ (p + 1)) • ·) hW
    simp only [smul_smul, hu, one_smul, smul_zero] at h2
    exact h2
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun x x' ↦ ?_⟩
  suffices hx : ∀ x : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (pathsInto X b (skel C m)))).homology (p + 1 + (m + 1)), x = 0 by
    rw [hx x, hx x']
  intro x
  obtain ⟨ξ, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (P.cubicalHomology_exact_space k (p + 1 + (m + 1))) x
    ((ModuleCat.isZero_iff_subsingleton.1 hrel).elim _ _)
  exact hkill ξ (hspan ξ)

end Cells

/-! ### The model of `S³⟨3⟩` -/

section Model

open CoverModel

attribute [local instance] CoverModel.s3CWComplex CoverModel.kCWComplex

/-- `K` is path-connected: its `2`-skeleton is a point. -/
theorem pathConnectedSpace_K : PathConnectedSpace K :=
  (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (j pole)).2
    (subsingleton_homotopyGroup_of_skeletonLT_eq skeletonLT_three 0 (by omega))

/-- A path from the pole to the centre of each `3`-cell of `K`. -/
def centrePath (c : cell (univ : Set K) (1 + 1 + 1)) :
    MoorePathBetween K (j pole) (map (C := (univ : Set K)) (1 + 1 + 1) c 0) :=
  let _ := pathConnectedSpace_K
  let p := PathConnectedSpace.somePath (j pole) (map (C := (univ : Set K)) (1 + 1 + 1) c 0)
  ⟨p.toMoorePath, p.source_toMoorePath, p.target_toMoorePath⟩

/-- The cube of Moore paths from the pole to the points of the characteristic cube of a `3`-cell
of `K`: the path to the centre, followed by the radial paths of the cell. -/
abbrev tau (c : cell (univ : Set K) (1 + 1 + 1)) : C(Fin (1 + 1 + 1) → I, MoorePath K) :=
  cellCubeRadialPaths centrePath c

/-- The radial paths `tau` start at the pole. -/
theorem source_tau (c : cell (univ : Set K) (1 + 1 + 1)) (d : Fin (1 + 1 + 1) → I) :
    (tau c d).source = j pole :=
  source_cellCubeRadialPaths centrePath c d

/-- The radial paths `tau` end at the cube of the cell. -/
theorem target_tau (c : cell (univ : Set K) (1 + 1 + 1)) (d : Fin (1 + 1 + 1) → I) :
    (tau c d).target = TauCeti.cellCube (univ : Set K) _ c d :=
  target_cellCubeRadialPaths centrePath c d

/-- The span of the products `z · y`, `z ∈ H₄(Ω K; 𝔽₂)`, with `y` the boundary loops of the
`3`-cells of `K` (there is one), in `H₆(Ω K; 𝔽₂)`. -/
abbrev productsSix :
    Submodule (ZMod 2) (((normalizedCubicalChainComplex (ZMod 2)).obj
      (TopCat.of (MooreLoopSpace K (j pole)))).homology (3 + 1 + (1 + 1))) :=
  boundaryLoopProducts (fun c _ hd ↦ cellCube_of_mem_boundary skeletonLT_three c hd) tau source_tau
    target_tau (ZMod 2) (3 + 1)

/-- **`H₆(S³⟨3⟩; 𝔽₂) = 0`, for the model, from two facts about `F = Ω K`**: `H₃(F; 𝔽₂) = 0`, and
`H₆(F; 𝔽₂)` is spanned by the products `z · y`, `z ∈ H₄(F; 𝔽₂)`, with `y` the boundary loops of the
`3`-cell of `K`. The model is the space of Moore paths from the pole into the `4`-skeleton `S³` of
`K`, whose `2`-skeleton is the pole (`isZero_homology_pathsInto`). -/
theorem isZero_homology_six_model_of
    (h₃ : IsZero (LoopCup.Hom' (ZMod 2) 3 (TopCat.of (MooreLoopSpace K (j pole)))))
    (h₆ : productsSix = ⊤) :
    IsZero (LoopCup.Hom' (ZMod 2) 6 (TopCat.of model)) := by
  have h := isZero_homology_pathsInto (ZMod 2) skeletonLT_three tau source_tau target_tau 3
    (h₃.of_iso (singularCubicalHomologyIso (ZMod 2) _ 3).symm) fun ξ ↦ by
      change ξ ∈ productsSix
      rw [h₆]; exact Submodule.mem_top
  rw [show skel (univ : Set K) 1 = range j from skeletonLT_four] at h
  exact h.of_iso (singularCubicalHomologyIso (ZMod 2) (TopCat.of model) 6)

/-- **`π₅(S³) ≠ 0` from two facts about `F = Ω K(ℤ, 3)`**: `H₃(F; 𝔽₂) = 0`, and `H₆(F; 𝔽₂)` is
spanned by the products `z · y`, `z ∈ H₄(F; 𝔽₂)`, with `y` the boundary loops of the `3`-cell of
`K` (`isZero_homology_six_model_of`,
`CoverModel.not_subsingleton_spherePi_three_five_of_isZero_model`). -/
theorem not_subsingleton_spherePi_three_five_of
    (h₃ : IsZero (LoopCup.Hom' (ZMod 2) 3 (TopCat.of (MooreLoopSpace K (j pole)))))
    (h₆ : productsSix = ⊤) :
    ¬ Subsingleton (SpherePi 3 5) :=
  not_subsingleton_spherePi_three_five_of_isZero_model (isZero_homology_six_model_of h₃ h₆)

end Model

end AtlasOfSpheres.CoverHomology
