import AtlasOfSpheres.Theory.Classical.FirstUnstable
import AtlasOfSpheres.Theory.Classical.FirstStem
import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
import TauCeti.Geometry.Sphere.Connected

/-!
# `π₅(S³)` from the homology of the `3`-connected cover

Let `Y = S³⟨3⟩` be the `3`-connected cover of `S³` (`TauCeti.nConnectedCover 3`). If
`H₆(Y; 𝔽₂) = 0`, then `π₅(S³) ≠ 0` (`not_subsingleton_spherePi_three_five_of_isZero`). This is the
assembly of route (a) of the second stem: the first unstable step (`FirstUnstable`) for the loops
`Ω_y Y`, which are `2`-connected with `π₄(Ω_y Y) ≅ π₅(Y) ≅ π₅(S³)`. Its two hypotheses there:

* `H₃(Ω_y Y; 𝔽₂) ≠ 0` (`not_isZero_homology_three_loops`): by the Hurewicz theorem
  `H₃(Ω_y Y; ℤ) ≅ π₃(Ω_y Y) ≅ π₄(Y) ≅ π₄(S³) ≅ ℤ/2`, and a nonzero class of a group of order two is
  not twice a class, so it does not vanish modulo two.
* `H₅(Ω_y Y; 𝔽₂) = 0` (`isZero_homology_five_loops_of_isZero_six`): its homology suspension lands
  in `H₆(Y, y) ≅ H₆(Y) = 0`, and the kernel of the suspension in this degree consists of products
  `z · y_j` with `z` of degree two (`SuspensionKernel.exists_mem_boundaryLoopProducts`), which
  vanish since `H₂(Ω_y Y) = 0`.

That `H₆(Y; 𝔽₂) = 0` (in fact `H₆(Y; ℤ) ≅ ℤ/3`, Serre) is proved in `CoverHomology` and
`CoverProducts`, by the Wang map of the `3`-cell of `S³` in a `K(ℤ, 3)`; there is
`CoverProducts.not_subsingleton_spherePi_three_five`.

## Main results

* `not_isZero_homology_three_loops`, `isZero_homology_five_loops_of_isZero_six`: the two facts
  about the loops of a `3`-connected space, for any such space.
* `not_subsingleton_spherePi_three_five_of_isZero`: `π₅(S³) ≠ 0` if `H₆(S³⟨3⟩; 𝔽₂) = 0`.

No source was read for this file; the argument is Serre's.
-/

open CategoryTheory MonoidalCategory Limits TauCeti AlgebraicTopology HomotopyGroup

open AtlasOfSpheres.LoopCup AtlasOfSpheres.SuspensionKernel AtlasOfSpheres.SphericalProducts

namespace AtlasOfSpheres.CoverOfSphere

variable {X : Type} [TopologicalSpace X] (b : X)

/-- The Moore loops on a space with `π_j` trivial for `j ≤ c + 1` have `π_j` trivial for `j ≤ c`, at
the constant loop. -/
lemma subsingleton_homotopyGroup_mooreLoopSpace {c : ℕ}
    (hX : ∀ j ≤ c + 1, Subsingleton (HomotopyGroup (Fin j) X b)) :
    ∀ j ≤ c, Subsingleton (HomotopyGroup (Fin j) (MooreLoopSpace X b) 1) := by
  have : PathConnectedSpace (MooreLoopSpace X b) :=
    (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 b).2 (hX 1 (by omega))
  intro j hj
  rcases j with _ | j
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero 1).1 this
  · exact (MooreLoopSpace.homotopyGroupMulEquiv b j).toEquiv.subsingleton_congr.2
      (hX (j + 2) (by omega))

/-- **`H₃(Ω_b X; 𝔽₂) ≠ 0`** for a `3`-connected space `X` with `π₄(X) ≅ ℤ/2`: the Hurewicz theorem
gives `H₃(Ω_b X; ℤ) ≅ π₃(Ω_b X) ≅ π₄(X) ≅ ℤ/2`, and a nonzero class of a group of order two is not
twice a class, so its reduction modulo two is not zero
(`TopCat.ker_singularHomologyReductionModTwo`). -/
theorem not_isZero_homology_three_loops
    (hX : ∀ j ≤ 3, Subsingleton (HomotopyGroup (Fin j) X b))
    (e : Additive (HomotopyGroup (Fin 4) X b) ≃+ ZMod 2) :
    ¬ IsZero (Hom' (ZMod 2) 3 (TopCat.of (MooreLoopSpace X b))) := by
  have hΩ : ∀ j < 1 + 2, Subsingleton (HomotopyGroup (Fin j) (MooreLoopSpace X b) 1) :=
    fun j hj ↦ subsingleton_homotopyGroup_mooreLoopSpace b (c := 2) hX j (by omega)
  -- `H₃(Ω_b X; ℤ) ≅ ℤ/2`
  let ψ := (hurewiczAddEquiv hΩ).symm.trans
    ((MulEquiv.toAdditive (MooreLoopSpace.homotopyGroupMulEquiv b 2)).trans e)
  let a := ψ.symm 1
  intro h
  have h0 : (TopCat.of (MooreLoopSpace X b)).singularHomologyReductionModTwo (1 + 2) a = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1 h).elim _ _
  have hmem : a ∈ ((TopCat.of (MooreLoopSpace X b)).singularHomologyReductionModTwo
      (1 + 2)).ker := h0
  rw [TopCat.ker_singularHomologyReductionModTwo] at hmem
  obtain ⟨u, hu⟩ := hmem
  rw [LinearMap.lsmul_apply, two_smul] at hu
  have h1 : ψ a = ψ u + ψ u := by rw [← map_add, hu]
  rw [AddEquiv.apply_symm_apply] at h1
  revert h1
  generalize ψ u = t
  fin_cases t <;> decide

/-- **`H₅(Ω_b X; k) = 0` when `H₆(X; k) = 0`**, for a `3`-connected space `X`: the homology
suspension of a class of `H₅(Ω_b X)` lies in `H₆(X, b) ≅ H₆(X) = 0`, so the class is a sum of
products `z · y_j` with `z` of degree two (`SuspensionKernel.exists_mem_boundaryLoopProducts`),
and these vanish because `H₂(Ω_b X) = 0`. -/
theorem isZero_homology_five_loops_of_isZero_six (k : Type) [CommRing k]
    (hX : ∀ j ≤ 3, Subsingleton (HomotopyGroup (Fin j) X b))
    (h₆ : IsZero (Hom' k 6 (TopCat.of X))) :
    IsZero (Hom' k 5 (TopCat.of (MooreLoopSpace X b))) := by
  let G := TopCat.of (MooreLoopSpace X b)
  obtain ⟨J, f, hf, τ, h₀, h₁, H⟩ :=
    exists_mem_boundaryLoopProducts (m := 2) (fun j hj ↦ hX j (by omega)) k
  have hZ := isZero_cubicalHomology_ofSubset_singleton b k 4 h₆
  have hΩ : ∀ j < 3, Subsingleton (HomotopyGroup (Fin j) (MooreLoopSpace X b) 1) :=
    fun j hj ↦ subsingleton_homotopyGroup_mooreLoopSpace b (c := 2) hX j (by omega)
  have h₂ : IsZero (Hom' k 2 G) :=
    isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := G) (x := 1) hΩ k
      two_ne_zero (by norm_num)
  let ι := singularCubicalHomologyIso k G (2 + (2 + 1))
  -- the products with a class of degree two vanish
  have hbot : boundaryLoopProducts hf τ h₀ h₁ k 2 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ ?_
    refine Submodule.span_induction (p := fun ξ _ ↦ ξ = 0) ?_ rfl ?_ ?_ hξ
    · intro x hx
      obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.1 hx
      let g := ((normalizedCubicalChainComplex k).obj G).homologyπ (2 + (2 + 1))
        (NormalizedCubicalChain.mulCycles k z
          (MoorePathPullback.boundaryLoopCycle (hf j) (τ j) (h₀ j) (h₁ j) k))
      have hg : ι.inv g = 0 := by
        change (singularCubicalHomologyIso k G (2 + (2 + 1))).inv
          (((normalizedCubicalChainComplex k).obj G).homologyπ (2 + (2 + 1))
            (NormalizedCubicalChain.mulCycles k z
              (MoorePathPullback.boundaryLoopCycle (hf j) (τ j) (h₀ j) (h₁ j) k))) = 0
        rw [homologyπ_mulCycles k z]
        have hs : Subsingleton (Hom' k 2 G) := ModuleCat.isZero_iff_subsingleton.1 h₂
        have h0 : ∀ t y, TopCat.pontryaginMul k G 2 (2 + 1) (2 + (2 + 1)) rfl t y = 0 := by
          intro t y
          rw [Subsingleton.elim t 0, map_zero, LinearMap.zero_apply]
        exact h0 _ _
      have e : ι.hom (ι.inv g) = g := ConcreteCategory.congr_hom ι.inv_hom_id g
      rw [hg, map_zero] at e
      exact e.symm
    · intro x y _ _ hx hy; rw [hx, hy, add_zero]
    · intro r x _ hx; rw [hx, smul_zero]
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun w w' ↦ ?_⟩
  suffices hw : ∀ w : Hom' k 5 G, w = 0 by rw [hw w, hw w']
  intro w
  have hξ := H 2 (by omega) (ι.hom w)
    (by rw [hZ.eq_of_tgt (MoorePathFrom.cubicalHomologySuspension X b k (2 + 2)) 0]; rfl)
  rw [hbot, Submodule.mem_bot] at hξ
  have e : ι.inv (ι.hom w) = w := ConcreteCategory.congr_hom ι.hom_inv_id w
  have h0 : ι.inv (ι.hom w) = 0 := by rw [hξ, map_zero]
  exact e ▸ h0

/-- The `3`-connected cover `S³⟨3⟩` of `S³`. -/
noncomputable abbrev cover : TopCat.{0} := nConnectedCover 3 (TopCat.of (Sphere 3)) (Sphere.pt 3)

/-- The base point of `S³⟨3⟩`. -/
noncomputable abbrev coverPt : cover :=
  nConnectedCoverBasepoint 3 (TopCat.of (Sphere 3)) (Sphere.pt 3)

/-- **`π₅(S³) ≠ 0` if `H₆(S³⟨3⟩; 𝔽₂) = 0`**, for the cover at any base point `x` of `S³`. The
loops `Ω Y` on `Y = S³⟨3⟩` are `2`-connected, with `H₃(Ω Y; 𝔽₂) ≠ 0`
(`not_isZero_homology_three_loops`, as `π₄(Y) ≅ π₄(S³) ≅ ℤ/2`) and `H₅(Ω Y; 𝔽₂) = 0`
(`isZero_homology_five_loops_of_isZero_six`). The first unstable step
(`FirstUnstable.not_subsingleton_homotopyGroup_four`) gives `π₄(Ω Y) ≠ 0`, and
`π₄(Ω Y) ≅ π₅(Y) ≅ π₅(S³)`; a path from `x` to the base point of `S³` moves the homotopy groups of
`S³` there. -/
theorem not_subsingleton_spherePi_three_five_of_isZero_at (x : Sphere 3)
    (h₆ : IsZero (Hom' (ZMod 2) 6 (nConnectedCover 3 (TopCat.of (Sphere 3)) x))) :
    ¬ Subsingleton (SpherePi 3 5) := by
  intro h
  let Y := nConnectedCover 3 (TopCat.of (Sphere 3)) x
  let y : Y := nConnectedCoverBasepoint 3 (TopCat.of (Sphere 3)) x
  let γ : Path x (Sphere.pt 3) := PathConnectedSpace.somePath x (Sphere.pt 3)
  have hY : ∀ j ≤ 3, Subsingleton (HomotopyGroup (Fin j) Y y) := fun j hj ↦
    subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace 3 _ _ y hj
  obtain ⟨e₄⟩ := FirstStem.spherePi_three_four
  let e : Additive (HomotopyGroup (Fin 4) Y y) ≃+ ZMod 2 :=
    (MulEquiv.toAdditive ((nConnectedCoverHomotopyGroupMulEquiv 3 (TopCat.of (Sphere 3)) x 4
      (by norm_num)).trans (homotopyGroupMulEquivOfPath γ))).trans e₄
  have hΩ := subsingleton_homotopyGroup_mooreLoopSpace y (c := 2) fun j hj ↦ hY j (by omega)
  refine FirstUnstable.not_subsingleton_homotopyGroup_four (1 : MooreLoopSpace Y y) hΩ
    (not_isZero_homology_three_loops y hY e)
    (isZero_homology_five_loops_of_isZero_six y (ZMod 2) hY h₆) ?_
  exact ((MooreLoopSpace.homotopyGroupMulEquiv y 3).trans
    ((nConnectedCoverHomotopyGroupMulEquiv 3 (TopCat.of (Sphere 3)) x 5 (by norm_num)).trans
      (homotopyGroupMulEquivOfPath γ))).toEquiv.subsingleton_congr.2 h

/-- **`π₅(S³) ≠ 0` if `H₆(S³⟨3⟩; 𝔽₂) = 0`**, for the cover at the base point of `S³`
(`not_subsingleton_spherePi_three_five_of_isZero_at`). -/
theorem not_subsingleton_spherePi_three_five_of_isZero (h₆ : IsZero (Hom' (ZMod 2) 6 cover)) :
    ¬ Subsingleton (SpherePi 3 5) :=
  not_subsingleton_spherePi_three_five_of_isZero_at (Sphere.pt 3) h₆

end AtlasOfSpheres.CoverOfSphere
