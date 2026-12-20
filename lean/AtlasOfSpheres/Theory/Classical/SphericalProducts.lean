import AtlasOfSpheres.Theory.Classical.SuspensionKernel
import AtlasOfSpheres.Theory.Classical.LoopCup
import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Spherical
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Products with spherical classes span the first unstable homology of a loop space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `X` be `2`-connected at `b` with `H₅(X; 𝔽₂) = 0`. Then `H₄(Ω_b X; 𝔽₂)` is spanned by the
Pontryagin products `z · g_*[S²]` of classes `z` of degree two with spherical classes
(`span_sphericalProducts_mooreLoopSpace_eq_top`, the set
`AtlasOfSpheres.LoopCup.sphericalProducts`).
This is the hypothesis of the test with `ℂP²`
(`AtlasOfSpheres.SecondStem.singularCohomologyMap_eq_zero_of_span_sphericalProducts`) for the
Moore loops on such a space.

Proof: the homology suspension `H₄(Ω_b X) ⟶ H₅(X, b) ≅ H₅(X)` is zero
(`isZero_cubicalHomology_ofSubset_singleton`), so every class of `H₄(Ω_b X)` lies in its kernel,
which is spanned by the products `z · y_j` with the boundary loops `y_j` of cubes `I³ → X`
(`AtlasOfSpheres.SuspensionKernel.exists_mem_boundaryLoopProducts`, `m = 1`). Every class of
`H₂(Ω_b X; 𝔽₂)`, in particular every `y_j`, is a sum of spherical classes
(`span_sphereImages_mooreLoopSpace_eq_top`): `Ω_b X` is simply connected, so its integral `H₂` is
spherical (TauCeti's Hurewicz theorem, `TauCeti.sphericalClasses_eq_top`), its integral `H₁ ≅ π₂(X)`
vanishes, so the reduction `H₂(Ω_b X; ℤ) ⟶ H₂(Ω_b X; 𝔽₂)` is onto
(`TopCat.surjective_singularHomologyReductionModTwo_succ_iff`), and the reduction of a
Hurewicz class `p_*c` is `p_*(r [S²])` for some `r ∈ 𝔽₂`
(`reductionModTwo_mem_span_sphereImages`). The Pontryagin product is linear in each variable.

## Main definitions

* `AtlasOfSpheres.SphericalProducts.sphereImages`: the classes `g_*[S^{d+1}]` in `H_{d+1}(G; k)`.

## Main results

* `AtlasOfSpheres.SphericalProducts.reductionModTwo_mem_span_sphereImages`: the reduction modulo two
  of an integral spherical class is a sum of classes `g_*[S^{d+1}]`.
* `AtlasOfSpheres.SphericalProducts.span_sphereImages_mooreLoopSpace_eq_top`: these span
  `H₂(Ω_b X; 𝔽₂)` when `π₁(X, b)` and `π₂(X, b)` vanish.
* `AtlasOfSpheres.SphericalProducts.isZero_cubicalHomology_ofSubset_singleton`: `H_{n+2}(X, b)`
  vanishes with `H_{n+2}(X)`.
* `AtlasOfSpheres.SphericalProducts.span_sphericalProducts_mooreLoopSpace_eq_top`: products with
  spherical classes span `H₄(Ω_b X; 𝔽₂)` for `X` `2`-connected with `H₅(X; 𝔽₂) = 0`.

## References

No source was read for this file; the argument combines the theorems named above (the kernel of the
homology suspension in the first unstable degree, the Hurewicz theorem, the coefficient sequence).
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits TauCeti AlgebraicTopology
open AtlasOfSpheres.LoopCup AtlasOfSpheres.SuspensionKernel

namespace AtlasOfSpheres.SphericalProducts

section Spherical

variable {G : Type} [TopologicalSpace G]

/-- The images `g_*[S^{d+1}]` of the fundamental class of `S^{d+1}` under the maps
`g : S^{d+1} → G`: the spherical classes of `H_{d+1}(G; k)`. -/
def sphereImages (k : Type) [CommRing k] (G : Type) [TopologicalSpace G] (d : ℕ) :
    Set (Hom' k (d + 1) (TopCat.of G)) :=
  Set.range fun g : TopCat.sphere.{0} (d + 1) ⟶ TopCat.of G ↦
    ((singularHomologyFunctor (ModuleCat.{0} k) (d + 1)).obj (𝟙_ _)).map g
      (singularHomologyTopCatSphereGenerator k d)

/-- **The reduction modulo two of a spherical class is a sum of classes `g_*[S^{d+1}]`.** A
Hurewicz class is `p_* c` for a map `p : S^{d+1} → G` and a class `c` of the sphere
(`GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp`); the reduction is natural, and every class
of `H_{d+1}(S^{d+1}; 𝔽₂)` is a multiple of the fundamental class. -/
theorem reductionModTwo_mem_span_sphereImages {d : ℕ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of G)} (hc : c ∈ sphericalClasses G d) :
    (TopCat.of G).singularHomologyReductionModTwo (d + 1) c ∈
      Submodule.span (ZMod 2) (sphereImages (ZMod 2) G d) := by
  let S := Submodule.span (ZMod 2) (sphereImages (ZMod 2) G d)
  suffices sphericalClasses G d ≤
      S.toAddSubgroup.comap ((TopCat.of G).singularHomologyReductionModTwo (d + 1)) from this hc
  refine sphericalClasses_le_iff.2 fun x a ↦ ?_
  rw [AddSubgroup.mem_comap, HomotopyGroup.hurewiczIntHom_apply]
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
  rw [← hp, HomotopyGroup.hurewicz_mk, GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, TopCat.singularHomologyReductionModTwo_naturality]
  obtain ⟨r, hr⟩ := exists_eq_smul_singularHomologyTopCatSphereGenerator (ZMod 2) d
    (TopCat.singularHomologyReductionModTwo _ (d + 1)
      ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (diskBoundaryGenLoop.{0} (d + 1))).hom 1))
  have h' := (congrArg (ConcreteCategory.hom (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2))
    (d + 1)).obj (𝟙_ _)).map (GenLoop.diskBoundaryMap (X := TopCat.of G) p))) hr).trans
      (map_smul _ _ _)
  refine (congrArg (· ∈ S.toAddSubgroup) h').mpr ?_
  exact S.smul_mem r (Submodule.subset_span ⟨GenLoop.diskBoundaryMap p, rfl⟩)

/-- **`H₂(Ω_b X; 𝔽₂)` is spanned by spherical classes** when `π₁(X, b)` and `π₂(X, b)` vanish:
`Ω_b X` is then simply connected, its integral `H₂` consists of spherical classes (Hurewicz), and
its integral `H₁ ≅ π₂(X, b)` vanishes, so the reduction `H₂(Ω_b X; ℤ) ⟶ H₂(Ω_b X; 𝔽₂)` is onto. -/
theorem span_sphereImages_mooreLoopSpace_eq_top {X : Type} [TopologicalSpace X] (b : X)
    (h₁ : Subsingleton (HomotopyGroup (Fin 1) X b))
    (h₂ : Subsingleton (HomotopyGroup (Fin 2) X b)) :
    Submodule.span (ZMod 2) (sphereImages (ZMod 2) (MooreLoopSpace X b) 1) = ⊤ := by
  have : PathConnectedSpace (MooreLoopSpace X b) :=
    (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 b).2 h₁
  have hH : ∀ k < 0 + 2, Subsingleton (HomotopyGroup (Fin k) (MooreLoopSpace X b) 1) := by
    intro k hk
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero 1).1 this
    · exact (MooreLoopSpace.homotopyGroupMulEquiv b 0).toEquiv.subsingleton_congr.2 h₂
  have hsurj : Function.Surjective
      ((TopCat.of (MooreLoopSpace X b)).singularHomologyReductionModTwo (1 + 1)) := by
    refine (TopCat.surjective_singularHomologyReductionModTwo_succ_iff _ 1).2 ?_
    have : Subsingleton (Additive (HomotopyGroup (Fin 2) X b)) := h₂
    have h : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (MooreLoopSpace X b))) :=
      (MooreLoopSpace.firstHomologyAddEquiv b).symm.subsingleton
    exact Function.injective_of_subsingleton _
  refine top_unique fun y _ ↦ ?_
  obtain ⟨c, rfl⟩ := hsurj y
  exact reductionModTwo_mem_span_sphereImages (by rw [sphericalClasses_eq_top hH]; trivial)

end Spherical

/-- **`H_{n+2}(X, b)` vanishes with `H_{n+2}(X)`**, in cubical homology, as the homology
suspension has it: a point has no reduced homology, so `H_{n+2}(X) ≅ H_{n+2}(X, b)`. -/
theorem isZero_cubicalHomology_ofSubset_singleton {X : Type} [TopologicalSpace X] (b : X)
    (k : Type) [CommRing k] (n : ℕ) (h : IsZero (Hom' k (n + 2) (TopCat.of X))) :
    IsZero (((TopPair.ofSubset ({b} : Set (TopCat.of X))).cubicalChainComplex k).homology
      (n + 2)) := by
  let P := TopPair.ofSubset ({b} : Set (TopCat.of X))
  have hπ := P.isIso_singularHomologyπ (ModuleCat.of k k) (k := n + 1)
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _
      (TopCat.of ({b} : Set (TopCat.of X))) _)
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _
      (TopCat.of ({b} : Set (TopCat.of X))) _)
  exact (h.of_iso (asIso (P.singularHomologyπ (ModuleCat.of k k) (n + 2))).symm).of_iso
    (TopPair.singularCubicalHomologyIso k P (n + 2)).symm

/-- **Products with spherical classes span `H₄(Ω_b X; 𝔽₂)`** for a space `X` that is
`2`-connected at `b` with `H₅(X; 𝔽₂) = 0`. The homology suspension `H₄(Ω_b X) ⟶ H₅(X, b)` is zero,
so every class is a sum of products `z · y_j` with boundary loops of cubes
(`AtlasOfSpheres.SuspensionKernel.exists_mem_boundaryLoopProducts`), and each `y_j` is a sum of
spherical classes (`span_sphereImages_mooreLoopSpace_eq_top`). -/
theorem span_sphericalProducts_mooreLoopSpace_eq_top {X : Type} [TopologicalSpace X] (b : X)
    (hX : ∀ j ≤ 2, Subsingleton (HomotopyGroup (Fin j) X b))
    (h₅ : IsZero (Hom' (ZMod 2) 5 (TopCat.of X))) :
    Submodule.span (ZMod 2) (sphericalProducts (ZMod 2) (G := MooreLoopSpace X b) 1) = ⊤ := by
  let k := ZMod 2
  let G := TopCat.of (MooreLoopSpace X b)
  obtain ⟨J, f, hf, τ, h₀, h₁, H⟩ :=
    exists_mem_boundaryLoopProducts (m := 1) (fun j hj ↦ hX j (by omega)) k
  have hZ := isZero_cubicalHomology_ofSubset_singleton b k 3 h₅
  have hspan := span_sphereImages_mooreLoopSpace_eq_top b (hX 1 (by omega)) (hX 2 le_rfl)
  let S := Submodule.span k (sphericalProducts k (G := MooreLoopSpace X b) 1)
  let ι := singularCubicalHomologyIso k G (2 + (1 + 1))
  have hgen : ∀ ξ ∈ boundaryLoopProducts hf τ h₀ h₁ k 2, ι.inv ξ ∈ S := by
    intro ξ hξ
    refine Submodule.span_induction (p := fun ξ _ ↦ ι.inv ξ ∈ S) ?_ ?_ ?_ ?_ hξ
    · intro x hx
      obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.1 hx
      change (singularCubicalHomologyIso k G (2 + (1 + 1))).inv
        (((normalizedCubicalChainComplex k).obj G).homologyπ (2 + (1 + 1))
          (NormalizedCubicalChain.mulCycles k z
            (MoorePathPullback.boundaryLoopCycle (hf j) (τ j) (h₀ j) (h₁ j) k))) ∈ S
      rw [homologyπ_mulCycles k z]
      have hy := hspan ▸ Submodule.mem_top (x := (singularCubicalHomologyIso k G (1 + 1)).inv
        (((normalizedCubicalChainComplex k).obj G).homologyπ (1 + 1)
          (MoorePathPullback.boundaryLoopCycle (hf j) (τ j) (h₀ j) (h₁ j) k)))
      refine Submodule.span_induction (p := fun y _ ↦ TopCat.pontryaginMul k G 2 (1 + 1)
        (2 + (1 + 1)) rfl ((singularCubicalHomologyIso k G 2).inv
          (((normalizedCubicalChainComplex k).obj G).homologyπ 2 z)) y ∈ S) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨g, rfl⟩
        exact Submodule.subset_span ⟨(g, _), rfl⟩
      · rw [map_zero]; exact S.zero_mem
      · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
      · intro r x _ hx; rw [map_smul]; exact S.smul_mem r hx
    · rw [map_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
    · intro r x _ hx; rw [map_smul]; exact S.smul_mem r hx
  refine top_unique fun w _ ↦ ?_
  have hξ := H 2 (by omega) (ι.hom w)
    (by rw [hZ.eq_of_tgt (MoorePathFrom.cubicalHomologySuspension X b k (2 + 1)) 0]; rfl)
  have e : ι.inv (ι.hom w) = w := ConcreteCategory.congr_hom ι.hom_inv_id w
  exact e ▸ hgen _ hξ

end AtlasOfSpheres.SphericalProducts
