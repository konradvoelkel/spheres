import AtlasOfSpheres.Theory.Classical.SecondStem
import AtlasOfSpheres.Theory.Classical.SphericalProducts
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Topology.ComplexProjectiveSpace.Sphere2

/-!
# The first unstable step: `π₄` of a `2`-connected space

Let `X` be a `2`-connected space with `H₃(X; 𝔽₂) ≠ 0` and `H₅(X; 𝔽₂) = 0`. Then `π₄(X) ≠ 0`
(`not_subsingleton_homotopyGroup_four`). This is the first piece of J. H. C. Whitehead's exact
sequence `H₅(X) → π₃(X) ⊗ ℤ/2 → π₄(X) → H₄(X) → 0`, proved by Serre's method with the cup square
on `ℂP²`, as `FirstStem.not_subsingleton_pi_four` does for `S³`.

The proof has three parts.

* A map `ℂP¹ → Ω_b X` that is not zero on `H²(-; 𝔽₂)`
  (`exists_singularCohomologyMap_complexProjectiveLine_ne_zero`). By the Hurewicz theorem
  `H₃(X; ℤ) ≅ π₃(X) ≅ π₂(Ω_b X) ≅ H₂(Ω_b X; ℤ)` as groups. As `H₂(X; ℤ) = 0`, the reduction
  `H₃(X; ℤ) → H₃(X; 𝔽₂)` is onto, so some integral class is not twice a class; its image in
  `H₂(Ω_b X; ℤ)` is not twice a class either, so it reduces to a nonzero class modulo two. That
  class is a sum of classes `g_*[S²]` (`SphericalProducts.reductionModTwo_mem_span_sphereImages`),
  so one of them is not zero, and over the field `𝔽₂` a cohomology class detects it
  (`exists_singularCohomologyMap_ne_zero`, by the universal coefficient theorem).
* The hypothesis of the test with `ℂP²` on `H₄(Ω_b X; 𝔽₂)`
  (`SphericalProducts.span_sphericalProducts_mooreLoopSpace_eq_top`, from `H₅(X; 𝔽₂) = 0`).
* The test itself (`SecondStem.singularCohomologyMap_eq_zero_of_span_sphericalProducts`): if
  `π₄(X) = 0`, then `π₃(Ω_b X) = 0`, and every map `ℂP¹ → Ω_b X` is zero on `H²(-; 𝔽₂)`.

## Main results

* `exists_singularCohomologyMap_ne_zero`: over a field, a map that is not zero on a homology
  class is not zero on cohomology.
* `exists_singularCohomologyMap_complexProjectiveLine_ne_zero`: for `X` `2`-connected with
  `H₃(X; 𝔽₂) ≠ 0`, a map `ℂP¹ → Ω_b X` that is not zero on `H²(-; 𝔽₂)`.
* `not_subsingleton_homotopyGroup_four`: `π₄(X) ≠ 0` for `X` `2`-connected with `H₃(X; 𝔽₂) ≠ 0`
  and `H₅(X; 𝔽₂) = 0`.

No source was read for this file; the argument is the standard one of Serre's method.
-/

open CategoryTheory MonoidalCategory Limits TauCeti AlgebraicTopology HomotopyGroup

open AtlasOfSpheres.LoopCup AtlasOfSpheres.ProjectivePlane AtlasOfSpheres.SphericalProducts

namespace AtlasOfSpheres.FirstUnstable

/-- **Over a field, a map that is not zero on a homology class is not zero on cohomology**: if
`f_* c ≠ 0` in `Hₙ(Y; k)`, some class `w ∈ Hⁿ(Y; k)` has `f^* w ≠ 0`. A linear form on `Hₙ(Y; k)`
that does not vanish on `f_* c` is the value of a class (the universal coefficient theorem,
`TopCat.singularKronecker_bijective_of_projective_homology`), and `⟨f^* w, c⟩ = ⟨w, f_* c⟩`. -/
theorem exists_singularCohomologyMap_ne_zero (k : Type) [Field k] {A Y : TopCat.{0}} (f : A ⟶ Y)
    {n : ℕ} (c : Hom' k n A)
    (hc : ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _)).map f c ≠ 0) :
    ∃ w : Coh k Y n, TopCat.singularCohomologyMap f n w ≠ 0 := by
  have : ∀ m, Projective (((singularHomologyFunctor (ModuleCat.{0} k) m).obj
      (𝟙_ (ModuleCat.{0} k))).obj Y) := fun _ ↦ ModuleCat.projective_of_categoryTheory_projective _
  have hκ := Y.singularKronecker_bijective_of_projective_homology
    (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) n
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k (Hom' k n Y),
      φ (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _)).map f c) ≠ 0 := by
    by_contra h
    push Not at h
    exact hc ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  obtain ⟨w, hw⟩ := hκ.2 (ModuleCat.ofHom φ)
  refine ⟨w, fun h0 ↦ hφ ?_⟩
  have h1 := TopCat.singularKronecker_naturality f k n w
  rw [h0, map_zero, hw] at h1
  have h2 := congr(ModuleCat.Hom.hom $h1 c)
  rw [ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  exact h2.symm

/-- `ℂP¹` is the `2`-sphere, as an object of `TopCat`. -/
noncomputable def complexProjectiveLineIso :
    TopCat.of (ComplexProjectiveSpace 1) ≅ TopCat.sphere.{0} 2 :=
  TopCat.isoOfHomeo (ComplexProjectiveSpace.homeomorphSphere2.trans Homeomorph.ulift.symm)

/-- **A map `ℂP¹ → G` that is not zero on `H²(-; 𝔽₂)`**, on a simply connected space `G`, from an
integral class of `H₂(G; ℤ)` whose reduction modulo two is not zero: the reduction is a sum of
classes `g_*[S²]` (Hurewicz), one of them is not zero, and it is detected by a class of
`H²(G; 𝔽₂)`. -/
theorem exists_singularCohomologyMap_ne_zero_of_reductionModTwo_ne_zero {G : Type}
    [TopologicalSpace G] {g₀ : G} (hG : ∀ j < 0 + 2, Subsingleton (HomotopyGroup (Fin j) G g₀))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of G))
    (hc : (TopCat.of G).singularHomologyReductionModTwo (1 + 1) c ≠ 0) :
    ∃ (f : C(ComplexProjectiveSpace 1, G)) (x : Coh (ZMod 2) (TopCat.of G) 2),
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 x ≠ 0 := by
  -- it is a sum of classes `g_*[S²]`, so one of them is not zero
  have hmem := reductionModTwo_mem_span_sphereImages (G := G) (d := 1) (c := c)
    (by rw [sphericalClasses_eq_top hG]; trivial)
  obtain ⟨s, ⟨g, rfl⟩, hs⟩ : ∃ s ∈ sphereImages (ZMod 2) G 1, s ≠ 0 := by
    by_contra h
    push Not at h
    refine hc ?_
    have : Submodule.span (ZMod 2) (sphereImages (ZMod 2) G 1) = ⊥ :=
      (Submodule.span_eq_bot).2 h
    rw [this] at hmem
    exact (Submodule.mem_bot _).1 hmem
  -- precompose with `ℂP¹ ≅ S²`
  let F := (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj
    (𝟙_ (ModuleCat.{0} (ZMod 2)))
  let e := complexProjectiveLineIso
  obtain ⟨x, hx⟩ := exists_singularCohomologyMap_ne_zero (ZMod 2) (e.hom ≫ g)
    (F.map e.inv (singularHomologyTopCatSphereGenerator (ZMod 2) 1)) (by
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, e.inv_hom_id_assoc]
      exact hs)
  exact ⟨(e.hom ≫ g).hom, x, hx⟩

variable {X : Type} [TopologicalSpace X] (b : X)

/-- **(a4) A map `ℂP¹ → Ω_b X` that is not zero on `H²(-; 𝔽₂)`** for a `2`-connected space `X`
with `H₃(X; 𝔽₂) ≠ 0`. By the Hurewicz theorem `H₃(X; ℤ) ≅ π₃(X) ≅ π₂(Ω_b X) ≅ H₂(Ω_b X; ℤ)`; an
integral class of `X` that is not twice a class (one exists, as the reduction modulo two is onto in
degree three) goes to a class of `Ω_b X` with nonzero reduction, which is a sum of classes
`g_*[S²]`; one of them is not zero and is detected by a class of `H²(Ω_b X; 𝔽₂)`. -/
theorem exists_singularCohomologyMap_complexProjectiveLine_ne_zero
    (hX : ∀ j ≤ 2, Subsingleton (HomotopyGroup (Fin j) X b))
    (h₃ : ¬ IsZero (Hom' (ZMod 2) 3 (TopCat.of X))) :
    ∃ (f : C(ComplexProjectiveSpace 1, MooreLoopSpace X b))
      (x : Coh (ZMod 2) (TopCat.of (MooreLoopSpace X b)) 2),
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 x ≠ 0 := by
  let Ω := MooreLoopSpace X b
  have hX₃ : ∀ j < 1 + 2, Subsingleton (HomotopyGroup (Fin j) X b) := fun j hj ↦ hX j (by omega)
  have : PathConnectedSpace Ω :=
    (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 b).2 (hX 1 (by omega))
  have hΩ : ∀ j < 0 + 2, Subsingleton (HomotopyGroup (Fin j) Ω 1) := by
    intro j hj
    interval_cases j
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero 1).1 this
    · exact (MooreLoopSpace.homotopyGroupMulEquiv b 0).toEquiv.subsingleton_congr.2 (hX 2 le_rfl)
  -- a class of `H₃(X; 𝔽₂)` that is not zero, and an integral class reducing to it
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at h₃
  obtain ⟨y, hy⟩ := exists_ne (0 : Hom' (ZMod 2) 3 (TopCat.of X))
  have h₂ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
    ModuleCat.isZero_iff_subsingleton.1
      (isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := TopCat.of X) (x := b)
        hX₃ ℤ two_ne_zero (by norm_num))
  obtain ⟨z, rfl⟩ := ((TopCat.of X).surjective_singularHomologyReductionModTwo_succ_iff 2).2
    (Function.injective_of_subsingleton _) y
  -- `H₃(X; ℤ) ≅ π₃(X) ≅ π₂(Ω_b X) ≅ H₂(Ω_b X; ℤ)`
  let φ := (hurewiczAddEquiv hX₃).symm.trans
    ((MulEquiv.toAdditive (MooreLoopSpace.homotopyGroupMulEquiv b 1).symm).trans
      (hurewiczAddEquiv hΩ))
  -- the image of `z` is not twice a class, so its reduction is not zero
  have hρ : (TopCat.of Ω).singularHomologyReductionModTwo (1 + 1) (φ z) ≠ 0 := by
    intro h0
    have hmem : φ z ∈ ((TopCat.of Ω).singularHomologyReductionModTwo (1 + 1)).ker := h0
    rw [TopCat.ker_singularHomologyReductionModTwo] at hmem
    obtain ⟨u, hu⟩ := hmem
    rw [LinearMap.lsmul_apply, two_smul] at hu
    refine hy ?_
    have hz : z = φ.symm u + φ.symm u := by
      rw [← map_add, hu, AddEquiv.symm_apply_apply]
    have hzk : z ∈ ((TopCat.of X).singularHomologyReductionModTwo (2 + 1)).ker := by
      rw [TopCat.ker_singularHomologyReductionModTwo]
      exact ⟨φ.symm u, by rw [LinearMap.lsmul_apply, two_smul]; exact hz.symm⟩
    exact hzk
  exact exists_singularCohomologyMap_ne_zero_of_reductionModTwo_ne_zero hΩ (φ z) hρ

/-- **(a1) The first unstable step, modulo two**: a `2`-connected space `X` with `H₃(X; 𝔽₂) ≠ 0` and
`H₅(X; 𝔽₂) = 0` has `π₄(X) ≠ 0`. If `π₄(X) = 0`, then `π₃(Ω_b X) = 0` at every base point, and the
test with `ℂP²` (`SecondStem.singularCohomologyMap_eq_zero_of_span_sphericalProducts`, whose
hypothesis on `H₄(Ω_b X; 𝔽₂)` is `SphericalProducts.span_sphericalProducts_mooreLoopSpace_eq_top`)
makes every map `ℂP¹ → Ω_b X` zero on `H²(-; 𝔽₂)`, against
`exists_singularCohomologyMap_complexProjectiveLine_ne_zero`. -/
theorem not_subsingleton_homotopyGroup_four
    (hX : ∀ j ≤ 2, Subsingleton (HomotopyGroup (Fin j) X b))
    (h₃ : ¬ IsZero (Hom' (ZMod 2) 3 (TopCat.of X)))
    (h₅ : IsZero (Hom' (ZMod 2) 5 (TopCat.of X))) :
    ¬ Subsingleton (HomotopyGroup (Fin 4) X b) := by
  intro h₄
  obtain ⟨f, x, hx⟩ := exists_singularCohomologyMap_complexProjectiveLine_ne_zero b hX h₃
  have : PathConnectedSpace (MooreLoopSpace X b) :=
    (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 b).2 (hX 1 (by omega))
  have hπ : ∀ ω : MooreLoopSpace X b, Subsingleton (HomotopyGroup (Fin 3) (MooreLoopSpace X b) ω) :=
    fun _ ↦ subsingleton_homotopyGroup_of_pathConnectedSpace
      ((MooreLoopSpace.homotopyGroupMulEquiv b 2).toEquiv.subsingleton_congr.2 h₄)
  exact hx (SecondStem.singularCohomologyMap_eq_zero_of_span_sphericalProducts hπ
    (span_sphericalProducts_mooreLoopSpace_eq_top b hX h₅) x f)

end AtlasOfSpheres.FirstUnstable
