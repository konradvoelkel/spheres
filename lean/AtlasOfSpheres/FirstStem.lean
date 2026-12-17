import AtlasOfSpheres.LoopCup
import AtlasOfSpheres.ProjectivePlane
import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import TauCeti.Topology.ComplexProjectiveSpace.Sphere2

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Metric Module

namespace AtlasOfSpheres.FirstStem

open Freudenthal LoopCup ProjectivePlane

/-! ### `π₄(S³)` is not zero -/

lemma subsingleton_pi_three_moore (h : Subsingleton (SpherePi 3 4)) (x : MooreLoopSphere 2) :
    Subsingleton (HomotopyGroup (Fin 3) (MooreLoopSphere 2) x) := by
  have hw := isWeakHomotopyEquivalence_loopToMoore 2
  have h₀ : Subsingleton (HomotopyGroup (Fin 3) (LoopSphere 2) (Path.refl _)) :=
    (HomotopyGroup.pathLoopSpaceMulEquiv (X := Sphere 3) (x := Sphere.pt 3) 2).toEquiv.subsingleton
  have h₁ : Subsingleton (HomotopyGroup (Fin 3) (MooreLoopSphere 2)
      (loopToMoore 2 (Path.refl _))) :=
    (Equiv.ofBijective _ (hw.bijective 3 (Path.refl _))).symm.subsingleton
  have : PathConnectedSpace (MooreLoopSphere 2) :=
    (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 (pole 2)).2
      (subsingleton_spherePi (n := 3) (by omega) _)
  exact subsingleton_homotopyGroup_of_pathConnectedSpace h₁

/-- **`π₄(S³)` is not zero.** -/
theorem not_subsingleton_pi_four : ¬ Subsingleton (SpherePi 3 4) := by
  intro h
  let k := ZMod 2
  let f : C(ComplexProjectiveSpace 1, MooreLoopSphere 2) :=
    (mooreSuspension 2).comp ComplexProjectiveSpace.homeomorphSphere2.toContinuousMap
  have hf : f.IsNConnected 3 :=
    (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff'.2
      (isNConnected_mooreSuspension 0 (j := 1) le_rfl)
  have hiso := hf.isIso_singularCohomologyMap k k (𝟙_ (ModuleCat.{0} k)) (m := 2) (by omega)
  have hr : finrank k (Coh k (TopCat.of (ComplexProjectiveSpace 1)) 2) = 1 :=
    (ComplexProjectiveSpace.finrank_singularCohomology (n := 1) k 2).trans (by norm_num)
  have : Nontrivial (Coh k (TopCat.of (ComplexProjectiveSpace 1)) 2) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : Coh k (TopCat.of (ComplexProjectiveSpace 1)) 2)
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
    (R := 𝟙_ (ModuleCat.{0} k)) (k := k) (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom f) 2)).2 u
  refine hu (hx.symm.trans ?_)
  exact map_eq_zero_of_singularCup_self_eq_zero k (subsingleton_pi_three_moore h) x
    (LoopCup.singularCup_self_eq_zero k (by decide) 0 (by decide) x) f

end AtlasOfSpheres.FirstStem
