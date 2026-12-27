import AtlasOfSpheres.Theory.Foundations.FibreHomology
import TauCeti.AlgebraicTopology.EilenbergMacLane.Uniqueness
import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Rational
import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison

/-!
# Spaces with the homology of a sphere over a field

A space has the homology of `Sᵈ` over a field `F` if its homology vanishes outside the degrees `0`
and `d` and has dimension one in degree `d`. This file collects what Serre's computation of the
rational homotopy groups of spheres needs about this notion.

## Main definitions

* `AtlasOfSpheres.RationalSphere.HasSphereHomology`: the space has the homology of `Sᵈ` over `F`.
* `AtlasOfSpheres.RationalSphere.EilenbergMacLaneSphere`: all spaces `K(ℤ, d)` have it.

## Main results

* `AtlasOfSpheres.RationalSphere.isIso_homologyMap_of_mappingPathFiber`: a map with a path-connected
  homotopy fibre without homology over `F` is an isomorphism on homology over `F`.
* `AtlasOfSpheres.RationalSphere.isZero_homology_mappingPathFiber`: the converse, for `2`-connected
  maps to a simply connected space.
* `AtlasOfSpheres.RationalSphere.eilenbergMacLaneSphere_one`: the case `d = 1`, by the circle.
* `AtlasOfSpheres.RationalSphere.eilenbergMacLaneSphere_of_exists`: one space `K(ℤ, d)` decides for
  all of them, because they have the same weak homotopy type.

*Generality.* `F` is any field in `Type` and the spaces are in `Type`, as the comparison theorems
of TauCeti need it.
-/

open CategoryTheory Limits AlgebraicTopology TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy ContinuousMap

namespace AtlasOfSpheres.RationalSphere

open FibreHomology

noncomputable section

/-- The space `X` has the homology of the sphere `Sᵈ` with coefficients in the field `F`. -/
structure HasSphereHomology (F : Type) [Field F] (d : ℕ) (X : TopCat.{0}) : Prop where
  isZero : ∀ q, q ≠ 0 → q ≠ d → IsZero ((H F q).obj X)
  finrank_eq_one : Module.finrank F ((H F d).obj X) = 1

variable {F : Type} [Field F]

/-- The property depends only on the homology. -/
theorem HasSphereHomology.of_iso {d : ℕ} {X Y : TopCat.{0}} (h : HasSphereHomology F d X)
    (e : ∀ q, Nonempty ((H F q).obj Y ≅ (H F q).obj X)) : HasSphereHomology F d Y where
  isZero q h₀ h₁ := (h.isZero q h₀ h₁).of_iso (e q).some
  finrank_eq_one := (e d).some.toLinearEquiv.finrank_eq.trans h.finrank_eq_one

/-- The property is invariant under weak homotopy equivalences. -/
theorem HasSphereHomology.of_isWeakHomotopyEquivalence {d : ℕ} {X Y : TopCat.{0}}
    (h : HasSphereHomology F d X) {f : Y ⟶ X} (hf : f.hom.IsWeakHomotopyEquivalence) :
    HasSphereHomology F d Y :=
  h.of_iso fun q ↦ have := hf.isIso_singularHomologyMap (ModuleCat.of F F) q
    ⟨asIso ((H F q).map f)⟩

/-- The sphere `Sᵈ`, `d ≥ 1`, has the homology of a sphere. -/
theorem hasSphereHomology_sphere (d : ℕ) (hd : d ≠ 0) :
    HasSphereHomology F d (TopCat.sphere.{0} d) where
  isZero q h₀ h₁ := by
    refine ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := F)).1 ?_)
    rw [ModuleCat.finrank_singularHomology_sphere, ite_eq_right h₁, ite_eq_right h₀]
  finrank_eq_one := by
    rw [ModuleCat.finrank_singularHomology_sphere, ite_eq_left rfl, ite_eq_right hd, add_zero]
    exact Module.finrank_self F

/-- A map whose homotopy fibre is path connected and acyclic over `F` is an isomorphism on homology
over `F`. -/
theorem isIso_homologyMap_of_mappingPathFiber {X Y : TopCat.{0}} [PathConnectedSpace Y] (f : X ⟶ Y)
    (y : Y) (hc : PathConnectedSpace (MappingPathFiber f.hom y))
    (h : ∀ q, q ≠ 0 → IsZero ((H F q).obj (TopCat.of (MappingPathFiber f.hom y)))) (n : ℕ) :
    IsIso ((H F n).map f) := by
  let P : TopCat.{0} := TopCat.of (MappingPathSpace f.hom)
  let e : P ⟶ Y := TopCat.ofHom (MappingPathSpace.endpoint f.hom)
  let i : X ⟶ P := TopCat.ofHom (MappingPathSpace.incl f.hom)
  have he : serreFibrations e :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} _).mem_serreFibrations
  let t (b : Y) : MappingPathFiber f.hom y ≃ₕ e.fiber b :=
    (MappingPathFiber.transportHomotopyEquiv f.hom (PathConnectedSpace.somePath y b)).trans
      (MappingPathFiber.endpointHomeomorph f.hom b).toHomotopyEquiv
  have h₁ : IsIso ((H F n).map e) := by
    refine isIso_singularHomologyMap_of_isZero_fiber he F n (fun b ↦ ?_) fun b q hq _ ↦ ?_
    · exact (t b).pathConnectedSpace_iff.1 hc
    · have := (t b).symm.isWeakHomotopyEquivalence.isIso_singularHomologyMap (ModuleCat.of F F) q
      exact (h q hq).of_iso (asIso ((H F q).map (TopCat.ofHom (t b).symm.toFun)))
  have h₂ : IsIso ((H F n).map i) :=
    (MappingPathSpace.homotopyEquiv f.hom).isWeakHomotopyEquivalence.isIso_singularHomologyMap
      (ModuleCat.of F F) n
  have h₃ : i ≫ e = f := by
    ext x
    exact (MappingPathSpace.endpoint_apply f.hom (MappingPathSpace.incl f.hom x)).trans
      (congrArg (fun z ↦ z.2 1) (MappingPathSpace.incl_val f.hom x))
  rw [← h₃, Functor.map_comp]
  infer_instance

/-- *The converse, over a simply connected space*: a `2`-connected map to a simply connected space
which is an isomorphism on homology over `F` has homotopy fibres without homology in positive
degrees. -/
theorem isZero_homology_mappingPathFiber {X Y : TopCat.{0}} [SimplyConnectedSpace Y] (f : X ⟶ Y)
    (hf : f.hom.IsNConnected 2) (h : ∀ n, IsIso ((H F n).map f)) (y : Y) (q : ℕ) (hq : q ≠ 0) :
    IsZero ((H F q).obj (TopCat.of (MappingPathFiber f.hom y))) := by
  let P : TopCat.{0} := TopCat.of (MappingPathSpace f.hom)
  let e : P ⟶ Y := TopCat.ofHom (MappingPathSpace.endpoint f.hom)
  let i : X ⟶ P := TopCat.ofHom (MappingPathSpace.incl f.hom)
  have he : serreFibrations e :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} _).mem_serreFibrations
  have h₃ : i ≫ e = f := by
    ext x
    exact (MappingPathSpace.endpoint_apply f.hom (MappingPathSpace.incl f.hom x)).trans
      (congrArg (fun z ↦ z.2 1) (MappingPathSpace.incl_val f.hom x))
  have h₁ (n : ℕ) : IsIso ((H F n).map e) := by
    have h₂ : IsIso ((H F n).map i) :=
      (MappingPathSpace.homotopyEquiv f.hom).isWeakHomotopyEquivalence.isIso_singularHomologyMap
        (ModuleCat.of F F) n
    have h₄ : IsIso ((H F n).map i ≫ (H F n).map e) := by
      rw [← Functor.map_comp, h₃]; exact h n
    exact IsIso.of_isIso_comp_left ((H F n).map i) _
  have hc (b : Y) : PathConnectedSpace (e ⁻¹' {b}) := by
    obtain ⟨⟨z⟩, hz⟩ := (ContinuousMap.isNConnected_iff_forall_mappingPathFiber _ 2).1 hf b
    have : PathConnectedSpace (MappingPathFiber f.hom b) :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).2 (hz z 0 (by omega))
    exact (MappingPathFiber.endpointHomeomorph f.hom b).surjective.pathConnectedSpace
      (MappingPathFiber.endpointHomeomorph f.hom b).continuous
  have key : ∀ b, IsZero ((H F q).obj (TopCat.of (e ⁻¹' {b}))) := by
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      exact isZero_fibre he hc hq (fun b r hr hr' ↦ ih r hr' hr b) inferInstance inferInstance
  exact (key y).of_iso ((H F q).mapIso (TopCat.isoOfHomeo
    (MappingPathFiber.endpointHomeomorph f.hom y)))

/-- All spaces `K(ℤ, d)` have the homology of `Sᵈ` over `F`. -/
def EilenbergMacLaneSphere (F : Type) [Field F] (d : ℕ) [NeZero d] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x : X), IsEilenbergMacLaneSpace (Multiplicative ℤ) d X x →
    HasSphereHomology F d (TopCat.of X)

/-- All spaces `K(ℤ, 1)` have the homology of the circle. -/
theorem eilenbergMacLaneSphere_one : EilenbergMacLaneSphere F 1 := by
  intro X _ x hX
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hE : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let e : AddCircle (1 : ℝ) ≃ₜ TopCat.sphere.{0} 1 :=
    (AddCircle.homeomorphCircle one_ne_zero).trans (sphereHomeomorphTopCatSphere.{0} hE)
  have hS : IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) (TopCat.sphere.{0} 1) (e 0) :=
    (AddCircle.isEilenbergMacLaneSpaceOne (1 : ℝ) one_ne_zero 0).of_homotopyEquiv
      e.toHomotopyEquiv _
  refine (hasSphereHomology_sphere 1 one_ne_zero).of_iso fun q ↦ ?_
  obtain ⟨a⟩ := (isEilenbergMacLaneSpace_one_iff.1 hX).nonempty_singularHomologyIsoGroupHomology F q
  obtain ⟨b⟩ := hS.nonempty_singularHomologyIsoGroupHomology F q
  exact ⟨a ≪≫ b.symm⟩

/-- It is enough to know the homology of one space `K(ℤ, d)`. -/
theorem eilenbergMacLaneSphere_of_exists {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (hX : IsEilenbergMacLaneSpace (Multiplicative ℤ) (n + 2) X x)
    (h : HasSphereHomology F (n + 2) (TopCat.of X)) : EilenbergMacLaneSphere F (n + 2) := by
  intro Y _ y hY
  obtain ⟨ψ, hψ⟩ := EilenbergMacLane.exists_surjective_singularHomology_wedge ℤ n
  obtain ⟨g, -, -, hg⟩ :=
    IsEilenbergMacLaneSpace.exists_isWeakHomotopyEquivalence_killHomotopyGroups
    (Z := TopCat.of X) hX (isEilenbergMacLaneSpace_iff.1 hX).2.2.some hψ
  obtain ⟨g', -, -, hg'⟩ :=
    IsEilenbergMacLaneSpace.exists_isWeakHomotopyEquivalence_killHomotopyGroups
      (Z := TopCat.of Y) hY (isEilenbergMacLaneSpace_iff.1 hY).2.2.some hψ
  refine (h.of_isWeakHomotopyEquivalence hg).of_iso fun q ↦ ?_
  have := hg'.isIso_singularHomologyMap (ModuleCat.of F F) q
  exact ⟨(asIso ((H F q).map g')).symm⟩

end

end AtlasOfSpheres.RationalSphere
