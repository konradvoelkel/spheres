import AtlasOfSpheres.Theory.Foundations.SerreGysinHomology
import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# Local coefficients over a simply connected base

Over a simply connected space every local system is constant. So for a Serre fibration over a
simply connected CW complex the homology with coefficients in the local system of the homology of
the fibres is ordinary homology with coefficients in the homology of one fibre.

## Main results

* `AtlasOfSpheres.Gysin.isoConstantOfSimplyConnected`: a local system on a simply connected space
  is isomorphic to the constant one on its value at any point.
* `AtlasOfSpheres.Gysin.twistedHomologyIsoSingularHomology`: `H_n(B; H_q(F)) ≅ H_n(B; H_q(p⁻¹(b)))`,
  with local coefficients on the left and constant ones on the right.

**Generality.** The first result holds for any ring and all universes. The second is stated for
spaces in `Type` and a commutative ring in `Type`, as `SerreGysinHomology`, which uses it.
-/

open CategoryTheory Limits Set Topology Topology.RelCWComplex AlgebraicTopology TauCeti
  TauCeti.TopCat

universe u v w

namespace AtlasOfSpheres.Gysin

noncomputable section

/-- *A local system on a simply connected space is constant*: transport along any path from `y` to
`x` identifies its value at `y` with the one at `x`, and all these paths are homotopic. -/
def isoConstantOfSimplyConnected {R : Type u} [Ring R] {X : _root_.TopCat.{v}}
    [SimplyConnectedSpace X] (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    L ≅ (LocalCoefficientSystem.constantFunctor X).obj (L.obj (.mk x)) :=
  NatIso.ofComponents
    (fun y ↦ L.mapIso (asIso (Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath y.as x) : y ⟶ .mk x)))
    fun {y z} f ↦ by
      have h : f ≫ (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z.as x) : z ⟶ .mk x) =
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y.as x) : y ⟶ .mk x) :=
        Subsingleton.elim (α := Path.Homotopic.Quotient y.as x) _ _
      have h' := congrArg L.map h
      rw [L.map_comp] at h'
      exact h'.trans (Category.comp_id _).symm

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
  [CWComplex (univ : Set B)] (R : Type) [CommRing R] [SimplyConnectedSpace B]
  {p : C(E, B)} (hp : serreFibrations (TopCat.ofHom p))

/-- *Homology with coefficients in the homology of the fibres, over a simply connected base*, is
homology with constant coefficients `H_q(p⁻¹(b); R)`, for any point `b`. -/
def twistedHomologyIsoSingularHomology (b : B) (q n : ℕ) :
    (complexBasePair (univ : Set B)).twistedHomology
        (serreFiberLocalSystemOn (B := TopCat.of B) univ R hp q) n ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj
        (((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
          ((TopCat.ofHom p).fiber b))).obj (TopCat.of B) := by
  have he : IsEmpty (complexBasePair (univ : Set B)).snd :=
    isEmpty_coe_sort.2 skeletonLT_zero_eq_base
  have : SimplyConnectedSpace (TopCat.of B) := inferInstanceAs (SimplyConnectedSpace B)
  let P := complexBasePair (univ : Set B)
  let ι : C(TopCat.of (univ : Set B), TopCat.of B) := ⟨Subtype.val, continuous_subtypeVal⟩
  let L := serreFiberLocalSystem hp (ModuleCat.of R R) q
  let M := L.obj (.mk b)
  let e : (LocalCoefficientSystem.pullback ι).obj L ≅
      (LocalCoefficientSystem.constantFunctor P.fst).obj M :=
    (LocalCoefficientSystem.pullback ι).mapIso (isoConstantOfSimplyConnected L b) ≪≫
      LocalCoefficientSystem.pullbackConstantIso ι M
  let i : P.fst ≅ TopCat.of B :=
    TopCat.isoOfHomeo (X := TopCat.of (univ : Set B)) (Homeomorph.Set.univ B)
  have : IsIso (P.twistedHomologyCoefficientMap e.hom n) := inferInstance
  exact asIso (P.twistedHomologyCoefficientMap e.hom n) ≪≫ P.twistedHomologyConstantIso M n ≪≫
    (asIso (P.singularHomologyπ M n)).symm ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).mapIso i ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} R) n).mapIso
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (.mk b))).app _

end

end AtlasOfSpheres.Gysin
