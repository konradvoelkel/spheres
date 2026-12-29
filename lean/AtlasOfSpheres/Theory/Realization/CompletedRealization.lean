import Mathlib.NumberTheory.Padics.PadicIntegers
import AtlasOfSpheres.Theory.Realization.ComplexRealization
import AtlasOfSpheres.Theory.Realization.TwoCircleHomotopy
import AtlasOfSpheres.Theory.Stable.Motivic.MotivicCompletion

/-!
# Betti realization of the completed motivic sphere, over `ℂ` and over `ℝ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

What the atlas says of Betti realization "after completion at `ℓ`" is a statement about
`π_{s,w}(𝟙^∧_ℓ) ⟶ π_s^∧_ℓ` over `ℂ`, and into the completed `C₂`-stems over `ℝ`. No functor on the
completed motivic sphere is built. Instead the map is read through the right adjoint of realization,
which is the motivic spectrum `G(Z)` of `SpectrumRealization.lean`:

* `ClassicalSpectrum.IsSphereCompletionAt ℓ f`, `CircleSpectrum.IsSphereCompletionAt ℓ f`: `f` from
  the classical or the `C₂`-equivariant sphere gives an isomorphism of the homotopy groups after
  `⊗ ℤ_ℓ`. The stems are finitely generated, so such a target is the `ℓ`-completion of the sphere.
* `CircleSpectrum.unit`: the map `𝟙 ⟶ G(Z)` of motivic spectra that the unit of `Z` gives. The
  structure maps of `𝟙` are isomorphisms, so it is fixed by one point of level `0`.
* `IsCompletedComplexStable C f s w g`, `IsCompletedC2Stable C f s w g`: `g` on `π_{s,w}` of `C` is
  the map that some `u : C ⟶ G(Z)` under the sphere induces.

A statement of the atlas says that such a `g` exists and that each one has the property, for every
completion `C` of the motivic sphere and every completion of the topological one.

## What is not proved

That there is such a `u`: it would follow from `G` being right adjoint to Betti realization, and
from `G(Z)` being complete. That such a `C` or such a completion of the topological sphere exists.
That `g` is the map of the atlas, `complexStable` or `c2StableRealization`, on the classes that come
from the uncompleted sphere. Over `ℂ` the two order the coordinates of the spheres differently, so
they can differ by a sign depending on `(s, w)`, which injectivity and bijectivity do not see. Over
`ℝ` the comparison is not stated. (That `π_{s,w}` of `CircleSpectrum.c2Sphere` is `C2StablePi s w`
is proved: `CircleSpectrum.c2SpherePiIso`.)
-/

open CategoryTheory Limits Opposite MonoidalCategory TauCeti AlgebraicGeometry unitInterval
open scoped TensorProduct Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

/-- *`f : 𝕊 ⟶ Y` is an `ℓ`-completion of the classical sphere spectrum*: it induces
`π_k(𝕊) ⊗ ℤ_ℓ ≅ π_k(Y)` for every `k`. -/
def ClassicalSpectrum.IsSphereCompletionAt (ℓ : ℕ) [Fact ℓ.Prime] {Y : ClassicalSpectrum}
    (f : ClassicalSpectrum.sphere ⟶ Y) : Prop :=
  ∀ k : ℤ, ∃ e : ClassicalSpectrum.sphere.Pi k ⊗[ℤ] ℤ_[ℓ] ≃+ Y.Pi k,
    ∀ x, e (x ⊗ₜ 1) = ClassicalSpectrum.piMap f k x

namespace CircleSpectrum

open Realization EqSpace MotSpaceFtOn

/-- The loop `f ∘ ι` in the space of level `1` of `Y`, `ι` TauCeti's loop around `S¹`. -/
def generatorLoop {Y : ClassicalSpectrum} (f : ClassicalSpectrum.sphere ⟶ Y) :
    (classicalLevel Y 0).X :=
  ⟨⟨fun t ↦ (f.app 0).toContinuousMap (sphereGenLoop 1 fun _ ↦ t),
      (f.app 0).toContinuousMap.continuous.comp
        ((sphereGenLoop 1).val.continuous.comp
        (continuous_pi fun _ ↦ continuous_id))⟩,
    (congrArg (f.app 0).toContinuousMap
      ((sphereGenLoop 1).property _ ⟨0, Or.inl rfl⟩)).trans (f.app 0).map_basepoint,
    (congrArg (f.app 0).toContinuousMap
      ((sphereGenLoop 1).property _ ⟨0, Or.inr rfl⟩)).trans (f.app 0).map_basepoint⟩

/-- The self-map of `S⁰` is the identity. -/
lemma rep_zero_act (c : Bool) (y : RepSphere 0 0) : (rep c 0 0).act y = y := by
  cases c
  · rfl
  · change (-1 : C₂) • y = y
    by_cases hy : y = RepSphere.pt 0 0
    · rw [hy, RepSphere.pt_mem_fixedPoints]
    · obtain ⟨s, rfl⟩ := exists_repCube_eq 0 y hy
      rw [← repCube_symm]
      exact congrArg (repCube 0) (funext fun i ↦ i.elim0)

/-- The pointed map from `S⁰` that takes the other point to a fixed point `p`, as a constant
family. -/
def pointFamily (c : Bool) (K : EqSpace.{0}) (p : K.X) (hp : K.act p = p) :
    Family (TopCat.of I) (rep c 0 0) K where
  ν := ⟨fun q ↦ descendFun K.pt (ContinuousMap.const ((Fin 0 → I) × PUnit.{1}) p) q.2
      PUnit.unit.{1},
    (continuous_descendFun (b := 0) K.pt (ContinuousMap.const ((Fin 0 → I) × PUnit.{1}) p)
      (fun _ h _ ↦ h.choose.elim0)).comp
        (continuous_snd.prodMk (continuous_const (y := PUnit.unit.{1})))⟩
  right _ := dite_eq_left rfl
  act _ y := by
    refine (congrArg (fun z : RepSphere 0 0 ↦ descendFun K.pt
      (ContinuousMap.const ((Fin 0 → I) × PUnit.{1}) p) z PUnit.unit.{1})
        (rep_zero_act c y)).trans ?_
    have h (z : RepSphere 0 0) : K.act (descendFun K.pt
        (ContinuousMap.const ((Fin 0 → I) × PUnit.{1}) p) z PUnit.unit.{1}) =
          descendFun K.pt (ContinuousMap.const ((Fin 0 → I) × PUnit.{1}) p) z PUnit.unit.{1} := by
      by_cases hz : z = RepSphere.pt 0 0
      · rw [hz, descendFun_pt]
        exact K.act_pt
      · obtain ⟨t, rfl⟩ := exists_repCube_eq 0 z hz
        rw [descendFun_repCube _ _ (fun _ h _ ↦ h.choose.elim0)]
        exact hp
    exact (h y).symm

variable {c : Bool} {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop c} (G : GmSphere l c)

/-- The structure maps of the motivic sphere are isomorphisms. -/
lemma isIso_sphereStructureMap (d q : ℕ) : IsIso (sphereStructureMap S d q) := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso ((sphereStructureMap S d q).app V) := by
    exact (whiskerRightIso (α_ PtSSet.circle (PtSSet.sphere d)
        ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))).symm
          ((gmSpace S).obj ((SmFtSite.toSm S).op.obj V)) ≪≫
      α_ (PtSSet.circle ⊗ PtSSet.sphere d) ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))
        ((gmSpace S).obj ((SmFtSite.toSm S).op.obj V))).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- The maps `S^{2n,n} ⟶ G(Z)_n`: at `n = 0` given by the fixed point `p`, and then by the
structure maps, those of the motivic sphere being isomorphisms. -/
def unitApp (Z : CircleSpectrum c) (p : (Z.even 0).X) (hp : (Z.even 0).act p = p) :
    (n : ℕ) → (motSphereFt S n n ⟶ R.space (Z.even n))
  | 0 => sphereMap G 0 0 ≫ R.spaceMap (pointFamily c (Z.even 0) p hp) (0 : I)
  | n + 1 =>
    have := isIso_sphereStructureMap (S := S) n n
    inv (sphereStructureMap S n n) ≫ (suspP1 S).map (unitApp Z p hp n) ≫ (Z.motivic R l G).σ n

/-- *The map of motivic spectra `𝟙 ⟶ G(Z)` that a fixed point of level `0` gives.* -/
def unit (Z : CircleSpectrum c) (p : (Z.even 0).X) (hp : (Z.even 0).act p = p) :
    MotSpectrumOn.sphere S ⟶ Z.motivic R l G where
  app := unitApp G Z p hp
  comm n := by
    have := isIso_sphereStructureMap (S := S) n n
    exact IsIso.hom_inv_id_assoc (sphereStructureMap S n n) _

/-! ### The completions of the `C₂`-equivariant sphere -/

/-- *`f : 𝕊 ⟶ Z` is an `ℓ`-completion of the `C₂`-equivariant sphere spectrum*: it induces
`π_{s,w}(𝕊) ⊗ ℤ_ℓ ≅ π_{s,w}(Z)` for all `s`, `w`. -/
def IsSphereCompletionAt (ℓ : ℕ) [Fact ℓ.Prime] {Z : CircleSpectrum true}
    (f : Hom c2Sphere Z) : Prop :=
  ∀ s w : ℤ, ∃ e : c2Sphere.Pi s w ⊗[ℤ] ℤ_[ℓ] ≃+ Z.Pi s w, ∀ x, e (x ⊗ₜ 1) = piMap f s w x

/-- The point of level `0` of `Z` that the non-base point of `S⁰` goes to. -/
def unitPoint {Z : CircleSpectrum true} (f : Hom c2Sphere Z) : (Z.even 0).X :=
  (f.even 0).map (repCube 0 Fin.elim0)

lemma act_unitPoint {Z : CircleSpectrum true} (f : Hom c2Sphere Z) :
    (Z.even 0).act (unitPoint f) = unitPoint f :=
  ((f.even 0).map_act _).symm.trans (congrArg (f.even 0).map (rep_zero_act true _))

end CircleSpectrum

/-- *The maps that the completed sphere over `ℂ` induces to the homotopy groups of a completion of
the classical sphere*: `g : π_{s,w}(C)(ℂ) → π_s(Y)` is induced by a map `u : C ⟶ G(Y)` of `SH(ℂ)`
under the sphere. -/
def IsCompletedComplexStable {P : ObjectProperty (MotSpectrumOn.SH (Spec (.of ℂ)))}
    (C : SphereCompletionAt ℂ P) {Y : ClassicalSpectrum} (f : ClassicalSpectrum.sphere ⟶ Y)
    (s w : ℤ) (g : (CompletedStablePi ℂ C s w).sections →+ Y.Pi s) : Prop :=
  ∃ u : C.obj ⟶ (MotSpectrumOn.toSH _).obj
      ((CircleSpectrum.ofClassical Y).motivic complexRealization complexGmLoop complexGmSphere),
    C.map ≫ u = (MotSpectrumOn.toSH _).map
      (CircleSpectrum.unit complexGmSphere (CircleSpectrum.ofClassical Y)
        (CircleSpectrum.generatorLoop f) (CircleSpectrum.act_classicalLevel Y 0 _)) ∧
    ∀ x, g x = CircleSpectrum.complexRealize Y s w
      (((baseSections (.of ℂ) AddCommGrpCat.{0}).map ((MotSpectrumOn.SH.stablePi s w).map u ≫
        eqToHom (Functor.congr_obj
          ((MotSpectrumOn.homotopyData _).toStable_comp_stablePiLocalized s w) _))).hom x)

/-- *The maps that the completed sphere over `ℝ` induces to the homotopy groups of a completion of
the `C₂`-equivariant sphere*: `g : π_{s,w}(C)(ℝ) → π_{s,w}(Z)` is induced by a map `u : C ⟶ G(Z)`
of `SH(ℝ)` under the sphere. -/
def IsCompletedC2Stable {P : ObjectProperty (MotSpectrumOn.SH (Spec (.of ℝ)))}
    (C : SphereCompletionAt ℝ P) {Z : CircleSpectrum true}
    (f : CircleSpectrum.Hom CircleSpectrum.c2Sphere Z) (s w : ℤ)
    (g : (CompletedStablePi ℝ C s w).sections →+ Z.Pi s w) : Prop :=
  ∃ u : C.obj ⟶ (MotSpectrumOn.toSH _).obj (Z.motivic c2Realization c2GmLoop c2GmSphere),
    C.map ≫ u = (MotSpectrumOn.toSH _).map
      (CircleSpectrum.unit c2GmSphere Z (CircleSpectrum.unitPoint f)
        (CircleSpectrum.act_unitPoint f)) ∧
    ∀ x, g x = CircleSpectrum.c2Realize Z s w
      (((baseSections (.of ℝ) AddCommGrpCat.{0}).map ((MotSpectrumOn.SH.stablePi s w).map u ≫
        eqToHom (Functor.congr_obj
          ((MotSpectrumOn.homotopyData _).toStable_comp_stablePiLocalized s w) _))).hom x)

end AtlasOfSpheres

end
