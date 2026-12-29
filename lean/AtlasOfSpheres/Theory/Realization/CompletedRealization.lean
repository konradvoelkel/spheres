import Mathlib.NumberTheory.Padics.PadicIntegers
import AtlasOfSpheres.Theory.Realization.ComplexRealization
import AtlasOfSpheres.Theory.Realization.SpectrumRealization
import AtlasOfSpheres.Theory.Stable.Motivic.MotivicCompletion

/-!
# Complex realization of the completed motivic sphere

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

What the atlas says of complex realization "after completion at `ℓ`" is a statement about
`π_{s,w}(𝟙^∧_ℓ) ⟶ π_s^∧_ℓ`. No functor on the completed motivic sphere is built. Instead the map is
read through the right adjoint of realization, which is the motivic spectrum `G(Y)` of
`SpectrumRealization.lean`:

* `ClassicalSpectrum.IsSphereCompletionAt ℓ f`: `f : 𝕊 ⟶ Y` gives `π_k(𝕊) ⊗ ℤ_ℓ ≅ π_k(Y)` for all
  `k`. The stable stems are finitely generated, so such a `Y` is the `ℓ`-completion of the sphere.
* `MotSpectrumOn.realizationUnit`: the map `𝟙 ⟶ G(Y)` of motivic spectra that the unit of `Y`
  gives. The structure maps of `𝟙` are isomorphisms, so it is fixed by one point of level `0`.
* `IsCompletedComplexStable C f s w g`: `g : π_{s,w}(C)(ℂ) → π_s(Y)` is the map that some
  `u : C ⟶ G(Y)` under the sphere induces.

A statement of the atlas says that such a `g` exists and that each one has the property, for every
completion `C` of the motivic sphere and every completion `Y` of the classical one.

## What is not proved

That there is such a `u`: it would follow from `G` being right adjoint to Betti realization, and
from `G(Y)` being `ℓ`-complete. That such a `C` or such a `Y` exists. That `g` is the map of the
atlas, `complexStable`, on the classes that come from the uncompleted sphere: the two order the
coordinates of the spheres differently, so they can differ by a sign depending on `(s, w)`, which
injectivity and bijectivity do not see.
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

/-- The pointed map from `S⁰` that takes the other point to `p`, as a constant family. -/
def pointFamily (K : EqSpace.{0}) (hK : ∀ x, K.act x = x) (p : K.X) :
    Family (TopCat.of I) (rep false 0 0) K where
  ν := ⟨fun q ↦ descendFun K.pt (ContinuousMap.const ((Fin 0 → I) × PUnit.{1}) p) q.2
      PUnit.unit.{1},
    (continuous_descendFun (b := 0) K.pt (ContinuousMap.const ((Fin 0 → I) × PUnit.{1}) p)
      (fun _ h _ ↦ h.choose.elim0)).comp
        (continuous_snd.prodMk (continuous_const (y := PUnit.unit.{1})))⟩
  right _ := dite_eq_left rfl
  act _ _ := (hK _).symm

variable {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop false} (G : GmSphere l false)

/-- The structure maps of the motivic sphere are isomorphisms. -/
lemma isIso_sphereStructureMap (d q : ℕ) : IsIso (sphereStructureMap S d q) := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso ((sphereStructureMap S d q).app V) := by
    exact (whiskerRightIso (α_ PtSSet.circle (PtSSet.sphere d)
        ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))).symm
          ((gmSpace S).obj ((SmFtSite.toSm S).op.obj V)) ≪≫
      α_ (PtSSet.circle ⊗ PtSSet.sphere d) ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))
        ((gmSpace S).obj ((SmFtSite.toSm S).op.obj V))).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- The maps `S^{2n,n} ⟶ G(Y)_n`: at `n = 0` given by the loop `p`, and then by the structure maps,
those of the motivic sphere being isomorphisms. -/
def unitApp (Z : CircleSpectrum) (p : (Z.level 0).X) :
    (n : ℕ) → (motSphereFt S n n ⟶ R.space (Z.level (2 * n)))
  | 0 => sphereMap G 0 0 ≫ R.spaceMap (pointFamily (Z.level 0) (Z.act_level 0) p) (0 : I)
  | n + 1 =>
    have := isIso_sphereStructureMap (S := S) n n
    inv (sphereStructureMap S n n) ≫ (suspP1 S).map (unitApp Z p n) ≫ (Z.motivic R l G).σ n

/-- *The map of motivic spectra `𝟙 ⟶ G(Z)` that a point of level `0` gives.* -/
def unit (Z : CircleSpectrum) (p : (Z.level 0).X) :
    MotSpectrumOn.sphere S ⟶ Z.motivic R l G where
  app := unitApp G Z p
  comm n := by
    have := isIso_sphereStructureMap (S := S) n n
    exact IsIso.hom_inv_id_assoc (sphereStructureMap S n n) _

end CircleSpectrum

/-- *The maps that the completed sphere over `ℂ` induces to the homotopy groups of a completion of
the classical sphere*: `g : π_{s,w}(C)(ℂ) → π_s(Y)` is induced by a map `u : C ⟶ G(Y)` of `SH(ℂ)`
under the sphere. -/
def IsCompletedComplexStable {ℓ : ℕ} (C : SphereCompletion ℂ ℓ) {Y : ClassicalSpectrum}
    (f : ClassicalSpectrum.sphere ⟶ Y) (s w : ℤ)
    (g : (CompletedStablePi ℂ C s w).sections →+ Y.Pi s) : Prop :=
  ∃ u : C.obj ⟶ (MotSpectrumOn.toSH _).obj
      ((CircleSpectrum.ofClassical Y).motivic complexRealization complexGmLoop complexGmSphere),
    C.map ≫ u = (MotSpectrumOn.toSH _).map
      (CircleSpectrum.unit complexGmSphere (CircleSpectrum.ofClassical Y)
        (CircleSpectrum.generatorLoop f)) ∧
    ∀ x, g x = CircleSpectrum.complexRealize Y s w
      (((baseSections (.of ℂ) AddCommGrpCat.{0}).map ((MotSpectrumOn.SH.stablePi s w).map u ≫
        eqToHom (Functor.congr_obj
          ((MotSpectrumOn.homotopyData _).toStable_comp_stablePiLocalized s w) _))).hom x)

end AtlasOfSpheres

end
