import AtlasOfSpheres.ForMathlib.CategoryTheory.Action.OrbitCategory
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumHomotopy
import AtlasOfSpheres.Theory.Motivic.PointedCircle
import AtlasOfSpheres.Theory.Motivic.PointedPaths
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.AddBasepoint
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Data.ZMod.Defs
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# `C₂`-spaces as presheaves on the orbit category, the `ρ`-suspension, and `C₂`-spectra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Decision 34 (Konrad, 2026-12-19): `C₂`-spaces are modelled as on the motivic side, by presheaves of
pointed simplicial sets, here on the orbit category of `C₂` (Elmendorf's theorem: the value at
`C₂/H` is the space of `H`-fixed points). This file has the definitions of the second instance of
the stable homotopy category of sequential spectra
(`ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`), the first being `SH(S)`
(`MotivicSpectrum.lean`).

* `C2Space`: pointed `C₂`-spaces, the presheaves of pointed simplicial sets on the orbit category
  `Action.OrbitCategory C2Group` of `C₂` (`ForMathlib/CategoryTheory/Action/OrbitCategory.lean`),
  with the pointwise smash product.
* `C2Space.signSphere`: the sign representation sphere `S^σ`, the unreduced suspension of the free
  orbit `C₂/e`, pointed at a pole: the pushout of `R₊ ∧ I ⟵ R₊ ∧ ∂I ⟶ S⁰` for `R` the free orbit,
  `I` the interval and `∂I ≅ S⁰` its boundary. Its value at `C₂/e` is a circle on which `C₂`
  exchanges the two arcs, and at `C₂/C₂` the fixed points `S⁰`.
* `C2Space.rhoSusp`: the suspension `X ↦ (S¹ ∧ X) ∧ S^σ` by the regular representation sphere
  `S^ρ = S^{2,1}`, in the same form as `MotSpaceFtOn.suspP1`.
* `C2Spectrum`: the sequential spectra of `rhoSusp`, and `C2Spectrum.sphere`, the suspension
  spectrum of `S⁰`.

## Not yet here: the homotopy groups, and `SH(C₂)`

`SH(C₂)` is meant to be `HomotopyData.StableCategory` for homotopy data on `C2Spectrum`, as `SH(S)`
is for `MotSpectrumOn.homotopyData`. Those data are not defined yet. They need `π_{m+1+w,w}(X)`,
the simplicial `π_{m+1}` of the `w`-fold `σ`-loops of a fibrant replacement of `X` (levelwise Kan,
the fibrant objects of the projective model structure on presheaves) at the object `C₂/C₂`; and
the suspension map along `S^ρ ∧ X ⟶ Y` with its naturality, as `MotivicSuspensionMap.lean` and
`MotivicNaturality.lean` have it on the motivic side. Built so far: the fibrant replacement
(`C2Fibrant.lean`), `Ω^σ` (`C2Loops.lean`) and the map `R X ⟶ Ω Ω^σ R Y` of a map
`S^ρ ∧ X ⟶ Y` (`C2Suspension.lean`).

## Relation to lane E's topological `C₂`-spaces

The `C₂`-equivariant values of the atlas are proved for lane E's homotopy groups of topological
representation spheres (`C2Pi`, `C2StablePi`, `Theory/Equivariant/`). That they agree with the
homotopy groups of the spheres here, by geometric realization of simplicial `C₂`-sets, is a remark,
not a theorem: nothing in this file relates the two.

## Generality

The orbit category and its file are for any group. The rest is for `C₂` and in universe `0`: the
orbit category of `C₂` is a small category in `Type`, and its representable presheaves are
presheaves of sets in `Type`; simplicial sets in another universe would need `ULift`.

## References

* A. D. Elmendorf, *Systems of fixed point sets*, Trans. Amer. Math. Soc. 277 (1983): `G`-spaces
  and presheaves of spaces on the orbit category (not checked against a locator here, and not
  formalized).
-/

open CategoryTheory Limits MonoidalCategory TauCeti

noncomputable section

namespace AtlasOfSpheres

/-- The group `C₂ = ℤ/2`, written multiplicatively. -/
abbrev C2Group : Type := Multiplicative (ZMod 2)

/-- The orbit category of `C₂`: the orbits `C₂/e` and `C₂/C₂` and the maps of `C₂`-sets. -/
abbrev C2Orbit : Type := Action.OrbitCategory C2Group

/-- **Pointed `C₂`-spaces**: presheaves of pointed simplicial sets on the orbit category of `C₂`,
with the pointwise smash product. -/
abbrev C2Space : Type 1 := C2Orbitᵒᵖ ⥤ PointedSSet.{0}

namespace C2Space

/-- The constant presheaf with value a pointed simplicial set. -/
abbrev const (K : PointedSSet.{0}) : C2Space := (Functor.const C2Orbitᵒᵖ).obj K

/-- The discrete simplicial set on a set. -/
abbrev discrete : Type ⥤ SSet.{0} := Functor.const SimplexCategoryᵒᵖ

/-- The free orbit `C₂/e`, as a presheaf of sets on the orbit category (representable): its value
at `C₂/H` is the set of `C₂`-maps `C₂/H ⟶ C₂/e`. -/
abbrev freeOrbit : C2Orbitᵒᵖ ⥤ Type := yoneda.obj (Action.OrbitCategory.mk ⊥)

/-- The free orbit with a disjoint basepoint, `(C₂/e)₊`. -/
abbrev freeOrbitPlus : C2Space := freeOrbit ⋙ discrete ⋙ PointedSSet.addBasepoint

/-- The collapse `(C₂/e)₊ ⟶ S⁰` of the free orbit to the non-base point of the unit `S⁰`. -/
def collapse : freeOrbitPlus ⟶ 𝟙_ C2Space where
  app _ := (PointedSSet.addBasepointForgetAdjunction.homEquiv _ _).symm
    (SSet.const (PointedSSet.tensorUnitSimplex _))
  naturality _ _ _ :=
    ((PointedSSet.addBasepointForgetAdjunction.homEquiv_naturality_left_symm _ _).symm.trans
      (congrArg _ (SSet.comp_const _ _))).trans (Category.comp_id _).symm

/-- The boundary `∂I` of the interval (pointed at `1`) is `S⁰`: the identification, as a map of
constant presheaves. -/
def boundaryToUnit : const PtSSet.boundaryInterval ⟶ 𝟙_ C2Space :=
  (Functor.const C2Orbitᵒᵖ).map PtSSet.boundaryIntervalToUnit

/-- **The sign representation sphere `S^σ`**: the unreduced suspension of the free orbit, the
pushout of `(C₂/e)₊ ∧ I ⟵ (C₂/e)₊ ∧ ∂I ⟶ S⁰`, the second map the collapse followed by
`S⁰ ∧ ∂I ≅ ∂I ≅ S⁰`; pointed at the pole of the basepoint `1` of the interval `I`, the other
pole the image of `S⁰` (`C2Space.signSpherePole`). -/
def signSphere : C2Space :=
  pushout (freeOrbitPlus ◁ (Functor.const C2Orbitᵒᵖ).map PtSSet.boundaryIntervalι)
    (collapse ▷ const PtSSet.boundaryInterval ≫ (λ_ _).hom ≫ boundaryToUnit)

/-- The arcs `(C₂/e)₊ ∧ I ⟶ S^σ`. -/
abbrev signSphereArc : freeOrbitPlus ⊗ const PtSSet.interval ⟶ signSphere := pushout.inl _ _

/-- The pole `S⁰ ⟶ S^σ` that is not the base point. -/
abbrev signSpherePole : 𝟙_ C2Space ⟶ signSphere := pushout.inr _ _

/-- The pushout square of `S^σ`: on `(C₂/e)₊ ∧ ∂I` the arcs are the collapse to the pole. -/
lemma signSphereArc_condition :
    freeOrbitPlus ◁ (Functor.const C2Orbitᵒᵖ).map PtSSet.boundaryIntervalι ≫ signSphereArc =
      (collapse ▷ const PtSSet.boundaryInterval ≫ (λ_ _).hom ≫ boundaryToUnit) ≫
        signSpherePole :=
  pushout.condition

/-- The simplicial circle `S¹`, as a constant presheaf. -/
abbrev circle : C2Space := const PtSSet.circle

/-- **The `ρ`-suspension** `X ↦ (S¹ ∧ X) ∧ S^σ`, the smash product with the regular representation
sphere `S^ρ = S^{2,1}`, in the form of `MotSpaceFtOn.suspP1`. -/
def rhoSusp : C2Space ⥤ C2Space := tensorLeft circle ⋙ tensorRight signSphere

end C2Space

/-- **`C₂`-spectra**: sequential spectra of the `ρ`-suspension, sequences of pointed `C₂`-spaces
`E_n` with structure maps `(S¹ ∧ E_n) ∧ S^σ ⟶ E_{n+1}`. -/
abbrev C2Spectrum : Type 1 := SequentialSpectrum C2Space.rhoSusp

namespace C2Spectrum

/-- **The `C₂`-equivariant sphere spectrum**, the suspension spectrum
`(S⁰, S^ρ ∧ S⁰, S^ρ ∧ S^ρ ∧ S⁰, …)` of the unit `S⁰`. -/
def sphere : C2Spectrum := SequentialSpectrum.suspension (𝟙_ C2Space)

end C2Spectrum

end AtlasOfSpheres
