import AtlasOfSpheres.Theory.Stable.Motivic.StableEta
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumCompletion

/-!
# The completed motivic sphere, by its universal property

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas holds values of `π_{s,w}(𝟙^∧_ℓ)` and of `π_{s,w}(𝟙^∧_{ℓ,η})`, the homotopy of the motivic
sphere completed at a prime `ℓ`, or at `ℓ` and the Hopf map `η`. In the literature the completion is
the Bousfield localization of `SH(S)` at the Moore spectrum `𝟙/ℓ`, or at `𝟙/(ℓ, η)`. This file
states it by its universal property, in `SH(S)` (`MotivicSpectrum.lean`), with no construction. It
is the reflection to the orthogonal of a property of objects, in any category
(`ForMathlib/CategoryTheory/Localization/Reflection.lean`), for three properties of the objects of
`SH(S)`:

```
| the completion | the property `P` whose orthogonal is taken |
|---|---|
| at `ℓ` | `(stableFrame S).IsLocalAway ℓ`: `ℓ` acts invertibly on all homotopy sheaves |
| at `η` | `SH.IsEtaPeriodic` (`StableEta.lean`): `η` acts invertibly on all homotopy sheaves |
| at `ℓ` and `η` | `(stableFrame S).IsLocalAway ℓ ⊔ SH.IsEtaPeriodic`: one of the two holds |
```

In the first two rows `P` is meant to be the class of acyclic objects of `𝟙/ℓ` and of `𝟙/η` (not
formalized, see below). In the third row it is not the class of acyclic objects of `𝟙/(ℓ, η)`,
which is larger (`Z/(ℓ, η) = 0`); it is meant to have the same orthogonal (not formalized).

An object is complete at `P` if it receives at most one map from every object satisfying `P`, that
is, if it is in the right orthogonal of `P` (`ObjectProperty.rightOrthogonal'`), and a completion of
`X` at `P` is a map `X ⟶ E` to such an object that is initial among such maps
(`ObjectProperty.IsReflection`). We call this a completion only here, in a stable setting and for a
class closed under all shifts; the general file says why.

The completion at `ℓ`, the completed sphere and its homotopy sheaves are the general construction
for the stable frame `MotSpectrumOn.stableFrame S`
(`ForMathlib/CategoryTheory/SequentialSpectrumCompletion.lean`), shared with `SH(C₂)`; the names
`SH.IsLocalAway`, `SH.IsComplete` and `SH.IsCompletion` are deprecated aliases of the general ones.

## Main definitions

* `SequentialSpectrum.HomotopyData.IsLocalAway`, `IsComplete`, `IsCompletion`, for
  `MotSpectrumOn.stableFrame S`: the objects of `SH(S)` on whose homotopy sheaves `ℓ` acts
  invertibly, the `ℓ`-complete objects and the `ℓ`-completions.
* `SH.IsCompleteAtEta E`, `SH.IsCompletionAtEta c`: the same for `η`.
* `SH.IsCompleteAtPrimeEta ℓ E`, `SH.IsCompletionAtPrimeEta ℓ c`: the same for `ℓ` and `η`.
* `SphereCompletionAt k P`: a completion of the sphere over `Spec k` at a property `P`
  (`ObjectProperty.Reflection` of the sphere to `P.rightOrthogonal'`); `SphereCompletion k ℓ`,
  `SphereCompletionAtEta k` and `SphereCompletionAtPrimeEta k ℓ` are the three cases `𝟙^∧_ℓ`,
  `𝟙^∧_η` and `𝟙^∧_{ℓ,η}`.
* `CompletedStablePi k C s w`: the homotopy sheaf `π_{s,w}` of the completed sphere `C`.

## Main results

* `SH.isCompleteAtPrimeEta_iff`: *an object is complete at `ℓ` and `η` if and only if it is
  `ℓ`-complete and `η`-complete* (`ObjectProperty.rightOrthogonal'_sup`).
* `CompletedStablePi.iso`: *the homotopy sheaves of a completed sphere do not depend on the
  completion*, because two completions are isomorphic under the sphere
  (`SequentialSpectrum.StableFrame.completedStablePiIso`).

## What is used from Mathlib and TauCeti

The general file states a completion with Mathlib's `ObjectProperty.isLocal` (the maps that induce
bijections on the maps to a class of objects), and says there what of Mathlib does not fit
(`rightOrthogonal` needs zero morphisms, which our `SH(S)` does not have in Lean). TauCeti's
`ObjectProperty.isLocalization_leftAdjoint_isLocal` (a reflector is a localization at the local
maps) is about a completion functor that exists; nothing here needs it, the proof of existence
will.

## What is and is not proved

The statements of the atlas about a completed sphere are stated for every `C : SphereCompletion k ℓ`
(or `SphereCompletionAtPrimeEta k ℓ`). *That a completion exists is not proved here*; without
one such a statement would be empty. In the literature it exists (Bousfield localization in a
presentable stable category) and `𝟙^∧_ℓ` is `holim_n 𝟙/ℓⁿ`. Neither the cofibre `𝟙/ℓⁿ` nor a
homotopy limit of our spectra is formalized, and no triangulated structure of `SH(S)`: the
definitions above avoid them. That they describe the completions of the literature rests on these
remarks, which are ours and not formalized:

* The isomorphisms of `SH(S)` are detected on the homotopy sheaves, so `IsLocalAway ℓ Z` says
  that `ℓ : Z ⟶ Z` is invertible, that is `Z/ℓ = 0`: `Z` is acyclic for `𝟙/ℓ`. In the same way
  `SH.IsEtaPeriodic Z` says `Z/η = 0`, given that the map `η` of `StableEta.lean` is the
  multiplication by the Hopf map up to a sign (not formalized, see there).
* These classes are closed under all suspensions, so "at most one map from every such `Z`" is
  `[Z, E]_{*,*} = 0`: `E` is local for `𝟙/ℓ` (for `𝟙/η`).
* An object is local for `𝟙/(ℓ, η)` if and only if it is local for `𝟙/ℓ` and for `𝟙/η`: the
  localization at `𝟙/(ℓ, η)` is the `η`-completion of the `ℓ`-completion. With
  `SH.isCompleteAtPrimeEta_iff` the complete objects for "`ℓ` or `η` acts invertibly" are these.

## Generality

Any base scheme for the properties of objects; `SphereCompletionAt` is stated over `Spec k` for a
commutative ring `k` and for any property of the objects of `SH(k)`, because the generated
statements of the atlas are over a ring. Nothing is special to the sphere except
`SphereCompletionAt` itself. What holds in every category is in the general file.

## References

* A. K. Bousfield, _The localization of spectra with respect to homology_, Topology 18 (1979):
  local objects, and the localization at a Moore spectrum. Not read for this file, so without a
  locator.
* P. Hu, I. Kriz, K. Ormsby, _Convergence of the motivic Adams spectral sequence_, J. K-Theory 7
  (2011): the source the atlas cites for the completion at `ℓ` and `η` of the motivic sphere. Not
  read for this file, so without a locator; that the definition here is the completion of that
  paper is not checked.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpectrumOn

namespace SH

/-- `ℓ` acts invertibly on all homotopy sheaves of `Z`. -/
@[deprecated SequentialSpectrum.HomotopyData.IsLocalAway +typeChanged (since := "2026-12-20")]
abbrev IsLocalAway (ℓ : ℕ) : ObjectProperty (SH S) := (stableFrame S).IsLocalAway ℓ

/-- `E` is `ℓ`-complete. -/
@[deprecated SequentialSpectrum.HomotopyData.IsComplete +typeChanged (since := "2026-12-20")]
abbrev IsComplete (ℓ : ℕ) (E : SH S) : Prop := (stableFrame S).IsComplete ℓ E

/-- `c : X ⟶ E` is an `ℓ`-completion of `X`. -/
@[deprecated SequentialSpectrum.HomotopyData.IsCompletion +typeChanged (since := "2026-12-20")]
abbrev IsCompletion (ℓ : ℕ) {X E : SH S} (c : X ⟶ E) : Prop := (stableFrame S).IsCompletion ℓ c

/-- *`E` is `η`-complete*: an object of `SH(S)` that receives at most one map from every object on
whose homotopy sheaves `η` acts invertibly. -/
abbrev IsCompleteAtEta (E : SH S) : Prop := IsEtaPeriodic.rightOrthogonal' E

/-- *`c : X ⟶ E` is an `η`-completion of `X`*: `E` is `η`-complete and `c` is initial among the
maps from `X` to `η`-complete objects. -/
abbrev IsCompletionAtEta {X E : SH S} (c : X ⟶ E) : Prop :=
  IsEtaPeriodic.rightOrthogonal'.IsReflection c

/-- *`E` is complete at `ℓ` and `η`*: an object of `SH(S)` that receives at most one map from
every object on whose homotopy sheaves `ℓ` acts invertibly or `η` acts invertibly. -/
abbrev IsCompleteAtPrimeEta (ℓ : ℕ) (E : SH S) : Prop :=
  ((stableFrame S).IsLocalAway ℓ ⊔ IsEtaPeriodic).rightOrthogonal' E

/-- *`c : X ⟶ E` is a completion of `X` at `ℓ` and `η`*: `E` is complete at `ℓ` and `η`, and `c`
is initial among the maps from `X` to such objects. -/
abbrev IsCompletionAtPrimeEta (ℓ : ℕ) {X E : SH S} (c : X ⟶ E) : Prop :=
  ((stableFrame S).IsLocalAway ℓ ⊔ IsEtaPeriodic).rightOrthogonal'.IsReflection c

/-- *An object is complete at `ℓ` and `η` if and only if it is `ℓ`-complete and `η`-complete.* -/
theorem isCompleteAtPrimeEta_iff (ℓ : ℕ) (E : SH S) :
    IsCompleteAtPrimeEta ℓ E ↔ (stableFrame S).IsComplete ℓ E ∧ IsCompleteAtEta E :=
  iff_of_eq (congrFun
    (ObjectProperty.rightOrthogonal'_sup ((stableFrame S).IsLocalAway ℓ) IsEtaPeriodic) E)

end SH

end MotSpectrumOn

open MotSpectrumOn

/-- *A completion of the motivic sphere spectrum over `Spec k` at a property `P` of the objects of
`SH(k)`*: an object `obj` of `SH(k)` with a map `map` from the sphere that is a completion at
`P` (`isReflection`; `ObjectProperty.Reflection` of the sphere to `P.rightOrthogonal'`). *The type
may be empty*: that a completion exists is not proved, so a statement about every completion is a
statement only as far as one exists. Any two are isomorphic under the sphere
(`ObjectProperty.Reflection.iso`). -/
abbrev SphereCompletionAt (k : Type u) [CommRing k]
    (P : ObjectProperty (SH (Spec (CommRingCat.of k)))) : Type (u + 1) :=
  (stableFrame (Spec (CommRingCat.of k))).SphereCompletionAt P

/-- *An `ℓ`-completion of the motivic sphere spectrum over `Spec k`*: an object of `SH(k)` with a
map from the sphere that is an `ℓ`-completion (`SH.IsCompletion`). -/
abbrev SphereCompletion (k : Type u) [CommRing k] (ℓ : ℕ) : Type (u + 1) :=
  SphereCompletionAt k ((stableFrame (Spec (CommRingCat.of k))).IsLocalAway ℓ)

/-- *An `η`-completion of the motivic sphere spectrum over `Spec k`*, `𝟙^∧_η`: an object of
`SH(k)` with a map from the sphere that is an `η`-completion (`SH.IsCompletionAtEta`). -/
abbrev SphereCompletionAtEta (k : Type u) [CommRing k] : Type (u + 1) :=
  SphereCompletionAt k SH.IsEtaPeriodic

/-- *A completion of the motivic sphere spectrum over `Spec k` at `ℓ` and `η`*, `𝟙^∧_{ℓ,η}`: an
object of `SH(k)` with a map from the sphere that is a completion at `ℓ` and `η`
(`SH.IsCompletionAtPrimeEta`). -/
abbrev SphereCompletionAtPrimeEta (k : Type u) [CommRing k] (ℓ : ℕ) : Type (u + 1) :=
  SphereCompletionAt k ((stableFrame (Spec (CommRingCat.of k))).IsLocalAway ℓ ⊔ SH.IsEtaPeriodic)

/-- *The homotopy sheaf `π_{s,w}` of a completion of the motivic sphere* over `Spec k`; for an
`ℓ`-completion it is `π_{s,w}(𝟙^∧_ℓ)`, for a completion at `ℓ` and `η` it is
`π_{s,w}(𝟙^∧_{ℓ,η})`. -/
def CompletedStablePi (k : Type u) [CommRing k] {P : ObjectProperty (SH (Spec (CommRingCat.of k)))}
    (C : SphereCompletionAt k P) (s w : ℤ) : AbSheaf k :=
  SequentialSpectrum.StableFrame.completedStablePi C s w

/-- *The homotopy sheaves of a completed sphere do not depend on the completion*: two completions
are isomorphic under the sphere (`ObjectProperty.Reflection.iso`), and `π_{s,w}` is a functor on
`SH(k)`. -/
theorem CompletedStablePi.iso (k : Type u) [CommRing k]
    {P : ObjectProperty (SH (Spec (CommRingCat.of k)))} (C C' : SphereCompletionAt k P) (s w : ℤ) :
    AbSheaf.Iso (CompletedStablePi k C s w) (CompletedStablePi k C' s w) :=
  ⟨SequentialSpectrum.StableFrame.completedStablePiIso C C' s w⟩

end AtlasOfSpheres
