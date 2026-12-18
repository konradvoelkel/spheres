import AtlasOfSpheres.Theory.Stable.StableEta
import AtlasOfSpheres.ForMathlib.CategoryTheory.Localization.Completion

/-!
# The completed motivic sphere, by its universal property

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas holds values of `π_{s,w}(𝟙^∧_ℓ)` and of `π_{s,w}(𝟙^∧_{ℓ,η})`, the homotopy of the motivic
sphere completed at a prime `ℓ`, or at `ℓ` and the Hopf map `η`. In the literature the completion is
the Bousfield localization of `SH(S)` at the Moore spectrum `𝟙/ℓ`, or at `𝟙/(ℓ, η)`. This file
states it by its universal property, in `SH(S)` (`MotivicSpectrum.lean`), with no construction. It
is the completion at a property of objects of any category
(`ForMathlib/CategoryTheory/Localization/Completion.lean`), for three properties of the objects of
`SH(S)`:

| the completion | the property `P` ("acyclic") |
|---|---|
| at `ℓ` | `SH.IsLocalAway ℓ`: `ℓ` acts invertibly on all homotopy sheaves |
| at `η` | `SH.IsEtaPeriodic` (`StableEta.lean`): `η` acts invertibly on all homotopy sheaves |
| at `ℓ` and `η` | `SH.IsLocalAway ℓ ⊔ SH.IsEtaPeriodic`: one of the two holds |

An object is `P`-complete if it receives at most one map from every object satisfying `P`
(`ObjectProperty.complete`), and a `P`-completion of `X` is a map `X ⟶ E` to a `P`-complete object
that is initial among such maps (`ObjectProperty.IsCompletion`).

## Main definitions

* `SH.IsLocalAway ℓ`, a property of the objects of `SH(S)`: `ℓ` acts invertibly on every homotopy
  sheaf `π_{s,w}(Z)`.
* `SH.IsComplete ℓ E`, `SH.IsCompletion ℓ c`: the `ℓ`-complete objects and the `ℓ`-completions.
* `SH.IsEtaComplete E`, `SH.IsEtaCompletion c`: the same for `η`.
* `SH.IsCompleteEta ℓ E`, `SH.IsCompletionEta ℓ c`: the same for `ℓ` and `η`.
* `SphereCompletionAt k P`: a `P`-completion of the sphere over `Spec k`, for any property `P`;
  `SphereCompletion k ℓ`, `SphereEtaCompletion k` and `SphereCompletionEta k ℓ` are the three
  cases `𝟙^∧_ℓ`, `𝟙^∧_η` and `𝟙^∧_{ℓ,η}`.
* `CompletedStablePi k C s w`: the homotopy sheaf `π_{s,w}` of the completed sphere `C`.

## Main results

* `SH.isCompleteEta_iff`: **an object is complete at `ℓ` and `η` if and only if it is `ℓ`-complete
  and `η`-complete** (`ObjectProperty.complete_sup`).
* `CompletedStablePi.iso`: **the homotopy sheaves of a completed sphere do not depend on the
  completion**, because two completions are isomorphic under the sphere
  (`ObjectProperty.IsReflection.iso`).

## What is used from Mathlib and TauCeti

The general file states a completion with Mathlib's `ObjectProperty.isLocal` (the maps that induce
bijections on the maps to a class of objects), and says there what of Mathlib does not fit
(`rightOrthogonal` needs zero morphisms, which our `SH(S)` does not have in Lean). TauCeti's
`ObjectProperty.isLocalization_leftAdjoint_isLocal` (a reflector is a localization at the local
maps) is about a completion functor that exists; nothing here needs it, the proof of existence
will.

## What is and is not proved

The statements of the atlas about a completed sphere are stated for every `C : SphereCompletion k ℓ`
(or `SphereCompletionEta k ℓ`). **That a completion exists is not proved here**; without one such a
statement would be empty. In the literature it exists (Bousfield localization in a presentable
stable category) and `𝟙^∧_ℓ` is `holim_n 𝟙/ℓⁿ`. Neither the cofibre `𝟙/ℓⁿ` nor a homotopy limit of
our spectra is formalized, and no triangulated structure of `SH(S)`: the definitions above avoid
them. That they describe the completions of the literature rests on these remarks, which are ours
and not formalized:

* The isomorphisms of `SH(S)` are detected on the homotopy sheaves, so `SH.IsLocalAway ℓ Z` says
  that `ℓ : Z ⟶ Z` is invertible, that is `Z/ℓ = 0`: `Z` is acyclic for `𝟙/ℓ`. In the same way
  `SH.IsEtaPeriodic Z` says `Z/η = 0`, given that the map `η` of `StableEta.lean` is the
  multiplication by the Hopf map up to a sign (not formalized, see there).
* These classes are closed under all suspensions, so "at most one map from every such `Z`" is
  `[Z, E]_{*,*} = 0`: `E` is local for `𝟙/ℓ` (for `𝟙/η`).
* An object is local for `𝟙/(ℓ, η)` if and only if it is local for `𝟙/ℓ` and for `𝟙/η`: the
  localization at `𝟙/(ℓ, η)` is the `η`-completion of the `ℓ`-completion. With
  `SH.isCompleteEta_iff` the complete objects for "`ℓ` or `η` acts invertibly" are these.

## Generality

Any base scheme for the properties of objects; `SphereCompletionAt` is stated over `Spec k` for a
commutative ring `k` and for any property of the objects of `SH(k)`, because the generated
statements of the atlas are over a ring. Nothing is special to the sphere except
`SphereCompletionAt` itself. What holds in every category is in the general file.

## References

* A. K. Bousfield, *The localization of spectra with respect to homology*, Topology 18 (1979):
  local objects, and the localization at a Moore spectrum. Not read for this file, so without a
  locator.
* The completion at `ℓ` and `η` of the motivic sphere is the one of P. Hu, I. Kriz, K. Ormsby,
  *Convergence of the motivic Adams spectral sequence*, J. K-Theory 7 (2011), Theorem 1, as the
  atlas cites it; the paper was not read for this file.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpectrumOn

namespace SH

/-- **`ℓ` acts invertibly on all homotopy sheaves of `Z`**: equivalently `Z/ℓ = 0`, that is, `Z` is
acyclic for the Moore spectrum `𝟙/ℓ`. A property of the objects of `SH(S)`. -/
def IsLocalAway (ℓ : ℕ) : ObjectProperty (SH S) :=
  fun Z ↦ ∀ s w : ℤ, IsIso (ℓ • 𝟙 ((stablePi s w).obj Z))

instance (ℓ : ℕ) : (IsLocalAway (S := S) ℓ).IsClosedUnderIsomorphisms where
  of_iso {Z Z'} e h s w := by
    have := h s w
    let e' := (stablePi s w).mapIso e
    have h' : ℓ • 𝟙 ((stablePi s w).obj Z') =
        e'.inv ≫ (ℓ • 𝟙 ((stablePi s w).obj Z)) ≫ e'.hom := by
      simp
    rw [h']
    infer_instance

/-- **`E` is `ℓ`-complete**: an object of `SH(S)` that receives at most one map from every object on
whose homotopy sheaves `ℓ` acts invertibly (`ObjectProperty.complete`). -/
abbrev IsComplete (ℓ : ℕ) (E : SH S) : Prop := (IsLocalAway ℓ).complete E

/-- **`c : X ⟶ E` is an `ℓ`-completion of `X`**: `E` is `ℓ`-complete, and every map from `X` to an
`ℓ`-complete object factors through `c` in exactly one way (`ObjectProperty.IsCompletion`). -/
abbrev IsCompletion (ℓ : ℕ) {X E : SH S} (c : X ⟶ E) : Prop := (IsLocalAway ℓ).IsCompletion c

/-- **`E` is `η`-complete**: an object of `SH(S)` that receives at most one map from every object on
whose homotopy sheaves `η` acts invertibly. -/
abbrev IsEtaComplete (E : SH S) : Prop := IsEtaPeriodic.complete E

/-- **`c : X ⟶ E` is an `η`-completion of `X`**: `E` is `η`-complete and `c` is initial among the
maps from `X` to `η`-complete objects. -/
abbrev IsEtaCompletion {X E : SH S} (c : X ⟶ E) : Prop := IsEtaPeriodic.IsCompletion c

/-- **`E` is complete at `ℓ` and `η`**: an object of `SH(S)` that receives at most one map from
every object on whose homotopy sheaves `ℓ` acts invertibly or `η` acts invertibly. -/
abbrev IsCompleteEta (ℓ : ℕ) (E : SH S) : Prop := (IsLocalAway ℓ ⊔ IsEtaPeriodic).complete E

/-- **`c : X ⟶ E` is a completion of `X` at `ℓ` and `η`**: `E` is complete at `ℓ` and `η`, and `c`
is initial among the maps from `X` to such objects. -/
abbrev IsCompletionEta (ℓ : ℕ) {X E : SH S} (c : X ⟶ E) : Prop :=
  (IsLocalAway ℓ ⊔ IsEtaPeriodic).IsCompletion c

/-- **An object is complete at `ℓ` and `η` if and only if it is `ℓ`-complete and `η`-complete.** -/
theorem isCompleteEta_iff (ℓ : ℕ) (E : SH S) :
    IsCompleteEta ℓ E ↔ IsComplete ℓ E ∧ IsEtaComplete E :=
  iff_of_eq (congrFun (ObjectProperty.complete_sup (IsLocalAway ℓ) IsEtaPeriodic) E)

end SH

end MotSpectrumOn

open MotSpectrumOn

/-- **A completion of the motivic sphere spectrum over `Spec k` at a property `P` of the objects of
`SH(k)`**: an object of `SH(k)` with a map from the sphere that is a `P`-completion
(`ObjectProperty.IsCompletion`). Any two are isomorphic under the sphere
(`ObjectProperty.IsReflection.iso`). -/
structure SphereCompletionAt (k : Type u) [CommRing k]
    (P : ObjectProperty (SH (Spec (CommRingCat.of k)))) where
  /-- The completed sphere. -/
  obj : SH (Spec (CommRingCat.of k))
  /-- The map from the sphere. -/
  map : SH.sphere (Spec (CommRingCat.of k)) ⟶ obj
  /-- The map from the sphere is a completion. -/
  isCompletion : P.IsCompletion map

/-- **An `ℓ`-completion of the motivic sphere spectrum over `Spec k`**: an object of `SH(k)` with a
map from the sphere that is an `ℓ`-completion (`SH.IsCompletion`). -/
abbrev SphereCompletion (k : Type u) [CommRing k] (ℓ : ℕ) : Type (u + 1) :=
  SphereCompletionAt k (SH.IsLocalAway ℓ)

/-- **An `η`-completion of the motivic sphere spectrum over `Spec k`**, `𝟙^∧_η`: an object of
`SH(k)` with a map from the sphere that is an `η`-completion (`SH.IsEtaCompletion`). -/
abbrev SphereEtaCompletion (k : Type u) [CommRing k] : Type (u + 1) :=
  SphereCompletionAt k SH.IsEtaPeriodic

/-- **A completion of the motivic sphere spectrum over `Spec k` at `ℓ` and `η`**, `𝟙^∧_{ℓ,η}`: an
object of `SH(k)` with a map from the sphere that is a completion at `ℓ` and `η`
(`SH.IsCompletionEta`). -/
abbrev SphereCompletionEta (k : Type u) [CommRing k] (ℓ : ℕ) : Type (u + 1) :=
  SphereCompletionAt k (SH.IsLocalAway ℓ ⊔ SH.IsEtaPeriodic)

/-- **The homotopy sheaf `π_{s,w}` of a completion of the motivic sphere** over `Spec k`; for an
`ℓ`-completion it is `π_{s,w}(𝟙^∧_ℓ)`, for a completion at `ℓ` and `η` it is
`π_{s,w}(𝟙^∧_{ℓ,η})`. -/
def CompletedStablePi (k : Type u) [CommRing k] {P : ObjectProperty (SH (Spec (CommRingCat.of k)))}
    (C : SphereCompletionAt k P) (s w : ℤ) : AbSheaf k :=
  (SH.stablePi s w).obj C.obj

/-- **The homotopy sheaves of a completed sphere do not depend on the completion**: two completions
are isomorphic under the sphere (`ObjectProperty.IsReflection.iso`), and `π_{s,w}` is a functor on
`SH(k)`. -/
theorem CompletedStablePi.iso (k : Type u) [CommRing k]
    {P : ObjectProperty (SH (Spec (CommRingCat.of k)))} (C C' : SphereCompletionAt k P) (s w : ℤ) :
    AbSheaf.Iso (CompletedStablePi k C s w) (CompletedStablePi k C' s w) :=
  ⟨(SH.stablePi s w).mapIso (C.isCompletion.iso C'.isCompletion)⟩

end AtlasOfSpheres
