import AtlasOfSpheres.Theory.Stable.C2.C2HomotopyData
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumCompletion

/-!
# The completed `C₂`-equivariant sphere, by its universal property

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The `C₂` half of the completion at a prime `p` (K2 of the plan of the Lean track), in `SH(C₂)`
(`C2HomotopyData.lean`), in the same form as the motivic completion of `MotivicCompletion.lean`:
the reflection to the orthogonal of a property of objects
(`ForMathlib/CategoryTheory/Localization/Completion.lean`), here of "`p` acts invertibly on all
homotopy groups". It is stated by its universal property, with no construction.

The general part, `p`-local objects, `p`-complete objects, completions and the homotopy objects of
a completed sphere, is stated once for every stable frame
(`ForMathlib/CategoryTheory/SequentialSpectrumCompletion.lean`); here it is applied to
`C2Spectrum.stableFrame`. The names `C2Spectrum.SH.IsLocalAway`, `SH.IsComplete`,
`SH.IsCompletion`, `SH.isIso_of_isComplete` and `C2CompletedStablePi.iso` are deprecated aliases
of the general ones.

## Main definitions

* `C2SphereCompletionAt P`, `C2SphereCompletion p`: a completion of the sphere of `SH(C₂)` at a
  property `P`, and at `p` (`SequentialSpectrum.StableFrame.SphereCompletionAt`, with
  `stableFrame.IsLocalAway p`: `p` acts invertibly on every group `π_{s,w}(Z)`).
* `C2CompletedStablePi C s w`: the group `π_{s,w}` of a completed sphere `C`.

## Main results

* `SequentialSpectrum.StableFrame.completedStablePiIso`: **the homotopy groups of a completed
  sphere do not depend on the completion**, because two completions are isomorphic under the
  sphere.

## What is and is not proved

That a completion exists is not proved: `C2SphereCompletion p` may be empty, and a statement about
every completion is a statement only as far as one exists. In the literature it exists (Bousfield
localization at the Moore spectrum `𝟙/p`) and is `holim_n 𝟙/pⁿ`; neither the cofibre nor a homotopy
limit of our spectra is formalized. That "`p` acts invertibly on all homotopy groups" is acyclicity
for `𝟙/p`, and that "at most one map from each such object" is locality for `𝟙/p`, rest on the same
remarks as on the motivic side (`MotivicCompletion.lean`): isomorphisms of `SH(C₂)` are detected
on the homotopy groups (`HomotopyData.isIso_toStable_map_iff` for the maps of spectra), and the
class is closed under suspensions. Not formalized.

**Not here: the realization of a completed sphere.** The atlas compares the stems of the completed
motivic sphere over `ℝ` with those of the completed `C₂`-equivariant sphere along Betti realization.
The realization of this library (`StableC2Realization.lean`) is a map of the stems of the sphere
itself, into the topological groups of lane E; there is no functor `SH(ℝ) ⥤ SH(C₂)` that a completed
sphere could be sent along, and no completion on the topological side.

## Generality

`C₂` and universe `0`, as in `C2Spectrum.lean`; any natural number `p`, any property `P` for
`C2SphereCompletionAt`.

## References

* A. K. Bousfield, *The localization of spectra with respect to homology*, Topology 18 (1979):
  local objects, and the localization at a Moore spectrum. Not read for this file, so without a
  locator.
* J. Heller and K. Ormsby, *Galois equivariance and stable motivic homotopy theory*, Trans. Amer.
  Math. Soc. 368 (2016): the completions `X^∧_p` of `C₂`-spectra that the atlas cites. Not read
  for this file, so without a locator; that the definition here is the completion of that paper is
  not checked.
-/

open CategoryTheory Limits

noncomputable section

namespace AtlasOfSpheres

namespace C2Spectrum

namespace SH

/-- `p` acts invertibly on all homotopy groups of `Z`. -/
@[deprecated SequentialSpectrum.HomotopyData.IsLocalAway +typeChanged (since := "2026-12-20")]
abbrev IsLocalAway (p : ℕ) : ObjectProperty SH := stableFrame.IsLocalAway p

/-- `E` is `p`-complete. -/
@[deprecated SequentialSpectrum.HomotopyData.IsComplete +typeChanged (since := "2026-12-20")]
abbrev IsComplete (p : ℕ) (E : SH) : Prop := stableFrame.IsComplete p E

/-- `c : X ⟶ E` is a `p`-completion of `X`. -/
@[deprecated SequentialSpectrum.HomotopyData.IsCompletion +typeChanged (since := "2026-12-20")]
abbrev IsCompletion (p : ℕ) {X E : SH} (c : X ⟶ E) : Prop := stableFrame.IsCompletion p c

/-- A `p`-completion of an object that is itself `p`-complete is an isomorphism. -/
@[deprecated SequentialSpectrum.HomotopyData.isIso_of_isComplete +typeChanged
  (since := "2026-12-20")]
theorem isIso_of_isComplete (p : ℕ) {X E : SH} {c : X ⟶ E} (h : stableFrame.IsCompletion p c)
    (hX : stableFrame.IsComplete p X) : IsIso c :=
  stableFrame.isIso_of_isComplete p h hX

end SH

end C2Spectrum

open C2Spectrum

/-- **A completion of the sphere of `SH(C₂)` at a property `P` of its objects**: an object with a
map from the sphere that is a `P`-completion (`SequentialSpectrum.StableFrame.SphereCompletionAt`).
**The type may be empty**: that a completion exists is not proved. Any two are isomorphic under the
sphere (`ObjectProperty.Reflection.iso`). -/
abbrev C2SphereCompletionAt (P : ObjectProperty SH) : Type 1 := stableFrame.SphereCompletionAt P

/-- **A `p`-completion of the sphere of `SH(C₂)`**, `𝟙^∧_p`: an object with a map from the sphere
that is a `p`-completion (`SequentialSpectrum.HomotopyData.IsCompletion`). -/
abbrev C2SphereCompletion (p : ℕ) : Type 1 := C2SphereCompletionAt (stableFrame.IsLocalAway p)

/-- **The homotopy group `π_{s,w}` of a completion of the sphere of `SH(C₂)`**; for a
`p`-completion it is `π_{s,w}(𝟙^∧_p) = π_{(s-w)+wσ}(𝟙^∧_p)`. -/
abbrev C2CompletedStablePi {P : ObjectProperty SH} (C : C2SphereCompletionAt P) (s w : ℤ) :
    AddCommGrpCat.{0} :=
  SequentialSpectrum.StableFrame.completedStablePi C s w

/-- The homotopy groups of a completed sphere do not depend on the completion. -/
@[deprecated SequentialSpectrum.StableFrame.completedStablePiIso +typeChanged
  (since := "2026-12-20")]
abbrev C2CompletedStablePi.iso {P : ObjectProperty SH} (C C' : C2SphereCompletionAt P) (s w : ℤ) :
    C2CompletedStablePi C s w ≅ C2CompletedStablePi C' s w :=
  SequentialSpectrum.StableFrame.completedStablePiIso C C' s w

end AtlasOfSpheres
