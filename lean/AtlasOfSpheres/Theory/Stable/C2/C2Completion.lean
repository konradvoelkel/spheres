import AtlasOfSpheres.Theory.Stable.C2.C2HomotopyData
import AtlasOfSpheres.ForMathlib.CategoryTheory.Localization.Completion

/-!
# The completed `C₂`-equivariant sphere, by its universal property

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The `C₂` half of the completion at a prime `p` (K2 of the plan of the Lean track), in `SH(C₂)`
(`C2HomotopyData.lean`), in the same form as the motivic completion of `MotivicCompletion.lean`:
the reflection to the orthogonal of a property of objects
(`ForMathlib/CategoryTheory/Localization/Completion.lean`), here of "`p` acts invertibly on all
homotopy groups". It is stated by its universal property, with no construction.

## Main definitions

* `C2Spectrum.SH.IsLocalAway p`, a property of the objects of `SH(C₂)`: `p` acts invertibly on every
  group `π_{s,w}(Z)`.
* `C2Spectrum.SH.IsComplete p E`, `C2Spectrum.SH.IsCompletion p c`: the `p`-complete objects and the
  `p`-completions.
* `C2SphereCompletionAt P`, `C2SphereCompletion p`: a completion of the sphere of `SH(C₂)` at a
  property `P`, and at `p` (`ObjectProperty.Reflection`).
* `C2CompletedStablePi C s w`: the group `π_{s,w}` of a completed sphere `C`.

## Main results

* `C2CompletedStablePi.iso`: **the homotopy groups of a completed sphere do not depend on the
  completion**, because two completions are isomorphic under the sphere.
* `C2Spectrum.SH.isIso_of_isComplete`: a `p`-completion of a `p`-complete object is an isomorphism
  (`ObjectProperty.IsReflection.isIso`).

## What is and is not proved

That a completion exists is not proved: `C2SphereCompletion p` may be empty, and a statement about
every completion is a statement only as far as one exists. In the literature it exists (Bousfield
localization at the Moore spectrum `𝟙/p`) and is `holim_n 𝟙/pⁿ`; neither the cofibre nor a homotopy
limit of our spectra is formalized. That "`p` acts invertibly on all homotopy groups" is acyclicity
for `𝟙/p`, and that "at most one map from each such object" is locality for `𝟙/p`, rest on the same
remarks as on the motivic side (`MotivicCompletion.lean`): isomorphisms of `SH(C₂)` are detected on
the homotopy groups (`C2Spectrum.isIso_toSH_map_iff` for the maps of spectra), and the class is
closed under suspensions. Not formalized.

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

/-- **`p` acts invertibly on all homotopy groups of `Z`**, a property of the objects of `SH(C₂)`.
It is meant to say `Z/p = 0`, that `Z` is acyclic for the Moore spectrum `𝟙/p` (not formalized). -/
def IsLocalAway (p : ℕ) : ObjectProperty SH :=
  fun Z ↦ ∀ s w : ℤ, IsIso (p • 𝟙 ((stablePi s w).obj Z))

/-- Being local away from `p` is invariant under isomorphism. -/
instance (p : ℕ) : (IsLocalAway p).IsClosedUnderIsomorphisms where
  of_iso {Z Z'} e h s w := by
    have := h s w
    let e' := (stablePi s w).mapIso e
    have h' : p • 𝟙 ((stablePi s w).obj Z') =
        e'.inv ≫ (p • 𝟙 ((stablePi s w).obj Z)) ≫ e'.hom := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Iso.inv_hom_id]
    rw [h']
    infer_instance

/-- **`E` is `p`-complete**: an object of `SH(C₂)` that receives at most one map from every object
on whose homotopy groups `p` acts invertibly (`ObjectProperty.complete`). -/
abbrev IsComplete (p : ℕ) (E : SH) : Prop := (IsLocalAway p).complete E

/-- **`c : X ⟶ E` is a `p`-completion of `X`**: `E` is `p`-complete, and every map from `X` to a
`p`-complete object factors through `c` in exactly one way (`ObjectProperty.IsCompletion`). -/
abbrev IsCompletion (p : ℕ) {X E : SH} (c : X ⟶ E) : Prop :=
  (IsLocalAway p).IsCompletion c

/-- A `p`-completion of an object that is itself `p`-complete is an isomorphism. -/
theorem isIso_of_isComplete (p : ℕ) {X E : SH} {c : X ⟶ E} (h : IsCompletion p c)
    (hX : IsComplete p X) : IsIso c :=
  h.isIso hX

end SH

end C2Spectrum

open C2Spectrum

/-- **A completion of the sphere of `SH(C₂)` at a property `P` of its objects**: an object with a
map from the sphere that is a `P`-completion (`ObjectProperty.Reflection` of the sphere to
`P.complete`). **The type may be empty**: that a completion exists is not proved. Any two are
isomorphic under the sphere (`ObjectProperty.Reflection.iso`). -/
abbrev C2SphereCompletionAt (P : ObjectProperty SH) : Type 1 :=
  P.complete.Reflection SH.sphere

/-- **A `p`-completion of the sphere of `SH(C₂)`**, `𝟙^∧_p`: an object with a map from the sphere
that is a `p`-completion (`C2Spectrum.SH.IsCompletion`). -/
abbrev C2SphereCompletion (p : ℕ) : Type 1 := C2SphereCompletionAt (SH.IsLocalAway p)

/-- **The homotopy group `π_{s,w}` of a completion of the sphere of `SH(C₂)`**; for a
`p`-completion it is `π_{s,w}(𝟙^∧_p) = π_{(s-w)+wσ}(𝟙^∧_p)`. -/
def C2CompletedStablePi {P : ObjectProperty SH} (C : C2SphereCompletionAt P) (s w : ℤ) :
    AddCommGrpCat.{0} :=
  (SH.stablePi s w).obj C.obj

/-- **The homotopy groups of a completed sphere do not depend on the completion**: two completions
are isomorphic under the sphere, and `π_{s,w}` is a functor on `SH(C₂)`. -/
def C2CompletedStablePi.iso {P : ObjectProperty SH} (C C' : C2SphereCompletionAt P) (s w : ℤ) :
    C2CompletedStablePi C s w ≅ C2CompletedStablePi C' s w :=
  (SH.stablePi s w).mapIso (C.iso C')

end AtlasOfSpheres
