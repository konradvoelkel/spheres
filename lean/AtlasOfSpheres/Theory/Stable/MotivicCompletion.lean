import AtlasOfSpheres.Theory.Stable.MotivicSpectrum

/-!
# The completed motivic sphere, by its universal property

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas holds values of `π_{s,w}(𝟙^∧_ℓ)`, the homotopy of the motivic sphere completed at a prime
`ℓ`. The completion is the Bousfield localization of `SH(S)` at the Moore spectrum `𝟙/ℓ`. This file
states it by its universal property, in `SH(S)` (`MotivicSpectrum.lean`), with no construction:

* `SH.IsLocalAway ℓ Z`: `ℓ` acts invertibly on every homotopy sheaf `π_{s,w}(Z)`. As the
  isomorphisms of `SH(S)` are detected on the homotopy sheaves, this says that `ℓ : Z → Z` is
  invertible, that is `Z/ℓ = 0`: the objects that are acyclic for `𝟙/ℓ`.
* `SH.IsComplete ℓ E`: `E` receives at most one map from every such `Z` (the zero map). The class
  of these `Z` is closed under all suspensions, so this is `[Z, E]_{*,*} = 0`: the objects that are
  local for `𝟙/ℓ`.
* `SH.IsCompletion ℓ c`, for `c : X ⟶ E`: `E` is `ℓ`-complete and `c` is initial among the maps from
  `X` to `ℓ`-complete objects.
* Two completions of `X` are isomorphic under `X` (`SH.IsCompletion.iso`), so their homotopy sheaves
  are isomorphic (`SH.IsCompletion.stablePiIso`).
* `SphereCompletion k ℓ` is an `ℓ`-completion of the sphere over `Spec k`, and
  `CompletedStablePi k C s w` its homotopy sheaf `π_{s,w}(𝟙^∧_ℓ)`; it does not depend on `C`
  (`CompletedStablePi.iso`).

## What is and is not proved

The statements of the atlas about `𝟙^∧_ℓ` are stated for every `C : SphereCompletion k ℓ`. **That a
completion exists is not proved here**; without one such a statement would be empty. In the literature
it exists (Bousfield localization in a presentable stable category) and is `holim_n 𝟙/ℓⁿ`. Neither
the cofibre `𝟙/ℓⁿ` nor a homotopy limit of our spectra is formalized, and no triangulated structure
of `SH(S)`: the definitions above avoid them. That they describe the completion of the literature
rests on the two remarks in the list above (our arguments) and on what `SH(S)` rests on
(`MotivicSpectrum.lean`). The completion at `2` and `η` is not defined: it needs the action of `η` on
the homotopy sheaves of a spectrum.

## References

* A. K. Bousfield, *The localization of spectra with respect to homology*, Topology 18 (1979),
  §§1 and 2 (local objects, and the localization at a Moore spectrum).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpectrumOn

namespace SH

/-- `ℓ` acts invertibly on all homotopy sheaves of `Z`: equivalently `Z/ℓ = 0`, that is, `Z` is
acyclic for the Moore spectrum `𝟙/ℓ`. -/
def IsLocalAway (ℓ : ℕ) (Z : SH S) : Prop :=
  ∀ s w : ℤ, IsIso (ℓ • 𝟙 ((stablePi s w).obj Z))

/-- **`E` is `ℓ`-complete**: an object of `SH(S)` that receives at most one map from every object on
whose homotopy sheaves `ℓ` acts invertibly. -/
def IsComplete (ℓ : ℕ) (E : SH S) : Prop :=
  ∀ Z : SH S, IsLocalAway ℓ Z → Subsingleton (Z ⟶ E)

/-- **`c : X ⟶ E` is an `ℓ`-completion of `X`**: `E` is `ℓ`-complete, and every map from `X` to an
`ℓ`-complete object factors through `c` in exactly one way. -/
structure IsCompletion (ℓ : ℕ) {X E : SH S} (c : X ⟶ E) : Prop where
  isComplete : IsComplete ℓ E
  bijective : ∀ W : SH S, IsComplete ℓ W → Function.Bijective fun g : E ⟶ W ↦ c ≫ g

lemma IsLocalAway.of_iso {ℓ : ℕ} {Z Z' : SH S} (e : Z ≅ Z') (h : IsLocalAway ℓ Z) :
    IsLocalAway ℓ Z' := fun s w ↦ by
  have := h s w
  let e' := (stablePi s w).mapIso e
  have h' : ℓ • 𝟙 ((stablePi s w).obj Z') = e'.inv ≫ (ℓ • 𝟙 ((stablePi s w).obj Z)) ≫ e'.hom := by
    simp
  rw [h']
  infer_instance

lemma IsComplete.of_iso {ℓ : ℕ} {E E' : SH S} (e : E ≅ E') (h : IsComplete ℓ E) :
    IsComplete ℓ E' := fun Z hZ ↦
  have := h Z hZ
  ⟨fun f g ↦ by
    have := Subsingleton.elim (f ≫ e.inv) (g ≫ e.inv)
    simpa using congrArg (· ≫ e.hom) this⟩

namespace IsCompletion

variable {ℓ : ℕ} {X E E' : SH S} {c : X ⟶ E} {c' : X ⟶ E'}

/-- The map from a completion to a complete object that extends a given map. -/
def desc (h : IsCompletion ℓ c) {W : SH S} (hW : IsComplete ℓ W) (f : X ⟶ W) : E ⟶ W :=
  ((h.bijective W hW).2 f).choose

@[reassoc (attr := simp)]
lemma fac (h : IsCompletion ℓ c) {W : SH S} (hW : IsComplete ℓ W) (f : X ⟶ W) :
    c ≫ h.desc hW f = f :=
  ((h.bijective W hW).2 f).choose_spec

lemma hom_ext (h : IsCompletion ℓ c) {W : SH S} (hW : IsComplete ℓ W) {f g : E ⟶ W}
    (hfg : c ≫ f = c ≫ g) : f = g :=
  (h.bijective W hW).1 hfg

/-- **Two `ℓ`-completions of the same object are isomorphic**, by a unique isomorphism under it. -/
def iso (h : IsCompletion ℓ c) (h' : IsCompletion ℓ c') : E ≅ E' where
  hom := h.desc h'.isComplete c'
  inv := h'.desc h.isComplete c
  hom_inv_id := h.hom_ext h.isComplete (by simp)
  inv_hom_id := h'.hom_ext h'.isComplete (by simp)

@[reassoc (attr := simp)]
lemma comp_iso_hom (h : IsCompletion ℓ c) (h' : IsCompletion ℓ c') : c ≫ (h.iso h').hom = c' :=
  h.fac h'.isComplete c'

/-- The homotopy sheaves of two `ℓ`-completions of the same object are isomorphic. -/
def stablePiIso (h : IsCompletion ℓ c) (h' : IsCompletion ℓ c') (s w : ℤ) :
    (stablePi s w).obj E ≅ (stablePi s w).obj E' :=
  (stablePi s w).mapIso (h.iso h')

/-- An isomorphism onto a complete object is a completion. -/
lemma of_isIso (c : X ⟶ E) [IsIso c] (hE : IsComplete ℓ E) : IsCompletion ℓ c where
  isComplete := hE
  bijective W _ :=
    ⟨fun f g hfg ↦ (cancel_epi c).1 hfg, fun f ↦ ⟨inv c ≫ f, by simp⟩⟩

end IsCompletion

end SH

end MotSpectrumOn

open MotSpectrumOn

/-- **An `ℓ`-completion of the motivic sphere spectrum over `Spec k`**: an object of `SH(k)` with a
map from the sphere that is an `ℓ`-completion (`SH.IsCompletion`). Any two are isomorphic under the
sphere (`SH.IsCompletion.iso`). -/
structure SphereCompletion (k : Type u) [CommRing k] (ℓ : ℕ) where
  /-- The completed sphere. -/
  obj : SH (Spec (CommRingCat.of k))
  /-- The map from the sphere. -/
  map : SH.sphere (Spec (CommRingCat.of k)) ⟶ obj
  isCompletion : SH.IsCompletion ℓ map

/-- **The homotopy sheaf `π_{s,w}(𝟙^∧_ℓ)`** of an `ℓ`-completion of the motivic sphere over
`Spec k`. -/
def CompletedStablePi (k : Type u) [CommRing k] {ℓ : ℕ} (C : SphereCompletion k ℓ) (s w : ℤ) :
    AbSheaf k :=
  (SH.stablePi s w).obj C.obj

/-- `π_{s,w}(𝟙^∧_ℓ)` does not depend on the completion. -/
theorem CompletedStablePi.iso (k : Type u) [CommRing k] {ℓ : ℕ} (C C' : SphereCompletion k ℓ)
    (s w : ℤ) : AbSheaf.Iso (CompletedStablePi k C s w) (CompletedStablePi k C' s w) :=
  ⟨C.isCompletion.stablePiIso C'.isCompletion s w⟩

end AtlasOfSpheres
