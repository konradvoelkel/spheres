import AtlasOfSpheres.Theory.Stable.C2.C2HomotopyData
import AtlasOfSpheres.Theory.Presheaf.SPshCylinder
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumSmash

/-!
# Homotopic maps of `C₂`-spectra are equal in `SH(C₂)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The `C₂` instance of `MotivicSpectrumHomotopy.lean`, and the first step (C2C.1) towards the
existence of completions in `SH(C₂)` (`C2Completion.lean`). A homotopy of maps `f f' : E ⟶ F` of
`C₂`-spectra is a map `Δ[1]₊ ∧ E ⟶ F` of spectra that is `f` and `f'` at the two ends. Homotopic
maps become equal in `SH(C₂)`: the projection `Δ[1]₊ ∧ E ⟶ E` is a `π_{*,*}`-isomorphism, because
the cylinder contracts to an end and pointed homotopies survive the fibrant replacement and the
loops. With `Localization.homEquivOfLocal`
(`ForMathlib/CategoryTheory/Localization/HomToLocal.lean`) this is the condition `map_eq` for
homotopy classes of maps into a `C₂`-spectrum.

## Main definitions and results

* `C2Space.nonempty_ptHomotopy_fibrantReplacement_map`: pointed-homotopic maps of pointed
  `C₂`-spaces have pointed-homotopic fibrant replacements;
  `C2Space.piBigraded_map_eq_of_ptHomotopy`: **pointed-homotopic maps agree on `π_{m+1+w,w}` at
  `C₂/C₂`**.
* `C2Spectrum.rhoSuspStrength`: the left strength of the `ρ`-suspension, so that a pointed
  `C₂`-space can be smashed with a `C₂`-spectrum (`SequentialSpectrum.smashLeft`).
* `C2Spectrum.cylinderInterval`, `C2Spectrum.cylinderOf E`: `Δ[1]₊` as an interval, and
  `Δ[1]₊ ∧ E` as a cylinder in the sense of
  `ForMathlib/CategoryTheory/SequentialSpectrumCylinder.lean`.
* `C2Spectrum.Homotopy f f'`, with `Homotopy.ptHomotopy` (a pointed homotopy on every level) and
  `Homotopy.toSH_map_eq`: **homotopic maps of `C₂`-spectra are equal in `SH(C₂)`**.

## Generality

`C₂` and universe `0`, as in `C2Spectrum.lean`; the frame and spectrum parts are shared with the
motivic side (`Theory/Presheaf/SPshCylinder.lean`,
`ForMathlib/CategoryTheory/SequentialSpectrumSmash.lean`). Only one direction is proved: that every
equality in `SH(C₂)` comes from a homotopy needs the stable model structure of `C₂`-spectra
(C2C.2 to C2C.4 of the plan of lane L), not formalized.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, §II.3 (simplicial model categories, homotopies through a cylinder). Not read
  for this file; the arguments are the standard ones.
-/

open CategoryTheory Limits MonoidalCategory TauCeti

noncomputable section

namespace AtlasOfSpheres

namespace C2Space

open SPshFrame

/-- **Pointed-homotopic maps have pointed-homotopic fibrant replacements.** -/
theorem nonempty_ptHomotopy_fibrantReplacement_map {X Y : C2Space} {f f' : X ⟶ Y}
    (P : PtHomotopy C2Orbit f f') :
    Nonempty (PtHomotopy C2Orbit (fibrantReplacement.map f) (fibrantReplacement.map f')) :=
  nonempty_ptHomotopy_of_ptHomotopy C2SPsh.cotensorData
    (C2SPsh.frame.isFibrant_pointedFibrantReplacement Y) _ _
    { H := P.H ≫ C2SPsh.frame.toPointedFibrantReplacement Y
      ι₀ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) P.ι₀).trans
        ((Category.assoc _ _ _).trans (congrArg _ (toFibrantReplacement.naturality f))))
      ι₁ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) P.ι₁).trans
        ((Category.assoc _ _ _).trans (congrArg _ (toFibrantReplacement.naturality f')))) }

/-- **Pointed-homotopic maps agree on `π_{m+1+w,w}` at `C₂/C₂`.** -/
theorem piBigraded_map_eq_of_ptHomotopy {X Y : C2Space} {f f' : X ⟶ Y}
    (P : PtHomotopy C2Orbit f f') (m w : ℕ) :
    (piBigraded m w).map f = (piBigraded m w).map f' := by
  obtain ⟨Q⟩ := nonempty_ptHomotopy_fibrantReplacement_map P
  exact piMap_eq_of_ptHomotopy _ (ptHomotopySortedLoops m w Q)

end C2Space

namespace C2Spectrum

open C2Space SPshFrame

/-- **The left strength of the `ρ`-suspension**: `K ∧ -` moves past `S¹` by the braiding
(`SequentialSpectrum.braidedStrength`). -/
def rhoSuspStrength : SequentialSpectrum.LeftStrength rhoSusp :=
  SequentialSpectrum.braidedStrength circle signSphere

/-- The cylinder `Δ[1]₊` with its two ends and its collapse to `S⁰`, an interval of pointed
`C₂`-spaces. -/
def cylinderInterval : SequentialSpectrum.Interval C2Space where
  obj := cylinder
  ι := cylinderι
  q := cylinderCollapseNat
  ι_q := cylinderι_cylinderCollapseNat

/-- The projection of the cylinder `Δ[1]₊ ∧ E_n` followed by an end is the identity on the
homotopy groups: it is pointed homotopic to the identity (`cylinderContraction`). -/
lemma cylinderInterval_π_map (E : C2Spectrum) (n m w : ℕ) :
    (homotopyData.π m w).map ((cylinderInterval.q ≫ cylinderInterval.ι 0) ▷ E.obj n) = 𝟙 _ :=
  (piBigraded_map_eq_of_ptHomotopy ((cylinderContraction C2Orbit).whiskerRight (E.obj n))
    m w).trans ((congrArg (piBigraded m w).map (id_whiskerRight _ _)).trans
      ((piBigraded m w).map_id _))

/-- **The cylinder `Δ[1]₊ ∧ E` of a `C₂`-spectrum** (`HomotopyData.Cylinder`). -/
def cylinderOf (E : C2Spectrum) : homotopyData.Cylinder E :=
  homotopyData.cylinderOfInterval rhoSuspStrength cylinderInterval E (cylinderInterval_π_map E)

/-- A **homotopy** between maps `f f' : E ⟶ F` of `C₂`-spectra: a map `Δ[1]₊ ∧ E ⟶ F` of spectra
that is `f` at the end `δ 0` and `f'` at the end `δ 1`. -/
abbrev Homotopy {E F : C2Spectrum} (f f' : E ⟶ F) : Type :=
  SequentialSpectrum.Homotopy rhoSuspStrength cylinderInterval f f'

namespace Homotopy

variable {E F : C2Spectrum} {f f' : E ⟶ F}

/-- A homotopy of maps of spectra is a pointed homotopy on every level. -/
def ptHomotopy (P : Homotopy f f') (n : ℕ) : PtHomotopy C2Orbit (f.app n) (f'.app n) where
  H := P.H.app n
  ι₀ := (Iso.inv_comp_eq _).1 (P.ι₀_app n)
  ι₁ := (Iso.inv_comp_eq _).1 (P.ι₁_app n)

/-- **Homotopic maps of `C₂`-spectra are equal in `SH(C₂)`.**

Proof: the projection of the cylinder `Δ[1]₊ ∧ E` is a `π_{*,*}`-isomorphism
(`HomotopyData.Cylinder.piIsomorphisms_p`, with `cylinderOf`), so its two ends agree in `SH(C₂)`;
`f` and `f'` are the two ends followed by the homotopy. -/
theorem toSH_map_eq (P : Homotopy f f') : toSH.map f = toSH.map f' :=
  (cylinderOf E).toStable_map_eq P.H P.ι₀ P.ι₁

end Homotopy

end C2Spectrum

end AtlasOfSpheres
