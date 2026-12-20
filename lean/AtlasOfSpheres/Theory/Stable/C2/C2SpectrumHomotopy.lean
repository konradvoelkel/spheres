import AtlasOfSpheres.Theory.Stable.C2.C2HomotopyData

/-!
# Homotopic maps of `C₂`-spectra are equal in `SH(C₂)`: the old names

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A homotopy of maps `f f' : E ⟶ F` of `C₂`-spectra is a map `Δ[1]₊ ∧ E ⟶ F` of spectra that is `f`
and `f'` at the two ends, and homotopic maps are equal in `SH(C₂)`. All of this is now the general
construction for the stable frame `C2Spectrum.stableFrame` (`C2HomotopyData.lean`):
* the homotopies: `C2Spectrum.stableFrame.Homotopy f f'`
  (`SequentialSpectrum.StableFrame.Homotopy`), with `SequentialSpectrum.Homotopy.ptHomotopy` (a
  pointed homotopy on every level, `Theory/Presheaf/SPshStableFrame.lean`) and
  `SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq` (**homotopic maps are equal in
  `SH(C₂)`**);
* the cylinder: `C2Spectrum.stableFrame.cylinder E`, on the interval
  `SPshFrame.cylinderInterval C2Orbit`;
* pointed-homotopic maps have pointed-homotopic fibrant replacements
  (`SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap`) and agree on `π_{m+1+w,w}`
  (`C2Space.piBigraded_map_eq_of_ptHomotopy`, `C2HomotopyData.lean`).

This file keeps the names under which these were first stated for `C₂`, as deprecated aliases.

## Main definitions and results

The deprecated names `C2Space.nonempty_ptHomotopy_fibrantReplacement_map`,
`C2Spectrum.cylinderInterval`, `C2Spectrum.cylinderInterval_π_map`, `C2Spectrum.cylinderOf`,
`C2Spectrum.Homotopy`, `C2Spectrum.Homotopy.ptHomotopy` and `C2Spectrum.Homotopy.toSH_map_eq`.

## Generality

`C₂` and universe `0`, as in `C2Spectrum.lean`. Only one direction is proved: that every equality
in `SH(C₂)` comes from a homotopy needs the stable model structure of `C₂`-spectra, not formalized.

## References

None read for this file.
-/

open CategoryTheory Limits MonoidalCategory TauCeti

noncomputable section

namespace AtlasOfSpheres

namespace C2Space

open SPshFrame

/-- Pointed-homotopic maps have pointed-homotopic fibrant replacements. -/
@[deprecated SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap +typeChanged
  (since := "2026-12-20")]
theorem nonempty_ptHomotopy_fibrantReplacement_map {X Y : C2Space} {f f' : X ⟶ Y}
    (P : PtHomotopy C2Orbit f f') :
    Nonempty (PtHomotopy C2Orbit (fibrantReplacement.map f) (fibrantReplacement.map f')) :=
  nonempty_ptHomotopy_pointedFibrantReplacementMap C2SPsh.cotensorData P

end C2Space

namespace C2Spectrum

open C2Space SPshFrame

/-- The cylinder `Δ[1]₊` as an interval of pointed `C₂`-spaces. -/
@[deprecated SPshFrame.cylinderInterval +typeChanged (since := "2026-12-20")]
abbrev cylinderInterval : SequentialSpectrum.Interval C2Space := SPshFrame.cylinderInterval C2Orbit

/-- The projection of the cylinder `Δ[1]₊ ∧ E_n` followed by an end is the identity on the
homotopy groups. -/
@[deprecated SequentialSpectrum.StableFrame.π_map_interval +typeChanged (since := "2026-12-20")]
lemma cylinderInterval_π_map (E : C2Spectrum) (n m w : ℕ) :
    (homotopyData.π m w).map
      (((SPshFrame.cylinderInterval C2Orbit).q ≫ (SPshFrame.cylinderInterval C2Orbit).ι 0) ▷
        E.obj n) = 𝟙 _ :=
  stableFrame.π_map_interval (E.obj n) m w

/-- The cylinder `Δ[1]₊ ∧ E` of a `C₂`-spectrum. -/
@[deprecated SequentialSpectrum.StableFrame.cylinder +typeChanged (since := "2026-12-20")]
abbrev cylinderOf (E : C2Spectrum) : homotopyData.Cylinder E := stableFrame.cylinder E

/-- A homotopy between maps of `C₂`-spectra. -/
@[deprecated SequentialSpectrum.StableFrame.Homotopy +typeChanged (since := "2026-12-20")]
abbrev Homotopy {E F : C2Spectrum} (f f' : E ⟶ F) : Type := stableFrame.Homotopy f f'

/-- A homotopy of maps of spectra is a pointed homotopy on every level. -/
@[deprecated SequentialSpectrum.Homotopy.ptHomotopy +typeChanged (since := "2026-12-20")]
abbrev Homotopy.ptHomotopy {E F : C2Spectrum} {f f' : E ⟶ F} (P : stableFrame.Homotopy f f')
    (n : ℕ) : PtHomotopy C2Orbit (f.app n) (f'.app n) :=
  SequentialSpectrum.Homotopy.ptHomotopy P n

/-- Homotopic maps of `C₂`-spectra are equal in `SH(C₂)`. -/
@[deprecated SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq +typeChanged
  (since := "2026-12-20")]
theorem Homotopy.toSH_map_eq {E F : C2Spectrum} {f f' : E ⟶ F} (P : stableFrame.Homotopy f f') :
    toSH.map f = toSH.map f' :=
  SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq P

end C2Spectrum

end AtlasOfSpheres
