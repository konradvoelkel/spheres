import AtlasOfSpheres.Theory.Stable.Motivic.MotivicSpectrum

/-!
# Homotopic maps of motivic spectra are equal in `SH(S)`: the old names

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A homotopy of maps `f f' : E ⟶ F` of motivic spectra is a map `Δ[1]₊ ∧ E ⟶ F` of spectra that is
`f` and `f'` at the two ends. Homotopic maps become equal in `SH(S)`, the localization at the
`π_{*,*}`-isomorphisms: the projection `Δ[1]₊ ∧ E ⟶ E` is a `π_{*,*}`-isomorphism, because the
cylinder contracts to an end and pointed homotopies survive the fibrant replacement. This is the
condition `map_eq` of `Localization.homEquivOfLocal`
(`ForMathlib/CategoryTheory/Localization/HomToLocal.lean`) for homotopy classes.

All of this is now the general construction for the stable frame `MotSpectrumOn.stableFrame S`
(`MotivicSpectrum.lean`), shared with `C₂`-spectra:
* the homotopies: `(MotSpectrumOn.stableFrame S).Homotopy f f'`
  (`SequentialSpectrum.StableFrame.Homotopy`), with `SequentialSpectrum.Homotopy.ptHomotopy` (a
  pointed homotopy on every level, `Theory/Presheaf/SPshStableFrame.lean`) and
  `SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq` (**homotopic maps are equal in
  `SH(S)`**);
* the cylinder: `(MotSpectrumOn.stableFrame S).cylinder E`, on the interval
  `SPshFrame.cylinderInterval (SmFtSite S)`;
* pointed-homotopic maps have pointed-homotopic fibrant replacements
  (`SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap`) and induce the same maps of the
  presheaves `π_{n+1+w,w}` (`MotSpaceFtOn.motivicPiPresheafMap_eq_of_ptHomotopy`,
  `MotivicSpectrum.lean`).

This file keeps the names under which these were first stated, as deprecated aliases.

## Main definitions and results

The deprecated names `MotSpaceFtOn.nonempty_ptHomotopy_fibrantReplacementMap`,
`MotSpectrumOn.cylinderInterval`, `MotSpectrumOn.cylinderInterval_π_map`,
`MotSpectrumOn.cylinderOf`, `MotSpectrumOn.Homotopy`, `MotSpectrumOn.Homotopy.ptHomotopy` and
`MotSpectrumOn.Homotopy.toSH_map_eq`.

## Generality

Motivic spectra over any base scheme `S`. Only one direction is proved: that every equality in
`SH(S)` comes from a homotopy needs the stable model structure, not formalized.

## References

None read for this file.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

noncomputable section

universe u

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpaceFtOn

open SPshFrame

/-- Pointed-homotopic maps have pointed-homotopic fibrant replacements. -/
@[deprecated SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap +typeChanged
  (since := "2026-12-20")]
theorem nonempty_ptHomotopy_fibrantReplacementMap {X Y : MotSpaceFtOn S} {f f' : X ⟶ Y}
    (P : PtHomotopy (SmFtSite S) f f') :
    Nonempty (PtHomotopy (SmFtSite S) (fibrantReplacementMap f) (fibrantReplacementMap f')) :=
  nonempty_ptHomotopy_pointedFibrantReplacementMap (SPsh.motivicCotensorData S) P

end MotSpaceFtOn

namespace MotSpectrumOn

open MotSpaceFtOn SPshFrame

/-- The cylinder `Δ[1]₊` as an interval of pointed motivic spaces. -/
@[deprecated SPshFrame.cylinderInterval +typeChanged (since := "2026-12-20")]
abbrev cylinderInterval : SequentialSpectrum.Interval (MotSpaceFtOn S) :=
  SPshFrame.cylinderInterval (SmFtSite S)

/-- The projection of the cylinder `Δ[1]₊ ∧ E_n` followed by an end is the identity on the
presheaves of homotopy groups. -/
@[deprecated SequentialSpectrum.StableFrame.π_map_interval +typeChanged (since := "2026-12-20")]
lemma cylinderInterval_π_map (E : MotSpectrumOn S) (n m w : ℕ) :
    ((homotopyData S).π m w).map (((SPshFrame.cylinderInterval (SmFtSite S)).q ≫
      (SPshFrame.cylinderInterval (SmFtSite S)).ι 0) ▷ E.obj n) = 𝟙 _ :=
  (stableFrame S).π_map_interval (E.obj n) m w

/-- The cylinder `Δ[1]₊ ∧ E` of a motivic spectrum. -/
@[deprecated SequentialSpectrum.StableFrame.cylinder +typeChanged (since := "2026-12-20")]
abbrev cylinderOf (E : MotSpectrumOn S) : (homotopyData S).Cylinder E := (stableFrame S).cylinder E

/-- A homotopy between maps of motivic spectra. -/
@[deprecated SequentialSpectrum.StableFrame.Homotopy +typeChanged (since := "2026-12-20")]
abbrev Homotopy {E F : MotSpectrumOn S} (f f' : E ⟶ F) : Type (u + 1) :=
  (stableFrame S).Homotopy f f'

/-- A homotopy of maps of spectra is a pointed homotopy on every level. -/
@[deprecated SequentialSpectrum.Homotopy.ptHomotopy +typeChanged (since := "2026-12-20")]
abbrev Homotopy.ptHomotopy {E F : MotSpectrumOn S} {f f' : E ⟶ F}
    (P : (stableFrame S).Homotopy f f') (n : ℕ) : PtHomotopy (SmFtSite S) (f.app n) (f'.app n) :=
  SequentialSpectrum.Homotopy.ptHomotopy P n

/-- Homotopic maps of motivic spectra are equal in `SH(S)`. -/
@[deprecated SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq +typeChanged
  (since := "2026-12-20")]
theorem Homotopy.toSH_map_eq {E F : MotSpectrumOn S} {f f' : E ⟶ F}
    (P : (stableFrame S).Homotopy f f') : (toSH S).map f = (toSH S).map f' :=
  SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq P

end MotSpectrumOn

end AtlasOfSpheres
