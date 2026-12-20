import AtlasOfSpheres.Theory.Stable.Motivic.MotivicSpectrum
import AtlasOfSpheres.Theory.Motivic.MotivicCotensor
import AtlasOfSpheres.Theory.Presheaf.SPshCylinder
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumSmash

/-!
# Homotopic maps of motivic spectra are equal in `SH(S)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A homotopy of maps `f f' : E ⟶ F` of motivic spectra is a map `Δ[1]₊ ∧ E ⟶ F` of spectra that is
`f` and `f'` at the two ends. Homotopic maps become equal in `SH(S)`, the localization at the
`π_{*,*}`-isomorphisms: the projection `Δ[1]₊ ∧ E ⟶ E` is a `π_{*,*}`-isomorphism, because the
cylinder contracts to an end and pointed homotopies survive the fibrant replacement. This is the
condition `map_eq` of `Localization.homEquivOfLocal`
(`ForMathlib/CategoryTheory/Localization/HomToLocal.lean`) for homotopy classes, the second step
towards the morphisms of `SH(S)` and the existence of completions (K5.2 of the plan).

## Main definitions and results

* `MotSpaceFtOn.motivicPiPresheafMap_eq_of_ptHomotopy`: **pointed-homotopic maps of pointed motivic
  spaces induce the same maps of the presheaves `π_{n+1+w,w}`**, because pointed homotopies extend
  to the fibrant replacement (`SPshFrame.nonempty_ptHomotopy_of_ptHomotopy`,
  `Theory/Presheaf/SPshCylinder.lean`).
* `MotSpaceFtOn.suspP1Strength`: the left strength of `suspP1 S`, so that a pointed space can be
  smashed with a spectrum (`SequentialSpectrum.smashLeft`,
  `ForMathlib/CategoryTheory/SequentialSpectrumSmash.lean`).
* `MotSpectrumOn.cylinderInterval`, `MotSpectrumOn.cylinderOf E`: `Δ[1]₊` as an interval, and
  `Δ[1]₊ ∧ E` with its two ends and its projection, a cylinder in the sense of
  `ForMathlib/CategoryTheory/SequentialSpectrumCylinder.lean`.
* `MotSpectrumOn.Homotopy f f'`, with `Homotopy.ptHomotopy` (a pointed homotopy on every level)
  and `Homotopy.toSH_map_eq`: **homotopic maps of motivic spectra are equal in `SH(S)`**.

## Generality

Motivic spectra over any base scheme `S`; the frame and spectrum parts are in the two shared files
named above, and serve `C₂`-spectra as well (`C2SpectrumHomotopy.lean`). Only one direction is
proved: that every equality in `SH(S)` comes from a homotopy needs the stable model structure
(K5.3, K5.4 of the plan), not formalized.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, §II.3 (simplicial model categories, homotopies through a cylinder). Not read
  for this file; the arguments are the standard ones.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
  MonoidalClosed

noncomputable section

universe u w

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpaceFtOn

open SPshFrame

/-- **Pointed-homotopic maps have pointed-homotopic fibrant replacements.** -/
theorem nonempty_ptHomotopy_fibrantReplacementMap {X Y : MotSpaceFtOn S} {f f' : X ⟶ Y}
    (P : PtHomotopy (SmFtSite S) f f') :
    Nonempty (PtHomotopy (SmFtSite S) (fibrantReplacementMap f) (fibrantReplacementMap f')) :=
  nonempty_ptHomotopy_of_ptHomotopy (SPsh.motivicCotensorData S)
    (isMotivicFibrant_fibrantReplacement Y) _ _
    { H := P.H ≫ Y.toFibrantReplacement
      ι₀ := by
        rw [← Category.assoc, P.ι₀, Category.assoc]
        exact congrArg _ (toFibrantReplacement_naturality f).symm
      ι₁ := by
        rw [← Category.assoc, P.ι₁, Category.assoc]
        exact congrArg _ (toFibrantReplacement_naturality f').symm }

/-- **Pointed-homotopic maps induce the same maps of the presheaves of motivic homotopy groups.**
-/
theorem motivicPiPresheafMap_eq_of_ptHomotopy {X Y : MotSpaceFtOn S} {f f' : X ⟶ Y}
    (P : PtHomotopy (SmFtSite S) f f') (n w : ℕ) :
    motivicPiPresheafMap f n w = motivicPiPresheafMap f' n w := by
  obtain ⟨Q⟩ := nonempty_ptHomotopy_fibrantReplacementMap P
  have h : piGrpMap (fibrantReplacementMap f) n = piGrpMap (fibrantReplacementMap f') n := by
    ext V a
    exact Q.π_map_eq V a
  exact congrArg (gmLoopsIterMap w) h

/-- **The left strength of `suspP1 S`**: `K ∧ -` moves past `S¹` by the braiding
(`SequentialSpectrum.braidedStrength`). -/
def suspP1Strength : SequentialSpectrum.LeftStrength (suspP1 S) :=
  SequentialSpectrum.braidedStrength (circle S) (gm S)

end MotSpaceFtOn

namespace MotSpectrumOn

open MotSpaceFtOn SPshFrame

/-- The cylinder `Δ[1]₊` with its two ends and its collapse to `S⁰`, an interval of pointed motivic
spaces. -/
def cylinderInterval : SequentialSpectrum.Interval (MotSpaceFtOn S) where
  obj := cylinder
  ι := cylinderι
  q := cylinderCollapseNat
  ι_q := cylinderι_cylinderCollapseNat

/-- The projection of the cylinder `Δ[1]₊ ∧ E_n` followed by an end is the identity on the
presheaves of homotopy groups: it is pointed homotopic to the identity (`cylinderContraction`). -/
lemma cylinderInterval_π_map (E : MotSpectrumOn S) (n m w : ℕ) :
    ((homotopyData S).π m w).map
      ((cylinderInterval.q ≫ cylinderInterval.ι 0) ▷ E.obj n) = 𝟙 _ := by
  change motivicPiPresheafMap _ m w = 𝟙 _
  exact (motivicPiPresheafMap_eq_of_ptHomotopy
    ((cylinderContraction (SmFtSite S)).whiskerRight (E.obj n)) m w).trans
    ((congrArg (motivicPiPresheafMap · m w) (id_whiskerRight _ _)).trans
      (motivicPiPresheafMap_id _ m w))

/-- **The cylinder `Δ[1]₊ ∧ E` of a motivic spectrum** (`HomotopyData.Cylinder`). -/
def cylinderOf (E : MotSpectrumOn S) : (homotopyData S).Cylinder E :=
  (homotopyData S).cylinderOfInterval suspP1Strength cylinderInterval E
    (cylinderInterval_π_map E)

/-- A **homotopy** between maps `f f' : E ⟶ F` of motivic spectra: a map `Δ[1]₊ ∧ E ⟶ F` of
spectra that is `f` at the end `δ 0` and `f'` at the end `δ 1`. -/
abbrev Homotopy {E F : MotSpectrumOn S} (f f' : E ⟶ F) : Type (u + 1) :=
  SequentialSpectrum.Homotopy suspP1Strength cylinderInterval f f'

namespace Homotopy

variable {E F : MotSpectrumOn S} {f f' : E ⟶ F}

/-- A homotopy of maps of spectra is a pointed homotopy on every level. -/
def ptHomotopy (P : Homotopy f f') (n : ℕ) : PtHomotopy (SmFtSite S) (f.app n) (f'.app n) where
  H := P.H.app n
  ι₀ := (Iso.inv_comp_eq _).1 (P.ι₀_app n)
  ι₁ := (Iso.inv_comp_eq _).1 (P.ι₁_app n)

/-- **Homotopic maps of motivic spectra are equal in `SH(S)`.**

Proof: the projection of the cylinder `Δ[1]₊ ∧ E` is a `π_{*,*}`-isomorphism
(`HomotopyData.Cylinder.piIsomorphisms_p`, with `cylinderOf`), so its two ends agree in `SH(S)`;
`f` and `f'` are the two ends followed by the homotopy. -/
theorem toSH_map_eq (P : Homotopy f f') : (toSH S).map f = (toSH S).map f' :=
  (cylinderOf E).toStable_map_eq P.H P.ι₀ P.ι₁

end Homotopy

end MotSpectrumOn

end AtlasOfSpheres
