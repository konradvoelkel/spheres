import AtlasOfSpheres.Theory.Motivic.MotivicStable
import AtlasOfSpheres.Theory.Motivic.MotivicNaturality
import AtlasOfSpheres.Theory.Motivic.MotivicCotensor
import AtlasOfSpheres.Theory.Presheaf.SPshStableFrame
import AtlasOfSpheres.ForTauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Motivic spectra, their homotopy sheaves, the sphere spectrum, and `SH(S)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `MotSpectrumOn S`: the sequential spectra (`ForMathlib/CategoryTheory/SequentialSpectrum.lean`) of
  the suspension `X ↦ (S¹ ∧ X) ∧ 𝔾ₘ` (`MotSpaceFtOn.suspP1`), that is the `S¹ ∧ 𝔾ₘ`-spectra of
  pointed motivic spaces over `S`, sequences `E_n` with structure maps `(S¹ ∧ E_n) ∧ 𝔾ₘ ⟶ E_{n+1}`,
  and their maps (a category). With `ℙ¹ ≃ S¹ ∧ 𝔾ₘ` (not formalized, not used) these are the
  `ℙ¹`-spectra of the literature.
* `MotSpectrumOn.homotopyData S`: the homotopy presheaves, the suspension maps and the indices as
  homotopy data for the sequential spectra of `suspP1` (`SequentialSpectrum.HomotopyData`,
  `ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`). Everything below, the homotopy
  sheaves, the `π_{*,*}`-isomorphisms and `SH(S)`, is the general construction there for these
  data, under the names it has always had here; `SH(C₂)` is meant to be the second instance.
* `MotSpectrumOn.stablePi E s w`: the homotopy sheaf `π_{s,w}(E) = colim_n π_{s+2n,w+n}(E_n)`,
  the colimit along the suspension maps of the structure maps (`MotivicSuspensionMap.lean`), in
  the Nisnevich sheaves of abelian groups on `Sm/S`; a functor of the spectrum
  (`MotSpectrumOn.stablePiFunctor`), by the naturality of the suspension map
  (`MotivicNaturality.lean`).
* `MotSpectrumOn.sphere S`: the sphere spectrum `(S^{0,0}, S^{2,1}, S^{4,2}, …)` with the
  associativity of the smash product as structure maps, and
  `motivicStablePi_eq_stablePi_sphere`: `π_{s,w}(𝟙)` of `MotivicStable.lean` is its homotopy
  sheaf, by definition. The suspension spectrum of a pointed space is
  `SequentialSpectrum.suspension`.
* `MotSpectrumOn.stablePi.isIso_ι`: **stabilization**, if the suspension maps of the sheaves are
  isomorphisms from a term of the sequence on, that term is `π_{s,w}(E)` (the general statement
  about a sequence that is constant from some index on,
  `ForTauCeti/CategoryTheory/Limits/Constructions/EventuallyConstant.lean`).
* `MotSpectrumOn.piIsomorphisms S`: the maps of spectra that induce isomorphisms of all
  `π_{s,w}`.
* `MotSpectrumOn.SH S`: **the stable motivic homotopy category**, defined as the localization of
  the spectra at the `π_{*,*}`-isomorphisms (mathlib's `MorphismProperty.Localization`; Konrad,
  2026-12-11), with the localization functor `MotSpectrumOn.toSH S`. The homotopy sheaves descend
  to it (`MotSpectrumOn.SH.stablePi s w : SH S ⥤ AbSheafOn S`, `SH.toSH_comp_stablePi`), the
  homotopy sheaf of the sphere `SH.sphere S` is `π_{s,w}(𝟙)` (`SH.stablePi_sphere`), and a map of
  spectra is an isomorphism in `SH(S)` exactly when it is a `π_{*,*}`-isomorphism
  (`MotSpectrumOn.isIso_toSH_map_iff`).

## What is and is not proved

`SH(S)` is a definition. It inverts the maps that induce isomorphisms of homotopy *sheaves*, while
the fibrant spaces here satisfy descent for distinguished squares only. The two fit together over a
noetherian base of finite dimension, such as a field; over another base this could be a further
localization (our argument; no source was checked for it). That it is the stable motivic homotopy
category of the literature rests on the statement that the stable equivalences of `ℙ¹`-spectra are
the `π_{*,*}`-isomorphisms (Jardine, *Motivic symmetric spectra*; not checked against a locator
here, and not formalized: there is no model structure on the spectra), and on what the unstable
sheaves rest on (`MotivicHomotopy.lean`). Not formalized: that the morphisms of `SH(S)` form small
sets (they live one universe up), any structure on `SH(S)` (triangulated, monoidal, the suspensions
`Σ^{s,w}`), and `π_{s,w}(E) = [Σ^{s,w} 𝟙, E]_{SH(S)}`.

## Generality

Any base scheme `S`; the comparison of the homotopy sheaves with descent needs a noetherian base of
finite dimension, as said above.

## References

None checked at a locator for this file (Jardine's *Motivic symmetric spectra* is named above
without one).
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

open MotSpaceFtOn

namespace MotSpaceFtOn

variable (S) in
/-- The suspension `X ↦ (S¹ ∧ X) ∧ 𝔾ₘ`. -/
def suspP1 : MotSpaceFtOn S ⥤ MotSpaceFtOn S := tensorLeft (circle S) ⋙ tensorRight (gm S)

/-- The `ℙ¹`-suspension preserves colimits: objectwise it is the smash product with the values of
`S¹` and `𝔾ₘ`. -/
instance : PreservesColimitsOfSize.{u, u} (suspP1 S) where
  preservesColimitsOfShape {J _} := by
    refine preservesColimitsOfShape_of_evaluation (suspP1 S) J fun U ↦ ?_
    let T : PointedSSet.{u} ⥤ PointedSSet.{u} :=
      tensorLeft ((circle S).obj U) ⋙ tensorRight ((gm S).obj U)
    exact inferInstanceAs (PreservesColimitsOfShape J ((evaluation _ _).obj U ⋙ T))

open SPshFrame in
/-- **Pointed-homotopic maps induce the same maps of the presheaves of motivic homotopy groups**:
their fibrant replacements are pointed homotopic
(`SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap`). -/
theorem motivicPiPresheafMap_eq_of_ptHomotopy {X Y : MotSpaceFtOn S} {f f' : X ⟶ Y}
    (P : PtHomotopy (SmFtSite S) f f') (n w : ℕ) :
    motivicPiPresheafMap f n w = motivicPiPresheafMap f' n w := by
  obtain ⟨Q⟩ := nonempty_ptHomotopy_pointedFibrantReplacementMap (SPsh.motivicCotensorData S) P
  have h : piGrpMap (fibrantReplacementMap f) n = piGrpMap (fibrantReplacementMap f') n := by
    ext V a
    exact Q.π_map_eq V a
  exact congrArg (gmLoopsIterMap w) h

/-- **The left strength of `suspP1 S`**: `K ∧ -` moves past `S¹` by the braiding
(`SequentialSpectrum.braidedStrength`). -/
def suspP1Strength : SequentialSpectrum.LeftStrength (suspP1 S) :=
  SequentialSpectrum.braidedStrength (circle S) (gm S)


end MotSpaceFtOn

variable (S) in
/-- An `S¹ ∧ 𝔾ₘ`-spectrum of pointed motivic spaces over `S`: a sequence of pointed spaces `E_n`
with structure maps `(S¹ ∧ E_n) ∧ 𝔾ₘ ⟶ E_{n+1}`; a sequential spectrum of the suspension `suspP1`.
With `ℙ¹ ≃ S¹ ∧ 𝔾ₘ` these are the `ℙ¹`-spectra of the literature. -/
abbrev MotSpectrumOn : Type (u + 1) := SequentialSpectrum (suspP1 S)

namespace MotSpectrumOn

variable (S) in
/-- The homotopy presheaves `π_{m+1+w,w}` of pointed motivic spaces, as a functor. -/
@[simps]
def piFunctor (m w : ℕ) : MotSpaceFtOn S ⥤ (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj X := motivicPiPresheaf X m w
  map f := motivicPiPresheafMap f m w
  map_id X := motivicPiPresheafMap_id X m w
  map_comp f g := motivicPiPresheafMap_comp f g m w

variable (S) in
/-- **The homotopy data of motivic spectra** (`SequentialSpectrum.HomotopyData`,
`ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`): the homotopy presheaves
`π_{m+1+w,w}`, the suspension maps of `MotivicSuspensionMap.lean` and their naturality
(`MotivicNaturality.lean`), sheafification and abelianization before the colimit, and the
indices `stablePiStart`, `stablePiDegree`, `stablePiWeight` of `MotivicStable.lean`. Everything
below, up to `SH(S)`, is the general construction for these data. -/
def homotopyData :
    SequentialSpectrum.HomotopyData (suspP1 S) ((SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) (AbSheafOn S) where
  π := piFunctor S
  susp f m w := motivicSuspension f m w
  susp_natural h m w := motivicSuspension_natural h m w
  L := abSheafifyFunctor S
  start := stablePiStart
  degree := stablePiDegree
  weight := stablePiWeight

/-- The sequence of presheaves of groups `π_{a,b}(E_N) ⟶ π_{a+2,b+1}(E_{N+1}) ⟶ ⋯` for
`a = m + 1 + w`, `b = w`, along the suspension maps of the structure maps. -/
abbrev piSequence (E : MotSpectrumOn S) (N m w : ℕ) : ℕ ⥤ (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  (homotopyData S).piSequence E N m w

/-- **The homotopy sheaf `π_{s,w}(E) = colim_n π_{s+2n,w+n}(E_n)` of a spectrum**, for all
integers `s`, `w`: the colimit, in the Nisnevich sheaves of abelian groups on `Sm/S`, of the
sheaves `π_{s+2n,w+n}(E_n)` (`n ≥ N`, `stablePiStart`) along the suspension maps. -/
abbrev stablePi (E : MotSpectrumOn S) (s w : ℤ) : AbSheafOn S :=
  (homotopyData S).stablePi E s w

/-- The inclusion of the `n`-th term, `π_{s+2(N+n),w+N+n}(E_{N+n}) ⟶ π_{s,w}(E)`. -/
abbrev stablePi.ι (E : MotSpectrumOn S) (s w : ℤ) (n : ℕ) :
    motivicPiAb (E.obj (stablePiStart s w + n)) (stablePiDegree s w + n) (stablePiWeight s w + n) ⟶
      E.stablePi s w :=
  SequentialSpectrum.HomotopyData.stablePi.ι (homotopyData S) E s w n

/-- **Stabilization for a motivic spectrum**: if the suspension maps of the sheaves
`π_{s+2M,w+M}(E_M)` are isomorphisms from the `n`-th term of the sequence on, the `n`-th term is
`π_{s,w}(E)`: the inclusion into the colimit is an isomorphism
(`Functor.isIso_ι_of_isIso_map_succ`). -/
theorem stablePi.isIso_ι (E : MotSpectrumOn S) (s w : ℤ) (n : ℕ)
    (h : ∀ j, n ≤ j → IsIso ((abSheafifyFunctor S).map (motivicSuspension
      (E.σ (stablePiStart s w + j)) (stablePiDegree s w + j) (stablePiWeight s w + j)))) :
    IsIso (stablePi.ι E s w n) :=
  Functor.isIso_ι_of_isIso_map_succ (colimit.isColimit _) fun j hj ↦ by
    have := h j hj
    exact (congrArg (abSheafifyFunctor S).map
      ((homotopyData S).piSequence_map_succ E _ _ _ j)).symm ▸ this

variable (S) in
/-- **The motivic sphere spectrum** `𝟙 = (S^{0,0}, S^{2,1}, S^{4,2}, …)` over `S`, with the
associativity of the smash product as structure maps. -/
def sphere : MotSpectrumOn S where
  obj n := motSphereFt S n n
  σ n := sphereStructureMap S n n

end MotSpectrumOn

/-- **`π_{s,w}(𝟙)` is the homotopy sheaf of the sphere spectrum.** -/
theorem motivicStablePi_eq_stablePi_sphere (s w : ℤ) :
    motivicStablePi S s w = (MotSpectrumOn.sphere S).stablePi s w := rfl

namespace MotSpectrumOn

/-- The map of the sequences of presheaves of groups that a map of spectra induces. -/
abbrev piSequenceMap {E F : MotSpectrumOn S} (f : E ⟶ F) (N m w : ℕ) :
    E.piSequence N m w ⟶ F.piSequence N m w :=
  (homotopyData S).piSequenceMap f N m w

/-- The sequence of presheaves of groups of a spectrum, as a functor of the spectrum. -/
abbrev piSequenceFunctor (N m w : ℕ) : MotSpectrumOn S ⥤ ℕ ⥤ (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  (homotopyData S).piSequenceFunctor N m w

/-- **`π_{s,w}` as a functor on spectra.** -/
abbrev stablePiFunctor (s w : ℤ) : MotSpectrumOn S ⥤ AbSheafOn S :=
  (homotopyData S).stablePiFunctor s w

/-- The homotopy sheaf functor `π_{s,w}` at a spectrum is its homotopy sheaf. -/
lemma stablePiFunctor_obj (E : MotSpectrumOn S) (s w : ℤ) :
    (stablePiFunctor s w).obj E = E.stablePi s w := rfl

variable (S) in
/-- The `π_{*,*}`-isomorphisms: the maps of spectra that induce isomorphisms of all homotopy
sheaves `π_{s,w}`. -/
abbrev piIsomorphisms : MorphismProperty (MotSpectrumOn S) :=
  (homotopyData S).piIsomorphisms

/-- An isomorphism of spectra is a `π_{*,*}`-isomorphism. -/
@[deprecated SequentialSpectrum.HomotopyData.piIsomorphisms_of_isIso +typeChanged
  (since := "2026-12-20")]
lemma piIsomorphisms_of_isIso {E F : MotSpectrumOn S} (f : E ⟶ F) [IsIso f] :
    piIsomorphisms S f :=
  (homotopyData S).piIsomorphisms_of_isIso f

/-! ### The stable motivic homotopy category -/

/-- The homotopy sheaves invert the `π_{*,*}`-isomorphisms, by definition. -/
@[deprecated SequentialSpectrum.HomotopyData.piIsomorphisms_isInvertedBy +typeChanged
  (since := "2026-12-20")]
lemma piIsomorphisms_isInvertedBy (s w : ℤ) :
    (piIsomorphisms S).IsInvertedBy (stablePiFunctor s w) :=
  (homotopyData S).piIsomorphisms_isInvertedBy s w

variable (S) in
/-- **The stable frame of motivic spectra** (`SequentialSpectrum.StableFrame`): the homotopy data
`homotopyData S`, the left strength of the `ℙ¹`-suspension, the cylinder `Δ[1]₊`, and the sphere
spectrum. Everything below, `SH(S)`, its sphere, the homotopies
(`MotivicSpectrumHomotopy.lean`) and the completion (`MotivicCompletion.lean`), is the general
construction for it. -/
abbrev stableFrame :
    SequentialSpectrum.StableFrame (suspP1 S) ((SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) (AbSheafOn S) :=
  SPshFrame.stableFrame (homotopyData S) suspP1Strength
    (fun m w _ _ _ _ P ↦ motivicPiPresheafMap_eq_of_ptHomotopy P m w) (sphere S)

variable (S) in
/-- **The stable motivic homotopy category `SH(S)`**, as the localization of the
`S¹ ∧ 𝔾ₘ`-spectra at the `π_{*,*}`-isomorphisms: the stable homotopy category of the frame
`stableFrame S`. -/
abbrev SH : Type (u + 1) := (stableFrame S).StableCategory

variable (S) in
/-- The localization functor from spectra to `SH(S)`. -/
abbrev toSH : MotSpectrumOn S ⥤ SH S := (stableFrame S).toStable

namespace SH

/-- **The homotopy sheaf `π_{s,w}` on `SH(S)`.** -/
abbrev stablePi (s w : ℤ) : SH S ⥤ AbSheafOn S := (stableFrame S).stablePiLocalized s w

/-- `π_{s,w}` on `SH(S)` restricts to `π_{s,w}` of spectra. -/
@[deprecated SequentialSpectrum.HomotopyData.toStable_comp_stablePiLocalized +typeChanged
  (since := "2026-12-20")]
lemma toSH_comp_stablePi (s w : ℤ) : toSH S ⋙ stablePi s w = stablePiFunctor s w :=
  (homotopyData S).toStable_comp_stablePiLocalized s w

variable (S) in
/-- The sphere spectrum, as an object of `SH(S)`. -/
abbrev sphere : SH S := (stableFrame S).stableSphere

/-- **`π_{s,w}(𝟙)` is the homotopy sheaf of the unit object of `SH(S)`.** -/
theorem stablePi_sphere (s w : ℤ) : (stablePi s w).obj (sphere S) = motivicStablePi S s w :=
  (stableFrame S).stablePiLocalized_stableSphere s w

end SH

/-- A map of spectra is an isomorphism in `SH(S)` exactly when it is a `π_{*,*}`-isomorphism. -/
@[deprecated SequentialSpectrum.HomotopyData.isIso_toStable_map_iff +typeChanged
  (since := "2026-12-20")]
theorem isIso_toSH_map_iff {E F : MotSpectrumOn S} (f : E ⟶ F) :
    IsIso ((toSH S).map f) ↔ piIsomorphisms S f :=
  (homotopyData S).isIso_toStable_map_iff f

end MotSpectrumOn

end AtlasOfSpheres
