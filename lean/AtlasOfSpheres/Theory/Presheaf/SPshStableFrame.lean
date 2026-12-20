import AtlasOfSpheres.Theory.Presheaf.SPshCylinder
import AtlasOfSpheres.Theory.Presheaf.SPshPointed
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumFrame

/-!
# The stable frame of pointed simplicial presheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The part of the stable layer (`ForMathlib/CategoryTheory/SequentialSpectrumFrame.lean`) that is the
same for all spectra of pointed simplicial presheaves on a site `C`, and so for `SH(S)` and
`SH(C₂)` alike: the constant cylinder `Δ[1]₊` as an interval, the stable frame of homotopy data
whose homotopy objects do not see pointed homotopies, the pointed homotopies on the levels of a
homotopy of spectra, and the pointed homotopy of the fibrant replacements of pointed-homotopic
maps.

## Main definitions

* `SPshFrame.cylinderInterval C`: `Δ[1]₊` with the ends `δ 0`, `δ 1` and the collapse to `S⁰`.
* `SPshFrame.stableFrame D st hπ sphere`: the stable frame of homotopy data `D` with a left
  strength `st` of the suspension, homotopy objects that agree on pointed-homotopic maps (`hπ`),
  and a sphere spectrum.
* `SequentialSpectrum.Homotopy.ptHomotopy`: a homotopy of spectra through `Δ[1]₊` is a pointed
  homotopy on every level.

## Main results

* `SPshFrame.map_cylinderInterval_eq_id`: a functor that agrees on pointed-homotopic maps sends the
  contraction of `Δ[1]₊ ∧ X` to the identity.
* `SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap`: **pointed-homotopic maps have
  pointed-homotopic fibrant replacements**, for every frame with cotensors.

## Generality

Any site `C` and any suspension of pointed simplicial presheaves on it with a left strength; for
the fibrant replacement, any frame of fibrant simplicial presheaves with cotensors
(`SPshFrame.CotensorData`). The motivic site `SmFtSite S` and the orbit category of `C₂` are the
instances (`Theory/Stable/Motivic/MotivicSpectrumHomotopy.lean`,
`Theory/Stable/C2/C2SpectrumHomotopy.lean`).

## References

None read for this file: the constructions are direct.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti MonoidalClosed

noncomputable section

universe u w u₁ v₁ u₂ v₂

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type w} [Category.{u} C]

variable (C) in
/-- **The cylinder `Δ[1]₊` as an interval** of pointed simplicial presheaves: the ends `δ 0`,
`δ 1` and the collapse to `S⁰`. -/
def cylinderInterval : SequentialSpectrum.Interval (Cᵒᵖ ⥤ PointedSSet.{u}) where
  obj := cylinder
  ι := cylinderι
  q := cylinderCollapseNat
  ι_q := cylinderι_cylinderCollapseNat

/-- **A functor that agrees on pointed-homotopic maps sends the contraction of `Δ[1]₊ ∧ X` to the
identity**: the contraction is pointed homotopic to the identity (`cylinderContraction`). -/
lemma map_cylinderInterval_eq_id {A : Type u₁} [Category.{v₁} A]
    (G : (Cᵒᵖ ⥤ PointedSSet.{u}) ⥤ A)
    (hG : ∀ {X Y : Cᵒᵖ ⥤ PointedSSet.{u}} {f f' : X ⟶ Y}, PtHomotopy C f f' → G.map f = G.map f')
    (X : Cᵒᵖ ⥤ PointedSSet.{u}) :
    G.map (((cylinderInterval C).q ≫ (cylinderInterval C).ι 0) ▷ X) = 𝟙 _ :=
  (hG ((cylinderContraction C).whiskerRight X)).trans
    ((congrArg G.map (id_whiskerRight _ _)).trans (G.map_id _))

/-- **The stable frame of homotopy data on pointed simplicial presheaves**, with a left strength
of the suspension, homotopy objects that agree on pointed-homotopic maps, and a sphere spectrum;
the interval is the cylinder `Δ[1]₊`. -/
@[reducible]
def stableFrame {T : (Cᵒᵖ ⥤ PointedSSet.{u}) ⥤ Cᵒᵖ ⥤ PointedSSet.{u}} {A : Type u₁}
    [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (D : SequentialSpectrum.HomotopyData T A B)
    (st : SequentialSpectrum.LeftStrength T)
    (hπ : ∀ (m w : ℕ) {X Y : Cᵒᵖ ⥤ PointedSSet.{u}} {f f' : X ⟶ Y},
      PtHomotopy C f f' → (D.π m w).map f = (D.π m w).map f')
    (sphere : SequentialSpectrum T) : SequentialSpectrum.StableFrame T A B where
  toHomotopyData := D
  strength := st
  interval := cylinderInterval C
  π_map_interval X m w := map_cylinderInterval_eq_id (D.π m w) (hπ m w) X
  sphere := sphere

/-- **Pointed-homotopic maps have pointed-homotopic fibrant replacements.**

Proof: a pointed homotopy `P` from `f` to `f'`, followed by `Y ⟶ R Y`, is a pointed homotopy
between the restrictions of the two replacements to `X`, by naturality; it extends over `R X`
because `R Y` is fibrant (`nonempty_ptHomotopy_of_ptHomotopy`). -/
theorem nonempty_ptHomotopy_pointedFibrantReplacementMap [MonoidalClosed (Cᵒᵖ ⥤ SSet.{u})]
    [HasLimitsOfShape Cᵒᵖ SSet.{u}] [EssentiallySmall.{u} C] {F : SPshFrame C}
    (D : CotensorData F) {X Y : Cᵒᵖ ⥤ PointedSSet.{u}} {f f' : X ⟶ Y} (P : PtHomotopy C f f') :
    Nonempty (PtHomotopy C (F.pointedFibrantReplacementMap f)
      (F.pointedFibrantReplacementMap f')) :=
  nonempty_ptHomotopy_of_ptHomotopy D (F.isFibrant_pointedFibrantReplacement Y) _ _
    { H := P.H ≫ F.toPointedFibrantReplacement Y
      ι₀ := by
        rw [← Category.assoc, P.ι₀, Category.assoc, F.toPointedFibrantReplacement_naturality]
      ι₁ := by
        rw [← Category.assoc, P.ι₁, Category.assoc, F.toPointedFibrantReplacement_naturality] }

end SPshFrame

open SPshFrame in
/-- **A homotopy of spectra through `Δ[1]₊` is a pointed homotopy on every level.** -/
def _root_.CategoryTheory.SequentialSpectrum.Homotopy.ptHomotopy {C : Type w} [Category.{u} C]
    {T : (Cᵒᵖ ⥤ PointedSSet.{u}) ⥤ Cᵒᵖ ⥤ PointedSSet.{u}} {st : SequentialSpectrum.LeftStrength T}
    {E F : SequentialSpectrum T} {f f' : E ⟶ F}
    (P : SequentialSpectrum.Homotopy st (cylinderInterval C) f f') (n : ℕ) :
    PtHomotopy C (f.app n) (f'.app n) where
  H := P.H.app n
  ι₀ := (Iso.inv_comp_eq _).1 (P.ι₀_app n)
  ι₁ := (Iso.inv_comp_eq _).1 (P.ι₁_app n)

end AtlasOfSpheres
