import AtlasOfSpheres.MotivicStable
import AtlasOfSpheres.MotivicNaturality
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Motivic spectra, their homotopy sheaves, the sphere spectrum, and `SH(S)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `MotSpectrumOn S`: the `S¹ ∧ 𝔾ₘ`-spectra of pointed motivic spaces over `S`, sequences `E_n`
  with structure maps `(S¹ ∧ E_n) ∧ 𝔾ₘ ⟶ E_{n+1}`, and their maps (a category). With
  `ℙ¹ ≃ S¹ ∧ 𝔾ₘ` (not formalized, not used) these are the `ℙ¹`-spectra of the literature.
* `MotSpectrumOn.stablePi E s w`: the homotopy sheaf `π_{s,w}(E) = colim_n π_{s+2n,w+n}(E_n)`,
  the colimit along the suspension maps of the structure maps (`MotivicSuspensionMap.lean`), in
  the Nisnevich sheaves of abelian groups on `Sm/S`; a functor of the spectrum
  (`MotSpectrumOn.stablePiFunctor`), by the naturality of the suspension map
  (`MotivicNaturality.lean`).
* `MotSpectrumOn.sphere S`: the sphere spectrum `(S^{0,0}, S^{2,1}, S^{4,2}, …)` with the
  associativity of the smash product as structure maps, and
  `motivicStablePi_eq_stablePi_sphere`: `π_{s,w}(𝟙)` of `MotivicStable.lean` is its homotopy
  sheaf, by definition. `MotSpectrumOn.suspension X`: the suspension spectrum of a pointed space.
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
localization (our argument; no source was checked for it). That it is the stable motivic homotopy category of the literature rests
on the statement that the stable equivalences of `ℙ¹`-spectra are the `π_{*,*}`-isomorphisms
(Jardine, *Motivic symmetric spectra*; not checked against a locator here, and not formalized:
there is no model structure on the spectra), and on what the unstable sheaves rest on
(`MotivicHomotopy.lean`). Not formalized: that the morphisms of `SH(S)` form small sets (they
live one universe up), any structure on `SH(S)` (triangulated, monoidal, the suspensions
`Σ^{s,w}`), and `π_{s,w}(E) = [Σ^{s,w} 𝟙, E]_{SH(S)}`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

open MotSpaceFtOn

variable (S) in
/-- An `S¹ ∧ 𝔾ₘ`-spectrum of pointed motivic spaces over `S`: a sequence of pointed spaces `E_n`
with structure maps `(S¹ ∧ E_n) ∧ 𝔾ₘ ⟶ E_{n+1}`. With `ℙ¹ ≃ S¹ ∧ 𝔾ₘ` these are the
`ℙ¹`-spectra of the literature. -/
structure MotSpectrumOn where
  /-- The spaces of the spectrum. -/
  obj : ℕ → MotSpaceFtOn S
  /-- The structure maps. -/
  σ : ∀ n, (circle S ⊗ obj n) ⊗ gm S ⟶ obj (n + 1)

namespace MotSpectrumOn

/-- A map of spectra: maps of the spaces that commute with the structure maps. -/
@[ext]
structure Hom (E F : MotSpectrumOn S) where
  /-- The maps of the spaces. -/
  app : ∀ n, E.obj n ⟶ F.obj n
  comm : ∀ n, E.σ n ≫ app (n + 1) = (circle S ◁ app n) ▷ gm S ≫ F.σ n

instance : Category (MotSpectrumOn S) where
  Hom := Hom
  id E := { app := fun _ ↦ 𝟙 _, comm := fun n ↦ by simp }
  comp f g :=
    { app := fun n ↦ f.app n ≫ g.app n
      comm := fun n ↦ by
        rw [reassoc_of% (f.comm n), g.comm n, MonoidalCategory.whiskerLeft_comp,
          comp_whiskerRight, Category.assoc] }

@[ext]
lemma hom_ext {E F : MotSpectrumOn S} {f g : E ⟶ F} (h : ∀ n, f.app n = g.app n) : f = g :=
  Hom.ext (funext h)

@[simp] lemma id_app (E : MotSpectrumOn S) (n : ℕ) : Hom.app (𝟙 E) n = 𝟙 _ := rfl

@[simp, reassoc] lemma comp_app {E F G : MotSpectrumOn S} (f : E ⟶ F) (g : F ⟶ G) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl

/-- The sequence of presheaves of groups `π_{a,b}(E_N) ⟶ π_{a+2,b+1}(E_{N+1}) ⟶ ⋯` for
`a = m + 1 + w`, `b = w`, along the suspension maps of the structure maps. -/
def piSequence (E : MotSpectrumOn S) (N m w : ℕ) : ℕ ⥤ (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  Functor.ofSequence (X := fun n ↦ motivicPiPresheaf (E.obj (N + n)) (m + n) (w + n))
    fun n ↦ motivicSuspension (E.σ (N + n)) (m + n) (w + n)

/-- **The homotopy sheaf `π_{s,w}(E) = colim_n π_{s+2n,w+n}(E_n)` of a spectrum**, for all
integers `s`, `w`: the colimit, in the Nisnevich sheaves of abelian groups on `Sm/S`, of the
sheaves `π_{s+2n,w+n}(E_n)` (`n ≥ N`, `stablePiStart`) along the suspension maps. -/
def stablePi (E : MotSpectrumOn S) (s w : ℤ) : AbSheafOn S :=
  colimit (E.piSequence (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) ⋙
    abSheafifyFunctor S)

/-- The inclusion of the `n`-th term, `π_{s+2(N+n),w+N+n}(E_{N+n}) ⟶ π_{s,w}(E)`. -/
def stablePi.ι (E : MotSpectrumOn S) (s w : ℤ) (n : ℕ) :
    motivicPiAb (E.obj (stablePiStart s w + n)) (stablePiDegree s w + n) (stablePiWeight s w + n) ⟶
      E.stablePi s w :=
  colimit.ι (E.piSequence (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) ⋙
    abSheafifyFunctor S) n

variable (S) in
/-- **The motivic sphere spectrum** `𝟙 = (S^{0,0}, S^{2,1}, S^{4,2}, …)` over `S`, with the
associativity of the smash product as structure maps. -/
def sphere : MotSpectrumOn S where
  obj n := motSphereFt S n n
  σ n := sphereStructureMap S n n

/-- The suspension spectrum `Σ^∞ X = (X, S¹ ∧ X ∧ 𝔾ₘ, …)` of a pointed space, with identities as
structure maps. -/
def suspension (X : MotSpaceFtOn S) : MotSpectrumOn S where
  obj n := Nat.rec X (fun _ Y ↦ (circle S ⊗ Y) ⊗ gm S) n
  σ _ := 𝟙 _

end MotSpectrumOn

/-- **`π_{s,w}(𝟙)` is the homotopy sheaf of the sphere spectrum.** -/
theorem motivicStablePi_eq_stablePi_sphere (s w : ℤ) :
    motivicStablePi S s w = (MotSpectrumOn.sphere S).stablePi s w := rfl

namespace MotSpectrumOn

/-- The map of the sequences of presheaves of groups that a map of spectra induces. -/
def piSequenceMap {E F : MotSpectrumOn S} (f : E ⟶ F) (N m w : ℕ) :
    E.piSequence N m w ⟶ F.piSequence N m w :=
  NatTrans.ofSequence (fun n ↦ motivicPiPresheafMap (f.app (N + n)) (m + n) (w + n)) fun n ↦
    (congrArg (· ≫ motivicPiPresheafMap (f.app (N + (n + 1))) (m + (n + 1)) (w + (n + 1)))
      (Functor.ofSequence_map_homOfLE_succ
        (fun k ↦ motivicSuspension (E.σ (N + k)) (m + k) (w + k)) n)).trans
      ((motivicSuspension_natural (f.comm (N + n)) (m + n) (w + n)).trans
        (congrArg (motivicPiPresheafMap (f.app (N + n)) (m + n) (w + n) ≫ ·)
          (Functor.ofSequence_map_homOfLE_succ
            (fun k ↦ motivicSuspension (F.σ (N + k)) (m + k) (w + k)) n).symm))

/-- The sequence of presheaves of groups of a spectrum, as a functor of the spectrum. -/
def piSequenceFunctor (N m w : ℕ) : MotSpectrumOn S ⥤ ℕ ⥤ (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj E := E.piSequence N m w
  map f := piSequenceMap f N m w
  map_id E := NatTrans.ext (funext fun n ↦
    motivicPiPresheafMap_id (E.obj (N + n)) (m + n) (w + n))
  map_comp f g := NatTrans.ext (funext fun n ↦
    motivicPiPresheafMap_comp (f.app (N + n)) (g.app (N + n)) (m + n) (w + n))

/-- **`π_{s,w}` as a functor on spectra.** -/
def stablePiFunctor (s w : ℤ) : MotSpectrumOn S ⥤ AbSheafOn S :=
  piSequenceFunctor (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) ⋙
    (Functor.whiskeringRight ℕ _ _).obj (abSheafifyFunctor S) ⋙ colim

lemma stablePiFunctor_obj (E : MotSpectrumOn S) (s w : ℤ) :
    (stablePiFunctor s w).obj E = E.stablePi s w := rfl

variable (S) in
/-- The `π_{*,*}`-isomorphisms: the maps of spectra that induce isomorphisms of all homotopy
sheaves `π_{s,w}`. -/
def piIsomorphisms : MorphismProperty (MotSpectrumOn S) :=
  fun _ _ f ↦ ∀ s w : ℤ, IsIso ((stablePiFunctor s w).map f)

lemma piIsomorphisms_of_isIso {E F : MotSpectrumOn S} (f : E ⟶ F) [IsIso f] :
    piIsomorphisms S f :=
  fun _ _ ↦ inferInstance

/-! ### The stable motivic homotopy category -/

/-- The homotopy sheaves invert the `π_{*,*}`-isomorphisms, by definition. -/
lemma piIsomorphisms_isInvertedBy (s w : ℤ) :
    (piIsomorphisms S).IsInvertedBy (stablePiFunctor s w) :=
  fun _ _ _ hf ↦ hf s w

variable (S) in
/-- **The stable motivic homotopy category `SH(S)`**, as the localization of the
`S¹ ∧ 𝔾ₘ`-spectra at the `π_{*,*}`-isomorphisms. -/
def SH : Type (u + 1) := (piIsomorphisms S).Localization

instance : Category (SH S) := inferInstanceAs (Category (piIsomorphisms S).Localization)

variable (S) in
/-- The localization functor from spectra to `SH(S)`. -/
def toSH : MotSpectrumOn S ⥤ SH S := (piIsomorphisms S).Q

instance : (toSH S).IsLocalization (piIsomorphisms S) :=
  inferInstanceAs ((piIsomorphisms S).Q.IsLocalization (piIsomorphisms S))

namespace SH

/-- **The homotopy sheaf `π_{s,w}` on `SH(S)`.** -/
def stablePi (s w : ℤ) : SH S ⥤ AbSheafOn S :=
  Localization.Construction.lift (stablePiFunctor s w) (piIsomorphisms_isInvertedBy s w)

/-- `π_{s,w}` on `SH(S)` restricts to `π_{s,w}` of spectra. -/
lemma toSH_comp_stablePi (s w : ℤ) : toSH S ⋙ stablePi s w = stablePiFunctor s w :=
  Localization.Construction.fac _ _

variable (S) in
/-- The sphere spectrum, as an object of `SH(S)`. -/
def sphere : SH S := (toSH S).obj (MotSpectrumOn.sphere S)

/-- **`π_{s,w}(𝟙)` is the homotopy sheaf of the unit object of `SH(S)`.** -/
theorem stablePi_sphere (s w : ℤ) : (stablePi s w).obj (sphere S) = motivicStablePi S s w :=
  Functor.congr_obj (toSH_comp_stablePi s w) (MotSpectrumOn.sphere S)

end SH

/-- A map of spectra is an isomorphism in `SH(S)` exactly when it is a `π_{*,*}`-isomorphism. -/
theorem isIso_toSH_map_iff {E F : MotSpectrumOn S} (f : E ⟶ F) :
    IsIso ((toSH S).map f) ↔ piIsomorphisms S f := by
  refine ⟨fun h s w ↦ ?_, fun h ↦ Localization.inverts (toSH S) (piIsomorphisms S) f h⟩
  have : IsIso ((toSH S ⋙ SH.stablePi s w).map f) :=
    inferInstanceAs (IsIso ((SH.stablePi s w).map ((toSH S).map f)))
  exact (NatIso.isIso_map_iff (eqToIso (SH.toSH_comp_stablePi s w)) f).1 this

end MotSpectrumOn

end AtlasOfSpheres
