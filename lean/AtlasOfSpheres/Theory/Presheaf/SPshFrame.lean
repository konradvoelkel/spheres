import AtlasOfSpheres.ForMathlib.CategoryTheory.SmallObject
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# A frame for fibrant simplicial presheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The motivic spaces (`Theory/Motivic`) and the `C₂`-spaces (`Theory/Stable/C2/C2Fibrant.lean`) are
simplicial presheaves on an essentially small category, made fibrant by the small object argument
for a small set `J` of maps. What the two have in common is this file (decision 37 of the plan of
the Lean track: one frame, two instances).

A frame (`SPshFrame C`) on a category `C` consists of

## Main definitions and results

* a small category of representatives `Sk` with an essentially surjective `sk : Sk ⥤ C`;
* a small set of generating maps `gen : Gen → Arrow (Cᵒᵖ ⥤ SSet)` that contains the horn
  inclusions `F_U Λ[n+1, i] ⟶ F_U Δ[n+1]` at the representatives (`F_U K = K ⊗ y U`, mathlib's
  left adjoint of evaluation at `U`); the other generating maps are free (the motivic ones add
  Hirschhorn's horns on the localizing maps);
* an adjunction `L ⊣ R` of endofunctors, the shift (motivic: `L` the left Kan extension along
  `𝔾ₘ × -`, `R = Y ↦ Y(𝔾ₘ × -)`; `C₂`: `L = y(C₂/e) × -`, `R = (-)^{y(C₂/e)}`).

From it: `J` (`SPshFrame.J`), the generating maps and their images under the powers of `L`; the
small object argument for `J` (`SPshFrame.fibrantReplacement`, `X ⟶ R X` natural); fibrant
presheaves (`SPshFrame.IsFibrant`, the right lifting property against `J`) are objectwise Kan
complexes (`SPshFrame.IsFibrant.kanComplex`), and `R` keeps them fibrant
(`SPshFrame.IsFibrant.shift`) by the adjunction alone, because `J` is closed under `L` by
construction.

The cotensors by simplicial sets and the theorem that they keep the right lifting property
against `J` are in `SPshCotensor.lean`.

## Generality

Any category `C` with `Hom`-types in `Type u` and a small category of representatives, essentially
small for the small object argument; simplicial sets in the universe `u`.

## References

* P. S. Hirschhorn, *Model Categories and Their Localizations*, AMS, 2003, 4.2.1 and 4.2.4 (the
  generating maps of a left Bousfield localization of the projective model structure).
-/

universe w u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace AtlasOfSpheres

/-- **A frame for fibrant simplicial presheaves on `C`**: representatives, a small set of
generating maps containing the horns at the representatives, and a shift adjunction. -/
structure SPshFrame (C : Type w) [Category.{u} C] where
  /-- The small category of representatives. -/
  Sk : Type u
  /-- The representatives form a small category. -/
  [cat : SmallCategory Sk]
  /-- The representatives, as objects of `C`. -/
  sk : Sk ⥤ C
  /-- Every object of `C` is isomorphic to a representative. -/
  [essSurj : sk.EssSurj]
  /-- The index of the generating maps. -/
  Gen : Type u
  /-- The generating maps. -/
  gen : Gen → Arrow (Cᵒᵖ ⥤ SSet.{u})
  /-- The horn inclusion at a representative, among the generating maps. -/
  horn : (n : ℕ) → Fin (n + 2) → Sk → Gen
  /-- The generating map of a horn index is the horn inclusion `F_U Λ[n+1, i] ⟶ F_U Δ[n+1]`. -/
  gen_horn (n : ℕ) (i : Fin (n + 2)) (U : Sk) : gen (horn n i U) =
    Arrow.mk ((evaluationLeftAdjoint SSet.{u} (op (sk.obj U))).map (SSet.horn (n + 1) i).ι)
  /-- The left adjoint of the shift. -/
  shiftLeft : (Cᵒᵖ ⥤ SSet.{u}) ⥤ (Cᵒᵖ ⥤ SSet.{u})
  /-- The shift. -/
  shift : (Cᵒᵖ ⥤ SSet.{u}) ⥤ (Cᵒᵖ ⥤ SSet.{u})
  /-- The shift adjunction. -/
  shiftAdj : shiftLeft ⊣ shift

namespace SPshFrame

attribute [instance] cat essSurj

variable {C : Type w} [Category.{u} C] (F : SPshFrame C)

/-- The generating map of an index, moved `k` times along the left adjoint of the shift. -/
def genShift (g : F.Gen) : ℕ → Arrow (Cᵒᵖ ⥤ SSet.{u})
  | 0 => F.gen g
  | k + 1 => F.shiftLeft.mapArrow.obj (genShift g k)

/-- The generating maps. -/
def JBase : MorphismProperty (Cᵒᵖ ⥤ SSet.{u}) :=
  .ofHoms fun g : F.Gen ↦ (F.gen g).hom

/-- **The set `J`**: the generating maps and their images under the powers of the left adjoint
of the shift. -/
def J : MorphismProperty (Cᵒᵖ ⥤ SSet.{u}) :=
  .ofHoms fun i : F.Gen × ℕ ↦ (F.genShift i.1 i.2).hom

/-- The generating maps are in `J`. -/
lemma JBase_le : F.JBase ≤ F.J := by
  rintro _ _ _ ⟨g⟩
  exact MorphismProperty.ofHoms.mk (f := fun i : F.Gen × ℕ ↦ (F.genShift i.1 i.2).hom) (g, 0)

/-- A map with the right lifting property against `J` has it against the generating maps. -/
lemma rlp_JBase {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y} (hp : F.J.rlp p) : F.JBase.rlp p :=
  MorphismProperty.antitone_rlp F.JBase_le _ hp

/-- The shift preserves the right lifting property against `J`. -/
theorem rlp_shift {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y} (hp : F.J.rlp p) :
    F.J.rlp (F.shift.map p) := by
  rintro _ _ _ ⟨g, k⟩
  exact (F.shiftAdj.hasLiftingProperty_iff _ p).1 (hp _ (MorphismProperty.ofHoms.mk
    (f := fun i : F.Gen × ℕ ↦ (F.genShift i.1 i.2).hom) (g, k + 1)))

/-! ### The small object argument -/

/-- Simplicial sets are locally presentable, as presheaves on the simplex category. -/
instance : IsLocallyPresentable.{u} SSet.{u} :=
  inferInstanceAs (IsLocallyPresentable.{u} (SimplexCategoryᵒᵖ ⥤ Type u))

/-- The small object argument applies to `J`: simplicial presheaves on an essentially small
category are locally presentable, so the domains of the maps of the small set `J` are
`κ`-presentable for one regular cardinal `κ`. -/
instance [EssentiallySmall.{u} C] : F.J.HasSmallObjectArgument.{u} :=
  MorphismProperty.hasSmallObjectArgument_ofHoms fun i : F.Gen × ℕ ↦ F.genShift i.1 i.2

/-- A simplicial presheaf is fibrant when `X ⟶ *` has the right lifting property against `J`. -/
def IsFibrant (X : Cᵒᵖ ⥤ SSet.{u}) : Prop := F.J.rlp (terminal.from X)

variable (C) in
/-- `X ↦ (X ⟶ *)`, as a functor to arrows. -/
def toTerminalArrow : (Cᵒᵖ ⥤ SSet.{u}) ⥤ Arrow (Cᵒᵖ ⥤ SSet.{u}) where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _)

variable [EssentiallySmall.{u} C]

/-- The functorial factorization of the small object argument for `J`. -/
def factorization : MorphismProperty.FunctorialFactorizationData F.J.rlp.llp F.J.rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- **The fibrant replacement functor**: the small object argument for `J`, applied to `X ⟶ *`. -/
def fibrantReplacement : (Cᵒᵖ ⥤ SSet.{u}) ⥤ (Cᵒᵖ ⥤ SSet.{u}) :=
  toTerminalArrow C ⋙ F.factorization.Z

/-- The map `X ⟶ R X` to the fibrant replacement, natural in `X`. -/
def toFibrantReplacement : 𝟭 (Cᵒᵖ ⥤ SSet.{u}) ⟶ F.fibrantReplacement :=
  Functor.whiskerLeft (toTerminalArrow C) F.factorization.i

/-- The fibrant replacement is fibrant. -/
theorem isFibrant_fibrantReplacement (X : Cᵒᵖ ⥤ SSet.{u}) :
    F.IsFibrant (F.fibrantReplacement.obj X) := by
  have h := F.factorization.hp ((toTerminalArrow C).obj X)
  have e : F.factorization.p.app ((toTerminalArrow C).obj X) =
      terminal.from (F.fibrantReplacement.obj X) := terminalIsTerminal.hom_ext _ _
  rwa [e] at h

/-- `X ⟶ R X` has the left lifting property against every map with the right lifting property
against `J`: it is a retract of a transfinite composition of pushouts of coproducts of maps in
`J`. -/
theorem toFibrantReplacement_mem (X : Cᵒᵖ ⥤ SSet.{u}) :
    F.J.rlp.llp (F.toFibrantReplacement.app X) :=
  F.factorization.hi ((toTerminalArrow C).obj X)

omit [EssentiallySmall.{u} C] in
/-- A simplicial presheaf is fibrant when its map to some terminal object has the right lifting
property against `J`. -/
lemma isFibrant_iff_of_isTerminal {X T : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ T) (hT : IsTerminal T) :
    F.IsFibrant X ↔ F.J.rlp f :=
  F.J.rlp.arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl _) (terminalIsTerminal.uniqueUpToIso hT) (hT.hom_ext _ _))

/-- The shift of a frame is a right adjoint. -/
instance : F.shift.IsRightAdjoint := ⟨_, ⟨F.shiftAdj⟩⟩

variable {F}

omit [EssentiallySmall.{u} C] in
/-- **The shift of a fibrant presheaf is fibrant.** -/
theorem IsFibrant.shift {Y : Cᵒᵖ ⥤ SSet.{u}} (hY : F.IsFibrant Y) :
    F.IsFibrant (F.shift.obj Y) :=
  (F.isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj F.shift _)).2
    (F.rlp_shift hY)

/-! ### Fibrant presheaves are objectwise Kan complexes -/

omit [EssentiallySmall.{u} C] in
open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A map with the right lifting property against the generating maps is a Kan fibration on the
representatives. -/
lemma fibration_app_sk (F : SPshFrame C) {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y} (hp : F.JBase.rlp p)
    (U : F.Sk) :
    Fibration (p.app (op (F.sk.obj U))) := by
  refine (fibration_iff _).2 ?_
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  have h := hp _ (MorphismProperty.ofHoms.mk (f := fun g : F.Gen ↦ (F.gen g).hom) (F.horn n i U))
  exact ((evaluationAdjunctionRight SSet.{u} (op (F.sk.obj U))).hasLiftingProperty_iff _ p).1
    ((HasLiftingProperty.iff_of_arrow_iso_left (eqToIso (F.gen_horn n i U)) p).1 h)

omit [EssentiallySmall.{u} C] in
open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The values of a fibrant presheaf on the representatives are Kan complexes. -/
theorem IsFibrant.kanComplex_sk {X : Cᵒᵖ ⥤ SSet.{u}} (hX : F.IsFibrant X) (U : F.Sk) :
    SSet.KanComplex (X.obj (op (F.sk.obj U))) :=
  (HomotopicalAlgebra.isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj
    ((evaluation _ _).obj (op (F.sk.obj U))) _)).2 (F.fibration_app_sk (F.rlp_JBase hX) U)

omit [EssentiallySmall.{u} C] in
open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **The values of a fibrant presheaf are Kan complexes.** -/
theorem IsFibrant.kanComplex {X : Cᵒᵖ ⥤ SSet.{u}} (hX : F.IsFibrant X) (U : C) :
    SSet.KanComplex (X.obj (op U)) := by
  have h := hX.kanComplex_sk (F.sk.objPreimage U)
  let e : X.obj (op (F.sk.obj (F.sk.objPreimage U))) ≅ X.obj (op U) :=
    X.mapIso (F.sk.objObjPreimageIso U).op.symm
  exact (HomotopicalAlgebra.fibration_iff _).2
    (((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff
      (Arrow.isoMk e (Iso.refl _) (terminalIsTerminal.hom_ext _ _))).1
      ((HomotopicalAlgebra.fibration_iff _).1 h))

/-- The values of the fibrant replacement are Kan complexes. -/
instance (F : SPshFrame C) (X : Cᵒᵖ ⥤ SSet.{u}) (U : C) :
    SSet.KanComplex ((F.fibrantReplacement.obj X).obj (op U)) :=
  (F.isFibrant_fibrantReplacement X).kanComplex U

end SPshFrame

end AtlasOfSpheres
