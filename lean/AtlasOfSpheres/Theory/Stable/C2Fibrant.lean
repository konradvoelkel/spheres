import AtlasOfSpheres.Theory.Stable.C2Spectrum
import AtlasOfSpheres.ForMathlib.CategoryTheory.SmallObject
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# The fibrant replacement of `C₂`-spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The first step towards the homotopy groups of `C₂`-spaces (`C2Spectrum.lean`): a fibrant
replacement functor, by the small object argument, as `MotivicFibrant.lean` has it on the motivic
side, here without localizing maps.

* `C2SPsh`: unpointed simplicial presheaves on the orbit category of `C₂`.
* `C2SPsh.J`: the horn inclusions at the representables, `F_c Λ[n+1, i] ⟶ F_c Δ[n+1]`, with
  `F_c K = K ⊗ y c` mathlib's left adjoint of evaluation at the orbit `c`
  (`evaluationLeftAdjoint`), and their products with the powers of the free orbit `y(C₂/e)`. Its
  injective objects have Kan complexes as values (`C2SPsh.IsFibrant.kanComplex`): they are
  fibrant in the projective model structure, which by Elmendorf's theorem models `C₂`-spaces (not
  formalized). The products make `Z ↦ Z^{y(C₂/e)}` keep fibrant objects fibrant
  (`C2SPsh.IsFibrant.freeShift`), by the adjunction alone; the `σ`-loops need this.
* `C2SPsh.fibrantReplacement`, `C2SPsh.toFibrantReplacement`: the small object argument for `J`
  (`HasSmallObjectArgument C2SPsh.J`), applied to `X ⟶ *`; `X ⟶ R X` has the left lifting
  property against the `J`-fibrations (`toFibrantReplacement_mem`).
* `C2Space.forget`, `C2Space.fibrantReplacement`: the same for pointed `C₂`-spaces, pointed by the
  image of the base point, a functor with `X ⟶ R X` natural (`C2Space.toFibrantReplacement`).

## Generality

The argument is the one for simplicial presheaves on any small category; the orbit category of
`C₂` is the case needed here, and it is in `Type`, so the small object argument runs in universe
`0`.

## References

* P. S. Hirschhorn, *Model Categories and Their Localizations*, 11.6.1 (the projective model
  structure; not formalized here, only its generating trivial cofibrations are used).
-/

open CategoryTheory Limits MonoidalCategory TauCeti Opposite

noncomputable section

namespace AtlasOfSpheres

/-- Unpointed simplicial presheaves on the orbit category of `C₂`. -/
abbrev C2SPsh : Type 1 := C2Orbitᵒᵖ ⥤ SSet.{0}

namespace C2SPsh

instance : MonoidalClosed C2SPsh := Functor.functorCategoryMonoidalClosed _ _

/-- The free orbit `y(C₂/e)`, as a simplicial presheaf, discrete in the simplicial direction. -/
abbrev freeOrbit : C2SPsh := C2Space.freeOrbit ⋙ C2Space.discrete

/-- `Z ↦ Z^{y(C₂/e)}`, the right adjoint of `A ↦ y(C₂/e) × A`: its value at `C₂/H` is the value
of `Z` at `C₂/H × C₂/e`. -/
abbrev freeShift : C2SPsh ⥤ C2SPsh := ihom freeOrbit

/-- The product of a map with `y(C₂/e)`. -/
def shiftArrow (f : Arrow C2SPsh) : Arrow C2SPsh := Arrow.mk (freeOrbit ◁ f.hom)

/-- The index of a generating map: a horn `Λ[n+1, i]`, an orbit `c` and a power `k`. -/
abbrev HornIndex : Type := (n : ℕ) × Fin (n + 2) × C2Orbit × ℕ

/-- The generating map `y(C₂/e)^k × F_c Λ[n+1, i] ⟶ y(C₂/e)^k × F_c Δ[n+1]` of an index. -/
def hornGen (j : HornIndex) : Arrow C2SPsh :=
  shiftArrow^[j.2.2.2]
    (Arrow.mk ((evaluationLeftAdjoint SSet.{0} (op j.2.2.1)).map (SSet.horn (j.1 + 1) j.2.1).ι))

/-- **The generating maps**: the horn inclusions at the representables, and their products with
the powers of the free orbit `y(C₂/e)`. The products are trivial cofibrations of the projective
model structure, so the injective objects are the same as for the horns alone (not formalized,
not used); they are there so that `Z ↦ Z^{y(C₂/e)}` keeps fibrant objects fibrant by the
adjunction alone (`IsFibrant.freeShift`), as `SPsh.genGm` does for `𝔾ₘ` on the motivic side. -/
def J : MorphismProperty C2SPsh := .ofHoms fun j : HornIndex ↦ (hornGen j).hom

instance : IsLocallyPresentable.{0} SSet.{0} :=
  inferInstanceAs (IsLocallyPresentable.{0} (SimplexCategoryᵒᵖ ⥤ Type))

/-- The small object argument applies to `J`: simplicial presheaves on a small category are
locally presentable. -/
instance : J.HasSmallObjectArgument.{0} :=
  MorphismProperty.hasSmallObjectArgument_ofHoms hornGen

/-- A simplicial presheaf is fibrant when `X ⟶ *` has the right lifting property against `J`. -/
def IsFibrant (X : C2SPsh) : Prop := J.rlp (terminal.from X)

/-- `X ↦ (X ⟶ *)`, as a functor to arrows. -/
def toTerminalArrow : C2SPsh ⥤ Arrow C2SPsh where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _)

/-- The functorial factorization of the small object argument for `J`. -/
def factorization : MorphismProperty.FunctorialFactorizationData J.rlp.llp J.rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- The fibrant replacement functor: the small object argument for `J`, applied to `X ⟶ *`. -/
def fibrantReplacement : C2SPsh ⥤ C2SPsh := toTerminalArrow ⋙ factorization.Z

/-- The map `X ⟶ R X` to the fibrant replacement, natural in `X`. -/
def toFibrantReplacement : 𝟭 C2SPsh ⟶ fibrantReplacement :=
  Functor.whiskerLeft toTerminalArrow factorization.i

/-- The fibrant replacement is fibrant. -/
theorem isFibrant_fibrantReplacement (X : C2SPsh) : IsFibrant (fibrantReplacement.obj X) := by
  have h := factorization.hp (toTerminalArrow.obj X)
  have e : factorization.p.app (toTerminalArrow.obj X) =
      terminal.from (fibrantReplacement.obj X) := terminalIsTerminal.hom_ext _ _
  rwa [e] at h

/-- `X ⟶ R X` has the left lifting property against every map with the right lifting property
against `J`. -/
theorem toFibrantReplacement_mem (X : C2SPsh) : J.rlp.llp (toFibrantReplacement.app X) :=
  factorization.hi (toTerminalArrow.obj X)

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A map with the right lifting property against `J` is objectwise a Kan fibration. -/
lemma fibration_app {X Y : C2SPsh} {p : X ⟶ Y} (hp : J.rlp p) (c : C2Orbit) :
    Fibration (p.app (op c)) := by
  refine (fibration_iff _).2 ?_
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact ((evaluationAdjunctionRight SSet.{0} (op c)).hasLiftingProperty_iff _ p).1
    (hp _ (MorphismProperty.ofHoms.mk (f := fun j : HornIndex ↦ (hornGen j).hom) ⟨n, i, c, 0⟩))

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The values of a fibrant simplicial presheaf are Kan complexes. -/
theorem IsFibrant.kanComplex {X : C2SPsh} (hX : IsFibrant X) (c : C2Orbit) :
    SSet.KanComplex (X.obj (op c)) :=
  (HomotopicalAlgebra.isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj
    ((evaluation _ _).obj (op c)) _)).2 (fibration_app hX c)

instance (X : C2SPsh) (c : C2Orbit) : SSet.KanComplex ((fibrantReplacement.obj X).obj (op c)) :=
  (isFibrant_fibrantReplacement X).kanComplex c

/-- A map with the right lifting property against `J` keeps it after `Z ↦ Z^{y(C₂/e)}`: the
generating maps are closed under the left adjoint `y(C₂/e) × -`. -/
theorem rlp_freeShift {X Y : C2SPsh} {p : X ⟶ Y} (hp : J.rlp p) : J.rlp (freeShift.map p) := by
  intro A B f hf
  obtain ⟨⟨n, i, c, k⟩⟩ := hf
  have h := hp _ (MorphismProperty.ofHoms.mk (f := fun j : HornIndex ↦ (hornGen j).hom)
    ⟨n, i, c, k + 1⟩)
  rw [hornGen, Function.iterate_succ_apply'] at h
  exact ((ihom.adjunction freeOrbit).hasLiftingProperty_iff _ p).1 h

/-- A simplicial presheaf is fibrant when its map to some terminal object has the right lifting
property against `J`. -/
lemma isFibrant_iff_of_isTerminal {X T : C2SPsh} (f : X ⟶ T) (hT : IsTerminal T) :
    IsFibrant X ↔ J.rlp f :=
  J.rlp.arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl _) (terminalIsTerminal.uniqueUpToIso hT) (hT.hom_ext _ _))

/-- **`Z^{y(C₂/e)}` is fibrant when `Z` is.** -/
theorem IsFibrant.freeShift {Z : C2SPsh} (hZ : IsFibrant Z) : IsFibrant (freeShift.obj Z) :=
  (isFibrant_iff_of_isTerminal _
    (terminalIsTerminal.isTerminalObj C2SPsh.freeShift _)).2 (rlp_freeShift hZ)

end C2SPsh

namespace C2Space

/-- The underlying unpointed simplicial presheaf of a pointed `C₂`-space. -/
abbrev forget : C2Space ⥤ C2SPsh := (Functor.whiskeringRight _ _ _).obj (Under.forget _)

/-- **The fibrant replacement of a pointed `C₂`-space**: the fibrant replacement of the underlying
presheaf, pointed by the image of the base point. -/
@[simps]
def fibrantReplacementObj (X : C2Space) : C2Space where
  obj c := Under.mk ((X.obj c).hom ≫ (C2SPsh.toFibrantReplacement.app (forget.obj X)).app c)
  map {c c'} f := Under.homMk ((C2SPsh.fibrantReplacement.obj (forget.obj X)).map f) (by
    have h := (C2SPsh.toFibrantReplacement.app (forget.obj X)).naturality f
    dsimp at h ⊢
    rw [Category.assoc, ← h, ← Category.assoc, Under.w])
  map_id c := Under.UnderMorphism.ext <| by
    change (C2SPsh.fibrantReplacement.obj (forget.obj X)).map (𝟙 c) = 𝟙 _
    simp
  map_comp f g := Under.UnderMorphism.ext <| by
    change (C2SPsh.fibrantReplacement.obj (forget.obj X)).map (f ≫ g) = _ ≫ _
    simp

/-- **The fibrant replacement functor of pointed `C₂`-spaces.** -/
@[simps]
def fibrantReplacement : C2Space ⥤ C2Space where
  obj := fibrantReplacementObj
  map {X Y} φ :=
    { app c := Under.homMk ((C2SPsh.fibrantReplacement.map (forget.map φ)).app c) (by
        have h := congrArg (fun t ↦ NatTrans.app t c)
          (C2SPsh.toFibrantReplacement.naturality (forget.map φ))
        exact (Category.assoc _ _ _).trans ((congrArg ((X.obj c).hom ≫ ·) h.symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Under.w (φ.app c))))))
      naturality c c' f := Under.UnderMorphism.ext
        ((C2SPsh.fibrantReplacement.map (forget.map φ)).naturality f) }
  map_id X := NatTrans.ext <| funext fun c ↦ Under.UnderMorphism.ext <| by
    change (C2SPsh.fibrantReplacement.map (forget.map (𝟙 X))).app c = 𝟙 _
    simp
  map_comp φ ψ := NatTrans.ext <| funext fun c ↦ Under.UnderMorphism.ext <| by
    change (C2SPsh.fibrantReplacement.map (forget.map (φ ≫ ψ))).app c =
      (C2SPsh.fibrantReplacement.map (forget.map φ)).app c ≫
        (C2SPsh.fibrantReplacement.map (forget.map ψ)).app c
    simp

/-- The map `X ⟶ R X` of pointed `C₂`-spaces, natural in `X`. -/
@[simps]
def toFibrantReplacement : 𝟭 C2Space ⟶ fibrantReplacement where
  app X :=
    { app c := Under.homMk ((C2SPsh.toFibrantReplacement.app (forget.obj X)).app c) rfl
      naturality _ _ f := Under.UnderMorphism.ext
        ((C2SPsh.toFibrantReplacement.app (forget.obj X)).naturality f) }
  naturality _ _ φ := NatTrans.ext <| funext fun c ↦ Under.UnderMorphism.ext <|
    congrArg (fun t ↦ NatTrans.app t c) (C2SPsh.toFibrantReplacement.naturality
      (forget.map φ))

instance (X : C2Space) (c : C2Orbit) :
    SSet.KanComplex ((fibrantReplacement.obj X).obj (op c)).right :=
  inferInstanceAs (SSet.KanComplex
    ((C2SPsh.fibrantReplacement.obj (forget.obj X)).obj (op c)))

end C2Space

end AtlasOfSpheres
