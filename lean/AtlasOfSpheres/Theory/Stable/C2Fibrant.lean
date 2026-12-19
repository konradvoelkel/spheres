import AtlasOfSpheres.Theory.Stable.C2Spectrum
import AtlasOfSpheres.Theory.Presheaf.SPshCotensor
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The fibrant replacement of `C₂`-spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The first step towards the homotopy groups of `C₂`-spaces (`C2Spectrum.lean`): a fibrant
replacement functor, by the small object argument. It is the general frame of fibrant simplicial
presheaves (`Theory/Presheaf/SPshFrame.lean`, decision 37 of the plan of the Lean track) with the
`C₂` data (`C2SPsh.frame`), as `motivicFrame` is the motivic one; here without localizing maps.

* `C2SPsh`: unpointed simplicial presheaves on the orbit category of `C₂`.
* `C2SPsh.frame`: the representatives are all orbits; the generating maps are the horn inclusions
  at the representables, `F_c Λ[n+1, i] ⟶ F_c Δ[n+1]`, with `F_c K = K ⊗ y c` mathlib's left
  adjoint of evaluation at the orbit `c` (`evaluationLeftAdjoint`); the shift is
  `Z ↦ Z^{y(C₂/e)}`, right adjoint to the product with the free orbit `y(C₂/e)`.
* `C2SPsh.J`: the frame's `J`, the horns and their products with the powers of `y(C₂/e)`. Its
  injective objects have Kan complexes as values (`C2SPsh.IsFibrant.kanComplex`): they are
  fibrant in the projective model structure, which by Elmendorf's theorem models `C₂`-spaces (not
  formalized). The products make `Z ↦ Z^{y(C₂/e)}` keep fibrant objects fibrant
  (`C2SPsh.IsFibrant.freeShift`), by the adjunction alone; the `σ`-loops need this.
* `C2SPsh.fibrantReplacement`, `C2SPsh.toFibrantReplacement`: the small object argument for `J`,
  applied to `X ⟶ *`; `X ⟶ R X` has the left lifting property against the `J`-fibrations
  (`toFibrantReplacement_mem`).
* `C2Space.forget`, `C2Space.fibrantReplacement`: the same for pointed `C₂`-spaces, pointed by the
  image of the base point, a functor with `X ⟶ R X` natural (`C2Space.toFibrantReplacement`).

## Generality

The argument is the frame's, for simplicial presheaves on any category with small
representatives; the orbit category of `C₂` is the case needed here, and it is in `Type`, so the
small object argument runs in universe `0`.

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

/-- **The `C₂` frame**: all orbits as representatives, the horns at the representables as
generating maps, and the shift `Z ↦ Z^{y(C₂/e)}`. -/
abbrev frame : SPshFrame C2Orbit where
  Sk := C2Orbit
  sk := 𝟭 _
  Gen := (n : ℕ) × Fin (n + 2) × C2Orbit
  gen j := Arrow.mk ((evaluationLeftAdjoint SSet.{0} (op j.2.2)).map (SSet.horn (j.1 + 1) j.2.1).ι)
  horn n i c := ⟨n, i, c⟩
  gen_horn _ _ _ := rfl
  shiftLeft := tensorLeft freeOrbit
  shift := freeShift
  shiftAdj := ihom.adjunction freeOrbit

/-- **The generating maps**: the horn inclusions at the representables, and their products with
the powers of the free orbit `y(C₂/e)`. The products are trivial cofibrations of the projective
model structure, so the injective objects are the same as for the horns alone (not formalized,
not used); they are there so that `Z ↦ Z^{y(C₂/e)}` keeps fibrant objects fibrant by the
adjunction alone (`IsFibrant.freeShift`), as `SPsh.genGm` does for `𝔾ₘ` on the motivic side. -/
abbrev J : MorphismProperty C2SPsh := frame.J

instance : EssentiallySmall.{0} C2Orbit := essentiallySmallSelf _

/-- A simplicial presheaf is fibrant when `X ⟶ *` has the right lifting property against `J`. -/
abbrev IsFibrant (X : C2SPsh) : Prop := frame.IsFibrant X

/-- The fibrant replacement functor: the small object argument for `J`, applied to `X ⟶ *`. -/
abbrev fibrantReplacement : C2SPsh ⥤ C2SPsh := frame.fibrantReplacement

/-- The map `X ⟶ R X` to the fibrant replacement, natural in `X`. -/
abbrev toFibrantReplacement : 𝟭 C2SPsh ⟶ fibrantReplacement := frame.toFibrantReplacement

/-- The fibrant replacement is fibrant. -/
theorem isFibrant_fibrantReplacement (X : C2SPsh) : IsFibrant (fibrantReplacement.obj X) :=
  frame.isFibrant_fibrantReplacement X

/-- `X ⟶ R X` has the left lifting property against every map with the right lifting property
against `J`. -/
theorem toFibrantReplacement_mem (X : C2SPsh) : J.rlp.llp (toFibrantReplacement.app X) :=
  frame.toFibrantReplacement_mem X

/-- The values of a fibrant simplicial presheaf are Kan complexes. -/
theorem IsFibrant.kanComplex {X : C2SPsh} (hX : IsFibrant X) (c : C2Orbit) :
    SSet.KanComplex (X.obj (op c)) :=
  SPshFrame.IsFibrant.kanComplex hX c

/-- A map with the right lifting property against `J` keeps it after `Z ↦ Z^{y(C₂/e)}`: the
generating maps are closed under the left adjoint `y(C₂/e) × -`. -/
theorem rlp_freeShift {X Y : C2SPsh} {p : X ⟶ Y} (hp : J.rlp p) : J.rlp (freeShift.map p) :=
  frame.rlp_shift hp

/-- **`Z^{y(C₂/e)}` is fibrant when `Z` is.** -/
theorem IsFibrant.freeShift {Z : C2SPsh} (hZ : IsFibrant Z) : IsFibrant (freeShift.obj Z) :=
  SPshFrame.IsFibrant.shift hZ

open MonoidalCategory.Arrow in
/-- `y(C₂/e) × -` commutes with the pushout products with constant presheaves. -/
def freeOrbitPushoutProductIso {K L : SSet.{0}} (i : K ⟶ L) (g : Arrow C2SPsh) :
    ((SPshFrame.const C2Orbit).map i □ Arrow.mk (freeOrbit ◁ g.hom)) ≅
      Arrow.mk (freeOrbit ◁ ((SPshFrame.const C2Orbit).map i □ g).hom) :=
  PushoutProduct.braiding _ _ ≪≫ (PushoutProduct.whiskerLeftIso g _).symm ≪≫
    (tensorLeft freeOrbit).mapArrow.mapIso (PushoutProduct.braiding g _)

/-- **The `C₂` frame for the cotensor theorem**: no maps other than horns, and `y(C₂/e) × -`
commutes with the pushout products with constant presheaves, so the shift `Z ↦ Z^{y(C₂/e)}` is
compatible with the corner maps of cotensors. -/
def cotensorData : SPshFrame.CotensorData frame where
  Loc := PEmpty
  loc := PEmpty.elim
  locGen := PEmpty.elim
  gen_locGen s := s.elim
  cases g := Or.inl ⟨g.1, g.2.1, g.2.2, rfl⟩
  shift_lift := by
    intro g X Y p K L i _ sq h
    refine ((SPshFrame.cotensorAdjunction₂ C2Orbit).hasLiftingProperty_iff
      (SPshFrame.tensorPushoutObjObj i _) sq).1 ?_
    refine (HasLiftingProperty.iff_of_arrow_iso_left
      (SPshFrame.tensorPushoutObjObjιIso i _) p).1 ?_
    refine (HasLiftingProperty.iff_of_arrow_iso_left (freeOrbitPushoutProductIso i g) p).2 ?_
    refine ((ihom.adjunction freeOrbit).hasLiftingProperty_iff _ p).2 ?_
    refine (HasLiftingProperty.iff_of_arrow_iso_left
      (SPshFrame.tensorPushoutObjObjιIso i g.hom) _).2 ?_
    exact ((SPshFrame.cotensorAdjunction₂ C2Orbit).hasLiftingProperty_iff _ _).2
      (h (Functor.PullbackObjObj.ofHasPullback _ _ _))

/-- **The path objects of a fibrant `C₂`-presheaf**: for a fibrant `Y` and a monomorphism
`i : K ⟶ L` of simplicial sets, the restriction `Y ^ L ⟶ Y ^ K` has the right lifting property
against `J`; for `∂Δ[1] ⟶ Δ[1]` this is the path object `Y ^ Δ[1] ⟶ Y ^ ∂Δ[1]`. -/
theorem IsFibrant.rlp_cotensor_map {Y : C2SPsh} (hY : IsFibrant Y) {K L : SSet.{0}}
    (i : K ⟶ L) [Mono i] : J.rlp (((SPshFrame.cotensor C2Orbit).map i.op).app Y) :=
  SPshFrame.IsFibrant.rlp_cotensor_map cotensorData hY i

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
