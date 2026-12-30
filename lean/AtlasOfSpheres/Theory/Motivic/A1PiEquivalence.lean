import AtlasOfSpheres.Theory.Motivic.MotivicEvaluation
import AtlasOfSpheres.Theory.Motivic.MotivicLeftProper
import AtlasOfSpheres.Theory.Motivic.MotivicWeakComparison
import AtlasOfSpheres.Theory.Simplicial.WeakEquivalenceBijective

/-!
# A¹-equivalences of pointed spaces induce isomorphisms of homotopy sheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`IsPiEquivalence.of_isA1Equiv`: a map of pointed spaces whose underlying map is an A¹-equivalence
induces isomorphisms on all the motivic homotopy sheaves, of sets and of groups. The base points
play no role in the hypothesis.

The proof: the fibrant replacement of the map is a weak homotopy equivalence at every scheme. Its
mapping path presheaf factors it as a section of an objectwise trivial fibration followed by an
objectwise trivial fibration, both pointed, and the derived `𝔾ₘ`-loops preserve objectwise trivial
fibrations.

## Generality

Every base scheme `S`. The converse is not proved.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti
open AlgebraicGeometry SSet SSet.KanComplex

noncomputable section

namespace AtlasOfSpheres

open SPsh MotSpaceFtOn

variable {S : Scheme.{u}}

/-- A map of underlying simplicial presheaves that keeps the base points is a map of pointed
spaces. -/
def MotSpaceFtOn.homOfUnderlying (X Y : MotSpaceFtOn S)
    (f : (MotSpaceFtOn.forget S).obj X ⟶ (MotSpaceFtOn.forget S).obj Y)
    (hf : X.basePoint.map f = Y.basePoint) : X ⟶ Y where
  app V := Under.homMk (f.app V) (by
    have h : (f.app V).app _ (X.basePoint.pt V) = Y.basePoint.pt V :=
      congrArg (fun y : ((MotSpaceFtOn.forget S).obj Y).BasePoint ↦ y.pt V) hf
    have e (Z : MotSpaceFtOn S) : (Z.obj V).hom = SSet.const (Z.basePoint.pt V) :=
      SSet.yonedaEquiv.injective ((PointedSSet.hom_app _ _ _).trans
        (SSet.yonedaEquiv_const _).symm)
    rw [e X, e Y, ← h]
    exact SSet.const_comp _ _)
  naturality V W g := by
    ext : 1
    exact f.naturality g

/-- *Derived `𝔾ₘ`-loops and objectwise weak equivalences*: a map of pointed spaces with Kan values
that is a weak homotopy equivalence at every scheme stays one after `w` derived `𝔾ₘ`-loops. -/
theorem isWeakHomotopyEquivalence_gmLoopSpaceMap {X Y : MotSpaceFtOn S} (φ : X ⟶ Y)
    [∀ V, KanComplex (X.obj V).right] [∀ V, KanComplex (Y.obj V).right]
    [∀ V, IsWeakHomotopyEquivalence (φ.app V).right] (w : ℕ) (V : (SmFtSite S)ᵒᵖ) :
    IsWeakHomotopyEquivalence ((gmLoopSpaceMap w φ).app V).right := by
  let T := (MotSpaceFtOn.forget S).obj Y
  let R := (MotSpaceFtOn.forget S).obj X
  let u : R ⟶ T := (MotSpaceFtOn.forget S).map φ
  let P := pullback (pathEnd T 1) u
  let a : P ⟶ pathObj T := pullback.fst _ _
  let b : P ⟶ R := pullback.snd _ _
  have sq : IsPullback a b (pathEnd T 1) u := IsPullback.of_hasPullback _ _
  let q : P ⟶ T := a ≫ pathEnd T 0
  let c : R ⟶ P := sq.lift (u ≫ constPaths T) (𝟙 R)
    (by rw [Category.assoc, constPaths_pathEnd, Category.comp_id, Category.id_comp])
  have hcb : c ≫ b = 𝟙 R := sq.lift_snd _ _ _
  have hcq : c ≫ q = u := by
    rw [← Category.assoc, sq.lift_fst, Category.assoc, constPaths_pathEnd, Category.comp_id]
  let Z : MotSpaceFtOn S := (X.basePoint.map c).toPointed
  have hZ : Z.basePoint = X.basePoint.map c := BasePoint.basePoint_toPointed _
  have hb : (Z.basePoint.map b) = X.basePoint := by
    rw [hZ]
    ext V
    exact congrArg (fun t : R ⟶ R ↦ (t.app V).app _ (X.basePoint.pt V)) hcb
  have hq : (Z.basePoint.map q) = Y.basePoint := by
    rw [hZ]
    ext V
    exact (congrArg (fun t : R ⟶ T ↦ (t.app V).app _ (X.basePoint.pt V)) hcq).trans
      (PointedSSet.app_point (φ.app V) _)
  let s : X ⟶ Z := MotSpaceFtOn.homOfUnderlying X Z c hZ.symm
  let β : Z ⟶ X := MotSpaceFtOn.homOfUnderlying Z X b hb
  let κ : Z ⟶ Y := MotSpaceFtOn.homOfUnderlying Z Y q hq
  have hsβ : s ≫ β = 𝟙 X := by
    ext V : 2
    ext : 1
    exact NatTrans.congr_app hcb V
  have hsκ : s ≫ κ = φ := by
    ext V : 2
    ext : 1
    exact NatTrans.congr_app hcq V
  have hβ : IsObjectwiseTrivialFibration β := fun V ↦ by
    have : KanComplex (T.obj V) := ‹∀ V, KanComplex (Y.obj V).right› V
    have ht : (MorphismProperty.monomorphisms SSet.{u}).rlp ((pathEnd T 1).app V) :=
      MorphismProperty.comp_mem _ _ _ rlp_monomorphisms_pre_δ_one (MorphismProperty.of_isIso _ _)
    exact MorphismProperty.of_isPullback (sq.map ((evaluation _ _).obj V)) ht
  have hκ : IsObjectwiseTrivialFibration κ := fun V ↦ by
    have hs := sq.map ((evaluation _ _).obj V)
    have : KanComplex (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).obj R) :=
      ‹∀ V, KanComplex (X.obj V).right› V
    have : KanComplex (T.obj V) := ‹∀ V, KanComplex (Y.obj V).right› V
    have : IsWeakHomotopyEquivalence (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).map u) :=
      inferInstanceAs (IsWeakHomotopyEquivalence (φ.app V).right)
    exact rlp_monomorphisms_mappingPath (e := 𝟙 ((ihom (Δ[1] : SSet.{u})).obj (T.obj V)))
      (e₀ := (pathEnd T 0).app V) (e₁ := (pathEnd T 1).app V)
      ((pathEnd_toPoints T 0 V).trans (Category.id_comp _).symm)
      ((pathEnd_toPoints T 1 V).trans (Category.id_comp _).symm) hs
  have wβ := isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_gmLoopSpaceMap w hβ V)
  have wκ := isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_gmLoopSpaceMap w hκ V)
  have e₁ : ((gmLoopSpaceMap w s).app V).right ≫ ((gmLoopSpaceMap w β).app V).right = 𝟙 _ :=
    congrArg (fun t ↦ (t.app V).right)
      ((gmLoopSpaceMap_comp w s β).symm.trans
        ((congrArg (gmLoopSpaceMap w) hsβ).trans (gmLoopSpaceMap_id w X)))
  have ws : IsWeakHomotopyEquivalence ((gmLoopSpaceMap w s).app V).right := by
    have : IsWeakHomotopyEquivalence
        (((gmLoopSpaceMap w s).app V).right ≫ ((gmLoopSpaceMap w β).app V).right) := by
      rw [e₁]
      infer_instance
    exact .of_postcomp _ ((gmLoopSpaceMap w β).app V).right
  have e₂ : ((gmLoopSpaceMap w φ).app V).right =
      ((gmLoopSpaceMap w s).app V).right ≫ ((gmLoopSpaceMap w κ).app V).right :=
    congrArg (fun t ↦ (t.app V).right)
      ((congrArg (gmLoopSpaceMap w) hsκ).symm.trans (gmLoopSpaceMap_comp w s κ))
  rw [e₂]
  infer_instance

/-- *An A¹-equivalence of the underlying presheaves is a π-equivalence* of pointed spaces. -/
theorem IsPiEquivalence.of_isA1Equiv {X Y : MotSpaceFtOn S} (f : X ⟶ Y)
    (hf : IsA1Equiv ((MotSpaceFtOn.forget S).map f)) : IsPiEquivalence f := by
  let φ := MotSpaceFtOn.fibrantReplacementMap f
  have : ∀ V, KanComplex (X.fibrantReplacement.obj V).right := fun V ↦
    (MotSpaceFtOn.isMotivicFibrant_fibrantReplacement X).kanComplex V.unop
  have : ∀ V, KanComplex (Y.fibrantReplacement.obj V).right := fun V ↦
    (MotSpaceFtOn.isMotivicFibrant_fibrantReplacement Y).kanComplex V.unop
  have : ∀ V, IsWeakHomotopyEquivalence (φ.app V).right := hf
  have key (w m : ℕ) (V : (SmFtSite S)ᵒᵖ) {x y} (hx : ((gmLoopSpaceMap w φ).app V).right.app _ x = y)
      [KanComplex ((gmLoopSpace w X.fibrantReplacement).obj V).right]
      [KanComplex ((gmLoopSpace w Y.fibrantReplacement).obj V).right] :
      Function.Bijective (π.map ((gmLoopSpaceMap w φ).app V).right hx : π m _ x → π m _ y) := by
    have := isWeakHomotopyEquivalence_gmLoopSpaceMap φ w V
    exact bijective_π_map _ m hx
  constructor
  · intro n w
    have : ∀ V, IsIso ((MotSpaceFtOn.motivicPiSetPresheafMap f n w).app V) := fun V ↦
      (isIso_iff_bijective _).2 (key w n V (PointedSSet.app_point _ _))
    have := NatIso.isIso_of_isIso_app (MotSpaceFtOn.motivicPiSetPresheafMap f n w)
    exact inferInstanceAs (IsIso ((nisSheafify S (Type u)).map
      (MotSpaceFtOn.motivicPiSetPresheafMap f n w)))
  · intro n w
    have : IsIso (piGrpMap (gmLoopSpaceMap w φ) n) := by
      have : ∀ V, IsIso ((piGrpMap (gmLoopSpaceMap w φ) n).app V) := fun V ↦
        (ConcreteCategory.isIso_iff_bijective _).2
          (key w (n + 1) V (PointedSSet.app_point _ _))
      exact NatIso.isIso_of_isIso_app _
    have : IsIso (gmLoopsIterMap w (piGrpMap φ n)) := by
      have h := gmLoopSpacePiIso_natural w φ n
      have : IsIso ((gmLoopSpacePiIso w X.fibrantReplacement n).hom ≫
          gmLoopsIterMap w (piGrpMap φ n)) := by
        rw [← h]
        infer_instance
      exact IsIso.of_isIso_comp_left (gmLoopSpacePiIso w X.fibrantReplacement n).hom _
    have : IsIso (MotSpaceFtOn.motivicPiPresheafMap f n w) := this
    exact inferInstanceAs (IsIso ((nisSheafify S AddGrpCat.{u}).map
      (Functor.whiskerRight (MotSpaceFtOn.motivicPiPresheafMap f n w) GrpCat.toAddGrp)))

end AtlasOfSpheres
