import AtlasOfSpheres.MotivicLoops

/-!
# The map `R E ⟶ Ω^{2,1} R E'` of a map `S¹ ∧ E ∧ 𝔾ₘ ⟶ E'`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For pointed spaces `E`, `E'` and a map `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ E'`, a map of pointed spaces
`R E ⟶ Ω^{2,1} R E'` between the fibrant replacements (`MotSpaceFtOn.suspensionLift`): what the
suspension map `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` of the stable homotopy sheaves is induced by.

* `MotSpaceFtOn.fibrantReplacement E`: the fibrant replacement `R` of the underlying presheaf
  (`MotivicFibrant.lean`), pointed by the image of the base point, with the map of pointed spaces
  `E ⟶ R E` (`MotSpaceFtOn.toFibrantReplacement`). A map of pointed spaces from `E` to a
  motivically fibrant space extends to `R E` (`MotSpaceFtOn.exists_fibrantReplacement_lift`):
  `E ⟶ R E` has the left lifting property against the `J`-fibrations, and the extension is
  pointed because `E ⟶ R E` is.
* `MotSpaceFtOn.gmTaut`: the first projection `𝔾ₘ × V ⟶ 𝔾ₘ`, the tautological section of `𝔾ₘ`
  over `𝔾ₘ × V`, as a map from the unit (the constant `0`-sphere) to `𝔾ₘ(𝔾ₘ × -)`. It restricts
  to the base point `1` along the unit section (`MotSpaceFtOn.gmTaut_gmRestrict`).
* `MotSpaceFtOn.gmAdjoint σ : A ⟶ Z(𝔾ₘ × -)` for `σ : A ∧ 𝔾ₘ ⟶ Z`: over `V`,
  `a ↦ σ(pr^* a ∧ t)` with `pr : 𝔾ₘ × V ⟶ V` and `t` the tautological section. It restricts to
  the base point along the unit section (`MotSpaceFtOn.gmAdjoint_gmRestrict`), so it is a map to
  the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` (`MotSpaceFtOn.gmHomotopyFiberLift`).
* `MotSpaceFtOn.curryConst K`: a map `K ∧ E ⟶ F` from the smash product with a constant pointed
  simplicial set as a map `E ⟶ Map_*(K, F)`, objectwise TauCeti's adjunction.
* `MotSpaceFtOn.loopsP1Adjoint σ : E ⟶ Ω^{2,1} Z` for `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ Z`, and
  `MotSpaceFtOn.suspensionLift σ : R E ⟶ Ω^{2,1} R E'`, an extension of the adjoint of
  `(S¹ ∧ E) ∧ 𝔾ₘ ⟶ E' ⟶ R E'` over `E ⟶ R E` (`MotSpaceFtOn.toFibrantReplacement_suspensionLift`).

The extension is a choice (`Exists.choose`). Two extensions are homotopic, since `E ⟶ R E` is a
`J`-cofibration and the target is fibrant, so the map on homotopy groups does not depend on the
choice (`MotivicLiftUnique.lean`). The homotopy groups of the values of `Ω^{2,1}` are in
`MotivicLoopsPi.lean`, the suspension map on the homotopy groups in `MotivicSuspensionMap.lean`,
and the structure maps `(S¹ ∧ S^{2n,n}) ∧ 𝔾ₘ ⟶ S^{2n+2,n+1}` of the spheres in
`MotivicStable.lean`. The circle `S¹` is `PtSSet.circle`
(`Δ[1]/∂Δ[1]` in every universe), not the universe lift of TauCeti's circle that `MotSphere` uses.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### The fibrant replacement of a pointed space -/

/-- A simplicial presheaf with a base point, as a pointed space. -/
def SPsh.BasePoint.toPointed {Y : SPsh S} (y : Y.BasePoint) : MotSpaceFtOn S where
  obj V := Under.mk (SSet.const (y.pt V) : Δ[0] ⟶ Y.obj V)
  map {V W} f :=
    Under.homMk (Y.map f) ((SSet.const_comp _ _).trans (congrArg SSet.const (y.map_pt f)))
  map_id V := by ext : 1; exact Y.map_id V
  map_comp f g := by ext : 1; exact Y.map_comp f g

lemma SPsh.BasePoint.forget_toPointed {Y : SPsh S} (y : Y.BasePoint) :
    (MotSpaceFtOn.forget S).obj y.toPointed = Y := rfl

namespace MotSpaceFtOn

open SPsh PtSSet

/-- The motivic fibrant replacement of a pointed space: the fibrant replacement of the underlying
presheaf, pointed by the image of the base point. -/
def fibrantReplacement (X : MotSpaceFtOn S) : MotSpaceFtOn S :=
  (X.basePoint.map ((SPsh.toFibrantReplacement S).app ((forget S).obj X))).toPointed

/-- The fibrant replacement of a pointed space is motivically fibrant. -/
theorem isMotivicFibrant_fibrantReplacement (X : MotSpaceFtOn S) :
    IsMotivicFibrant ((forget S).obj X.fibrantReplacement) :=
  SPsh.isMotivicFibrant_fibrantReplacement ((forget S).obj X)

/-- The map `X ⟶ R X` to the fibrant replacement, a map of pointed spaces. -/
def toFibrantReplacement (X : MotSpaceFtOn S) : X ⟶ X.fibrantReplacement where
  app V := Under.homMk (((SPsh.toFibrantReplacement S).app ((forget S).obj X)).app V)
    ((congrArg (· ≫ _) (PointedSSet.hom_eq_const _)).trans (SSet.const_comp _ _))
  naturality V W f := by
    ext : 1
    exact ((SPsh.toFibrantReplacement S).app ((forget S).obj X)).naturality f

/-- A map of pointed spaces from `X` to a motivically fibrant space extends to the fibrant
replacement of `X`. -/
theorem exists_fibrantReplacement_lift (X W : MotSpaceFtOn S)
    (hW : IsMotivicFibrant ((forget S).obj W)) (τ : X ⟶ W) :
    ∃ l : X.fibrantReplacement ⟶ W, X.toFibrantReplacement ≫ l = τ := by
  have sq : CommSq ((forget S).map τ) ((SPsh.toFibrantReplacement S).app ((forget S).obj X))
      (terminal.from ((forget S).obj W)) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have := SPsh.toFibrantReplacement_mem ((forget S).obj X) _ hW
  have hfac : ∀ V, ((SPsh.toFibrantReplacement S).app ((forget S).obj X)).app V ≫ sq.lift.app V =
      (τ.app V).right := fun V ↦ congrArg (fun t ↦ t.app V) sq.fac_left
  refine ⟨{ app V := Under.homMk (sq.lift.app V) ?_, naturality V W f := ?_ }, ?_⟩
  · refine (SSet.const_comp _ _).trans ?_
    refine (congrArg SSet.const ?_).trans (PointedSSet.hom_eq_const (W.obj V)).symm
    exact (congrFun (congrArg (fun g : (X.obj V).right ⟶ (W.obj V).right ↦
      (g.app (op ⦋0⦌) : _ → _)) (hfac V)) _).trans (PointedSSet.app_point (τ.app V) _)
  · ext : 1
    exact sq.lift.naturality f
  · ext V : 3
    exact hfac V

/-- An extension of a map to a motivically fibrant space over the fibrant replacement (a choice;
two of them agree on homotopy groups, `piGrpMap_eq_of_toFibrantReplacement_comp_eq` in
`MotivicLiftUnique.lean`). -/
def fibrantReplacementLift (X W : MotSpaceFtOn S) (hW : IsMotivicFibrant ((forget S).obj W))
    (τ : X ⟶ W) : X.fibrantReplacement ⟶ W :=
  (exists_fibrantReplacement_lift X W hW τ).choose

@[reassoc]
lemma toFibrantReplacement_lift (X W : MotSpaceFtOn S)
    (hW : IsMotivicFibrant ((forget S).obj W)) (τ : X ⟶ W) :
    X.toFibrantReplacement ≫ fibrantReplacementLift X W hW τ = τ :=
  (exists_fibrantReplacement_lift X W hW τ).choose_spec

/-! ### The tautological section of `𝔾ₘ` -/

variable (S) in
/-- `𝔾ₘ`, pointed at `1`, on the smooth schemes of finite type. -/
def gm : MotSpaceFtOn S := (MotSpaceOn.restrictFt S).obj (gmSpace S)

/-- The first projection `𝔾ₘ × V ⟶ 𝔾ₘ`: the tautological section of `𝔾ₘ` over `𝔾ₘ × V`. -/
def gmTautVertex (V : SmFtSite S) : ((gm S).obj (op V.gmProdObj)).right _⦋0⦌ :=
  (MorphismProperty.Over.homMk (pullback.fst (gmScheme S).hom V.str) pullback.condition :
    (SmFtSite.toSm S).obj V.gmProdObj ⟶ gmSm S)

variable (S) in
/-- The tautological section of `𝔾ₘ` over `𝔾ₘ × V`, as a map from the unit (the constant
`0`-sphere) to `𝔾ₘ(𝔾ₘ × -)`. -/
def gmTaut : 𝟙_ (MotSpaceFtOn S) ⟶ (gmShift S).obj (gm S) where
  app V := ofVertex (gmTautVertex V.unop)
  naturality V W f := by
    refine (Category.id_comp _).trans ((ofVertex_comp _ _).trans (congrArg ofVertex ?_)).symm
    exact MorphismProperty.Over.Hom.ext
      (gmMap_fst W.unop.str V.unop.str f.unop.hom.left (MorphismProperty.Over.w f.unop.hom))

/-- The tautological section restricts to the base point `1` along the unit section. -/
lemma gmTaut_gmRestrict : gmTaut S ≫ gmRestrict (gm S) = 0 := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  refine (ofVertex_comp _ _).trans ((congrArg ofVertex ?_).trans (ofVertex_point _))
  exact MorphismProperty.Over.Hom.ext (gmSec_fst V.unop.str)

/-! ### The adjoint of a map `A ∧ 𝔾ₘ ⟶ Z` -/

/-- Restriction along the projection `𝔾ₘ × V ⟶ V`. -/
def gmPull (A : MotSpaceFtOn S) : A ⟶ (gmShift S).obj A :=
  Functor.whiskerRight (NatTrans.op (SmFtSite.gmProj S)) A

/-- The adjoint of a map `σ : A ∧ 𝔾ₘ ⟶ Z`: over `V`, `a ↦ σ(pr^* a ∧ t)` in `Z(𝔾ₘ × V)`, with
`t` the tautological section. -/
def gmAdjoint {A Z : MotSpaceFtOn S} (σ : A ⊗ gm S ⟶ Z) : A ⟶ (gmShift S).obj Z :=
  gmPull A ≫ (ρ_ _).inv ≫ ((gmShift S).obj A ◁ gmTaut S) ≫ (gmShift S).map σ

lemma gmAdjoint_app {A Z : MotSpaceFtOn S} (σ : A ⊗ gm S ⟶ Z) (V : (SmFtSite S)ᵒᵖ) :
    (gmAdjoint σ).app V = A.map ((SmFtSite.gmProj S).app V.unop).op ≫ (ρ_ _).inv ≫
      (A.obj (op V.unop.gmProdObj) ◁ ofVertex (gmTautVertex V.unop)) ≫
        σ.app (op V.unop.gmProdObj) := rfl

/-- The adjoint of `σ : A ∧ 𝔾ₘ ⟶ Z` restricts to the base point along the unit section. -/
lemma gmAdjoint_gmRestrict {A Z : MotSpaceFtOn S} (σ : A ⊗ gm S ⟶ Z) :
    gmAdjoint σ ≫ gmRestrict Z = 0 := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  have h1 : σ.app (op V.unop.gmProdObj) ≫ Z.map ((SmFtSite.gmUnit S).app V.unop).op =
      (A.map ((SmFtSite.gmUnit S).app V.unop).op ⊗ₘ
        (gm S).map ((SmFtSite.gmUnit S).app V.unop).op) ≫ σ.app V :=
    (σ.naturality ((SmFtSite.gmUnit S).app V.unop).op).symm
  have h2 : (gmTaut S).app V ≫ (gm S).map ((SmFtSite.gmUnit S).app V.unop).op = 0 :=
    congrArg (fun t ↦ t.app V) (gmTaut_gmRestrict (S := S))
  have h3 : (A.obj (op V.unop.gmProdObj) ◁ (gmTaut S).app V) ≫
      (A.map ((SmFtSite.gmUnit S).app V.unop).op ⊗ₘ
        (gm S).map ((SmFtSite.gmUnit S).app V.unop).op) = 0 := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, h2, tensorHom_zero]
  change ((gmPull A).app V ≫ (ρ_ _).inv ≫ (A.obj (op V.unop.gmProdObj) ◁ (gmTaut S).app V) ≫
    σ.app (op V.unop.gmProdObj)) ≫ Z.map ((SmFtSite.gmUnit S).app V.unop).op = 0
  simp only [Category.assoc]
  refine (congrArg (fun m ↦ (gmPull A).app V ≫ (ρ_ _).inv ≫
    (A.obj (op V.unop.gmProdObj) ◁ (gmTaut S).app V) ≫ m) h1).trans ?_
  refine (congrArg (fun m ↦ (gmPull A).app V ≫ (ρ_ _).inv ≫ m)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ.app V) h3).trans zero_comp))).trans ?_
  exact (congrArg (fun m ↦ (gmPull A).app V ≫ m) comp_zero).trans comp_zero

/-! ### The map to `Ω^{2,1}` and its extension to the fibrant replacement -/

/-- The adjoint of a map `K ∧ E ⟶ F` from the smash product with a constant pointed simplicial
set: `E ⟶ Map_*(K, F)`, objectwise by TauCeti's adjunction. -/
def curryConst (K : PointedSSet.{u}) {E F : MotSpaceFtOn S}
    (φ : (Functor.const _).obj K ⊗ E ⟶ F) : E ⟶ (mapsFrom K).obj F where
  app V := MonoidalClosed.curry (φ.app V)
  naturality _ W f :=
    (MonoidalClosed.curry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.curry
        ((congrArg (· ≫ φ.app W) (id_tensorHom K (E.map f)).symm).trans (φ.naturality f))).trans
        (MonoidalClosed.curry_natural_right _ _))

variable (S) in
/-- The simplicial circle, as a constant pointed space. -/
def circle : MotSpaceFtOn S := (Functor.const _).obj PtSSet.circle

/-- The adjoint `E ⟶ Ω^{2,1} Z` of a map `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ Z`. -/
def loopsP1Adjoint {E Z : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ Z) : E ⟶ loopsP1 Z :=
  curryConst _ (gmHomotopyFiberLift (gmAdjoint σ) (gmAdjoint_gmRestrict σ))

/-- The map `R E ⟶ Ω^{2,1} R E'` of a map `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ E'`: an extension of the adjoint of
`σ` followed by `E' ⟶ R E'` to the fibrant replacement of `E`. -/
def suspensionLift {E E' : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ E') :
    E.fibrantReplacement ⟶ loopsP1 E'.fibrantReplacement :=
  fibrantReplacementLift E _
    (isMotivicFibrant_loopsP1 _ (isMotivicFibrant_fibrantReplacement E'))
    (loopsP1Adjoint (σ ≫ E'.toFibrantReplacement))

lemma toFibrantReplacement_suspensionLift {E E' : MotSpaceFtOn S}
    (σ : (circle S ⊗ E) ⊗ gm S ⟶ E') :
    E.toFibrantReplacement ≫ suspensionLift σ = loopsP1Adjoint (σ ≫ E'.toFibrantReplacement) :=
  toFibrantReplacement_lift _ _ _ _

end MotSpaceFtOn
end AtlasOfSpheres
