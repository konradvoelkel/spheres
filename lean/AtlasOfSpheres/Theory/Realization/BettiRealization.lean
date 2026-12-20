import AtlasOfSpheres.Theory.Realization.BettiPoints
import AtlasOfSpheres.Theory.Motivic.MotivicFibrant
import AtlasOfSpheres.Theory.Presheaf.SPshCotensor
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import AtlasOfSpheres.ForMathlib.CategoryTheory.Limits.PresheafProdComparison

/-!
# The Betti realization of simplicial presheaves on `Sm/ℝ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The second step (R2) of the Betti realization `SH(ℝ) ⥤ SH(C₂)` (decision 38 (a) of the plan of
the Lean track). A simplicial presheaf on the smooth real schemes of finite type is a presheaf of
sets on `Sm/ℝ × Δ`; its realization is the left Kan extension, along the Yoneda embedding, of
`(U, [n]) ↦ Δ[n] ⊗ A U`, where `A U = Fix(Sing U(ℂ))` is the generator of `BettiPoints.lean`. The
Kan extension is taken on the small model of the site (`SmFtSite.Sk`), so that the colimits are
small; the equivalence with presheaves on the site itself is `bettiPresheafEquiv`.

## Main definitions

* `SPshFrame.tensorWith X`: `K ↦ K ⊗ X` for a simplicial presheaf `X` on a small category; it
  preserves colimits, and its right adjoint is `SPshFrame.simplicialMaps X`, the simplicial set of
  maps `Map(X, Y)` with `n`-simplices `Δ[n] ⊗ X ⟶ Y` (`SPshFrame.simplicialMapsAdjunction`).
* `bettiRe : SPsh (Spec ℝ) ⥤ C2Orbitᵒᵖ ⥤ SSet`: the Betti realization of simplicial presheaves.
* `bettiSing`: its right adjoint, `Y ↦ (U ↦ Map(A U, Y))` up to the small model
  (`bettiSingEvalIso`); `bettiAdjunction : bettiRe ⊣ bettiSing`.
* `bettiReRepIso U : Re(F_U K) ≅ K ⊗ A U`, naturally in the simplicial set `K`, where
  `F_U K = K ⊗ y U` is mathlib's left adjoint of evaluation at `U`.
* `bettiExt`: the elementary presheaves `y W ⊠ K` on `Sk × Δ`, and `bettiExtIso`:
  `Re(y W ⊠ K) ≅ K ⊗ A W`, naturally in `W` and `K` (R3).
* `bettiReProdIso X Y : Re(X × Y) ≅ Re X × Re Y` and `bettiReTerminalIso : Re(*) ≅ *` (R3).

## Main statements

* `bettiRe` preserves colimits (a left adjoint).
* **`bettiRe` preserves binary products** (`isIso_bettiRe_prodComparison`) **and the terminal
  object**. The proof: on presheaves of sets on `Sk × Δ` it suffices to test the product
  comparison on representables (`Presheaf.isIso_prodComparison_of_uliftYoneda`,
  `ForMathlib/CategoryTheory/Limits/PresheafProdComparison.lean`); a product of representables is
  elementary, `y(U, [n]) × y(V, [m]) ≅ y(U × V) ⊠ (Δ[n] × Δ[m])`; and on elementary presheaves the
  comparison is that of the generator, `A(U × V) ≅ A U × A V` (`BettiPoints.lean`: the complex
  points of `U ×_ℝ V` are `U(ℂ) × V(ℂ)`).

## Not yet here

Pointed spaces and the smash product (the rest of R3: `Re(X ∧ Y) ≅ Re X ∧ Re Y`,
`Re(S¹ ∧ X) ≅ S¹ ∧ Re X`), `𝔾ₘ ↦ S^σ` (R4), spectra (R5), the descent to `SH` (R6, a hard theorem:
Jardine's local Whitehead theorem), in the order of the design note of lane K.

## Generality

`tensorWith` and `simplicialMaps` are for simplicial presheaves on any small category. The
realization is for `Spec ℝ` and the `C₂`-spaces of `C2Spectrum.lean` (universe `0`).

## References

* D. Dugger, *Universal homotopy theories*, Adv. Math. 164 (2001), §2 (realizations as left Kan
  extensions along the Yoneda embedding; not checked against a locator here).
* S. Mac Lane, I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, I.5 (the Yoneda
  extension and its right adjoint, as in mathlib).
-/

universe v v' u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory

noncomputable section

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type u} [Category.{u} C]

/-- The tensor with a fixed simplicial presheaf, as a functor of the simplicial set:
`K ↦ K ⊗ X`, objectwise `(K ⊗ X)(U) = K ⊗ X(U)`. -/
abbrev tensorWith (X : Cᵒᵖ ⥤ SSet.{u}) : SSet.{u} ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  (tensorBifunctor C).flip.obj X

/-- At an object `U`, the tensor with `X` is the tensor of simplicial sets with `X(U)`. -/
def tensorWithEvalIso (X : Cᵒᵖ ⥤ SSet.{u}) (U : Cᵒᵖ) :
    tensorWith X ⋙ (evaluation _ _).obj U ≅ tensorRight (X.obj U) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- The tensor with a fixed simplicial presheaf preserves colimits (objectwise, the tensor of
simplicial sets has a right adjoint). -/
instance (X : Cᵒᵖ ⥤ SSet.{u}) : PreservesColimitsOfSize.{v, v'} (tensorWith X) := by
  refine preservesColimits_of_evaluation _ (fun U ↦ ?_)
  have : PreservesColimitsOfSize.{v, v'} (tensorRight (X.obj U)) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (X.obj U))
  exact preservesColimits_of_natIso (tensorWithEvalIso X U).symm

/-- The simplicial set of maps `Map(X, Y)`: its `n`-simplices are the maps `Δ[n] ⊗ X ⟶ Y`. -/
def simplicialMaps (X : Cᵒᵖ ⥤ SSet.{u}) : (Cᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{u} (SSet.stdSimplex ⋙ tensorWith X)

/-- **Maps `K ⊗ X ⟶ Y` are maps `K ⟶ Map(X, Y)`.** The tensor with `X` is the left Kan extension
of `[n] ↦ Δ[n] ⊗ X` along the Yoneda embedding, because it preserves colimits. -/
def simplicialMapsAdjunction (X : Cᵒᵖ ⥤ SSet.{u}) : tensorWith X ⊣ simplicialMaps X :=
  have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits
    (Iso.refl (uliftYoneda.{u} ⋙ tensorWith X))
  @Presheaf.restrictedULiftYonedaAdjunction _ _ _ _ (tensorWith X) _ _
    (Iso.refl (uliftYoneda.{u} ⋙ tensorWith X)).inv this

end SPshFrame

open SPshFrame

/-- The index category of the realization: the small model of `Sm/ℝ` times the simplex
category. -/
abbrev BettiIndex : Type := SmFtSite.Sk (Spec (.of ℝ)) × SimplexCategory

/-- The generator on the index category: `(U, [n]) ↦ Δ[n] ⊗ A U`. -/
def bettiGenSm : BettiIndex ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  (SmFtSite.sk _ ⋙ bettiGen).prod SSet.stdSimplex ⋙
    Functor.uncurry.obj (tensorBifunctor C2Orbit).flip

/-- Simplicial presheaves on `Sm/ℝ` are presheaves of sets on the index category. -/
def bettiPresheafEquiv : SPsh (Spec (.of ℝ)) ≌ BettiIndexᵒᵖ ⥤ Type :=
  (equivSmallModel.{0} (SmFtSite (Spec (.of ℝ)))).op.congrLeft.trans
    (Functor.currying.trans (prodOpEquiv _ _).symm.congrLeft)

/-- **The Betti realization of simplicial presheaves on `Sm/ℝ`**: the left Kan extension of the
generator along the Yoneda embedding of the index category. -/
def bettiRe : SPsh (Spec (.of ℝ)) ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  bettiPresheafEquiv.functor ⋙ uliftYoneda.{0}.leftKanExtension bettiGenSm

/-- The right adjoint of the Betti realization: `Y ↦ (U ↦ Map(A U, Y))`. -/
def bettiSing : (C2Orbitᵒᵖ ⥤ SSet.{0}) ⥤ SPsh (Spec (.of ℝ)) :=
  Presheaf.restrictedULiftYoneda.{0} bettiGenSm ⋙ bettiPresheafEquiv.inverse

/-- **The Betti realization is left adjoint to `bettiSing`.** -/
def bettiAdjunction : bettiRe ⊣ bettiSing :=
  bettiPresheafEquiv.toAdjunction.comp
    (Presheaf.restrictedULiftYonedaAdjunction.{0}
      (uliftYoneda.{0}.leftKanExtensionUnit bettiGenSm))

/-- The Betti realization preserves colimits. -/
instance : PreservesColimitsOfSize.{0, 0} bettiRe :=
  bettiAdjunction.leftAdjoint_preservesColimits

/-- The generator at a fixed scheme `U`, as a functor of `[n]`: `[n] ↦ Δ[n] ⊗ A U'`, where `U'` is
the representative of `U` in the small model. -/
def bettiGenAt (U : SmFtSite (Spec (.of ℝ))) : SimplexCategory ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  Prod.sectR ((equivSmallModel.{0} _).functor.obj U) _ ⋙ bettiGenSm

/-- The generator at `U` is `[n] ↦ Δ[n] ⊗ A U`. -/
def bettiGenAtIso (U : SmFtSite (Spec (.of ℝ))) :
    bettiGenAt U ≅ SSet.stdSimplex ⋙ tensorWith (bettiGen.obj U) :=
  NatIso.ofComponents
    (fun n ↦ ((tensorBifunctor C2Orbit).obj (SSet.stdSimplex.obj n)).mapIso
      (bettiGen.mapIso ((equivSmallModel.{0} _).unitIso.app U).symm))
    (fun f ↦ by
      ext O : 2
      dsimp [bettiGenAt, bettiGenSm, tensorBifunctor]
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact (whisker_exchange _ _).symm)

/-- **The right adjoint of the realization at `U` is `Map(A U, -)`.** -/
def bettiSingEvalIso (U : SmFtSite (Spec (.of ℝ))) :
    bettiSing ⋙ (evaluation _ _).obj (op U) ≅ simplicialMaps (bettiGen.obj U) :=
  (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl) :
      bettiSing ⋙ (evaluation _ _).obj (op U) ≅
        Presheaf.restrictedULiftYoneda.{0} (bettiGenAt U)) ≪≫
    Functor.isoWhiskerLeft uliftYoneda.{0}
      ((Functor.whiskeringLeft _ _ _).mapIso (NatIso.op (bettiGenAtIso U).symm))

/-- **The realization of a representable: `Re(F_U K) ≅ K ⊗ A U`**, naturally in the simplicial set
`K`, where `F_U K = K ⊗ y U` is the left adjoint of evaluation at `U`. Both sides are left adjoints,
of `Y ↦ (bettiSing Y)(U)` and of `Map(A U, -)`, which agree (`bettiSingEvalIso`). -/
def bettiReRepIso (U : SmFtSite (Spec (.of ℝ))) :
    evaluationLeftAdjoint SSet.{0} (op U) ⋙ bettiRe ≅ tensorWith (bettiGen.obj U) :=
  ((evaluationAdjunctionRight SSet.{0} (op U)).comp bettiAdjunction).leftAdjointUniq
    ((simplicialMapsAdjunction (bettiGen.obj U)).ofNatIsoRight (bettiSingEvalIso U).symm)

/-! ### Products and the point (R3) -/

/-- The equivalence of the site with its small model. -/
abbrev bettiSkEquiv : SmFtSite (Spec (.of ℝ)) ≌ SmFtSite.Sk (Spec (.of ℝ)) :=
  equivSmallModel.{0} (SmFtSite (Spec (.of ℝ)))

/-- The realization as the left Kan extension on presheaves of sets on `Sk × Δ`. -/
abbrev bettiLan : (BettiIndexᵒᵖ ⥤ Type) ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  uliftYoneda.{0}.leftKanExtension bettiGenSm

/-- **The elementary presheaf `y W ⊠ K`** on `Sk × Δ`, for an object `W` of the site and a
simplicial set `K`: at `(V, [n])` the pairs of a map `sk V ⟶ W` and an `n`-simplex of `K`. -/
def bettiExt : SmFtSite (Spec (.of ℝ)) ⥤ SSet.{0} ⥤ BettiIndexᵒᵖ ⥤ Type :=
  yoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj ((CategoryTheory.Prod.fst _ _).op ⋙ (SmFtSite.sk _).op) ⋙
    curriedTensor _ ⋙
      (Functor.whiskeringLeft _ _ _).obj
        ((Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd _ _).op)

/-- `K ↦ y W ⊠ K` preserves colimits (objectwise a product with a fixed set). -/
instance (W : SmFtSite (Spec (.of ℝ))) : PreservesColimitsOfSize.{0, 0} (bettiExt.obj W) :=
  inferInstanceAs (PreservesColimitsOfSize (_ ⋙ tensorLeft _))

/-- The generator on the site, `K ↦ K ⊗ A W`. -/
abbrev bettiTensor : SmFtSite (Spec (.of ℝ)) ⥤ SSet.{0} ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  bettiGen ⋙ (tensorBifunctor C2Orbit).flip

/-- The equivalence `(sk V ⟶ W) × Δ[k]ₙ ≃ ((V, [n]) ⟶ (F W, [k]))`, where `F` is the equivalence
of the site with its small model. -/
def bettiExtYonedaEquiv (W : SmFtSite (Spec (.of ℝ))) (k : SimplexCategory)
    (V : SmFtSite.Sk (Spec (.of ℝ))) (n : SimplexCategory) :
    (((bettiExt.obj W).obj (SSet.stdSimplex.obj k)).obj (op (V, n))) ≃
      ((uliftYoneda.{0}.obj ((bettiSkEquiv.functor.obj W, k) : BettiIndex)).obj (op (V, n))) where
  toFun p := ⟨(bettiSkEquiv.symm.toAdjunction.homEquiv _ _ p.1, p.2.down)⟩
  invFun q := ((bettiSkEquiv.symm.toAdjunction.homEquiv _ _).symm q.down.1, ⟨q.down.2⟩)
  left_inv p := by
    obtain ⟨a, ⟨b⟩⟩ := p
    exact Prod.ext (Equiv.symm_apply_apply _ a) rfl
  right_inv q := by
    obtain ⟨⟨a, b⟩⟩ := q
    exact ULift.ext (Prod.ext (Equiv.apply_symm_apply _ a) rfl)

/-- **The elementary presheaf on a simplex is representable**: `y W ⊠ Δ[k] ≅ y (W, [k])`, through
the small model, naturally in `W` and `[k]`. -/
def bettiExtYoneda : Functor.uncurry.obj (bettiExt ⋙ (Functor.whiskeringLeft _ _ _).obj
      SSet.stdSimplex) ≅ bettiSkEquiv.functor.prod (𝟭 _) ⋙ uliftYoneda.{0} :=
  NatIso.ofComponents (fun j ↦ NatIso.ofComponents (fun i ↦
    (bettiExtYonedaEquiv j.1 j.2 i.unop.1 i.unop.2).toIso) (fun {i i'} f ↦ by
      ext ⟨a, ⟨b⟩⟩
      refine ULift.ext (Prod.ext ?_ rfl)
      exact (bettiSkEquiv.symm.toAdjunction.homEquiv_naturality_left _ _).trans rfl))
    (fun {j j'} f ↦ by
      ext i ⟨a, ⟨b⟩⟩
      refine ULift.ext (Prod.ext ?_ rfl)
      exact (bettiSkEquiv.symm.toAdjunction.homEquiv_naturality_right _ _).trans rfl)


/-- The generator through the small model is the generator: `Δ[k] ⊗ A(sk (F W)) ≅ Δ[k] ⊗ A W`. -/
def bettiGenSmIso : bettiSkEquiv.functor.prod (𝟭 _) ⋙ bettiGenSm ≅
    Functor.uncurry.obj (bettiTensor ⋙ (Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex) :=
  Functor.isoWhiskerRight (NatIso.prod (Functor.isoWhiskerRight bettiSkEquiv.unitIso.symm bettiGen)
    (Iso.refl SSet.stdSimplex)) (Functor.uncurry.obj (tensorBifunctor C2Orbit).flip)

/-- **The realization of the elementary presheaves on simplices**:
`Re(y W ⊠ Δ[k]) ≅ Δ[k] ⊗ A W`, naturally in `W` and `[k]`. -/
def bettiExtSimplexIso : Functor.uncurry.obj (bettiExt ⋙ (Functor.whiskeringLeft _ _ _).obj
      SSet.stdSimplex) ⋙ bettiLan ≅
    Functor.uncurry.obj (bettiTensor ⋙ (Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex) :=
  Functor.isoWhiskerRight bettiExtYoneda bettiLan ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (asIso (uliftYoneda.{0}.leftKanExtensionUnit bettiGenSm)).symm ≪≫
    bettiGenSmIso

/-- `bettiExtSimplexIso` at a fixed object `W`, as a natural isomorphism of functors of `[k]`. -/
def bettiExtSimplexIsoAt (W : SmFtSite (Spec (.of ℝ))) :
    SSet.stdSimplex ⋙ bettiExt.obj W ⋙ bettiLan ≅ SSet.stdSimplex ⋙ bettiTensor.obj W :=
  NatIso.ofComponents (fun k ↦ bettiExtSimplexIso.app (W, k)) (fun {k k'} g ↦ by
    simpa using bettiExtSimplexIso.hom.naturality ((𝟙 W, g) : (W, k) ⟶ (W, k')))

/-- `bettiExtSimplexIsoAt` is natural in `W`. -/
lemma bettiExtSimplexIsoAt_naturality {W W' : SmFtSite (Spec (.of ℝ))} (h : W ⟶ W')
    (k : SimplexCategory) :
    bettiLan.map ((bettiExt.map h).app (SSet.stdSimplex.obj k)) ≫
        (bettiExtSimplexIsoAt W').hom.app k =
      (bettiExtSimplexIsoAt W).hom.app k ≫ (bettiTensor.map h).app (SSet.stdSimplex.obj k) := by
  simpa [bettiExtSimplexIsoAt] using bettiExtSimplexIso.hom.naturality ((h, 𝟙 k) : (W, k) ⟶ (W', k))

/-- `K ↦ Re(y W ⊠ K)` preserves colimits. -/
instance (W : SmFtSite (Spec (.of ℝ))) :
    PreservesColimitsOfSize.{0, 0} (bettiExt.obj W ⋙ bettiLan) :=
  inferInstance

/-- `K ↦ K ⊗ A W` preserves colimits. -/
instance (W : SmFtSite (Spec (.of ℝ))) : PreservesColimitsOfSize.{0, 0} (bettiTensor.obj W) :=
  inferInstanceAs (PreservesColimitsOfSize (tensorWith (bettiGen.obj W)))

/-- `K ↦ Re(y W ⊠ K)` is the left Kan extension of its restriction to the simplices. -/
instance (W : SmFtSite (Spec (.of ℝ))) :
    (bettiExt.obj W ⋙ bettiLan).IsLeftKanExtension
      (𝟙 (SSet.stdSimplex ⋙ bettiExt.obj W ⋙ bettiLan)) :=
  Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits
    (Iso.refl (uliftYoneda.{0} ⋙ bettiExt.obj W ⋙ bettiLan))

/-- The comparison `Re(y W ⊠ K) ⟶ K ⊗ A W` given by the universal property of the left Kan
extension along `Δ ⥤ SSet`. -/
def bettiExtHomAt (W : SmFtSite (Spec (.of ℝ))) : bettiExt.obj W ⋙ bettiLan ⟶ bettiTensor.obj W :=
  (bettiExt.obj W ⋙ bettiLan).descOfIsLeftKanExtension (𝟙 _) _ (bettiExtSimplexIsoAt W).hom

/-- On a simplex, `bettiExtHomAt` is `bettiExtSimplexIsoAt`. -/
lemma bettiExtHomAt_app_simplex (W : SmFtSite (Spec (.of ℝ))) (k : SimplexCategory) :
    (bettiExtHomAt W).app (SSet.stdSimplex.obj k) = (bettiExtSimplexIsoAt W).hom.app k := by
  have h := (bettiExt.obj W ⋙ bettiLan).descOfIsLeftKanExtension_fac (𝟙 _) _
    (bettiExtSimplexIsoAt W).hom
  simpa [bettiExtHomAt] using congrArg (fun φ ↦ φ.app k) h

/-- `bettiExtHomAt` is an isomorphism: both sides preserve colimits and it is one on simplices. -/
instance (W : SmFtSite (Spec (.of ℝ))) : IsIso (bettiExtHomAt W) :=
  Presheaf.isIso_of_isIso_app_uliftYoneda (C := SimplexCategory) _ fun k ↦ by
    change IsIso ((bettiExtHomAt W).app (SSet.stdSimplex.obj k))
    rw [bettiExtHomAt_app_simplex]
    infer_instance

/-- `bettiExtHomAt` is natural in `W`. -/
lemma bettiExtHomAt_naturality {W W' : SmFtSite (Spec (.of ℝ))} (h : W ⟶ W') :
    Functor.whiskerRight (bettiExt.map h) bettiLan ≫ bettiExtHomAt W' =
      bettiExtHomAt W ≫ bettiTensor.map h := by
  refine Functor.hom_ext_of_isLeftKanExtension (L := SSet.stdSimplex) (bettiExt.obj W ⋙ bettiLan)
    (𝟙 _) _ _ (NatTrans.ext (funext fun k ↦ ?_))
  simpa [bettiExtHomAt_app_simplex] using bettiExtSimplexIsoAt_naturality h k

/-- **The realization of the elementary presheaves**: `Re(y W ⊠ K) ≅ K ⊗ A W`, naturally in the
object `W` of the site and the simplicial set `K`. -/
def bettiExtIso : bettiExt ⋙ (Functor.whiskeringRight _ _ _).obj bettiLan ≅ bettiTensor :=
  NatIso.ofComponents (fun W ↦ asIso (bettiExtHomAt W)) bettiExtHomAt_naturality

open CartesianMonoidalCategory in
/-- The comparison `y(U × V) ⊠ (K ⊗ K') ⟶ (y U ⊠ K) ⊗ (y V ⊠ K')`. -/
def bettiExtProdHom (U V : SmFtSite (Spec (.of ℝ))) (K K' : SSet.{0}) :
    (bettiExt.obj (SmFtSite.prodObj U V)).obj (K ⊗ K') ⟶
      (bettiExt.obj U).obj K ⊗ (bettiExt.obj V).obj K' :=
  lift ((bettiExt.map (SmFtSite.prodFst U V)).app _ ≫ (bettiExt.obj U).map (fst K K'))
    ((bettiExt.map (SmFtSite.prodSnd U V)).app _ ≫ (bettiExt.obj V).map (snd K K'))


/-- `y(U × V) ⊠ (K ⊗ K') ≅ (y U ⊠ K) ⊗ (y V ⊠ K')`: a map into `U × V` is a pair of maps. -/
instance (U V : SmFtSite (Spec (.of ℝ))) (K K' : SSet.{0}) :
    IsIso (bettiExtProdHom U V K K') := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro j
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨φ, a, b⟩ ⟨ψ, c, d⟩ h
    have h₁ := congrArg (fun p ↦ p.1.1) h
    have h₂ := congrArg (fun p ↦ p.2.1) h
    have h₃ := congrArg (fun p ↦ p.1.2) h
    have h₄ := congrArg (fun p ↦ p.2.2) h
    exact Prod.ext (BinaryFan.IsLimit.hom_ext (SmFtSite.prodIsLimit U V) h₁ h₂) (Prod.ext h₃ h₄)
  · rintro ⟨⟨φ, a⟩, ⟨ψ, b⟩⟩
    exact ⟨(SmFtSite.prodLift φ ψ, a, b),
      Prod.ext (Prod.ext (SmFtSite.hom_ext (pullback.lift_fst _ _ _)) rfl)
        (Prod.ext (SmFtSite.hom_ext (pullback.lift_snd _ _ _)) rfl)⟩

open CartesianMonoidalCategory in
/-- **The generator preserves products**: `A(U × V) ⟶ A U ⊗ A V` is an isomorphism. -/
instance isIso_bettiGen_lift (U V : SmFtSite (Spec (.of ℝ))) :
    IsIso (lift (bettiGen.map (SmFtSite.prodFst U V)) (bettiGen.map (SmFtSite.prodSnd U V))) := by
  have h := (isLimitMapConeBinaryFanEquiv bettiGen _ _)
    (isLimitOfPreserves bettiGen (SmFtSite.prodIsLimit U V))
  have e : lift (bettiGen.map (SmFtSite.prodFst U V)) (bettiGen.map (SmFtSite.prodSnd U V)) =
      (h.conePointUniqueUpToIso (tensorProductIsBinaryProduct _ _)).hom := by
    refine hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      exact (h.conePointUniqueUpToIso_hom_comp (tensorProductIsBinaryProduct _ _)
        (Discrete.mk WalkingPair.left)).symm
    · rw [lift_snd]
      exact (h.conePointUniqueUpToIso_hom_comp (tensorProductIsBinaryProduct _ _)
        (Discrete.mk WalkingPair.right)).symm
  rw [e]
  infer_instance

open CartesianMonoidalCategory in
/-- The comparison `(K ⊗ K') ⊗ A(U × V) ⟶ (K ⊗ A U) ⊗ (K' ⊗ A V)`. -/
def bettiTensorProdHom (U V : SmFtSite (Spec (.of ℝ))) (K K' : SSet.{0}) :
    (bettiTensor.obj (SmFtSite.prodObj U V)).obj (K ⊗ K') ⟶
      (bettiTensor.obj U).obj K ⊗ (bettiTensor.obj V).obj K' :=
  lift ((bettiTensor.map (SmFtSite.prodFst U V)).app _ ≫ (bettiTensor.obj U).map (fst K K'))
    ((bettiTensor.map (SmFtSite.prodSnd U V)).app _ ≫ (bettiTensor.obj V).map (snd K K'))


open CartesianMonoidalCategory in
/-- `(K ⊗ K') ⊗ A(U × V) ≅ (K ⊗ A U) ⊗ (K' ⊗ A V)`, since `A(U × V) ≅ A U ⊗ A V`. -/
instance (U V : SmFtSite (Spec (.of ℝ))) (K K' : SSet.{0}) :
    IsIso (bettiTensorProdHom U V K K') := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro O
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  have hb := (isIso_iff_bijective _).1 (inferInstance : IsIso
    (((lift (bettiGen.map (SmFtSite.prodFst U V)) (bettiGen.map (SmFtSite.prodSnd U V))).app
      O).app n))
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨⟨x, x'⟩, z⟩ ⟨⟨y, y'⟩, w⟩ h
    have h₁ := congrArg (fun p ↦ p.1.1) h
    have h₂ := congrArg (fun p ↦ p.2.1) h
    have h₃ := congrArg (fun p ↦ p.1.2) h
    have h₄ := congrArg (fun p ↦ p.2.2) h
    exact Prod.ext (Prod.ext h₁ h₂) (hb.1 (Prod.ext h₃ h₄))
  · rintro ⟨⟨x, u⟩, ⟨x', v⟩⟩
    obtain ⟨z, hz⟩ := hb.2 (u, v)
    have h₁ : ((bettiGen.map (SmFtSite.prodFst U V)).app O).app n z = u := congrArg Prod.fst hz
    have h₂ : ((bettiGen.map (SmFtSite.prodSnd U V)).app O).app n z = v := congrArg Prod.snd hz
    refine ⟨((x, x'), z), ?_⟩
    change ((x, ((bettiGen.map (SmFtSite.prodFst U V)).app O).app n z),
      (x', ((bettiGen.map (SmFtSite.prodSnd U V)).app O).app n z)) = ((x, u), (x', v))
    rw [h₁, h₂]

open CartesianMonoidalCategory in
/-- On elementary presheaves, the product comparison of the realization agrees, up to the
isomorphisms `bettiExtProdHom`, `bettiExtHomAt` and `bettiTensorProdHom`, with that of the
generator. -/
lemma bettiLan_prodComparison_ext (U V : SmFtSite (Spec (.of ℝ))) (K K' : SSet.{0}) :
    bettiLan.map (bettiExtProdHom U V K K') ≫
        prodComparison bettiLan ((bettiExt.obj U).obj K) ((bettiExt.obj V).obj K') ≫
          ((bettiExtHomAt U).app K ⊗ₘ (bettiExtHomAt V).app K') =
      (bettiExtHomAt (SmFtSite.prodObj U V)).app (K ⊗ K') ≫ bettiTensorProdHom U V K K' := by
  have hU : bettiLan.map ((bettiExt.map (SmFtSite.prodFst U V)).app (K ⊗ K')) ≫
      (bettiExtHomAt U).app (K ⊗ K') = (bettiExtHomAt (SmFtSite.prodObj U V)).app (K ⊗ K') ≫
        (bettiTensor.map (SmFtSite.prodFst U V)).app (K ⊗ K') :=
    congrArg (fun φ ↦ φ.app (K ⊗ K')) (bettiExtHomAt_naturality (SmFtSite.prodFst U V))
  have hV : bettiLan.map ((bettiExt.map (SmFtSite.prodSnd U V)).app (K ⊗ K')) ≫
      (bettiExtHomAt V).app (K ⊗ K') = (bettiExtHomAt (SmFtSite.prodObj U V)).app (K ⊗ K') ≫
        (bettiTensor.map (SmFtSite.prodSnd U V)).app (K ⊗ K') :=
    congrArg (fun φ ↦ φ.app (K ⊗ K')) (bettiExtHomAt_naturality (SmFtSite.prodSnd U V))
  have nU : bettiLan.map ((bettiExt.obj U).map (fst K K')) ≫ (bettiExtHomAt U).app K =
      (bettiExtHomAt U).app (K ⊗ K') ≫ (bettiTensor.obj U).map (fst K K') :=
    (bettiExtHomAt U).naturality _
  have nV : bettiLan.map ((bettiExt.obj V).map (snd K K')) ≫ (bettiExtHomAt V).app K' =
      (bettiExtHomAt V).app (K ⊗ K') ≫ (bettiTensor.obj V).map (snd K K') :=
    (bettiExtHomAt V).naturality _
  refine hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, tensorHom_fst,
      CartesianMonoidalCategory.prodComparison_fst_assoc, ← Functor.map_comp_assoc,
      bettiExtProdHom, lift_fst, Functor.map_comp, Category.assoc, nU, reassoc_of% hU,
      Category.assoc, bettiTensorProdHom, lift_fst]
    rfl
  · rw [Category.assoc, Category.assoc, tensorHom_snd,
      CartesianMonoidalCategory.prodComparison_snd_assoc, ← Functor.map_comp_assoc,
      bettiExtProdHom, lift_snd, Functor.map_comp, Category.assoc, nV, reassoc_of% hV,
      Category.assoc, bettiTensorProdHom, lift_snd]
    rfl

open CartesianMonoidalCategory in
/-- The realization preserves the product of two elementary presheaves. -/
instance (U V : SmFtSite (Spec (.of ℝ))) (K K' : SSet.{0}) :
    IsIso (CartesianMonoidalCategory.prodComparison bettiLan ((bettiExt.obj U).obj K)
      ((bettiExt.obj V).obj K')) := by
  have : IsIso (bettiLan.map (bettiExtProdHom U V K K') ≫
      prodComparison bettiLan ((bettiExt.obj U).obj K) ((bettiExt.obj V).obj K') ≫
        ((bettiExtHomAt U).app K ⊗ₘ (bettiExtHomAt V).app K')) := by
    rw [bettiLan_prodComparison_ext]
    infer_instance
  have := IsIso.of_isIso_comp_left (bettiLan.map (bettiExtProdHom U V K K'))
    (CartesianMonoidalCategory.prodComparison bettiLan ((bettiExt.obj U).obj K)
      ((bettiExt.obj V).obj K') ≫ ((bettiExtHomAt U).app K ⊗ₘ (bettiExtHomAt V).app K'))
  exact IsIso.of_isIso_comp_right _ ((bettiExtHomAt U).app K ⊗ₘ (bettiExtHomAt V).app K')

/-- A representable presheaf on `Sk × Δ` is elementary: `y (V, [n]) ≅ y (sk V) ⊠ Δ[n]`. -/
def bettiYonedaExtIso (a : BettiIndex) :
    uliftYoneda.{0}.obj a ≅
      (bettiExt.obj ((SmFtSite.sk _).obj a.1)).obj (SSet.stdSimplex.obj a.2) :=
  uliftYoneda.{0}.mapIso (Iso.prod (bettiSkEquiv.counitIso.app a.1).symm (Iso.refl a.2)) ≪≫
    (bettiExtYoneda.app ((SmFtSite.sk _).obj a.1, a.2)).symm

/-- The realization preserves the product of two representable presheaves. -/
instance (a b : BettiIndex) : IsIso (CartesianMonoidalCategory.prodComparison bettiLan
    (uliftYoneda.{0}.obj a) (uliftYoneda.{0}.obj b)) := by
  have h := CartesianMonoidalCategory.prodComparison_natural bettiLan (bettiYonedaExtIso a).hom
    (bettiYonedaExtIso b).hom
  have : IsIso (CartesianMonoidalCategory.prodComparison bettiLan (uliftYoneda.{0}.obj a)
      (uliftYoneda.{0}.obj b) ≫ (bettiLan.map (bettiYonedaExtIso a).hom ⊗ₘ
        bettiLan.map (bettiYonedaExtIso b).hom)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (bettiLan.map (bettiYonedaExtIso a).hom ⊗ₘ
    bettiLan.map (bettiYonedaExtIso b).hom)

/-- In `C₂`-spaces, the product with a fixed object preserves colimits (objectwise, the product
of simplicial sets has a right adjoint). -/
instance (Y : C2Orbitᵒᵖ ⥤ SSet.{0}) : PreservesColimitsOfSize.{0, 0} (tensorLeft Y) := by
  refine preservesColimits_of_evaluation _ (fun O ↦ ?_)
  exact preservesColimits_of_natIso (F := (evaluation _ _).obj O ⋙ tensorLeft (Y.obj O))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-- In `C₂`-spaces, the product with a fixed object preserves colimits, on the right. -/
instance (Y : C2Orbitᵒᵖ ⥤ SSet.{0}) : PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- The realization of presheaves of sets on `Sk × Δ` preserves binary products. -/
instance (X Y : BettiIndexᵒᵖ ⥤ Type) :
    IsIso (CartesianMonoidalCategory.prodComparison bettiLan X Y) :=
  Presheaf.isIso_prodComparison_of_uliftYoneda bettiLan (fun _ _ ↦ inferInstance) X Y

/-- **The Betti realization preserves binary products**: `Re(X × Y) ⟶ Re X × Re Y` is an
isomorphism for all simplicial presheaves `X`, `Y` on `Sm/ℝ`. -/
instance isIso_bettiRe_prodComparison (X Y : SPsh (Spec (.of ℝ))) :
    IsIso (CartesianMonoidalCategory.prodComparison bettiRe X Y) := by
  rw [show bettiRe = bettiPresheafEquiv.functor ⋙ bettiLan from rfl,
    CartesianMonoidalCategory.prodComparison_comp]
  have : IsIso (CartesianMonoidalCategory.prodComparison bettiPresheafEquiv.functor X Y) :=
    CartesianMonoidalCategory.isIso_prodComparison_of_preservesLimit_pair _ _ _
  infer_instance

/-- `Re(X × Y) ≅ Re X × Re Y`. -/
def bettiReProdIso (X Y : SPsh (Spec (.of ℝ))) :
    bettiRe.obj (X ⊗ Y) ≅ bettiRe.obj X ⊗ bettiRe.obj Y :=
  asIso (CartesianMonoidalCategory.prodComparison bettiRe X Y)

/-- A presheaf whose values are all terminal is terminal. -/
def isTerminalOfIsTerminalObj {J C : Type*} [Category J] [Category C] (X : J ⥤ C)
    (h : ∀ j, IsTerminal (X.obj j)) : IsTerminal X :=
  evaluationJointlyReflectsLimits _ fun j ↦ (isLimitMapConeEmptyConeEquiv _ _).symm (h j)

open CartesianMonoidalCategory in
/-- The product of two terminal objects is terminal. -/
def isTerminalTensor {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y : C}
    (hX : IsTerminal X) (hY : IsTerminal Y) : IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun Z ↦ lift (hX.from Z) (hY.from Z))
    (fun _ _ ↦ hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- `A(Spec ℝ)` is a point. -/
def isTerminalBettiGenBase : IsTerminal (bettiGen.obj (ftBase (.of ℝ))) :=
  IsTerminal.isTerminalObj bettiGen _ (SmFtSite.isTerminalFtBase (.of ℝ))

/-- `Δ[0] ⊗ A(Spec ℝ)` is a point. -/
def isTerminalBettiTensorBase :
    IsTerminal
      ((bettiTensor.obj (ftBase (.of ℝ))).obj (SSet.stdSimplex.obj (SimplexCategory.mk 0))) :=
  isTerminalOfIsTerminalObj _ fun O ↦ isTerminalTensor SSet.stdSimplex.isTerminalObj₀
    (IsTerminal.isTerminalObj ((evaluation _ _).obj O) _ isTerminalBettiGenBase)

/-- `y (Spec ℝ) ⊠ Δ[0]` is the terminal presheaf. -/
def isTerminalBettiExtBase :
    IsTerminal ((bettiExt.obj (ftBase (.of ℝ))).obj (SSet.stdSimplex.obj (SimplexCategory.mk 0))) :=
  isTerminalOfIsTerminalObj _ fun j ↦ by
    have h₁ : Unique ((SmFtSite.sk _).obj j.unop.1 ⟶ ftBase (.of ℝ)) :=
      ⟨⟨(SmFtSite.isTerminalFtBase _).from _⟩, fun _ ↦ (SmFtSite.isTerminalFtBase _).hom_ext _ _⟩
    have h₂ : Unique ((SSet.stdSimplex.obj (SimplexCategory.mk 0)).obj (op j.unop.2)) :=
      Types.isTerminalEquivUnique _
        (IsTerminal.isTerminalObj ((evaluation SimplexCategoryᵒᵖ Type).obj (op j.unop.2)) _
          SSet.stdSimplex.isTerminalObj₀)
    exact (Types.isTerminalEquivUnique _).symm
      { default := (h₁.toInhabited.default, h₂.toInhabited.default)
        uniq := fun p ↦ Prod.ext (h₁.uniq p.1) (h₂.uniq p.2) }

/-- **The Betti realization of the point is the point**: `Re(*)` is terminal. -/
def isTerminalBettiRe : IsTerminal (bettiRe.obj (𝟙_ (SPsh (Spec (.of ℝ))))) :=
  isTerminalBettiTensorBase.ofIso (((asIso (bettiExtHomAt (ftBase (.of ℝ)))).app _).symm ≪≫
    bettiLan.mapIso (isTerminalBettiExtBase.uniqueUpToIso (IsTerminal.isTerminalObj
      bettiPresheafEquiv.functor _ CartesianMonoidalCategory.isTerminalTensorUnit)))

/-- **The Betti realization preserves the terminal object.** -/
instance : PreservesLimit (Functor.empty.{0} (SPsh (Spec (.of ℝ)))) bettiRe :=
  preservesLimit_of_preserves_limit_cone CartesianMonoidalCategory.isTerminalTensorUnit
    ((isLimitMapConeEmptyConeEquiv bettiRe _).symm isTerminalBettiRe)

/-- `Re(*) ≅ *`. -/
def bettiReTerminalIso : bettiRe.obj (𝟙_ (SPsh (Spec (.of ℝ)))) ≅ 𝟙_ (C2Orbitᵒᵖ ⥤ SSet.{0}) :=
  isTerminalBettiRe.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

end AtlasOfSpheres
