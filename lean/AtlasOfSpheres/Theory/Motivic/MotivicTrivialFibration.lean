import AtlasOfSpheres.Theory.Motivic.MotivicFibrantCriterion
import AtlasOfSpheres.Theory.Motivic.MotivicLiftUnique
import TauCeti.CategoryTheory.Adhesive.PullbackHom

/-!
# The motivic generating maps lift against objectwise trivial fibrations

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The maps in `motivicJ S` are cofibrations of the projective model structure on simplicial
presheaves: they have the left lifting property against every map `p` that is a trivial fibration
of simplicial sets at every scheme (`SPsh.objectwiseTrivialFibrations`). So has every map with the
left lifting property against the `J`-fibrations, for example `X ⟶ R X`
(`SPsh.rlp_motivicJ_of_objectwise`).

The proof goes through the generating maps: horns by the adjunction of evaluation; for the pushout
products `mapCylι s □ ∂Δ[n]` the cotensor corner map of `p` is again objectwise a trivial
fibration, so only `mapCylι s : A ⟶ Cyl(s)` is needed, where `A` and the target of `s` are
cofibrant: first `s` is lifted on its target, then the cylinder with its two ends. The extensions
along `𝔾ₘ × -` follow by the adjunction, since `p(𝔾ₘ × -)` is again objectwise a trivial fibration.

## Generality

Every base scheme `S`.

## References

* P. S. Hirschhorn, _Model Categories and Their Localizations_, AMS, 2003, 4.2.1 (the generating
  maps of a localization; the citation of `SPshFrame.lean`, not read again for this file).
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace SPsh

open SSet.KanComplex

variable (S) in
/-- The maps of simplicial presheaves that are trivial fibrations at every scheme. -/
def objectwiseTrivialFibrations : MorphismProperty (SPsh S) := fun _ _ p ↦
  ∀ V, (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app V)

variable (S) in
/-- *The projective cofibrations*: the left lifting property against the objectwise trivial
fibrations. -/
abbrev projectiveCofibrations : MorphismProperty (SPsh S) := (objectwiseTrivialFibrations S).llp

/-! ## Maps out of a cylinder and paths -/

/-- A map out of the cylinder `A ⊗ Δ[1]` as a map to the path object. -/
def cylEquiv (A Y : SPsh S) :
    (cyl A ⟶ Y) ≃ (A ⟶ ((cotensor S).obj (op (Δ[1] : SSet.{u}))).obj Y) where
  toFun h :=
    { app V := curry ((β_ (Δ[1] : SSet.{u}) (A.obj V)).hom ≫ h.app V)
      naturality V V' f := by
        refine (curry_natural_left _ _).symm.trans (Eq.trans ?_ (curry_natural_right _ _))
        refine congrArg curry ?_
        refine (BraidedCategory.braiding_naturality_right_assoc Δ[1] (A.map f) _).trans ?_
        exact (congrArg ((β_ (Δ[1] : SSet.{u}) (A.obj V)).hom ≫ ·) (h.naturality f)).trans
          (Category.assoc _ _ _).symm }
  invFun g :=
    { app V := (β_ (A.obj V) (Δ[1] : SSet.{u})).hom ≫ uncurry (g.app V)
      naturality V V' f := by
        have h := congrArg uncurry (g.naturality f)
        have h' := (uncurry_natural_left _ _).symm.trans (h.trans (uncurry_natural_right _ _))
        refine Eq.trans ?_ ((congrArg ((β_ (A.obj V) (Δ[1] : SSet.{u})).hom ≫ ·) h').trans
          (Category.assoc _ _ _).symm)
        exact BraidedCategory.braiding_naturality_left_assoc (A.map f) Δ[1] _ }
  left_inv h := by
    refine NatTrans.ext (funext fun V ↦ ?_)
    refine (congrArg ((β_ (A.obj V) (Δ[1] : SSet.{u})).hom ≫ ·) (uncurry_curry _)).trans ?_
    exact SymmetricCategory.symmetry_assoc _ _ _
  right_inv g := by
    refine NatTrans.ext (funext fun V ↦ ?_)
    refine (congrArg curry (SymmetricCategory.symmetry_assoc _ _ _)).trans (curry_uncurry _)

/-- The ends of a path given by a map out of the cylinder of a simplicial set. -/
lemma curry_braiding_pre {A Y : SSet.{u}} (h : A ⊗ Δ[1] ⟶ Y) (i : Fin 2) (e : A ⟶ A ⊗ Δ[1])
    (he : ∀ n (x : A.obj n) (t : (Δ[0] : SSet.{u}).obj n),
      e.app n x = (x, (stdSimplex.δ i).app n t)) :
    curry ((β_ (Δ[1] : SSet.{u}) A).hom ≫ h) ≫
      (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app Y = (e ≫ h) ≫ toPoints Y := by
  apply uncurry_injective
  rw [uncurry_comp_pre_app, uncurry_natural_left, toPoints, uncurry_curry, uncurry_curry]
  ext n x
  exact congrArg (fun t ↦ h.app n t) (he n x.2 x.1).symm

/-- Restricting a path to its two ends and then to one of them. -/
lemma pre_boundary_pre_ι {T Y : SSet.{u}} (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) (j : Fin 2) :
    (g ≫ (pre (SSet.boundary.{u} 1).ι).app Y) ≫ (pre (SSet.boundary.ι j)).app Y =
      g ≫ (pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app Y := by
  rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, SSet.boundary.ι_ι]

/-- The image under a map of the pair of ends of a path. -/
lemma boundaryOnePair_map_pre {T X Y : SSet.{u}} (a b : T ⟶ X) (p : X ⟶ Y) (j : Fin 2) :
    (boundaryOnePair (a ≫ toPoints X) (b ≫ toPoints X) ≫ (ihom (∂Δ[1] : SSet.{u})).map p) ≫
      (pre (SSet.boundary.ι j)).app Y = (![a, b] j ≫ p) ≫ toPoints Y := by
  rw [Category.assoc, (pre (SSet.boundary.ι j)).naturality p, ← Category.assoc,
    boundaryOnePair_pre]
  fin_cases j <;> simp [toPoints_naturality]

/-- The ends of a path given by a map out of the cylinder. -/
lemma cylEquiv_pre {A Y : SPsh S} (h : cyl A ⟶ Y) (i : Fin 2) (V : (SmFtSite S)ᵒᵖ) :
    (cylEquiv A Y h).app V ≫ (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
      (cylι A i ≫ h).app V ≫ toPoints (Y.obj V) := by
  refine curry_braiding_pre (A := A.obj V) (h.app V) i ((cylι A i).app V) fun n x t ↦ ?_
  refine Prod.ext rfl (congrArg ((stdSimplex.δ i).app n) ?_)
  exact stdSimplex.objEquiv.injective (by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _)

/-- `cylEquiv` is natural in the target. -/
lemma cylEquiv_comp {A Y Z : SPsh S} (h : cyl A ⟶ Y) (p : Y ⟶ Z) :
    cylEquiv A Z (h ≫ p) =
      cylEquiv A Y h ≫ ((cotensor S).obj (op (Δ[1] : SSet.{u}))).map p := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  exact (congrArg curry (Category.assoc _ _ _).symm).trans (curry_natural_right _ _)

/-! ## Corner maps -/

/-- Corner maps of cotensors preserve objectwise trivial fibrations. -/
lemma objectwiseTrivialFibrations_cotensor {K L : SSet.{u}} (i : K ⟶ L) [Mono i] {X Y : SPsh S}
    {p : X ⟶ Y} (hp : objectwiseTrivialFibrations S p) (sq : (cotensor S).PullbackObjObj i p) :
    objectwiseTrivialFibrations S sq.π := fun V ↦
  (cotensorPullbackObjObjApp sq V).rlp_monomorphisms (hp V)

open MonoidalCategory.Arrow in
/-- The pushout product of a projective cofibration with a monomorphism of simplicial sets is a
projective cofibration. -/
lemma projectiveCofibrations_pushoutProduct {A B : SPsh S} {c : A ⟶ B}
    (hc : projectiveCofibrations S c) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    projectiveCofibrations S (c □ (const S).map i).hom := by
  intro X Y p hp
  refine (HasLiftingProperty.iff_of_arrow_iso_left (PushoutProduct.braiding (Arrow.mk c)
    (Arrow.mk ((const S).map i))) p).2 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left (SPshFrame.tensorPushoutObjObjιIso i c) p).2 ?_
  exact ((cotensorAdjunction₂ S).hasLiftingProperty_iff (SPshFrame.tensorPushoutObjObj i c)
    (Functor.PullbackObjObj.ofHasPullback (cotensor S) i p)).2
      (hc _ (objectwiseTrivialFibrations_cotensor i hp _))

/-! ## Cofibrant presheaves -/

/-- *Cofibrant presheaves*: maps out of them lift along objectwise trivial fibrations. -/
def IsCofibrant (A : SPsh S) : Prop :=
  ∀ ⦃X Y : SPsh S⦄ (p : X ⟶ Y), objectwiseTrivialFibrations S p → ∀ b : A ⟶ Y,
    ∃ l : A ⟶ X, l ≫ p = b

/-- The empty presheaf is cofibrant. -/
lemma isCofibrant_initial : IsCofibrant (⊥_ SPsh S) := fun _ _ _ _ _ ↦
  ⟨initial.to _, initial.hom_ext _ _⟩

/-- Representable presheaves are cofibrant. -/
lemma isCofibrant_rep (U : SmFtSite S) : IsCofibrant ((rep S).obj U) := by
  intro X Y p hp b
  let π : (rep S).obj U ⊗ (const S).obj Δ[0] ⟶ (rep S).obj U := CartesianMonoidalCategory.fst _ _
  let y := repEquiv Y U Δ[0] (π ≫ b)
  have := hp (op U) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (show Mono _ from inferInstance)
  have σ : CommSq (Subcomplex.isInitialBot.to (X.obj (op U)))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (p.app (op U)) y :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let l := (repEquiv X U Δ[0]).symm σ.lift
  have hl : l ≫ p = π ≫ b := by
    apply (repEquiv Y U Δ[0]).injective
    have h : repEquiv Y U Δ[0] (l ≫ p) = repEquiv X U Δ[0] l ≫ p.app (op U) := rfl
    rw [h, Equiv.apply_symm_apply, σ.fac_right]
  refine ⟨MapObj.unitEnd (const S) _ ≫ l, ?_⟩
  have hπ : MapObj.unitEnd (const S) ((rep S).obj U) ≫ π = 𝟙 _ := rfl
  rw [Category.assoc, hl, reassoc_of% hπ]

/-- *The inclusion `A ⟶ Cyl(s)` is a projective cofibration* for `s : A ⟶ B` between cofibrant
presheaves. -/
theorem projectiveCofibrations_mapCylι {A B : SPsh S} (s : A ⟶ B) (hA : IsCofibrant A)
    (hB : IsCofibrant B) : projectiveCofibrations S (mapCylι s) := by
  intro X Y p hp
  refine ⟨fun {a b} w ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hB p hp (mapCylInr s ≫ b)
  let h : cyl A ⟶ Y := mapCylInl s ≫ b
  have h₀ : cylι A 0 ≫ h = a ≫ p := (Category.assoc _ _ _).symm.trans w.w.symm
  have h₁ : cylι A 1 ≫ h = (s ≫ β) ≫ p := by
    rw [Category.assoc, hβ, ← Category.assoc, ← Category.assoc, (isPushout_mapCyl s).w]
  let sq := Functor.PullbackObjObj.ofHasPullback (cotensor S) (SSet.boundary.{u} 1).ι p
  let ends : A ⟶ ((cotensor S).obj (op (∂Δ[1] : SSet.{u}))).obj X :=
    { app V := boundaryOnePair (a.app V ≫ toPoints (X.obj V)) ((s ≫ β).app V ≫ toPoints (X.obj V))
      naturality V W f := boundaryOnePair_natural (A.map f) (X.map f) _ _ _ _
        (comp_toPoints_natural _ _ _ _ (a.naturality f))
        (comp_toPoints_natural _ _ _ _ ((s ≫ β).naturality f)) }
  have hends : ends ≫ ((cotensor S).obj (op (∂Δ[1] : SSet.{u}))).map p =
      cylEquiv A Y h ≫ ((cotensor S).map (SSet.boundary.{u} 1).ι.op).app Y := by
    refine NatTrans.ext (funext fun V ↦ boundaryOne_hom_ext fun j ↦ ?_)
    refine (boundaryOnePair_map_pre (a.app V) ((s ≫ β).app V) (p.app V) j).trans (Eq.trans ?_
      ((pre_boundary_pre_ι ((cylEquiv A Y h).app V) j).trans (cylEquiv_pre h j V)).symm)
    fin_cases j
    · exact congrArg (fun t ↦ t.app V ≫ toPoints (Y.obj V)) h₀.symm
    · exact congrArg (fun t ↦ t.app V ≫ toPoints (Y.obj V)) h₁.symm
  obtain ⟨g, hg⟩ := hA sq.π (objectwiseTrivialFibrations_cotensor _ hp sq)
    (sq.isPullback.lift ends (cylEquiv A Y h) hends)
  have hg₁ : g ≫ ((cotensor S).map (SSet.boundary.{u} 1).ι.op).app X = ends := by
    rw [← sq.π_fst, ← Category.assoc, hg, sq.isPullback.lift_fst]
  have hg₂ : g ≫ ((cotensor S).obj (op (Δ[1] : SSet.{u}))).map p = cylEquiv A Y h := by
    rw [← sq.π_snd, ← Category.assoc, hg, sq.isPullback.lift_snd]
  let H : cyl A ⟶ X := (cylEquiv A X).symm g
  have hH : cylEquiv A X H = g := Equiv.apply_symm_apply _ _
  have hHp : H ≫ p = h := (cylEquiv A Y).injective (by rw [cylEquiv_comp, hH, hg₂])
  have hHe (j : Fin 2) : cylι A j ≫ H = ![a, s ≫ β] j := by
    refine NatTrans.ext (funext fun V ↦ (cancel_mono (toPoints (X.obj V))).1 ?_)
    rw [← cylEquiv_pre, hH]
    have := comp_pre_δ_of_comp_pre_boundary (g.app V) _ _ (NatTrans.congr_app hg₁ V) j
    refine this.trans ?_
    fin_cases j <;> rfl
  have hH₁ : cylι A 1 ≫ H = s ≫ β := hHe 1
  refine ⟨⟨(isPushout_mapCyl s).desc H β hH₁, ?_, ?_⟩⟩
  · rw [← mapCylι_eq, Category.assoc, (isPushout_mapCyl s).inl_desc]
    exact hHe 0
  · apply (isPushout_mapCyl s).hom_ext
    · rw [← Category.assoc, (isPushout_mapCyl s).inl_desc, hHp]
    · rw [← Category.assoc, (isPushout_mapCyl s).inr_desc, hβ]

/-- The homotopy pushout of a distinguished square is cofibrant. -/
lemma isCofibrant_hoPushout (D : SmFtSite.DistSquare S) : IsCofibrant (hoPushout D) := by
  intro X Y p hp b
  obtain ⟨β, hβ⟩ := isCofibrant_rep D.V p hp (hoInr D ≫ b)
  have := projectiveCofibrations_mapCylι ((rep S).map D.wu) (isCofibrant_rep _)
    (isCofibrant_rep _) p hp
  have σ : CommSq ((rep S).map D.wv ≫ β) (mapCylι ((rep S).map D.wu)) p (hoInl D ≫ b) := ⟨by
    rw [Category.assoc, hβ, ← Category.assoc, ← Category.assoc, (isPushout_hoPushout D).w]⟩
  refine ⟨(isPushout_hoPushout D).desc σ.lift β σ.fac_left, ?_⟩
  apply (isPushout_hoPushout D).hom_ext
  · rw [← Category.assoc, (isPushout_hoPushout D).inl_desc, σ.fac_right]
  · rw [← Category.assoc, (isPushout_hoPushout D).inr_desc, hβ]

/-! ## The generating maps -/

/-- The generating maps over the representatives are projective cofibrations. -/
theorem motivicJBase_le_projectiveCofibrations :
    motivicJBase S ≤ projectiveCofibrations S := by
  rintro _ _ _ ⟨i⟩
  cases i with
  | horn n i U =>
    intro X Y p hp
    exact ((evaluationAdjunctionRight SSet.{u} (op ((SmFtSite.sk S).obj U))).hasLiftingProperty_iff
      _ _).2 (hp _ _ (show Mono _ from inferInstance))
  | empty n =>
    exact projectiveCofibrations_pushoutProduct
      (projectiveCofibrations_mapCylι _ isCofibrant_initial (isCofibrant_rep _)) _
  | square D n =>
    exact projectiveCofibrations_pushoutProduct
      (projectiveCofibrations_mapCylι _ (isCofibrant_hoPushout _) (isCofibrant_rep _)) _
  | affineLine U n =>
    exact projectiveCofibrations_pushoutProduct
      (projectiveCofibrations_mapCylι _ (isCofibrant_rep _) (isCofibrant_rep _)) _

/-- A generating map extended `k` times along `𝔾ₘ × -` lifts against objectwise trivial
fibrations. -/
lemma hasLiftingProperty_genGm_of_objectwise (i : SmallGenIndex S) (k : ℕ) :
    ∀ {X Y : SPsh S} {p : X ⟶ Y}, objectwiseTrivialFibrations S p →
      HasLiftingProperty (genGm i k).hom p := by
  induction k with
  | zero =>
    exact fun hp ↦ motivicJBase_le_projectiveCofibrations _ (MorphismProperty.ofHoms.mk i) _ hp
  | succ k ih =>
    exact fun {_ _ p} hp ↦ ((gmAdjunction S).hasLiftingProperty_iff _ p).2 (ih fun _ ↦ hp _)

/-- *Objectwise trivial fibrations have the right lifting property against `J`.* -/
theorem rlp_motivicJ_of_objectwise {X Y : SPsh S} {p : X ⟶ Y}
    (hp : objectwiseTrivialFibrations S p) : (motivicJ S).rlp p := by
  rintro _ _ _ ⟨i, k⟩
  exact hasLiftingProperty_genGm_of_objectwise i k hp

end SPsh

end AtlasOfSpheres

end
