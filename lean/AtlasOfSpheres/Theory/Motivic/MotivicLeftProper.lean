import AtlasOfSpheres.Theory.Motivic.MotivicWeakComparison
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MappingSpace

/-!
# A¹-equivalences: replacement, objectwise equivalences and left properness

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A map `f` of simplicial presheaves is an A¹-equivalence (`IsA1Equiv`) when the map `R f` of
motivically fibrant replacements is a weak homotopy equivalence on every scheme. This file proves,
for that definition:

* the maps of the small object argument, and so `X ⟶ R X`, are A¹-equivalences;
* an objectwise weak equivalence is an A¹-equivalence;
* left properness: the cobase change of an A¹-equivalence along a monomorphism is one;
* the gluing lemma for pushouts, one leg of each a monomorphism.

The one point of substance is the second. For `u : X ⟶ Y` push out `X ⟶ R X` along `u`, and replace
the pushout objectwise by a Kan complex. The result is objectwise equivalent to `R X`, so it is
fibrant: being fibrant is invariant under objectwise equivalences of objectwise Kan presheaves,
because the generating maps are projective cofibrations between cofibrant presheaves.

## Generality

Every base scheme `S`.

## References

None was read for this file. The statements are in Hirschhorn, Model Categories and Their
Localizations, 13.5.4 (the gluing lemma); the proofs here are direct.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- A map of simplicial presheaves is an *A¹-equivalence* when the map of motivically fibrant
replacements is a weak homotopy equivalence on every scheme. -/
def IsA1Equiv {X Y : SPsh S} (f : X ⟶ Y) : Prop :=
  ∀ V, IsWeakHomotopyEquivalence (((SPsh.fibrantReplacement S).map f).app V)

/-- An isomorphism of simplicial presheaves is an A¹-equivalence. -/
lemma isA1Equiv_of_isIso {X Y : SPsh S} (f : X ⟶ Y) [IsIso f] : IsA1Equiv f := fun V ↦
  inferInstanceAs (IsWeakHomotopyEquivalence
    ((((SPsh.fibrantReplacement S).mapIso (asIso f)).app V).hom))

namespace IsA1Equiv

variable {X Y Z : SPsh S} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma comp (hf : IsA1Equiv f) (hg : IsA1Equiv g) : IsA1Equiv (f ≫ g) := fun V ↦ by
  have := hf V
  have := hg V
  rw [Functor.map_comp, NatTrans.comp_app]
  infer_instance

lemma of_precomp (hf : IsA1Equiv f) (h : IsA1Equiv (f ≫ g)) : IsA1Equiv g := fun V ↦ by
  have := hf V
  have := h V
  rw [Functor.map_comp, NatTrans.comp_app] at this
  exact .of_precomp (((SPsh.fibrantReplacement S).map f).app V) _

lemma of_postcomp (hg : IsA1Equiv g) (h : IsA1Equiv (f ≫ g)) : IsA1Equiv f := fun V ↦ by
  have := hg V
  have := h V
  rw [Functor.map_comp, NatTrans.comp_app] at this
  exact .of_postcomp _ (((SPsh.fibrantReplacement S).map g).app V)

end IsA1Equiv

namespace SPsh

open MonoidalCategory.Arrow

/-! ## Two out of six -/

/-- If `a ≫ b` and `b ≫ c` are weak homotopy equivalences, so is `b`. -/
lemma isWeakHomotopyEquivalence_of_two_out_of_six {A B C D : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (c : C ⟶ D) [IsWeakHomotopyEquivalence (a ≫ b)] [IsWeakHomotopyEquivalence (b ≫ c)] :
    IsWeakHomotopyEquivalence b where
  bijective_mapπ₀_pre_app Z _ := by
    have h₁ := IsWeakHomotopyEquivalence.bijective_mapπ₀_pre_app (f := a ≫ b) Z
    have h₂ := IsWeakHomotopyEquivalence.bijective_mapπ₀_pre_app (f := b ≫ c) Z
    rw [pre_map, NatTrans.comp_app] at h₁ h₂
    have e {K L M : SSet.{u}} (x : K ⟶ L) (y : L ⟶ M) : SSet.mapπ₀ (x ≫ y) =
        SSet.mapπ₀ y ∘ SSet.mapπ₀ x := by
      funext t
      obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
      rfl
    rw [e] at h₁ h₂
    exact ⟨h₁.1.of_comp, h₂.2.of_comp⟩

/-! ## The maps of the small object argument -/

/-- On a fibrant `Z` the map `Z ⟶ R Z` is a weak homotopy equivalence on every scheme. -/
lemma isWeakHomotopyEquivalence_toFibrantReplacement {Z : SPsh S} (hZ : IsMotivicFibrant Z)
    (V : (SmFtSite S)ᵒᵖ) :
    IsWeakHomotopyEquivalence (((toFibrantReplacement S).app Z).app V) := by
  let η := (toFibrantReplacement S).app Z
  have sq : CommSq (𝟙 Z) η (terminal.from Z) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have := toFibrantReplacement_mem Z _ hZ
  have hr : η ≫ sq.lift = 𝟙 Z := sq.fac_left
  have e : η.app V ≫ sq.lift.app V = 𝟙 _ := NatTrans.congr_app hr V
  have : IsWeakHomotopyEquivalence (sq.lift.app V ≫ η.app V) :=
    isWeakHomotopyEquivalence_app_of_comp_eq_self (isMotivicFibrant_fibrantReplacement Z) η
      (toFibrantReplacement_mem Z) (sq.lift ≫ η)
      (by
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (· ≫ η) hr).trans (Category.id_comp _)) V
  have h₁ : IsWeakHomotopyEquivalence (η.app V ≫ sq.lift.app V) := by
    rw [e]
    exact inferInstanceAs (IsWeakHomotopyEquivalence (𝟙 (Z.obj V)))
  have := isWeakHomotopyEquivalence_of_two_out_of_six (η.app V) (sq.lift.app V) (η.app V)
  exact .of_postcomp (η.app V) (sq.lift.app V)

/-- *A map of the small object argument is an A¹-equivalence.* -/
theorem isA1Equiv_of_llp {A B : SPsh S} {j : A ⟶ B} (hj : (motivicJ S).rlp.llp j) :
    IsA1Equiv j := by
  let η := toFibrantReplacement S
  have fib (Z : SPsh S) : (motivicJ S).rlp (terminal.from ((fibrantReplacement S).obj Z)) :=
    isMotivicFibrant_fibrantReplacement Z
  -- `r : B ⟶ R A` extends `η`, and `r' : R B ⟶ R A` extends `r`
  have sq : CommSq (η.app A) j (terminal.from _) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  have := hj _ (fib A)
  have hr : j ≫ sq.lift = η.app A := sq.fac_left
  have sq' : CommSq sq.lift (η.app B) (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have := toFibrantReplacement_mem B _ (fib A)
  have hr' : η.app B ≫ sq'.lift = sq.lift := sq'.fac_left
  have nat : j ≫ η.app B = η.app A ≫ (fibrantReplacement S).map j := η.naturality j
  have hjη : (motivicJ S).rlp.llp (j ≫ η.app B) :=
    MorphismProperty.comp_mem _ _ _ hj (toFibrantReplacement_mem B)
  intro V
  have h₁ := isWeakHomotopyEquivalence_app_of_comp_eq_self (isMotivicFibrant_fibrantReplacement A)
    (η.app A) (toFibrantReplacement_mem A) ((fibrantReplacement S).map j ≫ sq'.lift) (by
      rw [← Category.assoc, ← nat, Category.assoc, hr', hr]) V
  have h₂ := isWeakHomotopyEquivalence_app_of_comp_eq_self (isMotivicFibrant_fibrantReplacement B)
    (j ≫ η.app B) hjη (sq'.lift ≫ (fibrantReplacement S).map j) (by
      rw [Category.assoc, ← Category.assoc (η.app B), hr', ← Category.assoc, hr, ← nat]) V
  rw [NatTrans.comp_app] at h₁ h₂
  exact isWeakHomotopyEquivalence_of_two_out_of_six (sq'.lift.app V) _ (sq'.lift.app V)

/-- *Fibrant replacement is an A¹-equivalence.* -/
theorem isA1Equiv_toFibrantReplacement (X : SPsh S) : IsA1Equiv ((toFibrantReplacement S).app X) :=
  isA1Equiv_of_llp (toFibrantReplacement_mem X)

/-! ## Objectwise Kan replacement -/

variable (S) in
/-- The frame with the horns alone and no shift: its small object argument makes a presheaf
objectwise Kan. -/
abbrev hornFrame : SPshFrame (SmFtSite S) where
  Sk := SmFtSite.Sk S
  sk := SmFtSite.sk S
  essSurj := inferInstanceAs ((equivSmallModel (SmFtSite S)).inverse.EssSurj)
  Gen := Σ n : ℕ, Fin (n + 2) × SmFtSite.Sk S
  gen i := gen (.horn i.1 i.2.1 ((SmFtSite.sk S).obj i.2.2))
  horn n i U := ⟨n, i, U⟩
  gen_horn _ _ _ := rfl
  shiftLeft := 𝟭 _
  shift := 𝟭 _
  shiftAdj := Adjunction.id

lemma hornFrame_J_le : (hornFrame S).J ≤ motivicJ S := by
  rintro _ _ _ ⟨⟨⟨n, i, U⟩, k⟩⟩
  have e : (hornFrame S).genShift ⟨n, i, U⟩ k = (hornFrame S).gen ⟨n, i, U⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (𝟭 (SPsh S)).mapArrow.obj ih
  rw [e]
  exact motivicJBase_le S _ (MorphismProperty.ofHoms.mk
    (f := fun g : SmallGenIndex S ↦ (gen g.toGenIndex).hom) (.horn n i U))

/-- A presheaf maps to an objectwise Kan complex by a map of the small object argument that is an
objectwise weak equivalence. -/
lemma exists_objectwiseKan (X : SPsh S) : ∃ (K : SPsh S) (c : X ⟶ K),
    (motivicJ S).rlp.llp c ∧ (∀ V, KanComplex (K.obj V)) ∧
      ∀ V, IsWeakHomotopyEquivalence (c.app V) := by
  let F := hornFrame S
  let c := F.toFibrantReplacement.app X
  have hc := F.toFibrantReplacement_mem X
  refine ⟨F.fibrantReplacement.obj X, c, ?_, fun V ↦
    (F.isFibrant_fibrantReplacement X).kanComplex V.unop, fun V ↦ ?_⟩
  · exact MorphismProperty.antitone_llp (MorphismProperty.antitone_rlp hornFrame_J_le) _ hc
  · -- against a Kan fibration of simplicial sets, through the right adjoint of evaluation
    have han : anodyneExtensions (c.app V) := by
      intro E B p hp
      refine ((evaluationAdjunctionLeft SSet.{u} V).hasLiftingProperty_iff c p).2 (hc _ ?_)
      rintro _ _ _ ⟨⟨⟨n, i, U⟩, k⟩⟩
      have e : F.genShift ⟨n, i, U⟩ k = F.gen ⟨n, i, U⟩ := by
        induction k with
        | zero => rfl
        | succ k ih => exact congrArg (𝟭 (SPsh S)).mapArrow.obj ih
      rw [e]
      refine ((evaluationAdjunctionRight SSet.{u}
        (op ((SmFtSite.sk S).obj U))).hasLiftingProperty_iff _ _).2 ?_
      have h : J.{u}.rlp (((evaluationRightAdjoint SSet.{u} V).map p).app
          (op ((SmFtSite.sk S).obj U))) :=
        MorphismProperty.limMap (W := J.{u}.rlp)
          (Discrete.natTrans (F := Discrete.functor fun _ : (op ((SmFtSite.sk S).obj U) ⟶ V) ↦ E)
            (G := Discrete.functor fun _ : (op ((SmFtSite.sk S).obj U) ⟶ V) ↦ B) fun _ ↦ p)
          fun _ ↦ by rwa [fibrations_eq] at hp
      exact h _ (horn_ι_mem_J (n + 1) i)
    exact han.isWeakHomotopyEquivalence

/-! ## Invariance of fibrancy -/

/-- Against an objectwise weak equivalence of objectwise Kan presheaves, lifting along a
projective cofibration between cofibrant presheaves is invariant. -/
lemma hasLiftingProperty_terminal_of_objectwise {Z Z' : SPsh S} (hZ : ∀ V, KanComplex (Z.obj V))
    (hZ' : ∀ V, KanComplex (Z'.obj V)) (w : Z ⟶ Z')
    (hw : ∀ V, IsWeakHomotopyEquivalence (w.app V)) {C D : SPsh S} (g : C ⟶ D)
    (hg : projectiveCofibrations S g) (hC : IsCofibrant C)
    [HasLiftingProperty g (terminal.from Z)] : HasLiftingProperty g (terminal.from Z') := by
  refine ⟨fun {h b} _ ↦ ?_⟩
  let P := pullback (pathEnd Z' 1) w
  let a : P ⟶ pathObj Z' := pullback.fst _ _
  let b' : P ⟶ Z := pullback.snd _ _
  have sqP : IsPullback a b' (pathEnd Z' 1) w := IsPullback.of_hasPullback _ _
  have hq : objectwiseTrivialFibrations S (a ≫ pathEnd Z' 0) := fun V ↦ by
    have := hw V
    have hs := sqP.map ((evaluation _ _).obj V)
    have : KanComplex (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).obj Z) := hZ V
    have : KanComplex (Z'.obj V) := hZ' V
    have : IsWeakHomotopyEquivalence (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).map w) := hw V
    exact rlp_monomorphisms_mappingPath (e := 𝟙 ((ihom (Δ[1] : SSet.{u})).obj (Z'.obj V)))
      (e₀ := (pathEnd Z' 0).app V) (e₁ := (pathEnd Z' 1).app V)
      ((pathEnd_toPoints Z' 0 V).trans (Category.id_comp _).symm)
      ((pathEnd_toPoints Z' 1 V).trans (Category.id_comp _).symm) hs
  obtain ⟨k, hk⟩ := hC _ hq h
  have sq : CommSq (k ≫ b') g (terminal.from Z) (terminal.from D) := ⟨terminal.hom_ext _ _⟩
  have htriv : objectwiseTrivialFibrations S (pathEnd Z' 1) := fun V ↦ by
    have : KanComplex (Z'.obj V) := hZ' V
    exact MorphismProperty.comp_mem _ _ _ rlp_monomorphisms_pre_δ_one
      (MorphismProperty.of_isIso _ _)
  have := hg _ htriv
  have τ : CommSq (k ≫ a) g (pathEnd Z' 1) (sq.lift ≫ w) := ⟨by
    rw [Category.assoc, sqP.w, ← Category.assoc, ← Category.assoc, sq.fac_left]⟩
  refine ⟨⟨τ.lift ≫ pathEnd Z' 0, ?_, terminal.hom_ext _ _⟩⟩
  rw [← Category.assoc, τ.fac_left, Category.assoc, hk]

/-! ### The generating maps have cofibrant sources -/

lemma isCofibrant_of_projectiveCofibrations {A B : SPsh S} {c : A ⟶ B}
    (hc : projectiveCofibrations S c) (hA : IsCofibrant A) : IsCofibrant B := by
  intro X Y p hp b
  obtain ⟨a, ha⟩ := hA p hp (c ≫ b)
  have := hc p hp
  have sq : CommSq a c p b := ⟨ha⟩
  exact ⟨sq.lift, sq.fac_right⟩

lemma isCofibrant_of_iso {A B : SPsh S} (e : A ≅ B) (hA : IsCofibrant A) : IsCofibrant B := by
  intro X Y p hp b
  obtain ⟨a, ha⟩ := hA p hp (e.hom ≫ b)
  exact ⟨e.inv ≫ a, by rw [Category.assoc, ha, Iso.inv_hom_id_assoc]⟩

/-- The tensor of a simplicial set with a cofibrant presheaf is cofibrant. -/
lemma isCofibrant_tensor (K : SSet.{u}) {A : SPsh S} (hA : IsCofibrant A) :
    IsCofibrant (((tensorBifunctor S).obj K).obj A) := by
  intro X Y p hp b
  let adj := (cotensorAdjunction₂ S).adj K
  have hp' : objectwiseTrivialFibrations S (((cotensor S).obj (op K)).map p) := fun V E B j hj ↦
    ⟨fun sq ↦ by
      have : Mono j := hj
      have hm : Mono (K ◁ j) := by
        rw [NatTrans.mono_iff_mono_app]
        intro n
        rw [mono_iff_injective]
        have hinj := (mono_iff_injective (j.app n)).1 inferInstance
        intro x y hxy
        exact Prod.ext (Prod.ext_iff.1 hxy).1 (hinj (Prod.ext_iff.1 hxy).2)
      have := hp V _ (show MorphismProperty.monomorphisms SSet.{u} (K ◁ j) from hm)
      exact (((ihom.adjunction K).hasLiftingProperty_iff j (p.app V)).1 this).sq_hasLift sq⟩
  obtain ⟨a, ha⟩ := hA _ hp' (adj.homEquiv _ _ b)
  refine ⟨(adj.homEquiv _ _).symm a, (adj.homEquiv _ _).injective ?_⟩
  refine (adj.homEquiv_naturality_right _ _).trans (Eq.trans ?_ ha)
  exact congrArg (· ≫ ((cotensor S).obj (op K)).map p) ((adj.homEquiv _ _).apply_symm_apply a)

/-- A map out of `K ⊗ A` with `A` cofibrant extends along a monomorphism `K ⟶ L`, over an
objectwise trivial fibration. -/
lemma exists_extension_tensor {K L : SSet.{u}} (i : K ⟶ L) [Mono i] {A X Y : SPsh S}
    (hA : IsCofibrant A) (p : X ⟶ Y) (hp : objectwiseTrivialFibrations S p)
    (a : ((tensorBifunctor S).obj K).obj A ⟶ X) (h : ((tensorBifunctor S).obj L).obj A ⟶ Y)
    (w : a ≫ p = ((tensorBifunctor S).map i).app A ≫ h) :
    ∃ l : ((tensorBifunctor S).obj L).obj A ⟶ X,
      ((tensorBifunctor S).map i).app A ≫ l = a ∧ l ≫ p = h := by
  let sq13 := Functor.PullbackObjObj.ofHasPullback (cotensor S) i p
  have htriv := objectwiseTrivialFibrations_cotensor i hp sq13
  let adjK := (cotensorAdjunction₂ S).adj K
  let adjL := (cotensorAdjunction₂ S).adj L
  let h' : A ⟶ ((cotensor S).obj (op L)).obj Y := adjL.homEquiv _ _ h
  let a' : A ⟶ ((cotensor S).obj (op K)).obj X := adjK.homEquiv _ _ a
  have w' : a' ≫ ((cotensor S).obj (op K)).map p = h' ≫ ((cotensor S).map i.op).app Y := by
    have e₁ : a' ≫ ((cotensor S).obj (op K)).map p = adjK.homEquiv _ _ (a ≫ p) :=
      (adjK.homEquiv_naturality_right _ _).symm
    have e₂ : h' ≫ ((cotensor S).map i.op).app Y =
        adjK.homEquiv _ _ (((tensorBifunctor S).map i).app A ≫ h) := by
      refine NatTrans.ext (funext fun V ↦ ?_)
      change curry (h.app V) ≫ (pre i).app (Y.obj V) = curry (i ▷ A.obj V ≫ h.app V)
      apply uncurry_injective
      rw [SSet.KanComplex.uncurry_comp_pre_app]
      refine Eq.trans ?_ (uncurry_curry _).symm
      exact congrArg (i ▷ A.obj V ≫ ·) (uncurry_curry _)
    rw [e₁, e₂, w]
  obtain ⟨l, hl⟩ := hA _ htriv (pullback.lift a' h' w')
  have hfst : l ≫ ((cotensor S).map i.op).app X = a' :=
    (congrArg (l ≫ ·) sq13.π_fst).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sq13.fst) hl).trans
        (pullback.lift_fst _ _ _)))
  have hsnd : l ≫ ((cotensor S).obj (op L)).map p = h' :=
    (congrArg (l ≫ ·) sq13.π_snd).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sq13.snd) hl).trans
        (pullback.lift_snd _ _ _)))
  refine ⟨(adjL.homEquiv _ _).symm l, (adjK.homEquiv _ _).injective ?_,
    (adjL.homEquiv _ _).injective ?_⟩
  · have e : adjK.homEquiv _ _ (((tensorBifunctor S).map i).app A ≫ (adjL.homEquiv _ _).symm l)
        = l ≫ ((cotensor S).map i.op).app X := by
      refine NatTrans.ext (funext fun V ↦ ?_)
      change curry (i ▷ A.obj V ≫ uncurry (l.app V)) = l.app V ≫ (pre i).app (X.obj V)
      apply uncurry_injective
      exact (uncurry_curry _).trans (SSet.KanComplex.uncurry_comp_pre_app _ _).symm
    exact e.trans hfst
  · refine (adjL.homEquiv_naturality_right _ _).trans ?_
    exact (congrArg (· ≫ ((cotensor S).obj (op L)).map p)
      ((adjL.homEquiv _ _).apply_symm_apply l)).trans hsnd

/-- The source of the pushout product of a map of cofibrant presheaves with a monomorphism of
simplicial sets is cofibrant. -/
lemma isCofibrant_pushoutProduct_left {A B : SPsh S} (c : A ⟶ B) (hA : IsCofibrant A)
    (hB : IsCofibrant B) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    IsCofibrant ((MonoidalCategory.Arrow.pushoutProduct.obj (Arrow.mk c)).obj
      (Arrow.mk ((const S).map i))).left := by
  refine isCofibrant_of_iso (Arrow.leftFunc.mapIso ((SPshFrame.tensorPushoutObjObjιIso i c).symm
    ≪≫ PushoutProduct.braiding (Arrow.mk ((const S).map i)) (Arrow.mk c))) ?_
  let T := SPshFrame.tensorPushoutObjObj i c
  intro X Y p hp b
  obtain ⟨l₁, h₁⟩ := isCofibrant_tensor K hB p hp (T.inr ≫ b)
  obtain ⟨l, hl, hlp⟩ := exists_extension_tensor i hA p hp
    (((tensorBifunctor S).obj K).map c ≫ l₁) (T.inl ≫ b) (by
      rw [Category.assoc, h₁, ← Category.assoc, ← Category.assoc, T.isPushout.w])
  have w : ((tensorBifunctor S).map i).app A ≫ l = ((tensorBifunctor S).obj K).map c ≫ l₁ := hl
  refine ⟨T.isPushout.desc l l₁ w, T.isPushout.hom_ext ?_ ?_⟩
  · rw [T.isPushout.inl_desc_assoc, hlp]
  · rw [T.isPushout.inr_desc_assoc, h₁]

lemma isCofibrant_horn (n : ℕ) (i : Fin (n + 2)) (U : SmFtSite S) :
    IsCofibrant ((evaluationLeftAdjoint SSet.{u} (op U)).obj (Λ[n + 1, i] : SSet.{u})) := by
  intro X Y p hp b
  let adj := evaluationAdjunctionRight SSet.{u} (op U)
  have : Mono (initial.to (Λ[n + 1, i] : SSet.{u})) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x
    exact ((initialIsInitial.isInitialObj ((evaluation _ _).obj m) _).to PEmpty.{u + 1} x).elim
  have := hp (op U) (initial.to (Λ[n + 1, i] : SSet.{u})) this
  have sq : CommSq (initial.to (X.obj (op U))) (initial.to (Λ[n + 1, i] : SSet.{u}))
      (p.app (op U)) (adj.homEquiv _ _ b) := ⟨initial.hom_ext _ _⟩
  refine ⟨(adj.homEquiv _ _).symm sq.lift, (adj.homEquiv _ _).injective ?_⟩
  refine (adj.homEquiv_naturality_right _ _).trans ?_
  exact (congrArg (· ≫ p.app (op U)) ((adj.homEquiv _ _).apply_symm_apply _)).trans sq.fac_right

/-- The sources and targets of the localizing maps are cofibrant. -/
lemma isCofibrant_localizing (s : LocalizingIndex S) :
    IsCofibrant (localizing s).left ∧ IsCofibrant (localizing s).right := by
  cases s with
  | empty => exact ⟨isCofibrant_initial, isCofibrant_rep _⟩
  | square D => exact ⟨isCofibrant_hoPushout D, isCofibrant_rep _⟩
  | affineLine U => exact ⟨isCofibrant_rep _, isCofibrant_rep _⟩

theorem isCofibrant_gen_left (i : GenIndex S) : IsCofibrant (gen i).left := by
  cases i with
  | horn n i U => exact isCofibrant_horn n i U
  | localizing s n =>
    have h := isCofibrant_localizing s
    exact isCofibrant_pushoutProduct_left _ h.1
      (isCofibrant_of_projectiveCofibrations (projectiveCofibrations_mapCylι _ h.1 h.2) h.1) _

theorem isCofibrant_genGm_left (i : SmallGenIndex S) (k : ℕ) : IsCofibrant (genGm i k).left := by
  induction k with
  | zero => exact isCofibrant_gen_left i.toGenIndex
  | succ k ih =>
    intro X Y p hp b
    have hp' : objectwiseTrivialFibrations S ((gmShift S).map p) := fun V ↦ hp _
    obtain ⟨a, ha⟩ := ih _ hp' ((gmAdjunction S).homEquiv _ _ b)
    refine ⟨((gmAdjunction S).homEquiv _ _).symm a, ?_⟩
    apply ((gmAdjunction S).homEquiv _ _).injective
    refine ((gmAdjunction S).homEquiv_naturality_right _ _).trans (Eq.trans ?_ ha)
    exact congrArg (· ≫ (gmShift S).map p) (((gmAdjunction S).homEquiv _ _).apply_symm_apply a)

/-- *Being fibrant is invariant* under objectwise weak equivalences of objectwise Kan
presheaves. -/
theorem IsMotivicFibrant.of_objectwise {Z Z' : SPsh S} (hZ : IsMotivicFibrant Z)
    (hZ' : ∀ V, KanComplex (Z'.obj V)) (w : Z ⟶ Z')
    (hw : ∀ V, IsWeakHomotopyEquivalence (w.app V)) : IsMotivicFibrant Z' := by
  change (motivicJ S).rlp (terminal.from Z')
  have hZJ : (motivicJ S).rlp (terminal.from Z) := hZ
  rintro _ _ _ ⟨i, k⟩
  have := hZJ _ (MorphismProperty.ofHoms.mk
    (f := fun i : SmallGenIndex S × ℕ ↦ (genGm i.1 i.2).hom) (i, k))
  exact hasLiftingProperty_terminal_of_objectwise (fun V ↦ hZ.kanComplex V.unop) hZ' w hw _
    (fun _ _ _ hp ↦ hasLiftingProperty_genGm_of_objectwise i k hp) (isCofibrant_genGm_left i k)

/-! ## Projective cofibrations are monomorphisms -/

/-- A projective cofibration is a monomorphism on every scheme. -/
lemma mono_app_of_projectiveCofibrations {A B : SPsh S} {c : A ⟶ B}
    (hc : projectiveCofibrations S c) (V : (SmFtSite S)ᵒᵖ) : Mono (c.app V) := by
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp.llp (c.app V) := by
    intro E B p hp
    refine ((evaluationAdjunctionLeft SSet.{u} V).hasLiftingProperty_iff c p).2 (hc _ ?_)
    intro U
    exact MorphismProperty.limMap (W := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (Discrete.natTrans (F := Discrete.functor fun _ : (U ⟶ V) ↦ E)
        (G := Discrete.functor fun _ : (U ⟶ V) ↦ B) fun _ ↦ p) fun _ ↦ hp
  rw [rlp_monomorphisms, SSet.modelCategoryQuillen.llp_rlp_I] at h
  exact h

/-- A map of the small object argument is a monomorphism on every scheme. -/
lemma mono_app_of_llp {A B : SPsh S} {j : A ⟶ B} (hj : (motivicJ S).rlp.llp j)
    (V : (SmFtSite S)ᵒᵖ) : Mono (j.app V) :=
  mono_app_of_projectiveCofibrations
    (MorphismProperty.antitone_llp (fun _ _ _ hp ↦ rlp_motivicJ_of_objectwise hp) _ hj) V

/-! ## Objectwise weak equivalences and left properness -/

/-- An objectwise weak equivalence between fibrant presheaves is an A¹-equivalence. -/
lemma isA1Equiv_of_objectwise_of_fibrant {Z W : SPsh S} (hZ : IsMotivicFibrant Z)
    (hW : IsMotivicFibrant W) (w : Z ⟶ W) (hw : ∀ V, IsWeakHomotopyEquivalence (w.app V)) :
    IsA1Equiv w := fun V ↦ by
  let η := toFibrantReplacement S
  have := isWeakHomotopyEquivalence_toFibrantReplacement hZ V
  have := isWeakHomotopyEquivalence_toFibrantReplacement hW V
  have := hw V
  have e : (η.app Z).app V ≫ ((fibrantReplacement S).map w).app V =
      w.app V ≫ (η.app W).app V :=
    (NatTrans.congr_app (η.naturality w) V).symm
  have : IsWeakHomotopyEquivalence
      ((η.app Z).app V ≫ ((fibrantReplacement S).map w).app V) := by
    rw [e]
    infer_instance
  exact .of_precomp ((η.app Z).app V) _

/-- *An objectwise weak equivalence is an A¹-equivalence.* -/
theorem isA1Equiv_of_objectwise {X Y : SPsh S} (u : X ⟶ Y)
    (hu : ∀ V, IsWeakHomotopyEquivalence (u.app V)) : IsA1Equiv u := by
  let η := (toFibrantReplacement S).app X
  let l : (fibrantReplacement S).obj X ⟶ pushout η u := pushout.inl _ _
  let j : Y ⟶ pushout η u := pushout.inr _ _
  have sq : IsPushout η u l j := IsPushout.of_hasPushout _ _
  have hj : (motivicJ S).rlp.llp j :=
    MorphismProperty.of_isPushout sq.flip (toFibrantReplacement_mem X)
  have hl (V : (SmFtSite S)ᵒᵖ) : IsWeakHomotopyEquivalence (l.app V) := by
    have : Mono (((evaluation _ _).obj V).map η) :=
      mono_app_of_llp (toFibrantReplacement_mem X) V
    have : IsWeakHomotopyEquivalence (((evaluation _ _).obj V).map u) := hu V
    exact isWeakHomotopyEquivalence_inl_of_isPushout (sq.map ((evaluation _ _).obj V))
  obtain ⟨K, c, hc, hK, hcw⟩ := exists_objectwiseKan (pushout η u)
  have hw (V : (SmFtSite S)ᵒᵖ) : IsWeakHomotopyEquivalence ((l ≫ c).app V) := by
    have := hl V
    have := hcw V
    rw [NatTrans.comp_app]
    infer_instance
  have hRX := isMotivicFibrant_fibrantReplacement X
  have hKf : IsMotivicFibrant K := hRX.of_objectwise hK (l ≫ c) hw
  have h₁ : IsA1Equiv (j ≫ c) := isA1Equiv_of_llp (MorphismProperty.comp_mem _ _ _ hj hc)
  have h₂ : IsA1Equiv (η ≫ l ≫ c) :=
    (isA1Equiv_toFibrantReplacement X).comp (isA1Equiv_of_objectwise_of_fibrant hRX hKf _ hw)
  have e : u ≫ j ≫ c = η ≫ l ≫ c := by
    rw [← Category.assoc, ← sq.w, Category.assoc]
  exact h₁.of_postcomp (by rw [e]; exact h₂)

/-- *Left properness*: the cobase change of an A¹-equivalence along a monomorphism is an
A¹-equivalence. -/
theorem isA1Equiv_of_isPushout {A B A' P : SPsh S} {i : A ⟶ B} {a : A ⟶ A'} {l : B ⟶ P}
    {r : A' ⟶ P} (sq : IsPushout i a l r) (hi : ∀ V, Mono (i.app V)) (ha : IsA1Equiv a) :
    IsA1Equiv l := by
  let η := toFibrantReplacement S
  -- `B' = B ∪_A R A`
  let m : (fibrantReplacement S).obj A ⟶ pushout i (η.app A) := pushout.inr _ _
  let b₁ : B ⟶ pushout i (η.app A) := pushout.inl _ _
  have sq₁ : IsPushout i (η.app A) b₁ m := IsPushout.of_hasPushout _ _
  have hb₁ : (motivicJ S).rlp.llp b₁ :=
    MorphismProperty.of_isPushout sq₁ (toFibrantReplacement_mem A)
  have hm (V : (SmFtSite S)ᵒᵖ) : Mono (m.app V) := by
    have : Mono (((evaluation _ _).obj V).map i) := hi V
    exact Adhesive.mono_of_isPushout_of_mono_left (sq₁.map ((evaluation _ _).obj V))
  -- `B'' = B' ∪_{R A} R A'`
  let Ra := (fibrantReplacement S).map a
  let n : pushout i (η.app A) ⟶ pushout m Ra := pushout.inl _ _
  let s : (fibrantReplacement S).obj A' ⟶ pushout m Ra := pushout.inr _ _
  have sq₂ : IsPushout m Ra n s := IsPushout.of_hasPushout _ _
  have hn : IsA1Equiv n := isA1Equiv_of_objectwise n fun V ↦ by
    have : Mono (((evaluation _ _).obj V).map m) := hm V
    have : IsWeakHomotopyEquivalence (((evaluation _ _).obj V).map Ra) := ha V
    exact isWeakHomotopyEquivalence_inl_of_isPushout (sq₂.map ((evaluation _ _).obj V))
  -- `B''` is a cobase change of `η A'` along `P`
  have nat : η.app A ≫ Ra = a ≫ η.app A' := (η.naturality a).symm
  have big : IsPushout i (a ≫ η.app A') (b₁ ≫ n) s := nat ▸ sq₁.paste_vert sq₂
  have w : i ≫ b₁ ≫ n = a ≫ η.app A' ≫ s := by rw [big.w, Category.assoc]
  let q : P ⟶ pushout m Ra := sq.desc (b₁ ≫ n) (η.app A' ≫ s) w
  have hq : (motivicJ S).rlp.llp q := by
    have h : IsPushout r (η.app A') q s := IsPushout.of_top' big sq
    exact MorphismProperty.of_isPushout h (toFibrantReplacement_mem A')
  have hlq : IsA1Equiv (l ≫ q) := by
    rw [sq.inl_desc]
    exact (isA1Equiv_of_llp hb₁).comp hn
  exact (isA1Equiv_of_llp hq).of_postcomp hlq

/-! ## The gluing lemma -/

private lemma isWeakHomotopyEquivalence_of_isIso_comp {A B C : SSet.{u}} (f : A ⟶ B)
    (g : B ⟶ C) [IsIso f] [IsWeakHomotopyEquivalence g] : IsWeakHomotopyEquivalence (f ≫ g) :=
  inferInstance

/-- The end of a cylinder is an objectwise weak equivalence. -/
lemma isWeakHomotopyEquivalence_cylι (A : SPsh S) (i : Fin 2) (V : (SmFtSite S)ᵒᵖ) :
    IsWeakHomotopyEquivalence ((cylι A i).app V) := by
  have : IsIso (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) :=
    ⟨⟨(CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
        stdSimplex.isTerminalObj₀).inv,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have h : IsWeakHomotopyEquivalence
      (A.obj V ◁ (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    ((anodyneExtensions_δ i).whiskerLeft (A.obj V)).isWeakHomotopyEquivalence
  have e : (cylι A i).app V = (ρ_ (A.obj V)).inv ≫
      A.obj V ◁ (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
        A.obj V ◁ (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    congrArg ((ρ_ (A.obj V)).inv ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)
  have : IsIso (A.obj V ◁ (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}))) := inferInstance
  have := h
  have h' := isWeakHomotopyEquivalence_of_isIso_comp
    (A.obj V ◁ (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})))
    (A.obj V ◁ (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  have := h'
  rw [e]
  exact @isWeakHomotopyEquivalence_of_isIso_comp _ _ _ (ρ_ (A.obj V)).inv _ _ h'

/-- The free end of a mapping cylinder is a monomorphism: its simplices are at `0`, and only
those at `1` are identified. -/
lemma mono_mapCylι_app {A B : SPsh S} (s : A ⟶ B) (V : (SmFtSite S)ᵒᵖ) :
    Mono ((mapCylι s).app V) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y hxy
  have sq := (isPushout_mapCyl s).map
    ((evaluation _ _).obj V ⋙ (evaluation _ _).obj n)
  classical
  let pt : (Δ[0] : SSet.{u}).obj n := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let vert (e : Fin 2) : (Δ[1] : SSet.{u}).obj n :=
    (stdSimplex.δ e : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app n pt
  have hv : vert 1 ≠ vert 0 := by
    intro h
    have h' := congrArg (fun t ↦ stdSimplex.objEquiv t) h
    have h'' := congrArg (fun f ↦ f.toOrderHom (0 : Fin (n.unop.len + 1))) h'
    exact absurd h'' (show (0 : Fin 2) ≠ 1 by decide)
  have hcyl (e : Fin 2) (z : (A.obj V).obj n) :
      (((cylι A e).app V).app n) z = (z, vert e) := by
    refine Prod.ext rfl (congrArg ((stdSimplex.δ e).app n) ?_)
    exact stdSimplex.objEquiv.injective (by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _)
  let out : ((cyl A).obj V).obj n ⟶ Option ((A.obj V).obj n) :=
    TypeCat.ofHom fun q ↦ if q.2 = vert 0 then some q.1 else none
  let outB : (B.obj V).obj n ⟶ Option ((A.obj V).obj n) := TypeCat.ofHom fun _ ↦ none
  have hout : ((cylι A 1).app V).app n ≫ out = (s.app V).app n ≫ outB := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change (if ((((cylι A 1).app V).app n) z).2 = vert 0 then
      some ((((cylι A 1).app V).app n) z).1 else none) = none
    rw [hcyl, ite_eq_right hv]
  have key (z : (A.obj V).obj n) :
      sq.desc out outB hout ((((mapCylι s).app V).app n) z) = some z := by
    have h := ConcreteCategory.congr_hom (sq.inl_desc out outB hout)
      ((((cylι A 0).app V).app n) z)
    refine h.trans ?_
    change (if ((((cylι A 0).app V).app n) z).2 = vert 0 then
      some ((((cylι A 0).app V).app n) z).1 else none) = some z
    rw [hcyl, ite_eq_left rfl]
  exact Option.some.inj ((key x).symm.trans ((congrArg _ hxy).trans (key y)))

/-- A map factors as a monomorphism followed by an objectwise weak equivalence, through its
mapping cylinder. -/
lemma isWeakHomotopyEquivalence_mapCylπ {A B : SPsh S} (s : A ⟶ B) (V : (SmFtSite S)ᵒᵖ) :
    IsWeakHomotopyEquivalence ((mapCylπ s).app V) := by
  have sq := (isPushout_mapCyl s).map ((evaluation _ _).obj V)
  have : IsSplitMono (cylι A 1) := .mk' ⟨cylπ A, cylι_π A 1⟩
  have : Mono ((cylι A 1).app V) :=
    inferInstanceAs (Mono (((evaluation _ _).obj V).map (cylι A 1)))
  have := isWeakHomotopyEquivalence_cylι A 1 V
  have hinr : IsWeakHomotopyEquivalence ((mapCylInr s).app V) :=
    isWeakHomotopyEquivalence_of_isPushout_of_isPushout
      (i := 𝟙 (A.obj V)) (g := s.app V) (l := s.app V) (r := 𝟙 (B.obj V))
      (IsPushout.of_horiz_isIso ⟨by simp⟩) sq (a := 𝟙 _) (b := (cylι A 1).app V) (c := 𝟙 _)
      (by simp) sq.w.symm (by simp)
  have e : (mapCylInr s).app V ≫ (mapCylπ s).app V = 𝟙 _ :=
    NatTrans.congr_app (mapCylInr_π s) V
  have : IsWeakHomotopyEquivalence ((mapCylInr s).app V ≫ (mapCylπ s).app V) := by
    rw [e]
    exact inferInstanceAs (IsWeakHomotopyEquivalence (𝟙 (B.obj V)))
  exact .of_precomp ((mapCylInr s).app V) _

/-- *The gluing lemma*: a map of pushouts `B ⊔_A C ⟶ B' ⊔_{A'} C'` with A¹-equivalences on
`A`, `B`, `C`, whose legs `A ⟶ B` and `A' ⟶ B'` are monomorphisms, is an A¹-equivalence. -/
theorem isA1Equiv_of_isPushout_of_isPushout {A B C P A' B' C' P' : SPsh S}
    {i : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P} {i' : A' ⟶ B'} {g' : A' ⟶ C'}
    {l' : B' ⟶ P'} {r' : C' ⟶ P'} (sq : IsPushout i g l r) (sq' : IsPushout i' g' l' r')
    (hi : ∀ V, Mono (i.app V)) (hi' : ∀ V, Mono (i'.app V))
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {f : P ⟶ P'} (ha : IsA1Equiv a) (hb : IsA1Equiv b)
    (hc : IsA1Equiv c) (wi : i ≫ b = a ≫ i') (wg : g ≫ c = a ≫ g') (wl : l ≫ f = b ≫ l')
    (wr : r ≫ f = c ≫ r') : IsA1Equiv f := by
  have mono_cobase {X Y Z W : SPsh S} {u : X ⟶ Y} {v : X ⟶ Z} {s : Y ⟶ W} {t : Z ⟶ W}
      (h : IsPushout u v s t) (hu : ∀ V, Mono (u.app V)) (V : (SmFtSite S)ᵒᵖ) :
      Mono (t.app V) := by
    have : Mono (((evaluation _ _).obj V).map u) := hu V
    exact Adhesive.mono_of_isPushout_of_mono_left (h.map ((evaluation _ _).obj V))
  -- `Q = B ⊔_A A'`, which maps to `B'` by an equivalence
  let Q := pushout i a
  let j : A' ⟶ Q := pushout.inr _ _
  let k : B ⟶ Q := pushout.inl _ _
  have sQ : IsPushout i a k j := IsPushout.of_hasPushout _ _
  have hk : IsA1Equiv k := isA1Equiv_of_isPushout sQ hi ha
  let t : Q ⟶ B' := sQ.desc b i' wi
  have ht : IsA1Equiv t := hk.of_precomp (by rw [sQ.inl_desc]; exact hb)
  -- first change `C` to `C'`
  let P₁ := pushout r c
  let u : P ⟶ P₁ := pushout.inl _ _
  let v : C' ⟶ P₁ := pushout.inr _ _
  have s₁ : IsPushout r c u v := IsPushout.of_hasPushout _ _
  have hu : IsA1Equiv u := isA1Equiv_of_isPushout s₁ (mono_cobase sq hi) hc
  -- `P₁ = Q ⊔_{A'} C'`
  have big : IsPushout i (a ≫ g') (l ≫ u) v := wg ▸ sq.paste_vert s₁
  let q : Q ⟶ P₁ := sQ.desc (l ≫ u) (g' ≫ v) (by rw [big.w, Category.assoc])
  have s₂ : IsPushout j g' q v := IsPushout.of_top' big sQ
  -- factor `g'` as a monomorphism `m` and an objectwise equivalence `e`
  let m := mapCylι g'
  let e := mapCylπ g'
  have me : m ≫ e = g' := mapCylι_π g'
  let N := pushout m j
  let x : mapCyl g' ⟶ N := pushout.inl _ _
  let y : Q ⟶ N := pushout.inr _ _
  have s₃ : IsPushout m j x y := IsPushout.of_hasPushout _ _
  let z : N ⟶ P₁ := s₃.desc (e ≫ v) q (by
    rw [← Category.assoc, me]; exact s₂.w.symm)
  have s₄ : IsPushout e x v z := IsPushout.of_left' (me.symm ▸ s₂.flip) s₃
  -- the same for the target, along `t`
  let N' := pushout m i'
  let x' : mapCyl g' ⟶ N' := pushout.inl _ _
  let y' : B' ⟶ N' := pushout.inr _ _
  have s₃' : IsPushout m i' x' y' := IsPushout.of_hasPushout _ _
  let z' : N' ⟶ P' := s₃'.desc (e ≫ r') l' (by
    rw [← Category.assoc, me]; exact sq'.w.symm)
  have s₄' : IsPushout e x' r' z' := IsPushout.of_left' (me.symm ▸ sq'.flip) s₃'
  -- `N ⟶ N'` is a cobase change of `t`
  have hj : ∀ V, Mono (j.app V) := mono_cobase sQ hi
  have hy : ∀ V, Mono (y.app V) := mono_cobase s₃ (mono_mapCylι_app g')
  have jt : j ≫ t = i' := sQ.inr_desc _ _ _
  let w : N ⟶ N' := s₃.desc x' (t ≫ y') (by rw [s₃'.w, ← Category.assoc, jt])
  have s₅ : IsPushout y t w y' := IsPushout.of_top' (jt.symm ▸ s₃') s₃
  have hw : IsA1Equiv w := isA1Equiv_of_isPushout s₅ hy ht
  have obj {Y W : SPsh S} {t' : mapCyl g' ⟶ Y} {z'' : Y ⟶ W} {v' : C' ⟶ W}
      (h : IsPushout e t' v' z'') (ht' : ∀ V, Mono (t'.app V)) : IsA1Equiv z'' :=
    isA1Equiv_of_objectwise z'' fun V ↦ by
      have : Mono (((evaluation _ _).obj V).map t') := ht' V
      have : IsWeakHomotopyEquivalence (((evaluation _ _).obj V).map e) :=
        isWeakHomotopyEquivalence_mapCylπ g' V
      exact isWeakHomotopyEquivalence_inl_of_isPushout
        (h.flip.map ((evaluation _ _).obj V))
  have hz : IsA1Equiv z := obj s₄ (mono_cobase s₃.flip hj)
  have hz' : IsA1Equiv z' := obj s₄' (mono_cobase s₃'.flip hi')
  have comm : z ≫ (s₁.desc f r' wr) = w ≫ z' := by
    refine s₃.hom_ext ?_ ?_
    · rw [s₃.inl_desc_assoc, s₃.inl_desc_assoc, s₃'.inl_desc, Category.assoc, s₁.inr_desc]
    · rw [s₃.inr_desc_assoc, s₃.inr_desc_assoc, Category.assoc, s₃'.inr_desc]
      refine sQ.hom_ext ?_ ?_
      · rw [sQ.inl_desc_assoc, sQ.inl_desc_assoc, Category.assoc, s₁.inl_desc, wl]
      · rw [sQ.inr_desc_assoc, sQ.inr_desc_assoc, Category.assoc, s₁.inr_desc, ← sq'.w]
  have hf' : IsA1Equiv (s₁.desc f r' wr) :=
    hz.of_precomp (by rw [comm]; exact hw.comp hz')
  have := hu.comp hf'
  rwa [s₁.inl_desc] at this

end SPsh

end AtlasOfSpheres
