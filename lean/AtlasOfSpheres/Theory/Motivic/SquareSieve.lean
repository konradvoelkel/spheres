import AtlasOfSpheres.Theory.Motivic.EtaleExcision
import AtlasOfSpheres.Theory.Motivic.RepDescent
import AtlasOfSpheres.Theory.Motivic.LocalBijection

/-!
# Sieves whose inclusion is an A¹-equivalence, along distinguished squares

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A sieve `T` on a scheme `X` of the site is *good* (`GoodSieve`) if the inclusion `T ⟶ y X` and all its
base changes to representable presheaves are A¹-equivalences.

* `repEquiv_squareMap`: for a distinguished square `U ⟶ X ⟵ V` the map `y U ∪_{y W} y V ⟶ y X` and
  its base changes are A¹-equivalences.
* `GoodSieve.of_square`: a sieve on `X` is good if its restrictions to `U` and `V` are.
* `isA1Equiv_of_goodSieves`: if all Nisnevich covering sieves are good, a locally bijective map of
  presheaves of sets is an A¹-equivalence.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite SSet
open TauCeti.AlgebraicGeometry.Scheme
open AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ## Composition and base change -/

/-- The identity of a value applied to a point. -/
lemma pts_congr {F G : Pts S} {f g : F ⟶ G} (h : f = g) (V) (x : F.obj V) :
    f.app V x = g.app V x := by rw [h]

lemma SPsh.RepEquiv.of_isPullback {M G M' G' : Pts S} {m : M ⟶ G} (h : RepEquiv m) {a : M' ⟶ M}
    {m' : M' ⟶ G'} {g : G' ⟶ G} (sq : IsPullback a m' m g) : RepEquiv m' :=
  fun U _ _ _ _ sq' ↦ h U _ _ _ (sq'.paste_horiz sq)

lemma SPsh.RepEquiv.isA1Equiv_of_isPullback {M G M' G' : Pts S} {m : M ⟶ G} (h : RepEquiv m)
    {a : M' ⟶ M} {m' : M' ⟶ G'} {g : G' ⟶ G} (sq : IsPullback a m' m g) :
    IsA1Equiv (dis.map m') := isA1Equiv_of_rep (h.of_isPullback sq)

/-- A square of presheaves of sets is a pullback if it is one on sections. -/
lemma isPullback_pts {A B C E : Pts S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ E} {i : C ⟶ E}
    (w : f ≫ h = g ≫ i)
    (inj : ∀ V (x y : A.obj V), f.app V x = f.app V y → g.app V x = g.app V y → x = y)
    (surj : ∀ V (b : B.obj V) (c : C.obj V), h.app V b = i.app V c →
      ∃ a, f.app V a = b ∧ g.app V a = c) : IsPullback f g h i :=
  ⟨⟨w⟩, ⟨evaluationJointlyReflectsLimits _ fun V ↦ (PullbackCone.isLimitMapConeEquiv _ _).symm
    ((Types.isPullback_iff _ _ _ _).2 ⟨NatTrans.congr_app w V,
      fun x y ⟨h₁, h₂⟩ ↦ inj V x y h₁ h₂, fun b c ↦ surj V b c⟩).isLimit⟩⟩

lemma pts_inj {A B C E : Pts S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ E} {i : C ⟶ E}
    (sq : IsPullback f g h i) (V) (x y : A.obj V) (h₁ : f.app V x = f.app V y)
    (h₂ : g.app V x = g.app V y) : x = y :=
  ((Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj V))).2.1 x y ⟨h₁, h₂⟩

lemma pts_surj {A B C E : Pts S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ E} {i : C ⟶ E}
    (sq : IsPullback f g h i) (V) (b : B.obj V) (c : C.obj V) (e : h.app V b = i.app V c) :
    ∃ a, f.app V a = b ∧ g.app V a = c :=
  ((Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj V))).2.2 b c e

lemma isIso_pts {F G : Pts S} (f : F ⟶ G) (h : ∀ V, Function.Bijective (f.app V)) : IsIso f := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso (f.app V) := (isIso_iff_bijective _).2 (h V)
  exact NatIso.isIso_of_isIso_app _

/-! ## Good sieves -/

/-- The inclusion of a sieve in the representable presheaf. -/
abbrev incl {X : SmFtSite S} (T : Sieve X) : T.functor ⟶ yoneda.obj X := T.functorInclusion

/-- A sieve is *good* if its inclusion and all base changes are A¹-equivalences. -/
def GoodSieve {X : SmFtSite S} (T : Sieve X) : Prop :=
  ∀ ⦃W : SmFtSite S⦄ (f : W ⟶ X), IsA1Equiv (dis.map (incl (T.pullback f)))

lemma GoodSieve.pullback {X Y : SmFtSite S} {T : Sieve X} (h : GoodSieve T) (f : Y ⟶ X) :
    GoodSieve (T.pullback f) := fun W g ↦ by
  rw [← Sieve.pullback_comp]
  exact h (g ≫ f)

lemma goodSieve_top (X : SmFtSite S) : GoodSieve (⊤ : Sieve X) := fun W f ↦ by
  have : IsIso (incl ((⊤ : Sieve X).pullback f)) := isIso_pts _ fun V ↦
    ⟨fun x y h ↦ Subtype.ext h, fun y ↦ ⟨⟨y, trivial⟩, rfl⟩⟩
  exact isA1Equiv_of_isIso _

/-- Every sieve on an empty scheme is good. -/
lemma goodSieve_of_isEmpty {X : SmFtSite S} [IsEmpty X.obj.left] (T : Sieve X) : GoodSieve T := by
  intro W f
  have hW : IsEmpty W.obj.left := Function.isEmpty f.hom.left
  generalize T.pullback f = R
  by_cases hR : R (𝟙 W)
  · have := goodSieve_top W (𝟙 W)
    rwa [Sieve.pullback_id, ← (Sieve.id_mem_iff_eq_top (S := R)).1 hR] at this
  -- the sieve is empty: a member `g : V ⟶ W` has a section, since `V` is empty too
  have hi (V) : IsEmpty (R.functor.obj V) := ⟨fun ⟨g, hg⟩ ↦ hR (by
    have hV : IsEmpty V.unop.obj.left := Function.isEmpty (f := (show V.unop ⟶ W from g).hom.left)
    let k : W ⟶ V.unop := SmFtSite.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
    have : k ≫ g = 𝟙 W := SmFtSite.hom_ext (isInitialOfIsEmpty.hom_ext _ _)
    exact this ▸ R.downward_closed hg k)⟩
  let e₁ : ⊥_ SPsh S ⟶ dis.obj R.functor := initial.to _
  have : IsIso e₁ := by
    let i : dis.obj R.functor ⟶ ⊥_ SPsh S :=
      { app V :=
          { app n := TypeCat.ofHom fun x ↦ ((hi V).false x).elim
            naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ ((hi V).false x).elim }
        naturality V _ _ := by
          ext n x
          exact ((hi V).false x).elim }
    refine ⟨i, initialIsInitial.hom_ext _ _, ?_⟩
    ext V n x
    exact ((hi V).false x).elim
  have : IsEmpty (SmFtSite.empty S).obj.left := inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
  let k : SmFtSite.empty S ⟶ W :=
    SmFtSite.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
  have : IsIso k := by
    refine ⟨SmFtSite.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _),
      SmFtSite.hom_ext (isInitialOfIsEmpty.hom_ext _ _),
      SmFtSite.hom_ext (isInitialOfIsEmpty.hom_ext _ _)⟩
  have h : IsA1Equiv (e₁ ≫ dis.map (incl R)) := by
    have e : e₁ ≫ dis.map (incl R) = initial.to _ ≫ (rep S).map k := initialIsInitial.hom_ext _ _
    rw [e]
    have : IsIso ((rep S).map k) := Functor.map_isIso (rep S) k
    have hk : IsA1Equiv ((rep S).map k) := isA1Equiv_of_isIso ((rep S).map k)
    exact isA1Equiv_initial_empty.comp hk
  exact (isA1Equiv_of_isIso e₁).of_precomp h

/-- An injective map to a representable presheaf is the inclusion of its image sieve. -/
lemma isA1Equiv_iff_image {X : SmFtSite S} {P : Pts S} (b : P ⟶ yoneda.obj X) (T : Sieve X)
    (inj : ∀ V, Function.Injective (b.app V))
    (hT : ∀ ⦃W : SmFtSite S⦄ (g : W ⟶ X), T g ↔ ∃ p, b.app (op W) p = g) :
    IsA1Equiv (dis.map b) ↔ IsA1Equiv (dis.map (incl T)) := by
  let e : P ⟶ T.functor :=
    { app V := TypeCat.ofHom fun p ↦ ⟨b.app V p, (hT _).2 ⟨p, rfl⟩⟩
      naturality V W f := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext
        (ConcreteCategory.congr_hom (b.naturality f) p) }
  have he : IsIso e := isIso_pts e fun V ↦ by
    refine ⟨fun p q h ↦ inj V (congrArg Subtype.val h), ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨p, hp⟩ := (hT g).1 hg
    exact ⟨p, Subtype.ext hp⟩
  have w : dis.map e ≫ dis.map (incl T) = dis.map b := by
    rw [← Functor.map_comp]
    rfl
  constructor
  · intro h
    exact (isA1Equiv_of_isIso (dis.map e)).of_precomp (w ▸ h)
  · intro h
    rw [← w]
    exact (isA1Equiv_of_isIso (dis.map e)).comp h

/-- The base change of the inclusion of a sieve along `g` is the inclusion of the restricted
sieve. -/
lemma isA1Equiv_of_isPullback_incl {X U : SmFtSite S} {T : Sieve X} {P : Pts S} {a : P ⟶ T.functor}
    {b : P ⟶ yoneda.obj U} (f : U ⟶ X) (sq : IsPullback a b (incl T) (yoneda.map f))
    (h : IsA1Equiv (dis.map (incl (T.pullback f)))) : IsA1Equiv (dis.map b) := by
  refine (isA1Equiv_iff_image b (T.pullback f) (fun V x y hxy ↦ pts_inj sq V x y ?_ hxy)
    fun W g ↦ ⟨fun hg ↦ ?_, ?_⟩).2 h
  · refine Subtype.ext ?_
    have h₁ := pts_congr sq.w V x
    have h₂ := pts_congr sq.w V y
    exact h₁.trans ((congrArg (fun z ↦ (yoneda.map f).app V z) hxy).trans h₂.symm)
  · obtain ⟨p, -, hp⟩ := pts_surj sq (op W) ⟨g ≫ f, hg⟩ g rfl
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    have h₁ : (a.app (op W) p).1 = b.app (op W) p ≫ f := pts_congr sq.w (op W) p
    change T (b.app (op W) p ≫ f)
    rw [← h₁]
    exact (a.app (op W) p).2

/-! ## Locally bijective maps -/

/-- *If the covering sieves are good, a locally bijective map is an A¹-equivalence.* -/
theorem isA1Equiv_of_goodSieves
    (hN : ∀ (X : SmFtSite S) (T : Sieve X), NisCover T → GoodSieve T) : NisnevichLocal S := by
  have hinc (X : SmFtSite S) (T : Sieve X) (hT : NisCover T) : IsA1Equiv (dis.map (incl T)) := by
    have := hN X T hT (𝟙 X)
    rwa [Sieve.pullback_id] at this
  intro F G f hf
  refine isA1Equiv_of_rep fun U t P a b sq ↦ ?_
  -- the image sieve of `b`
  let T : Sieve U :=
    { arrows W g := ∃ p, b.app (op W) p = g
      downward_closed := by
        rintro W W' _ ⟨p, rfl⟩ k
        exact ⟨P.map k.op p, ConcreteCategory.congr_hom (b.naturality k.op) p⟩ }
  have hT : NisCover T := by
    obtain ⟨T', hT', h⟩ := hf.surj U (yonedaEquiv t)
    have hle : T' ≤ T := fun W g hg ↦ by
      obtain ⟨x, hx⟩ := h g hg
      have hx' : f.app (op W) x = t.app (op W) g := by
        rw [hx]
        exact (yonedaEquiv_naturality t g).trans (by rw [yonedaEquiv_apply]; simp)
      obtain ⟨p, -, hp⟩ := pts_surj sq (op W) x g hx'
      exact ⟨p, hp⟩
    exact GrothendieckTopology.superset_covering _ (Sieve.functorPushforward_monotone _ _ hle) hT'
  let e : P ⟶ T.functor :=
    { app V := TypeCat.ofHom fun p ↦ ⟨b.app V p, p, rfl⟩
      naturality V W k := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext
        (ConcreteCategory.congr_hom (b.naturality k) p) }
  have w : e ≫ incl T = b := rfl
  -- points with the same image agree locally
  have loc (V : SmFtSite S) (p q : P.obj (op V)) (hpq : b.app _ p = b.app _ q) :
      ∃ R : Sieve V, NisCover R ∧ ∀ ⦃W⦄ (g : W ⟶ V), R g → P.map g.op p = P.map g.op q := by
    have h₁ : f.app _ (a.app _ p) = f.app _ (a.app _ q) :=
      (pts_congr sq.w _ p).trans ((congrArg (fun z ↦ t.app (op V) z) hpq).trans
        (pts_congr sq.w _ q).symm)
    obtain ⟨R, hR, h⟩ := hf.inj V _ _ h₁
    refine ⟨R, hR, fun W g hg ↦ pts_inj sq _ _ _ ?_ ?_⟩
    · have k₁ := ConcreteCategory.congr_hom (a.naturality g.op) p
      have k₂ := ConcreteCategory.congr_hom (a.naturality g.op) q
      exact k₁.trans ((h g hg).trans k₂.symm)
    · have k₁ := ConcreteCategory.congr_hom (b.naturality g.op) p
      have k₂ := ConcreteCategory.congr_hom (b.naturality g.op) q
      exact k₁.trans ((congrArg (fun z ↦ (yoneda.obj U).map g.op z) hpq).trans k₂.symm)
  rw [← w, Functor.map_comp]
  refine IsA1Equiv.comp ?_ (hinc U T hT)
  refine isA1Equiv_of_rep fun V v P' a' b' sq' ↦ ?_
  -- the section over the point `v` of the image
  obtain ⟨p₀, hp₀⟩ := (yonedaEquiv v).2
  have hv : v.app (op V) (𝟙 V) = e.app (op V) p₀ := Subtype.ext hp₀.symm
  obtain ⟨s₀, hs₀, hs₀'⟩ := pts_surj sq' (op V) p₀ (𝟙 V) hv.symm
  let s : yoneda.obj V ⟶ P' := yonedaEquiv.symm s₀
  have hs (W : SmFtSite S) (g : W ⟶ V) : s.app (op W) g = P'.map g.op s₀ := rfl
  have hsb : s ≫ b' = 𝟙 _ := yonedaEquiv.injective (by
    refine Eq.trans ?_ (hs₀'.trans rfl)
    change b'.app (op V) (P'.map (𝟙 V).op s₀) = b'.app (op V) s₀
    rw [op_id, P'.map_id]
    rfl)
  have loc' (W : SmFtSite S) (p q : P'.obj (op W)) (hpq : b'.app _ p = b'.app _ q) :
      ∃ R : Sieve W, NisCover R ∧ ∀ ⦃W'⦄ (g : W' ⟶ W), R g → P'.map g.op p = P'.map g.op q := by
    have h₁ : e.app _ (a'.app _ p) = e.app _ (a'.app _ q) :=
      (pts_congr sq'.w _ p).trans ((congrArg (fun z ↦ v.app (op W) z) hpq).trans
        (pts_congr sq'.w _ q).symm)
    obtain ⟨R, hR, h⟩ := loc W _ _ (congrArg Subtype.val h₁)
    refine ⟨R, hR, fun W' g hg ↦ pts_inj sq' _ _ _ ?_ ?_⟩
    · have k₁ := ConcreteCategory.congr_hom (a'.naturality g.op) p
      have k₂ := ConcreteCategory.congr_hom (a'.naturality g.op) q
      exact k₁.trans ((h g hg).trans k₂.symm)
    · have k₁ := ConcreteCategory.congr_hom (b'.naturality g.op) p
      have k₂ := ConcreteCategory.congr_hom (b'.naturality g.op) q
      exact k₁.trans ((congrArg (fun z ↦ (yoneda.obj V).map g.op z) hpq).trans k₂.symm)
  have hbs (W) (x : (yoneda.obj V).obj W) : b'.app W (s.app W x) = x := pts_congr hsb W x
  have hsA : IsA1Equiv (dis.map s) := by
    refine isA1Equiv_of_rep fun W t' Q c d sq'' ↦ ?_
    let p : P'.obj (op W) := yonedaEquiv t'
    have hp (W' : SmFtSite S) (g : W' ⟶ W) : t'.app (op W') g = P'.map g.op p :=
      (map_yonedaEquiv t' g).symm
    -- the locus where the point `p` agrees with the section
    let R : Sieve W :=
      { arrows W' g := P'.map g.op p = P'.map g.op (s.app _ (b'.app _ p))
        downward_closed := by
          intro W' W'' g hg k
          rw [op_comp, P'.map_comp]
          exact congrArg (fun z ↦ P'.map k.op z) hg }
    have hR : NisCover R := by
      obtain ⟨R', hR', h⟩ := loc' W p (s.app _ (b'.app _ p)) (hbs _ _).symm
      exact GrothendieckTopology.superset_covering _
        (Sieve.functorPushforward_monotone _ _ fun W' g hg ↦ h g hg) hR'
    have hR' (W' : SmFtSite S) (g : W' ⟶ W) :
        P'.map g.op (s.app _ (b'.app _ p)) = s.app _ (b'.app _ (P'.map g.op p)) := by
      have k₁ := ConcreteCategory.congr_hom (b'.naturality g.op) p
      have k₂ := ConcreteCategory.congr_hom (s.naturality g.op) (b'.app _ p)
      exact k₂.symm.trans (congrArg (fun z ↦ s.app (op W') z) k₁.symm)
    refine (isA1Equiv_iff_image d R (fun V' x y hxy ↦ pts_inj sq'' V' x y ?_ hxy)
      fun W' g ↦ ⟨fun hg ↦ ?_, ?_⟩).2 (hinc W R hR)
    · have h₁ : s.app V' (c.app V' x) = s.app V' (c.app V' y) :=
        (pts_congr sq''.w V' x).trans ((congrArg (fun z ↦ t'.app V' z) hxy).trans
          (pts_congr sq''.w V' y).symm)
      have := congrArg (fun z ↦ b'.app V' z) h₁
      exact (hbs _ _).symm.trans (this.trans (hbs _ _))
    · obtain ⟨q, -, hq⟩ := pts_surj sq'' (op W') (b'.app _ (P'.map g.op p)) g
        (((hR' W' g).symm.trans (Eq.symm hg)).trans (hp W' g).symm)
      exact ⟨q, hq⟩
    · rintro ⟨q, rfl⟩
      have h₁ : s.app _ (c.app _ q) = P'.map (Quiver.Hom.op (d.app (op W') q)) p :=
        (pts_congr sq''.w _ q).trans (hp W' _)
      change P'.map (Quiver.Hom.op (d.app (op W') q)) p = _
      rw [hR', ← h₁, hbs]
  refine hsA.of_precomp ?_
  rw [← Functor.map_comp, hsb]
  exact isA1Equiv_of_isIso _

/-! ## Distinguished squares -/

/-- A square of the site that is a pullback of schemes is a pullback of points. -/
lemma isPullback_yoneda {A B C E : SmFtSite S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ E} {i : C ⟶ E}
    (sq : IsPullback f.hom.left g.hom.left h.hom.left i.hom.left) :
    IsPullback (yoneda.map f) (yoneda.map g) (yoneda.map h) (yoneda.map i) := by
  have w : f ≫ h = g ≫ i := SmFtSite.hom_ext sq.w
  refine isPullback_pts (by rw [← Functor.map_comp, ← Functor.map_comp, w]) ?_ ?_
  · intro V x y h₁ h₂
    exact SmFtSite.hom_ext (sq.hom_ext (congrArg (fun z : V.unop ⟶ B ↦ z.hom.left) h₁)
      (congrArg (fun z : V.unop ⟶ C ↦ z.hom.left) h₂))
  · intro V b c hbc
    let b' : V.unop ⟶ B := b
    let c' : V.unop ⟶ C := c
    have e : b'.hom.left ≫ h.hom.left = c'.hom.left ≫ i.hom.left :=
      congrArg (fun z : V.unop ⟶ E ↦ z.hom.left) hbc
    let l : V.unop ⟶ A := SmFtSite.homMk (sq.lift _ _ e) (by
      rw [← MorphismProperty.Over.w f.hom, ← Category.assoc, sq.lift_fst]
      exact MorphismProperty.Over.w b'.hom)
    exact ⟨l, SmFtSite.hom_ext (sq.lift_fst _ _ e), SmFtSite.hom_ext (sq.lift_snd _ _ e)⟩

namespace SmFtSite.DistSquare

variable (D : SmFtSite.DistSquare S) {Y : SmFtSite S} (f : Y ⟶ D.X)

lemma _root_.AtlasOfSpheres.compactSpace_pullback_of_compactSpace {A X Y : Scheme.{u}} (g : A ⟶ X)
    (f : Y ⟶ X) [CompactSpace A] [CompactSpace Y] [X.IsSeparated] :
    CompactSpace ↥(Limits.pullback g f) :=
  haveI : QuasiCompact g := quasiCompact_of_compactSpace _
  QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd g f)

lemma _root_.AtlasOfSpheres.isSeparated_pullback {A X Y : Scheme.{u}} (g : A ⟶ X)
    (f : Y ⟶ X) [A.IsSeparated] [Y.IsSeparated] [X.IsSeparated] :
    (Limits.pullback g f).IsSeparated :=
  haveI : IsSeparated g := inferInstance
  .of_hom (Limits.pullback.snd g f)

/-- The base change of a distinguished square to a scheme of the site. -/
def pull : SmFtSite.DistSquare S :=
  haveI : CompactSpace Y.obj.left := Y.property.1
  haveI : Y.obj.left.IsSeparated := Y.property.2
  haveI : D.X.obj.left.IsSeparated := D.X.property.2
  haveI hU : CompactSpace (D.Q.pullback f.hom.left).U :=
    compactSpace_pullback_of_compactSpace D.Q.j f.hom.left
  haveI hV : CompactSpace (D.Q.pullback f.hom.left).V :=
    compactSpace_pullback_of_compactSpace D.Q.p f.hom.left
  { X := Y
    Q := D.Q.pullback f.hom.left
    compactSpace_U := hU
    compactSpace_V := hV
    compactSpace_W := compactSpace_pullback_of_compactSpace _ _
    isSeparated_V := isSeparated_pullback D.Q.p f.hom.left }

/-- The open of the base change over the open. -/
def pullU : (D.pull f).U ⟶ D.U :=
  SmFtSite.homMk (Limits.pullback.fst D.Q.j f.hom.left) (by
    refine (Limits.pullback.condition_assoc _).trans ?_
    exact congrArg (_ ≫ ·) (MorphismProperty.Over.w f.hom))

/-- The étale neighbourhood of the base change over the one of the square. -/
def pullV : (D.pull f).V ⟶ D.V :=
  SmFtSite.homMk (Limits.pullback.fst D.Q.p f.hom.left) (by
    refine (Limits.pullback.condition_assoc _).trans ?_
    exact congrArg (_ ≫ ·) (MorphismProperty.Over.w f.hom))

lemma pullU_j : D.pullU f ≫ D.j = (D.pull f).j ≫ f := SmFtSite.hom_ext Limits.pullback.condition

lemma pullV_p : D.pullV f ≫ D.p = (D.pull f).p ≫ f := SmFtSite.hom_ext Limits.pullback.condition

lemma isPullback_U : IsPullback (yoneda.map (D.pullU f)) (yoneda.map (D.pull f).j)
    (yoneda.map D.j) (yoneda.map f) :=
  isPullback_yoneda (.of_hasPullback D.Q.j f.hom.left)

lemma isPullback_V : IsPullback (yoneda.map (D.pullV f)) (yoneda.map (D.pull f).p)
    (yoneda.map D.p) (yoneda.map f) :=
  isPullback_yoneda (.of_hasPullback D.Q.p f.hom.left)

lemma isPullback_W : IsPullback (yoneda.map D.wu) (yoneda.map D.wv)
    (yoneda.map D.j) (yoneda.map D.p) :=
  isPullback_yoneda (.of_hasPullback D.Q.j D.Q.p)

/-- The intersection of the base change over the one of the square. -/
def pullW : yoneda.obj (D.pull f).W ⟶ yoneda.obj D.W :=
  D.isPullback_W.lift (yoneda.map ((D.pull f).wu ≫ D.pullU f))
    (yoneda.map ((D.pull f).wv ≫ D.pullV f)) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg yoneda.map ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (D.pullU_j f)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (D.pullV_p f))).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (D.pull f).comm).trans
        (Category.assoc _ _ _)))

lemma pullW_u : D.pullW f ≫ yoneda.map D.wu = yoneda.map (D.pull f).wu ≫ yoneda.map (D.pullU f) :=
  (D.isPullback_W.lift_fst _ _ _).trans (Functor.map_comp _ _ _)

lemma pullW_v : D.pullW f ≫ yoneda.map D.wv = yoneda.map (D.pull f).wv ≫ yoneda.map (D.pullV f) :=
  (D.isPullback_W.lift_snd _ _ _).trans (Functor.map_comp _ _ _)

/-- The presheaf `y U ∪_{y W} y V`. -/
abbrev glued : Pts S := pushout (yoneda.map D.wu) (yoneda.map D.wv)

/-- The map `y U ∪_{y W} y V ⟶ y X`. -/
def gluedπ : D.glued ⟶ yoneda.obj D.X := pushout.desc (yoneda.map D.j) (yoneda.map D.p) (by
  rw [← Functor.map_comp, ← Functor.map_comp, D.comm])

lemma inl_gluedπ : pushout.inl (yoneda.map D.wu) (yoneda.map D.wv) ≫ D.gluedπ = yoneda.map D.j :=
  pushout.inl_desc _ _ _

lemma inr_gluedπ : pushout.inr (yoneda.map D.wu) (yoneda.map D.wv) ≫ D.gluedπ = yoneda.map D.p :=
  pushout.inr_desc _ _ _

instance mono_wv : Mono (yoneda.map D.wv) := by
  have : Mono D.wv := ⟨fun a b h ↦ SmFtSite.hom_ext
    ((cancel_mono (Limits.pullback.snd D.Q.j D.Q.p)).1
      (congrArg (fun z : _ ⟶ D.V ↦ z.hom.left) h))⟩
  infer_instance

end SmFtSite.DistSquare

/-- *Nisnevich excision, universally*: the map `y U ∪_{y W} y V ⟶ y X` of a distinguished square and
its base changes to representable presheaves are A¹-equivalences. -/
theorem repEquiv_squareMap (D : SmFtSite.DistSquare S) : RepEquiv D.gluedπ := by
  intro Y t P a b sq
  obtain ⟨f, rfl⟩ := yoneda.map_surjective t
  let D' := D.pull f
  let l := pushout.inl (yoneda.map D.wu) (yoneda.map D.wv)
  let r := pushout.inr (yoneda.map D.wu) (yoneda.map D.wv)
  let l' : yoneda.obj D'.U ⟶ P := sq.lift (yoneda.map (D.pullU f) ≫ l) (yoneda.map D'.j) (by
    rw [Category.assoc, D.inl_gluedπ]
    exact (D.isPullback_U f).w)
  let r' : yoneda.obj D'.V ⟶ P := sq.lift (yoneda.map (D.pullV f) ≫ r) (yoneda.map D'.p) (by
    rw [Category.assoc, D.inr_gluedπ]
    exact (D.isPullback_V f).w)
  have hl : l' ≫ b = yoneda.map D'.j := sq.lift_snd _ _ _
  have hr : r' ≫ b = yoneda.map D'.p := sq.lift_snd _ _ _
  have hla : l' ≫ a = yoneda.map (D.pullU f) ≫ l := sq.lift_fst _ _ _
  have hra : r' ≫ a = yoneda.map (D.pullV f) ≫ r := sq.lift_fst _ _ _
  -- the faces of the cube
  have s₁ : IsPullback l' (yoneda.map (D.pullU f)) a l :=
    IsPullback.of_right (h₁₂ := b) (h₂₂ := D.gluedπ) (v₁₃ := yoneda.map f)
      (by rw [hl, D.inl_gluedπ]; exact (D.isPullback_U f).flip) hla sq.flip
  have s₂ : IsPullback r' (yoneda.map (D.pullV f)) a r :=
    IsPullback.of_right (h₁₂ := b) (h₂₂ := D.gluedπ) (v₁₃ := yoneda.map f)
      (by rw [hr, D.inr_gluedπ]; exact (D.isPullback_V f).flip) hra sq.flip
  have s₃ : IsPullback (yoneda.map D'.wu) (D.pullW f) (yoneda.map (D.pullU f))
      (yoneda.map D.wu) :=
    IsPullback.of_bot (v₂₁ := yoneda.map D.wv) (v₂₂ := yoneda.map D.j) (h₃₁ := yoneda.map D.p)
      (by rw [D.pullW_v, (D.isPullback_U f).w]
          exact D'.isPullback_W.paste_vert (D.isPullback_V f).flip) (D.pullW_u f).symm
      D.isPullback_W
  have s₄ : IsPullback (yoneda.map D'.wv) (D.pullW f) (yoneda.map (D.pullV f))
      (yoneda.map D.wv) :=
    IsPullback.of_bot (v₂₁ := yoneda.map D.wu) (v₂₂ := yoneda.map D.p) (h₃₁ := yoneda.map D.j)
      (by rw [D.pullW_u, (D.isPullback_V f).w]
          exact D'.isPullback_W.flip.paste_vert (D.isPullback_U f).flip) (D.pullW_v f).symm
      D.isPullback_W.flip
  have po : IsPushout (yoneda.map D'.wu) (yoneda.map D'.wv) l' r' :=
    ((Adhesive.van_kampen' (IsPushout.of_hasPushout (yoneda.map D.wu) (yoneda.map D.wv)))
      _ _ _ _ _ _ _ a s₃ s₄ ⟨s₁.w⟩ ⟨s₂.w⟩ ⟨sq.hom_ext
        (by rw [Category.assoc, Category.assoc, hla, hra, ← Category.assoc, ← Category.assoc,
              ← D.pullW_u, ← D.pullW_v, Category.assoc, Category.assoc, pushout.condition])
        (by rw [Category.assoc, Category.assoc, hl, hr]; exact D'.isPullback_W.w)⟩).2 ⟨s₁, s₂⟩
  exact isA1Equiv_of_isPushout_etaleSquare D' (po.map dis) (dis.map b)
    ((dis.map_comp _ _).symm.trans (congrArg dis.map hl))
    ((dis.map_comp _ _).symm.trans (congrArg dis.map hr))

/-- *Good sieves glue along distinguished squares.* -/
theorem GoodSieve.of_square (D : SmFtSite.DistSquare S) {T : Sieve D.X}
    (hU : GoodSieve (T.pullback D.j)) (hV : GoodSieve (T.pullback D.p)) : GoodSieve T := by
  have key (D : SmFtSite.DistSquare S) (T : Sieve D.X) (hU : GoodSieve (T.pullback D.j))
      (hV : GoodSieve (T.pullback D.p)) : IsA1Equiv (dis.map (incl T)) := by
    have sq := IsPullback.of_hasPullback (incl T) D.gluedπ
    have h₁ : IsA1Equiv (dis.map (Limits.pullback.fst (incl T) D.gluedπ)) :=
      isA1Equiv_of_rep ((repEquiv_squareMap D).of_isPullback sq.flip)
    have h₂ : IsA1Equiv (dis.map (Limits.pullback.snd (incl T) D.gluedπ)) := by
      refine isA1Equiv_of_rep fun W t P a b sq' ↦ ?_
      have big := sq'.paste_horiz sq
      have po := (IsPushout.of_hasPushout (yoneda.map D.wu) (yoneda.map D.wv)).map
        ((evaluation _ _).obj (op W))
      rcases Types.eq_or_eq_of_isPushout po (yonedaEquiv t) with ⟨g, hg⟩ | ⟨g, hg⟩
      · let g' : W ⟶ D.U := g
        have ht : t = yoneda.map g' ≫ pushout.inl _ _ := yonedaEquiv.injective (by
          rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_yoneda_map]
          exact hg.symm)
        have e : t ≫ D.gluedπ = yoneda.map (g' ≫ D.j) := by
          rw [ht, Category.assoc, D.inl_gluedπ, Functor.map_comp]
        rw [e] at big
        refine isA1Equiv_of_isPullback_incl _ big ?_
        rw [Sieve.pullback_comp]
        exact hU g'
      · let g' : W ⟶ D.V := g
        have ht : t = yoneda.map g' ≫ pushout.inr _ _ := yonedaEquiv.injective (by
          rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_yoneda_map]
          exact hg.symm)
        have e : t ≫ D.gluedπ = yoneda.map (g' ≫ D.p) := by
          rw [ht, Category.assoc, D.inr_gluedπ, Functor.map_comp]
        rw [e] at big
        refine isA1Equiv_of_isPullback_incl _ big ?_
        rw [Sieve.pullback_comp]
        exact hV g'
    have h₃ : IsA1Equiv (dis.map D.gluedπ) := isA1Equiv_of_rep (repEquiv_squareMap D)
    refine h₁.of_precomp ?_
    rw [← Functor.map_comp, sq.w, Functor.map_comp]
    exact h₂.comp h₃
  intro W f
  refine key (D.pull f) (T.pullback f) ?_ ?_
  · have e : (T.pullback f).pullback (D.pull f).j = (T.pullback D.j).pullback (D.pullU f) :=
      (Sieve.pullback_comp _).symm.trans ((congrArg (fun z ↦ T.pullback z)
        (D.pullU_j f).symm).trans (Sieve.pullback_comp _))
    exact e ▸ hU.pullback _
  · have e : (T.pullback f).pullback (D.pull f).p = (T.pullback D.p).pullback (D.pullV f) :=
      (Sieve.pullback_comp _).symm.trans ((congrArg (fun z ↦ T.pullback z)
        (D.pullV_p f).symm).trans (Sieve.pullback_comp _))
    exact e ▸ hV.pullback _

end AtlasOfSpheres

end
