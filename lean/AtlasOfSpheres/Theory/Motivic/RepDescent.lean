import AtlasOfSpheres.Theory.Motivic.Resolution
import AtlasOfSpheres.Theory.Motivic.LineHomotopy

/-!
# A¹-equivalences are detected on representable presheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `isA1Equiv_of_rep`. Let `m : M ⟶ G` be a map of presheaves of sets. If for every
scheme `U` of the site and every point `y U ⟶ G` the base change `M ×_G y U ⟶ y U` is an
A¹-equivalence, then `m` is an A¹-equivalence.

The proof resolves `G` by a countable cell complex `Z` (`exists_resolution`). The base change to a
cell is a base change to a representable presheaf, tensored with a simplicial set. The base
change to `Z` is then an A¹-equivalence by gluing, coproducts and exhaustion.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet

noncomputable section

namespace AtlasOfSpheres.SPsh

variable {S : Scheme.{u}}

/-- The sections over a scheme in one degree. -/
abbrev sec (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) : SPsh S ⥤ Type u :=
  (evaluation _ _).obj V ⋙ (evaluation _ _).obj n

/-- A square of simplicial presheaves is a pullback if it is one on sections. -/
lemma isPullback_of_sec {A B C E : SPsh S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ E} {i : C ⟶ E}
    (w : f ≫ h = g ≫ i)
    (inj : ∀ V n (x y : (A.obj V).obj n), (f.app V).app n x = (f.app V).app n y →
      (g.app V).app n x = (g.app V).app n y → x = y)
    (surj : ∀ V n (b : (B.obj V).obj n) (c : (C.obj V).obj n),
      (h.app V).app n b = (i.app V).app n c →
        ∃ a, (f.app V).app n a = b ∧ (g.app V).app n a = c) : IsPullback f g h i := by
  have hs (V n) : IsPullback ((sec V n).map f) ((sec V n).map g) ((sec V n).map h)
      ((sec V n).map i) := by
    refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, w]
    · exact fun x y ⟨h₁, h₂⟩ ↦ inj V n x y h₁ h₂
    · exact fun b c hbc ↦ surj V n b c hbc
  exact ⟨⟨w⟩, ⟨evaluationJointlyReflectsLimits _ fun V ↦ (PullbackCone.isLimitMapConeEquiv _ _).symm
    (evaluationJointlyReflectsLimits _ fun n ↦ (PullbackCone.isLimitMapConeEquiv _ _).symm
      (hs V n).isLimit)⟩⟩

lemma sec_inj {A B C E : SPsh S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ E} {i : C ⟶ E}
    (sq : IsPullback f g h i) (V n) (x y : (A.obj V).obj n)
    (h₁ : (f.app V).app n x = (f.app V).app n y) (h₂ : (g.app V).app n x = (g.app V).app n y) :
    x = y :=
  ((Types.isPullback_iff _ _ _ _).1 (sq.map (sec V n))).2.1 x y ⟨h₁, h₂⟩

lemma sec_surj {A B C E : SPsh S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ E} {i : C ⟶ E}
    (sq : IsPullback f g h i) (V n) (b : (B.obj V).obj n) (c : (C.obj V).obj n)
    (e : (h.app V).app n b = (i.app V).app n c) :
    ∃ a, (f.app V).app n a = b ∧ (g.app V).app n a = c :=
  ((Types.isPullback_iff _ _ _ _).1 (sq.map (sec V n))).2.2 b c e

/-! ## Sections of coproducts -/

section Coproduct

variable {J : Type u} {F : Discrete J ⥤ SPsh S} {c : Cocone F} (hc : IsColimit c)

include hc

lemma coprod_surj (V n) (x : (c.pt.obj V).obj n) :
    ∃ j y, ((c.ι.app j).app V).app n y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (sec V n) hc) x

lemma coprod_inj (V n) {j j' : Discrete J} (y : ((F.obj j).obj V).obj n)
    (y' : ((F.obj j').obj V).obj n)
    (h : ((c.ι.app j).app V).app n y = ((c.ι.app j').app V).app n y') :
    (⟨j, y⟩ : Σ j, ((F.obj j).obj V).obj n) = ⟨j', y'⟩ := by
  let s : Cocone (F ⋙ sec V n) :=
    { pt := Σ j : Discrete J, ((F.obj j).obj V).obj n
      ι := Discrete.natTrans fun j ↦ TypeCat.ofHom fun y ↦ ⟨j, y⟩ }
  have hc' := isColimitOfPreserves (sec V n) hc
  have e (j) (y : ((F.obj j).obj V).obj n) :
      hc'.desc s (((c.ι.app j).app V).app n y) = (⟨j, y⟩ : Σ j, ((F.obj j).obj V).obj n) :=
    ConcreteCategory.congr_hom (hc'.fac s j) y
  rw [← e, ← e, h]

end Coproduct

/-! ## Base changes that are A¹-equivalences -/

variable {M G : SPsh S}

/-- The base change of `m` along `t` is an A¹-equivalence. -/
def BaseEquiv (m : M ⟶ G) {B : SPsh S} (t : B ⟶ G) : Prop :=
  ∀ ⦃P : SPsh S⦄ (a : P ⟶ M) (b : P ⟶ B), IsPullback a b m t → IsA1Equiv b

variable {m : M ⟶ G}

lemma BaseEquiv.of_isPullback {B P : SPsh S} {t : B ⟶ G} {a : P ⟶ M} {b : P ⟶ B}
    (sq : IsPullback a b m t) (h : IsA1Equiv b) : BaseEquiv m t := fun Q a' b' sq' ↦ by
  have e : (sq'.isoIsPullback _ _ sq).hom ≫ b = b' := sq'.isoIsPullback_hom_snd _ _ sq
  rw [← e]
  exact (isA1Equiv_of_isIso _).comp h

lemma BaseEquiv.of_iso {B B' : SPsh S} (e : B ≅ B') {t : B' ⟶ G} (h : BaseEquiv m (e.hom ≫ t)) :
    BaseEquiv m t := fun P a b sq ↦ by
  have sq' : IsPullback a (b ≫ e.inv) m (e.hom ≫ t) :=
    sq.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  exact (isA1Equiv_of_isIso e.inv).of_postcomp (h _ _ sq')

/-- Base changes to a coproduct. -/
lemma BaseEquiv.of_coproduct {J : Type u} {F : Discrete J ⥤ SPsh S} {c : Cocone F}
    (hc : IsColimit c) {t : c.pt ⟶ G} (h : ∀ j, BaseEquiv m (c.ι.app j ≫ t)) :
    BaseEquiv m t := fun P a b sq ↦ by
  let Q (j : J) : SPsh S := pullback b (c.ι.app ⟨j⟩)
  let f (j : J) : Q j ⟶ P := pullback.fst _ _
  let g (j : J) : Q j ⟶ F.obj ⟨j⟩ := pullback.snd _ _
  have sQ (j : J) : IsPullback (f j) (g j) b (c.ι.app ⟨j⟩) := .of_hasPullback _ _
  have hg (j : J) : IsA1Equiv (g j) := h ⟨j⟩ _ _ ((sQ j).paste_horiz sq)
  let l : ∐ Q ⟶ P := Sigma.desc f
  have hQ := coproductIsCoproduct Q
  have hl (j) : Sigma.ι Q j ≫ l = f j := Sigma.ι_comp_desc _ _
  have hl' (V n j) (y : ((Q j).obj V).obj n) :
      (l.app V).app n (((Sigma.ι Q j).app V).app n y) = ((f j).app V).app n y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hl j) V) n) y
  have w (V n j) (y : ((Q j).obj V).obj n) : (b.app V).app n (((f j).app V).app n y) =
      ((c.ι.app ⟨j⟩).app V).app n (((g j).app V).app n y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (sQ j).w V) n) y
  have : IsIso l := isIso_of_bijective l fun V n ↦ by
    constructor
    · intro x x' hx
      obtain ⟨⟨j⟩, y, rfl⟩ := coprod_surj hQ V n x
      obtain ⟨⟨j'⟩, y', rfl⟩ := coprod_surj hQ V n x'
      have hx' : ((f j).app V).app n y = ((f j').app V).app n y' :=
        (hl' V n j y).symm.trans (hx.trans (hl' V n j' y'))
      have hs := coprod_inj hc V n (((g j).app V).app n y) (((g j').app V).app n y')
        ((w V n j y).symm.trans ((congrArg _ hx').trans (w V n j' y')))
      obtain rfl : j = j' := congrArg (fun s ↦ s.1.as) hs
      have hs' := eq_of_heq (Sigma.mk.inj hs).2
      rw [sec_inj (sQ j) V n y y' hx' hs']
    · intro p
      obtain ⟨⟨j⟩, y, hy⟩ := coprod_surj hc V n ((b.app V).app n p)
      obtain ⟨q, hq, -⟩ := sec_surj (sQ j) V n p y hy.symm
      exact ⟨((Sigma.ι Q j).app V).app n q, (hl' V n j q).trans hq⟩
  let k : ∐ (fun j ↦ F.obj ⟨j⟩) ⟶ c.pt := Sigma.desc fun j ↦ c.ι.app ⟨j⟩
  have hF := coproductIsCoproduct fun j ↦ F.obj ⟨j⟩
  have hk (V n j) (y : ((F.obj ⟨j⟩).obj V).obj n) :
      (k.app V).app n (((Sigma.ι (fun j ↦ F.obj ⟨j⟩) j).app V).app n y) =
        ((c.ι.app ⟨j⟩).app V).app n y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (Sigma.ι_comp_desc (fun j ↦ c.ι.app ⟨j⟩) j) V) n) y
  have : IsIso k := isIso_of_bijective k fun V n ↦ by
    constructor
    · intro x x' hx
      obtain ⟨⟨j⟩, y, rfl⟩ := coprod_surj hF V n x
      obtain ⟨⟨j'⟩, y', rfl⟩ := coprod_surj hF V n x'
      have hs := coprod_inj hc V n y y' ((hk V n j y).symm.trans (hx.trans (hk V n j' y')))
      obtain rfl : j = j' := congrArg (fun s ↦ s.1.as) hs
      obtain rfl := eq_of_heq (Sigma.mk.inj hs).2
      rfl
    · intro p
      obtain ⟨⟨j⟩, y, hy⟩ := coprod_surj hc V n p
      exact ⟨_, (hk V n j y).trans hy⟩
  have e : l ≫ b = Limits.Sigma.map g ≫ k := Limits.Sigma.hom_ext _ _ fun j ↦ by
    rw [← Category.assoc, hl, (sQ j).w, ← Category.assoc, Sigma.ι_map, Category.assoc,
      Sigma.ι_comp_desc]
  refine (isA1Equiv_of_isIso l).of_precomp ?_
  rw [e]
  exact (isA1Equiv_sigmaMap hg).comp (isA1Equiv_of_isIso k)

/-- Base changes to a pushout along a monomorphism. -/
lemma BaseEquiv.of_isPushout {A B C D : SPsh S} {i : A ⟶ B} {q : A ⟶ C} {l : B ⟶ D} {r : C ⟶ D}
    (sq : IsPushout i q l r) [Mono i] {t : D ⟶ G} (hA : BaseEquiv m (i ≫ l ≫ t))
    (hB : BaseEquiv m (l ≫ t)) (hC : BaseEquiv m (r ≫ t)) : BaseEquiv m t := fun P a b sP ↦ by
  have sB : IsPullback (pullback.fst b l) (pullback.snd b l) b l := .of_hasPullback _ _
  have sC : IsPullback (pullback.fst b r) (pullback.snd b r) b r := .of_hasPullback _ _
  obtain ⟨W, f', g', αW, h₁, h₂, h₃⟩ :=
    (Adhesive.van_kampen sq).exists_cube_filling sB.flip.flip sC.flip.flip
  have mi (V : (SmFtSite S)ᵒᵖ) : Mono (i.app V) :=
    inferInstanceAs (Mono (((evaluation _ _).obj V).map i))
  have : Mono f' :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms (SPsh S)) h₁.flip ‹Mono i›
  have mf (V : (SmFtSite S)ᵒᵖ) : Mono (f'.app V) :=
    inferInstanceAs (Mono (((evaluation _ _).obj V).map f'))
  have sA : IsPullback (f' ≫ pullback.fst b l) αW b (i ≫ l) := h₁.paste_horiz sB
  have sA' := sA.paste_horiz sP
  rw [Category.assoc] at sA'
  exact isA1Equiv_of_isPushout_of_isPushout h₃ sq mf mi (a := αW) (b := pullback.snd b l)
    (c := pullback.snd b r) (hA _ _ sA') (hB _ _ (sB.paste_horiz sP)) (hC _ _ (sC.paste_horiz sP))
    h₁.w h₂.w
    sB.w sC.w

/-! ## Base changes to cells -/

/-- A section of `y U ⊗ K`. -/
def cellSec {U : SmFtSite S} {K : SSet.{u}} {V : (SmFtSite S)ᵒᵖ} {k : SimplexCategoryᵒᵖ}
    (x : (yoneda.obj U).obj V) (σ : K.obj k) :
    (((rep S).obj U ⊗ (const S).obj K).obj V).obj k := (x, σ)

/-- A point of a discrete presheaf over `y U ⊗ Δ[n]` comes from `y U`. -/
lemma exists_of_cell {G : Pts S} (U : SmFtSite S) (n : ℕ)
    (t : (rep S).obj U ⊗ (const S).obj Δ[n] ⟶ dis.obj G) :
    ∃ t' : yoneda.obj U ⟶ G, t = CartesianMonoidalCategory.fst _ _ ≫ dis.map t' := by
  let N : SimplexCategoryᵒᵖ := op (SimplexCategory.mk n)
  let o : (Δ[n] : SSet.{u}).obj N := stdSimplex.objEquiv.symm (𝟙 _)
  let t' : yoneda.obj U ⟶ G :=
    { app V := TypeCat.ofHom fun x ↦ (t.app V).app N (cellSec x o)
      naturality V W f := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality f) N)
          (cellSec (K := Δ[n]) x o)
        exact h }
  refine ⟨t', NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun k ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_))⟩
  let s : N ⟶ k := (stdSimplex.objEquiv x.2).op
  have hs : (Δ[n] : SSet.{u}).map s o = x.2 :=
    stdSimplex.objEquiv.injective (Category.comp_id s.unop)
  have h : (t.app V).app k (cellSec x.1 ((Δ[n] : SSet.{u}).map s o)) =
      (t.app V).app N (cellSec x.1 o) :=
    by
      have h' := ConcreteCategory.congr_hom ((t.app V).naturality s) (cellSec (K := Δ[n]) x.1 o)
      exact h'
  rw [hs] at h
  exact h

/-- Tensors with a constant simplicial set on the right. -/
lemma isA1Equiv_whiskerRight_const {A B : SPsh S} {f : A ⟶ B} (h : IsA1Equiv f) (K : SSet.{u}) :
    IsA1Equiv (f ▷ (const S).obj K) := by
  let e (A : SPsh S) : ((tensorBifunctor S).obj K).obj A ⟶ A ⊗ (const S).obj K :=
    { app V := (β_ K (A.obj V)).hom
      naturality V W g := (BraidedCategory.braiding_naturality_right K (A.map g)) }
  have he (A : SPsh S) : IsIso (e A) := by
    have (V : (SmFtSite S)ᵒᵖ) : IsIso ((e A).app V) :=
      inferInstanceAs (IsIso (β_ K (A.obj V)).hom)
    exact NatIso.isIso_of_isIso_app _
  refine (isA1Equiv_of_isIso (e A)).of_precomp ?_
  have w : e A ≫ f ▷ (const S).obj K = ((tensorBifunctor S).obj K).map f ≫ e B :=
    NatTrans.ext (funext fun V ↦ (BraidedCategory.braiding_naturality_right K (f.app V)).symm)
  rw [w]
  exact (isA1Equiv_tensor K h).comp (isA1Equiv_of_isIso (e B))

/-- The hypothesis: base changes to representable presheaves are A¹-equivalences. -/
def RepEquiv {M G : Pts S} (m : M ⟶ G) : Prop :=
  ∀ (U : SmFtSite S) (t : yoneda.obj U ⟶ G) ⦃P : Pts S⦄ (a : P ⟶ M) (b : P ⟶ yoneda.obj U),
    IsPullback a b m t → IsA1Equiv (dis.map b)

variable {M G : Pts S} {m : M ⟶ G}

lemma RepEquiv.baseEquiv_fst (h : RepEquiv m) (U : SmFtSite S) (K : SSet.{u})
    (t : yoneda.obj U ⟶ G) : BaseEquiv (dis.map m)
      ((CartesianMonoidalCategory.fst ((rep S).obj U) ((const S).obj K)) ≫ dis.map t) := by
  have sq : IsPullback (pullback.fst m t) (pullback.snd m t) m t := .of_hasPullback _ _
  have e (V) (x : (pullback m t).obj V) : m.app V ((pullback.fst m t).app V x) =
      t.app V ((pullback.snd m t).app V x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w V) x
  have sq' (V) := (Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj V))
  refine BaseEquiv.of_isPullback (P := dis.obj (pullback m t) ⊗ (const S).obj K)
    (a := CartesianMonoidalCategory.fst _ _ ≫ dis.map (pullback.fst m t))
    (b := dis.map (pullback.snd m t) ▷ (const S).obj K) (isPullback_of_sec ?_ ?_ ?_)
    (isA1Equiv_whiskerRight_const (h U t _ _ sq) K)
  · exact NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ e V x.1))
  · intro V n x y h₁ h₂
    have h₃ : (((pullback.snd m t).app V x.1, x.2) : (yoneda.obj U).obj V × K.obj n) =
        ((pullback.snd m t).app V y.1, y.2) := h₂
    exact Prod.ext ((sq' V).2.1 x.1 y.1 ⟨h₁, (Prod.mk.inj h₃).1⟩) (Prod.mk.inj h₃).2
  · intro V n b c hbc
    obtain ⟨x, hx, hx'⟩ := (sq' V).2.2 b c.1 hbc
    exact ⟨(x, c.2), hx, Prod.ext hx' rfl⟩

lemma RepEquiv.of_cells (h : RepEquiv m) {A B : SPsh S} {f : A ⟶ B} (hf : cells S f)
    (t : B ⟶ dis.obj G) :
    BaseEquiv (dis.map m) t ∧ BaseEquiv (dis.map m) (f ≫ t) := by
  obtain ⟨U, n⟩ := hf
  obtain ⟨t', rfl⟩ := exists_of_cell _ n t
  exact ⟨h.baseEquiv_fst _ _ t', h.baseEquiv_fst _ (∂Δ[n] : SSet.{u}) t'⟩

lemma RepEquiv.of_coproducts (h : RepEquiv m) {A B : SPsh S} {f : A ⟶ B}
    (hf : MorphismProperty.coproducts.{u} (cells S) f) (t : B ⟶ dis.obj G) :
    BaseEquiv (dis.map m) t ∧ BaseEquiv (dis.map m) (f ≫ t) := by
  obtain ⟨J, hf⟩ := (MorphismProperty.coproducts_iff _ _).1 hf
  obtain ⟨X₁, X₂, c₁, c₂, h₁, h₂, φ, hφ⟩ := hf
  refine ⟨.of_coproduct h₂ fun j ↦ (h.of_cells (hφ j) _).1, .of_coproduct h₁ fun j ↦ ?_⟩
  rw [← Category.assoc, h₁.fac]
  have := (h.of_cells (hφ j) (c₂.ι.app j ≫ t)).2
  rwa [← Category.assoc] at this

/-- Cells are injective on sections. -/
lemma injective_of_cells {A B : SPsh S} {f : A ⟶ B} (hf : cells S f) (V n) :
    Function.Injective ((f.app V).app n) := by
  obtain ⟨U, k⟩ := hf
  intro x y hxy
  have h : ((x.1, x.2.1) : (yoneda.obj ((SmFtSite.sk S).obj U)).obj V × (Δ[k] : SSet.{u}).obj n) =
      (y.1, y.2.1) := hxy
  exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)

/-- Coproducts of cells are injective on sections. -/
lemma injective_of_coproducts {A B : SPsh S} {f : A ⟶ B}
    (hf : MorphismProperty.coproducts.{u} (cells S) f) (V n) :
    Function.Injective ((f.app V).app n) := by
  obtain ⟨J, hf⟩ := (MorphismProperty.coproducts_iff _ _).1 hf
  obtain ⟨X₁, X₂, c₁, c₂, h₁, h₂, φ, hφ⟩ := hf
  have e (j) (y : ((X₁.obj j).obj V).obj n) :
      ((h₁.desc (Cocone.mk _ (φ ≫ c₂.ι))).app V).app n (((c₁.ι.app j).app V).app n y) =
        ((c₂.ι.app j).app V).app n (((φ.app j).app V).app n y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (h₁.fac (Cocone.mk _ (φ ≫ c₂.ι)) j) V) n) y
  have hi (j) : Function.Injective (((φ.app j).app V).app n) := injective_of_cells (hφ j) V n
  intro x x' hx
  obtain ⟨j, y, rfl⟩ := coprod_surj h₁ V n x
  obtain ⟨j', y', rfl⟩ := coprod_surj h₁ V n x'
  have hs := coprod_inj h₂ V n _ _ ((e j y).symm.trans (hx.trans (e j' y')))
  obtain rfl : j = j' := congrArg (fun s ↦ s.1) hs
  rw [hi j (eq_of_heq (Sigma.mk.inj hs).2)]

/-- *A¹-equivalences are detected on representable presheaves.* -/
theorem isA1Equiv_of_rep (h : RepEquiv m) : IsA1Equiv (dis.map m) := by
  obtain ⟨Z, z, hz, ⟨c⟩⟩ := exists_resolution (dis.obj G)
  -- the transition maps
  have hstep (n : ℕ) : (MorphismProperty.coproducts.{u} (cells S)).pushouts
      (c.F.map (homOfLE (Nat.le_succ n))) := c.map_mem n (not_isMax n)
  have hinj (n : ℕ) (V k) :
      Function.Injective (((c.F.map (homOfLE (Nat.le_succ n))).app V).app k) := by
    obtain ⟨A, B, i, q, l, hi, sq⟩ := hstep n
    have : Mono (((sec V k)).map i) := (mono_iff_injective _).2 (injective_of_coproducts hi V k)
    exact (mono_iff_injective _).1
      (Adhesive.mono_of_isPushout_of_mono_right (sq.map (sec V k)))
  have hinj' (n k : ℕ) (hk : n ≤ k) (V j) :
      Function.Injective (((c.F.map (homOfLE hk)).app V).app j) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show homOfLE le_rfl = 𝟙 n from rfl, c.F.map_id]
      exact Function.injective_id
    | succ k hk ih =>
      rw [show homOfLE (hk.trans (Nat.le_succ k)) = homOfLE hk ≫ homOfLE (Nat.le_succ k) from rfl,
        c.F.map_comp]
      exact (hinj k V j).comp ih
  have hι (n : ℕ) (V j) : Function.Injective (((c.incl.app n).app V).app j) := by
    intro x y hxy
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (sec V j) c.isColimit) x y).1 hxy
    exact hinj' n k (leOfHom f) V j hf
  -- the stages
  have hQ (n : ℕ) (t : c.F.obj n ⟶ dis.obj G) : BaseEquiv (dis.map m) t := by
    induction n with
    | zero =>
      have h0 : IsInitial (c.F.obj 0) := initialIsInitial.ofIso c.isoBot.symm
      intro P a b _
      have : IsIso b := isIso_of_bijective b fun V k ↦ by
        have he : IsEmpty (((c.F.obj 0).obj V).obj k) :=
          (Types.initial_iff_empty _).1 ⟨h0.isInitialObj (sec V k) _⟩
        exact ⟨fun x ↦ (he.false ((b.app V).app k x)).elim, fun y ↦ (he.false y).elim⟩
      exact isA1Equiv_of_isIso b
    | succ n ih =>
      obtain ⟨A, B, i, q, l, hi, sq⟩ := hstep n
      have : Mono i := by
        have hV (V : (SmFtSite S)ᵒᵖ) : Mono (i.app V) := by
          have hk (k : SimplexCategoryᵒᵖ) : Mono ((i.app V).app k) :=
            (mono_iff_injective _).2 (injective_of_coproducts hi V k)
          exact NatTrans.mono_of_mono_app _
        exact NatTrans.mono_of_mono_app _
      have hB := h.of_coproducts hi (l ≫ t)
      exact BaseEquiv.of_isPushout sq.flip hB.2 hB.1 (ih _)
  -- the parts of `Z`
  let H (n : ℕ) : SPart Z := SPart.range (c.incl.app n)
  have w (n : ℕ) : c.F.map (homOfLE (Nat.le_succ n)) ≫ c.incl.app (n + 1) = c.incl.app n :=
    (c.incl.naturality _).trans (Category.comp_id _)
  have sq : IsPullback (pullback.fst (dis.map m) z) (pullback.snd (dis.map m) z) (dis.map m) z :=
    .of_hasPullback _ _
  have h₁ : IsA1Equiv (pullback.snd (dis.map m) z) := by
    refine isA1Equiv_of_exhaustion _ H (fun n V k y hy ↦ ?_) (fun V k y ↦ ?_) fun n ↦ ?_
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨((c.F.map (homOfLE (Nat.le_succ n))).app V).app k x,
        ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (w n) V) k) x⟩
    · obtain ⟨n, x, hx⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (sec V k) c.isColimit) y
      exact ⟨n, x, hx⟩
    · let r : c.F.obj n ⟶ (H n).pre :=
        { app V := Subcomplex.toRange ((c.incl.app n).app V)
          naturality V V' f := NatTrans.ext (funext fun k ↦
            ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app ((c.incl.app n).naturality f) k) x)) }
      have hr : IsIso r := isIso_of_bijective r fun V k ↦ by
        refine ⟨fun x y hxy ↦ hι n V k (congrArg Subtype.val hxy), ?_⟩
        rintro ⟨_, x, rfl⟩
        exact ⟨x, rfl⟩
      have hb : BaseEquiv (dis.map m) ((H n).ι ≫ z) := .of_iso (asIso r) (hQ n _)
      refine hb (((H n).comap (pullback.snd (dis.map m) z)).ι ≫ pullback.fst (dis.map m) z) _
        (IsPullback.paste_horiz (isPullback_of_sec rfl ?_ ?_) sq)
      · exact fun V k x y hxy _ ↦ Subtype.ext hxy
      · intro V k b c' hbc
        refine ⟨⟨b, ?_⟩, rfl, Subtype.ext hbc⟩
        change ((pullback.snd (dis.map m) z).app V).app k b ∈ ((H n).obj V).obj k
        rw [show ((pullback.snd (dis.map m) z).app V).app k b = c'.1 from hbc]
        exact c'.2
  have tr {X Y : SPsh S} {p : X ⟶ Y} (hp : objectwiseTrivialFibrations S p) : IsA1Equiv p :=
    isA1Equiv_of_objectwise p fun V ↦ isWeakHomotopyEquivalence_of_rlp_monomorphisms (hp V)
  have h₂ : IsA1Equiv (pullback.fst (dis.map m) z) := tr fun V ↦
    MorphismProperty.of_isPullback (sq.map ((evaluation _ _).obj V)).flip (hz V)
  refine h₂.of_precomp ?_
  rw [sq.w]
  exact h₁.comp (tr hz)

end AtlasOfSpheres.SPsh

end
