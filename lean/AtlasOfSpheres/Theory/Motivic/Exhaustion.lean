import AtlasOfSpheres.Theory.Motivic.A1Closure

/-!
# A¹-equivalences along an exhaustion of the target

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `isA1Equiv_of_exhaustion`. Let `g : X ⟶ Y` be a map of simplicial presheaves and
`H 0 ≤ H 1 ≤ ⋯` parts of `Y` with union `Y`. If the restriction of `g` to the part over each `H n`
is an A¹-equivalence, so is `g`.

The map is factored as a monomorphism `X ⟶ E` and an objectwise trivial fibration. The parts
`X ∪ E|_{H n}` of `E` exhaust `E`, and each contains `X` by an A¹-equivalence.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet

noncomputable section

namespace AtlasOfSpheres.SPsh

variable {S : Scheme.{u}}

/-- A map of simplicial presheaves that is bijective on all sections is an isomorphism. -/
lemma isIso_of_bijective {X Y : SPsh S} (f : X ⟶ Y)
    (h : ∀ V n, Function.Bijective ((f.app V).app n)) : IsIso f := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso (f.app V) := by
    have (n : SimplexCategoryᵒᵖ) : IsIso ((f.app V).app n) := (isIso_iff_bijective _).2 (h V n)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A part of a simplicial presheaf: subcomplexes, stable under restriction. -/
structure SPart (Y : SPsh S) where
  /-- The subcomplexes. -/
  obj : ∀ V, (Y.obj V).Subcomplex
  map : ∀ {V W} (f : V ⟶ W), obj V ≤ (obj W).preimage (Y.map f)

namespace SPart

variable {X Y : SPsh S}

/-- The simplicial presheaf of a part. -/
def pre (P : SPart Y) : SPsh S where
  obj V := (P.obj V : SSet.{u})
  map f :=
    { app n := TypeCat.ofHom fun x ↦ ⟨(Y.map f).app n x.1, P.map f n x.2⟩
      naturality _ _ a := ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom ((Y.map f).naturality a) x.1) }
  map_id V := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id V) n) x.1))
  map_comp f g := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp f g) n) x.1))

/-- The inclusion of a part. -/
def ι (P : SPart Y) : P.pre ⟶ Y where
  app V := (P.obj V).ι
  naturality _ _ _ := rfl

/-- The inclusion of a part in a larger one. -/
def incl {P Q : SPart Y} (h : ∀ V, P.obj V ≤ Q.obj V) : P.pre ⟶ Q.pre where
  app V := Subcomplex.homOfLE (h V)
  naturality _ _ _ := rfl

lemma mono_incl {P Q : SPart Y} (h : ∀ V, P.obj V ≤ Q.obj V) (V : (SmFtSite S)ᵒᵖ) :
    Mono ((incl h).app V) :=
  inferInstanceAs (Mono (Subcomplex.homOfLE (h V)))

/-- The inverse image of a part. -/
def comap (P : SPart Y) (g : X ⟶ Y) : SPart X where
  obj V := (P.obj V).preimage (g.app V)
  map {V W} f n x hx := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) n) x
    change (g.app W).app n ((X.map f).app n x) ∈ (P.obj W).obj n
    rw [show (g.app W).app n ((X.map f).app n x) = (Y.map f).app n ((g.app V).app n x) from h]
    exact P.map f n hx

/-- The restriction of a map to the part over a part of the target. -/
def restr (P : SPart Y) (g : X ⟶ Y) : (P.comap g).pre ⟶ P.pre where
  app V := (P.obj V).fromPreimage (g.app V)
  naturality _ _ f := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) n) x.1))

/-- The union of two parts. -/
def sup (P Q : SPart Y) : SPart Y where
  obj V := P.obj V ⊔ Q.obj V
  map f := sup_le_sup (P.map f) (Q.map f)

/-- The intersection of two parts. -/
def inf (P Q : SPart Y) : SPart Y where
  obj V := P.obj V ⊓ Q.obj V
  map f := inf_le_inf (P.map f) (Q.map f)

/-- The image of a map. -/
def range (g : X ⟶ Y) : SPart Y where
  obj V := Subcomplex.range (g.app V)
  map {V W} f n y hy := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨(X.map f).app n x, ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) n) x⟩

/-- A union is a pushout along the intersection. -/
lemma isPushout (P Q : SPart Y) : IsPushout
    (incl (P := P.inf Q) (Q := P) fun _ ↦ inf_le_left)
    (incl (P := P.inf Q) (Q := Q) fun _ ↦ inf_le_right)
    (incl (P := P) (Q := P.sup Q) fun _ ↦ le_sup_left)
    (incl (P := Q) (Q := P.sup Q) fun _ ↦ le_sup_right) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun V ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).invFun
      (Subcomplex.BicartSq.isPushout (A₁ := P.obj V ⊓ Q.obj V) (A₂ := P.obj V) (A₃ := Q.obj V)
        (A₄ := P.obj V ⊔ Q.obj V) ⟨rfl, rfl⟩).isColimit⟩

section Union

variable (H : ℕ → SPart Y) (hH : ∀ n V, (H n).obj V ≤ (H (n + 1)).obj V)

/-- The sequence of the parts of an exhaustion. -/
abbrev seq : ℕ ⥤ SPsh S := Functor.ofSequence fun n ↦ incl (P := H n) (Q := H (n + 1)) (hH n)

/-- The cocone of an exhaustion. -/
def cocone : Cocone (seq H hH) where
  pt := Y
  ι := NatTrans.ofSequence (fun n ↦ (H n).ι) fun n ↦ by
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl

/-- A presheaf is the colimit of an exhaustion. -/
def isColimitCocone (hs : ∀ V n (y : (Y.obj V).obj n), ∃ k, y ∈ ((H k).obj V).obj n) :
    IsColimit (cocone H hH) :=
  evaluationJointlyReflectsColimits _ fun V ↦ evaluationJointlyReflectsColimits _ fun n ↦
    Types.FilteredColimit.isColimitOf' _ _
      (fun y ↦ by
        obtain ⟨k, hk⟩ := hs V n y
        exact ⟨k, ⟨y, hk⟩, rfl⟩)
      fun i x y h ↦ ⟨i, 𝟙 i, by rw [show x = y from Subtype.ext h]⟩

end Union

/-- The restriction of an objectwise trivial fibration is one. -/
lemma trivialFibration_restr (P : SPart Y) {g : X ⟶ Y} (hg : objectwiseTrivialFibrations S g) :
    objectwiseTrivialFibrations S (P.restr g) := by
  intro V A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := hg V i hi
  have sq' : CommSq (a ≫ ((P.comap g).obj V).ι) i (g.app V) (b ≫ (P.obj V).ι) := ⟨
    congrArg (fun t : A ⟶ (P.obj V : SSet.{u}) ↦ t ≫ (P.obj V).ι) sq.w⟩
  have hl (n) (x : B.obj n) : (g.app V).app n (sq'.lift.app n x) = (b.app n x).1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right n) x
  let l : B ⟶ ((P.comap g).obj V : SSet.{u}) := Subcomplex.lift sq'.lift (by
    rintro n _ ⟨x, rfl⟩
    change (g.app V).app n (sq'.lift.app n x) ∈ (P.obj V).obj n
    rw [hl]
    exact (b.app n x).2)
  refine ⟨⟨l, ?_, ?_⟩⟩
  · exact (cancel_mono ((P.comap g).obj V).ι).1 sq'.fac_left
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (hl n x))

end SPart

/-- A map factors as a monomorphism and an objectwise trivial fibration. -/
lemma exists_mono_trivialFibration {X Y : SPsh S} (g : X ⟶ Y) :
    ∃ (E : SPsh S) (i : X ⟶ E) (p : E ⟶ Y), i ≫ p = g ∧ (∀ V, Mono (i.app V)) ∧
      objectwiseTrivialFibrations S p := by
  let d := MorphismProperty.functorialFactorizationData (MorphismProperty.monomorphisms SSet.{u})
    modelCategoryQuillen.I.{u}.rlp
  let a : (SmFtSite S)ᵒᵖ ⥤ Arrow SSet.{u} :=
    { obj V := Arrow.mk (g.app V)
      map f := Arrow.homMk (X.map f) (Y.map f) (g.naturality f) }
  refine ⟨a ⋙ d.Z, { app V := d.i.app (a.obj V), naturality V W f := d.i.naturality (a.map f) },
    { app V := d.p.app (a.obj V), naturality V W f := d.p.naturality (a.map f) }, ?_, ?_, ?_⟩
  · exact NatTrans.ext (funext fun V ↦ d.fac_app)
  · exact fun V ↦ d.hi (a.obj V)
  · intro V
    rw [SSet.rlp_monomorphisms]
    exact d.hp (a.obj V)

/-- *A¹-equivalences along an exhaustion*: a map to `Y` that restricts to an A¹-equivalence over
each of the parts `H 0 ≤ H 1 ≤ ⋯` with union `Y` is an A¹-equivalence. -/
theorem isA1Equiv_of_exhaustion {X Y : SPsh S} (g : X ⟶ Y) (H : ℕ → SPart Y)
    (hH : ∀ n V, (H n).obj V ≤ (H (n + 1)).obj V)
    (hs : ∀ V n (y : (Y.obj V).obj n), ∃ k, y ∈ ((H k).obj V).obj n)
    (h : ∀ n, IsA1Equiv ((H n).restr g)) : IsA1Equiv g := by
  obtain ⟨E, i, p, rfl, hi, hp⟩ := exists_mono_trivialFibration g
  have inj (V n) : Function.Injective ((i.app V).app n) := by
    have := hi V
    exact (mono_iff_injective _).1 inferInstance
  let N : SPart E := SPart.range i
  let K (n : ℕ) : SPart E := (H n).comap p
  let W (n : ℕ) : SPart E := N.sup (K n)
  have hW (n : ℕ) (V : (SmFtSite S)ᵒᵖ) : (W n).obj V ≤ (W (n + 1)).obj V :=
    sup_le_sup le_rfl (Subcomplex.preimage_monotone _ (hH n V))
  -- the part of `X` over `H n` in the part of `E` over `H n`
  have hNK (n : ℕ) : IsA1Equiv
      (SPart.incl (P := N.inf (K n)) (Q := K n) fun _ ↦ inf_le_right) := by
    let e : ((H n).comap (i ≫ p)).pre ⟶ (N.inf (K n)).pre :=
      { app V := { app m := TypeCat.ofHom fun x ↦ ⟨(i.app V).app m x.1, ⟨x.1, rfl⟩, x.2⟩
                   naturality m m' a := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
                    (ConcreteCategory.congr_hom ((i.app V).naturality a) x.1) }
        naturality V V' f := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality f) m) x.1)) }
    have he : IsIso e := isIso_of_bijective e fun V m ↦ by
      refine ⟨fun x y hxy ↦ Subtype.ext (inj V m (congrArg Subtype.val hxy)), ?_⟩
      rintro ⟨_, ⟨x, rfl⟩, hx⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have h₁ : IsA1Equiv ((H n).restr p) := isA1Equiv_of_objectwise _ fun V ↦
      isWeakHomotopyEquivalence_of_rlp_monomorphisms ((H n).trivialFibration_restr hp V)
    have h₂ : IsA1Equiv (e ≫ SPart.incl (P := N.inf (K n)) (Q := K n) fun _ ↦ inf_le_right) :=
      h₁.of_postcomp (h n)
    exact (isA1Equiv_of_isIso e).of_precomp h₂
  have hN (n : ℕ) : IsA1Equiv (SPart.incl (P := N) (Q := W n) fun _ ↦ le_sup_left) :=
    isA1Equiv_of_isPushout (N.isPushout (K n)) (SPart.mono_incl _) (hNK n)
  have hW' (n : ℕ) : IsA1Equiv (SPart.incl (P := W n) (Q := W (n + 1)) (hW n)) :=
    (hN n).of_precomp (hN (n + 1))
  have hW₀ : IsA1Equiv (W 0).ι := isA1Equiv_ι_zero _ (fun n ↦ SPart.mono_incl (hW n)) hW'
    (SPart.isColimitCocone W hW fun V n y ↦ by
      obtain ⟨k, hk⟩ := hs V n ((p.app V).app n y)
      exact ⟨k, Or.inr hk⟩)
  have hNι : IsA1Equiv N.ι := (hN 0).comp hW₀
  let r : X ⟶ N.pre :=
    { app V := Subcomplex.toRange (i.app V)
      naturality V V' f := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality f) m) x)) }
  have hr : IsIso r := isIso_of_bijective r fun V m ↦ by
    refine ⟨fun x y hxy ↦ inj V m (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hi' : IsA1Equiv i := (isA1Equiv_of_isIso r).comp hNι
  exact hi'.comp (isA1Equiv_of_objectwise p fun V ↦
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (hp V))

end AtlasOfSpheres.SPsh

end
