import AtlasOfSpheres.Theory.Motivic.MotivicExcision
import AtlasOfSpheres.Theory.Motivic.MotivicSpace
import AtlasOfSpheres.Theory.Simplicial.CircleSmash

/-!
# The join of two pointed presheaves is the suspension of their smash product

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For pointed presheaves of sets `A` and `B` on smooth schemes:

* `join A B` is the double mapping cylinder of `A ← A × B → B`, written as the triples
  `(a, b, s)` of `A × B × Δ[1]` with `b` the base point at one end of `Δ[1]` and `a` the base point
  at the other;
* `join.collapse A B : join A B ⟶ S¹ ∧ (A ∧ B)` is `(a, b, s) ↦ (s, a ∧ b)`;
* `join.isA1Equiv_collapse`: **the collapse is an A¹-equivalence.**

The proof: the collapse pushes out the subpresheaf `{a = * or b = *}` to the point. That
subpresheaf is the union of two cones, on `A` and on `B`, glued along an interval, so it is
contractible; and a cobase change of a contraction along a monomorphism is an A¹-equivalence.

## Generality

Every base scheme.

## References

None was read for this file; the statement is classical.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti
open AlgebraicGeometry SSet

noncomputable section

namespace AtlasOfSpheres

open SPsh

variable {S : Scheme.{u}}

namespace Join

/-- The simplex of `Δ[1]` is constant at the vertex `i`. -/
abbrev IsAt {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj n) (i : Fin 2) : Prop :=
  s = SSet.stdSimplex.const 1 i n

lemma isAt_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {s : (Δ[1] : SSet.{u}).obj n} {i : Fin 2}
    (h : IsAt s i) : IsAt ((Δ[1] : SSet.{u}).map θ s) i := by
  subst h
  rfl

lemma not_isAt_both {n : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{u}).obj n} (h₀ : IsAt s 0)
    (h₁ : IsAt s 1) : False := by
  have h := congrArg (fun t : (Δ[1] : SSet.{u}).obj n ↦
    SSet.stdSimplex.objEquiv t 0) (h₀.symm.trans h₁)
  exact absurd h (by decide : ¬(0 : Fin 2) = 1)

variable (A B : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u})

/-- The base point of `A` is preserved. -/
lemma map_point {V W : (SmFtSite S)ᵒᵖ} (f : V ⟶ W) : (A.map f).toFun (A.obj V).point =
    (A.obj W).point :=
  (A.map f).map_point

/-- The `n`-simplices of the join at `V`: `b` is trivial at the end `0`, `a` at the end `1`. -/
def Simplices (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) : Type u :=
  {x : (A.obj V).X × (B.obj V).X × (Δ[1] : SSet.{u}).obj n //
    (IsAt x.2.2 0 → x.2.1 = (B.obj V).point) ∧ (IsAt x.2.2 1 → x.1 = (A.obj V).point)}

variable {A B}

lemma Simplices.ext {V n} {x y : Simplices A B V n} (ha : x.1.1 = y.1.1) (hb : x.1.2.1 = y.1.2.1)
    (hs : x.1.2.2 = y.1.2.2) : x = y :=
  Subtype.ext (Prod.ext ha (Prod.ext hb hs))

open Classical in
/-- The simplex of the join with coordinates `a`, `b`, `s`: at an end of the interval the
coordinate that does not live there is forgotten. -/
def mk {V n} (a : (A.obj V).X) (b : (B.obj V).X) (s : (Δ[1] : SSet.{u}).obj n) :
    Simplices A B V n :=
  ⟨(if IsAt s 1 then (A.obj V).point else a, if IsAt s 0 then (B.obj V).point else b, s),
    fun h ↦ ite_eq_left h, fun h ↦ ite_eq_left h⟩

lemma mk_map_fst {V W n} (f : V ⟶ W) (a : (A.obj V).X) (b : (B.obj V).X)
    (t : (Δ[1] : SSet.{u}).obj n) :
    (mk (A := A) (B := B) (V := W) ((A.map f).toFun a) ((B.map f).toFun b) t).1.1 =
      (A.map f).toFun (mk (A := A) (B := B) (V := V) a b t).1.1 := by
  dsimp only [mk]
  split_ifs
  exacts [(map_point A f).symm, rfl]

lemma mk_map_snd {V W n} (f : V ⟶ W) (a : (A.obj V).X) (b : (B.obj V).X)
    (t : (Δ[1] : SSet.{u}).obj n) :
    (mk (A := A) (B := B) (V := W) ((A.map f).toFun a) ((B.map f).toFun b) t).1.2.1 =
      (B.map f).toFun (mk (A := A) (B := B) (V := V) a b t).1.2.1 := by
  dsimp only [mk]
  split_ifs
  exacts [(map_point B f).symm, rfl]

variable (A B)

/-- The join, at one scheme. -/
def obj (V : (SmFtSite S)ᵒᵖ) : SSet.{u} where
  obj n := Simplices A B V n
  map θ := TypeCat.ofHom fun x ↦ mk x.1.1 x.1.2.1 ((Δ[1] : SSet.{u}).map θ x.1.2.2)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x : Simplices A B V n ↦ ?_
    change mk x.1.1 x.1.2.1 ((Δ[1] : SSet.{u}).map (𝟙 n) x.1.2.2) = x
    rw [show (Δ[1] : SSet.{u}).map (𝟙 n) x.1.2.2 = x.1.2.2 from
      ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_id n) _]
    refine Simplices.ext ?_ ?_ rfl
    · dsimp only [mk]
      split_ifs with h
      exacts [(x.2.2 h).symm, rfl]
    · dsimp only [mk]
      split_ifs with h
      exacts [(x.2.1 h).symm, rfl]
  map_comp {n m k} θ η := by
    refine ConcreteCategory.hom_ext _ _ fun x : Simplices A B V n ↦ ?_
    change mk x.1.1 x.1.2.1 ((Δ[1] : SSet.{u}).map (θ ≫ η) x.1.2.2) =
      mk (mk (A := A) (B := B) (V := V) x.1.1 x.1.2.1 ((Δ[1] : SSet.{u}).map θ x.1.2.2)).1.1
        (mk (A := A) (B := B) (V := V) x.1.1 x.1.2.1 ((Δ[1] : SSet.{u}).map θ x.1.2.2)).1.2.1
        ((Δ[1] : SSet.{u}).map η ((Δ[1] : SSet.{u}).map θ x.1.2.2))
    rw [show (Δ[1] : SSet.{u}).map (θ ≫ η) x.1.2.2 =
        (Δ[1] : SSet.{u}).map η ((Δ[1] : SSet.{u}).map θ x.1.2.2) from
      ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_comp θ η) _]
    refine Simplices.ext ?_ ?_ rfl
    · dsimp only [mk]
      split_ifs with h h' <;> first | rfl | exact (h (isAt_map η h')).elim
    · dsimp only [mk]
      split_ifs with h h' <;> first | rfl | exact (h (isAt_map η h')).elim

/-- **The join** of two pointed presheaves of sets, as a simplicial presheaf. -/
def join : SPsh S where
  obj V := obj A B V
  map {V W} f :=
    { app := fun n ↦ TypeCat.ofHom fun x : Simplices A B V n ↦
        (⟨((A.map f).toFun x.1.1, (B.map f).toFun x.1.2.1, x.1.2.2),
          fun h ↦ (congrArg (B.map f).toFun (x.2.1 h)).trans (map_point B f),
          fun h ↦ (congrArg (A.map f).toFun (x.2.2 h)).trans (map_point A f)⟩ : Simplices A B W n)
      naturality := fun n m θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x : Simplices A B V n ↦ ?_
        exact Simplices.ext (mk_map_fst f x.1.1 x.1.2.1 _).symm
          (mk_map_snd f x.1.1 x.1.2.1 _).symm rfl }
  map_id V := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine Simplices.ext ?_ ?_ rfl
    · exact congrArg (fun g : A.obj V ⟶ A.obj V ↦ g.toFun x.1.1) (A.map_id V)
    · exact congrArg (fun g : B.obj V ⟶ B.obj V ↦ g.toFun x.1.2.1) (B.map_id V)
  map_comp f g := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine Simplices.ext ?_ ?_ rfl
    · exact congrArg (fun h : A.obj _ ⟶ A.obj _ ↦ h.toFun x.1.1) (A.map_comp f g)
    · exact congrArg (fun h : B.obj _ ⟶ B.obj _ ↦ h.toFun x.1.2.1) (B.map_comp f g)

/-! ### Subpresheaves of the join -/

/-- A property of the simplices of the join that faces, degeneracies and restrictions keep. -/
structure IsStable (p : ∀ (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ), Simplices A B V n → Prop) :
    Prop where
  face : ∀ V {n m} (θ : n ⟶ m) x, p V n x → p V m ((obj A B V).map θ x)
  restrict : ∀ {V W} (f : V ⟶ W) n x, p V n x → p W n (((join A B).map f).app n x)

variable {A B}
variable {p : ∀ (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ), Simplices A B V n → Prop}

/-- The subpresheaf of the join of a stable property. -/
def sub (h : IsStable A B p) : SPsh S where
  obj V :=
    { obj := fun n ↦ {x : Simplices A B V n // p V n x}
      map := fun θ ↦ TypeCat.ofHom fun x ↦ ⟨(obj A B V).map θ x.1, h.face V θ x.1 x.2⟩
      map_id := fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom ((obj A B V).map_id n) x.1)
      map_comp := fun θ η ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom ((obj A B V).map_comp θ η) x.1) }
  map {V W} f :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        ⟨((join A B).map f).app n x.1, h.restrict f n x.1 x.2⟩
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom (((join A B).map f).naturality θ) x.1) }
  map_id V := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app ((join A B).map_id V) n) x.1))
  map_comp f g := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((join A B).map_comp f g) n) x.1))

/-- The inclusion of a subpresheaf of the join. -/
def subι (h : IsStable A B p) : sub h ⟶ join A B where
  app V := { app := fun _ ↦ TypeCat.ofHom Subtype.val }

/-- The inclusion of one subpresheaf of the join in a larger one. -/
def subMap {q : ∀ (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ), Simplices A B V n → Prop}
    (h : IsStable A B p) (k : IsStable A B q) (hpq : ∀ V n x, p V n x → q V n x) :
    sub h ⟶ sub k where
  app V := { app := fun n ↦ TypeCat.ofHom fun x ↦ ⟨x.1, hpq V n x.1 x.2⟩ }

lemma mono_subMap {q : ∀ (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ), Simplices A B V n → Prop}
    (h : IsStable A B p) (k : IsStable A B q) (hpq : ∀ V n x, p V n x → q V n x)
    (V : (SmFtSite S)ᵒᵖ) : Mono ((subMap h k hpq).app V) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 fun x y e ↦ ?_
  exact Subtype.ext (congrArg (fun z : {z : Simplices A B V n // q V n z} ↦ z.1) e)

lemma mono_subι (h : IsStable A B p) (V : (SmFtSite S)ᵒᵖ) : Mono ((subι h).app V) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (mono_iff_injective _).2 Subtype.val_injective

variable (A B)

/-- The cone on `A`: the simplices with trivial `b`. -/
lemma stable_left : IsStable A B fun V _ x ↦ x.1.2.1 = (B.obj V).point where
  face V n m θ x hx := by
    change (mk (A := A) (B := B) (V := V) x.1.1 x.1.2.1 _).1.2.1 = _
    dsimp only [mk]
    split_ifs
    exacts [rfl, hx]
  restrict f n x hx := (congrArg (B.map f).toFun hx).trans (map_point B f)

/-- The cone on `B`: the simplices with trivial `a`. -/
lemma stable_right : IsStable A B fun V _ x ↦ x.1.1 = (A.obj V).point where
  face V n m θ x hx := by
    change (mk (A := A) (B := B) (V := V) x.1.1 x.1.2.1 _).1.1 = _
    dsimp only [mk]
    split_ifs
    exacts [rfl, hx]
  restrict f n x hx := (congrArg (A.map f).toFun hx).trans (map_point A f)

/-- The interval where the two cones meet. -/
lemma stable_both : IsStable A B fun V _ x ↦
    x.1.1 = (A.obj V).point ∧ x.1.2.1 = (B.obj V).point where
  face V _ _ θ x hx := ⟨(stable_right A B).face V θ x hx.1, (stable_left A B).face V θ x hx.2⟩
  restrict f n x hx := ⟨(stable_right A B).restrict f n x hx.1, (stable_left A B).restrict f n x hx.2⟩

/-- The union of the two cones. -/
lemma stable_either : IsStable A B fun V _ x ↦
    x.1.1 = (A.obj V).point ∨ x.1.2.1 = (B.obj V).point where
  face V _ _ θ x hx := hx.imp ((stable_right A B).face V θ x) ((stable_left A B).face V θ x)
  restrict f n x hx := hx.imp ((stable_right A B).restrict f n x) ((stable_left A B).restrict f n x)

/-! ### The cones are contractible -/

/-- A pointed presheaf of sets as a discrete simplicial presheaf. -/
def disc (C : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u}) : SPsh S :=
  C ⋙ CategoryTheory.forget Pointed.{u} ⋙ Functor.const SimplexCategoryᵒᵖ

/-- **A cone is contractible**: if the cylinder on `F`, with one end collapsed to the point, is
`P`, then `P ⟶ *` is an A¹-equivalence. -/
lemma isA1Equiv_of_cone {F P : SPsh S} (i : Fin 2) {φ : cyl F ⟶ P} {base : 𝟙_ (SPsh S) ⟶ P}
    (sq : IsPushout (cylι F i) (CartesianMonoidalCategory.toUnit F) φ base) (t : P ⟶ 𝟙_ (SPsh S)) : IsA1Equiv t := by
  have hι : IsA1Equiv (cylι F i) := isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_cylι F i)
  have hπ : IsA1Equiv (cylπ F) := IsA1Equiv.of_precomp hι (by
    rw [cylι_π]
    exact isA1Equiv_of_isIso _)
  have mono_cylι (V : (SmFtSite S)ᵒᵖ) : Mono ((cylι F i).app V) := by
    have h : (cylι F i).app V ≫ (cylπ F).app V = 𝟙 _ := NatTrans.congr_app (cylι_π F i) V
    exact mono_of_mono_fac h
  refine isA1Equiv_of_isPushout_of_isPushout sq (IsPushout.of_horiz_isIso
    (⟨by simp⟩ : CommSq (𝟙 F) (CartesianMonoidalCategory.toUnit F)
      (CartesianMonoidalCategory.toUnit F) (𝟙 (𝟙_ (SPsh S))))) mono_cylι
    (fun V ↦ inferInstanceAs (Mono (𝟙 (F.obj V)))) (a := 𝟙 F) (b := cylπ F) (c := 𝟙 _)
    (isA1Equiv_of_isIso _) hπ (isA1Equiv_of_isIso _) ?_ ?_ (CartesianMonoidalCategory.toUnit_unique _ _) (CartesianMonoidalCategory.toUnit_unique _ _)
  · rw [cylι_π, Category.id_comp]
  · rw [Category.id_comp]
    exact CartesianMonoidalCategory.toUnit_unique _ _

/-! ### Pushouts, degree by degree -/

/-- A square of simplicial presheaves is a pushout if it is one in every degree at every scheme. -/
lemma isPushout_of_app {X₁ X₂ X₃ X₄ : SPsh S} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄}
    {b : X₃ ⟶ X₄} (h : ∀ V n, IsPushout ((t.app V).app n) ((l.app V).app n) ((r.app V).app n)
      ((b.app V).app n)) : IsPushout t l r b :=
  .of_forall_isPushout_app fun V ↦ .of_forall_isPushout_app fun n ↦ h V n

/-- A pushout of sets: `r` is injective, its fibre product with `b` is the corner, the images
cover, and `b` is injective off the image of `l`. -/
lemma isPushout_types {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄}
    {b : X₃ ⟶ X₄} (w : ∀ x, r (t x) = b (l x)) (hr : Function.Injective r)
    (ext : ∀ x y, t x = t y → l x = l y → x = y)
    (fibre : ∀ x y, r x = b y → ∃ z, t z = x ∧ l z = y)
    (cover : ∀ z, (∃ x, r x = z) ∨ ∃ y, b y = z)
    (inj : ∀ y y', y ∉ Set.range l → y' ∉ Set.range l → b y = b y' → y = y') :
    IsPushout t l r b := by
  have : Mono r := (mono_iff_injective r).2 hr
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ w, fun x y h ↦ ext x y h.1 h.2, fibre⟩) ?_ inj
  exact Set.eq_univ_of_forall fun z ↦ cover z

/-! ### The two cones -/

/-- The simplex of `Δ[1]` that is constant at `e`. -/
abbrev end' (e : Fin 2) (n : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj n :=
  SSet.stdSimplex.const 1 e n

lemma mk_face {V n m} (θ : n ⟶ m) (a : (A.obj V).X) (b : (B.obj V).X)
    (s : (Δ[1] : SSet.{u}).obj n) :
    mk (A := A) (B := B) (V := V) (mk (A := A) (B := B) (V := V) a b s).1.1
      (mk (A := A) (B := B) (V := V) a b s).1.2.1 ((Δ[1] : SSet.{u}).map θ s) =
      mk a b ((Δ[1] : SSet.{u}).map θ s) := by
  refine Simplices.ext ?_ ?_ rfl
  · dsimp only [mk]
    split_ifs with h h' <;> first | rfl | exact (h (isAt_map θ h')).elim
  · dsimp only [mk]
    split_ifs with h h' <;> first | rfl | exact (h (isAt_map θ h')).elim

/-- The cylinder on `A`, in the join. -/
def coneLeft : cyl (disc A) ⟶ sub (stable_left A B) where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun x : (A.obj V).X × (Δ[1] : SSet.{u}).obj n ↦
        ⟨mk x.1 (B.obj V).point x.2, by
          dsimp only [mk]
          split_ifs <;> rfl⟩
      naturality := fun n m θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x : (A.obj V).X × (Δ[1] : SSet.{u}).obj n ↦ ?_
        exact Subtype.ext (mk_face (A := A) (B := B) θ x.1 (B.obj V).point x.2).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun x : (A.obj V).X × (Δ[1] : SSet.{u}).obj n ↦ Subtype.ext ?_)
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst f x.1 (B.obj V).point x.2)
      rw [map_point B f]
      rfl
    · refine Eq.trans ?_ (mk_map_snd f x.1 (B.obj V).point x.2)
      rw [map_point B f]
      rfl

/-- The cylinder on `B`, in the join. -/
def coneRight : cyl (disc B) ⟶ sub (stable_right A B) where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun x : (B.obj V).X × (Δ[1] : SSet.{u}).obj n ↦
        ⟨mk (A.obj V).point x.1 x.2, by
          dsimp only [mk]
          split_ifs <;> rfl⟩
      naturality := fun n m θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x : (B.obj V).X × (Δ[1] : SSet.{u}).obj n ↦ ?_
        exact Subtype.ext (mk_face (A := A) (B := B) θ (A.obj V).point x.1 x.2).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun x : (B.obj V).X × (Δ[1] : SSet.{u}).obj n ↦ Subtype.ext ?_)
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst f (A.obj V).point x.1 x.2)
      rw [map_point A f]
      rfl
    · refine Eq.trans ?_ (mk_map_snd f (A.obj V).point x.1 x.2)
      rw [map_point A f]
      rfl

/-- The vertex of the cone on `A` or `B`: both coordinates trivial, at the end `e`. -/
def vertexAt {p : ∀ (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ), Simplices A B V n → Prop}
    (h : IsStable A B p) (e : Fin 2)
    (hp : ∀ V n, p V n (mk (A.obj V).point (B.obj V).point (end' e n))) : 𝟙_ (SPsh S) ⟶ sub h where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦ ⟨mk (A.obj V).point (B.obj V).point (end' e n), hp V n⟩
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Subtype.ext (mk_face (A := A) (B := B) θ (A.obj V).point (B.obj V).point (end' e n)).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext ?_)
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst f (A.obj V).point (B.obj V).point (end' e n))
      rw [map_point A f, map_point B f]
      rfl
    · refine Eq.trans ?_ (mk_map_snd f (A.obj V).point (B.obj V).point (end' e n))
      rw [map_point A f, map_point B f]
      rfl

lemma mk_point_point_fst {V n} (s : (Δ[1] : SSet.{u}).obj n) :
    (mk (A := A) (B := B) (V := V) (A.obj V).point (B.obj V).point s).1.1 = (A.obj V).point := by
  dsimp only [mk]
  split_ifs <;> rfl

lemma mk_point_point_snd {V n} (s : (Δ[1] : SSet.{u}).obj n) :
    (mk (A := A) (B := B) (V := V) (A.obj V).point (B.obj V).point s).1.2.1 =
      (B.obj V).point := by
  dsimp only [mk]
  split_ifs <;> rfl

/-- The cone on `A` is contractible. -/
theorem isA1Equiv_left (t : sub (stable_left A B) ⟶ 𝟙_ (SPsh S)) : IsA1Equiv t := by
  have sq : IsPushout (CartesianMonoidalCategory.toUnit (disc A)) (cylι (disc A) 0)
      (vertexAt A B (stable_left A B) 1 fun V n ↦ mk_point_point_snd A B _) (coneLeft A B) := by
    refine isPushout_of_app fun V n ↦ isPushout_types ?_ ?_ ?_ ?_ ?_ ?_
    · intro a
      refine Subtype.ext (Simplices.ext ?_ ?_ rfl)
      · exact (mk_point_point_fst A B _).trans (ite_eq_left (show IsAt (end' 1 n) 1 from rfl)).symm
      · exact (mk_point_point_snd A B _).trans (ite_self _).symm
    · exact fun _ _ _ ↦ rfl
    · intro x y _ h
      exact congrArg (fun z : (A.obj V).X × (Δ[1] : SSet.{u}).obj n ↦ z.1) h
    · intro x y h
      have hs : y.2 = end' 1 n :=
        (congrArg (fun z : {z : Simplices A B V n // z.1.2.1 = (B.obj V).point} ↦ z.1.1.2.2) h).symm
      exact ⟨y.1, rfl, Prod.ext rfl hs.symm⟩
    · rintro ⟨⟨⟨a, b, s⟩, h0, h1⟩, hb⟩
      refine .inr ⟨(a, s), Subtype.ext (Simplices.ext ?_ ?_ rfl)⟩
      · change (if IsAt s 1 then (A.obj V).point else a) = a
        split_ifs with h
        exacts [(h1 h).symm, rfl]
      · change (if IsAt s 0 then (B.obj V).point else (B.obj V).point) = b
        rw [ite_self]
        exact (show b = (B.obj V).point from hb).symm
    · rintro ⟨a, s⟩ ⟨a', s'⟩ hy hy' h
      have hs : s = s' := congrArg
        (fun z : {z : Simplices A B V n // z.1.2.1 = (B.obj V).point} ↦ z.1.1.2.2) h
      subst hs
      have h1 : ¬IsAt s 1 := fun h1 ↦ hy ⟨a, Prod.ext rfl h1.symm⟩
      have ha := congrArg
        (fun z : {z : Simplices A B V n // z.1.2.1 = (B.obj V).point} ↦ z.1.1.1) h
      change (if IsAt s 1 then (A.obj V).point else a) =
        (if IsAt s 1 then (A.obj V).point else a') at ha
      have e : a = a' := (ite_eq_right h1).symm.trans (ha.trans (ite_eq_right h1))
      rw [e]
  exact isA1Equiv_of_cone 0 sq.flip t

/-- The cone on `B` is contractible. -/
theorem isA1Equiv_right (t : sub (stable_right A B) ⟶ 𝟙_ (SPsh S)) : IsA1Equiv t := by
  have sq : IsPushout (CartesianMonoidalCategory.toUnit (disc B)) (cylι (disc B) 1)
      (vertexAt A B (stable_right A B) 0 fun V n ↦ mk_point_point_fst A B _)
      (coneRight A B) := by
    refine isPushout_of_app fun V n ↦ isPushout_types ?_ ?_ ?_ ?_ ?_ ?_
    · intro a
      refine Subtype.ext (Simplices.ext ?_ ?_ rfl)
      · exact (mk_point_point_fst A B _).trans (ite_self _).symm
      · exact (mk_point_point_snd A B _).trans (ite_eq_left (show IsAt (end' 0 n) 0 from rfl)).symm
    · exact fun _ _ _ ↦ rfl
    · intro x y _ h
      exact congrArg (fun z : (B.obj V).X × (Δ[1] : SSet.{u}).obj n ↦ z.1) h
    · intro x y h
      have hs : y.2 = end' 0 n :=
        (congrArg (fun z : {z : Simplices A B V n // z.1.1 = (A.obj V).point} ↦ z.1.1.2.2) h).symm
      exact ⟨y.1, rfl, Prod.ext rfl hs.symm⟩
    · rintro ⟨⟨⟨a, b, s⟩, h0, h1⟩, ha⟩
      refine .inr ⟨(b, s), Subtype.ext (Simplices.ext ?_ ?_ rfl)⟩
      · change (if IsAt s 1 then (A.obj V).point else (A.obj V).point) = a
        rw [ite_self]
        exact (show a = (A.obj V).point from ha).symm
      · change (if IsAt s 0 then (B.obj V).point else b) = b
        split_ifs with h
        exacts [(h0 h).symm, rfl]
    · rintro ⟨b, s⟩ ⟨b', s'⟩ hy hy' h
      have hs : s = s' := congrArg
        (fun z : {z : Simplices A B V n // z.1.1 = (A.obj V).point} ↦ z.1.1.2.2) h
      subst hs
      have h0 : ¬IsAt s 0 := fun h0 ↦ hy ⟨b, Prod.ext rfl h0.symm⟩
      have hb := congrArg
        (fun z : {z : Simplices A B V n // z.1.1 = (A.obj V).point} ↦ z.1.1.2.1) h
      change (if IsAt s 0 then (B.obj V).point else b) =
        (if IsAt s 0 then (B.obj V).point else b') at hb
      have e : b = b' := (ite_eq_right h0).symm.trans (hb.trans (ite_eq_right h0))
      rw [e]
  exact isA1Equiv_of_cone 1 sq.flip t

/-! ### The circle, simplex by simplex -/

/-- A simplex of `Δ[1]` is in the boundary exactly when it is constant. -/
lemma mem_boundary_iff {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj n) :
    s ∈ (SSet.boundary 1).obj n ↔ IsAt s 0 ∨ IsAt s 1 := by
  constructor
  · intro h
    change ¬Function.Surjective (SSet.stdSimplex.asOrderHom s) at h
    simp only [Function.Surjective, not_forall, not_exists] at h
    obtain ⟨i, hi⟩ := h
    have key (j : Fin 2) (hj : ∀ k, SSet.stdSimplex.asOrderHom s k = j) : IsAt s j := by
      refine SSet.stdSimplex.objEquiv.injective ?_
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hj))
    have two : ∀ i j : Fin 2, j ≠ i → j = 1 - i := by decide
    have hk (k) : SSet.stdSimplex.asOrderHom s k = 1 - i := two i _ (hi k)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    exacts [.inr (key _ hk), .inl (key _ hk)]
  · rintro (h | h)
    all_goals rw [h]; exact PtSSet.const_mem_boundary _ _

/-- The simplex of the circle of an interior simplex of `Δ[1]` determines it. -/
lemma circleQuotient_inj {n : SimplexCategoryᵒᵖ} {s s' : (Δ[1] : SSet.{u}).obj n}
    (hs : s ∉ (SSet.boundary 1).obj n)
    (h : PtSSet.circleQuotient.{u}.right.app n s = PtSSet.circleQuotient.{u}.right.app n s') :
    s = s' := by
  classical
  let f : PtSSet.IntervalMod.{u} n → Option ((Δ[1] : SSet.{u}).obj n) :=
    Quot.lift (fun t ↦ if t ∈ (SSet.boundary 1).obj n then none else some t)
      (fun a b hab ↦ by rw [ite_eq_left hab.1, ite_eq_left hab.2])
  have e := congrArg (fun c ↦ f (PtSSet.circleToMod n c)) h
  simp only [PtSSet.circleToMod_quotient] at e
  change (if s ∈ (SSet.boundary 1).obj n then none else some s) =
    (if s' ∈ (SSet.boundary 1).obj n then none else some s') at e
  rw [ite_eq_right hs] at e
  split_ifs at e
  exact Option.some.inj e

/-- A simplex of the circle is the base point exactly when it comes from the boundary. -/
lemma circleQuotient_eq_point_iff {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj n) :
    PtSSet.circleQuotient.{u}.right.app n s = PtSSet.circle.{u}.point n ↔
      IsAt s 0 ∨ IsAt s 1 := by
  have at_boundary (t : (Δ[1] : SSet.{u}).obj n) (ht : t ∈ (SSet.boundary 1).obj n) :
      PtSSet.circleQuotient.{u}.right.app n t = PtSSet.circle.{u}.point n := by
    have h := ConcreteCategory.congr_hom (PtSSet.isPushout_circle.{u} n).w ⟨t, ht⟩
    exact h.trans (PointedSSet.hom_app _ _ _)
  rw [← mem_boundary_iff]
  refine ⟨fun h ↦ by_contra fun hs ↦ hs ?_, at_boundary s⟩
  have h₀ := PtSSet.const_mem_boundary.{u} 0 n
  have e := circleQuotient_inj hs (h.trans (at_boundary _ h₀).symm)
  rw [e]
  exact h₀

/-! ### The collapse -/

/-- `S¹ ∧ (A ∧ B)`, as a pointed space. -/
abbrev suspSmash : (SmFtSite S)ᵒᵖ ⥤ PointedSSet.{u} :=
  (Functor.const _).obj PtSSet.circle.{u} ⊗
    ((A ⋙ discretePointedSSet) ⊗ (B ⋙ discretePointedSSet))

/-- The underlying simplicial presheaf of `S¹ ∧ (A ∧ B)`. -/
abbrev suspSmashU : SPsh S := suspSmash A B ⋙ Under.forget _

/-- The collapse `(a, b, s) ↦ (s, a ∧ b)`. -/
def collapseFun {V : (SmFtSite S)ᵒᵖ} {n : SimplexCategoryᵒᵖ} (x : Simplices A B V n) :
    ((suspSmash A B).obj V).right.obj n :=
  PointedSSet.smashMk (X := PtSSet.circle.{u})
    (Y := (discretePointedSSet.obj (A.obj V)) ⊗ (discretePointedSSet.obj (B.obj V)))
    (PtSSet.circleQuotient.{u}.right.app n x.1.2.2)
    (PointedSSet.smashMk (X := discretePointedSSet.obj (A.obj V))
      (Y := discretePointedSSet.obj (B.obj V)) x.1.1 x.1.2.1)

/-- The collapse is trivial exactly on the two cones. -/
lemma collapseFun_eq_point_iff {V n} (x : Simplices A B V n) :
    collapseFun A B x = ((suspSmash A B).obj V).point n ↔
      x.1.1 = (A.obj V).point ∨ x.1.2.1 = (B.obj V).point := by
  refine (PointedSSet.smashMk_eq_point_iff).trans ?_
  rw [circleQuotient_eq_point_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ .inr (PointedSSet.smashMk_eq_point_iff.2 h)⟩
  rcases h with (h | h) | h
  · exact .inr (x.2.1 h)
  · exact .inl (x.2.2 h)
  · exact PointedSSet.smashMk_eq_point_iff.1 h

/-- Forgetting a coordinate at an end of the interval does not change the collapse. -/
lemma collapseFun_mk {V n} (a : (A.obj V).X) (b : (B.obj V).X)
    (s : (Δ[1] : SSet.{u}).obj n) :
    collapseFun A B (mk a b s) = PointedSSet.smashMk (X := PtSSet.circle.{u})
      (Y := (discretePointedSSet.obj (A.obj V)) ⊗ (discretePointedSSet.obj (B.obj V)))
      (PtSSet.circleQuotient.{u}.right.app n s)
      (PointedSSet.smashMk (X := discretePointedSSet.obj (A.obj V))
        (Y := discretePointedSSet.obj (B.obj V)) a b) := by
  by_cases h : IsAt s 0 ∨ IsAt s 1
  · have e := (circleQuotient_eq_point_iff s).2 h
    refine Eq.trans ?_ (Eq.symm (PointedSSet.smashMk_eq_point_iff.2 (.inl e)))
    exact PointedSSet.smashMk_eq_point_iff.2 (.inl e)
  · have h0 : ¬IsAt s 0 := fun c ↦ h (.inl c)
    have h1 : ¬IsAt s 1 := fun c ↦ h (.inr c)
    have ea : (mk (A := A) (B := B) (V := V) a b s).1.1 = a := ite_eq_right h1
    have eb : (mk (A := A) (B := B) (V := V) a b s).1.2.1 = b := ite_eq_right h0
    rw [collapseFun, ea, eb]
    rfl

/-- **The collapse** of the join onto `S¹ ∧ (A ∧ B)`. -/
def collapse : join A B ⟶ suspSmashU A B where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun x : Simplices A B V n ↦ collapseFun A B x
      naturality := fun n m θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x : Simplices A B V n ↦ ?_
        refine (collapseFun_mk A B x.1.1 x.1.2.1 ((Δ[1] : SSet.{u}).map θ x.1.2.2)).trans ?_
        refine Eq.trans ?_ (PointedSSet.map_smashMk _ _ _).symm
        refine congrArg₂ (PointedSSet.smashMk (X := PtSSet.circle.{u})
          (Y := (discretePointedSSet.obj (A.obj V)) ⊗ (discretePointedSSet.obj (B.obj V))))
          (ConcreteCategory.congr_hom (PtSSet.circleQuotient.{u}.right.naturality θ) x.1.2.2)
          ?_
        exact (PointedSSet.map_smashMk (X := discretePointedSSet.obj (A.obj V))
          (Y := discretePointedSSet.obj (B.obj V)) θ x.1.1 x.1.2.1).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun x : Simplices A B V n ↦ ?_)
    rfl

/-- The base point of `S¹ ∧ (A ∧ B)`. -/
def baseSusp : 𝟙_ (SPsh S) ⟶ suspSmashU A B where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦ ((suspSmash A B).obj V).point n
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        change ((suspSmash A B).obj V).point m =
          ((suspSmash A B).obj V).right.map θ (((suspSmash A B).obj V).point n)
        simp }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_)
    exact (PointedSSet.app_point ((suspSmash A B).map f) n).symm

/-- The collapse takes the simplices with trivial `b` to the base point. -/
lemma collapse_app_mk_point (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) (a : (A.obj V).X)
    (s : (Δ[1] : SSet.{u}).obj n) :
    ((collapse A B).app V).app n (mk a (B.obj V).point s : Simplices A B V n) =
      (baseSusp A B |>.app V).app n PUnit.unit :=
  (collapseFun_eq_point_iff A B _).2 (.inr (by
    dsimp only [mk]
    split_ifs <;> rfl))

/-- **The collapse of the join onto `S¹ ∧ (A ∧ B)` is an A¹-equivalence.** -/
theorem isA1Equiv_collapse : IsA1Equiv (collapse A B) := by
  let kI := stable_both A B
  let kL := stable_left A B
  let kR := stable_right A B
  let kT := stable_either A B
  let iL : sub kI ⟶ sub kL := subMap kI kL fun _ _ _ h ↦ h.2
  let iR : sub kI ⟶ sub kR := subMap kI kR fun _ _ _ h ↦ h.1
  let jL : sub kL ⟶ sub kT := subMap kL kT fun _ _ _ h ↦ .inr h
  let jR : sub kR ⟶ sub kT := subMap kR kT fun _ _ _ h ↦ .inl h
  -- the two cones cover their union and meet in the interval
  have sq₁ : IsPushout iL iR jL jR := by
    refine isPushout_of_app fun V n ↦ isPushout_types (fun _ ↦ rfl) ?_ ?_ ?_ ?_ ?_
    · intro x y h
      exact Subtype.ext (congrArg
        (fun z : {z : Simplices A B V n // z.1.1 = (A.obj V).point ∨
          z.1.2.1 = (B.obj V).point} ↦ z.1) h)
    · intro x y h _
      exact Subtype.ext (congrArg
        (fun z : {z : Simplices A B V n // z.1.2.1 = (B.obj V).point} ↦ z.1) h)
    · intro x y h
      have e : x.1 = y.1 := congrArg
        (fun z : {z : Simplices A B V n // z.1.1 = (A.obj V).point ∨
          z.1.2.1 = (B.obj V).point} ↦ z.1) h
      exact ⟨⟨x.1, by rw [e]; exact y.2, x.2⟩, rfl, Subtype.ext e⟩
    · rintro ⟨x, h | h⟩
      exacts [.inr ⟨⟨x, h⟩, rfl⟩, .inl ⟨⟨x, h⟩, rfl⟩]
    · intro y y' _ _ h
      exact Subtype.ext (congrArg
        (fun z : {z : Simplices A B V n // z.1.1 = (A.obj V).point ∨
          z.1.2.1 = (B.obj V).point} ↦ z.1) h)
  -- the interval is contractible
  have hI : IsA1Equiv (CartesianMonoidalCategory.toUnit (sub kI)) := by
    let ψ : cyl (𝟙_ (SPsh S)) ⟶ sub kI :=
      { app := fun V ↦
          { app := fun n ↦ TypeCat.ofHom fun x : PUnit.{u + 1} × (Δ[1] : SSet.{u}).obj n ↦
              ⟨mk (A.obj V).point (B.obj V).point x.2,
                mk_point_point_fst A B _, mk_point_point_snd A B _⟩
            naturality := fun n m θ ↦ by
              refine ConcreteCategory.hom_ext _ _
                fun x : PUnit.{u + 1} × (Δ[1] : SSet.{u}).obj n ↦ ?_
              exact Subtype.ext (mk_face (A := A) (B := B) θ _ _ x.2).symm }
        naturality := fun V W f ↦ by
          refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
            fun x : PUnit.{u + 1} × (Δ[1] : SSet.{u}).obj n ↦ Subtype.ext ?_)
          refine Simplices.ext ?_ ?_ rfl
          · refine Eq.trans ?_ (mk_map_fst f (A.obj V).point (B.obj V).point x.2)
            rw [map_point A f, map_point B f]
            rfl
          · refine Eq.trans ?_ (mk_map_snd f (A.obj V).point (B.obj V).point x.2)
            rw [map_point A f, map_point B f]
            rfl }
    have : ∀ V, IsIso (ψ.app V) := fun V ↦ by
      have : ∀ n, IsIso ((ψ.app V).app n) := fun n ↦ by
        refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
        · have hs : x.2 = y.2 := congrArg (fun z : {z : Simplices A B V n //
            z.1.1 = (A.obj V).point ∧ z.1.2.1 = (B.obj V).point} ↦ z.1.1.2.2) h
          exact Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _) hs
        · refine ⟨(PUnit.unit, z.1.1.2.2), Subtype.ext (Simplices.ext ?_ ?_ rfl)⟩
          · exact (mk_point_point_fst A B _).trans z.2.1.symm
          · exact (mk_point_point_snd A B _).trans z.2.2.symm
      exact NatIso.isIso_of_isIso_app _
    have : IsIso ψ := NatIso.isIso_of_isIso_app _
    have hπ : IsA1Equiv (cylπ (𝟙_ (SPsh S))) :=
      IsA1Equiv.of_precomp
        (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_cylι (𝟙_ (SPsh S)) 0)) (by
          rw [cylι_π]
          exact isA1Equiv_of_isIso _)
    refine IsA1Equiv.of_precomp (isA1Equiv_of_isIso ψ) ?_
    rwa [show ψ ≫ CartesianMonoidalCategory.toUnit (sub kI) = cylπ (𝟙_ (SPsh S)) from
      (CartesianMonoidalCategory.toUnit_unique _ _)]
  have hL := isA1Equiv_left A B (CartesianMonoidalCategory.toUnit (sub kL))
  have hR := isA1Equiv_right A B (CartesianMonoidalCategory.toUnit (sub kR))
  have hiR : IsA1Equiv iR := IsA1Equiv.of_postcomp hR (by
    rwa [show iR ≫ CartesianMonoidalCategory.toUnit (sub kR) =
      CartesianMonoidalCategory.toUnit (sub kI) from CartesianMonoidalCategory.toUnit_unique _ _])
  have hjL : IsA1Equiv jL :=
    isA1Equiv_of_isPushout sq₁ (mono_subMap kI kL _) hiR
  have hT : IsA1Equiv (CartesianMonoidalCategory.toUnit (sub kT)) :=
    IsA1Equiv.of_precomp hjL (by
      rwa [show jL ≫ CartesianMonoidalCategory.toUnit (sub kT) =
        CartesianMonoidalCategory.toUnit (sub kL) from CartesianMonoidalCategory.toUnit_unique _ _])
  -- the collapse pushes the union of the cones out to the point
  have sq₂ : IsPushout (CartesianMonoidalCategory.toUnit (sub kT)) (subι kT)
      (baseSusp A B) (collapse A B) := by
    refine isPushout_of_app fun V n ↦ isPushout_types ?_ ?_ ?_ ?_ ?_ ?_
    · intro x
      change ((suspSmash A B).obj V).point n = collapseFun A B x.1
      exact ((collapseFun_eq_point_iff A B x.1).2 x.2).symm
    · exact fun _ _ _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · exact fun x y _ h ↦ Subtype.ext h
    · intro x y h
      change ((suspSmash A B).obj V).point n = collapseFun A B y at h
      exact ⟨⟨y, (collapseFun_eq_point_iff A B y).1 h.symm⟩,
        Subsingleton.elim (α := PUnit.{u + 1}) _ _, rfl⟩
    · intro z
      refine .inr ?_
      obtain ⟨c, d, rfl⟩ : ∃ c d, PointedSSet.smashMk (X := PtSSet.circle.{u})
          (Y := (discretePointedSSet.obj (A.obj V)) ⊗ (discretePointedSSet.obj (B.obj V))) c d =
          z := by
        obtain ⟨⟨c, d⟩, h⟩ := PointedSSet.smashMk_surjective z
        exact ⟨c, d, h⟩
      obtain ⟨s, rfl⟩ := PtSSet.circleQuotient_surjective n c
      obtain ⟨a, b, rfl⟩ : ∃ a b, PointedSSet.smashMk (X := discretePointedSSet.obj (A.obj V))
          (Y := discretePointedSSet.obj (B.obj V)) a b = d := by
        obtain ⟨⟨a, b⟩, h⟩ := PointedSSet.smashMk_surjective d
        exact ⟨a, b, h⟩
      exact ⟨mk a b s, collapseFun_mk A B a b s⟩
    · intro x y hx hy h
      have nx : ¬(x.1.1 = (A.obj V).point ∨ x.1.2.1 = (B.obj V).point) := fun c ↦
        hx ⟨⟨x, c⟩, rfl⟩
      have ny : ¬(y.1.1 = (A.obj V).point ∨ y.1.2.1 = (B.obj V).point) := fun c ↦
        hy ⟨⟨y, c⟩, rfl⟩
      rcases PointedSSet.smashMk_eq_smashMk_iff.1 h with ⟨hc, hd⟩ | ⟨h₁, -⟩
      · rcases PointedSSet.smashMk_eq_smashMk_iff.1 hd with ⟨ha, hb⟩ | ⟨h₁, -⟩
        · refine Simplices.ext ha hb (circleQuotient_inj (fun m ↦ nx ?_) hc)
          rcases (mem_boundary_iff _).1 m with m | m
          exacts [.inr (x.2.1 m), .inl (x.2.2 m)]
        · exact (nx h₁).elim
      · exact (nx ((collapseFun_eq_point_iff A B x).1
          (PointedSSet.smashMk_eq_point_iff.2 h₁))).elim
  exact isA1Equiv_of_isPushout sq₂.flip (mono_subι kT) hT

end Join

end AtlasOfSpheres
