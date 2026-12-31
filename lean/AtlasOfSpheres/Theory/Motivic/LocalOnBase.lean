import AtlasOfSpheres.Theory.Motivic.NisnevichCover

/-!
# A¹-equivalences of presheaves of points are local on the base

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `f : F ⟶ G` be a map of presheaves of sets and `a₁, …, a_r` functions on `G`, one of which is
invertible at every point. If `f` is an A¹-equivalence over every part of `G` on which some `a_i`
is invertible, then `f` is one (`isA1Equiv_of_local`). This uses the hypothesis `NisnevichLocal S`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- A condition on the points of a presheaf that is stable under base change. -/
structure Part (F : Pts S) where
  /-- The condition. -/
  mem : ∀ V, F.obj V → Prop
  /-- It is stable under base change. -/
  map : ∀ {V W} (g : V ⟶ W) x, mem V x → mem W (F.map g x)

namespace Part

variable {F G : Pts S}

/-- The points that satisfy the condition. -/
def pts (P : Part F) : Pts S where
  obj V := {x : F.obj V // P.mem V x}
  map g := TypeCat.ofHom fun x ↦ ⟨F.map g x.1, P.map g _ x.2⟩
  map_id V := typ_ext fun x : {x : F.obj V // P.mem V x} ↦
    Subtype.ext (Functor.map_id_apply F V x.1)
  map_comp {U _ _} g h := typ_ext fun x : {x : F.obj U // P.mem U x} ↦
    Subtype.ext (Functor.map_comp_apply F g h x.1)

/-- The inclusion of a smaller part. -/
def incl {P Q : Part F} (h : ∀ V x, P.mem V x → Q.mem V x) : P.pts ⟶ Q.pts where
  app _ := TypeCat.ofHom fun x ↦ ⟨x.1, h _ _ x.2⟩
  naturality _ _ _ := rfl

/-- The intersection of two parts. -/
def inter (P Q : Part F) : Part F := ⟨fun V x ↦ P.mem V x ∧ Q.mem V x,
  fun g _ h ↦ ⟨P.map g _ h.1, Q.map g _ h.2⟩⟩

/-- The preimage of a part. -/
def comap (f : F ⟶ G) (P : Part G) : Part F := ⟨fun V x ↦ P.mem V (f.app V x), fun g x h ↦ by
  rw [NatTrans.naturality_apply]
  exact P.map g _ h⟩

/-- The map over a part of the target. -/
def restr (f : F ⟶ G) (P : Part G) : (P.comap f).pts ⟶ P.pts where
  app V := TypeCat.ofHom fun x ↦ ⟨f.app V x.1, x.2⟩
  naturality V _ g := typ_ext fun x : {x : F.obj V // P.mem V (f.app V x)} ↦
    Subtype.ext (by
      change f.app _ (F.map g x.1) = G.map g (f.app V x.1)
      exact NatTrans.naturality_apply f g x.1)

/-- *Two parts that cover a third* give a square that is locally a pushout. -/
theorem locSquare {P Q R : Part F} (hP : ∀ V x, P.mem V x → R.mem V x)
    (hQ : ∀ V x, Q.mem V x → R.mem V x)
    (hR : ∀ (V : SmFtSite S) (x : F.obj (op V)), R.mem _ x → ∃ T : Sieve V, NisCover T ∧
      ∀ ⦃W⦄ (g : W ⟶ V), T g → P.mem _ (F.map g.op x) ∨ Q.mem _ (F.map g.op x)) :
    LocSquare (incl fun _ _ h ↦ h.1 : (P.inter Q).pts ⟶ P.pts) (incl fun _ _ h ↦ h.2)
      (incl hP) (incl hQ) where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  pull V b c h := by
    have e : b.1 = c.1 := congrArg (fun t ↦ t.1) h
    exact ⟨⟨b.1, b.2, by rw [e]; exact c.2⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, h⟩ := hR V y.1 y.2
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases h g hg with h | h
    · exact .inr ⟨⟨_, h⟩, rfl⟩
    · exact .inl ⟨⟨_, h⟩, rfl⟩
  glue V b b' h := by
    have e : b = b' := Subtype.ext (congrArg (fun t ↦ t.1) h)
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [e])⟩

end Part

/-- A function on a presheaf of points. -/
structure PtsFun (G : Pts S) where
  /-- The value at a point. -/
  val : ∀ V : SmFtSite S, G.obj (op V) → Fun V
  /-- It commutes with base change. -/
  map : ∀ {V W : SmFtSite S} (g : W ⟶ V) x, val W (G.map g.op x) = pull g (val V x)

namespace PtsFun

variable {F G : Pts S}

/-- The part where the function is invertible. -/
def unitPart (a : PtsFun G) : Part G := ⟨fun V x ↦ IsUnit (a.val V.unop x), fun g x h ↦ by
  change IsUnit (a.val _ (G.map g.unop.op x))
  rw [a.map]
  exact h.map _⟩

/-- The part where at every point one of the functions of a list is invertible. -/
def somePart (l : List (PtsFun G)) : Part G := ⟨fun V x ↦ ∀ p : V.unop.scheme,
    ∃ a ∈ l, p ∈ V.unop.scheme.basicOpen (a.val V.unop x), fun {V W} g x h p ↦ by
  obtain ⟨a, ha, hp⟩ := h (g.unop.hom.left p)
  refine ⟨a, ha, ?_⟩
  change p ∈ W.unop.scheme.basicOpen (a.val _ (G.map g.unop.op x))
  rw [a.map]
  change p ∈ W.unop.scheme.basicOpen (g.unop.hom.left.appTop _)
  rw [← Scheme.preimage_basicOpen_top]
  exact hp⟩

/-- A point with an invertible value lies in the part of the list. -/
lemma mem_somePart {l : List (PtsFun G)} {a : PtsFun G} (ha : a ∈ l) (V x)
    (h : a.unitPart.mem V x) : (somePart l).mem V x := fun p ↦ ⟨a, ha, by
  rw [Scheme.basicOpen_of_isUnit _ h]
  trivial⟩

end PtsFun

open PtsFun in
/-- *Locality on the base*, relative to a part `P`. -/
theorem isA1Equiv_restr_of_list (H : NisnevichLocal S) {F G : Pts S} (f : F ⟶ G)
    (l : List (PtsFun G)) (h : ∀ a ∈ l, ∀ P : Part G, (∀ V x, P.mem V x → a.unitPart.mem V x) →
      IsA1Equiv (dis.map (Part.restr f P))) (P : Part G) :
    IsA1Equiv (dis.map (Part.restr f (P.inter (somePart l)))) := by
  induction l with
  | nil =>
    refine H _ ⟨fun V x y _ ↦ ⟨⊥, ?_, fun _ _ h ↦ h.elim⟩, fun V y ↦ ⟨⊥, ?_, fun _ _ h ↦ h.elim⟩⟩
    · exact nisCover_of_isUnit (ι := Empty) Empty.elim
        (fun p ↦ by obtain ⟨a, ha, -⟩ := x.2.2 p; cases ha) _ fun _ _ i ↦ i.elim
    · exact nisCover_of_isUnit (ι := Empty) Empty.elim
        (fun p ↦ by obtain ⟨a, ha, -⟩ := y.2.2 p; cases ha) _ fun _ _ i ↦ i.elim
  | cons a l ih =>
    -- the part of the longer list is covered by `a ≠ 0` and the part of `l`
    let B : Part G := P.inter a.unitPart
    let C : Part G := P.inter (somePart l)
    let Y : Part G := P.inter (somePart (a :: l))
    have hB : ∀ V x, B.mem V x → Y.mem V x := fun V x k ↦
      ⟨k.1, mem_somePart List.mem_cons_self V x k.2⟩
    have hC : ∀ V x, C.mem V x → Y.mem V x := fun V x k ↦ ⟨k.1, fun p ↦ by
      obtain ⟨b, hb, hp⟩ := k.2 p
      exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩⟩
    have hY : ∀ (V : SmFtSite S) (x : G.obj (op V)), Y.mem _ x → ∃ T : Sieve V, NisCover T ∧
        ∀ ⦃W⦄ (g : W ⟶ V), T g → B.mem _ (G.map g.op x) ∨ C.mem _ (G.map g.op x) := by
      intro V x k
      let T : Sieve V :=
        { arrows := fun W g ↦ B.mem _ (G.map g.op x) ∨ C.mem _ (G.map g.op x)
          downward_closed := by
            intro W Z g hg h
            rw [op_comp, Functor.map_comp_apply]
            exact hg.imp (B.map _ _) (C.map _ _) }
      refine ⟨T, ?_, fun W g hg ↦ hg⟩
      refine nisCover_of_isUnit (ι := {b // b ∈ a :: l}) (fun b ↦ b.1.val V x) (fun p ↦ ?_) T
        fun W g b hb ↦ ?_
      · obtain ⟨b, hb, hp⟩ := k.2 p
        exact ⟨⟨b, hb⟩, hp⟩
      · have u : b.1.unitPart.mem _ (G.map g.op x) := by
          change IsUnit (b.1.val W _)
          rw [b.1.map]
          exact hb
        rcases List.mem_cons.1 b.2 with e | hl
        · exact .inl ⟨P.map _ _ k.1, by rw [← e]; exact u⟩
        · exact .inr ⟨P.map _ _ k.1, mem_somePart hl _ _ u⟩
    have sq := Part.locSquare hB hC hY
    have sq' := Part.locSquare (P := B.comap f) (Q := C.comap f) (R := Y.comap f)
      (fun V x ↦ hB V _) (fun V x ↦ hC V _) fun V x k ↦ by
        obtain ⟨T, hT, t⟩ := hY V (f.app _ x) k
        refine ⟨T, hT, fun W g hg ↦ ?_⟩
        have e : f.app _ (F.map g.op x) = G.map g.op (f.app _ x) := NatTrans.naturality_apply f _ _
        change B.mem _ (f.app _ _) ∨ C.mem _ (f.app _ _)
        rw [e]
        exact t g hg
    exact isA1Equiv_of_locSquare H sq' sq
      (a := Part.restr f (B.inter C)) (b := Part.restr f B) (c := Part.restr f C)
      (h a List.mem_cons_self _ fun V x k ↦ k.1.2)
      (h a List.mem_cons_self _ fun V x k ↦ k.2)
      (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) rfl rfl rfl rfl

open PtsFun in
/-- *Locality on the base*: if at every point of `G` one of the functions is invertible, and `f` is
an A¹-equivalence over every part of `G` where one of them is invertible, then `f` is one. -/
theorem isA1Equiv_of_local (H : NisnevichLocal S) {F G : Pts S} (f : F ⟶ G)
    (l : List (PtsFun G)) (hl : ∀ V x, (somePart l).mem V x)
    (h : ∀ a ∈ l, ∀ P : Part G, (∀ V x, P.mem V x → a.unitPart.mem V x) →
      IsA1Equiv (dis.map (Part.restr f P))) : IsA1Equiv (dis.map f) := by
  let P : Part G := ⟨fun _ _ ↦ True, fun _ _ _ ↦ trivial⟩
  have k := isA1Equiv_restr_of_list H f l h P
  let i : F ⟶ ((P.inter (somePart l)).comap f).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦ ⟨x, trivial, hl V _⟩
      naturality := fun _ _ _ ↦ rfl }
  let i' : ((P.inter (somePart l)).comap f).pts ⟶ F :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦ x.1
      naturality := fun _ _ _ ↦ rfl }
  let j : G ⟶ (P.inter (somePart l)).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦ ⟨x, trivial, hl V _⟩
      naturality := fun _ _ _ ↦ rfl }
  let j' : (P.inter (somePart l)).pts ⟶ G :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦ x.1
      naturality := fun _ _ _ ↦ rfl }
  have hi : IsIso i := ⟨i', rfl, rfl⟩
  have hj : IsIso j' := ⟨j, rfl, rfl⟩
  have e : f = i ≫ Part.restr f (P.inter (somePart l)) ≫ j' := rfl
  rw [e, Functor.map_comp, Functor.map_comp]
  exact (isA1Equiv_of_isIso _).comp (k.comp (isA1Equiv_of_isIso _))

end AtlasOfSpheres

end
