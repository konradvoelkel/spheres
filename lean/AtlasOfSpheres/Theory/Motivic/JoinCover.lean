import AtlasOfSpheres.Theory.Motivic.SmashEquivalence
import AtlasOfSpheres.Theory.Motivic.LocalBijection
import AtlasOfSpheres.Theory.Motivic.A1PiEquivalence

/-!
# A presheaf covered by two parts is a join

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `ptA1Iso_join`. Let a pointed presheaf of sets `Y` be, locally for the Nisnevich
topology, the pushout of `P ⟵ W ⟶ Q` with `W ⟶ P` and `Q ⟶ Y` injective and `W = P ×_Y Q`
(`LocSquare`), and let the base point of `Y` lie in `P`. Let `P ⟶ A` and `Q ⟶ B` be
A¹-equivalences such that `W ⟶ A × B` is bijective. Then `Y` is joined to `S¹ ∧ (A ∧ B)` by a
zigzag of pointed A¹-equivalences. The hypothesis `NisnevichLocal S` holds for every scheme `S`.

The proof is that of `PuncturedPlane.lean`: the double mapping cylinder of the span is the join of
`A` and `B`, which collapses onto `S¹ ∧ (A ∧ B)` (`JoinSmash.lean`).
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti
open AlgebraicGeometry SSet

noncomputable section

namespace AtlasOfSpheres

open SPsh MotSpaceFtOn Join

namespace JoinCover

variable {S : Scheme.{u}} {A B : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u}} {D : Pts S}

/-- The two maps make `D` the product. -/
def JointlyBij (μ : D ⟶ A ⋙ CategoryTheory.forget Pointed.{u})
    (ν : D ⟶ B ⋙ CategoryTheory.forget Pointed.{u}) : Prop :=
  ∀ V, Function.Bijective fun h : D.obj V ↦
    ((μ.app V h : (A.obj V).X), (ν.app V h : (B.obj V).X))

/-- The cylinder part of the join. -/
def cylToJoin (μ : D ⟶ A ⋙ CategoryTheory.forget Pointed.{u})
    (ν : D ⟶ B ⋙ CategoryTheory.forget Pointed.{u}) : cyl (dis.obj D) ⟶ join A B where
  app V :=
    { app := fun n ↦ TypeCat.ofHom
        fun z : (D.obj V) × (Δ[1] : SSet.{u}).obj n ↦
          (mk (A := A) (B := B) (V := V) (((dis.map μ).app V).app n z.1)
            (((dis.map ν).app V).app n z.1) z.2 : Simplices A B V n)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _
        fun z : (D.obj V) × (Δ[1] : SSet.{u}).obj n ↦
          (mk_face (A := A) (B := B) θ _ _ z.2).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun z : (D.obj V) × (Δ[1] : SSet.{u}).obj n ↦ ?_)
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app ((dis.map μ).naturality f) n) z.1
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app ((dis.map ν).naturality f) n) z.1
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst (A := A) (B := B) f _ _ z.2)
      exact congrArg₂ (fun a b ↦ (mk (A := A) (B := B) (V := W) a b z.2).1.1) e₁ e₂
    · refine Eq.trans ?_ (mk_map_snd (A := A) (B := B) f _ _ z.2)
      exact congrArg₂ (fun a b ↦ (mk (A := A) (B := B) (V := W) a b z.2).1.2.1) e₁ e₂

variable (A B) in
/-- The first end of the join: `A`, where `b` is trivial. -/
def leftEnd : disc A ⟶ join A B where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun a : (A.obj V).X ↦
        (mk (A := A) (B := B) (V := V) a (B.obj V).point (end' 0 n) :
          Simplices A B V n)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun a : (A.obj V).X ↦
        (mk_face (A := A) (B := B) θ a _ (end' 0 n)).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun a : (A.obj V).X ↦ ?_)
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst (A := A) (B := B) f a _ (end' 0 n))
      rw [map_point B f]
      rfl
    · refine Eq.trans ?_ (mk_map_snd (A := A) (B := B) f a _ (end' 0 n))
      rw [map_point B f]
      rfl

variable (A B) in
/-- The second end of the join: `B`, where `a` is trivial. -/
def rightEnd : disc B ⟶ join A B where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun b : (B.obj V).X ↦
        (mk (A := A) (B := B) (V := V) (A.obj V).point b (end' 1 n) :
          Simplices A B V n)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun b : (B.obj V).X ↦
        (mk_face (A := A) (B := B) θ _ b (end' 1 n)).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun b : (B.obj V).X ↦ ?_)
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst (A := A) (B := B) f _ b (end' 1 n))
      rw [map_point A f]
      rfl
    · refine Eq.trans ?_ (mk_map_snd (A := A) (B := B) f _ b (end' 1 n))
      rw [map_point A f]
      rfl

/-- The mapping cylinder of `μ`, in the join. -/
def mapCylToJoin (μ : D ⟶ A ⋙ CategoryTheory.forget Pointed.{u})
    (ν : D ⟶ B ⋙ CategoryTheory.forget Pointed.{u}) : mapCyl (dis.map μ) ⟶ join A B :=
  pushout.desc (cylToJoin μ ν) (leftEnd A B) (by
    refine NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
      ConcreteCategory.hom_ext _ _ fun h : D.obj V ↦ ?_))
    refine Simplices.ext ?_ ?_ rfl
    · rfl
    · change (mk (A := A) (B := B) (V := V) _ _ (end' 0 n)).1.2.1 =
        (mk (A := A) (B := B) (V := V) _ _ (end' 0 n)).1.2.1
      exact (ite_eq_left (show IsAt (end' 0 n) 0 from rfl)).trans
        (ite_eq_left (show IsAt (end' 0 n) 0 from rfl)).symm)

/-- *The join is the double mapping cylinder* of `A ← A × B ⟶ B`. -/
lemma isPushout_join {μ : D ⟶ A ⋙ CategoryTheory.forget Pointed.{u}}
    {ν : D ⟶ B ⋙ CategoryTheory.forget Pointed.{u}} (hab : JointlyBij μ ν) :
    IsPushout (mapCylι (dis.map μ)) (dis.map ν) (mapCylToJoin μ ν) (rightEnd A B) := by
  refine (IsPushout.flip (isPushout_of_app fun V n ↦ ?_))
  have cylPO := (isPushout_mapCyl (dis.map μ)).map
    ((evaluation _ _).obj V ⋙ (evaluation _ _).obj n)
  have hl (z : (D.obj V) × (Δ[1] : SSet.{u}).obj n) :
      ((mapCylToJoin μ ν).app V).app n (((pushout.inl (cylι (dis.obj D) 1)
        (dis.map μ)).app V).app n z) = ((cylToJoin μ ν).app V).app n z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inl_desc (cylToJoin μ ν) (leftEnd A B) _) V) n) z
  have hr (a : (A.obj V).X) :
      ((mapCylToJoin μ ν).app V).app n (((pushout.inr (cylι (dis.obj D) 1)
        (dis.map μ)).app V).app n a) = ((leftEnd A B).app V).app n a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inr_desc (cylToJoin μ ν) (leftEnd A B) _) V) n) a
  have mono₀ : Mono (((mapCylι (dis.map μ)).app V).app n) := by
    have := mono_mapCylι_app (dis.map μ) V
    exact (NatTrans.mono_iff_mono_app _).1 this n
  refine isPushout_types ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    change ((rightEnd A B).app V).app n (((dis.map ν).app V).app n h) =
      ((mapCylToJoin μ ν).app V).app n (((mapCylι (dis.map μ)).app V).app n h)
    refine Eq.trans ?_ (hl (h, end' 1 n)).symm
    refine Simplices.ext ?_ ?_ rfl
    · exact (ite_eq_left (show IsAt (end' 1 n) 1 from rfl)).trans
        (ite_eq_left (show IsAt (end' 1 n) 1 from rfl)).symm
    · rfl
  · intro a b e
    have e' := congrArg (fun z : Simplices A B V n ↦ z.1.2.1) e
    have v (a : (B.obj V).X) : (mk (A := A) (B := B) (V := V) (A.obj V).point a
        (end' 1 n)).1.2.1 = a :=
      ite_eq_right fun c ↦ not_isAt_both c (show IsAt (end' 1 n) 1 from rfl)
    exact (v a).symm.trans (e'.trans (v b))
  · intro h h' _ e
    exact (mono_iff_injective _).1 mono₀ e
  · intro b m e
    rcases Types.eq_or_eq_of_isPushout cylPO m with ⟨z, rfl⟩ | ⟨a, rfl⟩
    · have e' := e.trans (hl z)
      have hs : z.2 = end' 1 n :=
        (congrArg (fun w : Simplices A B V n ↦ w.1.2.2) e').symm
      refine ⟨z.1, ?_, ?_⟩
      · have h2 := congrArg (fun w : Simplices A B V n ↦ w.1.2.1) e'
        have v (c : (A.obj V).X) (d : (B.obj V).X) (s) (hs : s = end' 1 n) :
            (mk (A := A) (B := B) (V := V) c d s).1.2.1 = d :=
          ite_eq_right fun k ↦ not_isAt_both k hs
        exact ((v _ _ _ rfl).symm.trans (h2.trans (v _ _ _ hs))).symm
      · change ((pushout.inl (cylι (dis.obj D) 1) (dis.map μ)).app V).app n
          (z.1, end' 1 n) = _
        rw [← hs]
        rfl
    · have e' := e.trans (hr a)
      have hs : end' 1 n = end' 0 n :=
        congrArg (fun w : Simplices A B V n ↦ w.1.2.2) e'
      exact (not_isAt_both (s := end' 1 n) hs rfl).elim
  · rintro ⟨⟨a, b, s⟩, h0, h1⟩
    by_cases hs1 : IsAt s 1
    · refine .inl ⟨b, Simplices.ext ?_ ?_ hs1.symm⟩
      · exact (ite_eq_left (show IsAt (end' 1 n) 1 from rfl)).trans (h1 hs1).symm
      · exact ite_eq_right fun c ↦ not_isAt_both c (show IsAt (end' 1 n) 1 from rfl)
    by_cases hs0 : IsAt s 0
    · refine .inr ⟨((pushout.inr (cylι (dis.obj D) 1) (dis.map μ)).app V).app n a,
        (hr a).trans (Simplices.ext ?_ ?_ hs0.symm)⟩
      · exact ite_eq_right fun c ↦ not_isAt_both (show IsAt (end' 0 n) 0 from rfl) c
      · exact (ite_eq_left (show IsAt (end' 0 n) 0 from rfl)).trans (h0 hs0).symm
    obtain ⟨h, e⟩ := (hab V).2 (a, b)
    refine .inr ⟨((pushout.inl (cylι (dis.obj D) 1) (dis.map μ)).app V).app n (h, s),
      (hl (h, s)).trans (Simplices.ext ?_ ?_ rfl)⟩
    · exact (ite_eq_right hs1).trans (congrArg Prod.fst e)
    · exact (ite_eq_right hs0).trans (congrArg Prod.snd e)
  · intro m m' hm hm' e
    have normal (m : ((mapCyl (dis.map μ)).obj V).obj n)
        (hm : m ∉ Set.range (((mapCylι (dis.map μ)).app V).app n)) :
        (∃ a, m = ((pushout.inr (cylι (dis.obj D) 1) (dis.map μ)).app V).app n a) ∨
        ∃ h s, ¬IsAt s 0 ∧ ¬IsAt s 1 ∧
          m = ((pushout.inl (cylι (dis.obj D) 1) (dis.map μ)).app V).app n (h, s) := by
      rcases Types.eq_or_eq_of_isPushout cylPO m with ⟨⟨h, s⟩, rfl⟩ | ⟨a, rfl⟩
      · by_cases hs0 : IsAt s 0
        · refine .inl ⟨((dis.map μ).app V).app n h, ?_⟩
          have w := ConcreteCategory.congr_hom cylPO.w h
          rw [hs0]
          exact w
        by_cases hs1 : IsAt s 1
        · refine (hm ⟨h, ?_⟩).elim
          rw [hs1]
          rfl
        exact .inr ⟨h, s, hs0, hs1, rfl⟩
      · exact .inl ⟨a, rfl⟩
    have lv (a : (A.obj V).X) : (((leftEnd A B).app V).app n a :
        Simplices A B V n).1.1 = a :=
      ite_eq_right fun c ↦ not_isAt_both (show IsAt (end' 0 n) 0 from rfl) c
    rcases normal m hm with ⟨a, rfl⟩ | ⟨h, s, hs0, hs1, rfl⟩ <;>
      rcases normal m' hm' with ⟨a', rfl⟩ | ⟨h', s', hs0', hs1', rfl⟩
    · have e' := congrArg (fun w : Simplices A B V n ↦ w.1.1)
        ((hr a).symm.trans (e.trans (hr a')))
      have : a = a' := (lv a).symm.trans (e'.trans (lv a'))
      rw [this]
    · have e' : end' 0 n = s' := congrArg (fun w : Simplices A B V n ↦ w.1.2.2)
        ((hr a).symm.trans (e.trans (hl (h', s'))))
      exact (hs0' e'.symm).elim
    · have e' : s = end' 0 n := congrArg (fun w : Simplices A B V n ↦ w.1.2.2)
        ((hl (h, s)).symm.trans (e.trans (hr a')))
      exact (hs0 e').elim
    · have e' := (hl (h, s)).symm.trans (e.trans (hl (h', s')))
      have hs : s = s' := congrArg (fun w : Simplices A B V n ↦ w.1.2.2) e'
      have ha := congrArg (fun w : Simplices A B V n ↦ w.1.1) e'
      have hb := congrArg (fun w : Simplices A B V n ↦ w.1.2.1) e'
      subst hs
      have hh : h = h' := (hab V).1 (Prod.ext
        ((ite_eq_right hs1).symm.trans (ha.trans (ite_eq_right hs1)))
        ((ite_eq_right hs0).symm.trans (hb.trans (ite_eq_right hs0))))
      rw [hh]

/-! ## The theorem -/

/-- A pointed presheaf of sets as a pointed space. -/
abbrev ptSpace (Y : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u}) : MotSpaceFtOn S := Y ⋙ discretePointedSSet

section MapCyl

variable {F G G' : SPsh S} (s : F ⟶ G) (t : G ⟶ G') {e : F ⟶ G'} (h : e = s ≫ t)

/-- The map of mapping cylinders of a map of the targets. -/
def mapCylPost : mapCyl s ⟶ mapCyl e :=
  pushout.desc (pushout.inl (cylι F 1) e) (t ≫ pushout.inr (cylι F 1) e)
    (pushout.condition.trans ((congrArg (· ≫ pushout.inr (cylι F 1) e) h).trans
      (Category.assoc _ _ _)))

lemma mapCylPost_inl :
    pushout.inl (cylι F 1) s ≫ mapCylPost s t h = pushout.inl (cylι F 1) e := pushout.inl_desc _ _ _

lemma mapCylPost_inr :
    pushout.inr (cylι F 1) s ≫ mapCylPost s t h = t ≫ pushout.inr (cylι F 1) e :=
  pushout.inr_desc _ _ _

lemma mapCylι_post : mapCylι s ≫ mapCylPost s t h = mapCylι e :=
  (Category.assoc _ _ _).trans (congrArg (cylι F 0 ≫ ·) (mapCylPost_inl s t h))

lemma mapCylPost_π : mapCylPost s t h ≫ mapCylπ e = mapCylπ s ≫ t := by
  have il (t' : F ⟶ G') : pushout.inl (cylι F 1) t' ≫ mapCylπ t' = cylπ F ≫ t' :=
    pushout.inl_desc _ _ _
  have il' : pushout.inl (cylι F 1) s ≫ mapCylπ s = cylπ F ≫ s := pushout.inl_desc _ _ _
  have ir : pushout.inr (cylι F 1) e ≫ mapCylπ e = 𝟙 _ := pushout.inr_desc _ _ _
  have ir' : pushout.inr (cylι F 1) s ≫ mapCylπ s = 𝟙 _ := pushout.inr_desc _ _ _
  refine pushout.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapCylπ e) (mapCylPost_inl s t h)).trans
      ((il e).trans ((congrArg (cylπ F ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ t) il').symm.trans (Category.assoc _ _ _))))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapCylπ e) (mapCylPost_inr s t h)).trans
      ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ir).trans ((Category.comp_id _).trans
        ((Category.id_comp _).symm.trans ((congrArg (· ≫ t) ir').symm.trans
          (Category.assoc _ _ _)))))))

lemma isA1Equiv_mapCylπ : IsA1Equiv (mapCylπ s) :=
  isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _)

lemma isA1Equiv_mapCylPost (ht : IsA1Equiv t) : IsA1Equiv (mapCylPost s t h) :=
  (isA1Equiv_mapCylπ e).of_postcomp (by
    rw [mapCylPost_π]
    exact (isA1Equiv_mapCylπ s).comp ht)

end MapCyl

/-- *A presheaf covered by two parts is a join*, up to pointed A¹-equivalences. -/
theorem ptA1Iso_join (H : NisnevichLocal S) {Y : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u}} {P Q : Pts S}
    {i : D ⟶ P} {q : D ⟶ Q} {p : P ⟶ Y ⋙ CategoryTheory.forget Pointed.{u}}
    {j : Q ⟶ Y ⋙ CategoryTheory.forget Pointed.{u}} (sq : LocSquare i q p j)
    {α : P ⟶ A ⋙ CategoryTheory.forget Pointed.{u}} {β : Q ⟶ B ⋙ CategoryTheory.forget Pointed.{u}}
    (hα : IsA1Equiv (dis.map α)) (hβ : IsA1Equiv (dis.map β)) (hab : JointlyBij (i ≫ α) (q ≫ β))
    (y : ∀ V, P.obj V) (hy : ∀ {V V'} (g : V ⟶ V'), P.map g (y V) = y V')
    (hp : ∀ V, p.app V (y V) = (Y.obj V).point) :
    PtA1Iso (ptSpace Y) (suspSmash A B) := by
  let i' := dis.map i
  let q' := dis.map q
  let e₁ := dis.map (i ≫ α)
  let e₂ := dis.map (q ≫ β)
  have he₁ : e₁ = i' ≫ dis.map α := dis.map_comp _ _
  have he₂ : e₂ = q' ≫ dis.map β := dis.map_comp _ _
  have hi' (V) : Mono (i'.app V) := mono_dis sq.inj_i V
  -- the double mapping cylinder maps to the join
  let b := mapCylPost i' (dis.map α) he₁
  have br := mapCylPost_inr i' (dis.map α) he₁
  have wi := mapCylι_post i' (dis.map α) he₁
  have hb : IsA1Equiv b := isA1Equiv_mapCylPost i' (dis.map α) he₁ hα
  let M₀ : SPsh S := pushout (mapCylι i') q'
  have hpo : IsPushout (mapCylι i') q' (pushout.inl _ _) (pushout.inr _ _) :=
    IsPushout.of_hasPushout (mapCylι i') q'
  have hj := isPushout_join hab
  let f : M₀ ⟶ join A B := pushout.desc (b ≫ mapCylToJoin (i ≫ α) (q ≫ β))
    (dis.map β ≫ rightEnd A B) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ mapCylToJoin (i ≫ α) (q ≫ β)) wi).trans (hj.w.trans
        ((congrArg (· ≫ rightEnd A B) he₂).trans (Category.assoc _ _ _)))))
  have wl : pushout.inl (mapCylι i') q' ≫ f = b ≫ mapCylToJoin (i ≫ α) (q ≫ β) :=
    pushout.inl_desc _ _ _
  have wr : pushout.inr (mapCylι i') q' ≫ f = dis.map β ≫ rightEnd A B := pushout.inr_desc _ _ _
  have hf : IsA1Equiv f :=
    isA1Equiv_of_isPushout_of_isPushout hpo hj (mono_mapCylι_app _) (mono_mapCylι_app _)
      (a := 𝟙 _) (b := b) (c := dis.map β) (isA1Equiv_of_isIso _) hb hβ
      (wi.trans (Category.id_comp _).symm) (he₂.symm.trans (Category.id_comp _).symm) wl wr
  -- and to `Y`
  let g : M₀ ⟶ dis.obj (pushout i q) := pushout.desc (mapCylπ i' ≫ dis.map (pushout.inl i q))
    (dis.map (pushout.inr i q)) (by
      rw [← Category.assoc, mapCylι_π, ← Functor.map_comp, ← Functor.map_comp, pushout.condition])
  have gl : pushout.inl (mapCylι i') q' ≫ g = mapCylπ i' ≫ dis.map (pushout.inl i q) :=
    pushout.inl_desc _ _ _
  have hg : IsA1Equiv g :=
    isA1Equiv_of_isPushout_of_isPushout hpo (isPushout_dis (.of_hasPushout i q))
      (mono_mapCylι_app _) hi' (a := 𝟙 _) (b := mapCylπ i') (c := 𝟙 _) (isA1Equiv_of_isIso _)
      (isA1Equiv_mapCylπ i') (isA1Equiv_of_isIso _) ((mapCylι_π _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) gl
      ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm)
  let l₀ : M₀ ⟶ (MotSpaceFtOn.forget S).obj (ptSpace Y) := g ≫ dis.map (pushout.desc p j sq.w)
  let r₀ : M₀ ⟶ (MotSpaceFtOn.forget S).obj (suspSmash A B) := f ≫ collapse A B
  have hl₀ : IsA1Equiv l₀ := hg.comp (H _ sq.isLocBij)
  have hr₀ : IsA1Equiv r₀ := hf.comp (isA1Equiv_collapse A B)
  -- the base points
  let u : dis.obj P ⟶ M₀ := pushout.inr (cylι (dis.obj D) 1) i' ≫ pushout.inl (mapCylι i') q'
  have ul : u ≫ l₀ = dis.map p := by
    have h : pushout.inr (cylι (dis.obj D) 1) i' ≫ mapCylπ i' = 𝟙 _ := pushout.inr_desc _ _ _
    let d := dis.map (pushout.desc p j sq.w)
    have h₁ : pushout.inl (mapCylι i') q' ≫ g ≫ d = mapCylπ i' ≫ dis.map p :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d) gl).trans
        ((Category.assoc _ _ _).trans (congrArg (mapCylπ i' ≫ ·)
          ((dis.map_comp _ _).symm.trans (congrArg dis.map (pushout.inl_desc _ _ _))))))
    exact (Category.assoc _ _ _).trans ((congrArg (pushout.inr (cylι (dis.obj D) 1) i' ≫ ·)
      h₁).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dis.map p) h).trans
        (Category.id_comp _))))
  have uf : u ≫ f = dis.map α ≫ leftEnd A B := by
    let m := mapCylToJoin (i ≫ α) (q ≫ β)
    exact (Category.assoc _ _ _).trans ((congrArg (pushout.inr (cylι (dis.obj D) 1) i' ≫ ·)
      wl).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) br).trans
        ((Category.assoc _ _ _).trans (congrArg (dis.map α ≫ ·) (pushout.inr_desc _ _ _))))))
  let y₀ : (dis.obj P).BasePoint := { pt := y, map_pt := fun g ↦ hy g }
  let z := y₀.map u
  let M : MotSpaceFtOn S := z.toPointed
  have hM : M.basePoint = z := BasePoint.basePoint_toPointed _
  have pl : M.basePoint.map l₀ = (ptSpace Y).basePoint := by
    rw [hM]
    ext V
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app ul V)
      (op ⦋0⦌)) (y V)).trans (hp V)
  have pr : M.basePoint.map r₀ = MotSpaceFtOn.basePoint (S := S) (suspSmash A B) := by
    rw [hM]
    ext V
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app uf V)
      (op ⦋0⦌)) (y V)
    exact (congrArg (((collapse A B).app V).app (op ⦋0⦌)) h).trans
      (collapse_app_mk_point A B V (op ⦋0⦌) (α.app V (y V)) (end' 0 (op ⦋0⦌)))
  exact (PtA1Iso.of_equiv (MotSpaceFtOn.homOfUnderlying M _ l₀ pl) hl₀).symm.trans
    (PtA1Iso.of_equiv (MotSpaceFtOn.homOfUnderlying M _ r₀ pr) hr₀)

end JoinCover

end AtlasOfSpheres

end
