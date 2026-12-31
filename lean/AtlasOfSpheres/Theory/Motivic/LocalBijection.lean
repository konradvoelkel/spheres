import AtlasOfSpheres.Theory.Motivic.LineHomotopy
import AtlasOfSpheres.Theory.Motivic.SmoothNisnevich

/-!
# Gluing presheaves of points along Nisnevich squares, from one hypothesis

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A map of presheaves of sets is *locally bijective* (`IsLocBij`) when it is injective and surjective
up to Nisnevich covers. The hypothesis `NisnevichLocal S` says that such a map is an
A¹-equivalence. For noetherian `S` of finite dimension this is expected from the comparison of
Nisnevich descent with excision for distinguished squares (Morel–Voevodsky); it is not proved here
and no statement of the literature was compared with it. Every theorem that uses it says so in
its statement.

From it: a map between two squares that are pushouts locally for the Nisnevich topology is an
A¹-equivalence when it is one on the three corners (`isA1Equiv_of_locSquare`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite SSet
open AtlasOfSpheres.SPsh AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- A sieve on a scheme of finite type that generates a Nisnevich covering of smooth schemes. -/
def NisCover {V : SmFtSite S} (T : Sieve V) : Prop :=
  T.functorPushforward (SmFtSite.toSm S) ∈ smNisnevichTopology S ((SmFtSite.toSm S).obj V)

lemma nisCover_top (V : SmFtSite S) : NisCover (⊤ : Sieve V) := by
  rw [NisCover, Sieve.functorPushforward_top]
  exact GrothendieckTopology.top_mem _ _

/-- A map of presheaves of sets that is bijective up to Nisnevich covers. -/
structure IsLocBij {F G : Pts S} (f : F ⟶ G) : Prop where
  /-- Two points with the same image agree locally. -/
  inj : ∀ (V : SmFtSite S) (x y : F.obj (op V)), f.app _ x = f.app _ y →
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g → F.map g.op x = F.map g.op y
  /-- Every point lifts locally. -/
  surj : ∀ (V : SmFtSite S) (y : G.obj (op V)),
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g → ∃ x, f.app _ x = G.map g.op y

variable (S) in
/-- *The hypothesis*: a locally bijective map of presheaves of sets is an A¹-equivalence. -/
def NisnevichLocal : Prop := ∀ ⦃F G : Pts S⦄ (f : F ⟶ G), IsLocBij f → IsA1Equiv (dis.map f)

/-- A square of presheaves of sets that is a pullback, and locally a pushout, with injective
horizontal maps: `j : C ⟶ Y` is a part of `Y`, and `p : B ⟶ Y` is a neighbourhood of the rest. -/
structure LocSquare {A B C Y : Pts S} (i : A ⟶ B) (q : A ⟶ C) (p : B ⟶ Y) (j : C ⟶ Y) : Prop where
  /-- The square commutes. -/
  w : i ≫ p = q ≫ j
  /-- `i` is injective. -/
  inj_i : ∀ V, Function.Injective (i.app V)
  /-- `j` is injective. -/
  inj_j : ∀ V, Function.Injective (j.app V)
  /-- The square is a pullback. -/
  pull : ∀ V b c, p.app V b = j.app V c → ∃ a, i.app V a = b
  /-- `B` and `C` cover `Y`. -/
  cover : ∀ (V : SmFtSite S) (y : Y.obj (op V)), ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V),
    T g → (∃ c, j.app _ c = Y.map g.op y) ∨ ∃ b, p.app _ b = Y.map g.op y
  /-- `p` is injective away from `C`. -/
  glue : ∀ (V : SmFtSite S) (b b' : B.obj (op V)), p.app _ b = p.app _ b' →
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      B.map g.op b = B.map g.op b' ∨ ∃ a, i.app _ a = B.map g.op b

namespace LocSquare

variable {A B C Y : Pts S} {i : A ⟶ B} {q : A ⟶ C} {p : B ⟶ Y} {j : C ⟶ Y}

/-- The pushout of a square that is locally a pushout maps to its corner by a locally bijective
map. -/
lemma isLocBij (h : LocSquare i q p j) : IsLocBij (pushout.desc p j h.w) := by
  let d := pushout.desc p j h.w
  let l : B ⟶ pushout i q := pushout.inl i q
  let r : C ⟶ pushout i q := pushout.inr i q
  have hl (V) (b : B.obj V) : d.app V (l.app V b) = p.app V b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc p j h.w) V) b
  have hr (V) (c : C.obj V) : d.app V (r.app V c) = j.app V c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc p j h.w) V) c
  have hq (V) (a : A.obj V) : l.app V (i.app V a) = r.app V (q.app V a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition (f := i) (g := q)) V) a
  have hj (V) (z : (pushout i q).obj V) : (∃ b, l.app V b = z) ∨ ∃ c, r.app V c = z := by
    have sq := (IsPushout.of_hasPushout i q).map ((evaluation _ _).obj V)
    obtain ⟨k, x, hx⟩ := Types.jointly_surjective_of_isColimit sq.isColimit z
    rcases k with _ | _ | _
    · refine .inl ⟨i.app V x, ?_⟩
      rw [← hx]
      exact (ConcreteCategory.congr_hom (sq.cocone.w WalkingSpan.Hom.fst) x)
    · exact .inl ⟨x, hx⟩
    · exact .inr ⟨x, hx⟩
  -- a point of `B` over a point of `C` is glued to it
  have bc (V) (b : B.obj V) (c : C.obj V) (e : p.app V b = j.app V c) :
      l.app V b = r.app V c := by
    obtain ⟨a, rfl⟩ := h.pull V b c e
    rw [hq]
    refine congrArg _ (h.inj_j V ?_)
    rw [← e]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h.w V) a).symm
  constructor
  · intro V x y e
    change d.app _ x = d.app _ y at e
    rcases hj _ x with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> rcases hj _ y with ⟨b', rfl⟩ | ⟨c', rfl⟩
    · rw [hl, hl] at e
      obtain ⟨T, hT, k⟩ := h.glue V b b' e
      refine ⟨T, hT, fun W g hg ↦ ?_⟩
      rw [← NatTrans.naturality_apply l, ← NatTrans.naturality_apply l]
      rcases k g hg with k | ⟨a, ha⟩
      · rw [k]
      · have hb : p.app _ (B.map g.op b) = j.app _ (q.app _ a) := by
          rw [← ha]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) a
        have hb' : p.app _ (B.map g.op b') = j.app _ (q.app _ a) := by
          rw [← hb, NatTrans.naturality_apply p, NatTrans.naturality_apply p, e]
        rw [bc _ _ _ hb, bc _ _ _ hb']
    · rw [hl, hr] at e
      exact ⟨⊤, nisCover_top V, fun W g _ ↦ by rw [bc _ _ _ e]⟩
    · rw [hl, hr] at e
      exact ⟨⊤, nisCover_top V, fun W g _ ↦ by rw [bc _ _ _ e.symm]⟩
    · rw [hr, hr] at e
      exact ⟨⊤, nisCover_top V, fun W g _ ↦ by rw [h.inj_j _ e]⟩
  · intro V y
    obtain ⟨T, hT, k⟩ := h.cover V y
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases k g hg with ⟨c, hc⟩ | ⟨b, hb⟩
    · exact ⟨r.app _ c, (hr _ c).trans hc⟩
    · exact ⟨l.app _ b, (hl _ b).trans hb⟩

end LocSquare

lemma isPushout_dis {A B C P : Pts S} {i : A ⟶ B} {q : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    (h : IsPushout i q l r) : IsPushout (dis.map i) (dis.map q) (dis.map l) (dis.map r) := h.map dis

lemma mono_dis {A B : Pts S} {i : A ⟶ B} (h : ∀ V, Function.Injective (i.app V)) (V) :
    Mono ((dis.map i).app V) := by
  have (n : SimplexCategoryᵒᵖ) : Mono (((dis.map i).app V).app n) :=
    (mono_iff_injective (i.app V)).2 (h V)
  exact NatTrans.mono_of_mono_app _

/-- *Gluing*: a map between two locally cocartesian squares is an A¹-equivalence if it is one on
the three corners. -/
theorem isA1Equiv_of_locSquare (H : NisnevichLocal S) {A B C Y A' B' C' Y' : Pts S}
    {i : A ⟶ B} {q : A ⟶ C} {p : B ⟶ Y} {j : C ⟶ Y}
    {i' : A' ⟶ B'} {q' : A' ⟶ C'} {p' : B' ⟶ Y'} {j' : C' ⟶ Y'}
    (sq : LocSquare i q p j) (sq' : LocSquare i' q' p' j')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {f : Y ⟶ Y'}
    (ha : IsA1Equiv (dis.map a)) (hb : IsA1Equiv (dis.map b)) (hc : IsA1Equiv (dis.map c))
    (wi : i ≫ b = a ≫ i') (wq : q ≫ c = a ≫ q') (wp : p ≫ f = b ≫ p') (wj : j ≫ f = c ≫ j') :
    IsA1Equiv (dis.map f) := by
  let m : pushout i q ⟶ pushout i' q' := pushout.map i q i' q' b c a wi.symm wq.symm
  have hm : IsA1Equiv (dis.map m) := by
    refine isA1Equiv_of_isPushout_of_isPushout (isPushout_dis (.of_hasPushout i q))
      (isPushout_dis (.of_hasPushout i' q')) (mono_dis sq.inj_i) (mono_dis sq'.inj_i) ha hb hc
      ?_ ?_ ?_ ?_
    · rw [← Functor.map_comp, ← Functor.map_comp, wi]
    · rw [← Functor.map_comp, ← Functor.map_comp, wq]
    · rw [← Functor.map_comp, ← Functor.map_comp, pushout.inl_desc]
    · rw [← Functor.map_comp, ← Functor.map_comp, pushout.inr_desc]
  refine .of_precomp (H _ sq.isLocBij) ?_
  have e : pushout.desc p j sq.w ≫ f = m ≫ pushout.desc p' j' sq'.w := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, wp, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
    · rw [pushout.inr_desc_assoc, wj, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
  rw [← Functor.map_comp, e, Functor.map_comp]
  exact hm.comp (H _ sq'.isLocBij)

end AtlasOfSpheres

end
