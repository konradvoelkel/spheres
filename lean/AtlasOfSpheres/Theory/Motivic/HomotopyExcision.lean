import AtlasOfSpheres.Theory.Motivic.OctonionicLine

/-!
# Squares over the complement of a closed part

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a map `f : F ⟶ G` of presheaves of points and a part `P` of `G` let `HoCart f P` say that `G` is
the homotopy pushout of `F` and `P` along the preimage of `P` in `F`. If `P` is the complement of a
closed subscheme, this says that `f` is a neighbourhood of it for the A¹-homotopy type.

Main results: `HoCart.of_locSquare`, a locally cocartesian square gives this, by the hypothesis
`NisnevichLocal S`; `hoCart_comp_iff`, pasting; `HoCart.of_equiv`, equivalences give this.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}} {E F G : Pts S}

lemma Part.ι_injective (P : Part G) (V) : Function.Injective (P.ι.app V) :=
  fun _ _ h ↦ Subtype.ext h

lemma Part.restr_w (f : F ⟶ G) (P : Part G) : (P.comap f).ι ≫ f = Part.restr f P ≫ P.ι := rfl

/-- `G` is the homotopy pushout of `F` and `P` along the preimage of `P` in `F`. -/
def HoCart (f : F ⟶ G) (P : Part G) : Prop :=
  IsA1Equiv (dis.map (pushout.desc f P.ι (Part.restr_w f P)))

/-- A square that is locally a pushout, with the open corner enlarged. -/
theorem LocSquare.enlarge {A B C Y : Pts S} {i : A ⟶ B} {q : A ⟶ C} {p : B ⟶ Y} {j : C ⟶ Y}
    (sq : LocSquare i q p j) (R : Part Y) (hj : ∀ V c, R.mem V (j.app V c)) :
    LocSquare (R.comap p).ι (Part.restr p R) p R.ι where
  w := rfl
  inj_i := (R.comap p).ι_injective
  inj_j := R.ι_injective
  pull V b c h := ⟨⟨b, by
    change R.mem V (p.app V b)
    rw [h]
    exact c.2⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, k⟩ := sq.cover V y
    refine ⟨T, hT, fun W g hg ↦ (k g hg).imp (fun ⟨c, hc⟩ ↦ ⟨⟨Y.map g.op y, ?_⟩, rfl⟩) id⟩
    rw [← hc]
    exact hj _ c
  glue V b b' h := by
    obtain ⟨T, hT, k⟩ := sq.glue V b b' h
    refine ⟨T, hT, fun W g hg ↦ (k g hg).imp id fun ⟨a, ha⟩ ↦ ⟨⟨B.map g.op b, ?_⟩, rfl⟩⟩
    change R.mem _ (p.app _ (B.map g.op b))
    rw [← ha]
    have e : p.app _ (i.app _ a) = j.app _ (q.app _ a) := congrArg (fun t ↦ t.app _ a) sq.w
    rw [e]
    exact hj _ _

theorem HoCart.of_locSquare (H : NisnevichLocal S) {f : F ⟶ G} {P : Part G}
    (h : LocSquare (P.comap f).ι (Part.restr f P) f P.ι) : HoCart f P := H _ h.isLocBij

/-- *Pasting of homotopy cocartesian squares*, for maps out of the pushouts. -/
theorem isA1Equiv_desc_paste {A₁ B₁ A₂ B₂ C Y : Pts S} {i₁ : A₁ ⟶ B₁} {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂}
    {i₂ : A₂ ⟶ B₂} {q : A₂ ⟶ C} {p : B₂ ⟶ Y} {j : C ⟶ Y} (hi : ∀ V, Function.Injective (i₂.app V))
    (w₁ : i₁ ≫ b = a ≫ i₂) (w₂ : i₂ ≫ p = q ≫ j) (w : i₁ ≫ b ≫ p = (a ≫ q) ≫ j)
    (h : IsA1Equiv (dis.map (pushout.desc b i₂ w₁))) :
    IsA1Equiv (dis.map (pushout.desc (b ≫ p) j w)) ↔
      IsA1Equiv (dis.map (pushout.desc p j w₂)) := by
  let d : pushout i₁ a ⟶ B₂ := pushout.desc b i₂ w₁
  let r : A₂ ⟶ pushout i₁ a := pushout.inr i₁ a
  have hr (V) : Function.Injective (r.app V) := fun x y h ↦ hi V (by
    have e : r ≫ d = i₂ := pushout.inr_desc _ _ _
    rw [← e]
    exact congrArg (d.app V) h)
  have k := isA1Equiv_pushoutMap (i := r) (q := q) (i' := i₂) (q' := q) hr hi
    (a := 𝟙 A₂) (b := d) (c := 𝟙 C) (isA1Equiv_of_isIso (dis.map (𝟙 A₂))) h
    (isA1Equiv_of_isIso (dis.map (𝟙 C)))
    ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have t := (IsPushout.of_hasPushout i₁ a).paste_vert (IsPushout.of_hasPushout r q)
  let e : pushout i₁ (a ≫ q) ≅ pushout r q := (IsPushout.of_hasPushout _ _).isoIsPushout _ _ t
  have u : pushout.map i₁ (a ≫ q) i₂ q b (𝟙 C) a w₁.symm (Category.comp_id _).symm = e.hom ≫
      pushout.map r q i₂ q d (𝟙 C) (𝟙 A₂) ((pushout.inr_desc _ _ _).trans
        (Category.id_comp _).symm).symm ((Category.comp_id _).trans
          (Category.id_comp _).symm).symm := by
    refine pushout.hom_ext ?_ ?_
    · rw [IsPushout.inl_isoIsPushout_hom_assoc]
      simp [d]
    · rw [IsPushout.inr_isoIsPushout_hom_assoc]
      simp
  have m := (isA1Equiv_of_isIso (dis.map e.hom)).comp k
  rw [← Functor.map_comp, ← u] at m
  exact isA1Equiv_desc_iff (e₁ := w₁) (e₂ := Category.comp_id _) m w w₂ rfl
    (Category.id_comp _).symm

/-- Equivalences on the left of a square, for maps out of the pushout. -/
theorem isA1Equiv_desc_of_equiv {A B C Y : Pts S} {i : A ⟶ B} {q : A ⟶ C} {p : B ⟶ Y} {j : C ⟶ Y}
    (hi : ∀ V, Function.Injective (i.app V)) (w : i ≫ p = q ≫ j) (hp : IsA1Equiv (dis.map p))
    (hq : IsA1Equiv (dis.map q)) : IsA1Equiv (dis.map (pushout.desc p j w)) := by
  have m := isA1Equiv_pushoutMap (i := i) (q := 𝟙 A) (i' := i) (q' := q) hi hi (a := 𝟙 A)
    (b := 𝟙 B) (c := q) (isA1Equiv_of_isIso (dis.map (𝟙 A))) (isA1Equiv_of_isIso (dis.map (𝟙 B)))
    hq ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
  have w' : i ≫ p = 𝟙 A ≫ i ≫ p := (Category.id_comp _).symm
  refine (isA1Equiv_desc_iff (e₁ := (Category.comp_id _).trans (Category.id_comp _).symm)
    (e₂ := rfl) m w' w (Category.id_comp _).symm w).1 ?_
  let r : pushout i (𝟙 A) ⟶ B := pushout.desc (𝟙 B) i
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hr : IsIso r := by
    refine ⟨pushout.inl _ _, pushout.hom_ext ?_ ?_, pushout.inl_desc _ _ _⟩
    · rw [← Category.assoc, pushout.inl_desc, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, pushout.inr_desc, Category.comp_id, pushout.condition,
        Category.id_comp]
  have e : pushout.desc p (i ≫ p) w' = r ≫ p := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc, ← Category.assoc, pushout.inl_desc, Category.id_comp]
    · rw [pushout.inr_desc, ← Category.assoc, pushout.inr_desc]
  rw [e, Functor.map_comp]
  exact (isA1Equiv_of_isIso (dis.map r)).comp hp

/-- *Pasting.* If `f` is a neighbourhood of the complement of `P` in `F`, then `f ≫ g` is one in
`G` if and only if `g` is. -/
theorem hoCart_comp_iff {f : E ⟶ F} {g : F ⟶ G} {P : Part G} (h : HoCart f (P.comap g)) :
    HoCart (f ≫ g) P ↔ HoCart g P :=
  isA1Equiv_desc_paste (P.comap g).ι_injective (Part.restr_w f _) (Part.restr_w g P)
    (Part.restr_w (f ≫ g) P) h

/-- Pasting of four squares. -/
theorem hoCart_comp₄ {A B : Pts S} {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ F} {k : F ⟶ G} {P : Part G}
    (h₄ : HoCart k P) (h₃ : HoCart h (P.comap k)) (h₂ : HoCart g ((P.comap k).comap h))
    (h₁ : HoCart f (((P.comap k).comap h).comap g)) : HoCart (f ≫ g ≫ h ≫ k) P :=
  (hoCart_comp_iff (g := g ≫ h ≫ k) h₁).2
    ((hoCart_comp_iff (g := h ≫ k) h₂).2 ((hoCart_comp_iff h₃).2 h₄))

/-- *Equivalences* that restrict to equivalences give homotopy cocartesian squares. -/
theorem HoCart.of_equiv {f : F ⟶ G} {P : Part G} (hf : IsA1Equiv (dis.map f))
    (hP : IsA1Equiv (dis.map (Part.restr f P))) : HoCart f P :=
  isA1Equiv_desc_of_equiv (P.comap f).ι_injective (Part.restr_w f P) hf hP

end AtlasOfSpheres

end
