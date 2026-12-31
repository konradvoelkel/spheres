import AtlasOfSpheres.Theory.Motivic.QuaternionicJoin

/-!
# The join square

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `A` be the presheaf of pairs `(e, n)` with the plane of `e` inside `K` and `n ≠ 0` orthogonal to
it, and `A₀` the part with `n` in `H`. The square with corners `A₀`, `A`, `H ∖ 0` and `𝔸⁶ ∖ 0` is
homotopy cocartesian (`isA1Equiv_joinMap`).

Main result: `isA1Equiv_joinGlued`, from the hypothesis `NisnevichLocal S`. The homotopy pushout of
the pairs with `n` in `H` and of `H ∖ 0` is equivalent to that of all pairs and of `𝔸⁶ ∖ 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- *Changing the second leg*: if the square with corners `A₀`, `A`, `C₀`, `C` is homotopy
cocartesian, then the pushouts of `B ⟵ A₀ ⟶ C₀` and `B ⟵ A ⟶ C` are A¹-equivalent. -/
theorem isA1Equiv_pushout_change {A₀ A B C₀ C : Pts S} {i : A₀ ⟶ A} {b : A ⟶ B} {q₀ : A₀ ⟶ C₀}
    {q : A ⟶ C} {c : C₀ ⟶ C} (hb : ∀ V, Function.Injective (b.app V)) (w : i ≫ q = q₀ ≫ c)
    (h : IsA1Equiv (dis.map (pushout.desc q c w))) :
    IsA1Equiv (dis.map (pushout.map (i ≫ b) q₀ b q (𝟙 B) c i (Category.comp_id _).symm w)) := by
  let r : A ⟶ pushout i q₀ := pushout.inl i q₀
  have k := isA1Equiv_pushoutMap (i := b) (q := r) (i' := b) (q' := q) hb hb (a := 𝟙 A) (b := 𝟙 B)
    (c := pushout.desc q c w) (isA1Equiv_of_isIso (dis.map (𝟙 A)))
    (isA1Equiv_of_isIso (dis.map (𝟙 B))) h rfl
    ((pushout.inl_desc _ _ _).trans (Category.id_comp _).symm)
  have p := ((IsPushout.of_hasPushout i q₀).flip.paste_vert (IsPushout.of_hasPushout b r).flip).flip
  let e : pushout (i ≫ b) q₀ ≅ pushout b r := (IsPushout.of_hasPushout _ _).isoIsPushout _ _ p
  have w' : pushout.map (i ≫ b) q₀ b q (𝟙 B) c i (Category.comp_id _).symm w = e.hom ≫
      pushout.map b r b q (𝟙 B) (pushout.desc q c w) (𝟙 A) rfl
        ((pushout.inl_desc _ _ _).trans (Category.id_comp _).symm).symm := by
    refine pushout.hom_ext ?_ ?_
    · rw [IsPushout.inl_isoIsPushout_hom_assoc]
      simp
    · rw [IsPushout.inr_isoIsPushout_hom_assoc]
      simp
  rw [w', Functor.map_comp]
  exact (isA1Equiv_of_isIso (dis.map e.hom)).comp k

/-- *Maps out of equivalent pushouts* are A¹-equivalences together. -/
theorem isA1Equiv_desc_iff {A B C A' B' C' Y : Pts S} {i : A ⟶ B} {q : A ⟶ C} {i' : A' ⟶ B'}
    {q' : A' ⟶ C'} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {e₁ : i ≫ b = a ≫ i'}
    {e₂ : q ≫ c = a ≫ q'} (m : IsA1Equiv (dis.map (pushout.map i q i' q' b c a e₁.symm e₂.symm)))
    {h : B ⟶ Y} {k : C ⟶ Y} (w : i ≫ h = q ≫ k) {h' : B' ⟶ Y} {k' : C' ⟶ Y}
    (w' : i' ≫ h' = q' ≫ k') (eh : h = b ≫ h') (ek : k = c ≫ k') :
    IsA1Equiv (dis.map (pushout.desc h k w)) ↔ IsA1Equiv (dis.map (pushout.desc h' k' w')) := by
  have e : pushout.desc h k w = pushout.map i q i' q' b c a e₁.symm e₂.symm ≫
      pushout.desc h' k' w' := by
    subst eh ek
    refine pushout.hom_ext ?_ ?_ <;> simp
  rw [e, Functor.map_comp]
  exact ⟨fun t ↦ .of_precomp m t, fun t ↦ m.comp t⟩

/-- *Comparing two covers*: if the maps of the first parts and of the overlaps are equivalences,
the square of the second parts is homotopy cocartesian. -/
theorem isA1Equiv_desc_of_cover (H : NisnevichLocal S) {A₁₂ A₁ A₂ A C₁₂ C₁ C₂ C : Pts S}
    {i : A₁₂ ⟶ A₁} {j : A₁₂ ⟶ A₂} {u : A₁ ⟶ A} {v : A₂ ⟶ A} (sA : LocSquare i j u v)
    {i' : C₁₂ ⟶ C₁} {j' : C₁₂ ⟶ C₂} {u' : C₁ ⟶ C} {v' : C₂ ⟶ C} (sC : LocSquare i' j' u' v')
    {a₁₂ : A₁₂ ⟶ C₁₂} {a₁ : A₁ ⟶ C₁} {a₂ : A₂ ⟶ C₂} {a : A ⟶ C} (w₁ : i ≫ a₁ = a₁₂ ≫ i')
    (w₂ : j ≫ a₂ = a₁₂ ≫ j') (w₃ : u ≫ a = a₁ ≫ u') (w₄ : v ≫ a = a₂ ≫ v')
    (h₁₂ : IsA1Equiv (dis.map a₁₂)) (h₁ : IsA1Equiv (dis.map a₁)) :
    IsA1Equiv (dis.map (pushout.desc a v' w₄)) := by
  have m₁ := isA1Equiv_pushout_excision H sA a₂
  have m₂ := isA1Equiv_pushoutMap sA.inj_i sC.inj_i (q := j ≫ a₂) (q' := j') (a := a₁₂) (b := a₁)
    (c := 𝟙 C₂) h₁₂ h₁ (isA1Equiv_of_isIso (dis.map (𝟙 C₂))) w₁
    ((Category.comp_id _).trans w₂)
  have m₃ : IsA1Equiv (dis.map (pushout.desc u' v' sC.w)) := H _ sC.isLocBij
  have w : i ≫ u ≫ a = (j ≫ a₂) ≫ v' := by rw [← Category.assoc, sA.w, Category.assoc, w₄,
    Category.assoc]
  refine (isA1Equiv_desc_iff (e₁ := sA.w) (e₂ := Category.comp_id _) m₁
    (h := u ≫ a) (k := v') w w₄ rfl (Category.id_comp _).symm).1 ?_
  exact (isA1Equiv_desc_iff (e₁ := w₁) (e₂ := (Category.comp_id _).trans w₂) m₂ w sC.w w₃
    (Category.id_comp _).symm).2 m₃

/-- Replacing the corners of a homotopy cocartesian square by equivalent ones. -/
theorem isA1Equiv_desc_replace {A₀ A₂ A C₀ C₂ C : Pts S} {v₀ : A₀ ⟶ A} {v : A₂ ⟶ A} {t₀ : A₀ ⟶ C₀}
    {t : A₂ ⟶ C₂} {a : A ⟶ C} {c₀ : C₀ ⟶ C} {c : C₂ ⟶ C} (r : A₀ ⟶ A₂) (s : C₀ ⟶ C₂)
    (hv₀ : ∀ V, Function.Injective (v₀.app V)) (hv : ∀ V, Function.Injective (v.app V))
    (w₀ : v₀ ≫ a = t₀ ≫ c₀) (w : v ≫ a = t ≫ c) (wr : v₀ = r ≫ v) (ws : c₀ = s ≫ c)
    (wt : t₀ ≫ s = r ≫ t) (hr : IsA1Equiv (dis.map r)) (hs : IsA1Equiv (dis.map s))
    (h : IsA1Equiv (dis.map (pushout.desc a c w))) :
    IsA1Equiv (dis.map (pushout.desc a c₀ w₀)) := by
  have m := isA1Equiv_pushoutMap hv₀ hv (a := r) (b := 𝟙 A) (c := s) hr
    (isA1Equiv_of_isIso (dis.map (𝟙 A))) hs ((Category.comp_id _).trans wr) wt
  exact (isA1Equiv_desc_iff (e₁ := (Category.comp_id _).trans wr) (e₂ := wt) m w₀ w
    (Category.id_comp _).symm ws).2 h

/-- The pushouts of `B₀ ⟵ A₀ ⟶ C₀` and `B ⟵ A ⟶ C` are equivalent if `B₀ ⟶ B` is an equivalence
and the square with corners `A₀`, `A`, `C₀`, `C` is homotopy cocartesian. -/
theorem isA1Equiv_pushout_change' {A₀ A B₀ B C₀ C : Pts S} {i₀ : A₀ ⟶ B₀} {i : A ⟶ B}
    {q₀ : A₀ ⟶ C₀} {q : A ⟶ C} {a : A₀ ⟶ A} {b : B₀ ⟶ B} {c : C₀ ⟶ C}
    (hi₀ : ∀ V, Function.Injective (i₀.app V)) (hi : ∀ V, Function.Injective (i.app V))
    (ha : ∀ V, Function.Injective (a.app V)) (wi : i₀ ≫ b = a ≫ i) (w : a ≫ q = q₀ ≫ c)
    (hb : IsA1Equiv (dis.map b)) (h : IsA1Equiv (dis.map (pushout.desc q c w))) :
    IsA1Equiv (dis.map (pushout.map i₀ q₀ i q b c a wi.symm w)) := by
  have hai (V) : Function.Injective ((a ≫ i).app V) := by
    rw [NatTrans.comp_app]
    exact (hi V).comp (ha V)
  have m := isA1Equiv_pushoutMap hi₀ hai (q := q₀) (q' := q₀) (a := 𝟙 A₀) (b := b) (c := 𝟙 C₀)
    (isA1Equiv_of_isIso (dis.map (𝟙 _))) hb (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    (wi.trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have k := m.comp (isA1Equiv_pushout_change hi w h)
  rw [← Functor.map_comp] at k
  convert k using 2
  refine pushout.hom_ext ?_ ?_ <;> simp

namespace OP2.Symplectic

variable (S)

/-- Both components are nonzero. -/
abbrev VCond.nzKH : VCond S := (VCond.nzK S).and (VCond.nzH S)

/-- The nonzero vectors in `H`. -/
abbrev VCond.nz₀ : VCond S := (VCond.nzH S).inH

/-- The inclusion of the pairs with `n_H ≠ 0`. -/
def pairsHIncl : pairsP (VCond.nzH S) ⟶ pairsP (VCond.nz S) := pairsIncl fun _ _ h ↦ nz_of_inH h

/-- The inclusion of the vectors with `n_H ≠ 0`. -/
def vecsHIncl : vecsP (VCond.nzH S) ⟶ vecsP (VCond.nz S) := vecsIncl fun _ _ h ↦ nz_of_inH h

/-- The pairs with `n ≠ 0` in `H`, in those with `n_H ≠ 0`. -/
def pairsH₀ : pairsP (VCond.nz₀ S) ⟶ pairsP (VCond.nzH S) :=
  pairsIncl (E := (VCond.nzH S).inH) fun _ _ h ↦ h.1

/-- The vectors `n ≠ 0` in `H`, in those with `n_H ≠ 0`. -/
def vecsH₀ : vecsP (VCond.nz₀ S) ⟶ vecsP (VCond.nzH S) :=
  vecsIncl (E := (VCond.nzH S).inH) fun _ _ h ↦ h.1

/-- The inclusion of the pairs with `n_K ≠ 0`. -/
def pairsKIncl : pairsP (VCond.nzK S) ⟶ pairsP (VCond.nz S) := pairsIncl fun _ _ h ↦ nz_of_inK h

/-- The inclusion of the vectors with `n_K ≠ 0`. -/
def vecsKIncl : vecsP (VCond.nzK S) ⟶ vecsP (VCond.nz S) := vecsIncl fun _ _ h ↦ nz_of_inK h

/-- The pairs with both components nonzero, in those with `n_K ≠ 0`. -/
def pairsKH : pairsP (VCond.nzKH S) ⟶ pairsP (VCond.nzK S) := pairsIncl fun _ _ h ↦ h.1

/-- The pairs with both components nonzero, in those with `n_H ≠ 0`. -/
def pairsKH' : pairsP (VCond.nzKH S) ⟶ pairsP (VCond.nzH S) := pairsIncl fun _ _ h ↦ h.2

/-- The vectors with both components nonzero, in those with `n_K ≠ 0`. -/
def vecsKH : vecsP (VCond.nzKH S) ⟶ vecsP (VCond.nzK S) := vecsIncl fun _ _ h ↦ h.1

/-- The vectors with both components nonzero, in those with `n_H ≠ 0`. -/
def vecsKH' : vecsP (VCond.nzKH S) ⟶ vecsP (VCond.nzH S) := vecsIncl fun _ _ h ↦ h.2

/-- The square of the vectors. -/
theorem locSquare_vecs : LocSquare (vecsKH S) (vecsKH' S) (vecsKIncl S) (vecsHIncl S) :=
  locSquare_tri (fun _ _ h ↦ ⟨h.1.1, h.2⟩) (fun _ _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ h ↦ ⟨nz_of_inK h.1, h.2⟩) (fun _ _ h ↦ ⟨nz_of_inH h.1, h.2⟩)
    (fun _ _ h k ↦ ⟨⟨h.1, k.1⟩, h.2⟩) fun V y h ↦ by
    obtain ⟨T, hT, k⟩ := cover_nz V y.2.1 h.1
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    have p := ((vecsP (VCond.nz S)).map g.op ⟨y, h⟩).2
    exact (k g hg).imp (fun l ↦ ⟨l, p.2⟩) fun l ↦ ⟨l, p.2⟩

/-- The square of the pairs. -/
theorem locSquare_pairs : LocSquare (pairsKH S) (pairsKH' S) (pairsKIncl S) (pairsHIncl S) :=
  locSquare_tri (fun _ _ h ↦ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.2⟩)
    (fun _ _ h ↦ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.2⟩, h.2⟩)
    (fun _ _ h ↦ ⟨⟨h.1.1, h.1.2.1, nz_of_inK h.1.2.2⟩, h.2⟩)
    (fun _ _ h ↦ ⟨⟨h.1.1, h.1.2.1, nz_of_inH h.1.2.2⟩, h.2⟩)
    (fun _ _ h k ↦ ⟨⟨h.1.1, h.1.2.1, h.1.2.2, k.1.2.2⟩, h.2⟩) fun V y h ↦ by
    obtain ⟨T, hT, k⟩ := cover_nz V y.2.1 h.1.2.2
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    have p := ((pairsP (VCond.nz S)).map g.op ⟨y, h⟩).2
    exact (k g hg).imp (fun l ↦ ⟨⟨p.1.1, p.1.2.1, l⟩, p.2⟩) fun l ↦ ⟨⟨p.1.1, p.1.2.1, l⟩, p.2⟩

/-- The inclusion `A₀ ⟶ A`. -/
def joinIncl : pairsP (VCond.nz₀ S) ⟶ pairsP (VCond.nz S) := pairsIncl fun _ _ h ↦ nz_of_inH h.1

/-- The inclusion of `H ∖ 0` in `𝔸⁶ ∖ 0`. -/
def hIncl : vecsP (VCond.nz₀ S) ⟶ vecsP (VCond.nz S) := vecsIncl fun _ _ h ↦ nz_of_inH h.1

variable {S}

lemma pairsHIncl_w : pairsHIncl S ≫ toVec (VCond.nz S) = toVec (VCond.nzH S) ≫ vecsHIncl S := rfl

lemma joinIncl_w : joinIncl S ≫ toVec (VCond.nz S) = toVec (VCond.nz₀ S) ≫ hIncl S := rfl

/-- The square of the pairs and vectors with `n_H ≠ 0` is homotopy cocartesian. -/
theorem isA1Equiv_joinMapH (H : NisnevichLocal S) : IsA1Equiv (dis.map
    (pushout.desc (toVec (VCond.nz S)) (vecsHIncl S) pairsHIncl_w)) :=
  isA1Equiv_desc_of_cover H (locSquare_pairs S) (locSquare_vecs S) (a₁₂ := toVec (VCond.nzKH S))
    (a₁ := toVec (VCond.nzK S)) rfl rfl rfl pairsHIncl_w
    (isA1Equiv_toVec H fun V n (h : (VCond.nzKH S).mem V n) ↦ h.1) (isA1Equiv_toVec H fun _ _ h ↦ h)

lemma scaleK_nzH (V : SmFtSite S) (n : Vec (Fun V)) (t : Fun V) (h : (VCond.nzH S).mem V n) :
    (VCond.nzH S).mem V (n.scaleK t) := h

/-- *The join square is homotopy cocartesian.* -/
theorem isA1Equiv_joinMap (H : NisnevichLocal S) : IsA1Equiv (dis.map
    (pushout.desc (toVec (VCond.nz S)) (hIncl S) joinIncl_w)) :=
  isA1Equiv_desc_replace (pairsH₀ S) (vecsH₀ S)
    (fun _ _ _ h ↦ Subtype.ext (congrArg (fun t ↦ t.1) h))
    (fun _ _ _ h ↦ Subtype.ext (congrArg (fun t ↦ t.1) h)) joinIncl_w pairsHIncl_w rfl rfl rfl
    (isA1Equiv_pairs_inH (VCond.nzH S) scaleK_nzH) (isA1Equiv_vecs_inH (VCond.nzH S) scaleK_nzH)
    (isA1Equiv_joinMapH H)

/-! ## The glued spaces -/

variable (S)

/-- The inclusion of the pairs with `n ≠ 0`. -/
def pairsNz : pairsP (VCond.nz S) ⟶ pairsP (VCond.all S) := pairsIncl fun _ _ _ ↦ trivial

/-- The inclusion of the pairs with `n ≠ 0` in `H`. -/
def pairsNz₀ : pairsP (VCond.nz₀ S) ⟶ pairsP (VCond.all S).inH :=
  pairsIncl fun _ _ h ↦ ⟨trivial, h.2⟩

/-- The glued space of all pairs over the line. -/
def lineGlued : Pts S := pushout (pairsNz S) (toVec (VCond.nz S))

/-- The glued space of the pairs with `n` in `H`. -/
def lineGlued₀ : Pts S := pushout (pairsNz₀ S) (toVec (VCond.nz₀ S))

/-- The inclusion of the pairs with `n` in `H`. -/
def pairsInH : pairsP (VCond.all S).inH ⟶ pairsP (VCond.all S) := pairsIncl fun _ _ h ↦ h.1

/-- The map of the glued spaces. -/
def joinGlued : lineGlued₀ S ⟶ lineGlued S :=
  pushout.map _ _ _ _ (pairsInH S) (hIncl S) (joinIncl S) rfl joinIncl_w

variable {S}

lemma pairsNz_w : pairsNz₀ S ≫ pairsInH S = joinIncl S ≫ pairsNz S := rfl

lemma pairsNz₀_injective (V) : Function.Injective ((pairsNz₀ S).app V) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun t ↦ t.1) h)

lemma pairsNz_injective (V) : Function.Injective ((pairsNz S).app V) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun t ↦ t.1) h)

lemma joinIncl_injective (V) : Function.Injective ((joinIncl S).app V) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun t ↦ t.1) h)

theorem isA1Equiv_pairsInH : IsA1Equiv (dis.map (pairsInH S)) :=
  isA1Equiv_pairs_inH (VCond.all S) fun _ _ _ _ ↦ trivial

/-- *The two glued spaces are A¹-equivalent.* -/
theorem isA1Equiv_joinGlued (H : NisnevichLocal S) : IsA1Equiv (dis.map (joinGlued S)) :=
  isA1Equiv_pushout_change' pairsNz₀_injective pairsNz_injective joinIncl_injective pairsNz_w
    joinIncl_w isA1Equiv_pairsInH (isA1Equiv_joinMap H)

end OP2.Symplectic

end AtlasOfSpheres

end
