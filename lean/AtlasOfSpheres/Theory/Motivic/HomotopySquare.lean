import AtlasOfSpheres.Theory.Motivic.PlaneGlued

/-!
# Homotopies of squares

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `A ⟶ B` be injective and let `K : B × 𝔸¹ ⟶ Y`, `K' : A × 𝔸¹ ⟶ C` be a homotopy of squares from
`A ⟶ B` to a fixed map `C ⟶ Y`. If the square is homotopy cocartesian at one integer, it is so at
every other one (`isA1Equiv_desc_homotopy_iff`, no hypothesis).

Main result: `isA1Equiv_of_homotopy_square`. If the square at `1` comes from a common neighbourhood
of the complements, and the map `A ⟶ C` at `0` is an A¹-equivalence, then so is `B ⟶ Y` at `0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- The map `f × 𝔸¹`. -/
def timesLineMap {F G : Pts S} (f : F ⟶ G) : timesLine F ⟶ timesLine G where
  app _ := TypeCat.ofHom fun x ↦ tl (f.app _ x.1) x.2
  naturality V W g := typ_ext fun x : F.obj V × Fun V.unop ↦ Prod.ext (by
    change f.app W (F.map g x.1) = G.map g (f.app V x.1)
    exact NatTrans.naturality_apply f g x.1) rfl

/-- The projection from `F × 𝔸¹`. -/
def lineFst (F : Pts S) : timesLine F ⟶ F where
  app _ := TypeCat.ofHom fun x ↦ x.1
  naturality _ _ _ := rfl

/-- The section of `F × 𝔸¹` at an integer is an A¹-equivalence. -/
lemma isA1Equiv_atInt (F : Pts S) (a : ℤ) : IsA1Equiv (dis.map (atInt F a)) := by
  let H : timesLine (timesLine F) ⟶ timesLine F :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ tl x.1.1 (x.2 * x.1.2)
      naturality := fun _ _ g ↦ typ_ext fun x ↦
        Prod.ext rfl (map_mul (pull g.unop) x.2 x.1.2).symm }
  have h := (isA1Equiv_of_lineRetract (atInt F 0) (lineFst F) rfl H
    (NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Prod.ext rfl (by
      change ((0 : ℤ) : Fun V.unop) * x.2 = ((0 : ℤ) : Fun V.unop)
      rw [Int.cast_zero, zero_mul])))
    (NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Prod.ext rfl (by
      change ((1 : ℤ) : Fun V.unop) * x.2 = x.2
      rw [Int.cast_one, one_mul])))).2
  refine .of_postcomp h ?_
  rw [← Functor.map_comp]
  exact isA1Equiv_of_isIso (dis.map (𝟙 F))

variable {A B C Y : Pts S} {i : A ⟶ B} {j : C ⟶ Y} {K : timesLine B ⟶ Y} {K' : timesLine A ⟶ C}

/-- The square at an integer commutes. -/
lemma homotopySquare_w (w : timesLineMap i ≫ K = K' ≫ j) (a : ℤ) :
    i ≫ atInt B a ≫ K = (atInt A a ≫ K') ≫ j := by
  rw [Category.assoc, ← w]
  rfl

/-- *Homotopic squares are homotopy cocartesian together.* -/
theorem isA1Equiv_desc_homotopy_iff (hi : ∀ V, Function.Injective (i.app V))
    (w : timesLineMap i ≫ K = K' ≫ j) (a b : ℤ) :
    IsA1Equiv (dis.map (pushout.desc _ _ (homotopySquare_w w a))) ↔
      IsA1Equiv (dis.map (pushout.desc _ _ (homotopySquare_w w b))) := by
  have hi' (V) : Function.Injective ((timesLineMap i).app V) := fun x y h ↦
    Prod.ext (hi V (congrArg Prod.fst h)) (congrArg (fun t ↦ t.2) h)
  let d : pushout (timesLineMap i) K' ⟶ Y := pushout.desc K j w
  suffices h : ∀ a : ℤ, IsA1Equiv (dis.map (pushout.desc _ _ (homotopySquare_w w a))) ↔
      IsA1Equiv (dis.map d) from (h a).trans (h b).symm
  intro a
  have wq : (atInt A a ≫ K') ≫ 𝟙 C = atInt A a ≫ K' := Category.comp_id _
  have m := isA1Equiv_pushoutMap (i := i) (q := atInt A a ≫ K') (i' := timesLineMap i) (q' := K')
    hi hi' (a := atInt A a) (b := atInt B a) (c := 𝟙 C) (isA1Equiv_atInt A a) (isA1Equiv_atInt B a)
    (isA1Equiv_of_isIso (dis.map (𝟙 C))) rfl wq
  have e : pushout.desc _ _ (homotopySquare_w w a) =
      pushout.map _ _ _ _ (atInt B a) (𝟙 C) (atInt A a) rfl wq.symm ≫ d := by
    refine pushout.hom_ext ?_ ?_ <;> simp [d]
  rw [e, Functor.map_comp]
  exact ⟨fun h ↦ .of_precomp m h, fun h ↦ m.comp h⟩

/-- *An excision square moved by a homotopy.* Let `A₀ ⟶ B₀` be a common neighbourhood: it gives
locally cocartesian squares over `A ⟶ B` and, through the square at `1`, over `C ⟶ Y`. If the map
`A ⟶ C` at `0` is an A¹-equivalence, then the map `B ⟶ Y` at `0` is one. -/
theorem isA1Equiv_of_homotopy_square (H : NisnevichLocal S) {A₀ B₀ : Pts S} {i₀ : A₀ ⟶ B₀}
    {a : A₀ ⟶ A} {b : B₀ ⟶ B} (sq : LocSquare i₀ a b i) (w : timesLineMap i ≫ K = K' ≫ j)
    (sq' : LocSquare i₀ (a ≫ atInt A 1 ≫ K') (b ≫ atInt B 1 ≫ K) j)
    (h : IsA1Equiv (dis.map (atInt A 0 ≫ K'))) : IsA1Equiv (dis.map (atInt B 0 ≫ K)) := by
  have hi := sq.inj_j
  -- the square at `1`
  have h₁ : IsA1Equiv (dis.map (pushout.desc _ _ (homotopySquare_w w 1))) := by
    refine .of_precomp (isA1Equiv_pushout_excision H sq (atInt A 1 ≫ K')) ?_
    rw [← Functor.map_comp]
    have e : pushout.map i₀ (a ≫ atInt A 1 ≫ K') i (atInt A 1 ≫ K') b (𝟙 C) a sq.w.symm
        (Category.comp_id _).symm ≫ pushout.desc _ _ (homotopySquare_w w 1) =
        pushout.desc _ _ sq'.w := by
      refine pushout.hom_ext ?_ ?_ <;> simp
    rw [e]
    exact H _ sq'.isLocBij
  -- the square at `0`
  have h₀ := (isA1Equiv_desc_homotopy_iff hi w 1 0).1 h₁
  have m := isA1Equiv_pushoutMap (i := i) (q := 𝟙 A) (i' := i) (q' := atInt A 0 ≫ K') hi hi
    (a := 𝟙 A) (b := 𝟙 B) (c := atInt A 0 ≫ K') (isA1Equiv_of_isIso (dis.map (𝟙 A)))
    (isA1Equiv_of_isIso (dis.map (𝟙 B))) h rfl rfl
  have e : atInt B 0 ≫ K = pushout.inl i (𝟙 A) ≫ pushout.map i (𝟙 A) i (atInt A 0 ≫ K') (𝟙 B)
      (atInt A 0 ≫ K') (𝟙 A) rfl rfl ≫ pushout.desc _ _ (homotopySquare_w w 0) := by
    simp
  rw [e, Functor.map_comp, Functor.map_comp]
  exact (isA1Equiv_of_isIso (dis.map (pushout.inl i (𝟙 A)))).comp (m.comp h₀)

end AtlasOfSpheres

end
