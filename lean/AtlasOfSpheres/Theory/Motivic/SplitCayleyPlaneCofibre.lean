import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneExcision

/-!
# The cofibre of `OP² ∖ A ⟶ OP²`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over a field `k`, `OP2.a1Iso_cone_uToOP2`: the reduced cone of $`U \to \mathbb{OP}^2` is
isomorphic in the A¹-homotopy category to the cofibre of
$`\mathbb{A}^{16} \setminus \mathbb{A}^8 \to \mathbb{A}^{16}`, both taken as presheaves of points.

## Generality

Every field.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite TauCeti
open AtlasOfSpheres.Steinberg (Fun pull)

noncomputable section

namespace AtlasOfSpheres

open AtlasOfSpheres.SPsh

/-! ## Cofibres -/

section Cofib

variable {S : Scheme.{u}}

/-- The cofibre of a map of simplicial presheaves: the target with the source collapsed to a
point. -/
def cofib {X Y : SPsh S} (f : X ⟶ Y) : SPsh S := pushout f (terminal.from X)

/-- The map of cofibres of a commutative square. -/
def cofibMap {X Y X' Y' : SPsh S} {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') : cofib f ⟶ cofib f' :=
  pushout.desc (b ≫ pushout.inl _ _) (pushout.inr _ _)
    ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pushout.inl _ _) h).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (a ≫ ·) pushout.condition).trans <|
      (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ pushout.inr _ _) (terminal.hom_ext _ _))

/-- *The cofibres of two monomorphisms that are A¹-equivalent are A¹-equivalent.* -/
lemma isA1Equiv_cofibMap {X Y X' Y' : SPsh S} {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X')
    (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') (hf : ∀ V, Mono (f.app V)) (hf' : ∀ V, Mono (f'.app V))
    (ha : IsA1Equiv a) (hb : IsA1Equiv b) : IsA1Equiv (cofibMap a b h) :=
  isA1Equiv_of_isPushout_of_isPushout (IsPushout.of_hasPushout f (terminal.from X))
    (IsPushout.of_hasPushout f' (terminal.from X')) hf hf' ha hb (isA1Equiv_of_isIso (𝟙 _)) h
    (terminal.hom_ext _ _) (pushout.inl_desc _ _ _)
    ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm)

/-- The excision of a distinguished square of two open subschemes, for `cofib`. -/
lemma isA1Equiv_cofibMap_excision (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] :
    IsA1Equiv (cofibMap (f := (rep S).map D.wv) (f' := (rep S).map D.j) ((rep S).map D.wu)
      ((rep S).map D.p) (by rw [← Functor.map_comp, ← Functor.map_comp, D.comm])) :=
  isA1Equiv_excision D (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _) _
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

variable (A : MotSpaceFtOn S)

/-- *The reduced cone of a monomorphism is its cofibre*, up to A¹-equivalence. -/
theorem a1Iso_cone_cofib {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B)
    (hf : ∀ V, Mono (f.app V)) : A1Iso (cone A f) (cofib f) := by
  have mono_cylι (X : SPsh S) (i : Fin 2) (V : (SmFtSite S)ᵒᵖ) : Mono ((cylι X i).app V) := by
    have : IsSplitMono (cylι X i) := .mk' ⟨cylπ X, cylι_π X i⟩
    exact inferInstanceAs (Mono (((evaluation _ _).obj V).map (cylι X i)))
  -- the cylinder of `f` retracts to `B`
  let b : coneCyl A f ⟶ B := pushout.desc (cylπ _ ≫ f) (𝟙 B)
    ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ f) (cylι_π _ 0)).trans <|
      (Category.id_comp f).trans (Category.comp_id f).symm)
  have hb : IsA1Equiv b := by
    refine isA1Equiv_of_objectwise _ fun V ↦ ?_
    have := mono_cylι ((MotSpaceFtOn.forget S).obj A) 0 V
    have := isWeakHomotopyEquivalence_cylι ((MotSpaceFtOn.forget S).obj A) 0 V
    have : SSet.IsWeakHomotopyEquivalence
        ((pushout.inr _ _ : B ⟶ coneCyl A f).app V) := by
      have sq := (IsPushout.of_hasPushout (cylι ((MotSpaceFtOn.forget S).obj A) 0) f).flip.map
        ((evaluation _ _).obj V)
      have : Mono (((evaluation _ _).obj V).map f) := hf V
      have : SSet.IsWeakHomotopyEquivalence
          (((evaluation _ _).obj V).map (cylι ((MotSpaceFtOn.forget S).obj A) 0)) :=
        isWeakHomotopyEquivalence_cylι _ 0 V
      exact SSet.isWeakHomotopyEquivalence_inl_of_isPushout sq
    have e : (pushout.inr _ _ : B ⟶ coneCyl A f) ≫ b = 𝟙 B := pushout.inr_desc _ _ _
    have : SSet.IsWeakHomotopyEquivalence ((pushout.inr _ _ : B ⟶ coneCyl A f).app V ≫ b.app V) := by
      rw [← NatTrans.comp_app, e]
      exact inferInstanceAs (SSet.IsWeakHomotopyEquivalence (𝟙 (B.obj V)))
    exact .of_precomp ((pushout.inr _ _ : B ⟶ coneCyl A f).app V) _
  -- the collapsed part retracts to `A`
  let a : coneBase A ⟶ (MotSpaceFtOn.forget S).obj A :=
    pushout.desc (𝟙 _) (cylπ _ ≫ pointMap A)
      ((Category.comp_id _).trans (Eq.symm <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ pointMap A) (cylι_π _ 1)).trans (Category.id_comp _)))
  have ha : IsA1Equiv a := by
    refine isA1Equiv_of_objectwise _ fun V ↦ ?_
    let t := (pushout.inl _ _ : (MotSpaceFtOn.forget S).obj A ⟶ coneBase A)
    have : SSet.IsWeakHomotopyEquivalence (t.app V) := by
      have sq := (IsPushout.of_hasPushout (pointMap A)
        (cylι ((SPsh.const S).obj Δ[0]) 1)).map ((evaluation _ _).obj V)
      have : Mono (((evaluation _ _).obj V).map (pointMap A)) := mono_pointMap_app A V
      have : SSet.IsWeakHomotopyEquivalence
          (((evaluation _ _).obj V).map (cylι ((SPsh.const S).obj Δ[0]) 1)) :=
        isWeakHomotopyEquivalence_cylι _ 1 V
      exact SSet.isWeakHomotopyEquivalence_inl_of_isPushout sq
    have e : t ≫ a = 𝟙 _ := pushout.inl_desc _ _ _
    have : SSet.IsWeakHomotopyEquivalence (t.app V ≫ a.app V) := by
      rw [← NatTrans.comp_app, e]
      exact inferInstanceAs (SSet.IsWeakHomotopyEquivalence
        (𝟙 (((MotSpaceFtOn.forget S).obj A).obj V)))
    exact .of_precomp (t.app V) _
  have wi : coneBaseι A f ≫ b = a ≫ f := by
    refine pushout.hom_ext ?_ ?_
    · have l : (pushout.inl _ _ : _ ⟶ coneBase A) ≫ coneBaseι A f =
          cylι ((MotSpaceFtOn.forget S).obj A) 1 ≫ (pushout.inl _ _ : _ ⟶ coneCyl A f) :=
        pushout.inl_desc _ _ _
      have r : (pushout.inl _ _ : _ ⟶ coneBase A) ≫ a = 𝟙 _ := pushout.inl_desc _ _ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) l).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (cylι _ 1 ≫ ·)
        (pushout.inl_desc _ _ _ : (pushout.inl _ _ : _ ⟶ coneCyl A f) ≫ b = _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (cylι_π _ 1)).trans ?_)
      exact (Category.id_comp f).trans (((congrArg (· ≫ f) r).trans
        (Category.id_comp f)).symm.trans (Category.assoc _ _ _))
    · have l : (pushout.inr _ _ : _ ⟶ coneBase A) ≫ coneBaseι A f =
          (pointMap A ▷ (SPsh.const S).obj Δ[1]) ≫ (pushout.inl _ _ : _ ⟶ coneCyl A f) :=
        pushout.inr_desc _ _ _
      have r : (pushout.inr _ _ : _ ⟶ coneBase A) ≫ a = cylπ _ ≫ pointMap A :=
        pushout.inr_desc _ _ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) l).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg ((pointMap A ▷ _) ≫ ·)
        (pushout.inl_desc _ _ _ : (pushout.inl _ _ : _ ⟶ coneCyl A f) ≫ b = _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f)
        (CartesianMonoidalCategory.whiskerRight_fst (pointMap A) _)).trans ?_)
      exact (congrArg (· ≫ f) r).symm.trans (Category.assoc _ _ _)
  have sq := isPushout_cone A f
  have sq' := IsPushout.of_hasPushout f (terminal.from ((MotSpaceFtOn.forget S).obj A))
  have w : coneBaseι A f ≫ b ≫ pushout.inl f (terminal.from _) =
      terminal.from _ ≫ pushout.inr f (terminal.from _) :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pushout.inl _ _) wi).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (a ≫ ·) pushout.condition).trans <|
      (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ pushout.inr _ _) (terminal.hom_ext _ _)
  refine .of_equiv (sq.desc (b ≫ pushout.inl _ _) (pushout.inr _ _) w) ?_
  exact isA1Equiv_of_isPushout_of_isPushout sq sq' (mono_coneBaseι_app A f) hf ha hb
    (isA1Equiv_of_isIso (𝟙 _)) wi (terminal.hom_ext _ _) (sq.inl_desc _ _ _)
    ((sq.inr_desc _ _ _).trans (Category.id_comp _).symm)

end Cofib

/-! ## Presheaves of points -/

section Points

variable {k : Type u} [Field k]

/-- A presheaf of sets, as a simplicial presheaf. -/
abbrev disc (F : (SmFtSite (specBase k))ᵒᵖ ⥤ Type u) : SPsh (specBase k) :=
  F ⋙ Functor.const SimplexCategoryᵒᵖ

variable (k) in
/-- The points of `𝔸^I`: a function for every coordinate. -/
def allPts (I : Type) : (SmFtSite (specBase k))ᵒᵖ ⥤ Type u where
  obj V := I → Fun V.unop
  map g := TypeCat.ofHom fun v ↦ pull g.unop ∘ v

variable (k) in
/-- The points of `𝔸^(I + J) ∖ 𝔸^J`: at every point one of the coordinates in `I` is
invertible. -/
def punctPts (I J : Type) : (SmFtSite (specBase k))ᵒᵖ ⥤ Type u where
  obj V := {v : I ⊕ J → Fun V.unop //
    ∀ x : V.unop.scheme, ∃ i, x ∈ V.unop.scheme.basicOpen (v (.inl i))}
  map {V W} g := TypeCat.ofHom fun v ↦ ⟨pull g.unop ∘ v.1, fun x ↦ by
    obtain ⟨i, hi⟩ := v.2 (g.unop.hom.left x)
    refine ⟨i, ?_⟩
    change x ∈ W.unop.scheme.basicOpen (g.unop.hom.left.appTop (v.1 (.inl i)))
    rw [← Scheme.preimage_basicOpen_top]
    exact hi⟩

variable (k) in
/-- The inclusion of `𝔸^(I + J) ∖ 𝔸^J` into `𝔸^(I + J)`. -/
def linearIncl (I J : Type) : disc (punctPts k I J) ⟶ disc (allPts k (I ⊕ J)) :=
  Functor.whiskerRight
    { app := fun _ ↦ TypeCat.ofHom Subtype.val
      naturality := fun _ _ _ ↦ rfl } _

end Points

namespace OP2

section

variable (k : Type u) [CommRing k]

/-- The plane represents the points of `OP²`, over every commutative ring. -/
def planeIso : (rep (specBase k)).obj (plane k) ≅
    (MotSpaceFtOn.forget (specBase k)).obj (op2Space (specBase k)) :=
  NatIso.ofComponents (fun V ↦ (Functor.const SimplexCategoryᵒᵖ).mapIso (Equiv.toIso
    (show (V.unop ⟶ plane k) ≃ {A : AlbertAlgebra (Fun V.unop) // IsRankOne A} from
      { toFun := fun h ↦ ⟨planePt h, isRankOne_planePt h⟩
        invFun := fun A ↦ planeLift A.1 A.2
        left_inv := fun _ ↦ planePt_injective (planePt_planeLift _ _)
        right_inv := fun _ ↦ Subtype.ext (planePt_planeLift _ _) })))
    fun _ ↦ rfl

end

variable {k : Type u} [Field k]

/-- The index of the sixteen coordinates: first those that cut out `A`. -/
def idx : Fin 8 ⊕ Fin 8 ≃ Fin 2 × Fin 8 :=
  Equiv.ofBijective (Sum.elim
    ![(0, 1), (0, 5), (0, 6), (0, 7), (1, 1), (1, 5), (1, 6), (1, 7)]
    ![(0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4)]) (by decide)

lemma lin8_octs {R : Type*} [CommRing R] (v : Fin 2 × Fin 8 → R) (i : Fin 8) :
    lin8 (octs v) i = v (idx (.inl i)) := by
  fin_cases i <;> rfl

variable (k)

/-- `𝔸¹⁶` represents its points. -/
def spaceIso : (rep (specBase k)).obj (space16 k) ≅ disc (allPts k (Fin 8 ⊕ Fin 8)) :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun V ↦ Equiv.toIso
    { toFun := fun h : V.unop ⟶ space16 k ↦ spacePt h ∘ idx
      invFun := fun v : Fin 8 ⊕ Fin 8 → Fun V.unop ↦ spaceLift (v ∘ idx.symm)
      left_inv := fun h ↦ spacePt_injective (by
        rw [spacePt_spaceLift]
        exact funext fun p ↦ congrArg (spacePt h) (idx.apply_symm_apply p))
      right_inv := fun v ↦ by
        change spacePt (spaceLift (v ∘ idx.symm)) ∘ idx = v
        rw [spacePt_spaceLift]
        exact funext fun p ↦ congrArg v (idx.symm_apply_apply p) })
    fun _ ↦ rfl) _

/-- The complement of `A` in `𝔸¹⁶` represents its points. -/
def punctIso : (rep (specBase k)).obj (square₂ k).U ≅ disc (punctPts k (Fin 8) (Fin 8)) :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun V ↦ Equiv.toIso
    ((homOpenSite V.unop (space16 k) (fnU' k)).trans (Equiv.subtypeEquiv
      (show (V.unop ⟶ space16 k) ≃ (Fin 8 ⊕ Fin 8 → Fun V.unop) from
        { toFun := fun h ↦ spacePt h ∘ idx
          invFun := fun v ↦ spaceLift (v ∘ idx.symm)
          left_inv := fun h ↦ spacePt_injective (by
            rw [spacePt_spaceLift]
            exact funext fun p ↦ congrArg (spacePt h) (idx.apply_symm_apply p))
          right_inv := fun v ↦ by
            change spacePt (spaceLift (v ∘ idx.symm)) ∘ idx = v
            rw [spacePt_spaceLift]
            exact funext fun p ↦ congrArg v (idx.symm_apply_apply p) })
      fun g ↦ forall_congr' fun x ↦ exists_congr fun i ↦ by
        have e : pull g (fnU' k i) = spacePt g (idx (.inl i)) :=
          (congrFun (pull_fnU' g) i).trans (lin8_octs _ i)
        rw [e]
        rfl)))
    fun _ ↦ rfl) _

lemma punctIso_linearIncl :
    (rep (specBase k)).map (square₂ k).j ≫ (spaceIso k).hom =
      (punctIso k).hom ≫ linearIncl k (Fin 8) (Fin 8) :=
  rfl

lemma inUOn_iff {V : SmFtSite (specBase k)} (g : V ⟶ plane k) :
    (∀ x : V.scheme, ∃ i, x ∈ V.scheme.basicOpen (pull g (fnU k i))) ↔
      InUOn V (planePt g) := by
  refine forall_congr' fun x ↦ ?_
  have e (i : Fin 9) : pull g (fnU k i) = gen9 (planePt g) i := congrFun (pull_fnU g) i
  simp only [e]
  rw [← range_gen9]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩

/-- The open `U` of the plane represents the points of `U`. -/
def uIso : (rep (specBase k)).obj (square₁ k).U ≅
    (MotSpaceFtOn.forget (specBase k)).obj (uSpace (specBase k)) :=
  NatIso.ofComponents (fun V ↦ (Functor.const SimplexCategoryᵒᵖ).mapIso (Equiv.toIso
    ((homOpenSite V.unop (plane k) (fnU k)).trans
      (show {g : V.unop ⟶ plane k //
          ∀ x : V.unop.scheme, ∃ i, x ∈ V.unop.scheme.basicOpen (pull g (fnU k i))} ≃
          {A : AlbertAlgebra (Fun V.unop) // IsRankOne A ∧ InUOn V.unop A} from
        { toFun := fun g ↦ ⟨planePt g.1, isRankOne_planePt _, (inUOn_iff k g.1).1 g.2⟩
          invFun := fun A ↦ ⟨planeLift A.1 A.2.1, (inUOn_iff k _).2 (by
            rw [planePt_planeLift]
            exact A.2.2)⟩
          left_inv := fun g ↦ Subtype.ext (planePt_injective (planePt_planeLift _ _))
          right_inv := fun A ↦ Subtype.ext (planePt_planeLift _ _) }))))
    fun _ ↦ rfl

lemma uIso_uToOP2 :
    (rep (specBase k)).map (square₁ k).j ≫ (planeIso k).hom =
      (uIso k).hom ≫ (MotSpaceFtOn.forget (specBase k)).map (uToOP2 (specBase k)) :=
  rfl

instance : IsOpenImmersion (square₁ k).p.hom.left :=
  inferInstanceAs (IsOpenImmersion ((plane k).scheme.basicOpen _).ι)

instance : IsOpenImmersion (square₂ k).p.hom.left :=
  inferInstanceAs (IsOpenImmersion ((space16 k).scheme.basicOpen _).ι)

/-- *The cofibre of `U ⟶ OP²` is that of `𝔸¹⁶ ∖ 𝔸⁸ ⟶ 𝔸¹⁶`*, by two Zariski excisions. -/
theorem a1Iso_cone_uToOP2 :
    A1Iso (cone (uSpace (specBase k))
        ((MotSpaceFtOn.forget (specBase k)).map (uToOP2 (specBase k))))
      (cofib (linearIncl k (Fin 8) (Fin 8))) := by
  have monoU (V : (SmFtSite (specBase k))ᵒᵖ) :
      Mono (((MotSpaceFtOn.forget (specBase k)).map (uToOP2 (specBase k))).app V) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ ?_
    rw [mono_iff_injective]
    intro a b h
    exact Subtype.ext (congrArg Subtype.val h :)
  have monoL (V : (SmFtSite (specBase k))ᵒᵖ) : Mono ((linearIncl k (Fin 8) (Fin 8)).app V) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ ?_
    rw [mono_iff_injective]
    intro a b h
    exact Subtype.ext h
  obtain ⟨e, w, hw⟩ := exists_cornerIso (k := k)
  -- the cofibre of `U ⟶ OP²` and the excision on the plane
  have s₁ := isA1Equiv_cofibMap (f := (rep (specBase k)).map (square₁ k).j) (uIso k).hom
    (planeIso k).hom (uIso_uToOP2 k) (mono_rep_j_app (square₁ k)) monoU
    (@isA1Equiv_of_isIso _ _ _ (uIso k).hom (uIso k).isIso_hom)
    (@isA1Equiv_of_isIso _ _ _ (planeIso k).hom (planeIso k).isIso_hom)
  have x₁ := isA1Equiv_cofibMap_excision (square₁ k)
  -- the two charts and corners
  have hc : (rep (specBase k)).map (square₂ k).wv ≫ (rep (specBase k)).map e.hom =
      (rep (specBase k)).map w.hom ≫ (rep (specBase k)).map (square₁ k).wv := by
    rw [← Functor.map_comp, ← Functor.map_comp, hw]
  have c := isA1Equiv_cofibMap ((rep (specBase k)).map w.hom) ((rep (specBase k)).map e.hom) hc
    (mono_rep_wv_app (square₂ k)) (mono_rep_wv_app (square₁ k)) (isA1Equiv_of_isIso _)
    (isA1Equiv_of_isIso _)
  -- the excision on `𝔸¹⁶` and its points
  have x₂ := isA1Equiv_cofibMap_excision (square₂ k)
  have s₂ := isA1Equiv_cofibMap (f' := linearIncl k (Fin 8) (Fin 8)) (punctIso k).hom
    (spaceIso k).hom (punctIso_linearIncl k) (mono_rep_j_app (square₂ k)) monoL
    (isA1Equiv_of_isIso _) (isA1Equiv_of_isIso _)
  exact (a1Iso_cone_cofib _ _ monoU).trans <|
    (A1Iso.of_equiv _ s₁).symm.trans <| (A1Iso.of_equiv _ x₁).symm.trans <|
    (A1Iso.of_equiv _ c).symm.trans <| (A1Iso.of_equiv _ x₂).trans (A1Iso.of_equiv _ s₂)

end OP2

end AtlasOfSpheres

end
