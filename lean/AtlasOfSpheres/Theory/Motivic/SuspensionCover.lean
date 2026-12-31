import AtlasOfSpheres.Theory.Motivic.PuncturedSpheres

/-!
# A presheaf covered by two contractible parts is a suspension

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `ptA1Iso_susp`. Let a pointed presheaf of sets `Y` be covered, locally for the
Nisnevich topology, by two parts `P` and `Q`, both A¹-equivalent to the point. Then `Y` is joined
to `S¹ ∧ (P ∩ Q)` by a zigzag of pointed A¹-equivalences, for every base point of `P ∩ Q`;
the base point of `Y` has to lie in `P`.

It is the theorem on joins (`JoinCover.lean`) for the cover of `Y` by the disjoint union of `P` and
`Q` and by `P ∩ Q`: the suspension is the join with two points.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti
open AlgebraicGeometry SSet

noncomputable section

namespace AtlasOfSpheres

open SPsh MotSpaceFtOn Join JoinCover Steinberg

variable {S : Scheme.{u}}

/-! ## Contractible presheaves -/

variable (S) in
/-- The point. -/
def ptP : Pts S := (Functor.const _).obj PUnit

/-- The map to the point. -/
def toPtP (F : Pts S) : F ⟶ ptP S where
  app _ := TypeCat.ofHom fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

/-- `F` is A¹-equivalent to the point. -/
def A1Contr (F : Pts S) : Prop := IsA1Equiv (dis.map (toPtP F))

lemma A1Contr.of_source {F G : Pts S} (f : F ⟶ G) (hf : IsA1Equiv (dis.map f)) (h : A1Contr F) :
    A1Contr G :=
  .of_precomp hf (by rw [← Functor.map_comp]; exact h)

lemma A1Contr.of_target {F G : Pts S} (f : F ⟶ G) (hf : IsA1Equiv (dis.map f)) (h : A1Contr G) :
    A1Contr F := by
  have k := hf.comp h
  rw [← Functor.map_comp] at k
  exact k

/-! ## Disjoint unions -/

/-- The disjoint union of two presheaves of sets. -/
def sumP (F G : Pts S) : Pts S where
  obj V := F.obj V ⊕ G.obj V
  map g := TypeCat.ofHom (Sum.map (F.map g) (G.map g))
  map_id V := typ_ext fun x : F.obj V ⊕ G.obj V ↦ by
    rcases x with x | x
    · exact congrArg Sum.inl (Functor.map_id_apply F V x)
    · exact congrArg Sum.inr (Functor.map_id_apply G V x)
  map_comp {U _ _} g h := typ_ext fun x : F.obj U ⊕ G.obj U ↦ by
    rcases x with x | x
    · exact congrArg Sum.inl (Functor.map_comp_apply F g h x)
    · exact congrArg Sum.inr (Functor.map_comp_apply G g h x)

/-- The first summand. -/
def sumInl (F G : Pts S) : F ⟶ sumP F G where
  app _ := TypeCat.ofHom Sum.inl
  naturality _ _ _ := rfl

/-- The second summand. -/
def sumInr (F G : Pts S) : G ⟶ sumP F G where
  app _ := TypeCat.ofHom Sum.inr
  naturality _ _ _ := rfl

/-- A map out of a disjoint union. -/
def sumDesc {F G E : Pts S} (f : F ⟶ E) (g : G ⟶ E) : sumP F G ⟶ E where
  app V := TypeCat.ofHom (Sum.elim (f.app V) (g.app V))
  naturality V W k := typ_ext fun x : F.obj V ⊕ G.obj V ↦ by
    rcases x with x | x
    · exact NatTrans.naturality_apply f k x
    · exact NatTrans.naturality_apply g k x

variable (S) in
/-- The empty presheaf. -/
def emptyP : Pts S := (Functor.const _).obj PEmpty

/-- The map from the empty presheaf. -/
def fromEmpty (F : Pts S) : emptyP S ⟶ F where
  app _ := TypeCat.ofHom PEmpty.elim
  naturality _ _ _ := typ_ext fun x : PEmpty ↦ x.elim

lemma locSquare_sum (F G : Pts S) :
    LocSquare (fromEmpty F) (fromEmpty G) (sumInl F G) (sumInr F G) where
  w := NatTrans.ext (funext fun _ ↦ typ_ext fun x : PEmpty ↦ x.elim)
  inj_i _ := fun x : PEmpty ↦ x.elim
  inj_j _ := Sum.inr_injective
  pull _ _ _ h := (Sum.inl_ne_inr h).elim
  cover V y := ⟨⊤, nisCover_top V, fun W g _ ↦ by
    rcases (sumP F G).map g.op y with x | x
    · exact .inr ⟨x, rfl⟩
    · exact .inl ⟨x, rfl⟩⟩
  glue V b b' h := ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [Sum.inl_injective h])⟩

variable (S) in
/-- The two points, pointed at the first one. -/
def bits : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} := (Functor.const _).obj ⟨ULift Bool, ⟨true⟩⟩

/-- The map of a disjoint union to the two points. -/
def toBits (F G : Pts S) : sumP F G ⟶ bits S ⋙ CategoryTheory.forget Pointed.{u} where
  app _ := TypeCat.ofHom fun x ↦ (⟨x.isLeft⟩ : ULift Bool)
  naturality V _ _ := typ_ext fun x : F.obj V ⊕ G.obj V ↦ by rcases x with x | x <;> rfl

/-- The disjoint union of two contractible presheaves is two points. -/
theorem isA1Equiv_toBits (H : NisnevichLocal S) {F G : Pts S} (hF : A1Contr F) (hG : A1Contr G) :
    IsA1Equiv (dis.map (toBits F G)) := by
  let m : sumP F G ⟶ sumP (ptP S) (ptP S) :=
    { app := fun _ ↦ TypeCat.ofHom (Sum.map (fun _ ↦ PUnit.unit) fun _ ↦ PUnit.unit)
      naturality := fun V _ _ ↦ typ_ext fun x : F.obj V ⊕ G.obj V ↦ by rcases x with x | x <;> rfl }
  have hm : IsA1Equiv (dis.map m) :=
    isA1Equiv_of_locSquare H (locSquare_sum F G) (locSquare_sum (ptP S) (ptP S)) (a := 𝟙 _)
      (b := toPtP F) (c := toPtP G) (isA1Equiv_of_isIso (dis.map (𝟙 _))) hF hG
      (NatTrans.ext (funext fun _ ↦ typ_ext fun x : PEmpty ↦ x.elim))
      (NatTrans.ext (funext fun _ ↦ typ_ext fun x : PEmpty ↦ x.elim)) rfl rfl
  have hi : IsIso (toBits (ptP S) (ptP S)) := by
    have (V : (SmFtSite S)ᵒᵖ) : IsIso ((toBits (ptP S) (ptP S)).app V) := by
      refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun b ↦ ?_⟩
      · have h' : x.isLeft = y.isLeft := congrArg ULift.down h
        rcases x with x | x <;> rcases y with y | y <;> first | rfl | exact absurd h' (by simp)
      · rcases b with ⟨_ | _⟩
        · exact ⟨.inr PUnit.unit, rfl⟩
        · exact ⟨.inl PUnit.unit, rfl⟩
    exact NatIso.isIso_of_isIso_app _
  have e : toBits F G = m ≫ toBits (ptP S) (ptP S) :=
    NatTrans.ext (funext fun V ↦ typ_ext fun x : F.obj V ⊕ G.obj V ↦ by rcases x with x | x <;> rfl)
  rw [e, Functor.map_comp]
  exact hm.comp (isA1Equiv_of_isIso _)

/-! ## The smash product with two points -/

/-- `X ⟶ S⁰ ∧ X`, on the underlying spaces. -/
def toBitsSmashU (X : MotSpaceFtOn S) : (MotSpaceFtOn.forget S).obj X ⟶
    (MotSpaceFtOn.forget S).obj (ptSpace (bits S) ⊗ X) where
  app V :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦
        PointedSSet.smashMk (X := (ptSpace (bits S)).obj V) (Y := X.obj V) (⟨false⟩ : ULift Bool) x
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        (PointedSSet.map_smashMk (X := (ptSpace (bits S)).obj V) (Y := X.obj V) θ _ x).symm }
  naturality _ _ _ := rfl

/-- `X ⟶ S⁰ ∧ X`. -/
def toBitsSmash (X : MotSpaceFtOn S) : X ⟶ ptSpace (bits S) ⊗ X :=
  MotSpaceFtOn.homOfUnderlying X _ (toBitsSmashU X) (by
    ext V
    exact PointedSSet.smashMk_point_right (X := (ptSpace (bits S)).obj V) (Y := X.obj V) _)

/-- `X ⟶ S⁰ ∧ X` is an A¹-equivalence. -/
theorem isA1Equiv_toBitsSmash (X : MotSpaceFtOn S) :
    IsA1Equiv ((MotSpaceFtOn.forget S).map (toBitsSmash X)) := by
  change IsA1Equiv (toBitsSmashU X)
  have h (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
      IsIso (((toBitsSmashU X).app V).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun z ↦ ?_⟩
    · rcases PointedSSet.smashMk_eq_smashMk_iff.1 e with e | ⟨e, e'⟩
      · exact e.2
      · have k (x : (X.obj V).right.obj n) (h : (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ ∨
            x = (X.obj V).point n) : x = (X.obj V).point n :=
          h.resolve_left fun h ↦ absurd (congrArg ULift.down h) (by decide)
        exact (k x e).trans (k y e').symm
    · obtain ⟨⟨⟨b⟩, x⟩, rfl⟩ := PointedSSet.smashMk_surjective z
      rcases b with _ | _
      · exact ⟨x, rfl⟩
      · exact ⟨(X.obj V).point n, (PointedSSet.smashMk_eq_point_iff.2 (.inr rfl)).trans
          (PointedSSet.smashMk_eq_point_iff.2 (.inl rfl)).symm⟩
  have (V : (SmFtSite S)ᵒᵖ) : IsIso ((toBitsSmashU X).app V) := NatIso.isIso_of_isIso_app _
  have : IsIso (toBitsSmashU X) := NatIso.isIso_of_isIso_app _
  exact isA1Equiv_of_isIso _

/-! ## The theorem -/

/-- A presheaf of sets with a base point. -/
def ptd (F : Pts S) (w : ∀ V, F.obj V) (hw : ∀ {V W} (g : V ⟶ W), F.map g (w V) = w W) :
    (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := ⟨F.obj V, w V⟩
  map g := ⟨F.map g, hw g⟩
  map_id V := Pointed.Hom.ext (funext (Functor.map_id_apply F V))
  map_comp g h := Pointed.Hom.ext (funext (Functor.map_comp_apply F g h))

/-- *A presheaf covered by two contractible parts is the suspension of their intersection*, up to
pointed A¹-equivalences. The base point lies in the first part. -/
theorem ptA1Iso_susp (H : NisnevichLocal S) {Y : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u}}
    {P Q : Part (Y ⋙ CategoryTheory.forget Pointed.{u})} (hP : A1Contr P.pts) (hQ : A1Contr Q.pts)
    (h : ∀ (V : SmFtSite S) (x : (Y ⋙ CategoryTheory.forget Pointed.{u}).obj (op V)),
      ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
        P.mem _ ((Y ⋙ CategoryTheory.forget Pointed.{u}).map g.op x) ∨
          Q.mem _ ((Y ⋙ CategoryTheory.forget Pointed.{u}).map g.op x))
    (hy : ∀ V, P.mem V (Y.obj V).point) (w : ∀ V, (P.inter Q).pts.obj V)
    (hw : ∀ {V W} (g : V ⟶ W), (P.inter Q).pts.map g (w V) = w W) :
    PtA1Iso (ptSpace Y) ((Functor.const _).obj PtSSet.circle ⊗ ptSpace (ptd _ w hw)) := by
  let D := ptd _ w hw
  let i : sumP (P.inter Q).pts (P.inter Q).pts ⟶ sumP P.pts Q.pts :=
    sumDesc (Part.incl (fun _ _ h ↦ h.1) ≫ sumInl _ _) (Part.incl (fun _ _ h ↦ h.2) ≫ sumInr _ _)
  let q : sumP (P.inter Q).pts (P.inter Q).pts ⟶ D ⋙ CategoryTheory.forget Pointed.{u} :=
    sumDesc (𝟙 (P.inter Q).pts) (𝟙 (P.inter Q).pts)
  let p : sumP P.pts Q.pts ⟶ Y ⋙ CategoryTheory.forget Pointed.{u} := sumDesc P.ι Q.ι
  let j : D ⋙ CategoryTheory.forget Pointed.{u} ⟶ Y ⋙ CategoryTheory.forget Pointed.{u} :=
    (P.inter Q).ι
  have sq : LocSquare i q p j :=
    { w := NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ by rcases x with x | x <;> rfl)
      inj_i := fun V x y e ↦ by
        rcases x with x | x <;> rcases y with y | y
        · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t ↦ t.1) (Sum.inl_injective e)))
        · exact (Sum.inl_ne_inr e).elim
        · exact (Sum.inr_ne_inl e).elim
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t ↦ t.1) (Sum.inr_injective e)))
      inj_j := fun V x y e ↦ Subtype.ext e
      pull := fun V b c e ↦ by
        rcases b with b | b
        · have e' : b.1 = c.1 := e
          exact ⟨.inl ⟨b.1, b.2, by rw [e']; exact c.2.2⟩, rfl⟩
        · have e' : b.1 = c.1 := e
          exact ⟨.inr ⟨b.1, by rw [e']; exact c.2.1, b.2⟩, rfl⟩
      cover := fun V y ↦ by
        obtain ⟨T, hT, k⟩ := h V y
        refine ⟨T, hT, fun W g hg ↦ .inr ?_⟩
        rcases k g hg with k | k
        · exact ⟨.inl ⟨_, k⟩, rfl⟩
        · exact ⟨.inr ⟨_, k⟩, rfl⟩
      glue := fun V b b' e ↦ ⟨⊤, nisCover_top V, fun W g _ ↦ by
        rcases b with b | b <;> rcases b' with b' | b'
        · exact .inl (by rw [show b = b' from Subtype.ext e])
        · have e' : b.1 = b'.1 := e
          let a : (P.inter Q).pts.obj (op V) := ⟨b.1, b.2, by rw [e']; exact b'.2⟩
          exact .inr ⟨.inl ((P.inter Q).pts.map g.op a), rfl⟩
        · have e' : b.1 = b'.1 := e
          let a : (P.inter Q).pts.obj (op V) := ⟨b.1, by rw [e']; exact b'.2, b.2⟩
          exact .inr ⟨.inr ((P.inter Q).pts.map g.op a), rfl⟩
        · exact .inl (by rw [show b = b' from Subtype.ext e])⟩ }
  have k := ptA1Iso_join H (A := bits S) (B := D) sq (α := toBits _ _) (β := 𝟙 _)
    (isA1Equiv_toBits H hP hQ) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    (fun V ↦ ⟨fun x y e ↦ by
      have e₁ := congrArg (fun t ↦ t.1.down) e
      have e₂ := congrArg (fun t ↦ t.2) e
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl e₂
      · exact absurd (show true = false from e₁) (by decide)
      · exact absurd (show false = true from e₁) (by decide)
      · exact congrArg Sum.inr e₂, fun ⟨⟨b⟩, x⟩ ↦ by
      rcases b with _ | _
      · exact ⟨.inr x, rfl⟩
      · exact ⟨.inl x, rfl⟩⟩)
    (fun V ↦ .inl ⟨(Y.obj V).point, hy V⟩)
    (fun g ↦ congrArg Sum.inl (Subtype.ext (Y.map g).map_point)) fun V ↦ rfl
  exact k.trans (PtA1Iso.smash_const PtSSet.circle
    (PtA1Iso.of_equiv (toBitsSmash (ptSpace D)) (isA1Equiv_toBitsSmash _)).symm)

end AtlasOfSpheres

end
