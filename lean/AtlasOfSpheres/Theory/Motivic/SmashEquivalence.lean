import AtlasOfSpheres.Theory.Motivic.RepDescent
import AtlasOfSpheres.Theory.Motivic.JoinSmash
import AtlasOfSpheres.Theory.Motivic.MotivicSuspension
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneSpaces

/-!
# Smash products of pointed A¹-equivalences

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`PtA1Iso X Y` says that two pointed spaces are joined by a zigzag of pointed maps that are
A¹-equivalences. It is preserved by the smash product with a constant pointed simplicial set
(`PtA1Iso.smash_const`) and with `𝔾ₘ` (`PtA1Iso.smash_gm`).

The proof: `(-) × 𝔾ₘ` is left adjoint to `Y ↦ Y(𝔾ₘ × -)` (`gmTensorAdj`), which preserves the right
lifting property against `J`; so it preserves A¹-equivalences (`isA1Equiv_whiskerRight_gm`). The
smash product is the product with the wedge collapsed (`isA1Equiv_smash`).

Every base scheme.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet
open TauCeti TauCeti.PointedSSet

noncomputable section

namespace AtlasOfSpheres

open SPsh MotSpaceFtOn Join

variable {S : Scheme.{u}}

/-! ## Pointed zigzags -/

/-- Joined by a zigzag of pointed maps that are A¹-equivalences. -/
def PtA1Iso (X Y : MotSpaceFtOn S) : Prop :=
  Relation.EqvGen (fun X Y ↦ ∃ f : X ⟶ Y, IsA1Equiv ((MotSpaceFtOn.forget S).map f)) X Y

namespace PtA1Iso

lemma of_equiv {X Y : MotSpaceFtOn S} (f : X ⟶ Y) (h : IsA1Equiv ((MotSpaceFtOn.forget S).map f)) :
    PtA1Iso X Y := .rel _ _ ⟨f, h⟩

lemma of_iso {X Y : MotSpaceFtOn S} (e : X ≅ Y) : PtA1Iso X Y :=
  of_equiv e.hom (isA1Equiv_of_isIso ((MotSpaceFtOn.forget S).mapIso e).hom)

lemma symm {X Y : MotSpaceFtOn S} (h : PtA1Iso X Y) : PtA1Iso Y X := Relation.EqvGen.symm _ _ h

lemma trans {X Y Z : MotSpaceFtOn S} (h : PtA1Iso X Y) (h' : PtA1Iso Y Z) : PtA1Iso X Z :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Forgetting the base points. -/
lemma a1Iso {X Y : MotSpaceFtOn S} (h : PtA1Iso X Y) :
    A1Iso ((MotSpaceFtOn.forget S).obj X) ((MotSpaceFtOn.forget S).obj Y) := by
  induction h with
  | rel _ _ h => exact .of_equiv _ h.choose_spec
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- A construction that preserves A¹-equivalences preserves zigzags. -/
lemma map {F : MotSpaceFtOn S ⥤ MotSpaceFtOn S}
    (hF : ∀ {X Y : MotSpaceFtOn S} (f : X ⟶ Y), IsA1Equiv ((MotSpaceFtOn.forget S).map f) →
      IsA1Equiv ((MotSpaceFtOn.forget S).map (F.map f))) {X Y : MotSpaceFtOn S}
    (h : PtA1Iso X Y) : PtA1Iso (F.obj X) (F.obj Y) := by
  induction h with
  | rel _ _ h => exact .of_equiv (F.map h.choose) (hF _ h.choose_spec)
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

end PtA1Iso

/-! ## The product with `𝔾ₘ` -/

/-- The maps to `𝔾ₘ` over `S`, as a presheaf of sets. -/
abbrev gmPts (S : Scheme.{u}) : Pts S := (SmFtSite.toSm S).op ⋙ yoneda.obj (gmSm S)

/-- The section `(g, 1)` of `𝔾ₘ × V` over `V`. -/
def gmSect {V : SmFtSite S} (g : (SmFtSite.toSm S).obj V ⟶ gmSm S) :
    V ⟶ (SmFtSite.gmProd S).obj V :=
  SmFtSite.homMk (pullback.lift g.left (𝟙 _) ((MorphismProperty.Over.w g).trans
    (Category.id_comp _).symm)) ((pullback.lift_snd_assoc _ _ _ _).trans (Category.id_comp _))

/-- The tautological section of `𝔾ₘ` over `𝔾ₘ × V`. -/
abbrev gmT (V : SmFtSite S) : (SmFtSite.toSm S).obj ((SmFtSite.gmProd S).obj V) ⟶ gmSm S :=
  gmTautVertex V

lemma gmSect_proj {V : SmFtSite S} (g : (SmFtSite.toSm S).obj V ⟶ gmSm S) :
    gmSect g ≫ (SmFtSite.gmProj S).app V = 𝟙 V :=
  SmFtSite.hom_ext (pullback.lift_snd _ _ _)

lemma gmSect_taut {V : SmFtSite S} (g : (SmFtSite.toSm S).obj V ⟶ gmSm S) :
    (SmFtSite.toSm S).map (gmSect g) ≫ gmT V = g :=
  MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

lemma gmSect_natural {V W : SmFtSite S} (f : W ⟶ V) (g : (SmFtSite.toSm S).obj V ⟶ gmSm S) :
    f ≫ gmSect g = gmSect ((SmFtSite.toSm S).map f ≫ g) ≫ (SmFtSite.gmProd S).map f := by
  refine SmFtSite.hom_ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (f.hom.left ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (gmMap_fst W.str V.str f.hom.left
      (MorphismProperty.Over.w f.hom))).symm
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (f.hom.left ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (gmMap_snd W.str V.str f.hom.left
      (MorphismProperty.Over.w f.hom))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ f.hom.left) (pullback.lift_snd _ _ _)).symm)

/-- `(t, pr)` is the identity of `𝔾ₘ × V`. -/
lemma gmSect_gmT (V : SmFtSite S) :
    gmSect (gmT V) ≫ (SmFtSite.gmProd S).map ((SmFtSite.gmProj S).app V) = 𝟙 _ := by
  refine SmFtSite.hom_ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (gmMap_fst ((SmFtSite.gmProd S).obj V).str V.str _
      (MorphismProperty.Over.w ((SmFtSite.gmProj S).app V).hom))).trans ?_
    exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (gmMap_snd ((SmFtSite.gmProd S).obj V).str V.str _
      (MorphismProperty.Over.w ((SmFtSite.gmProj S).app V).hom))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ pullback.snd (gmScheme S).hom V.str) (pullback.lift_snd _ _ _)

/-- A pair of a simplex of `X` and a point of `𝔾ₘ`. -/
def gmPair {X : SPsh S} {V : (SmFtSite S)ᵒᵖ} {n : SimplexCategoryᵒᵖ} (x : (X.obj V).obj n)
    (g : (SmFtSite.toSm S).obj V.unop ⟶ gmSm S) : ((X ⊗ dis.obj (gmPts S)).obj V).obj n := (x, g)

/-- The adjoint of `σ : X × 𝔾ₘ ⟶ R`: `x ↦ σ(pr^* x, t)`. -/
def gmCurry {X R : SPsh S} (σ : X ⊗ dis.obj (gmPts S) ⟶ R) : X ⟶ (SPsh.gmShift S).obj R where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦ (σ.app (op ((SmFtSite.gmProd S).obj V.unop))).app n
        (gmPair ((X.map ((SmFtSite.gmProj S).app V.unop).op).app n x) (gmT V.unop))
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        have h := ConcreteCategory.congr_hom
          ((σ.app (op ((SmFtSite.gmProd S).obj V.unop))).naturality θ)
          (gmPair ((X.map ((SmFtSite.gmProj S).app V.unop).op).app n x) (gmT V.unop))
        refine Eq.trans ?_ h
        refine congrArg ((σ.app _).app m) (Prod.ext ?_ rfl)
        exact ConcreteCategory.congr_hom
          ((X.map ((SmFtSite.gmProj S).app V.unop).op).naturality θ) x }
  naturality V W f := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (σ.naturality ((SmFtSite.gmProd S).map f.unop).op) n)
      (gmPair ((X.map ((SmFtSite.gmProj S).app V.unop).op).app n x) (gmT V.unop))
    refine Eq.trans ?_ h
    refine congrArg ((σ.app _).app n) (Prod.ext ?_ ?_)
    · have e : X.map f ≫ X.map ((SmFtSite.gmProj S).app W.unop).op =
          X.map ((SmFtSite.gmProj S).app V.unop).op ≫
            X.map ((SmFtSite.gmProd S).map f.unop).op := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, (SmFtSite.gmProj S).naturality]
        rfl
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) x
    · exact (MorphismProperty.Over.Hom.ext
        (gmMap_fst W.unop.str V.unop.str f.unop.hom.left
          (MorphismProperty.Over.w f.unop.hom))).symm)

/-- The map `X × 𝔾ₘ ⟶ R` of `φ : X ⟶ R(𝔾ₘ × -)`: `(x, g) ↦ (g, 1)^* φ(x)`. -/
def gmUncurry {X R : SPsh S} (φ : X ⟶ (SPsh.gmShift S).obj R) : X ⊗ dis.obj (gmPts S) ⟶ R where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun z ↦
        (R.map (gmSect (V := V.unop) z.2).op).app n ((φ.app V).app n z.1)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        have h := ConcreteCategory.congr_hom ((φ.app V).naturality θ) z.1
        have h' := ConcreteCategory.congr_hom
          ((R.map (gmSect (V := V.unop) z.2).op).naturality θ) ((φ.app V).app n z.1)
        exact (congrArg ((R.map (gmSect (V := V.unop) z.2).op).app m) h).trans h' }
  naturality V W f := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f) n) z.1
    refine (congrArg ((R.map (gmSect (V := W.unop) _).op).app n) h).trans ?_
    have e : R.map ((SmFtSite.gmProd S).map f.unop).op ≫
        R.map (gmSect ((SmFtSite.toSm S).map f.unop ≫ z.2)).op =
          R.map (gmSect (V := V.unop) z.2).op ≫ R.map f := by
      rw [← Functor.map_comp, ← op_comp, ← gmSect_natural]
      exact R.map_comp _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) ((φ.app V).app n z.1))

/-- `(-) × 𝔾ₘ` is left adjoint to `R ↦ R(𝔾ₘ × -)`. -/
def gmTensorAdj (S : Scheme.{u}) : tensorRight (dis.obj (gmPts S)) ⊣ SPsh.gmShift S :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X R ↦
        { toFun := gmCurry
          invFun := gmUncurry
          left_inv := fun σ ↦ NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
            ConcreteCategory.hom_ext _ _ fun z ↦ by
              have h := ConcreteCategory.congr_hom (NatTrans.congr_app
                (σ.naturality (gmSect (V := V.unop) z.2).op) n)
                (gmPair ((X.map ((SmFtSite.gmProj S).app V.unop).op).app n z.1) (gmT V.unop))
              refine h.symm.trans (congrArg ((σ.app V).app n) (Prod.ext ?_ ?_))
              · have e : X.map ((SmFtSite.gmProj S).app V.unop).op ≫
                    X.map (gmSect (V := V.unop) z.2).op = 𝟙 _ := by
                  rw [← Functor.map_comp, ← op_comp, gmSect_proj]
                  exact X.map_id V
                exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) z.1
              · exact gmSect_taut (V := V.unop) z.2))
          right_inv := fun φ ↦ NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
            ConcreteCategory.hom_ext _ _ fun x ↦ by
              have h := ConcreteCategory.congr_hom (NatTrans.congr_app
                (φ.naturality ((SmFtSite.gmProj S).app V.unop).op) n) x
              refine (congrArg ((R.map (gmSect (gmT V.unop)).op).app n) h).trans ?_
              have e : R.map ((SmFtSite.gmProd S).map ((SmFtSite.gmProj S).app V.unop)).op ≫
                  R.map (gmSect (gmT V.unop)).op = 𝟙 _ := by
                rw [← Functor.map_comp, ← op_comp, gmSect_gmT]
                exact R.map_id _
              exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) ((φ.app V).app n x))) }
      homEquiv_naturality_left_symm := fun f g ↦ rfl
      homEquiv_naturality_right := fun f g ↦ rfl }

/-- *The product of an A¹-equivalence with `𝔾ₘ` is an A¹-equivalence.* -/
theorem isA1Equiv_whiskerRight_gm {X Y : SPsh S} {f : X ⟶ Y} (h : IsA1Equiv f) :
    IsA1Equiv (f ▷ dis.obj (gmPts S)) := by
  obtain ⟨z⟩ := nonempty_zigzag h
  let T := tensorRight (dis.obj (gmPts S))
  have hl {X' Y' : SPsh S} {g : X' ⟶ Y'} (hg : (motivicJ S).rlp.llp g) :
      (motivicJ S).rlp.llp (T.map g) := fun _ _ p hp ↦
    ((gmTensorAdj S).hasLiftingProperty_iff g p).2 (hg _ (SPsh.rlp_gmShift hp))
  have ho {X' Y' : SPsh S} {g : X' ⟶ Y'} (hg : objectwiseAnodyne S g) :
      objectwiseAnodyne S (T.map g) := fun V ↦ (hg V).whiskerRight _
  exact Zigzag.isA1Equiv (f := T.map f) {
    C := T.obj z.C
    R := T.obj z.R
    K := T.obj z.K
    e := T.map z.e
    p := T.map z.p
    c := T.map z.c
    a := T.map z.a
    b := T.map z.b
    d := T.map z.d
    ep := by rw [← T.map_comp, z.ep]
    cp := by rw [← T.map_comp, z.cp, T.map_id]
    ed := by rw [← T.map_comp, z.ed, T.map_comp]
    ha := hl z.ha
    hd := hl z.hd
    hb := ho z.hb
    hc := ho z.hc }

/-! ## The smash product -/

/-- The base point, as a map from the point. -/
def ptMap (A : MotSpaceFtOn S) : 𝟙_ (SPsh S) ⟶ (MotSpaceFtOn.forget S).obj A where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦ (A.obj V).point n
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        ((A.obj V).map_point θ).symm }
  naturality _ _ g := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (PointedSSet.app_point (A.map g) n).symm)

lemma mono_ptMap_app (A : MotSpaceFtOn S) (V : (SmFtSite S)ᵒᵖ) : Mono ((ptMap A).app V) := by
  have (n : SimplexCategoryᵒᵖ) : Mono (((ptMap A).app V).app n) :=
    (mono_iff_injective _).2 fun _ _ _ ↦ rfl
  exact NatTrans.mono_of_mono_app _

lemma ptMap_comp {A B : MotSpaceFtOn S} (f : A ⟶ B) :
    ptMap A ≫ (MotSpaceFtOn.forget S).map f = ptMap B :=
  NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    PointedSSet.app_point (f.app V) n))

/-- The product of the underlying spaces. -/
abbrev prodU (A Z : MotSpaceFtOn S) : SPsh S :=
  (MotSpaceFtOn.forget S).obj A ⊗ (MotSpaceFtOn.forget S).obj Z

/-- The wedge, as a part of the product. -/
def wedgePart (A Z : MotSpaceFtOn S) : SPart (prodU A Z) where
  obj V := wedge (A.obj V) (Z.obj V)
  map {V W} g n x hx := by
    refine (mem_wedge_iff _).2 (((mem_wedge_iff x).1 hx).imp (fun h ↦ ?_) fun h ↦ ?_)
    · exact (congrArg ((A.map g).right.app n) h).trans (PointedSSet.app_point (A.map g) n)
    · exact (congrArg ((Z.map g).right.app n) h).trans (PointedSSet.app_point (Z.map g) n)

lemma mem_wedgePart {A Z : MotSpaceFtOn S} {V n} (x : ((A.obj V).right).obj n)
    (z : ((Z.obj V).right).obj n) (h : x = (A.obj V).point n ∨ z = (Z.obj V).point n) :
    ((x, z) : ((prodU A Z).obj V).obj n) ∈ ((wedgePart A Z).obj V).obj n :=
  (mem_wedge_iff (X := A.obj V) (Y := Z.obj V) (x, z)).2 h

/-- The first space in the wedge. -/
def wedgeInl (A Z : MotSpaceFtOn S) : (MotSpaceFtOn.forget S).obj A ⟶ (wedgePart A Z).pre where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦ ⟨(x, (Z.obj V).point n), mem_wedgePart _ _ (.inr rfl)⟩
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · rfl
        · exact ((Z.obj V).map_point θ).symm }
  naturality _ _ g := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    · exact (PointedSSet.app_point (Z.map g) n).symm)

/-- The second space in the wedge. -/
def wedgeInr (A Z : MotSpaceFtOn S) : (MotSpaceFtOn.forget S).obj Z ⟶ (wedgePart A Z).pre where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun z ↦ ⟨((A.obj V).point n, z), mem_wedgePart _ _ (.inl rfl)⟩
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact ((A.obj V).map_point θ).symm
        · rfl }
  naturality _ _ g := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (PointedSSet.app_point (A.map g) n).symm
    · rfl)

/-- The wedge is the union of the two spaces along the base point. -/
lemma isPushout_wedge (A Z : MotSpaceFtOn S) :
    IsPushout (ptMap Z) (ptMap A) (wedgeInr A Z) (wedgeInl A Z) := by
  refine isPushout_of_app fun V n ↦ isPushout_types (fun _ ↦ rfl) ?_ (fun _ _ _ _ ↦ rfl) ?_ ?_ ?_
  · intro x y h
    exact congrArg (fun t : ((wedgePart A Z).pre.obj V).obj n ↦ t.1.2) h
  · intro x y h
    have h₁ : (A.obj V).point n = y :=
      congrArg (fun t : ((wedgePart A Z).pre.obj V).obj n ↦ t.1.1) h
    have h₂ : x = (Z.obj V).point n :=
      congrArg (fun t : ((wedgePart A Z).pre.obj V).obj n ↦ t.1.2) h
    exact ⟨PUnit.unit, h₂.symm, h₁⟩
  · rintro ⟨⟨x, z⟩, h⟩
    rcases (mem_wedge_iff (X := A.obj V) (Y := Z.obj V) (x, z)).1 h with h | h
    · obtain rfl : x = (A.obj V).point n := h
      exact .inl ⟨z, rfl⟩
    · obtain rfl : z = (Z.obj V).point n := h
      exact .inr ⟨x, rfl⟩
  · intro y y' _ _ h
    exact congrArg (fun t : ((wedgePart A Z).pre.obj V).obj n ↦ t.1.1) h

/-- The projection of the product to the smash product. -/
def smashQuot (A Z : MotSpaceFtOn S) : prodU A Z ⟶ (MotSpaceFtOn.forget S).obj (A ⊗ Z) where
  app V := smashProj (A.obj V) (Z.obj V)
  naturality _ _ _ := rfl

/-- The smash product is the product with the wedge collapsed. -/
lemma isPushout_smash (A Z : MotSpaceFtOn S) :
    IsPushout (wedgePart A Z).ι (CartesianMonoidalCategory.toUnit _) (smashQuot A Z)
      (ptMap (A ⊗ Z)) := by
  refine (isPushout_of_app fun V n ↦ isPushout_types (fun x ↦ ?_) ?_ (fun x y _ h ↦ ?_)
    (fun x y h ↦ ?_) (fun z ↦ ?_) fun y y' hy hy' h ↦ ?_).flip
  · exact (smashMk_eq_point_iff.2 ((mem_wedge_iff x.1).1 x.2)).symm
  · intro x y _
    rfl
  · exact Subtype.ext h
  · exact ⟨⟨y, (mem_wedge_iff y).2 (smashMk_eq_point_iff.1 h.symm)⟩, rfl, rfl⟩
  · obtain ⟨p, rfl⟩ := smashMk_surjective z
    exact .inr ⟨p, rfl⟩
  · rcases smashMk_eq_smashMk_iff.1 h with h | h
    · exact Prod.ext h.1 h.2
    · exact (hy ⟨⟨y, (mem_wedge_iff y).2 h.1⟩, rfl⟩).elim

/-- *The smash product of an A¹-equivalence with `Z`* is an A¹-equivalence if the product is. -/
theorem isA1Equiv_smash {A B : MotSpaceFtOn S} (Z : MotSpaceFtOn S) {f : A ⟶ B}
    (h : IsA1Equiv ((MotSpaceFtOn.forget S).map f))
    (hZ : IsA1Equiv ((MotSpaceFtOn.forget S).map f ▷ (MotSpaceFtOn.forget S).obj Z)) :
    IsA1Equiv ((MotSpaceFtOn.forget S).map (f ▷ Z)) := by
  let φ := (MotSpaceFtOn.forget S).map f ▷ (MotSpaceFtOn.forget S).obj Z
  let w : (wedgePart A Z).pre ⟶ (wedgePart B Z).pre :=
    { app := fun V ↦
        { app := fun n ↦ TypeCat.ofHom fun x ↦ ⟨(φ.app V).app n x.1, (mem_wedge_iff _).2
            (((mem_wedge_iff x.1).1 x.2).imp (fun k ↦ (congrArg ((f.app V).right.app n) k).trans
              (PointedSSet.app_point (f.app V) n)) id)⟩
          naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
            Subtype.ext (ConcreteCategory.congr_hom ((φ.app V).naturality θ) x.1) }
      naturality := fun _ _ g ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) n) x.1)) }
  have hw : IsA1Equiv w := by
    refine isA1Equiv_of_isPushout_of_isPushout (isPushout_wedge A Z) (isPushout_wedge B Z)
      (mono_ptMap_app Z) (mono_ptMap_app Z) (a := 𝟙 _) (b := 𝟙 _)
      (c := (MotSpaceFtOn.forget S).map f) (isA1Equiv_of_isIso _) (isA1Equiv_of_isIso _) h
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((ptMap_comp f).trans (Category.id_comp _).symm) ?_ ?_
    swap
    · exact NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
        ConcreteCategory.hom_ext _ _ fun z ↦ by
          refine Subtype.ext (Prod.ext ?_ ?_) <;> rfl))
    exact NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact PointedSSet.app_point (f.app V) n
        · rfl))
  exact isA1Equiv_of_isPushout_of_isPushout (isPushout_smash A Z) (isPushout_smash B Z)
    (fun V ↦ inferInstanceAs (Mono ((wedgePart A Z).obj V).ι))
    (fun V ↦ inferInstanceAs (Mono ((wedgePart B Z).obj V).ι)) hw hZ
    (isA1Equiv_of_isIso (𝟙 _)) rfl (CartesianMonoidalCategory.toUnit_unique _ _) rfl
    ((ptMap_comp _).trans (Category.id_comp _).symm)

/-- The smash product with `𝔾ₘ` preserves pointed zigzags. -/
theorem PtA1Iso.smash_gm {X Y : MotSpaceFtOn S} (h : PtA1Iso X Y) :
    PtA1Iso (X ⊗ MotSpaceFtOn.gm S) (Y ⊗ MotSpaceFtOn.gm S) :=
  h.map (F := tensorRight (MotSpaceFtOn.gm S)) fun _ k ↦
    isA1Equiv_smash _ k (isA1Equiv_whiskerRight_gm k)

/-- The smash product with a constant pointed simplicial set preserves pointed zigzags. -/
theorem PtA1Iso.smash_const (K : PointedSSet.{u}) {X Y : MotSpaceFtOn S} (h : PtA1Iso X Y) :
    PtA1Iso ((Functor.const _).obj K ⊗ X) ((Functor.const _).obj K ⊗ Y) := by
  let C : MotSpaceFtOn S := (Functor.const _).obj K
  have k : PtA1Iso (X ⊗ C) (Y ⊗ C) := h.map (F := tensorRight C) fun _ k ↦
    isA1Equiv_smash _ k (isA1Equiv_whiskerRight_const k K.right)
  exact (PtA1Iso.of_iso (β_ C X)).trans (k.trans (PtA1Iso.of_iso (β_ Y C)))

end AtlasOfSpheres

end
