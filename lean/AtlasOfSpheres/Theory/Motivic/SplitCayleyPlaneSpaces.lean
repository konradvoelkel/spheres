import AtlasOfSpheres.Theory.Motivic.MotivicLeftProper
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlane
import AtlasOfSpheres.Theory.Motivic.AffinePoints
import AtlasOfSpheres.Theory.Motivic.MotivicSuspension

/-!
# `OP²`, `Q₈` and `U` as motivic spaces, mapping cones and A¹-equivalences

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The points of `SplitCayleyPlane.lean` over the global functions of a smooth separated `S`-scheme of
finite type give the pointed motivic spaces `op2Space` (`OP²`), `zSpace` (`Z`), `uSpace`
(`U = OP² ∖ A`) and `quadricSpace` (`Q_{2n}`), all pointed at `diag (0, 1, 0)` (`Q_{2n}` at
`z = -1`). Sections of `OP²` over `V` are maps from `V` to the affine variety, so `op2Space` is its
representable presheaf; a section is in `U` when the functions cutting out `A` have no common zero
on `V`.

`IsA1Equiv f` says that the map of fibrant replacements is a weak homotopy equivalence on every
scheme, `A1Iso` is the equivalence relation it generates (isomorphism in the A¹-homotopy category),
and `cone` is the reduced mapping cone of a map from a pointed space.

## Generality

Every base scheme `S`. The spaces are defined over `Spec ℤ` in effect.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet
  SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ## Zigzags of A¹-equivalences and mapping cones -/

/-- Isomorphic in the A¹-homotopy category: joined by a zigzag of A¹-equivalences. -/
def A1Iso (X Y : SPsh S) : Prop := Relation.EqvGen (fun X Y ↦ ∃ f : X ⟶ Y, IsA1Equiv f) X Y

lemma A1Iso.of_equiv {X Y : SPsh S} (f : X ⟶ Y) (h : IsA1Equiv f) : A1Iso X Y :=
  .rel _ _ ⟨f, h⟩

lemma A1Iso.symm {X Y : SPsh S} (h : A1Iso X Y) : A1Iso Y X := Relation.EqvGen.symm _ _ h

lemma A1Iso.trans {X Y Z : SPsh S} (h : A1Iso X Y) (h' : A1Iso Y Z) : A1Iso X Z :=
  Relation.EqvGen.trans _ _ _ h h'

/-- The base point of a pointed space, as a map from the point. -/
def pointMap (A : MotSpaceFtOn S) : (SPsh.const S).obj Δ[0] ⟶ (MotSpaceFtOn.forget S).obj A where
  app V := SSet.yonedaEquiv.symm (A.basePoint.pt V)
  naturality V W f := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (A.basePoint.map_pt f).symm

/-- The cylinder of the map `f` glued at the end `0`. -/
def coneCyl (A : MotSpaceFtOn S) {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) : SPsh S :=
  pushout (SPsh.cylι ((MotSpaceFtOn.forget S).obj A) 0) f

/-- The part of the cylinder that the reduced cone collapses: the end `1` and the interval over the
base point. -/
def coneCollapse (A : MotSpaceFtOn S) {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) :
    (MotSpaceFtOn.forget S).obj A ⨿ SPsh.cyl ((SPsh.const S).obj Δ[0]) ⟶ coneCyl A f :=
  coprod.desc (SPsh.cylι _ 1 ≫ pushout.inl _ _) ((pointMap A ▷ _) ≫ pushout.inl _ _)

/-- The reduced mapping cone of `f : A ⟶ B`. -/
def cone (A : MotSpaceFtOn S) {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) : SPsh S :=
  pushout (coneCollapse A f) (terminal.from _)

/-- The inclusion of `B` into the cone. -/
def coneInc (A : MotSpaceFtOn S) {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) :
    B ⟶ cone A f :=
  pushout.inr _ _ ≫ pushout.inl _ _

/-- The base point of the cone, the collapsed part. -/
def conePoint (A : MotSpaceFtOn S) {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) :
    (cone A f).BasePoint where
  pt V := (pushout.inr (coneCollapse A f) (terminal.from _)).app V |>.app _
    ((terminalIsTerminal.from ((SPsh.const S).obj Δ[0])).app V |>.app _ (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const _ _ 0)))
  map_pt {V W} g := by
    have e := (terminalIsTerminal.from ((SPsh.const S).obj Δ[0]) ≫
      pushout.inr (coneCollapse A f) (terminal.from _)).naturality g
    have e' := congrArg (fun m ↦ m.app (op (SimplexCategory.mk 0))
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) e
    exact e'.symm

/-- The ends of the cylinder are natural. -/
lemma cylι_naturality {X Y : SPsh S} (g : X ⟶ Y) (i : Fin 2) :
    g ≫ SPsh.cylι Y i = SPsh.cylι X i ≫ g ▷ (SPsh.const S).obj Δ[1] := by
  change g ≫ (ρ_ Y).inv ≫ Y ◁ SPsh.vertex i = ((ρ_ X).inv ≫ X ◁ SPsh.vertex i) ≫ g ▷ _
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg ((ρ_ X).inv ≫ ·) (whisker_exchange g (SPsh.vertex i)).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ Y ◁ SPsh.vertex i) (rightUnitor_inv_naturality g)

/-- The map of cones of a commutative square whose left side preserves the base points. -/
def coneMap {A A' : MotSpaceFtOn S} {B B' : SPsh S} {f : (MotSpaceFtOn.forget S).obj A ⟶ B}
    {f' : (MotSpaceFtOn.forget S).obj A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (h : (MotSpaceFtOn.forget S).map a ≫ f' = f ≫ b)
    (hp : pointMap A ≫ (MotSpaceFtOn.forget S).map a = pointMap A') : cone A f ⟶ cone A' f' := by
  have e (i : Fin 2) := cylι_naturality ((MotSpaceFtOn.forget S).map a) i
  have w0 : SPsh.cylι ((MotSpaceFtOn.forget S).obj A) 0 ≫
      (MotSpaceFtOn.forget S).map a ▷ (SPsh.const S).obj Δ[1] ≫
        pushout.inl (SPsh.cylι ((MotSpaceFtOn.forget S).obj A') 0) f'
      = f ≫ b ≫ pushout.inr _ _ :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pushout.inl _ _) (e 0).symm).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) pushout.condition).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pushout.inr _ _) h).trans
          (Category.assoc _ _ _)
  let c : coneCyl A f ⟶ coneCyl A' f' :=
    pushout.desc ((MotSpaceFtOn.forget S).map a ▷ (SPsh.const S).obj Δ[1] ≫ pushout.inl _ _)
      (b ≫ pushout.inr _ _) w0
  have hc : pushout.inl (SPsh.cylι ((MotSpaceFtOn.forget S).obj A) 0) f ≫ c
      = (MotSpaceFtOn.forget S).map a ▷ (SPsh.const S).obj Δ[1] ≫ pushout.inl _ _ :=
    pushout.inl_desc _ _ _
  have col (j : (MotSpaceFtOn.forget S).obj A ⨿ SPsh.cyl ((SPsh.const S).obj Δ[0]) ⟶ _)
      (hj : j = coneCollapse A f ≫ c) :
      j ≫ pushout.inl (coneCollapse A' f') (terminal.from _)
        = terminal.from _ ≫ pushout.inr (coneCollapse A' f') (terminal.from _) := by
    have k : coneCollapse A f ≫ c
        = coprod.map ((MotSpaceFtOn.forget S).map a) (𝟙 _) ≫ coneCollapse A' f' := by
      refine coprod.hom_ext ?_ ?_
      · simp only [coneCollapse, coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc,
          Category.assoc]
        refine (congrArg (_ ≫ ·) hc).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (· ≫ pushout.inl _ _) (e 1).symm).trans (Category.assoc _ _ _)
      · simp only [coneCollapse, coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc,
          Category.assoc, Category.id_comp]
        refine (congrArg (_ ≫ ·) hc).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact congrArg (· ≫ pushout.inl _ _)
          ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) hp))
    rw [hj, k, Category.assoc, pushout.condition, ← Category.assoc]
    exact congrArg (· ≫ pushout.inr _ _) (terminal.hom_ext _ _)
  refine pushout.desc (c ≫ pushout.inl _ _) (pushout.inr _ _) ?_
  exact (Category.assoc _ _ _).symm.trans (col _ rfl)

/-! ## Cones of A¹-equivalences -/

section ConeEquiv

variable (A : MotSpaceFtOn S)

/-- The base point as a map is a monomorphism. -/
lemma mono_pointMap_app (V : (SmFtSite S)ᵒᵖ) : Mono ((pointMap A).app V) := by
  let r : (MotSpaceFtOn.forget S).obj A ⟶ (SPsh.const S).obj Δ[0] :=
    { app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have : IsSplitMono (pointMap A) := .mk' ⟨r, NatTrans.ext (funext fun _ ↦
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact inferInstanceAs (Mono (((evaluation _ _).obj V).map (pointMap A)))

/-- The collapsed part of the cylinder as a presheaf: `A` at the end `1`, joined to the interval
over the base point. -/
def coneBase : SPsh S :=
  pushout (pointMap A) (SPsh.cylι ((SPsh.const S).obj Δ[0]) 1)

/-- The inclusion of the collapsed part into the cylinder of `f`. -/
def coneBaseι {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) : coneBase A ⟶ coneCyl A f :=
  pushout.desc (SPsh.cylι _ 1 ≫ pushout.inl _ _) ((pointMap A ▷ _) ≫ pushout.inl _ _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pushout.inl _ _)
      (cylι_naturality (pointMap A) 1)).trans (Category.assoc _ _ _)))

/-- The cone is the cylinder of `f` with the collapsed part pushed to a point. -/
lemma isPushout_cone {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) :
    IsPushout (coneBaseι A f) (terminal.from _) (pushout.inl (coneCollapse A f) (terminal.from _))
      (pushout.inr (coneCollapse A f) (terminal.from _)) := by
  let e : (MotSpaceFtOn.forget S).obj A ⨿ SPsh.cyl ((SPsh.const S).obj Δ[0]) ⟶ coneBase A :=
    coprod.desc (pushout.inl _ _) (pushout.inr _ _)
  have he : e ≫ coneBaseι A f = coneCollapse A f :=
    (coprod.desc_comp _ _ _).trans (congrArg₂ coprod.desc (pushout.inl_desc _ _ _)
      (pushout.inr_desc _ _ _))
  have : Epi e := ⟨fun x y h ↦ pushout.hom_ext
    ((coprod.inl_desc_assoc _ _ _).symm.trans ((congrArg (coprod.inl ≫ ·) h).trans
      (coprod.inl_desc_assoc _ _ _)))
    ((coprod.inr_desc_assoc _ _ _).symm.trans ((congrArg (coprod.inr ≫ ·) h).trans
      (coprod.inr_desc_assoc _ _ _)))⟩
  have ht : e ≫ terminal.from (coneBase A) = terminal.from _ := terminal.hom_ext _ _
  refine IsPushout.of_isColimit' ⟨?_⟩ (PushoutCocone.IsColimit.mk _ (fun c ↦
    pushout.desc c.inl c.inr (by
      rw [← he, ← ht, Category.assoc, Category.assoc, c.condition]))
    (fun c ↦ pushout.inl_desc _ _ _) (fun c ↦ pushout.inr_desc _ _ _)
    (fun c m h₁ h₂ ↦ pushout.hom_ext (by rw [pushout.inl_desc, h₁])
      (by rw [pushout.inr_desc, h₂])))
  rw [← cancel_epi e, ← Category.assoc, he, pushout.condition, ← Category.assoc, ht]

/-- The inclusion of the collapsed part is a monomorphism: each level has a retraction, which
sends the end `0` of the cylinder and `B` to the base point. -/
lemma mono_coneBaseι_app {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B)
    (V : (SmFtSite S)ᵒᵖ) : Mono ((coneBaseι A f).app V) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  classical
  have sqD := (IsPushout.of_hasPushout (pointMap A)
    (SPsh.cylι ((SPsh.const S).obj Δ[0]) 1)).map ((evaluation _ _).obj V ⋙ (evaluation _ _).obj n)
  have sqC := (IsPushout.of_hasPushout (SPsh.cylι ((MotSpaceFtOn.forget S).obj A) 0) f).map
    ((evaluation _ _).obj V ⋙ (evaluation _ _).obj n)
  -- the `n`-simplices of `Δ[1]` at the two vertices
  let pt : (Δ[0] : SSet.{u}).obj n :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have pts (x y : (Δ[0] : SSet.{u}).obj n) : x = y :=
    SSet.stdSimplex.objEquiv.injective (by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _)
  let vert (e : Fin 2) : (Δ[1] : SSet.{u}).obj n :=
    (SSet.stdSimplex.δ e : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app n pt
  have hv : vert 0 ≠ vert 1 := by
    intro h
    have h' := congrArg (fun t ↦ SSet.stdSimplex.objEquiv t) h
    have h'' := congrArg (fun g ↦ g.toOrderHom (0 : Fin (n.unop.len + 1))) h'
    exact absurd h'' (show (1 : Fin 2) ≠ 0 by decide)
  have hcyl (X : SPsh S) (e : Fin 2) (z : (X.obj V).obj n) :
      (((SPsh.cylι X e).app V).app n) z = (z, vert e) :=
    Prod.ext rfl (congrArg ((SSet.stdSimplex.δ e).app n) (pts _ _))
  -- the retraction of this level
  let inA : (((MotSpaceFtOn.forget S).obj A).obj V).obj n → ((coneBase A).obj V).obj n :=
    fun z ↦ (((pushout.inl _ _ : _ ⟶ coneBase A).app V).app n) z
  let pt' : (((SPsh.const S).obj Δ[0]).obj V).obj n := pt
  let inI : (Δ[1] : SSet.{u}).obj n → ((coneBase A).obj V).obj n :=
    fun t ↦ (((pushout.inr _ _ : _ ⟶ coneBase A).app V).app n) (pt', t)
  have glue : inA ((((pointMap A).app V).app n) pt') = inI (vert 1) := by
    have h := ConcreteCategory.congr_hom sqD.w pt'
    refine h.trans (congrArg (((pushout.inr _ _ : _ ⟶ coneBase A).app V).app n) ?_)
    exact hcyl _ 1 pt'
  let rA : ((SPsh.cyl ((MotSpaceFtOn.forget S).obj A)).obj V).obj n ⟶ ((coneBase A).obj V).obj n :=
    TypeCat.ofHom fun q ↦ if q.2 = vert 1 then inA q.1 else inI q.2
  let rB : (B.obj V).obj n ⟶ ((coneBase A).obj V).obj n := TypeCat.ofHom fun _ ↦ inI (vert 0)
  have hr : ((SPsh.cylι ((MotSpaceFtOn.forget S).obj A) 0).app V).app n ≫ rA =
      (f.app V).app n ≫ rB := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change (if ((((SPsh.cylι _ 0).app V).app n) z).2 = vert 1 then
      inA ((((SPsh.cylι _ 0).app V).app n) z).1
        else inI ((((SPsh.cylι _ 0).app V).app n) z).2) = inI (vert 0)
    rw [hcyl, ite_eq_right hv]
  let r : ((coneCyl A f).obj V).obj n ⟶ ((coneBase A).obj V).obj n := sqC.desc rA rB hr
  have key : (((coneBaseι A f).app V).app n) ≫ r = 𝟙 _ := by
    refine sqD.hom_ext ?_ ?_
    · refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      have d : (pushout.inl _ _ : (MotSpaceFtOn.forget S).obj A ⟶ coneBase A) ≫ coneBaseι A f =
          SPsh.cylι ((MotSpaceFtOn.forget S).obj A) 1 ≫
            (pushout.inl _ _ : SPsh.cyl ((MotSpaceFtOn.forget S).obj A) ⟶ coneCyl A f) :=
        pushout.inl_desc _ _ _
      have e₁ : (((coneBaseι A f).app V).app n) (inA z) =
          (((pushout.inl _ _ : SPsh.cyl ((MotSpaceFtOn.forget S).obj A) ⟶ coneCyl A f).app V).app
            n) ((((SPsh.cylι ((MotSpaceFtOn.forget S).obj A) 1).app V).app n) z) :=
        ConcreteCategory.congr_hom (congrArg
          (fun m : (MotSpaceFtOn.forget S).obj A ⟶ coneCyl A f ↦ (m.app V).app n) d) z
      have e₂ := ConcreteCategory.congr_hom (sqC.inl_desc rA rB hr)
        ((((SPsh.cylι _ 1).app V).app n) z)
      change r ((((coneBaseι A f).app V).app n) (inA z)) = inA z
      rw [e₁]
      refine e₂.trans ?_
      change (if ((((SPsh.cylι _ 1).app V).app n) z).2 = vert 1 then
        inA ((((SPsh.cylι _ 1).app V).app n) z).1
          else inI ((((SPsh.cylι _ 1).app V).app n) z).2) = inA z
      rw [hcyl, ite_eq_left rfl]
    · refine ConcreteCategory.hom_ext _ _ fun q ↦ ?_
      obtain ⟨z, t⟩ := q
      obtain rfl : z = pt' := pts _ _
      have d : (pushout.inr _ _ : SPsh.cyl ((SPsh.const S).obj Δ[0]) ⟶ coneBase A) ≫
          coneBaseι A f = (pointMap A ▷ (SPsh.const S).obj Δ[1]) ≫
            (pushout.inl _ _ : SPsh.cyl ((MotSpaceFtOn.forget S).obj A) ⟶ coneCyl A f) :=
        pushout.inr_desc _ _ _
      let q : ((SPsh.cyl ((SPsh.const S).obj Δ[0])).obj V).obj n := (pt', t)
      let q' : ((SPsh.cyl ((MotSpaceFtOn.forget S).obj A)).obj V).obj n :=
        (((pointMap A ▷ (SPsh.const S).obj Δ[1]).app V).app n) q
      have e₁ : (((coneBaseι A f).app V).app n) (inI t) =
          (((pushout.inl _ _ : SPsh.cyl ((MotSpaceFtOn.forget S).obj A) ⟶ coneCyl A f).app V).app
            n) q' :=
        ConcreteCategory.congr_hom (congrArg
          (fun m : SPsh.cyl ((SPsh.const S).obj Δ[0]) ⟶ coneCyl A f ↦ (m.app V).app n) d) q
      have e₂ := ConcreteCategory.congr_hom (sqC.inl_desc rA rB hr) q'
      change r ((((coneBaseι A f).app V).app n) (inI t)) = inI t
      rw [e₁]
      refine e₂.trans ?_
      change (if t = vert 1 then inA ((((pointMap A).app V).app n) pt') else inI t) = inI t
      split
      · next h => rw [h]; exact glue
      · rfl
  intro x y hxy
  have hx := ConcreteCategory.congr_hom key x
  have hy := ConcreteCategory.congr_hom key y
  exact hx.symm.trans ((congrArg r hxy).trans hy)

/-- *The cone of a commutative square of A¹-equivalences is an A¹-equivalence.* -/
theorem isA1Equiv_coneMap {A A' : MotSpaceFtOn S} {B B' : SPsh S}
    {f : (MotSpaceFtOn.forget S).obj A ⟶ B} {f' : (MotSpaceFtOn.forget S).obj A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : (MotSpaceFtOn.forget S).map a ≫ f' = f ≫ b)
    (hp : pointMap A ≫ (MotSpaceFtOn.forget S).map a = pointMap A')
    (ha : IsA1Equiv ((MotSpaceFtOn.forget S).map a)) (hb : IsA1Equiv b) :
    IsA1Equiv (coneMap a b h hp) := by
  let α := (MotSpaceFtOn.forget S).map a
  have mono_cylι (X : SPsh S) (i : Fin 2) (V : (SmFtSite S)ᵒᵖ) : Mono ((SPsh.cylι X i).app V) := by
    have : IsSplitMono (SPsh.cylι X i) := .mk' ⟨SPsh.cylπ X, SPsh.cylι_π X i⟩
    exact inferInstanceAs (Mono (((evaluation _ _).obj V).map (SPsh.cylι X i)))
  have cylι_equiv (X : SPsh S) (i : Fin 2) : IsA1Equiv (SPsh.cylι X i) :=
    SPsh.isA1Equiv_of_objectwise _ (SPsh.isWeakHomotopyEquivalence_cylι X i)
  -- the cylinder of `A`
  have hα : IsA1Equiv (α ▷ (SPsh.const S).obj Δ[1]) :=
    (cylι_equiv _ 0).of_precomp (by rw [← cylι_naturality]; exact ha.comp (cylι_equiv _ 0))
  -- the cylinder of `f`
  let γ : coneCyl A f ⟶ coneCyl A' f' :=
    pushout.desc (α ▷ (SPsh.const S).obj Δ[1] ≫ pushout.inl _ _) (b ≫ pushout.inr _ _)
      ((Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ pushout.inl _ _) (cylι_naturality α 0).symm).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (α ≫ ·) pushout.condition).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pushout.inr _ _) h).trans
          (Category.assoc _ _ _))
  have hγ : IsA1Equiv γ :=
    SPsh.isA1Equiv_of_isPushout_of_isPushout (IsPushout.of_hasPushout _ _)
      (IsPushout.of_hasPushout _ _) (mono_cylι _ 0) (mono_cylι _ 0) ha hα hb
      (cylι_naturality α 0) h.symm (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
  -- the collapsed part
  let β : coneBase A ⟶ coneBase A' :=
    pushout.desc (α ≫ pushout.inl _ _) (pushout.inr _ _)
      ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pushout.inl _ _) hp).trans
        pushout.condition)
  have hβ : IsA1Equiv β :=
    SPsh.isA1Equiv_of_isPushout_of_isPushout (IsPushout.of_hasPushout _ _).flip
      (IsPushout.of_hasPushout _ _).flip (mono_cylι _ 1) (mono_cylι _ 1)
      (isA1Equiv_of_isIso (𝟙 _)) (isA1Equiv_of_isIso (𝟙 _)) ha
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.id_comp, hp])
      ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm) (pushout.inl_desc _ _ _)
  have hβγ : coneBaseι A f ≫ γ = β ≫ coneBaseι A' f' := by
    have ι₁ (C : MotSpaceFtOn S) {D : SPsh S} (g : (MotSpaceFtOn.forget S).obj C ⟶ D) :
        (pushout.inl _ _ : _ ⟶ coneBase C) ≫ coneBaseι C g =
          SPsh.cylι ((MotSpaceFtOn.forget S).obj C) 1 ≫
            (pushout.inl _ _ : _ ⟶ coneCyl C g) := pushout.inl_desc _ _ _
    have ι₂ (C : MotSpaceFtOn S) {D : SPsh S} (g : (MotSpaceFtOn.forget S).obj C ⟶ D) :
        (pushout.inr _ _ : _ ⟶ coneBase C) ≫ coneBaseι C g =
          (pointMap C ▷ (SPsh.const S).obj Δ[1]) ≫
            (pushout.inl _ _ : _ ⟶ coneCyl C g) := pushout.inr_desc _ _ _
    have γ₁ : (pushout.inl _ _ : _ ⟶ coneCyl A f) ≫ γ =
        α ▷ (SPsh.const S).obj Δ[1] ≫ (pushout.inl _ _ : _ ⟶ coneCyl A' f') :=
      pushout.inl_desc _ _ _
    have β₁ : (pushout.inl _ _ : _ ⟶ coneBase A) ≫ β = α ≫ pushout.inl _ _ := pushout.inl_desc _ _ _
    have β₂ : (pushout.inr _ _ : _ ⟶ coneBase A) ≫ β = pushout.inr _ _ := pushout.inr_desc _ _ _
    have w : pointMap A ▷ (SPsh.const S).obj Δ[1] ≫ α ▷ (SPsh.const S).obj Δ[1] =
        pointMap A' ▷ (SPsh.const S).obj Δ[1] :=
      (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) hp)
    refine pushout.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ γ) (ι₁ A f)).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) γ₁).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (cylι_naturality α 1).symm).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (α ≫ ·) (ι₁ A' f')).symm.trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ coneBaseι A' f') β₁).symm.trans
          (Category.assoc _ _ _)
    · exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ γ) (ι₂ A f)).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) γ₁).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) w).trans <|
        (ι₂ A' f').symm.trans <| (congrArg (· ≫ coneBaseι A' f') β₂).symm.trans
          (Category.assoc _ _ _)
  have h₁ : (pushout.inl _ _ : _ ⟶ cone A f) ≫ coneMap a b h hp =
      γ ≫ (pushout.inl _ _ : _ ⟶ cone A' f') := pushout.inl_desc _ _ _
  have h₂ : (pushout.inr _ _ : _ ⟶ cone A f) ≫ coneMap a b h hp =
      (pushout.inr _ _ : _ ⟶ cone A' f') := pushout.inr_desc _ _ _
  exact SPsh.isA1Equiv_of_isPushout_of_isPushout (isPushout_cone A f) (isPushout_cone A' f')
    (mono_coneBaseι_app A f) (mono_coneBaseι_app A' f') hβ hγ (isA1Equiv_of_isIso (𝟙 _)) hβγ
    (terminal.hom_ext _ _) h₁ (h₂.trans (Category.id_comp _).symm)

end ConeEquiv

/-! ## The spaces -/

namespace OP2

open TauCeti Steinberg

variable {R T : Type*} [CommRing R] [CommRing T]

/-- The base point `diag (0, 1, 0)`, a point of `Z`. -/
def pointE (R : Type*) [CommRing R] : AlbertAlgebra R := ⟨![0, 1, 0], 0⟩

lemma inZ_pointE : InZ (pointE R) where
  rankOne :=
    { trace := by change (0 : R) + 1 + 0 = 1; simp
      diag := fun i ↦ by
        have : Octonion.norm ((pointE R).offDiag i) = 0 := Octonion.norm_zero
        rw [this]
        fin_cases i
        · change (1 : R) * 0 = 0; simp
        · change (0 : R) * 0 = 0; simp
        · change (0 : R) * 1 = 0; simp
      off := fun i ↦ by
        change Octonion.conj ((0 : Octonion R) * 0) = _ • (0 : Octonion R)
        simp }
  diag0 := rfl
  off1 := rfl
  off2 := rfl

lemma map_pointE (f : R →+* T) : map f (pointE R) = pointE T := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ map_zero (Octonion.map f))
  fin_cases i <;> simp [pointE]

lemma map_id_point (A : AlbertAlgebra R) : map (RingHom.id R) A = A := by
  refine AlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  rw [map_offDiag, Octonion.map_id]; rfl

lemma map_map {U : Type*} [CommRing U] (f : R →+* T) (g : T →+* U) (A : AlbertAlgebra R) :
    map g (map f A) = map (g.comp f) A := by
  refine AlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  simp only [map_offDiag, Octonion.map_comp]; rfl

lemma InZ.map {A : AlbertAlgebra R} (h : InZ A) (f : R →+* T) : InZ (OP2.map f A) where
  rankOne := h.rankOne.map f
  diag0 := by rw [map_diag, h.diag0, map_zero]
  off1 := by rw [map_offDiag, h.off1, map_zero]
  off2 := by rw [map_offDiag, h.off2, map_zero]

/-- A point over `V` lies in `U` when the functions cutting out `A` have no common zero on `V`. -/
def InUOn (V : SmFtSite S) (A : AlbertAlgebra (Fun V)) : Prop :=
  ∀ x : V.scheme, ∃ a ∈ aGenerators A, x ∈ V.scheme.basicOpen a

lemma InUOn.map {V W : SmFtSite S} (g : W ⟶ V) {A : AlbertAlgebra (Fun V)} (h : InUOn V A) :
    InUOn W (OP2.map (pull g) A) := by
  intro x
  obtain ⟨a, ha, hx⟩ := h (g.hom.left.base x)
  refine ⟨pull g a, by rw [aGenerators_map]; exact ⟨a, ha, rfl⟩, ?_⟩
  change x ∈ W.scheme.basicOpen (g.hom.left.appTop a)
  have e : g.hom.left ⁻¹ᵁ V.scheme.basicOpen a = W.scheme.basicOpen (g.hom.left.appTop a) :=
    Scheme.preimage_basicOpen_top _ _
  rw [← e]
  exact hx

lemma InZ.inUOn {V : SmFtSite S} {A : AlbertAlgebra (Fun V)} (h : InZ A) : InUOn V A := by
  intro x
  refine ⟨A.diag 0 - 1, by simp [aGenerators], ?_⟩
  rw [h.diag0, zero_sub, Scheme.basicOpen_of_isUnit _ isUnit_one.neg]
  trivial

/-- A condition on points of the plane, stable under base change and true of the base point. -/
structure PointCondition (S : Scheme.{u}) where
  /-- The condition. -/
  holds : ∀ V : SmFtSite S, AlbertAlgebra (Fun V) → Prop
  /-- It is stable under base change. -/
  map : ∀ {V W : SmFtSite S} (g : W ⟶ V) (A), holds V A → holds W (OP2.map (pull g) A)
  /-- The base point satisfies it. -/
  base : ∀ V, holds V (pointE (Fun V))

/-- The presheaf of pointed sets of such points. -/
def pointsPre (c : PointCondition S) : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := Pointed.of (⟨pointE _, c.base _⟩ : {A // c.holds V.unop A})
  map g := ⟨fun A ↦ ⟨OP2.map (pull g.unop) A.1, c.map g.unop _ A.2⟩,
    Subtype.ext (map_pointE _)⟩
  map_id V := Pointed.Hom.ext (funext fun A ↦ Subtype.ext (by
    change OP2.map (pull (𝟙 V.unop)) A.1 = A.1
    rw [show pull (𝟙 V.unop) = RingHom.id _ from RingHom.ext pull_id, map_id_point]))
  map_comp g h := Pointed.Hom.ext (funext fun A ↦ Subtype.ext (by
    change OP2.map (pull (h.unop ≫ g.unop)) A.1 = OP2.map (pull h.unop) (OP2.map (pull g.unop) A.1)
    rw [map_map, show pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) from
      RingHom.ext (pull_comp _ _)]))

/-- The motivic space of such points. -/
def pointsSpace (c : PointCondition S) : MotSpaceFtOn S := pointsPre c ⋙ discretePointedSSet

/-- The inclusion of the points with a stronger condition. -/
def pointsIncl (c d : PointCondition S) (h : ∀ V A, c.holds V A → d.holds V A) :
    pointsSpace c ⟶ pointsSpace d :=
  Functor.whiskerRight (show pointsPre c ⟶ pointsPre d from
    { app := fun V ↦ ⟨fun A : {A // c.holds V.unop A} ↦
        (⟨A.1, h _ _ A.2⟩ : {A // d.holds V.unop A}), rfl⟩
      naturality := fun _ _ _ ↦ rfl }) discretePointedSSet

variable (S)

/-- The condition of `OP²`. -/
def op2Condition : PointCondition S :=
  ⟨fun _ A ↦ IsRankOne A, fun _ _ h ↦ h.map _, fun _ ↦ inZ_pointE.rankOne⟩

/-- The condition of `Z`. -/
def zCondition : PointCondition S := ⟨fun _ A ↦ InZ A, fun _ _ h ↦ h.map _, fun _ ↦ inZ_pointE⟩

/-- The condition of `U`. -/
def uCondition : PointCondition S :=
  ⟨fun V A ↦ IsRankOne A ∧ InUOn V A, fun _ _ h ↦ ⟨h.1.map _, h.2.map _⟩,
    fun _ ↦ ⟨inZ_pointE.rankOne, inZ_pointE.inUOn⟩⟩

/-- `OP²`. -/
def op2Space : MotSpaceFtOn S := pointsSpace (op2Condition S)

/-- `Z = Q₈`, the line of the plane. -/
def zSpace : MotSpaceFtOn S := pointsSpace (zCondition S)

/-- `U = OP² ∖ A`. -/
def uSpace : MotSpaceFtOn S := pointsSpace (uCondition S)

/-- The inclusion `Z ⟶ U`. -/
def zToU : zSpace S ⟶ uSpace S := pointsIncl _ _ fun _ _ h ↦ ⟨h.rankOne, h.inUOn⟩

/-- The inclusion `U ⟶ OP²`. -/
def uToOP2 : uSpace S ⟶ op2Space S := pointsIncl _ _ fun _ _ h ↦ h.1

/-- The points of the quadric `Q_{2n}`, pointed at `x = y = 0`, `z = -1`. The automorphism
`z ↦ -1 - z` of `Q_{2n}` takes this point to `x = y = 0`, `z = 0`. -/
def quadricPoint (R : Type*) [CommRing R] (n : ℕ) : Quadric R n :=
  ⟨(0, 0, -1), by simp⟩

/-- Base change of points of `Q_{2n}`. -/
def quadricMap (f : R →+* T) {n : ℕ} (p : Quadric R n) : Quadric T n :=
  ⟨(f ∘ p.1.1, f ∘ p.1.2.1, f p.1.2.2), by
    rw [← RingHom.map_dotProduct, p.2, map_mul, map_add, map_one]⟩

/-- The presheaf of pointed sets of the points of `Q_{2n}`. -/
def quadricPre (n : ℕ) : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := Pointed.of (quadricPoint (Fun V.unop) n)
  map g := ⟨quadricMap (pull g.unop), Subtype.ext
    (Prod.ext (funext fun _ ↦ map_zero _) (Prod.ext (funext fun _ ↦ map_zero _)
      ((map_neg _ _).trans (congrArg _ (map_one _)))))⟩
  map_id V := Pointed.Hom.ext (funext fun p ↦ Subtype.ext
    (Prod.ext (funext fun i ↦ pull_id _) (Prod.ext (funext fun i ↦ pull_id _) (pull_id _))))
  map_comp g h := Pointed.Hom.ext (funext fun p ↦ Subtype.ext
    (Prod.ext (funext fun i ↦ pull_comp h.unop g.unop _)
      (Prod.ext (funext fun i ↦ pull_comp h.unop g.unop _) (pull_comp h.unop g.unop _))))

/-- The quadric `Q_{2n}` as a motivic space. -/
def quadricSpace (n : ℕ) : MotSpaceFtOn S := quadricPre S n ⋙ discretePointedSSet

end OP2

end AtlasOfSpheres

end
