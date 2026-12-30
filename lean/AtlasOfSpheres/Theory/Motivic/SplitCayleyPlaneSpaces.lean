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

/-! ## A¹-equivalences and mapping cones -/

/-- A map of simplicial presheaves is an *A¹-equivalence* when the map of motivically fibrant
replacements is a weak homotopy equivalence on every scheme. -/
def IsA1Equiv {X Y : SPsh S} (f : X ⟶ Y) : Prop :=
  ∀ V, IsWeakHomotopyEquivalence (((SPsh.fibrantReplacement S).map f).app V)

/-- Isomorphic in the A¹-homotopy category: joined by a zigzag of A¹-equivalences. -/
def A1Iso (X Y : SPsh S) : Prop := Relation.EqvGen (fun X Y ↦ ∃ f : X ⟶ Y, IsA1Equiv f) X Y

lemma A1Iso.of_equiv {X Y : SPsh S} (f : X ⟶ Y) (h : IsA1Equiv f) : A1Iso X Y :=
  .rel _ _ ⟨f, h⟩

lemma A1Iso.symm {X Y : SPsh S} (h : A1Iso X Y) : A1Iso Y X := Relation.EqvGen.symm _ _ h

lemma A1Iso.trans {X Y Z : SPsh S} (h : A1Iso X Y) (h' : A1Iso Y Z) : A1Iso X Z :=
  Relation.EqvGen.trans _ _ _ h h'

/-- An isomorphism of simplicial presheaves is an A¹-equivalence. -/
lemma isA1Equiv_of_isIso {X Y : SPsh S} (f : X ⟶ Y) [IsIso f] : IsA1Equiv f := fun V ↦
  inferInstanceAs (IsWeakHomotopyEquivalence
    ((((SPsh.fibrantReplacement S).mapIso (asIso f)).app V).hom))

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

/-- The quadric `Q_{2n}` as a motivic space. -/
def quadricSpace (n : ℕ) : MotSpaceFtOn S :=
  ({ obj := fun V ↦ ⟨Quadric (Fun V.unop) n, quadricPoint _ _⟩
     map := fun g ↦ ⟨quadricMap (pull g.unop), by
       refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
       · exact map_zero _
       · exact map_zero _
       · change pull g.unop (-1) = -1
         rw [map_neg, map_one]⟩
     map_id := fun V ↦ Pointed.Hom.ext (funext fun p ↦ Subtype.ext
       (Prod.ext (funext fun i ↦ pull_id _) (Prod.ext (funext fun i ↦ pull_id _) (pull_id _))))
     map_comp := fun g h ↦ Pointed.Hom.ext (funext fun p ↦ Subtype.ext
       (Prod.ext (funext fun i ↦ pull_comp h.unop g.unop _)
         (Prod.ext (funext fun i ↦ pull_comp h.unop g.unop _) (pull_comp h.unop g.unop _)))) } :
      (SmFtSite S)ᵒᵖ ⥤ Pointed.{u}) ⋙ discretePointedSSet

end OP2

end AtlasOfSpheres

end
