import AtlasOfSpheres.Theory.Simplicial.CodiscreteLine
import AtlasOfSpheres.Theory.Simplicial.PointedCircle
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Fibration
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback

/-!
# The simplicial circle and the classifying space of the integers

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`intB` is the simplicial abelian group with `n`-simplices the maps `[n] ⟶ ℤ` modulo the constant
ones, a model of the classifying space `Bℤ`; `codiscrete ℤ ⟶ intB` is its universal cover. The
map `circleToIntB : S¹ ⟶ Bℤ` sends the edge of `S¹ = Δ[1]/∂Δ[1]` to the class of `(0, 1)`.

## Main result

* `anodyneExtensions_circleToIntB`: `S¹ ⟶ Bℤ` is anodyne.

The proof: `S¹ ⟶ Bℤ` is injective and the preimage of `S¹` in the universal cover is the line, which
is weakly contractible (`CodiscreteLine.lean`). Factor `S¹ ⟶ Bℤ` as an anodyne extension `S¹ ⟶ K`
and a Kan fibration `K ⟶ Bℤ`. By right properness (TauCeti) the pullback of the universal cover to
`K` is weakly contractible too, so its map to the universal cover is a trivial fibration; and so is
`K ⟶ Bℤ`, because every simplex of `Bℤ` lifts to the universal cover.

## Generality

Any universe.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

/-- The constant maps `[n] ⟶ ℤ`. -/
def constSubgroup (n : ℕ) : AddSubgroup (Fin (n + 1) → IntU.{u}) where
  carrier := {s | ∀ i j, s i = s j}
  add_mem' hs ht i j := congrArg₂ (· + ·) (hs i j) (ht i j)
  zero_mem' _ _ := rfl
  neg_mem' hs i j := congrArg (- ·) (hs i j)

/-- Restriction of maps `[n] ⟶ ℤ` along an operator. -/
def restrictHom {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (Fin (m.unop.len + 1) → IntU.{u}) →+ (Fin (n.unop.len + 1) → IntU.{u}) where
  toFun s := s ∘ f.unop.toOrderHom
  map_zero' := rfl
  map_add' _ _ := rfl

/-- *The classifying space `Bℤ`* as a simplicial abelian group: the maps `[n] ⟶ ℤ` modulo the
constant ones. -/
def intB : SimplicialObject AddCommGrpCat.{u} where
  obj n := .of ((Fin (n.unop.len + 1) → IntU.{u}) ⧸ constSubgroup.{u} n.unop.len)
  map f := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (restrictHom f) fun _ hs _ _ ↦ hs _ _)
  map_id n := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl

/-- The simplicial set `Bℤ`. -/
abbrev intBSSet : SSet.{u} := intB.{u} ⋙ forget _

/-- The universal cover `Eℤ ⟶ Bℤ`. -/
def intCover : codiscrete IntU.{u} ⟶ intBSSet.{u} where
  app n := TypeCat.ofHom fun s ↦
    (QuotientAddGroup.mk s : (Fin (n.unop.len + 1) → IntU.{u}) ⧸ constSubgroup.{u} n.unop.len)
  naturality _ _ _ := rfl

/-- The universal cover is onto. -/
lemma surjective_intCover (n : SimplexCategoryᵒᵖ) : Function.Surjective (intCover.{u}.app n) :=
  fun x ↦ QuotientAddGroup.mk_surjective (s := constSubgroup.{u} n.unop.len) x

/-- Two simplices of the universal cover have the same image if they differ by a constant. -/
lemma intCover_eq_iff {n : SimplexCategoryᵒᵖ} (s t : (codiscrete IntU.{u}).obj n) :
    intCover.app n s = intCover.app n t ↔
      ∀ i j, (t i).down - (s i).down = (t j).down - (s j).down := by
  refine (QuotientAddGroup.eq (s := constSubgroup.{u} n.unop.len)).trans
    (forall₂_congr fun i j ↦ ?_)
  refine ULift.down_injective.eq_iff.symm.trans ?_
  change -(s i).down + (t i).down = -(s j).down + (t j).down ↔ _
  omega

/-- `Bℤ` is a Kan complex. -/
instance : KanComplex intBSSet.{u} := SimplicialObject.kanComplex_comp_forget_addCommGrpCat _

/-- The universal cover of `Bℤ` is a Kan fibration. -/
instance : Fibration intCover.{u} := by
  let _ : ∀ n, AddGroup ((codiscrete IntU.{u}).obj n) := fun n ↦
    inferInstanceAs (AddGroup (Fin (n.unop.len + 1) → IntU.{u}))
  let _ : ∀ n, AddGroup (intBSSet.{u}.obj n) := fun n ↦
    inferInstanceAs (AddGroup (intB.{u}.obj n))
  exact intCover.fibration_of_addGroup_of_surjective (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    fun _ ↦ surjective_intCover _

/-! ## The circle in `Bℤ` -/

/-- The edge `(0, 1)` of the universal cover. -/
def unitEdge : (Δ[1] : SSet.{u}) ⟶ codiscrete IntU.{u} where
  app _ := TypeCat.ofHom fun x j ↦ ⟨((stdSimplex.objEquiv x).toOrderHom j : ℕ)⟩
  naturality _ _ _ := rfl

/-- A simplex of `∂Δ[1]` is constant. -/
lemma boundary_one_const {n : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{u}).obj n)
    (i j : Fin (n.unop.len + 1)) :
    (stdSimplex.objEquiv x.val).toOrderHom i = (stdSimplex.objEquiv x.val).toOrderHom j := by
  have h : ¬ Function.Surjective (stdSimplex.objEquiv x.val).toOrderHom := x.property
  generalize (stdSimplex.objEquiv x.val).toOrderHom = f at h ⊢
  change Fin (n.unop.len + 1) →o Fin 2 at f
  change ¬ Function.Surjective f at h
  by_contra hij
  refine h fun c ↦ ?_
  by_contra hc
  push Not at hc
  have h₁ := hc i
  have h₂ := hc j
  omega

/-- A constant simplex of `Δ[1]` is in the boundary. -/
lemma mem_boundary_one {n : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj n)
    (h : ∀ i j, (stdSimplex.objEquiv x).toOrderHom i = (stdSimplex.objEquiv x).toOrderHom j) :
    x ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
  change ¬ Function.Surjective (stdSimplex.objEquiv x).toOrderHom
  intro hs
  obtain ⟨i, hi⟩ := hs (0 : Fin 2)
  obtain ⟨j, hj⟩ := hs (1 : Fin 2)
  have := hi.symm.trans ((h i j).trans hj)
  exact absurd this (by decide)

/-- *The map `S¹ ⟶ Bℤ`*, the class of the edge `(0, 1)`. -/
def circleToIntB : PtSSet.circle.{u}.right ⟶ intBSSet.{u} :=
  pushout.desc (unitEdge ≫ intCover)
    { app n := TypeCat.ofHom fun _ ↦ (0 : intB.{u}.obj n)
      naturality _ _ f := by
        ext
        exact (map_zero (intB.{u}.map f).hom).symm } (by
    refine NatTrans.ext (funext fun n ↦ ?_)
    ext x
    exact (intCover_eq_iff (unitEdge.app n x.val) (0 : Fin (n.unop.len + 1) → IntU.{u})).2
      fun i j ↦ congrArg (fun a : Fin 2 ↦ (0 : ℤ) - ((a : ℕ) : ℤ)) (boundary_one_const x i j))

/-- The quotient map `Δ[1] ⟶ S¹`. -/
def circleEdge : (Δ[1] : SSet.{u}) ⟶ PtSSet.circle.{u}.right := pushout.inl _ _

/-- The map from the circle to `Bℤ` on the edge is the image of the edge of the universal cover. -/
lemma circleEdge_circleToIntB : circleEdge.{u} ≫ circleToIntB = unitEdge ≫ intCover :=
  pushout.inl_desc _ _ _

/-- `S¹ ⟶ Bℤ` on the simplices of the edge. -/
lemma circleToIntB_app {n : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj n) :
    circleToIntB.app n (circleEdge.app n x) = intCover.app n (unitEdge.app n x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app circleEdge_circleToIntB.{u} n) x

/-- The quotient map `Δ[1] ⟶ S¹` is onto. -/
lemma surjective_circleEdge (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (circleEdge.{u}.app n) := by
  have hs : IsSplitEpi (stdSimplex.isTerminalObj₀.from (SSet.boundary.{u} 1 : SSet.{u})) :=
    ⟨⟨SSet.boundary.ι (n := 0) 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have : Epi circleEdge.{u} := inferInstanceAs (Epi (pushout.inl _ _))
  exact (CategoryTheory.epi_iff_surjective _).1 inferInstance

/-- Two simplices of `∂Δ[1]` have the same image in `S¹`. -/
lemma circleEdge_eq_of_mem {n : SimplexCategoryᵒᵖ} {x y : (Δ[1] : SSet.{u}).obj n}
    (hx : x ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n)
    (hy : y ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n) :
    circleEdge.app n x = circleEdge.app n y := by
  have h (z : (∂Δ[1] : SSet.{u}).obj n) := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pushout.condition (f := (SSet.boundary.{u} 1).ι)
      (g := stdSimplex.isTerminalObj₀.from (SSet.boundary.{u} 1 : SSet.{u}))) n) z
  refine (h ⟨x, hx⟩).trans (Eq.trans ?_ (h ⟨y, hy⟩).symm)
  refine congrArg ((pushout.inr _ _ : Δ[0] ⟶ _).app n) ?_
  exact stdSimplex.objEquiv.injective (by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _)

/-- `S¹ ⟶ Bℤ` is injective. -/
instance : Mono circleToIntB.{u} := by
  have (n : SimplexCategoryᵒᵖ) : Mono (circleToIntB.{u}.app n) := by
    refine (CategoryTheory.mono_iff_injective _).2 fun a b hab ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_circleEdge n a
    obtain ⟨y, rfl⟩ := surjective_circleEdge n b
    have hxy := (intCover_eq_iff _ _).1
      ((circleToIntB_app x).symm.trans (hab.trans (circleToIntB_app y)))
    let f := (stdSimplex.objEquiv x).toOrderHom
    let g := (stdSimplex.objEquiv y).toOrderHom
    have hxy (i j) : ((g i : ℕ) : ℤ) - (f i : ℕ) = ((g j : ℕ) : ℤ) - (f j : ℕ) := hxy i j
    have hf (i) : (f i : ℕ) < 2 := (f i).isLt
    have hg (i) : (g i : ℕ) < 2 := (g i).isLt
    by_cases hfg : ∀ i, f i = g i
    · exact congrArg _ (stdSimplex.objEquiv.injective (by ext i : 3; exact hfg i))
    · push Not at hfg
      obtain ⟨i, hi⟩ := hfg
      have hi : (f i : ℕ) ≠ g i := fun h ↦ hi (Fin.ext h)
      refine circleEdge_eq_of_mem (mem_boundary_one _ fun j k ↦ ?_)
        (mem_boundary_one _ fun j k ↦ ?_) <;>
      · refine Fin.ext ?_
        have := hf i; have := hg i; have := hf j; have := hg j; have := hf k; have := hg k
        have := hxy i j; have := hxy i k
        first
        | change (f j : ℕ) = f k; omega
        | change (g j : ℕ) = g k; omega
  exact NatTrans.mono_of_mono_app _

/-- The preimage of the circle in the universal cover is the line. -/
lemma range_snd_circle : Subcomplex.range
    (pullback.snd circleToIntB.{u} intCover) = line := by
  ext n s
  have sq := (IsPullback.of_hasPullback circleToIntB.{u} intCover).map
    ((CategoryTheory.evaluation _ _).obj n)
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨x, hx⟩ := surjective_circleEdge n ((pullback.fst circleToIntB.{u} intCover).app n p)
    have h : circleToIntB.app n ((pullback.fst circleToIntB.{u} intCover).app n p) =
        intCover.app n s :=
      Eq.trans (ConcreteCategory.congr_hom sq.w p)
        (congrArg (fun y : (codiscrete IntU.{u}).obj n ↦ intCover.app n y) hp :)
    have h' := (congrArg (circleToIntB.app n) hx).trans h
    have h'' := (intCover_eq_iff _ _).1 ((circleToIntB_app x).symm.trans h')
    intro i j hij
    have hm : ((stdSimplex.objEquiv x).toOrderHom i : ℕ) ≤ (stdSimplex.objEquiv x).toOrderHom j :=
      (stdSimplex.objEquiv x).toOrderHom.monotone hij
    have hj : ((stdSimplex.objEquiv x).toOrderHom j : ℕ) < 2 :=
      ((stdSimplex.objEquiv x).toOrderHom j).isLt
    have := h'' i j
    change (s i).down - (((stdSimplex.objEquiv x).toOrderHom i : ℕ) : ℤ) =
      (s j).down - (((stdSimplex.objEquiv x).toOrderHom j : ℕ) : ℤ) at this
    omega
  · intro hs
    have hs : IsStep (n := n.unop.len) s := hs
    let f : Fin (n.unop.len + 1) →o Fin 2 :=
      { toFun i := ⟨((s i).down - (s 0).down).toNat, by have := hs 0 i (Fin.zero_le _); omega⟩
        monotone' i j hij := by
          have := hs i j hij
          exact Fin.mk_le_mk.2 (by omega) }
    let x : (Δ[1] : SSet.{u}).obj n := stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f)
    have h : circleToIntB.app n (circleEdge.app n x) = intCover.app n s := by
      refine (circleToIntB_app x).trans ((intCover_eq_iff _ _).2 fun i j ↦ ?_)
      change (s i).down - ((((s i).down - (s 0).down).toNat : ℕ) : ℤ) =
        (s j).down - ((((s j).down - (s 0).down).toNat : ℕ) : ℤ)
      have := hs 0 i (Fin.zero_le _)
      have := hs 0 j (Fin.zero_le _)
      omega
    obtain ⟨p, -, hp⟩ := Types.exists_of_isPullback sq _ _ h
    exact ⟨p, hp⟩

/-- The universal cover of the circle is weakly contractible. -/
instance : IsWeaklyContractible (pullback circleToIntB.{u} intCover) := by
  have h : IsWeaklyContractible
      (Subcomplex.range (pullback.snd circleToIntB.{u} intCover) : SSet.{u}) := by
    rw [range_snd_circle]
    infer_instance
  exact .of_iso (asIso (Subcomplex.toRange (pullback.snd circleToIntB.{u} intCover))).symm

/-- *`S¹ ⟶ Bℤ` is anodyne.* -/
theorem anodyneExtensions_circleToIntB : anodyneExtensions circleToIntB.{u} := by
  let d := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u}) circleToIntB
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have hi := d.hi.isWeakHomotopyEquivalence
  have : KanComplex d.Z := isFibrant_of_fibration d.p
  have sq := IsPullback.of_hasPullback d.p intCover.{u}
  have sq₁ : IsPullback (pullback.fst circleToIntB.{u} intCover) (pullback.snd _ _)
    (d.i ≫ d.p) intCover := by rw [d.fac]; exact .of_hasPullback _ _
  have sq₂ := IsPullback.of_right' sq₁.flip sq.flip
  have : Fibration (pullback.fst d.p intCover.{u}) := inferInstance
  have hP := isWeakHomotopyEquivalence_fst_of_isPullback sq₂
  have hL : IsWeaklyContractible (pullback circleToIntB.{u} intCover) := inferInstance
  have : IsWeaklyContractible (pullback d.p intCover.{u}) :=
    (@isWeaklyContractible_iff_of_isWeakHomotopyEquivalence _ _ _ hP).1 hL
  have hw : IsWeakHomotopyEquivalence (pullback.snd d.p intCover.{u}) :=
    .of_postcomp _ (stdSimplex.isTerminalObj₀.from (codiscrete IntU.{u}))
  have ht := (rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 hw
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp d.p := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a b} σ ↦ ?_⟩
    obtain ⟨s, hs⟩ := surjective_intCover _ (yonedaEquiv b)
    have hb : yonedaEquiv.symm s ≫ intCover = b := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hs]
    have := ht _ (show Mono (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι from inferInstance)
    have σ' : CommSq (sq.lift a ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm s)
        (by rw [Category.assoc, hb, σ.w])) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
        (pullback.snd d.p intCover) (yonedaEquiv.symm s) := ⟨sq.lift_snd _ _ _⟩
    exact ⟨⟨σ'.lift ≫ pullback.fst _ _, by rw [σ'.fac_left_assoc, sq.lift_fst],
      by rw [Category.assoc, sq.w, σ'.fac_right_assoc, hb]⟩⟩
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms hp
  refine (anodyneExtensions_iff_isWeakHomotopyEquivalence _).2 ?_
  rw [← d.fac]
  infer_instance

end AtlasOfSpheres

end
