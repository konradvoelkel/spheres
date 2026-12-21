import AtlasOfSpheres.Theory.Realization.RealizationPi
import AtlasOfSpheres.Theory.Realization.SingularLoops
import TauCeti.Topology.Homotopy.MappingPath.Exact

/-!
# Suspension pairings on the mapping presheaves of a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A pairing `C × K → K'` of spaces, based in each variable, and a loop in `C` give a map
`π_{n+1} → π_{n+2}` on the mapping presheaves of a realization functor (`Realization.pairPi`): the
simplicial suspension along the loop. On the cube it is the product with the reversed loop in the
first coordinate (`firstProd`, `Realization.topPi_pairPi`), and it commutes with the passage from
`𝔾ₘ`-loops to loops (`Realization.gmLoopsIterMap_pairPi_loopIter`). `reverse_firstProd`: on the
reversed cube (`HomotopyGroup.reverse`) the same map is the product with the loop itself in the last
coordinate. This is why the realization maps read the simplicial classes on the reversed cube.

## Main definitions

* `EqSpace.Family`, `EqSpace.Pairing`: families and pairings of based maps compatible with the
  self-maps, and their loops.
* `Realization.pairPi`: the suspension map `π_{n+1} Map(T(-), K) ⟶ π_{n+2} Map(T(-), K')` of a
  pairing and a loop.

## Main results

* `reverse_firstProd`: on the reversed cube the product with a reversed loop in the first
  coordinate is the product with the loop in the last coordinate.
* `Realization.topPi_pairPi`: on the mapping spaces, `pairPi` is `firstProd`.
* `Realization.gmLoopsIterMap_pairPi_loopIter`: `pairPi` commutes with the passage from iterated
  `𝔾ₘ`-loops to iterated loops.

## Generality

`firstProd`, `firstProd_natural` and `reverse_firstProd` are statements about a continuous pairing
`ν : C × M → M'` of topological spaces that is based in each variable and a loop in `C`; no
realization functor and no sphere enters. The rest is for any realization functor over any base
scheme and any pairing or family of maps of pointed spaces with a based self-map.

## References

None read for this file: the computations on cubes are ours.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry TauCeti unitInterval
open scoped Topology.Homotopy


noncomputable section

namespace AtlasOfSpheres

/-! ### The product with a reversed loop, on homotopy groups -/

section RevProd

variable {C M M' : Type*} [TopologicalSpace C] [TopologicalSpace M] [TopologicalSpace M'] {c₀ : C}
  {m₀ : M} {m₀' : M'}

/-- The map `[γ] ↦ [(t₀, t₁, …) ↦ ν (κ t₀, γ (t₁, …))]` of homotopy groups. -/
def firstProd (ν : C(C × M, M')) (hl : ∀ m, ν (c₀, m) = m₀') (hr : ∀ c, ν (c, m₀) = m₀')
    (κ : C(Fin 1 → I, C)) (hκ : ∀ s ∈ Cube.boundary (Fin 1), κ s = c₀) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) M m₀ →* HomotopyGroup (Fin (n + 2)) M' m₀' :=
  (HomotopyGroup.congrMulEquiv (firstIndex n)).toMonoidHom.comp (extProdHom ν hl hr κ hκ)

variable {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L'] {l₀ : L} {l₀' : L'}

/-- `firstProd` is natural in the pairing. -/
lemma firstProd_natural (ν : C(C × M, M')) (hl : ∀ m, ν (c₀, m) = m₀')
    (hr : ∀ c, ν (c, m₀) = m₀') (ν' : C(C × L, L')) (hl' : ∀ m, ν' (c₀, m) = l₀')
    (hr' : ∀ c, ν' (c, l₀) = l₀') (κ : C(Fin 1 → I, C))
    (hκ : ∀ s ∈ Cube.boundary (Fin 1), κ s = c₀) (n : ℕ) (f : C(M, L)) (g : C(M', L'))
    (hf : f m₀ = l₀) (hg : g m₀' = l₀') (h : ∀ c m, g (ν (c, m)) = ν' (c, f m))
    (x : HomotopyGroup (Fin (n + 1)) M m₀) :
    HomotopyGroup.map g hg (firstProd ν hl hr κ hκ n x) =
      firstProd ν' hl' hr' κ hκ n (HomotopyGroup.map f hf x) := by
  induction x using Quotient.inductionOn with | h γ
  refine (congrArg (HomotopyGroup.map g hg) (HomotopyGroup.congrEquiv_mk _ _)).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.congrEquiv_mk _ _).symm
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ h _ _)

end RevProd

/-- **The reversal of the cube turns the product with a reversed loop in the first coordinate into
the product with the loop in the last coordinate.** For a pairing `ν : C × M → M'` that is based in
each variable and a loop `κ` in `C`: the class of `(t₀, t) ↦ ν (κ (1 - t₀), γ t)`, read on the
reversed cube, is the class of `(t, s) ↦ ν (κ s, γ' t)`, with `γ'` the loop `γ` on the reversed
cube. -/
theorem reverse_firstProd {C : TopCat.{u}} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {c₀ : C} {m₀ : M} {m₀' : M'} (ν : C(C × M, M')) (hl : ∀ m, ν (c₀, m) = m₀')
    (hr : ∀ c, ν (c, m₀) = m₀') (κ : C(I, C)) (h₀ : κ 0 = c₀) (h₁ : κ 1 = c₀)
    (κ' : C(Fin 1 → I, C)) (hκ' : ∀ s ∈ Cube.boundary (Fin 1), κ' s = c₀)
    (h : ∀ s, κ' s = κ (s 0)) (n : ℕ) (a : HomotopyGroup (Fin (n + 1)) M m₀) :
    HomotopyGroup.reverse (firstProd ν hl hr (PtSSet.revCube κ)
        (PtSSet.revCube_boundary κ h₀ h₁) n a) =
      HomotopyGroup.congrMulEquiv finSumFinEquiv
        (extProdHom ν hl hr κ' hκ' (HomotopyGroup.reverse a)) := by
  induction a using Quotient.inductionOn with | h γ
  refine (congrArg HomotopyGroup.reverse (HomotopyGroup.congrEquiv_mk _ _)).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.congrEquiv_mk _ _).symm
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t ↦ congrArg ν (Prod.ext ?_ ?_))
  · refine Eq.trans ?_ (h _).symm
    exact congrArg κ (unitInterval.symm_symm _)
  · exact congrArg γ (funext fun i ↦ congrArg (fun j ↦ unitInterval.symm (t j)) (Fin.rev_succ i))

/-- The comparison of homotopy groups is natural in based maps, for any name of the base point. -/
lemma toSSetPiEquiv_map {X Y : TopCat.{u}} (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) {n : ℕ}
    (a : SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm x)) :
    TopCat.toSSetPiEquivHomotopyGroup Y y n (SSet.KanComplex.π.map (TopCat.toSSet.map f)
        ((TopCat.toSSet_map_app_toSSetObj₀Equiv_symm f x).trans (by rw [h])) a) =
      HomotopyGroup.map f.hom h (TopCat.toSSetPiEquivHomotopyGroup X x n a) := by
  subst h
  exact TopCat.toSSetPiEquivHomotopyGroup_map f a

namespace EqSpace

/-- A family of based maps `K ⟶ K'` compatible with the self-maps, over a space `C`. -/
structure Family (C : TopCat.{u}) (K K' : EqSpace.{u}) where
  /-- The family. -/
  ν : C(C × K.X, K'.X)
  right (c : C) : ν (c, K.pt) = K'.pt
  act (c : C) (k : K.X) : ν (c, K.act k) = K'.act (ν (c, k))

namespace Family

variable {C : TopCat.{u}} {K K' : EqSpace.{u}} (P : Family C K K')

/-- The family on the loops. -/
def loops (ε : Bool) : Family C (K.loops ε) (K'.loops ε) where
  ν := ⟨fun q ↦ ⟨⟨fun t ↦ P.ν (q.1, q.2.val t), by fun_prop⟩,
      (congrArg (fun k ↦ P.ν (q.1, k)) q.2.property.1).trans (P.right _),
      (congrArg (fun k ↦ P.ν (q.1, k)) q.2.property.2).trans (P.right _)⟩, by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun q : (C × (K.loops ε).X) × I ↦ q.1.2.val q.2 :=
      ((continuous_subtypeVal.comp continuous_snd).comp continuous_fst).eval continuous_snd
    exact P.ν.continuous.comp ((continuous_fst.comp continuous_fst).prodMk h)⟩
  right c := Subtype.ext (ContinuousMap.ext fun _ ↦ P.right _)
  act c k := Subtype.ext (ContinuousMap.ext fun _ ↦ P.act _ _)

/-- The family on the `w`-fold loops. -/
def loopsIter (ε : Bool) : (w : ℕ) → {K K' : EqSpace.{u}} → Family C K K' →
    Family C ((EqSpace.loopsIter ε w) K) ((EqSpace.loopsIter ε w) K')
  | 0, _, _, P => P
  | w + 1, _, _, P => loopsIter ε w (P.loops ε)

/-- The family of maps of the fixed points. -/
def fix : C(C × {k : K.X // K.act k = k}, {k : K'.X // K'.act k = k}) :=
  ⟨fun q ↦ ⟨P.ν (q.1, q.2.val),
    (P.act _ _).symm.trans (congrArg (fun k ↦ P.ν (q.1, k)) q.2.property)⟩,
    by fun_prop⟩

end Family

/-- A pairing `C × K ⟶ K'` of a pointed space `C` with a pointed space with a self-map that is based
in each variable and compatible with the self-maps (trivial on `C`). -/
structure Pairing (C : TopCat.{u}) (c₀ : C) (K K' : EqSpace.{u}) extends Family C K K' where
  left (k : K.X) : ν (c₀, k) = K'.pt

namespace Pairing

variable {C : TopCat.{u}} {c₀ : C} {K K' : EqSpace.{u}} (P : Pairing C c₀ K K')

/-- The pairing on the loops. -/
def loops (ε : Bool) : Pairing C c₀ (K.loops ε) (K'.loops ε) where
  toFamily := P.toFamily.loops ε
  left _ := Subtype.ext (ContinuousMap.ext fun _ ↦ P.left _)

/-- The pairing on the `w`-fold loops. -/
def loopsIter (ε : Bool) : (w : ℕ) → {K K' : EqSpace.{u}} → Pairing C c₀ K K' →
    Pairing C c₀ ((EqSpace.loopsIter ε w) K) ((EqSpace.loopsIter ε w) K')
  | 0, _, _, P => P
  | w + 1, _, _, P => loopsIter ε w (P.loops ε)

/-- The underlying family of the `w`-fold loops of a pairing is the `w`-fold loops of its family. -/
lemma loopsIter_toFamily (ε : Bool) : ∀ (w : ℕ) {K K' : EqSpace.{u}} (P : Pairing C c₀ K K'),
    (P.loopsIter ε w).toFamily = P.toFamily.loopsIter ε w
  | 0, _, _, _ => rfl
  | w + 1, _, _, P => loopsIter_toFamily ε w (P.loops ε)

end Pairing

end EqSpace

namespace Realization

open MotSpaceFtOn PtSSet EqSpace

variable {S : Scheme.{u}} (R : Realization S Unit) {C : TopCat.{u}} {c₀ : C}

section Pairing

variable {K K' : EqSpace.{u}}

/-- The family of maps of the spaces of equivariant maps. -/
def mapsPair₁ (P : Family C K K') (U : SmFtSite S) : C(C × R.maps K U, R.maps K' U) where
  toFun q := ⟨⟨fun x ↦ P.ν (q.1, q.2.val x), by fun_prop⟩, fun h x ↦
    (congrArg (fun k ↦ P.ν (q.1, k)) (q.2.property h x)).trans (P.act _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun p : (C × R.maps K U) × (PUnit.{u + 1} × R.T.obj U) ↦ p.1.2.val p.2 :=
      ((continuous_subtypeVal.comp continuous_snd).comp continuous_fst).eval continuous_snd
    exact P.ν.continuous.comp ((continuous_fst.comp continuous_fst).prodMk h)

/-- The map of the spaces of equivariant maps sends the base point to the base point. -/
lemma mapsPair₁_right (P : Family C K K') (U : SmFtSite S) (c : C) :
    R.mapsPair₁ P U (c, R.mapsPt K U) = R.mapsPt K' U :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ P.right _)

variable (P : Pairing C c₀ K K')

/-- At the base point of `C` the pairing on the spaces of equivariant maps is the base point. -/
lemma mapsPair₁_left (U : SmFtSite S) (f : R.maps K U) :
    R.mapsPair₁ P.toFamily U (c₀, f) = R.mapsPt K' U :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ P.left _)

/-- The pairing of the constant pointed space `Sing C` with `Map(T(-), K)`. -/
def spacePair₁ : (Functor.const _).obj (sing C c₀) ⊗ R.space K ⟶ R.space K' where
  app V := singSmash (R.mapsPair₁ P.toFamily V.unop) (R.mapsPair₁_left P V.unop)
    (R.mapsPair₁_right P.toFamily V.unop)
  naturality V V' f := by
    apply PointedSSet.tensor_ext
    intro n x y
    rfl

variable (κ : C(I, C)) (h₀ : κ 0 = c₀) (h₁ : κ 1 = c₀)

/-- The map `Map(T(-), K) ⟶ Ω Map(T(-), K')` of a pairing and a loop. -/
def spaceAdj : R.space K ⟶ (MotSpaceFtOn.loops S).obj (R.space K') :=
  curryConst _ ((Functor.const _).map (circleTop κ h₀ h₁) ▷ _ ≫ R.spacePair₁ P)

/-- **The suspension map of a pairing** `π_{n+1} Map(T(-), K) ⟶ π_{n+2} Map(T(-), K')`. -/
def pairPi (n : ℕ) : piGrp (R.space K) n ⟶ piGrp (R.space K') (n + 1) :=
  piGrpMap (R.spaceAdj P κ h₀ h₁) n ≫ loopsPiMap (R.space K') n

/-- The homotopy groups of the mapping presheaf are those of the mapping space. -/
def topPi (K : EqSpace.{u}) (U : SmFtSite S) (n : ℕ) : (piGrp (R.space K) n).obj (op U) ≃
    HomotopyGroup (Fin (n + 1)) (R.maps K U) (R.mapsPt K U) :=
  TopCat.toSSetPiEquivHomotopyGroup (R.maps K U) (R.mapsPt K U) n

/-- The suspension map of a pairing, on cubes. -/
lemma topPi_pairPi (U : SmFtSite S) (n : ℕ) (a : (piGrp (R.space K) n).obj (op U)) :
    R.topPi K' U (n + 1) (((R.pairPi P κ h₀ h₁ n).app (op U)).hom a) =
      firstProd (R.mapsPair₁ P.toFamily U) (R.mapsPair₁_left P U)
        (R.mapsPair₁_right P.toFamily U) (revCube κ)
        (revCube_boundary κ h₀ h₁) n (R.topPi K U n a) :=
  loopPi_loopAdj (C := C) (Y := R.maps K U) (X := R.maps K' U) (R.mapsPair₁ P.toFamily U)
    (R.mapsPair₁_left P U) (R.mapsPair₁_right P.toFamily U) κ h₀ h₁ n a

end Pairing

/-! ### The pairing and the passage from `𝔾ₘ`-loops to loops -/

section LoopStep

variable {R}
variable {K K' : EqSpace.{u}}

/-- The base point of the homotopy fibre. -/
def fibrePt (K : EqSpace.{u}) (U : SmFtSite S) : fibreSpace (R := R) K U :=
  ⟨(R.mapsPt K _, ContinuousMap.const _ (R.mapsPt K U)), rfl, rfl⟩

/-- The projection of the homotopy fibre to the maps on `𝔾ₘ × U`. -/
def fibreProj (K : EqSpace.{u}) (U : SmFtSite S) :
    C(fibreSpace (R := R) K U, R.maps K ((SmFtSite.gmProd S).obj U)) :=
  MappingPathFiber.proj _ _

/-- The homotopy groups of the homotopy fibre inject into those of the maps on `𝔾ₘ × U`: the
restriction along the unit section is onto on homotopy groups, since `𝔾ₘ × U` projects to `U`. -/
lemma fibreProj_injective (K : EqSpace.{u}) (U : SmFtSite S) (n : ℕ) :
    Function.Injective (HomotopyGroup.map (N := Fin (n + 1)) (x := fibrePt (R := R) K U)
      (fibreProj K U) rfl) := by
  let r : R.maps K ((SmFtSite.gmProd S).obj U) ⟶ R.maps K U :=
    TopCat.ofHom (R.res _ _ ((SmFtSite.gmUnit S).app U))
  let s : C(R.maps K U, R.maps K ((SmFtSite.gmProd S).obj U)) :=
    R.res _ _ ((SmFtSite.gmProj S).app U)
  have hr (b : R.maps K U) : r (s b) = b := by
    refine Subtype.ext (ContinuousMap.ext fun x ↦ congrArg b.val (Prod.ext rfl ?_))
    refine (ConcreteCategory.congr_hom (R.T.map_comp _ _) x.2).symm.trans ?_
    exact (congrArg (fun g ↦ R.T.map g x.2) (SmFtSite.gmUnit_gmProj U)).trans
      (ConcreteCategory.congr_hom (R.T.map_id _) x.2)
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := Fin (n + 1))
    (x := fibrePt (R := R) K U) (fibreProj K U) rfl)).2 fun a ha ↦ ?_
  refine (TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const r (R.mapsPt K _) ?_
    (ha.trans HomotopyGroup.one_def)).trans HomotopyGroup.one_def.symm
  rintro ⟨γ⟩
  exact ⟨HomotopyGroup.map s rfl ⟦γ⟧,
    congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ ↦ hr _)⟩

variable (P : Pairing C c₀ K K')

/-- The pairing on the homotopy fibres. -/
def fibrePair (U : SmFtSite S) : C(C × fibreSpace (R := R) K U, fibreSpace (R := R) K' U) where
  toFun q := ⟨(R.mapsPair₁ P.toFamily _ (q.1, q.2.val.1),
      ⟨fun t ↦ R.mapsPair₁ P.toFamily U (q.1, q.2.val.2 t), by fun_prop⟩),
    (congrArg (fun f ↦ R.mapsPair₁ P.toFamily U (q.1, f)) q.2.property.1).trans rfl,
    (congrArg (fun f ↦ R.mapsPair₁ P.toFamily U (q.1, f)) q.2.property.2).trans
      (R.mapsPair₁_right P.toFamily U _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun q : (C × fibreSpace (R := R) K U) × I ↦ q.1.2.val.2 q.2 :=
      (((continuous_snd.comp continuous_subtypeVal).comp continuous_snd).comp
        continuous_fst).eval continuous_snd
    exact (R.mapsPair₁ P.toFamily U).continuous.comp ((continuous_fst.comp continuous_fst).prodMk h)

/-- At the base point of `C` the pairing on the homotopy fibres is the base point. -/
lemma fibrePair_left (U : SmFtSite S) (q : fibreSpace (R := R) K U) :
    fibrePair P U (c₀, q) = fibrePt K' U :=
  Subtype.ext (Prod.ext (R.mapsPair₁_left P _ _)
    (ContinuousMap.ext fun _ ↦ R.mapsPair₁_left P U _))

/-- The pairing on the homotopy fibres sends the base point to the base point. -/
lemma fibrePair_right (U : SmFtSite S) (c : C) :
    fibrePair P U (c, fibrePt (R := R) K U) = fibrePt K' U :=
  Subtype.ext (Prod.ext (R.mapsPair₁_right P.toFamily _ _)
    (ContinuousMap.ext fun _ ↦ R.mapsPair₁_right P.toFamily U _))

variable {ε : Bool} (l : R.GmLoop ε)

/-- The loop of a point of the homotopy fibre is compatible with the pairing. -/
lemma fibreLoop_fibrePair (U : SmFtSite S) (c : C) (q : fibreSpace (R := R) K U) :
    fibreLoop l K' U (fibrePair P U (c, q)) =
      R.mapsPair₁ (P.loops ε).toFamily U (c, fibreLoop l K U q) := by
  refine Subtype.ext (ContinuousMap.ext fun x ↦ Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
  change loopVal l K' U _ _ x t = P.ν (c, loopVal l K U _ _ x t)
  unfold loopVal
  split_ifs <;> rfl

/-! ### The comparison on homotopy groups -/

/-- The simplex of the base point of the simplicial homotopy fibre is the base point of the homotopy
fibre. -/
lemma fibreTop_point (K : EqSpace.{u}) (U : SmFtSite S) :
    (fibreTop (R := R) K (op U)).app _ (((gmHomotopyFiber (R.space K)).obj (op U)).point _) =
      TopCat.toSSetObj₀Equiv.symm (fibrePt K U) := by
  apply ((fibreSpace (R := R) K U).toSSetObjEquiv _).injective
  ext w
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_))
  · exact fibreMap_point K (op U) _ w
  · exact fibrePath_point K (op U) _ w t

/-- The homotopy groups of the simplicial homotopy fibre go to those of the homotopy fibre. -/
def fibrePi (K : EqSpace.{u}) (U : SmFtSite S) (n : ℕ)
    (a : (piGrp (gmHomotopyFiber (R.space K)) n).obj (op U)) :
    HomotopyGroup (Fin (n + 1)) (fibreSpace (R := R) K U) (fibrePt K U) :=
  TopCat.toSSetPiEquivHomotopyGroup _ _ n
    (SSet.KanComplex.π.map (fibreTop K (op U)) (fibreTop_point K U) a)

/-- The homotopy groups of the simplicial homotopy fibre, projected to the maps on `𝔾ₘ × U`, are
those of the projection of the homotopy fibre. -/
lemma map_fibreProj_fibrePi (K : EqSpace.{u}) (U : SmFtSite S) (n : ℕ)
    (a : (piGrp (gmHomotopyFiber (R.space K)) n).obj (op U)) :
    HomotopyGroup.map (fibreProj K U) rfl (fibrePi K U n a) =
      R.topPi K _ n (((gmFiberPiMap (R.space K) n).app (op U)).hom a).val := by
  refine (TopCat.toSSetPiEquivHomotopyGroup_map (TopCat.ofHom (fibreProj K U)) _).symm.trans ?_
  refine congrArg (TopCat.toSSetPiEquivHomotopyGroup (R.maps K _) (R.mapsPt K _) n) ?_
  exact SSet.KanComplex.π.map_map _ _ _ _ a

/-- The homotopy groups of the simplicial homotopy fibre, mapped to the loops, are those of the loop
map of the homotopy fibre. -/
lemma map_fibreLoop_fibrePi (K : EqSpace.{u}) (U : SmFtSite S) (n : ℕ)
    (h : fibreLoop l K U (fibrePt K U) = R.mapsPt (K.loops ε) U)
    (a : (piGrp (gmHomotopyFiber (R.space K)) n).obj (op U)) :
    HomotopyGroup.map (fibreLoop l K U) h (fibrePi K U n a) =
      R.topPi (K.loops ε) U n (((piGrpMap (fibreToLoops l K) n).app (op U)).hom a) := by
  refine (toSSetPiEquiv_map (TopCat.ofHom (fibreLoop l K U)) h _).symm.trans ?_
  refine congrArg (TopCat.toSSetPiEquivHomotopyGroup (R.maps (K.loops ε) U) _ n) ?_
  exact SSet.KanComplex.π.map_map _ _ _ _ a

/-- The loop map of the homotopy fibre is based. -/
lemma fibreLoop_fibrePt (K : EqSpace.{u}) (U : SmFtSite S) :
    fibreLoop l K U (fibrePt K U) = R.mapsPt (K.loops ε) U :=
  Subtype.ext (ContinuousMap.ext fun x ↦ Subtype.ext (ContinuousMap.ext fun t ↦
    loopVal_const l K U _ _ (fun _ ↦ rfl) rfl x t))

variable (κ : C(I, C)) (h₀ : κ 0 = c₀) (h₁ : κ 1 = c₀)

/-- **The suspension of a pairing commutes with the passage from `𝔾ₘ`-loops to loops.** -/
theorem gmLoopsMap_pairPi_loopStep (n : ℕ) :
    gmLoopsMap (R.pairPi P κ h₀ h₁ n) ≫ loopStep l K' (n + 1) =
      loopStep l K n ≫ R.pairPi (P.loops ε) κ h₀ h₁ n := by
  have hq : Epi (gmFiberPiMap (R.space K) n) := inferInstance
  refine hq.left_cancellation _ _ ?_
  have e₁ (K : EqSpace.{u}) (n : ℕ) : gmFiberPiMap (R.space K) n ≫ loopStep l K n =
      piGrpMap (fibreToLoops l K) n := IsIso.hom_inv_id_assoc _ _
  refine Eq.trans ?_ ((congrArg (· ≫ R.pairPi (P.loops ε) κ h₀ h₁ n) (e₁ K n)).symm.trans
    (Category.assoc _ _ _))
  ext V a
  let U := V.unop
  -- the class of the homotopy fibre of `K'`
  obtain ⟨b, hb⟩ := (gmFiberPiMap_app_bijective (R.space K') V (n + 1)).2
    (((gmLoopsMap (R.pairPi P κ h₀ h₁ n)).app V).hom
      (((gmFiberPiMap (R.space K) n).app V).hom a))
  have e₂ : ((loopStep l K' (n + 1)).app V).hom (((gmLoopsMap (R.pairPi P κ h₀ h₁ n)).app V).hom
      (((gmFiberPiMap (R.space K) n).app V).hom a)) =
      ((piGrpMap (fibreToLoops l K') (n + 1)).app V).hom b :=
    (congrArg ((loopStep l K' (n + 1)).app V).hom hb).symm.trans
      (congrArg (fun t ↦ (t.app V).hom b) (e₁ K' (n + 1)))
  refine e₂.trans ?_
  have key : fibrePi K' U (n + 1) b = firstProd (fibrePair P U) (fibrePair_left P U)
      (fibrePair_right P U) (revCube κ) (revCube_boundary κ h₀ h₁) n (fibrePi K U n a) := by
    apply fibreProj_injective K' U (n + 1)
    refine (map_fibreProj_fibrePi K' U (n + 1) b).trans ?_
    refine (congrArg (fun t ↦ R.topPi K' _ (n + 1) t.val) hb).trans ?_
    refine (R.topPi_pairPi P κ h₀ h₁ _ n _).trans ?_
    refine Eq.trans ?_ (firstProd_natural (fibrePair P U) _ _ (R.mapsPair₁ P.toFamily _)
      (R.mapsPair₁_left P _) (R.mapsPair₁_right P.toFamily _) _ _ n
      (fibreProj K U) (fibreProj K' U) rfl rfl
      (fun _ _ ↦ rfl) _).symm
    exact congrArg _ (map_fibreProj_fibrePi K U n a).symm
  apply (R.topPi (K'.loops ε) U (n + 1)).injective
  refine (map_fibreLoop_fibrePi l K' U (n + 1) (fibreLoop_fibrePt l K' U) b).symm.trans ?_
  rw [key]
  refine (firstProd_natural (fibrePair P U) _ _ (R.mapsPair₁ (P.loops ε).toFamily U)
    (R.mapsPair₁_left (P.loops ε) U) (R.mapsPair₁_right (P.loops ε).toFamily U) _ _ n
      (fibreLoop l K U)
    (fibreLoop l K' U) (fibreLoop_fibrePt l K U) (fibreLoop_fibrePt l K' U)
    (fun c q ↦ fibreLoop_fibrePair P l U c q) _).trans ?_
  refine Eq.trans ?_ (R.topPi_pairPi (P.loops ε) κ h₀ h₁ U n _).symm
  exact congrArg _ (map_fibreLoop_fibrePi l K U n (fibreLoop_fibrePt l K U) a)

/-- **The suspension of a pairing on iterated loops.** -/
theorem gmLoopsIterMap_pairPi_loopIter (n : ℕ) : ∀ (w : ℕ) {K K' : EqSpace.{u}}
    (P : Pairing C c₀ K K'),
    gmLoopsIterMap w (R.pairPi P κ h₀ h₁ n) ≫ loopIter l (n + 1) w K' =
      loopIter l n w K ≫ R.pairPi (P.loopsIter ε w) κ h₀ h₁ n
  | 0, _, _, P => (Category.comp_id _).trans (Category.id_comp _).symm
  | w + 1, K, K', P => by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ loopIter l (n + 1) w (K'.loops ε))
      ((gmLoopsIterMap_comp w _ _).symm.trans ((congrArg (gmLoopsIterMap w)
        (gmLoopsMap_pairPi_loopStep P l κ h₀ h₁ n)).trans (gmLoopsIterMap_comp w _ _)))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (gmLoopsIterMap w (loopStep l K n) ≫ ·)
      (gmLoopsIterMap_pairPi_loopIter n w (P.loops ε))).trans ?_
    exact (Category.assoc _ _ _).symm

end LoopStep

end Realization

end AtlasOfSpheres

end
