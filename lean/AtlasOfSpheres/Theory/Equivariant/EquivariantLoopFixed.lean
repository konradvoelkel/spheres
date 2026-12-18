import AtlasOfSpheres.Theory.Equivariant.EquivariantFixedBoundary
import AtlasOfSpheres.Theory.Equivariant.EquivariantConjMaps

/-!
# The fixed points of `Ω^σ W` and the boundary map over them

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a `C₂`-space `W` with a fixed base point let `Ω^σ W = Map_*(S^σ, W)` with the action by
conjugation (`ConjMaps`). Its fixed points are the based `C₂`-maps `S^σ → W`
(`conjFixedHomeomorph`, `conjSouthHomeomorph`), and their inclusion into `Ω^σ W`, read on the cube
map of `S^σ`, is the underlying map of `EquivariantHomotopy.lean`. So the boundary map of
`EquivariantFixedBoundary.lean` for `Y = Ω^σ W` is the underlying map of `Map_*(S^σ, W)^{C₂}`, up to
the two loop-space shifts and an inverse (`loopLoopEquiv_signBoundary`).

For `W = Ω^σ X` with a trivial action on `X`:

* the generator of `C₂` reverses the loops of `Ω^σ X`, so it acts on the homotopy groups by the
  inverse (`map_tauMap_signLoop`);
* `(Ω^σ X)^{C₂} = Map_*(S^σ, X)^{C₂}` is contractible (`EquivariantTrivialTarget.lean`), so
  `π_M(Ω Ω^σ X) → π_M(Map_*(S^σ, Ω^σ X)^{C₂})` is bijective (`bijective_signFiberMap_signLoop`);
* the underlying map composed with it is `x ↦ x · (τ x)⁻¹ = x²` (`underlying_signFiberMap`).

Hence the boundary map `π_{M+1}((Ω^σ Ω^σ X)^{C₂}) → π_M(Ω Ω^σ Ω^σ X)` is `a ↦ φ a · φ a` for a
bijection `φ` (`exists_signBoundary_eq_mul_self`): the attaching map of the free `3`-cell of
`S^{3σ}` has degree `2` on the quotient. With the exact sequence of `EquivariantFibration.lean`
this gives `π_M(Map_*(S^σ, Ω^σ Ω^σ X)^{C₂})` from the groups `π_{M+3}(X)` and `π_{M+2}(X)`:
the cokernel of the squares if `π_{M+2}(X) = 0` (`signFiberMap_loopLoop_of_subsingleton`), and
`π_{M+3}(X)` itself if that group is killed by `2` and `π_{M+2}(X)` has no `2`-torsion
(`bijective_signFiberMap_loopLoop`). In general there is an extension of the `2`-torsion of
`π_{M+2}(X)` by `π_{M+3}(X)` modulo squares, not formalized.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II.3 (obstruction theory for one free
  cell); the cell structure of `S^{3σ}/C₂`, the suspension of the real projective plane.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

section Fixed

variable {Z : Type} [TopologicalSpace Z] [MulAction C₂ Z] {z₀ : Z} [ContinuousConstSMul C₂ Z]
  {X' : Type u} [TopologicalSpace X'] [MulAction C₂ X'] {x₀' : X'} [ContinuousConstSMul C₂ X']
  (hz₀ : z₀ ∈ fixedPoints C₂ Z) (hx₀' : x₀' ∈ fixedPoints C₂ X')

theorem ConjMaps.const_mem_fixedPoints :
    ConjMaps.const hz₀ hx₀' ∈ fixedPoints C₂ (ConjMaps hz₀ hx₀') := fun u ↦
  ConjMaps.ext fun _ ↦ hx₀' u

/-- **The fixed points of the based maps are the based `C₂`-maps.** -/
def conjFixedHomeomorph :
    fixedPoints C₂ (ConjMaps hz₀ hx₀') ≃ₜ BasedEquivariantMaps C₂ Z z₀ X' x₀' where
  toFun f := ⟨f.1.map, f.1.map_base, fun g z ↦ by
    have h := congrArg (fun k : ConjMaps hz₀ hx₀' ↦ k.map (g • z)) (f.2 g)
    simp only [ConjMaps.smul_apply, inv_smul_smul] at h
    exact h.symm⟩
  invFun F := ⟨⟨F.1, F.2.1⟩, fun g ↦ ConjMaps.ext fun z ↦ by
    change g • F.1 (g⁻¹ • z) = F.1 z
    rw [← F.2.2, smul_inv_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtypeVal (p := fun f : C(Z, X') ↦ f z₀ = x₀')).comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk (p := fun f : C(Z, X') ↦ f z₀ = x₀') continuous_subtypeVal _) _

/-- **The based `C₂`-maps `S⁰ → Map_*(Z, X')` are the based `C₂`-maps `Z → X'`**: the value at the
south pole. -/
def conjSouthHomeomorph :
    SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') 0 ≃ₜ
      BasedEquivariantMaps C₂ Z z₀ X' x₀' :=
  (southHomeomorph (ConjMaps.const_mem_fixedPoints hz₀ hx₀')).trans (conjFixedHomeomorph hz₀ hx₀')

theorem conjSouthHomeomorph_apply
    (a : SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') 0) (z : Z) :
    (conjSouthHomeomorph hz₀ hx₀' a).1 z = (a.1 (southPole 0 0)).map z := rfl

theorem conjSouthHomeomorph_const :
    conjSouthHomeomorph hz₀ hx₀'
        (BasedEquivariantMaps.const (ConjMaps.const_mem_fixedPoints hz₀ hx₀')) =
      BasedEquivariantMaps.const hx₀' := rfl

end Fixed

section LoopBoundary

variable {W : Type u} [TopologicalSpace W] [MulAction C₂ W] [ContinuousConstSMul C₂ W] {w₀ : W}
  (hw₀ : w₀ ∈ fixedPoints C₂ W) {N : Type*}

local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)

omit [ContinuousConstSMul C₂ W] in
theorem signLoopHomeomorph_const :
    signLoopHomeomorph hw₀ (ConjMaps.const hpt hw₀) = GenLoop.const := rfl

/-- `Option N ≃ N ⊕ Fin 1`, the new coordinate last. -/
def optionSumFin : Option N ≃ N ⊕ Fin (0 + 1) where
  toFun o := o.elim (Sum.inr 0) Sum.inl
  invFun := Sum.elim some fun _ ↦ none
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro (n | j)
    · rfl
    · obtain rfl : j = 0 := Fin.ext (by omega)
      rfl

/-- The loop-space shift `π_M(Ω^σ W) ≃ π_{M ⊕ 1}(W)`, along the cube map of `S^σ`. -/
def signLoopEquiv {M : Type*} :
    HomotopyGroup M (ConjMaps hpt hw₀) (ConjMaps.const hpt hw₀) ≃ HomotopyGroup (M ⊕ Fin 1) W w₀ :=
  (HomotopyGroup.homeomorphEquivOfEq (signLoopHomeomorph hw₀)
    (signLoopHomeomorph_const hw₀)).trans HomotopyGroup.loopSpaceEquiv

/-- The loop-space shift `π_M(Ω^σ W) ≃* π_{M ⊕ 1}(W)` as an isomorphism of groups. -/
def signLoopMulEquiv {M : Type*} [DecidableEq M] [Nonempty M] :
    HomotopyGroup M (ConjMaps hpt hw₀) (ConjMaps.const hpt hw₀) ≃*
      HomotopyGroup (M ⊕ Fin 1) W w₀ :=
  (HomotopyGroup.homeomorphMulEquivOfEq (signLoopHomeomorph hw₀)
    (signLoopHomeomorph_const hw₀)).trans HomotopyGroup.loopSpaceMulEquiv

omit [ContinuousConstSMul C₂ W] in
theorem signLoopMulEquiv_apply {M : Type*} [DecidableEq M] [Nonempty M]
    (a : HomotopyGroup M (ConjMaps hpt hw₀) (ConjMaps.const hpt hw₀)) :
    signLoopMulEquiv hw₀ a = signLoopEquiv hw₀ a := by
  induction a using Quotient.inductionOn with | h ζ => ?_
  exact HomotopyGroup.loopSpaceMulEquiv_mk _

/-- The two loop-space shifts `π_N(Ω(Ω^σ W)) ≃ π_{(N ⊕ 1) ⊕ 1}(W)`. -/
def loopLoopEquiv :
    HomotopyGroup N (Ω^ (Fin (0 + 1)) (ConjMaps hpt hw₀) (ConjMaps.const hpt hw₀)) GenLoop.const ≃
      HomotopyGroup ((N ⊕ Fin (0 + 1)) ⊕ Fin 1) W w₀ :=
  HomotopyGroup.loopSpaceEquiv.trans (signLoopEquiv hw₀)

/-- The two loop-space shifts as an isomorphism of groups. -/
def loopLoopMulEquiv [DecidableEq N] [Nonempty N] :
    HomotopyGroup N (Ω^ (Fin (0 + 1)) (ConjMaps hpt hw₀) (ConjMaps.const hpt hw₀)) GenLoop.const ≃*
      HomotopyGroup ((N ⊕ Fin (0 + 1)) ⊕ Fin 1) W w₀ :=
  HomotopyGroup.loopSpaceMulEquiv.trans (signLoopMulEquiv hw₀)

omit [ContinuousConstSMul C₂ W] in
theorem loopLoopMulEquiv_apply [DecidableEq N] [Nonempty N]
    (a : HomotopyGroup N (Ω^ (Fin (0 + 1)) (ConjMaps hpt hw₀) (ConjMaps.const hpt hw₀))
      GenLoop.const) :
    loopLoopMulEquiv hw₀ a = loopLoopEquiv hw₀ a := by
  induction a using Quotient.inductionOn with | h ζ => ?_
  change signLoopMulEquiv hw₀ (HomotopyGroup.loopSpaceMulEquiv ⟦ζ⟧) = _
  rw [signLoopMulEquiv_apply, HomotopyGroup.loopSpaceMulEquiv_mk]
  rfl

theorem loopLoopEquiv_signBoundary [Finite N] [DecidableEq N]
    (α : Ω^ (Option N) (SignMaps (ConjMaps hpt hw₀) (ConjMaps.const hpt hw₀) 0)
      (BasedEquivariantMaps.const (ConjMaps.const_mem_fixedPoints hpt hw₀))) :
    loopLoopEquiv hw₀ (signBoundary (ConjMaps.const_mem_fixedPoints hpt hw₀) 0 ⟦α⟧) =
      (HomotopyGroup.congrEquiv (Equiv.sumCongr optionSumFin (Equiv.refl (Fin 1)))
        (underlying (repCube 1) (repCube_boundary 1)
          (⟦GenLoop.map (conjSouthHomeomorph hpt hw₀).toContinuousMap
            (conjSouthHomeomorph_const hpt hw₀) α⟧ :
            EquivariantHomotopyGroup C₂ (RepSphere 0 1) (pt 0 1) W w₀ (Option N) hw₀)))⁻¹ := by
  obtain ⟨δ, hδ, hb⟩ := signBoundary_zero_mk (ConjMaps.const_mem_fixedPoints hpt hw₀) α
  rw [hb, underlying_mk, HomotopyGroup.congrEquiv_mk,
    HomotopyGroup.inv_spec (i := Sum.inl (Sum.inr 0))]
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  change (δ (fun n ↦ w (Sum.inl (Sum.inl n))) (fun j ↦ w (Sum.inl (Sum.inr j)))).map
    (repCube 1 fun j ↦ w (Sum.inr j)) = _
  rw [hδ]
  simp only [GenLoop.symmAt, GenLoop.coe_copy, GenLoop.congr_apply, underlyingLoop_apply]
  have hu : (fun i : Option N ↦
      if (optionSumFin.sumCongr (Equiv.refl (Fin 1))) (Sum.inl i) = Sum.inl (Sum.inr 0) then
        σ (w (Sum.inl (Sum.inr 0)))
      else w ((optionSumFin.sumCongr (Equiv.refl (Fin 1))) (Sum.inl i))) =
      optPt (σ (w (Sum.inl (Sum.inr 0)))) fun n ↦ w (Sum.inl (Sum.inl n)) := by
    funext i
    cases i with
    | none => simp [optionSumFin, optPt, piOptionEquivProdHomeomorph_symm_apply_none]
    | some n => simp [optionSumFin, optPt, piOptionEquivProdHomeomorph_symm_apply_some]
  have hv : (fun j : Fin 1 ↦
      if (optionSumFin.sumCongr (Equiv.refl (Fin 1))) (Sum.inr j) =
          (Sum.inl (Sum.inr 0) : (N ⊕ Fin (0 + 1)) ⊕ Fin 1) then
        σ (w (Sum.inl (Sum.inr 0)))
      else w ((optionSumFin.sumCongr (Equiv.refl (Fin 1))) (Sum.inr j))) =
      fun j ↦ w (Sum.inr j) := by
    funext j
    simp
  rw [hu, hv]
  rfl

end LoopBoundary

/-! ## A trivial action on the target -/

section Trivial

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (htriv : ∀ (g : C₂) (z : X), g • z = z) {M : Type*}

local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)

include htriv in
/-- **On `Ω^σ X`, for a trivial action on `X`, the generator of `C₂` reverses the loops**: it acts
on the homotopy groups by the inverse. -/
theorem map_tauMap_signLoop [DecidableEq M] [Nonempty M]
    (z : HomotopyGroup M (ConjMaps hpt hx₀) (ConjMaps.const hpt hx₀)) :
    HomotopyGroup.map (tauMap (ConjMaps hpt hx₀)) (ConjMaps.const_mem_fixedPoints hpt hx₀ (-1)) z =
      z⁻¹ := by
  apply (signLoopMulEquiv hx₀).injective
  rw [map_inv]
  induction z using Quotient.inductionOn with | h ζ => ?_
  refine (signLoopMulEquiv_apply hx₀ _).trans ?_
  refine Eq.trans ?_ (congrArg (·⁻¹) (signLoopMulEquiv_apply hx₀ ⟦ζ⟧).symm)
  change (⟦_⟧ : HomotopyGroup (M ⊕ Fin 1) X x₀) =
    @Inv.inv (HomotopyGroup (M ⊕ Fin 1) X x₀) _ ⟦_⟧
  rw [HomotopyGroup.inv_spec (i := Sum.inr 0)]
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  change ((-1 : C₂) • ζ fun m ↦ w (Sum.inl m)).map (repCube 1 fun j ↦ w (Sum.inr j)) = _
  rw [ConjMaps.smul_apply, htriv]
  simp only [GenLoop.symmAt, GenLoop.coe_copy]
  change _ = (ζ fun m ↦ w (Sum.inl m)).map (repCube 1 fun j ↦
    if (Sum.inr j : M ⊕ Fin 1) = Sum.inr 0 then σ (w (Sum.inr 0)) else w (Sum.inr j))
  have hv : (fun j : Fin 1 ↦ if (Sum.inr j : M ⊕ Fin 1) = Sum.inr 0 then σ (w (Sum.inr 0))
      else w (Sum.inr j)) = fun j ↦ σ (w (Sum.inr j)) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp
  rw [hv, repCube_symm 1 fun j ↦ w (Sum.inr j), Int.units_inv_eq_self]

include htriv in
/-- **For a trivial action on `X`, `π_M(Ω(Ω^σ X)) → π_M(Map_*(S^σ, Ω^σ X)^{C₂})` is bijective**:
the fixed points of `Ω^σ X` are the based `C₂`-maps `S^σ → X`, a contractible space. -/
theorem bijective_signFiberMap_signLoop [Finite M] [DecidableEq M] [Nonempty M] :
    Function.Bijective
      (signFiberMapHom (N := M) (ConjMaps.const_mem_fixedPoints hpt hx₀) 0) := by
  have h1 := contractibleSpace_signMaps_one (X := X) (x₀ := x₀) htriv
  have h2 : ContractibleSpace (SignMaps (ConjMaps hpt hx₀) (ConjMaps.const hpt hx₀) 0) :=
    (conjSouthHomeomorph hpt hx₀).contractibleSpace
  exact bijective_signFiberMap_of_subsingleton _ 0


local notation "W" => ConjMaps hpt hx₀
local notation "hW" => ConjMaps.const_mem_fixedPoints hpt hx₀
local notation "L" => ConjMaps hpt (ConjMaps.const_mem_fixedPoints hpt hx₀)
local notation "cL" => ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints hpt hx₀)
local notation "hL" => ConjMaps.const_mem_fixedPoints hpt (ConjMaps.const_mem_fixedPoints hpt hx₀)

include htriv in
/-- **The boundary map over the fixed points of `Ω^σ Ω^σ X` is a square.** For a trivial action on
`X`, the boundary map `π_{M+1}((Ω^σ Ω^σ X)^{C₂}) → π_M(Ω Ω^σ Ω^σ X)` is `a ↦ φ a · φ a` for a
bijection `φ`: the fixed points are the based `C₂`-maps `S^σ → Ω^σ X`, their homotopy groups are
those of `Ω Ω^σ X`, the inclusion into `Ω^σ Ω^σ X` is the underlying map `x ↦ x · (τ x)⁻¹`, and `τ`
reverses loops. -/
theorem exists_signBoundary_eq_mul_self [Finite M] [DecidableEq M] [Nonempty M] :
    ∃ φ : HomotopyGroup (Option M) (SignMaps L cL 0) (BasedEquivariantMaps.const hL) ≃
        HomotopyGroup M (Ω^ (Fin (0 + 1)) L cL) GenLoop.const,
      ∀ a, signBoundary hL 0 a = φ a * φ a := by
  let lf : HomotopyGroup (Option M) (SignMaps L cL 0) (BasedEquivariantMaps.const hL) ≃
      HomotopyGroup (Option M) (SignMaps W (ConjMaps.const hpt hx₀) 1)
        (BasedEquivariantMaps.const hW) :=
    HomotopyGroup.homeomorphEquivOfEq (conjSouthHomeomorph hpt hW) (conjSouthHomeomorph_const hpt hW)
  let iW := Equiv.ofBijective _ (bijective_signFiberMap_signLoop hx₀ htriv (M := Option M))
  let Γ : HomotopyGroup (Option M) (Ω^ (Fin (0 + 1)) W (ConjMaps.const hpt hx₀)) GenLoop.const ≃*
      HomotopyGroup (Option M ⊕ Fin (0 + 1)) W (ConjMaps.const hpt hx₀) :=
    HomotopyGroup.loopSpaceMulEquiv
  let ce : HomotopyGroup (Option M ⊕ Fin (0 + 1)) W (ConjMaps.const hpt hx₀) ≃*
      HomotopyGroup ((M ⊕ Fin (0 + 1)) ⊕ Fin 1) W (ConjMaps.const hpt hx₀) :=
    HomotopyGroup.congrMulEquiv (Equiv.sumCongr optionSumFin (Equiv.refl (Fin 1)))
  let Θ := loopLoopMulEquiv (N := M) hW
  refine ⟨(lf.trans iW.symm).trans (((Γ.trans ce).toEquiv.trans (Equiv.inv _)).trans
    Θ.symm.toEquiv), fun a ↦ ?_⟩
  induction a using Quotient.inductionOn with | h α => ?_
  have key := loopLoopEquiv_signBoundary hW α
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (iW.symm (lf ⟦α⟧))
  have hx : signFiberMap hW 0 ⟦γ⟧ = lf ⟦α⟧ := by
    rw [hγ]; exact iW.apply_symm_apply _
  have hu := underlying_signFiberMap hW γ
  rw [hx, map_tauMap_signLoop hx₀ htriv, inv_inv] at hu
  have hφ : ((lf.trans iW.symm).trans (((Γ.trans ce).toEquiv.trans (Equiv.inv _)).trans
      Θ.symm.toEquiv)) ⟦α⟧ = Θ.symm ((ce (Γ ⟦γ⟧))⁻¹) := by
    change Θ.symm ((ce (Γ (iW.symm (lf ⟦α⟧))))⁻¹) = _
    rw [← hγ]
  rw [hφ]
  apply Θ.injective
  rw [map_mul, MulEquiv.apply_symm_apply, ← mul_inv_rev, ← map_mul]
  refine (loopLoopMulEquiv_apply hW _).trans (key.trans ?_)
  congr 1
  refine Eq.trans ?_ (HomotopyGroup.congrMulEquiv_apply _ _).symm
  refine congrArg _ (hu.trans ?_)
  rw [HomotopyGroup.loopSpaceMulEquiv_mk]
  rfl

/-- The three loop-space shifts `π_M(Ω Ω^σ Ω^σ X) ≃* π_{((M ⊕ 1) ⊕ 1) ⊕ 1}(X)`. -/
def loopLoopLoopMulEquiv [DecidableEq M] [Nonempty M] :
    HomotopyGroup M (Ω^ (Fin (0 + 1)) L cL) GenLoop.const ≃*
      HomotopyGroup (((M ⊕ Fin (0 + 1)) ⊕ Fin 1) ⊕ Fin 1) X x₀ :=
  (loopLoopMulEquiv hW).trans (signLoopMulEquiv hx₀)

include htriv in
/-- For a trivial action on `X`, `π_M((Ω^σ Ω^σ X)^{C₂}) ≃ π_{(M ⊕ 1) ⊕ 1}(X)`. -/
theorem nonempty_equiv_signMaps_loopLoop [Finite M] [DecidableEq M] [Nonempty M] :
    Nonempty (HomotopyGroup M (SignMaps L cL 0) (BasedEquivariantMaps.const hL) ≃
      HomotopyGroup ((M ⊕ Fin (0 + 1)) ⊕ Fin 1) X x₀) :=
  ⟨(HomotopyGroup.homeomorphEquivOfEq (conjSouthHomeomorph hpt hW)
      (conjSouthHomeomorph_const hpt hW)).trans
    ((Equiv.ofBijective _ (bijective_signFiberMap_signLoop hx₀ htriv (M := M))).symm.trans
      (HomotopyGroup.loopSpaceEquiv.trans (signLoopEquiv hx₀)))⟩

include htriv in
/-- **`π_M(Map_*(S^σ, Ω^σ Ω^σ X)^{C₂})` if `π_{M+2}(X) = 0`**: the map from `π_M(Ω Ω^σ Ω^σ X)`,
that is from `π_{M+3}(X)`, is onto and its kernel are the squares. -/
theorem signFiberMap_loopLoop_of_subsingleton [Finite M] [DecidableEq M] [Nonempty M]
    [Subsingleton (HomotopyGroup ((M ⊕ Fin (0 + 1)) ⊕ Fin 1) X x₀)] :
    Function.Surjective (signFiberMapHom (N := M) hL 0) ∧
      ∀ g, signFiberMapHom (N := M) hL 0 g = 1 ↔ ∃ h, g = h * h := by
  obtain ⟨e⟩ := nonempty_equiv_signMaps_loopLoop hx₀ htriv (M := M)
  have hs : Subsingleton (HomotopyGroup M (SignMaps L cL 0) (BasedEquivariantMaps.const hL)) :=
    e.subsingleton
  obtain ⟨φ, hφ⟩ := exists_signBoundary_eq_mul_self hx₀ htriv (M := M)
  refine ⟨fun y ↦ (mem_range_signFiberMap_iff hL 0 (a := y)).2 (Subsingleton.elim
    (α := HomotopyGroup M (SignMaps L cL 0) (BasedEquivariantMaps.const hL)) _ _), fun g ↦ ?_⟩
  rw [coe_signFiberMapHom, HomotopyGroup.one_def, ← mem_range_signBoundary_iff hL 0]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨φ a, hφ a⟩
  · rintro ⟨h, rfl⟩
    exact ⟨φ.symm h, by rw [hφ, φ.apply_symm_apply]⟩

include htriv in
/-- **`π_{M+1}(Map_*(S^σ, Ω^σ Ω^σ X)^{C₂})` if `π_{M+4}(X)` is killed by `2` and `π_{M+3}(X)` has
no `2`-torsion**: the map from `π_{M+1}(Ω Ω^σ Ω^σ X)`, that is from `π_{M+4}(X)`, is bijective. -/
theorem bijective_signFiberMap_loopLoop {M' : Type*} [Finite M'] [DecidableEq M'] [Nonempty M']
    (h2 : ∀ g : HomotopyGroup (Option M') (Ω^ (Fin (0 + 1)) L cL) GenLoop.const, g * g = 1)
    (hinj : ∀ g : HomotopyGroup M' (Ω^ (Fin (0 + 1)) L cL) GenLoop.const, g * g = 1 → g = 1) :
    Function.Bijective (signFiberMapHom (N := Option M') hL 0) := by
  obtain ⟨φ, hφ⟩ := exists_signBoundary_eq_mul_self hx₀ htriv (M := Option M')
  obtain ⟨ψ, hψ⟩ := exists_signBoundary_eq_mul_self hx₀ htriv (M := M')
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg ↦ ?_, fun y ↦ ?_⟩
  · rw [coe_signFiberMapHom, HomotopyGroup.one_def, ← mem_range_signBoundary_iff hL 0] at hg
    obtain ⟨a, rfl⟩ := hg
    rw [hφ, h2]
  · refine (mem_range_signFiberMap_iff hL 0 (a := y)).2 ?_
    have ha := (mem_range_restrictEquator_iff hL 0 (N := M')
      (a := HomotopyGroup.map (restrictEquator 0) rfl y)).1 ⟨y, rfl⟩
    have h1 : ψ ⟦GenLoop.const⟧ = 1 :=
      hinj _ ((hψ _).symm.trans ((signBoundary_const hL 0).trans HomotopyGroup.one_def.symm))
    have h3 : ψ (HomotopyGroup.map (restrictEquator 0) rfl y) = 1 :=
      hinj _ ((hψ _).symm.trans (ha.trans HomotopyGroup.one_def.symm))
    exact ψ.injective (h3.trans h1.symm)

end Trivial

end AtlasOfSpheres
