/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Reversing the cube is an anti-automorphism of the homotopy groups

The homeomorphism `ρ : Iⁿ → Iⁿ`, `ρ (t₀, …, tₙ₋₁) = (1 - tₙ₋₁, …, 1 - t₀)`, flips every coordinate
of the cube and reverses their order. It maps the boundary to the boundary, so precomposition with
it is an involution of the generalized loops (`GenLoop.reverse`) and of the homotopy groups.

## Main definitions and results

* `GenLoop.reverse`: the generalized loop `γ ∘ ρ`.
* `GenLoop.reverse_transAt`: the reversal of a concatenation along the coordinate `n - 1 - i` is
  the concatenation, in the other order, of the reversals along the coordinate `i`.
* `HomotopyGroup.reverseMulEquiv`: **the reversal is an isomorphism
  `π_{n+1}(X, x)ᵐᵒᵖ ≃* π_{n+1}(X, x)`**, in every positive degree and for every space.
* `HomotopyGroup.reverseMulEquiv_map`: it is natural in based maps.

## Why it is here

TauCeti's comparison of the simplicial with the cubical homotopy groups of a space reverses
products. Any anti-automorphism of the group turns it into a homomorphism: inversion does
(`MulEquiv.inv'`), and so does the identity where the group is commutative. The reversal of the
cube is chosen for the suspension. On cubes the simplicial loop isomorphism is the product with
the reversed loop in the first coordinate; after the reversal it is the product with the loop in
the last coordinate, the convention of TauCeti's suspension homomorphism of the spheres. This is
proved in `AtlasOfSpheres/Theory/Realization` (`PtSSet.loopPi_loopAdj`, `reverse_firstProd`), not
in this file.

Where the group is commutative the reversal should be the multiplication by the degree
`(-1)^{n(n+1)/2}` of `ρ` on the sphere `Iⁿ/∂Iⁿ`; that is not proved and nothing uses it.

## Generality

Any topological space and any base point; `reverseMulEquiv` in every positive degree. The cube is
indexed by `Fin n` because `ρ` reverses the order of the coordinates. `reverse_mul` does not need
the order: the flip `t ↦ 1 - t` of all coordinates alone turns a product into the product in the
other order, for a cube over any index type, and the reversal of the order is TauCeti's reindexing
(`GenLoop.congr`, `HomotopyGroup.congrMulEquiv`) along `Fin.revPerm`, a homomorphism. The file
does not state the two steps apart.

## References

No source was read for this file; the statements are elementary and the proofs are ours.
-/

@[expose] public section

open scoped unitInterval Topology.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ}

namespace GenLoop

/-- The generalized loop `t ↦ γ (1 - tₙ₋₁, …, 1 - t₀)`: every coordinate of the cube flipped, and
their order reversed. -/
def reverse (γ : GenLoop (Fin n) X x) : GenLoop (Fin n) X x :=
  ⟨γ.1.comp ⟨fun t i ↦ unitInterval.symm (t i.rev), by fun_prop⟩, by
    rintro t ⟨i, hi⟩
    refine γ.2 _ ⟨i.rev, ?_⟩
    change unitInterval.symm (t i.rev.rev) = 0 ∨ unitInterval.symm (t i.rev.rev) = 1
    rw [Fin.rev_rev]
    rcases hi with hi | hi <;> rw [hi] <;> simp⟩

/-- The value of the reversed loop. -/
lemma reverse_apply (γ : GenLoop (Fin n) X x) (t : Fin n → I) :
    reverse γ t = γ fun i ↦ unitInterval.symm (t i.rev) := rfl

/-- Reversing the cube twice is the identity. -/
@[simp]
lemma reverse_reverse (γ : GenLoop (Fin n) X x) : reverse (reverse γ) = γ :=
  GenLoop.ext _ _ fun t ↦ congrArg γ (funext fun i ↦ by
    change unitInterval.symm (unitInterval.symm (t i.rev.rev)) = t i
    rw [Fin.rev_rev, unitInterval.symm_symm])

/-- The reversal of the cube is compatible with homotopies relative to the boundary. -/
lemma reverse_homotopic {γ γ' : GenLoop (Fin n) X x} (h : GenLoop.Homotopic γ γ') :
    GenLoop.Homotopic (reverse γ) (reverse γ') := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun p ↦ H (p.1, fun i ↦ unitInterval.symm (p.2 i.rev))
            continuous_toFun := by fun_prop
            map_zero_left := fun t ↦ H.map_zero_left _
            map_one_left := fun t ↦ H.map_one_left _
            prop' := ?_ }⟩
  rintro u t ⟨i, hi⟩
  refine H.prop' u _ ⟨i.rev, ?_⟩
  change unitInterval.symm (t i.rev.rev) = 0 ∨ unitInterval.symm (t i.rev.rev) = 1
  rw [Fin.rev_rev]
  rcases hi with hi | hi <;> rw [hi] <;> simp

/-- The reversal commutes with the map that a based map induces on generalized loops. -/
lemma reverse_map (f : C(X, Y)) (hf : f x = y) (γ : GenLoop (Fin n) X x) :
    reverse (GenLoop.map f hf γ) = GenLoop.map f hf (reverse γ) :=
  GenLoop.ext _ _ fun t ↦ by
    rw [reverse_apply, GenLoop.map_apply, GenLoop.map_apply, reverse_apply]

/-- Replacing the coordinate `i` of the reversed point by `b = 1 - a` is the reversal of the point
with its coordinate `n - 1 - i` replaced by `a`. -/
private lemma update_reverse (t : Fin n → I) (i : Fin n) (a b : I)
    (hab : b = unitInterval.symm a) :
    Function.update (fun j ↦ unitInterval.symm (t j.rev)) i.rev b =
      fun j ↦ unitInterval.symm (Function.update t i a j.rev) := by
  ext j
  by_cases hj : j = i.rev
  · subst hj
    simp [hab]
  · have hj' : j.rev ≠ i := fun h ↦ hj (by rw [← h, Fin.rev_rev])
    simp [Function.update_of_ne hj, Function.update_of_ne hj']

/-- **The reversal of a concatenation is the concatenation of the reversals in the other order**:
the first half of the coordinate `n - 1 - i` of the cube is the second half of the coordinate `i`
of the reversed cube. -/
theorem reverse_transAt (i : Fin n) (p q : GenLoop (Fin n) X x) :
    reverse (GenLoop.transAt i.rev p q) = GenLoop.transAt i (reverse q) (reverse p) := by
  have hb (r : GenLoop (Fin n) X x) (t : Fin n → I) (a : I) (ha : a = 0 ∨ a = 1) :
      r (Function.update t i.rev a) = x := r.2 _ ⟨i.rev, by simpa using ha⟩
  refine GenLoop.ext _ _ fun t ↦ ?_
  rw [reverse_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy, Fin.rev_rev, reverse_apply,
    unitInterval.coe_symm_eq]
  rcases lt_trichotomy (t i : ℝ) (1 / 2) with h | h | h
  · rw [ite_eq_right (by linarith), ite_eq_left h.le]
    refine congrArg q (update_reverse t i _ _ (Subtype.ext ?_))
    rw [unitInterval.coe_symm_eq, Set.coe_projIcc, Set.coe_projIcc]
    have := (t i).2.1
    rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [ite_eq_left (by linarith), ite_eq_left h.le, hb p, ← update_reverse t i _ _ rfl, hb q]
    · left
      apply Subtype.ext
      rw [unitInterval.coe_symm_eq, Set.coe_projIcc, h]
      norm_num
    · right
      rw [h]
      exact Set.projIcc_of_right_le zero_le_one (by norm_num)
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]
    refine congrArg p (update_reverse t i _ _ (Subtype.ext ?_))
    rw [unitInterval.coe_symm_eq, Set.coe_projIcc, Set.coe_projIcc]
    have := (t i).2.2
    rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

end GenLoop

namespace HomotopyGroup

/-- The reversal of the cube on homotopy classes. -/
def reverse (a : HomotopyGroup (Fin n) X x) : HomotopyGroup (Fin n) X x :=
  Quotient.map GenLoop.reverse (fun _ _ ↦ GenLoop.reverse_homotopic) a

/-- The reversal of the class of a generalized loop is the class of the reversed loop. -/
@[simp]
lemma reverse_mk (γ : GenLoop (Fin n) X x) :
    reverse (⟦γ⟧ : HomotopyGroup (Fin n) X x) = ⟦GenLoop.reverse γ⟧ := rfl

/-- Reversing the cube twice is the identity on homotopy classes. -/
@[simp]
lemma reverse_reverse (a : HomotopyGroup (Fin n) X x) : reverse (reverse a) = a := by
  induction a using Quotient.inductionOn with | h γ
  exact congrArg (Quotient.mk _) (GenLoop.reverse_reverse γ)

/-- **The reversal turns a product into the product in the other order**: the product concatenates
in one coordinate, and the reversal flips it. -/
theorem reverse_mul (a b : HomotopyGroup (Fin (n + 1)) X x) :
    reverse (a * b) = reverse b * reverse a := by
  induction a using Quotient.inductionOn with | h p
  induction b using Quotient.inductionOn with | h q
  have h₁ := HomotopyGroup.mul_spec (N := Fin (n + 1)) (i := (0 : Fin (n + 1)).rev) (p := p)
    (q := q)
  have h₂ := HomotopyGroup.mul_spec (N := Fin (n + 1)) (i := (0 : Fin (n + 1)))
    (p := GenLoop.reverse q) (q := GenLoop.reverse p)
  refine (congrArg reverse h₁).trans (Eq.trans ?_ h₂.symm)
  exact congrArg (Quotient.mk _) (GenLoop.reverse_transAt 0 q p)

variable (X x n) in
/-- **The reversal of the cube is an isomorphism from the opposite of a homotopy group to the
group**, in every positive degree. -/
def reverseMulEquiv :
    (HomotopyGroup (Fin (n + 1)) X x)ᵐᵒᵖ ≃* HomotopyGroup (Fin (n + 1)) X x where
  toFun a := reverse a.unop
  invFun a := MulOpposite.op (reverse a)
  left_inv a := congrArg MulOpposite.op (reverse_reverse a.unop)
  right_inv a := reverse_reverse a
  map_mul' a b := reverse_mul b.unop a.unop

/-- The isomorphism of the reversal is the reversal of the underlying class. -/
@[simp]
lemma reverseMulEquiv_apply (a : (HomotopyGroup (Fin (n + 1)) X x)ᵐᵒᵖ) :
    reverseMulEquiv X x n a = reverse a.unop := rfl

/-- The reversal is natural in based maps. -/
lemma reverse_map (f : C(X, Y)) (hf : f x = y) (a : HomotopyGroup (Fin n) X x) :
    reverse (HomotopyGroup.map f hf a) = HomotopyGroup.map f hf (reverse a) := by
  induction a using Quotient.inductionOn with | h γ
  rw [HomotopyGroup.map_mk, reverse_mk, reverse_mk, HomotopyGroup.map_mk, GenLoop.reverse_map]

/-- The isomorphism of the reversal is natural in based maps. -/
lemma reverseMulEquiv_map (f : C(X, Y)) (hf : f x = y)
    (a : (HomotopyGroup (Fin (n + 1)) X x)ᵐᵒᵖ) :
    reverseMulEquiv Y y n (MulOpposite.op (HomotopyGroup.map f hf a.unop)) =
      HomotopyGroup.map f hf (reverseMulEquiv X x n a) :=
  reverse_map f hf a.unop

end HomotopyGroup

end
