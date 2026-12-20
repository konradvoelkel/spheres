import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The homotopy groups of an H-space are commutative

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

For an H-space `X` (mathlib's `HSpace`: a product with a unit `e` up to homotopy relative to `e`)
the pointwise product of two generalized loops at `e` is a generalized loop at `e` (`genLoopMul`).
It respects homotopy relative to the boundary, the constant loop is a unit for it up to such a
homotopy, and it distributes over the concatenation of loops in a coordinate, as an equality of maps
(`genLoopMul_transAt`). By the Eckmann–Hilton argument `π_n(X, e)` is commutative for every `n ≥ 1`,
the fundamental group included (`homotopyGroupCommGroupOfHSpace`).

A topological group is an H-space with unit `1`, so `π_n(G, 1)` is commutative
(`homotopyGroupCommGroup`, an instance of low priority; for `n ≥ 2` mathlib's instance for every
space is found first, and the two agree, both being the given group with a proof of commutativity).

The atlas needs this for the values of `π₁` of a group at a prime, which are tensor products.

## Main definitions

* `genLoopMul`: the pointwise product of two generalized loops at the unit of an H-space;
* `homotopyGroupPointwiseMul`: the induced product on `π_n(X, e)`;
* `homotopyGroupCommGroupOfHSpace`, `homotopyGroupCommGroup`: the commutative group structures.

## Main results

* `genLoopMul_homotopic`, `const_genLoopMul_homotopic`, `genLoopMul_const_homotopic`: the product
  respects homotopy and has the constant loop as unit up to homotopy;
* `genLoopMul_transAt`: the interchange law with the concatenation of loops;
* `isUnital_homotopyGroupPointwiseMul`: the unit law on `π_n(X, e)`.

## Generality

Everything is stated for an arbitrary H-space `X` and any index type `N` of the cube (nonempty and
with decidable equality for the final step), so it covers `π₁` and all higher `πₙ` at once; the
atlas uses the case of a topological group (`G₂`, `F₄`, `E₆`, `E₇`, `E₈`, `SU(n)`, `SO(n)`,
`Sp(n)`). Any H-space of mathlib (for example a loop space) is another instance.

## References

* B. Eckmann, P. Hilton, *Group-like structures in general categories I*, Math. Ann. 145 (1962):
  not read; the argument is mathlib's `EckmannHilton.commGroup`.
-/

open scoped Topology Topology.Homotopy unitInterval

namespace AtlasOfSpheres

variable {X : Type*} [TopologicalSpace X] [HSpace X] {N : Type*}

/-- The pointwise product of two generalized loops at the unit of an H-space. -/
def genLoopMul (f g : Ω^ N X HSpace.e) : Ω^ N X HSpace.e :=
  ⟨HSpace.hmul.comp (f.val.prodMk g.val), fun y hy => by
    change HSpace.hmul (f y, g y) = HSpace.e
    rw [GenLoop.boundary f y hy, GenLoop.boundary g y hy, HSpace.hmul_e_e]⟩

/-- The pointwise product of two generalized loops at `e` is the product of their values. -/
@[simp]
theorem genLoopMul_apply (f g : Ω^ N X HSpace.e) (t : I^N) :
    genLoopMul f g t = HSpace.hmul (f t, g t) := rfl

/-- The pointwise product of generalized loops respects homotopy relative to the boundary. -/
theorem genLoopMul_homotopic {f f' g g' : Ω^ N X HSpace.e} (hf : GenLoop.Homotopic f f')
    (hg : GenLoop.Homotopic g g') : GenLoop.Homotopic (genLoopMul f g) (genLoopMul f' g') := by
  obtain ⟨H⟩ := hf
  obtain ⟨K⟩ := hg
  exact ⟨{
    toFun := fun p => HSpace.hmul (H p, K p)
    continuous_toFun := HSpace.hmul.continuous.comp (H.continuous.prodMk K.continuous)
    map_zero_left := fun x => by
      change HSpace.hmul (H (0, x), K (0, x)) = HSpace.hmul (f x, g x)
      rw [H.apply_zero, K.apply_zero]; rfl
    map_one_left := fun x => by
      change HSpace.hmul (H (1, x), K (1, x)) = HSpace.hmul (f' x, g' x)
      rw [H.apply_one, K.apply_one]; rfl
    prop' := fun t x hx => by
      change HSpace.hmul (H (t, x), K (t, x)) = HSpace.hmul (f x, g x)
      rw [H.eq_fst t hx, K.eq_fst t hx]; rfl }⟩

/-- The pointwise product distributes over the concatenation of loops in a coordinate: `(a · b) ⋆ (c
· d) = (a ⋆ c) · (b ⋆ d)`, with the order of the factors as in `transAt`. -/
theorem genLoopMul_transAt [DecidableEq N] (i : N) (a b c d : Ω^ N X HSpace.e) :
    genLoopMul (GenLoop.transAt i a b) (GenLoop.transAt i c d) =
      GenLoop.transAt i (genLoopMul a c) (genLoopMul b d) := by
  ext t
  simp only [genLoopMul_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The constant loop is a left unit of the pointwise product, up to homotopy. -/
theorem const_genLoopMul_homotopic (f : Ω^ N X HSpace.e) :
    GenLoop.Homotopic (genLoopMul GenLoop.const f) f :=
  ⟨{
    toFun := fun p => HSpace.eHmul (p.1, f p.2)
    continuous_toFun := HSpace.eHmul.continuous.comp
      (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))
    map_zero_left := fun x => by
      change HSpace.eHmul (0, f x) = _
      rw [HSpace.eHmul.apply_zero]; rfl
    map_one_left := fun x => by
      change HSpace.eHmul (1, f x) = _
      rw [HSpace.eHmul.apply_one]; rfl
    prop' := fun t x hx => by
      change HSpace.eHmul (t, f x) = HSpace.hmul (HSpace.e, f x)
      rw [GenLoop.boundary f x hx, HSpace.eHmul.eq_fst t (Set.mem_singleton _)]; rfl }⟩

/-- The constant loop is a right unit of the pointwise product, up to homotopy. -/
theorem genLoopMul_const_homotopic (f : Ω^ N X HSpace.e) :
    GenLoop.Homotopic (genLoopMul f GenLoop.const) f :=
  ⟨{
    toFun := fun p => HSpace.hmulE (p.1, f p.2)
    continuous_toFun := HSpace.hmulE.continuous.comp
      (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))
    map_zero_left := fun x => by
      change HSpace.hmulE (0, f x) = _
      rw [HSpace.hmulE.apply_zero]; rfl
    map_one_left := fun x => by
      change HSpace.hmulE (1, f x) = _
      rw [HSpace.hmulE.apply_one]; rfl
    prop' := fun t x hx => by
      change HSpace.hmulE (t, f x) = HSpace.hmul (f x, HSpace.e)
      rw [GenLoop.boundary f x hx, HSpace.hmulE.eq_fst t (Set.mem_singleton _)]; rfl }⟩

/-- The pointwise product on the homotopy group of an H-space at its unit. -/
def homotopyGroupPointwiseMul (x y : HomotopyGroup N X HSpace.e) : HomotopyGroup N X HSpace.e :=
  Quotient.map₂ genLoopMul (fun _ _ hf _ _ hg => genLoopMul_homotopic hf hg) x y

/-- The pointwise product on the homotopy group of an H-space has the class of the constant loop as
a two-sided unit. -/
theorem isUnital_homotopyGroupPointwiseMul :
    EckmannHilton.IsUnital (homotopyGroupPointwiseMul (X := X) (N := N)) ⟦GenLoop.const⟧ where
  left_id := by
    rintro ⟨f⟩
    exact Quotient.sound (const_genLoopMul_homotopic f)
  right_id := by
    rintro ⟨f⟩
    exact Quotient.sound (genLoopMul_const_homotopic f)

/-- **The homotopy groups of an H-space at its unit are commutative**, the fundamental group
included: the pointwise product of loops is a second product with the same unit, and it distributes
over the concatenation (Eckmann–Hilton). -/
@[reducible]
noncomputable def homotopyGroupCommGroupOfHSpace [DecidableEq N] [Nonempty N] :
    CommGroup (HomotopyGroup N X HSpace.e) :=
  @EckmannHilton.commGroup (HomotopyGroup N X HSpace.e) homotopyGroupPointwiseMul ⟦GenLoop.const⟧
    isUnital_homotopyGroupPointwiseMul _ (by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
      have i : N := Classical.arbitrary N
      change homotopyGroupPointwiseMul
        (((· * ·) : _ → _ → HomotopyGroup N X HSpace.e) ⟦a⟧ ⟦b⟧)
        (((· * ·) : _ → _ → HomotopyGroup N X HSpace.e) ⟦c⟧ ⟦d⟧) =
        ((· * ·) : _ → _ → HomotopyGroup N X HSpace.e) (homotopyGroupPointwiseMul ⟦a⟧ ⟦c⟧)
          (homotopyGroupPointwiseMul ⟦b⟧ ⟦d⟧)
      rw [HomotopyGroup.mul_spec (i := i), HomotopyGroup.mul_spec (i := i)]
      change (⟦genLoopMul (GenLoop.transAt i b a) (GenLoop.transAt i d c)⟧ :
          HomotopyGroup N X HSpace.e) =
        ((· * ·) : _ → _ → HomotopyGroup N X HSpace.e) ⟦genLoopMul a c⟧ ⟦genLoopMul b d⟧
      rw [HomotopyGroup.mul_spec (i := i), genLoopMul_transAt])

/-- The homotopy groups of a topological group at `1` are commutative, the fundamental group
included. For `n ≥ 2` mathlib's instance for every space is found first; the two agree. -/
noncomputable instance (priority := 900) homotopyGroupCommGroup {G : Type*} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [DecidableEq N] [Nonempty N] :
    CommGroup (HomotopyGroup N G 1) :=
  homotopyGroupCommGroupOfHSpace (X := G)

end AtlasOfSpheres
