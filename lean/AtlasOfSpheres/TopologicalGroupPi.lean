import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The homotopy groups of a topological group are commutative

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only, no
`sorry`, no axioms beyond the standard three.

For a topological group `G` the pointwise product of two generalized loops at `1` is a generalized loop
at `1` (`genLoopMul`). It respects homotopy relative to the boundary, the constant loop is a unit for it,
and it distributes over the concatenation of loops in a coordinate, as an equality of maps
(`genLoopMul_transAt`). By the Eckmann–Hilton argument `π_n(G, 1)` is commutative for every `n ≥ 1`,
the fundamental group included (`homotopyGroupCommGroup`, an instance of low priority; for `n ≥ 2`
mathlib's instance for every space is found first, and the two agree, both being the given group with
a proof of commutativity).

The atlas needs this for the values of `π₁` of a group at a prime, which are tensor products.
-/

open scoped Topology Topology.Homotopy unitInterval

namespace AtlasOfSpheres

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] {N : Type*}

/-- The pointwise product of two generalized loops at `1` of a topological group. -/
def genLoopMul (f g : Ω^ N G 1) : Ω^ N G 1 :=
  ⟨⟨fun t => f t * g t, f.1.continuous.mul g.1.continuous⟩, fun y hy => by
    change f y * g y = 1
    rw [GenLoop.boundary f y hy, GenLoop.boundary g y hy, mul_one]⟩

@[simp]
theorem genLoopMul_apply (f g : Ω^ N G 1) (t : I^N) : genLoopMul f g t = f t * g t := rfl

theorem genLoopMul_homotopic {f f' g g' : Ω^ N G 1} (hf : GenLoop.Homotopic f f')
    (hg : GenLoop.Homotopic g g') : GenLoop.Homotopic (genLoopMul f g) (genLoopMul f' g') := by
  obtain ⟨H⟩ := hf
  obtain ⟨K⟩ := hg
  exact ⟨{
    toFun := fun p => H p * K p
    continuous_toFun := H.continuous.mul K.continuous
    map_zero_left := fun x => by
      change H (0, x) * K (0, x) = f x * g x
      rw [H.apply_zero, K.apply_zero]; rfl
    map_one_left := fun x => by
      change H (1, x) * K (1, x) = f' x * g' x
      rw [H.apply_one, K.apply_one]; rfl
    prop' := fun t x hx => by
      change H (t, x) * K (t, x) = f x * g x
      rw [H.eq_fst t hx, K.eq_fst t hx]; rfl }⟩

theorem genLoopMul_transAt [DecidableEq N] (i : N) (a b c d : Ω^ N G 1) :
    genLoopMul (GenLoop.transAt i a b) (GenLoop.transAt i c d) =
      GenLoop.transAt i (genLoopMul a c) (genLoopMul b d) := by
  ext t
  simp only [genLoopMul_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The pointwise product on the homotopy group of a topological group at `1`. -/
def homotopyGroupPointwiseMul (x y : HomotopyGroup N G 1) : HomotopyGroup N G 1 :=
  Quotient.map₂ genLoopMul (fun _ _ hf _ _ hg => genLoopMul_homotopic hf hg) x y

theorem isUnital_homotopyGroupPointwiseMul :
    EckmannHilton.IsUnital (homotopyGroupPointwiseMul (G := G) (N := N)) ⟦GenLoop.const⟧ where
  left_id := by
    rintro ⟨f⟩
    exact congrArg (Quotient.mk _) (by ext t; simp)
  right_id := by
    rintro ⟨f⟩
    exact congrArg (Quotient.mk _) (by ext t; simp)

/-- **The homotopy groups of a topological group at `1` are commutative**, the fundamental group
included: the pointwise product of loops is a second unital product, and it distributes over the
concatenation (Eckmann–Hilton). -/
noncomputable instance (priority := 900) homotopyGroupCommGroup [DecidableEq N] [Nonempty N] :
    CommGroup (HomotopyGroup N G 1) :=
  @EckmannHilton.commGroup (HomotopyGroup N G 1) homotopyGroupPointwiseMul ⟦GenLoop.const⟧
    isUnital_homotopyGroupPointwiseMul _ (by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
      have i : N := Classical.arbitrary N
      change homotopyGroupPointwiseMul (((· * ·) : _ → _ → HomotopyGroup N G 1) ⟦a⟧ ⟦b⟧)
        (((· * ·) : _ → _ → HomotopyGroup N G 1) ⟦c⟧ ⟦d⟧) =
        ((· * ·) : _ → _ → HomotopyGroup N G 1) (homotopyGroupPointwiseMul ⟦a⟧ ⟦c⟧)
          (homotopyGroupPointwiseMul ⟦b⟧ ⟦d⟧)
      rw [HomotopyGroup.mul_spec (i := i), HomotopyGroup.mul_spec (i := i)]
      change (⟦genLoopMul (GenLoop.transAt i b a) (GenLoop.transAt i d c)⟧ : HomotopyGroup N G 1) =
        ((· * ·) : _ → _ → HomotopyGroup N G 1) ⟦genLoopMul a c⟧ ⟦genLoopMul b d⟧
      rw [HomotopyGroup.mul_spec (i := i), genLoopMul_transAt])

end AtlasOfSpheres
