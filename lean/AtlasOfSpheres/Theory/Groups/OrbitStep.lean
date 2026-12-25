import AtlasOfSpheres.ForTauCeti.Topology.Algebra.GroupAction.OrbitFiberSequence
import AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues

/-!
# One step down a chain of stabilizers

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

Let a topological group `G` act on a space `V`, let `H` be a subgroup and `S` a subset of `V` on
which `H` acts transitively, with a continuous local section somewhere. If `S` is `n`-connected,
then the stabilizer of a point of `S` in `H` has the same `πᵢ` as `H` for `1 ≤ i < n`
(`nonempty_pi_inf_stabilizer_mulEquiv`).

## Generality

Any topological group and any continuous action. Everything is a subset of one space `V`, so that a
chain of stabilizers stays a chain of subgroups of `G`; the instance is `F₄` on the Albert algebra
(`F4LowHomotopy.lean`), used four times.

## References

The fibre sequence is `TauCeti.isFiberSequence_orbitMap` (`ForTauCeti/`), which names its source.
-/

namespace AtlasOfSpheres

open TauCeti MulAction Set Topology
open scoped Topology.Homotopy

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V]
  [MulAction G V] [ContinuousSMul G V]

/-- **One step down a chain of stabilizers.** -/
theorem nonempty_pi_inf_stabilizer_mulEquiv (H : Subgroup G) (S : Set V) {x₀ : V} (hx₀ : x₀ ∈ S)
    (hS : ∀ h ∈ H, ∀ v ∈ S, h • v ∈ S) (htrans : ∀ v ∈ S, ∃ h ∈ H, h • x₀ = v)
    (hsec : ∃ U : Set V, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∃ s : V → G, ContinuousOn s (S ∩ U) ∧
      ∀ z ∈ S ∩ U, s z ∈ H ∧ s z • x₀ = z)
    {n : ℕ} (hπ : ∀ k ≤ n, Subsingleton (π_ k S ⟨x₀, hx₀⟩)) {i : ℕ} [NeZero i] (hi : i < n) :
    Nonempty (HomotopyGroup.Pi i (H ⊓ stabilizer G x₀ : Subgroup G) 1 ≃*
      HomotopyGroup.Pi i H 1) := by
  let act : MulAction H S :=
    { smul h v := ⟨(h : G) • (v : V), hS h h.property v v.property⟩
      one_smul v := Subtype.ext (one_smul G (v : V))
      mul_smul a b v := Subtype.ext (mul_smul (a : G) (b : G) (v : V)) }
  have hcoe (h : H) (v : S) : ((h • v : S) : V) = (h : G) • (v : V) := rfl
  have : ContinuousSMul H S := ⟨by
    refine Continuous.subtype_mk (f := fun p : H × S ↦ (p.1 : G) • (p.2 : V)) ?_ _
    fun_prop⟩
  let j : C((H ⊓ stabilizer G x₀ : Subgroup G), H) :=
    ⟨Subgroup.inclusion inf_le_left, continuous_inclusion inf_le_left⟩
  have hj : IsEmbedding j := IsEmbedding.inclusion (inf_le_left (a := H) (b := stabilizer G x₀))
  have hsurj : Function.Surjective fun h : H ↦ h • (⟨x₀, hx₀⟩ : S) := fun v ↦ by
    obtain ⟨h, hh, hv⟩ := htrans v v.property
    exact ⟨⟨h, hh⟩, Subtype.ext hv⟩
  obtain ⟨U, hU, ⟨z₀, hz₀S, hz₀U⟩, s, hs, hsU⟩ := hsec
  obtain ⟨g, hg⟩ := hsurj ⟨z₀, hz₀S⟩
  -- The section near `z₀ = g x₀` is carried to `x₀` by `g⁻¹`.
  classical
  let t : S → H := fun z ↦ g⁻¹ * if h : ((g • z : S) : V) ∈ U then
    ⟨s (g • z : S), (hsU _ ⟨(g • z).property, h⟩).1⟩ else 1
  have hgc : Continuous fun z : S ↦ ((g • z : S) : V) :=
    continuous_subtypeVal.comp (continuous_const_smul g)
  have hsec' : ∃ W : Set S, IsOpen W ∧ (⟨x₀, hx₀⟩ : S) ∈ W ∧ ∃ t : S → H, ContinuousOn t W ∧
      ∀ z ∈ W, t z • (⟨x₀, hx₀⟩ : S) = z := by
    refine ⟨{z | ((g • z : S) : V) ∈ U}, hU.preimage hgc, ?_, t, ?_, fun z hz ↦ ?_⟩
    · change ((g • (⟨x₀, hx₀⟩ : S) : S) : V) ∈ U
      have h' : g • (⟨x₀, hx₀⟩ : S) = ⟨z₀, hz₀S⟩ := hg
      rw [h']
      exact hz₀U
    · refine continuousOn_const.mul ?_
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine (hs.comp hgc.continuousOn fun z hz ↦ ⟨(g • z).property, hz⟩).congr fun z hz ↦ ?_
      have hz' : ((g • z : S) : V) ∈ U := hz
      simp [hz']
    · have hz' : ((g • z : S) : V) ∈ U := hz
      have h1 : t z = g⁻¹ * ⟨s (g • z : S), (hsU _ ⟨(g • z).property, hz'⟩).1⟩ := by simp [t, hz']
      rw [h1, mul_smul, inv_smul_eq_iff]
      exact Subtype.ext (hsU _ ⟨(g • z).property, hz'⟩).2
  have F := isFiberSequence_orbitMap (x₀ := (⟨x₀, hx₀⟩ : S)) j hj (fun h ↦ by
    constructor
    · rintro ⟨k, rfl⟩
      exact Subtype.ext k.property.2
    · intro hh
      exact ⟨⟨h, h.property, congrArg Subtype.val hh⟩, rfl⟩) hsurj hsec'
  exact ⟨homotopyGroupEquivOfIsNConnected (F.isNConnected_incl hπ) rfl i hi⟩

end AtlasOfSpheres
