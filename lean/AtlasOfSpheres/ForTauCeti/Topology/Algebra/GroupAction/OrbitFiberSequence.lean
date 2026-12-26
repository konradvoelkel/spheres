/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# The orbit map of a transitive action with one local section is a fibre sequence

Let a topological group $`G` act continuously on a space $`X`, and let $`x_0` be a point of $`X`.
The orbit map $`G \to X`, $`g \mapsto g x_0`, has the stabilizer of $`x_0` as its fibre over $`x_0`.
TauCeti proves that it is a Serre fibration if it has a continuous local section around _every_
point of $`X` (`TauCeti.orbitMap_mem_serreFibrations`, with the charts
`TauCeti.orbitMapTrivialization`). This file adds the step that makes one section enough: if the
orbit map is surjective, a section near $`x_0` is carried to a neighbourhood of $`g x_0` by the
homeomorphism $`x \mapsto g x`. So a transitive action with a local section near one point gives a
fibre sequence $`H \to G \to X` in the sense of `TauCeti.IsFiberSequence`, with $`H` any space
embedded onto the stabilizer.

## Main results

* `TauCeti.exists_localSection_orbitMap`: a continuous section of a surjective orbit map near
  $`x_0` gives one near every point.
* `TauCeti.exists_orbitMapTrivialization`, `TauCeti.exists_trivialization_orbitMap`: then the
  orbit map is locally trivial with fibre the stabilizer, or any space embedded onto it.
* `TauCeti.orbitMap_mem_serreFibrations_of_localSection`: then it is a Serre fibration.
* `TauCeti.isFiberSequence_orbitMap`: then $`H \to G \to X` is a fibre sequence, for an embedding
  of $`H` in $`G` whose image is the stabilizer of $`x_0`.
* `TauCeti.orbitSplittingHomeomorph`: a _global_ continuous section $`s` of the orbit map splits
  the group as a space, $`G \cong X \times H`, $`g \mapsto (g x_0, i^{-1}(s(g x_0)^{-1} g))`;
  `TauCeti.orbitSplittingMulEquiv`: then $`\pi_N(G, 1) \cong \pi_N(X, x_0) \times \pi_N(H, h_0)` if
  $`s(x_0) = 1` and $`i(h_0) = 1`.

## Generality

Any topological group acting continuously on any topological space; nothing is assumed compact or
Hausdorff, and the action need not be transitive as an instance: the hypothesis is that the one
orbit map is surjective. The instances in the atlas are the unitary groups and the special unitary
groups over $`\mathbb{R}`, $`\mathbb{C}`, $`\mathbb{H}` acting on the unit sphere of $`K^{n+1}`
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.FirstColumn`) and $`G_2` acting
on $`S^6` (`AtlasOfSpheres.Theory.Groups.G2Sphere`, with a section built from explicit
automorphisms of the octonions). The splitting asks
for a global section, as for $`SO(4) \to S^3` and $`SO(8) \to S^7` (the quaternion and octonion
frames); those two are instances of this statement in
`AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues`, for the action of $`SO(1 + n)` on $`S^n` by
matrix multiplication, whose orbit map is TauCeti's first column.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §7.4 and §7.5
  (a coset space $`G/H` with a local cross-section of $`H` in $`G` is a bundle; not read for this
  file, the argument is the standard one).
-/

@[expose] public section

open MulAction Set Topology

namespace TauCeti

universe u v

section LocalSection

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousMul G] [ContinuousConstSMul G X] {x₀ : X}

/-- *A local section of a surjective orbit map near one point gives one near every point.* If
$`g \mapsto g x_0` is surjective and has a continuous section $`s` on an open neighbourhood $`U` of
$`x_0`, then every point $`y` of $`X` has an open neighbourhood with a continuous section.

Proof: write $`y = g x_0`. The set $`g U` is an open neighbourhood of $`y`, and
$`z \mapsto g \, s(g^{-1} z)` is a continuous section on it, since
$`g \, s(g^{-1} z) \, x_0 = g g^{-1} z = z`. -/
theorem exists_localSection_orbitMap (hsurj : Function.Surjective fun g : G ↦ g • x₀)
    (hsec : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧ ∀ z ∈ U, s z • x₀ = z)
    (y : X) :
    ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧ ∀ z ∈ U, s z • x₀ = z := by
  obtain ⟨g, rfl⟩ := hsurj y
  obtain ⟨U, hU, hx₀, s, hs, hsec⟩ := hsec
  have ht : Continuous fun z : X ↦ g⁻¹ • z := continuous_const_smul g⁻¹
  refine ⟨(fun z : X ↦ g⁻¹ • z) ⁻¹' U, hU.preimage ht, ?_, fun z ↦ g * s (g⁻¹ • z),
    continuousOn_const.mul (hs.comp ht.continuousOn fun _ hz ↦ hz), fun z hz ↦ ?_⟩
  · rwa [mem_preimage, inv_smul_smul]
  · rw [mul_smul, hsec _ hz, smul_inv_smul]

end LocalSection

section Trivialization

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousMul G] [ContinuousInv G] [ContinuousSMul G X] {x₀ : X}

/-- *A surjective orbit map with a continuous section near one point is locally trivial*, with
fibre the stabilizer: every point of $`X` lies in the base of a chart
`TauCeti.orbitMapTrivialization` (TauCeti), for the section that
`exists_localSection_orbitMap` carries there. -/
theorem exists_orbitMapTrivialization (hsurj : Function.Surjective fun g : G ↦ g • x₀)
    (hsec : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧ ∀ z ∈ U, s z • x₀ = z)
    (y : X) :
    ∃ e : Bundle.Trivialization (stabilizer G x₀) fun g : G ↦ g • x₀, y ∈ e.baseSet := by
  obtain ⟨U, hU, hy, s, hs, hs'⟩ := exists_localSection_orbitMap hsurj hsec y
  exact ⟨orbitMapTrivialization x₀ (by fun_prop) U hU s hs hs', by
    rwa [orbitMapTrivialization_baseSet]⟩

/-- *A surjective orbit map with a continuous section near one point is locally trivial with
fibre $`H`*, for any space $`H` embedded in $`G` onto the stabilizer of $`x_0`: the chart of
`exists_orbitMapTrivialization`, with its fibre read in $`H`. -/
theorem exists_trivialization_orbitMap {H : Type*} [TopologicalSpace H] {i : H → G}
    (hi : IsEmbedding i) (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀)
    (hsurj : Function.Surjective fun g : G ↦ g • x₀)
    (hsec : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧ ∀ z ∈ U, s z • x₀ = z)
    (y : X) : ∃ e : Bundle.Trivialization H fun g : G ↦ g • x₀, y ∈ e.baseSet := by
  obtain ⟨e, he⟩ := exists_orbitMapTrivialization hsurj hsec y
  have h : range i = {g | g ∈ stabilizer G x₀} := Set.ext hrange
  exact ⟨e.transFiberHomeomorph ((Homeomorph.setCongr h).symm.trans hi.toHomeomorph.symm), he⟩

end Trivialization

section FiberSequence

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousMul G] [ContinuousInv G] [ContinuousSMul G X] {x₀ : X}

/-- *A surjective orbit map with a continuous section near one point is a Serre fibration.*

Proof: the section is carried to every point (`exists_localSection_orbitMap`), and an orbit map
with local sections around every point is a Serre fibration
(`TauCeti.orbitMap_mem_serreFibrations`, TauCeti). -/
theorem orbitMap_mem_serreFibrations_of_localSection
    (hsurj : Function.Surjective fun g : G ↦ g • x₀)
    (hsec : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧
      ∀ z ∈ U, s z • x₀ = z) :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom ⟨fun g : G ↦ g • x₀, by fun_prop⟩ :
        _root_.TopCat.of G ⟶ _root_.TopCat.of X) :=
  orbitMap_mem_serreFibrations x₀ (exists_localSection_orbitMap hsurj hsec)

/-- *The fibre sequence $`H \to G \to X` of a transitive action.* Let $`i \colon H \to G` be an
embedding whose image is the stabilizer of $`x_0`. If the orbit map $`g \mapsto g x_0` is surjective
and has a continuous section near $`x_0`, then $`H \xrightarrow{i} G \to X` is a fibre sequence
over $`x_0`: the orbit map is a Serre fibration
(`orbitMap_mem_serreFibrations_of_localSection`), and its fibre over $`x_0` is the stabilizer. -/
theorem isFiberSequence_orbitMap {H : Type v} [TopologicalSpace H] (i : C(H, G))
    (hi : IsEmbedding i) (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀)
    (hsurj : Function.Surjective fun g : G ↦ g • x₀)
    (hsec : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧
      ∀ z ∈ U, s z • x₀ = z) :
    IsFiberSequence i ⟨fun g : G ↦ g • x₀, by fun_prop⟩ x₀ where
  mem_serreFibrations := orbitMap_mem_serreFibrations_of_localSection hsurj hsec
  isEmbedding := hi
  range_eq := Set.ext hrange

end FiberSequence

section Splitting

variable {G X H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousMul G] [ContinuousInv G] [ContinuousSMul G X] [TopologicalSpace H] {x₀ : X}
  {i : C(H, G)} {s : C(X, G)}

omit [ContinuousMul G] [ContinuousInv G] [ContinuousSMul G X] in
/-- With a section $`s` of the orbit map, $`s(g x_0)^{-1} g` fixes $`x_0`, so it lies in the image
of an embedding onto the stabilizer. -/
lemma inv_mul_mem_range_of_orbitSection (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀)
    (hs : ∀ x, s x • x₀ = x) (g : G) : (s (g • x₀))⁻¹ * g ∈ range i := by
  rw [hrange, mul_smul, inv_smul_eq_iff, hs]

/-- *A global section of the orbit map splits the group as a space*: if $`i \colon H \to G` is
an embedding onto the stabilizer of $`x_0` and $`s \colon X \to G` a continuous map with
$`s(x) x_0 = x`, then
$$`G \cong X \times H, \qquad g \mapsto (g x_0,\ i^{-1}(s(g x_0)^{-1} g)),`
with inverse $`(x, h) \mapsto s(x)\, i(h)`. The orbit map need not be assumed surjective: the
section makes it so. -/
noncomputable def orbitSplittingHomeomorph (hi : IsEmbedding i)
    (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀) (hs : ∀ x, s x • x₀ = x) : G ≃ₜ X × H where
  toFun g := (g • x₀, hi.toHomeomorph.symm
    ⟨(s (g • x₀))⁻¹ * g, inv_mul_mem_range_of_orbitSection hrange hs g⟩)
  invFun y := s y.1 * i y.2
  left_inv g := by
    change s (g • x₀) * ((hi.toHomeomorph (hi.toHomeomorph.symm _)) : G) = g
    rw [Homeomorph.apply_symm_apply, mul_inv_cancel_left]
  right_inv y := by
    have h1 : (s y.1 * i y.2) • x₀ = y.1 := by
      rw [mul_smul, (hrange _).1 (mem_range_self y.2), hs]
    refine Prod.ext h1 ?_
    change hi.toHomeomorph.symm _ = y.2
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    simp only [h1, inv_mul_cancel_left, IsEmbedding.toHomeomorph_apply_coe]
  continuous_toFun := by
    have h : Continuous fun g : G ↦ g • x₀ := by fun_prop
    exact h.prodMk (hi.toHomeomorph.symm.continuous.comp
      (((s.continuous.comp h).inv.mul continuous_id).subtype_mk _))
  continuous_invFun := (s.continuous.comp continuous_fst).mul (i.continuous.comp continuous_snd)

/-- The first component of the splitting is the orbit map. -/
@[simp]
lemma orbitSplittingHomeomorph_apply_fst (hi : IsEmbedding i)
    (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀) (hs : ∀ x, s x • x₀ = x) (g : G) :
    (orbitSplittingHomeomorph hi hrange hs g).1 = g • x₀ :=
  rfl

/-- The second component of the splitting is $`s(g x_0)^{-1} g`, read in $`H`. -/
lemma apply_orbitSplittingHomeomorph_apply_snd (hi : IsEmbedding i)
    (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀) (hs : ∀ x, s x • x₀ = x) (g : G) :
    i (orbitSplittingHomeomorph hi hrange hs g).2 = (s (g • x₀))⁻¹ * g :=
  congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)

/-- The inverse of the splitting is $`(x, h) \mapsto s(x)\, i(h)`. -/
@[simp]
lemma orbitSplittingHomeomorph_symm_apply (hi : IsEmbedding i)
    (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀) (hs : ∀ x, s x • x₀ = x) (y : X × H) :
    (orbitSplittingHomeomorph hi hrange hs).symm y = s y.1 * i y.2 :=
  rfl

/-- If $`s(x_0) = 1`, the splitting sends $`1` to $`(x_0, h_0)`, for $`i(h_0) = 1`. -/
lemma orbitSplittingHomeomorph_one (hi : IsEmbedding i)
    (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀) (hs : ∀ x, s x • x₀ = x) (hs₀ : s x₀ = 1)
    {h₀ : H} (hh₀ : i h₀ = 1) : orbitSplittingHomeomorph hi hrange hs 1 = (x₀, h₀) := by
  have h : (orbitSplittingHomeomorph hi hrange hs).symm (x₀, h₀) = 1 := by
    rw [orbitSplittingHomeomorph_symm_apply, hs₀, hh₀, one_mul]
  rw [← h, Homeomorph.apply_symm_apply]

/-- *The homotopy groups of a split group*: with a global section $`s` of the orbit map,
$`s(x_0) = 1` and $`i(h_0) = 1`,
$$`\pi_N(G, 1) \cong \pi_N(X, x_0) \times \pi_N(H, h_0)`
as groups, for a nonempty index type $`N` of the cube: the splitting
(`orbitSplittingHomeomorph`) followed by the homotopy groups of a product. -/
noncomputable def orbitSplittingMulEquiv (N : Type*) [DecidableEq N] [Nonempty N]
    (hi : IsEmbedding i) (hrange : ∀ g, g ∈ range i ↔ g • x₀ = x₀) (hs : ∀ x, s x • x₀ = x)
    (hs₀ : s x₀ = 1) {h₀ : H} (hh₀ : i h₀ = 1) :
    HomotopyGroup N G 1 ≃* HomotopyGroup N X x₀ × HomotopyGroup N H h₀ :=
  (HomotopyGroup.homeomorphMulEquivOfEq (orbitSplittingHomeomorph hi hrange hs)
    (orbitSplittingHomeomorph_one hi hrange hs hs₀ hh₀)).trans (HomotopyGroup.prodMulEquiv _ _)

end Splitting

end TauCeti
