/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import TauCeti.Topology.Algebra.GroupAction.OrbitTrivialization

/-!
# The orbit map of a transitive action with one local section is a fibre sequence

Let a topological group $G$ act continuously on a space $X$, and let $x_0$ be a point of $X$. The
orbit map $G \to X$, $g \mapsto g x_0$, has the stabilizer of $x_0$ as its fibre over $x_0$.
TauCeti proves that it is a Serre fibration if it has a continuous local section around *every*
point of $X$ (`TauCeti.orbitMap_mem_serreFibrations`, with the charts
`TauCeti.orbitMapTrivialization`). This file adds the step that makes one section enough: if the
orbit map is surjective, a section near $x_0$ is carried to a neighbourhood of $g x_0$ by the
homeomorphism $x \mapsto g x$. So a transitive action with a local section near one point gives a
fibre sequence $H \to G \to X$ in the sense of `TauCeti.IsFiberSequence`, with $H$ any space
embedded onto the stabilizer.

## Main results

* `TauCeti.exists_localSection_orbitMap`: a continuous section of a surjective orbit map near
  $x_0$ gives one near every point.
* `TauCeti.exists_orbitMapTrivialization`, `TauCeti.exists_trivialization_orbitMap`: then the
  orbit map is locally trivial with fibre the stabilizer, or any space embedded onto it.
* `TauCeti.orbitMap_mem_serreFibrations_of_localSection`: then it is a Serre fibration.
* `TauCeti.isFiberSequence_orbitMap`: then $H \to G \to X$ is a fibre sequence, for an embedding
  of $H$ in $G$ whose image is the stabilizer of $x_0$.

## Generality

Any topological group acting continuously on any topological space; nothing is assumed compact or
Hausdorff, and the action need not be transitive as an instance: the hypothesis is that the one
orbit map is surjective. The instances in the atlas are the unitary groups and the special unitary
groups over $\mathbb{R}$, $\mathbb{C}$, $\mathbb{H}$ acting on the unit sphere of $K^{n+1}$
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.FirstColumn`); the next ones
would be the exceptional groups acting on spheres, such as $G_2$ on $S^6$.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §7.4 and §7.5
  (a coset space $G/H$ with a local cross-section of $H$ in $G$ is a bundle; not read for this
  file, the argument is the standard one).
-/

@[expose] public section

open MulAction Set Topology

namespace TauCeti

universe u v

section LocalSection

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousMul G] [ContinuousConstSMul G X] {x₀ : X}

/-- **A local section of a surjective orbit map near one point gives one near every point.** If
$g \mapsto g x_0$ is surjective and has a continuous section $s$ on an open neighbourhood $U$ of
$x_0$, then every point $y$ of $X$ has an open neighbourhood with a continuous section.

Proof: write $y = g x_0$. The set $g U$ is an open neighbourhood of $y$, and
$z \mapsto g \, s(g^{-1} z)$ is a continuous section on it, since
$g \, s(g^{-1} z) \, x_0 = g g^{-1} z = z$. -/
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

/-- **A surjective orbit map with a continuous section near one point is locally trivial**, with
fibre the stabilizer: every point of $X$ lies in the base of a chart
`TauCeti.orbitMapTrivialization` (TauCeti), for the section that
`exists_localSection_orbitMap` carries there. -/
theorem exists_orbitMapTrivialization (hsurj : Function.Surjective fun g : G ↦ g • x₀)
    (hsec : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧ ∀ z ∈ U, s z • x₀ = z)
    (y : X) :
    ∃ e : Bundle.Trivialization (stabilizer G x₀) fun g : G ↦ g • x₀, y ∈ e.baseSet := by
  obtain ⟨U, hU, hy, s, hs, hs'⟩ := exists_localSection_orbitMap hsurj hsec y
  exact ⟨orbitMapTrivialization x₀ (by fun_prop) U hU s hs hs', by
    rwa [orbitMapTrivialization_baseSet]⟩

/-- **A surjective orbit map with a continuous section near one point is locally trivial with
fibre $H$**, for any space $H$ embedded in $G$ onto the stabilizer of $x_0$: the chart of
`exists_orbitMapTrivialization`, with its fibre read in $H$. -/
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

/-- **A surjective orbit map with a continuous section near one point is a Serre fibration.**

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

/-- **The fibre sequence $H \to G \to X$ of a transitive action.** Let $i \colon H \to G$ be an
embedding whose image is the stabilizer of $x_0$. If the orbit map $g \mapsto g x_0$ is surjective
and has a continuous section near $x_0$, then $H \xrightarrow{i} G \to X$ is a fibre sequence
over $x_0$: the orbit map is a Serre fibration
(`orbitMap_mem_serreFibrations_of_localSection`), and its fibre over $x_0$ is the stabilizer. -/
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

end TauCeti
