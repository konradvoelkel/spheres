/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ShrinkingLemma

/-!
# Sections of a local homeomorphism near a closed set

Let `p : V → X` be a local homeomorphism to a paracompact normal space and `Z ⊆ X` a closed subset,
every point of which has exactly one preimage. Then `p` has a continuous section over an open
neighbourhood of `Z` (`IsLocalHomeomorph.exists_section_of_isClosed`). This is a case of Godement's
theorem that a section over a closed set of a sheaf on a paracompact space extends to a
neighbourhood.
-/

public section

open Set Topology

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]

/-- **A section of a local homeomorphism over a closed set extends to a neighbourhood**, when every
point of the closed set has exactly one preimage and the base is paracompact and normal. -/
theorem IsLocalHomeomorph.exists_section_of_isClosed [ParacompactSpace X] [NormalSpace X]
    [Nonempty V]
    {p : V → X} (hp : IsLocalHomeomorph p) {Z : Set X} (hZ : IsClosed Z)
    (hu : ∀ z ∈ Z, ∃! v, p v = z) :
    ∃ (O : Set X) (s : X → V), IsOpen O ∧ Z ⊆ O ∧ ContinuousOn s O ∧ ∀ x ∈ O, p (s x) = x := by
  choose! g hg hgu using hu
  choose e he hpe using fun z : Z ↦ hp (g z)
  have hN : ∀ z : Z, (z : X) ∈ (e z).target := fun z ↦ by
    have := (e z).map_source (he z)
    rwa [← hpe, hg z z.2] at this
  have hsec : ∀ (z : Z) (x), x ∈ (e z).target → p ((e z).symm x) = x := fun z x hx ↦ by
    rw [hpe z]; exact (e z).right_inv hx
  obtain ⟨v, vo, hZv, vf, vu⟩ := precise_refinement_set hZ (fun z : Z ↦ (e z).target)
    (fun z ↦ (e z).open_target) fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hN ⟨z, hz⟩⟩
  obtain ⟨w, hZw, wo, wv⟩ := exists_subset_iUnion_closure_subset hZ vo
    (fun x _ ↦ vf.point_finite x) hZv
  have wf : LocallyFinite fun i ↦ closure (w i) := vf.subset wv
  have wt : ∀ i, closure (w i) ⊆ (e i).target := fun i ↦ (wv i).trans (vu i)
  let O : Set X := {x | (∃ i, x ∈ w i) ∧
    ∀ i j, x ∈ closure (w i) → x ∈ closure (w j) → (e i).symm x = (e j).symm x}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨⟨i₀, hi₀⟩, hx⟩
    have hfin : {i | x ∈ closure (w i)}.Finite := wf.point_finite x
    have hagree : ∀ i ∈ {i | x ∈ closure (w i)}, ∀ j ∈ {i | x ∈ closure (w i)},
        ∀ᶠ y in 𝓝 x, (e i).symm y = (e j).symm y := by
      intro i hi j hj
      obtain ⟨B, hB, hvB, hinj⟩ := hp.isLocallyInjective ((e i).symm x)
      have hci := (e i).symm.continuousAt (wt i hi)
      have hcj := (e j).symm.continuousAt (wt j hj)
      filter_upwards [hci (hB.mem_nhds hvB), hcj (hB.mem_nhds (by rwa [← hx i j hi hj])),
        (e i).open_target.mem_nhds (wt i hi), (e j).open_target.mem_nhds (wt j hj)]
        with y h₁ h₂ h₃ h₄
      exact hinj h₁ h₂ ((hsec i y h₃).trans (hsec j y h₄).symm)
    have hall := (Filter.eventually_all_finite hfin).2 fun i hi ↦
      (Filter.eventually_all_finite hfin).2 fun j hj ↦ hagree i hi j hj
    filter_upwards [(wo i₀).mem_nhds hi₀, hall,
      wf.eventually_subset (fun _ ↦ isClosed_closure) x] with y hy hy' hs
    exact ⟨⟨i₀, hy⟩, fun i j hi hj ↦ hy' i (hs hi) j (hs hj)⟩
  classical
  let s : X → V := fun x ↦ if h : ∃ i, x ∈ w i then (e h.choose).symm x else Classical.arbitrary V
  have hs : ∀ x ∈ O, ∀ i, x ∈ w i → s x = (e i).symm x := fun x hx i hi ↦ by
    have h : ∃ i, x ∈ w i := ⟨i, hi⟩
    have : s x = (e h.choose).symm x := dite_eq_left h
    rw [this]
    exact hx.2 _ _ (subset_closure h.choose_spec) (subset_closure hi)
  refine ⟨O, s, hO, fun z hz ↦ ⟨mem_iUnion.1 (hZw hz), fun i j hi hj ↦ ?_⟩, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact (hgu z hz _ (hsec i z (wt i hi))).trans (hgu z hz _ (hsec j z (wt j hj))).symm
  · obtain ⟨i, hi⟩ := hx.1
    refine ContinuousAt.continuousWithinAt
      (((e i).symm.continuousAt (wt i (subset_closure hi))).congr ?_)
    filter_upwards [hO.mem_nhds hx, (wo i).mem_nhds hi] with y hy hyi using (hs y hy i hyi).symm
  · obtain ⟨i, hi⟩ := hx.1
    rw [hs x hx i hi]
    exact hsec i x (wt i (subset_closure hi))
