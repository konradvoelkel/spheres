import AtlasOfSpheres.Theory.Foundations.CubeLifting
import TauCeti.AlgebraicTopology.Homotopy.Whitehead

/-!
# Maps that compress cubes relative to their boundary

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`CubeCompression n φ`, for `φ : E → E'`: every `n`-cube in `E'` whose boundary is lifted to `E` is
homotopic, relative to the boundary, to the image of an `n`-cube in `E` with that boundary. It is
the lifting property of `CubeLifting.lean` up to homotopy, and the form in which a connected map is
used cell by cell (the homotopy extension and lifting property, for one cell).

* A map that compresses `n`-cubes is surjective on `π_n` at every base point, and injective on
  `π_n` if it compresses `(n+1)`-cubes (`CubeCompression.surjective_map`, `injective_map`); `n = 0`
  is included.
* An `m`-connected map compresses `n`-cubes for `n ≤ m`
  (`ContinuousMap.IsNConnected.cubeCompression`): in the mapping cylinder the cube is deformed
  until its boundary lies in the bottom face, by the homotopy extension property of `∂Iⁿ ⊂ Iⁿ`, and
  TauCeti's compression lemma for a disk pushes it into the bottom face, because the relative
  homotopy groups of the cylinder vanish up to dimension `m`.
-/

open Topology ContinuousMap Set Metric
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- `φ : E → E'` **compresses `n`-cubes relative to their boundary**. -/
def CubeCompression (n : ℕ) (φ : C(E, E')) : Prop :=
  ∀ (β : C(I^(Fin n), E')) (α : C(Cube.boundary (Fin n), E)), (∀ y, φ (α y) = β y) →
    ∃ F : C(I^(Fin n), E), (∀ y : Cube.boundary (Fin n), F y = α y) ∧
      β.HomotopicRel (φ.comp F) (Cube.boundary (Fin n))

namespace CubeCompression

variable {n : ℕ} {φ : C(E, E')}

theorem surjective_map (hφ : CubeCompression n φ) {e : E} {e' : E'} (he : φ e = e') :
    Function.Surjective (HomotopyGroup.map (N := Fin n) φ he) := by
  refine Quotient.ind fun p ↦ ?_
  obtain ⟨F, hF, hH⟩ := hφ p.1 (.const _ e) fun y ↦ he.trans (p.2 y y.2).symm
  exact ⟨⟦⟨F, fun y hy ↦ hF ⟨y, hy⟩⟩⟧, Quotient.sound hH.symm⟩

theorem injective_map (hφ : CubeCompression (n + 1) φ) {e : E} {e' : E'} (he : φ e = e') :
    Function.Injective (HomotopyGroup.map (N := Fin n) φ he) := by
  refine Quotient.ind₂ fun p q h ↦ Quotient.sound ?_
  obtain ⟨K⟩ : GenLoop.Homotopic (GenLoop.map φ he p) (GenLoop.map φ he q) := Quotient.exact h
  let ψ := TauCeti.cubeSplitHomeomorph n
  have hψ (y : Cube.boundary (Fin (n + 1))) :
      (ψ y).1 = 0 ∨ (ψ y).1 = 1 ∨ (ψ y).2 ∈ Cube.boundary (Fin n) := by
    have := (TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff (y := (y : I^(Fin (n + 1))))).2 y.2
    rwa [TauCeti.Cube.mem_prodBoundary_iff, or_assoc] at this
  let β : C(Cube.boundary (Fin (n + 1)), E) :=
    ⟨fun y ↦ if ((ψ y).1 : ℝ) ≤ 1 / 2 then p (ψ y).2 else q (ψ y).2, by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
        fun y hy ↦ ?_
      rcases hψ y with h0 | h1 | h2
      · rw [h0] at hy; norm_num at hy
      · rw [h1] at hy; norm_num at hy
      · exact (p.2 _ h2).trans (q.2 _ h2).symm⟩
  obtain ⟨γ, hγ, -⟩ := hφ (K.toContinuousMap.comp ψ.toContinuousMap) β fun y ↦ by
    change φ (if ((ψ y).1 : ℝ) ≤ 1 / 2 then p (ψ y).2 else q (ψ y).2) = K (ψ y)
    rcases hψ y with h0 | h1 | h2
    · rw [h0, ite_eq_left (by norm_num)]
      exact ((K.apply_zero (ψ y).2).symm.trans (by rw [← h0]))
    · rw [h1, ite_eq_right (by norm_num)]
      exact ((K.apply_one (ψ y).2).symm.trans (by rw [← h1]))
    · refine Eq.trans ?_ (K.eq_fst (ψ y).1 h2).symm
      split_ifs
      · rfl
      · exact congrArg φ ((q.2 _ h2).trans (p.2 _ h2).symm)
  have key (s : I) (t : I^(Fin n)) (hs : s = 0 ∨ s = 1 ∨ t ∈ Cube.boundary (Fin n)) :
      γ (ψ.symm (s, t)) = if (s : ℝ) ≤ 1 / 2 then p t else q t := by
    have hm : ψ.symm (s, t) ∈ Cube.boundary (Fin (n + 1)) := by
      rw [← TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff]
      rw [TauCeti.Cube.mem_prodBoundary_iff, or_assoc]
      change (ψ (ψ.symm (s, t))).1 = 0 ∨ (ψ (ψ.symm (s, t))).1 = 1 ∨ (ψ (ψ.symm (s, t))).2 ∈ _
      rwa [ψ.apply_symm_apply]
    refine (hγ ⟨_, hm⟩).trans ?_
    change (if ((ψ (ψ.symm (s, t))).1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ψ.apply_symm_apply]
  refine ⟨⟨⟨γ.comp ψ.symm.toContinuousMap, fun t ↦ ?_, fun t ↦ ?_⟩, fun s t ht ↦ ?_⟩⟩
  · exact (key 0 t (.inl rfl)).trans (ite_eq_left (by norm_num))
  · exact (key 1 t (.inr (.inl rfl))).trans (ite_eq_right (by norm_num))
  · refine (key s t (.inr (.inr ht))).trans ?_
    split_ifs
    · rfl
    · exact (q.2 t ht).trans (p.2 t ht).symm

theorem bijective_map (hφ : CubeCompression n φ) (hφ' : CubeCompression (n + 1) φ) {e : E}
    {e' : E'} (he : φ e = e') : Function.Bijective (HomotopyGroup.map (N := Fin n) φ he) :=
  ⟨hφ'.injective_map he, hφ.surjective_map he⟩

end CubeCompression

end AtlasOfSpheres

namespace ContinuousMap.IsNConnected

open AtlasOfSpheres TauCeti TauCeti.MappingCylinder

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] {φ : C(E, E')} {m : ℕ}

/-- A map that reaches every path component compresses `0`-cubes. -/
theorem cubeCompression_zero (hφ : ∀ y : E', ∃ x, Joined (φ x) y) : CubeCompression 0 φ := by
  intro β α _
  obtain ⟨x, ⟨γ⟩⟩ := hφ (β default)
  let H : C(I × I^(Fin 0), E') := γ.symm.toContinuousMap.comp ContinuousMap.fst
  refine ⟨ContinuousMap.const (I^(Fin 0)) x, fun y ↦ y.2.choose.elim0, ⟨⟨⟨H, fun t ↦ ?_, fun t ↦ ?_⟩,
    fun _ _ hy ↦ hy.choose.elim0⟩⟩⟩
  · change γ.symm 0 = β t
    rw [γ.symm.source, Subsingleton.elim t default]
  · change γ.symm 1 = φ x
    exact γ.symm.target

/-- **An `m`-connected map compresses `n`-cubes for `n ≤ m`.** -/
theorem cubeCompression (hφ : φ.IsNConnected m) {n : ℕ} (hn : n ≤ m) : CubeCompression n φ := by
  rcases n with _ | k
  · exact cubeCompression_zero hφ.exists_joined
  intro β α hαβ
  -- the homotopy of the boundary through the cylinder, from the base to the bottom face
  let Hb : C(I × Cube.boundary (Fin (k + 1)), MappingCylinder φ) :=
    (mkCyl φ).comp ⟨fun z ↦ (σ z.1, α z.2), by fun_prop⟩
  have hbd := @hasHomotopyExtensionProperty_cubeBoundary (Fin (k + 1)) _
  obtain ⟨G, hG₀, hG⟩ := hbd.exists_extension_of_isClosed hbd.isClosed ((mkBase φ).comp β) Hb
    fun a ↦ by
      change mkCyl φ (σ 0, α a) = mkBase φ (β a)
      rw [unitInterval.symm_zero, mkCyl_one, hαβ]
  have hG₁ (y : Cube.boundary (Fin (k + 1))) : G (1, y) = incl φ (α y) := by
    rw [hG 1 y]
    change mkCyl φ (σ 1, α y) = _
    rw [unitInterval.symm_one, incl_apply]
  -- the cube at the end of this homotopy, read on the ball of the sup norm
  let c := cubeHomeomorphClosedBall (Fin (k + 1))
  let g : C(closedBall (0 : Fin (k + 1) → ℝ) 1, TopCat.of (MappingCylinder φ)) :=
    ⟨fun x ↦ G (1, c.symm x), by fun_prop⟩
  have hc (x : closedBall (0 : Fin (k + 1) → ℝ) 1) (hx : (x : Fin (k + 1) → ℝ) ∈ sphere 0 1) :
      c.symm x ∈ Cube.boundary (Fin (k + 1)) := by
    rw [← norm_cubeHomeomorphClosedBall_eq_one_iff, c.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 hx
  obtain ⟨g', ⟨K⟩, hg'⟩ := exists_homotopicRel_range_subset_of_subsingleton
    (B := range (incl φ))
    (fun b ↦ hφ.subsingleton_relHomotopyGroup_mappingCylinder (Fin k) (by simpa using hn) b) g
    fun x hx ↦ ⟨α ⟨_, hc x hx⟩, (hG₁ ⟨_, hc x hx⟩).symm⟩
  -- the compressed cube, read in `E`
  let ψ := inclHomeomorph φ
  let F : C(I^(Fin (k + 1)), E) := ψ.symm.toContinuousMap.comp
    ⟨fun t ↦ (⟨g' (c t), hg' (mem_range_self _)⟩ : range (incl φ)), by fun_prop⟩
  have hF (t : I^(Fin (k + 1))) : incl φ (F t) = g' (c t) := by
    rw [← inclHomeomorph_apply_coe]
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨g' (c t), hg' (mem_range_self _)⟩)
  have hcb (y : Cube.boundary (Fin (k + 1))) : (c y : Fin (k + 1) → ℝ) ∈ sphere 0 1 :=
    mem_sphere_zero_iff_norm.2 ((norm_cubeHomeomorphClosedBall_eq_one_iff _).2 y.2)
  refine ⟨F, fun y ↦ ?_, ?_⟩
  · apply (isClosedEmbedding_incl (f := φ)).injective
    rw [hF, ← K.eq_snd 0 (hcb y), K.apply_zero]
    change G (1, c.symm (c y)) = _
    rw [c.symm_apply_apply, hG₁]
  · -- first along `G`, then along the compression, both projected to `E'`
    have h1 : β.HomotopicRel ((proj φ).comp ⟨fun t ↦ G (1, t), by fun_prop⟩)
        (Cube.boundary (Fin (k + 1))) :=
      ⟨⟨⟨(proj φ).comp G, fun t ↦ by
          change proj φ (G (0, t)) = β t
          rw [hG₀]; rfl, fun t ↦ rfl⟩, fun s t ht ↦ by
        change proj φ (G (s, t)) = β t
        rw [hG s ⟨t, ht⟩]
        change proj φ (mkCyl φ (σ s, α ⟨t, ht⟩)) = β t
        rw [proj_mkCyl]
        exact hαβ ⟨t, ht⟩⟩⟩
    have h2 : ((proj φ).comp ⟨fun t ↦ G (1, t), by fun_prop⟩ : C(I^(Fin (k + 1)), E')).HomotopicRel
        (φ.comp F) (Cube.boundary (Fin (k + 1))) :=
      ⟨⟨⟨⟨fun z ↦ proj φ (K (z.1, c z.2)), by fun_prop⟩, fun t ↦ by
          change proj φ (K (0, c t)) = proj φ (G (1, t))
          rw [K.apply_zero]
          change proj φ (G (1, c.symm (c t))) = _
          rw [c.symm_apply_apply], fun t ↦ by
          change proj φ (K (1, c t)) = φ (F t)
          rw [K.apply_one, ← hF]; rfl⟩, fun s t ht ↦ by
        change proj φ (K (s, c t)) = proj φ (G (1, t))
        rw [K.eq_fst s (hcb ⟨t, ht⟩)]
        change proj φ (G (1, c.symm (c t))) = _
        rw [c.symm_apply_apply]⟩⟩
    exact h1.trans h2

end ContinuousMap.IsNConnected
