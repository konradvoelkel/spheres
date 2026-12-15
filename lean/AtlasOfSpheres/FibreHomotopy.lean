import AtlasOfSpheres.EquivariantHomotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# The homotopy fibre of a retraction, on homotopy groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a retraction `r : E ⟶ B` with a based section `s`, the homotopy fibre of `r` (pairs of a point
`e` and a path from `r e` to the base point) has homotopy groups that inject into those of `E`
(`RetractFibre.map_injective`). A null homotopy of the component in `E` is pushed into the path; the
rest is a family of loops in `B`, contracted with the section.
-/

open unitInterval Topology
open scoped Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

namespace RetractFibre

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (r : C(E, B)) (s : C(B, E))
  (hrs : ∀ b, r (s b) = b) {e₀ : E} {b₀ : B} (hr : r e₀ = b₀) (hs : s b₀ = e₀)

/-- The homotopy fibre. -/
abbrev Fibre (r : C(E, B)) (b₀ : B) : Type _ := {q : C(I, B) × E // q.1 0 = r q.2 ∧ q.1 1 = b₀}

/-- The base point of the homotopy fibre. -/
def pt : Fibre r b₀ := ⟨(ContinuousMap.const _ b₀, e₀), hr.symm, rfl⟩

/-- The projection to the total space. -/
def proj : C(Fibre r b₀, E) := ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtypeVal⟩

variable {N : Type*} (γ : GenLoop N (Fibre r b₀) (pt r hr)) (H : C(I × (N → I), E))
  (h₀ : ∀ x, H (0, x) = (γ x).1.2) (h₁ : ∀ x, H (1, x) = e₀)
  (hb : ∀ t, ∀ x ∈ Cube.boundary N, H (t, x) = e₀)

/-- The path on `[-1, 1]`: the null homotopy backwards, then the path of the point. -/
def longPath (p : (N → I) × ℝ) : B :=
  if p.2 ≤ 0 then r (H (Set.projIcc 0 1 zero_le_one (-p.2), p.1))
  else (γ p.1).1.1 (Set.projIcc 0 1 zero_le_one p.2)

include h₀ in
lemma continuous_longPath : Continuous (longPath r hr γ H) := by
  refine Continuous.if_le (by fun_prop) ?_ continuous_snd continuous_const fun p hp ↦ ?_
  · have h : Continuous fun p : (N → I) × ℝ ↦ (γ p.1).1.1 :=
      (continuous_fst.comp continuous_subtypeVal).comp (γ.1.continuous.comp continuous_fst)
    exact h.eval (continuous_projIcc.comp continuous_snd)
  · rw [hp, neg_zero, Set.projIcc_left]
    exact (congrArg r (h₀ p.1)).trans (γ p.1).2.1.symm

lemma longPath_one (x : N → I) : longPath r hr γ H (x, 1) = b₀ := by
  rw [longPath, ite_eq_right (by norm_num), Set.projIcc_right]
  exact (γ x).2.2

lemma longPath_neg (x : N → I) (t : I) : longPath r hr γ H (x, -(t : ℝ)) = r (H (t, x)) := by
  rw [longPath, ite_eq_left (by simpa using t.2.1), neg_neg, Set.projIcc_val]

include h₀ in
lemma longPath_nonneg (x : N → I) (t : I) : longPath r hr γ H (x, t) = (γ x).1.1 t := by
  rw [longPath]
  split_ifs with h
  · obtain rfl : t = 0 := Subtype.ext (le_antisymm h t.2.1)
    rw [show -((0 : I) : ℝ) = 0 by simp, Set.projIcc_left]
    exact (congrArg r (h₀ x)).trans (γ x).2.1.symm
  · rw [Set.projIcc_val]

include hb in
lemma longPath_boundary (x : N → I) (hx : x ∈ Cube.boundary N) (c : ℝ) :
    longPath r hr γ H (x, c) = b₀ := by
  rw [longPath]
  split_ifs
  · rw [hb _ x hx, hr]
  · rw [GenLoop.boundary γ x hx]; rfl

/-- The point of the homotopy fibre over `e` with the path from the parameter `c` on. -/
def tail (e : C(I × (N → I), E)) (c : C(I, ℝ)) (hL : Continuous (longPath r hr γ H))
    (he : ∀ q, r (e q) = longPath r hr γ H (q.2, c q.1)) :
    C(I × (N → I), Fibre r b₀) where
  toFun q := ⟨(⟨fun u ↦ longPath r hr γ H (q.2, c q.1 + u * (1 - c q.1)), by fun_prop⟩, e q), by
    constructor
    · change longPath r hr γ H (q.2, c q.1 + ((0 : I) : ℝ) * (1 - c q.1)) = _
      rw [he, Set.Icc.coe_zero, zero_mul, add_zero]
    · change longPath r hr γ H (q.2, c q.1 + ((1 : I) : ℝ) * (1 - c q.1)) = _
      rw [Set.Icc.coe_one, one_mul, add_sub_cancel]
      exact longPath_one r hr γ H q.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ e.continuous) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact hL.comp (by fun_prop)

include hrs hs h₀ h₁ hb in
/-- A null homotopy of the component in the total space gives one in the homotopy fibre. -/
theorem homotopic_const : GenLoop.Homotopic γ GenLoop.const := by
  have hL := continuous_longPath r hr γ H h₀
  let c₁ : C(I, ℝ) := ⟨fun t ↦ -(t : ℝ), by fun_prop⟩
  let c₂ : C(I, ℝ) := ⟨fun t ↦ 2 * (t : ℝ) - 1, by fun_prop⟩
  let G₁ := tail r hr γ H H c₁ hL fun q ↦ (longPath_neg r hr γ H q.2 q.1).symm
  let G₂ := tail r hr γ H (s.comp ⟨fun q ↦ longPath r hr γ H (q.2, c₂ q.1), by fun_prop⟩) c₂ hL
    fun q ↦ hrs _
  let g : C(N → I, Fibre r b₀) := ⟨fun x ↦ G₁ (1, x), by fun_prop⟩
  have e₁ : ContinuousMap.HomotopicRel γ.1 g (Cube.boundary N) := ⟨
    { toFun := G₁
      map_zero_left := fun x ↦ by
        refine Subtype.ext (Prod.ext (ContinuousMap.ext fun u ↦ ?_) (h₀ x))
        change longPath r hr γ H (x, -((0 : I) : ℝ) + u * (1 - -((0 : I) : ℝ))) = _
        rw [show -((0 : I) : ℝ) + u * (1 - -((0 : I) : ℝ)) = u by simp]
        exact longPath_nonneg r hr γ H h₀ x u
      map_one_left := fun x ↦ rfl
      prop' := fun t x hx ↦ by
        refine (?_ : _ = pt r hr).trans (GenLoop.boundary γ x hx).symm
        exact Subtype.ext (Prod.ext (ContinuousMap.ext fun u ↦
          longPath_boundary r hr γ H hb x hx _) (hb t x hx)) }⟩
  have e₂ : ContinuousMap.HomotopicRel g (GenLoop.const (N := N) (x := pt r hr)).1
      (Cube.boundary N) := ⟨
    { toFun := G₂
      map_zero_left := fun x ↦ by
        refine Subtype.ext (Prod.ext (ContinuousMap.ext fun u ↦ ?_) ?_)
        · change longPath r hr γ H
            (x, (2 * ((0 : I) : ℝ) - 1) + u * (1 - (2 * ((0 : I) : ℝ) - 1))) =
            longPath r hr γ H (x, -((1 : I) : ℝ) + u * (1 - -((1 : I) : ℝ)))
          norm_num
        · change s (longPath r hr γ H (x, 2 * ((0 : I) : ℝ) - 1)) = H (1, x)
          rw [show 2 * ((0 : I) : ℝ) - 1 = -((1 : I) : ℝ) by norm_num, longPath_neg, h₁, hr, hs]
      map_one_left := fun x ↦ by
        have h (u : ℝ) : longPath r hr γ H (x, (2 * ((1 : I) : ℝ) - 1) +
            u * (1 - (2 * ((1 : I) : ℝ) - 1))) = b₀ := by
          rw [show (2 * ((1 : I) : ℝ) - 1) + u * (1 - (2 * ((1 : I) : ℝ) - 1)) = 1 by norm_num]
          exact longPath_one r hr γ H x
        refine Subtype.ext (Prod.ext (ContinuousMap.ext fun u ↦ h u) ?_)
        change s (longPath r hr γ H (x, 2 * ((1 : I) : ℝ) - 1)) = e₀
        rw [show 2 * ((1 : I) : ℝ) - 1 = 1 by norm_num, longPath_one, hs]
      prop' := fun t x hx ↦ by
        refine Eq.trans (b := pt r hr) ?_ (Eq.symm ?_)
        · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun u ↦
            longPath_boundary r hr γ H hb x hx _) ?_)
          exact (congrArg s (longPath_boundary r hr γ H hb x hx _)).trans hs
        · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun u ↦
            longPath_boundary r hr γ H hb x hx _) (hb 1 x hx)) }⟩
  exact e₁.trans e₂

include hrs hs in
/-- **The homotopy groups of the homotopy fibre of a retraction inject into those of the total
space.** -/
theorem map_injective [DecidableEq N] [Nonempty N] :
    Function.Injective (HomotopyGroup.mapHom (N := N) (x := pt r hr) (y := e₀) (proj r) rfl) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  induction a using Quotient.inductionOn with | h γ
  have h : HomotopyGroup.map (N := N) (proj r) (rfl : proj r (pt r hr) = e₀) ⟦γ⟧ =
      ⟦GenLoop.const⟧ := ha.trans HomotopyGroup.one_def
  obtain ⟨H⟩ := Quotient.exact h
  refine (Quotient.sound (homotopic_const r s hrs hr hs γ H.toContinuousMap ?_ ?_ ?_)).trans
    HomotopyGroup.one_def.symm
  · exact fun x ↦ H.apply_zero x
  · exact fun x ↦ H.apply_one x
  · intro t x hx
    refine (H.eq_fst t hx).trans ?_
    exact congrArg (fun q : Fibre r b₀ ↦ q.1.2) (GenLoop.boundary γ x hx)

end RetractFibre

end AtlasOfSpheres

end
