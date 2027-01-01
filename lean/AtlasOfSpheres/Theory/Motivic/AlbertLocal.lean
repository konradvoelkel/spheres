import AtlasOfSpheres.Theory.Motivic.AlbertGenerate

/-!
# The root elements generate the automorphisms of the split Albert algebra over a local ring

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `H_eq_top`: *over a commutative local ring every automorphism of the split Albert algebra lies in
  the Chevalley group of `albertDatum`.*

## The proof

Let `g` be an automorphism. Elements of the group move the point `g E₀` of the plane to `E₀`, and
then the point `g E₁` of the polar line to `E₁`, so one may assume that `g` fixes the three
diagonal idempotents. Then `g` acts on each of the three octonions. By `redA`, ..., `redG` one may
assume, one vector after the other, that `g` fixes `e_b` and `e_a` in the entry `0`, `e_a` and
`e_b` in the entry `1`, and the vectors `v₀`, `v₁`, `v₂` in the entry `0`. That each vector
satisfies the conditions of its step follows from the norm and the products. The products of the
seven vectors span the algebra, so `g = 1`.

## Generality

Every commutative local ring, `2` and `3` invertible or not.

## References

None was read for this file.
-/

universe u

open TauCeti Matrix AtlasOfSpheres.Sparse AtlasOfSpheres.AlbertF4 AtlasOfSpheres.Chevalley

namespace AtlasOfSpheres.OP2.RootGroup

noncomputable section

variable {A : Type u} [CommRing A]

/-- The coordinates of a product, one by one. -/
lemma pr_apply {y z w : Fin 8 → A} (h : RootGroup.pr y z = w) (i : Fin 8) : ![y 1 * z 1 +
    (y 5 * z 2 + y 6 * z 3 + y 7 * z 4), y 0 * z 0 + (y 2 * z 5 + y 3 * z 6 + y 4 * z 7),
    -(y 0 * z 2 + z 1 * y 2 - (y 6 * z 7 - y 7 * z 6)),
    -(y 0 * z 3 + z 1 * y 3 - (y 7 * z 5 - y 5 * z 7)),
    -(y 0 * z 4 + z 1 * y 4 - (y 5 * z 6 - y 6 * z 5)),
    -(z 0 * y 5 + y 1 * z 5 + (y 3 * z 4 - y 4 * z 3)),
    -(z 0 * y 6 + y 1 * z 6 + (y 4 * z 2 - y 2 * z 4)),
    -(z 0 * y 7 + y 1 * z 7 + (y 2 * z 3 - y 3 * z 2))] i = w i := by
  rw [← h, pr_eq]

/-- Two products of basis vectors. -/
macro "prs" : tactic => `(tactic| (
  rw [pr_eq]; funext j; fin_cases j <;> simp))

/-- An automorphism that fixes the idempotents and seven basis octonions is the identity. -/
lemma eq_one {g : F4 A} (hg : Fixes [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (0, 4)] g) :
    g = 1 := by
  have f (p) (hp : p ∈ [((0 : Fin 3), (0 : Fin 8)), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3),
      (0, 4)]) : Fx g p.1 (Pi.single p.2 1) := hg.2 p hp
  have a0 : Fx g 0 (Pi.single 0 1) := f (0, 0) (by decide)
  have a1 : Fx g 0 (Pi.single 1 1) := f (0, 1) (by decide)
  have a2 : Fx g 0 (Pi.single 2 1) := f (0, 2) (by decide)
  have a3 : Fx g 0 (Pi.single 3 1) := f (0, 3) (by decide)
  have a4 : Fx g 0 (Pi.single 4 1) := f (0, 4) (by decide)
  have b0 : Fx g 1 (Pi.single 0 1) := f (1, 0) (by decide)
  have b1 : Fx g 1 (Pi.single 1 1) := f (1, 1) (by decide)
  have c0 : Fx g 2 (Pi.single 0 1) := Fx.pr 2 a1 b1 (by prs)
  have c1 : Fx g 2 (Pi.single 1 1) := Fx.pr 2 a0 b0 (by prs)
  have c2 : Fx g 2 (Pi.single 2 1) := Fx.neg (Fx.pr 2 a2 b1 (by prs))
  have c3 : Fx g 2 (Pi.single 3 1) := Fx.neg (Fx.pr 2 a3 b1 (by prs))
  have c4 : Fx g 2 (Pi.single 4 1) := Fx.neg (Fx.pr 2 a4 b1 (by prs))
  have b2 : Fx g 1 (Pi.single 2 1) := Fx.neg (Fx.pr 1 c2 a1 (by prs))
  have b3 : Fx g 1 (Pi.single 3 1) := Fx.neg (Fx.pr 1 c3 a1 (by prs))
  have b4 : Fx g 1 (Pi.single 4 1) := Fx.neg (Fx.pr 1 c4 a1 (by prs))
  have a5 : Fx g 0 (Pi.single 5 1) := Fx.neg (Fx.pr 0 b3 c4 (by prs))
  have a6 : Fx g 0 (Pi.single 6 1) := Fx.neg (Fx.pr 0 b4 c2 (by prs))
  have a7 : Fx g 0 (Pi.single 7 1) := Fx.neg (Fx.pr 0 b2 c3 (by prs))
  have b5 : Fx g 1 (Pi.single 5 1) := Fx.neg (Fx.pr 1 c3 a4 (by prs))
  have b6 : Fx g 1 (Pi.single 6 1) := Fx.neg (Fx.pr 1 c4 a2 (by prs))
  have b7 : Fx g 1 (Pi.single 7 1) := Fx.neg (Fx.pr 1 c2 a3 (by prs))
  have c5 : Fx g 2 (Pi.single 5 1) := Fx.neg (Fx.pr 2 a3 b4 (by prs))
  have c6 : Fx g 2 (Pi.single 6 1) := Fx.neg (Fx.pr 2 a4 b2 (by prs))
  have c7 : Fx g 2 (Pi.single 7 1) := Fx.neg (Fx.pr 2 a2 b3 (by prs))
  have all (e : Fin 3) (j : Fin 8) : Fx g e (Pi.single j 1) := by
    fin_cases e <;> fin_cases j <;> assumption
  refine F4.ext_map (RingHom.id A) fun x₀ ↦ ?_
  generalize OP2.map (RingHom.id A) x₀ = x
  change g.1 x = x
  have hx : x = (∑ i, x.diag i • E i) + ∑ e, ∑ j, octCrd (x.offDiag e) j • B (e, j) := by
    have d (i : Fin 3) : ∑ i', x.diag i' * (Pi.single i' 1 : Fin 3 → A) i = x.diag i := by
      fin_cases i <;> simp [Fin.sum_univ_three]
    refine (crd A).injective (crd_ext fun k ↦ ?_)
    rcases k with i | ⟨e, j⟩
    · simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      simp only [crd_inl]
      change _ = ∑ i', x.diag i' * (Pi.single i' 1 : Fin 3 → A) i + ∑ e, ∑ j : Fin 8, _ * (0 : A)
      simp only [d, mul_zero, Finset.sum_const_zero, add_zero]
    · simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      simp only [crd_inr]
      change _ = ∑ i', x.diag i' * octCrd (0 : Octonion A) j + _
      simp only [octCrd_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single e, Finset.sum_eq_single j]
      · simp [B, mk_offDiag_self, octCrd_ofCrd]
      · intro j' _ hj
        simp [B, mk_offDiag_self, octCrd_ofCrd, Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
      · intro e' _ he
        simp [B, mk_offDiag_ne _ (Ne.symm he), octCrd_zero]
      · simp
  conv_rhs => rw [hx]
  conv_lhs => rw [hx]
  simp only [map_add, map_sum, map_smul, hg.1]
  exact congrArg _ (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg _ (all e j))

lemma pr_fix {g : F4 A} (e : Fin 3) {y z y' z' w : Fin 8 → A}
    (hy : g.1 (mk 0 (e + 1) y) = mk 0 (e + 1) y') (hz : g.1 (mk 0 (e + 2) z) = mk 0 (e + 2) z')
    (h : RootGroup.pr y z = w) (hw : Fx g e w) : RootGroup.pr y' z' = w := by
  have := pr_of e hy hz
  rw [h, hw] at this
  exact (mk_injective this).symm

lemma Fx.zero (g : F4 A) (e : Fin 3) : Fx g e 0 := by
  have : mk (A := A) 0 e 0 = 0 := by
    refine AlbertAlgebra.ext rfl (funext fun k ↦ ?_)
    have z : ofCrd (0 : Fin 8 → A) = 0 := oct_ext rfl rfl (fun j ↦ by fin_cases j <;> rfl)
      fun j ↦ by fin_cases j <;> rfl
    change (Pi.single e (ofCrd 0) : Fin 3 → Octonion A) k = 0
    rw [z, Pi.single_zero]
    rfl
  rw [Fx, this, map_zero]

lemma Fx.neg' {g : F4 A} {e : Fin 3} {y : Fin 8 → A} (h : Fx g e y) : Fx g e (-y) := by
  rw [Fx, mk_neg, map_neg, h]

lemma Fixes.fx {L : List (Fin 3 × Fin 8)} {g : F4 A} (hg : Fixes L g) (e : Fin 3) (j : Fin 8)
    (h : (e, j) ∈ L) : Fx g e (Pi.single j 1) := hg.2 (e, j) h

lemma Fixes.nb {L : List (Fin 3 × Fin 8)} {g : F4 A} (hg : Fixes L g) {e : Fin 3}
    {y z y' z' : Fin 8 → A} (hy : g.1 (mk 0 e y) = mk 0 e y') (hz : g.1 (mk 0 e z) = mk 0 e z') :
    RootGroup.nb y' z' = RootGroup.nb y z := nb_eq_of hg.1 hy hz

/-! ## The seven steps, the last one first -/

lemma mem₆ {g : F4 A} (hg : Fixes [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3)] g) :
    g ∈ H A := by
  have a0 := hg.fx 0 0 (by decide)
  have a1 := hg.fx 0 1 (by decide)
  have a2 := hg.fx 0 2 (by decide)
  have a3 := hg.fx 0 3 (by decide)
  have b0 := hg.fx 1 0 (by decide)
  have b1 := hg.fx 1 1 (by decide)
  obtain ⟨y, hy⟩ := exists_block hg.1 0 (Pi.single 4 1)
  obtain ⟨x, hx⟩ := exists_block hg.1 1 (Pi.single 3 1)
  obtain ⟨u, hu⟩ := exists_block hg.1 0 (Pi.single 7 1)
  -- the vector `v₁` of the entry `1` is fixed
  have p0 := pr_apply (pr_fix (w := -Pi.single 3 1) 2 a0 hx (by prs) (Fx.pr 2 a3 b1 (by prs)))
  have p1 := pr_apply (pr_fix (w := 0) 2 a1 hx (by prs) (Fx.zero _ _))
  have hx3 : x = Pi.single 3 1 := by
    refine eq_single ⟨by simpa using p0 3, fun j hj ↦ ?_⟩
    fin_cases j
    · simpa using p0 1
    · simpa using p1 0
    · simpa using p0 2
    · exact absurd rfl hj
    · simpa using p0 4
    · simpa using p1 5
    · simpa using p1 6
    · simpa using p1 7
  subst hx3
  have q := pr_apply (pr_fix (w := -Pi.single 7 1) 2 hu b0 (by prs) (Fx.pr 2 a2 hx (by prs)))
  have u5 : u 5 = 0 := by simpa using q 5
  have u6 : u 6 = 0 := by simpa using q 6
  have u7 : u 7 = 1 := by simpa using q 7
  have r := pr_apply (pr_fix (w := 0) 2 hy b0 (by prs) (Fx.zero _ _))
  have y5 : y 5 = 0 := by simpa using r 5
  have y6 : y 6 = 0 := by simpa using r 6
  have y7 : y 7 = 0 := by simpa using r 7
  have y0 : y 0 = 0 := by simpa using r 1
  have y1 : y 1 = 0 := by simpa [nb_eq] using hg.nb hy a0
  have y4 : y 4 = 1 := by simpa [nb_eq, y5, y6, y7, y0, y1, u5, u6, u7] using hg.nb hy hu
  refine step hg (0, 4) hy (redG y4 ⟨y0, y1, y5, y6, y7⟩) fun g hg y hP hy ↦ ?_
  rw [eq_single hP] at hy
  rw [eq_one (hg.cons hy)]
  exact one_mem _

variable [IsLocalRing A]

lemma mem₅ {g : F4 A} (hg : Fixes [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2)] g) : g ∈ H A := by
  have a0 := hg.fx 0 0 (by decide)
  have a2 := hg.fx 0 2 (by decide)
  have b0 := hg.fx 1 0 (by decide)
  obtain ⟨y, hy⟩ := exists_block hg.1 0 (Pi.single 3 1)
  obtain ⟨z, hz⟩ := exists_block hg.1 0 (Pi.single 6 1)
  have r := pr_apply (pr_fix (w := 0) 2 hy b0 (by prs) (Fx.zero _ _))
  have y5 : y 5 = 0 := by simpa using r 5
  have y6 : y 6 = 0 := by simpa using r 6
  have y7 : y 7 = 0 := by simpa using r 7
  have y0 : y 0 = 0 := by simpa using r 1
  have y1 : y 1 = 0 := by simpa [nb_eq] using hg.nb hy a0
  have z5 : z 5 = 0 := by simpa [nb_eq] using hg.nb hz a2
  have u : y 3 * z 6 + y 4 * z 7 = 1 := by
    have := hg.nb hy hz
    simp [nb_eq, y5, y6, y7, y0, y1, z5] at this
    linear_combination -this
  have h : IsUnit (y 3) ∨ IsUnit (y 4) :=
    (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (u ▸ isUnit_one)).imp
      isUnit_of_mul_isUnit_left isUnit_of_mul_isUnit_left
  refine step hg (0, 3) hy (redF h ⟨y0, y1, y5, y6, y7⟩) fun g hg y hP hy ↦ ?_
  rw [eq_single hP] at hy
  exact mem₆ (hg.cons hy)

lemma mem₄ {g : F4 A} (hg : Fixes [(0, 0), (0, 1), (1, 0), (1, 1)] g) : g ∈ H A := by
  have a0 := hg.fx 0 0 (by decide)
  have b0 := hg.fx 1 0 (by decide)
  obtain ⟨y, hy⟩ := exists_block hg.1 0 (Pi.single 2 1)
  obtain ⟨z, hz⟩ := exists_block hg.1 0 (Pi.single 5 1)
  have r := pr_apply (pr_fix (w := 0) 2 hy b0 (by prs) (Fx.zero _ _))
  have y5 : y 5 = 0 := by simpa using r 5
  have y6 : y 6 = 0 := by simpa using r 6
  have y7 : y 7 = 0 := by simpa using r 7
  have y0 : y 0 = 0 := by simpa using r 1
  have y1 : y 1 = 0 := by simpa [nb_eq] using hg.nb hy a0
  have h : IsUnit (y 2) ∨ IsUnit (y 3) ∨ IsUnit (y 4) := by
    obtain ⟨j, hj⟩ := exists_unit (hg.nb hy hz ▸ by simp [nb_eq] : IsUnit (nb y z))
    fin_cases j <;> simp_all
  refine step hg (0, 2) hy (redE h ⟨y0, y1, y5, y6, y7⟩) fun g hg y hP hy ↦ ?_
  rw [eq_single hP] at hy
  exact mem₅ (hg.cons hy)

lemma mem₃ {g : F4 A} (hg : Fixes [(0, 0), (0, 1), (1, 0)] g) : g ∈ H A := by
  have a0 := hg.fx 0 0 (by decide)
  have b0 := hg.fx 1 0 (by decide)
  obtain ⟨y, hy⟩ := exists_block hg.1 1 (Pi.single 1 1)
  have r := pr_apply (pr_fix (w := 0) 2 a0 hy (by prs) (Fx.zero _ _))
  have y0 : y 0 = 0 := by simpa using r 1
  have y2 : y 2 = 0 := by simpa using r 2
  have y3 : y 3 = 0 := by simpa using r 3
  have y4 : y 4 = 0 := by simpa using r 4
  have y1 : y 1 = 1 := by simpa [nb_eq] using hg.nb hy b0
  refine step hg (1, 1) hy (redD y1 ⟨y0, y2, y3, y4⟩) fun g hg y hP hy ↦ ?_
  rw [eq_single hP] at hy
  exact mem₄ (hg.cons hy)

lemma mem₂ {g : F4 A} (hg : Fixes [(0, 0), (0, 1)] g) : g ∈ H A := by
  have a1 := hg.fx 0 1 (by decide)
  obtain ⟨y, hy⟩ := exists_block hg.1 1 (Pi.single 0 1)
  obtain ⟨z, hz⟩ := exists_block hg.1 1 (Pi.single 1 1)
  have r := pr_apply (pr_fix (w := 0) 2 a1 hy (by prs) (Fx.zero _ _))
  have y1 : y 1 = 0 := by simpa using r 0
  have y5 : y 5 = 0 := by simpa using r 5
  have y6 : y 6 = 0 := by simpa using r 6
  have y7 : y 7 = 0 := by simpa using r 7
  have h : IsUnit (y 0) ∨ IsUnit (y 2) ∨ IsUnit (y 3) ∨ IsUnit (y 4) := by
    obtain ⟨j, hj⟩ := exists_unit (hg.nb hy hz ▸ by simp [nb_eq] : IsUnit (nb y z))
    fin_cases j <;> simp_all
  refine step hg (1, 0) hy (redC h ⟨y1, y5, y6, y7⟩) fun g hg y hP hy ↦ ?_
  rw [eq_single hP] at hy
  exact mem₃ (hg.cons hy)

lemma mem₁ {g : F4 A} (hg : Fixes [(0, 1)] g) : g ∈ H A := by
  have a1 := hg.fx 0 1 (by decide)
  obtain ⟨y, hy⟩ := exists_block hg.1 0 (Pi.single 0 1)
  have y0 : y 0 = 1 := by simpa [nb_eq] using hg.nb hy a1
  refine step hg (0, 0) hy (redB y0) fun g hg y hP hy ↦ ?_
  have hn := norm_eq_of hg.1 hy
  have hy1 : y = Pi.single 0 1 := by
    refine eq_single ⟨hP.1, fun j hj ↦ ?_⟩
    by_cases c : j = 1
    · subst c
      simpa [Octonion.norm_def, ofCrd, hP.1, hP.2, dotProduct, Fin.sum_univ_three] using hn
    · exact hP.2 j hj c
  rw [hy1] at hy
  refine mem₂ ⟨hg.1, fun p hp ↦ (hg.cons hy).2 p ?_⟩
  simp only [List.mem_cons, List.cons_append, List.nil_append] at hp ⊢
  tauto

lemma mem₀ {g : F4 A} (hg : Fixes [] g) : g ∈ H A := by
  obtain ⟨y, hy⟩ := exists_block hg.1 0 (Pi.single 1 1)
  obtain ⟨z, hz⟩ := exists_block hg.1 0 (Pi.single 0 1)
  have u : IsUnit (nb y z) := by
    rw [hg.nb hy hz]
    simp [nb_eq]
  refine step hg (0, 1) hy (redA (exists_unit u)) fun g hg y hP hy ↦ ?_
  have hn := norm_eq_of hg.1 hy
  have hy1 : y = Pi.single 1 1 := by
    refine eq_single ⟨hP.1, fun j hj ↦ ?_⟩
    by_cases c : j = 0
    · subst c
      simpa [Octonion.norm_def, ofCrd, hP.1, hP.2, dotProduct, Fin.sum_univ_three] using hn
    · exact hP.2 j c hj
  rw [hy1] at hy
  exact mem₁ (hg.cons hy)

/-- *Over a local ring every automorphism of the split Albert algebra lies in the group.* -/
theorem H_eq_top : H A = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  have left {g h : F4 A} (hh : h ∈ H A) (k : h * g ∈ H A) : g ∈ H A := by
    rw [← inv_mul_cancel_left h g]
    exact mul_mem (inv_mem hh) k
  have r0 : IsRankOne (E (A := A) 0) := by
    refine ⟨by simp [E], fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [E, Octonion.norm_def]
  have r1 : IsRankOne (E (A := A) 1) := by
    refine ⟨by simp [E], fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [E, Octonion.norm_def]
  obtain ⟨h, hh, e⟩ := plane (F4.isRankOne g.2 r0)
  refine left hh ?_
  rw [← F4.mul_apply] at e
  generalize h * g = g at e
  have hc : cross (baseE A) (E 1) = 1 - baseE A - E 1 := by
    rw [baseE_eq, one_eq, show (E 0 + E 1 + E 2 : AlbertAlgebra A) - E 0 - E 1 = E 2 by abel]
    refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · rw [cross_diag]
      fin_cases k <;> simp [E, normB_zero_left]
    · rw [cross_offDiag]
      simp [E]
  obtain ⟨h, hh, e0, e1⟩ := line (F4.isRankOne g.2 r1) (onLine_of_cross (by
    have k := congrArg g.1 hc
    rwa [F4.map_cross g.2, map_sub, map_sub, g.2.1, baseE_eq, e, ← baseE_eq] at k))
  refine left hh (mem₀ ⟨fun i ↦ ?_, by simp⟩)
  have e0 : (h * g).1 (E 0) = E 0 := by rw [F4.mul_apply, e, e0]
  rw [← F4.mul_apply] at e1
  fin_cases i
  · exact e0
  · exact e1
  · have k := (h * g).2.1
    rw [one_eq, map_add, map_add, e0, e1] at k
    exact add_left_cancel k

end

end AtlasOfSpheres.OP2.RootGroup
