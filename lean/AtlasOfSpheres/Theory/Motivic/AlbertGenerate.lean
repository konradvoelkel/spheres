import AtlasOfSpheres.Theory.Motivic.AlbertReduce

/-!
# Automorphisms of the split Albert algebra that fix the diagonal idempotents

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `exists_block`: an automorphism that fixes the three diagonal idempotents preserves each of the
  three octonions. `nb_eq_of`, `norm_eq_of`, `pr_of`: it preserves their norms and the products
  `pr` of two of them, which lie in the third one.
* `plane`, `line`: over a local ring the Chevalley group `H A` acts transitively on the points of
  the plane, and the stabilizer of the base point on the points of its polar line.
* `step`: one step of the elimination in `AlbertLocal.lean`.

## Generality

Every commutative ring; local rings for the transitivity. `2` and `3` may be invertible or not.

## References

None was read for this file.
-/

universe u

open TauCeti Matrix AtlasOfSpheres.Sparse AtlasOfSpheres.AlbertF4 AtlasOfSpheres.Chevalley

namespace AtlasOfSpheres.OP2.RootGroup

noncomputable section

variable {A : Type u} [CommRing A]

/-! ## Automorphisms that fix the diagonal idempotents -/

lemma mk_eq (x : AlbertAlgebra A) {e : Fin 3} (h : ∀ e', e' ≠ e → x.offDiag e' = 0) :
    x = mk x.diag e (octCrd (x.offDiag e)) := by
  refine AlbertAlgebra.ext rfl (funext fun e' ↦ ?_)
  by_cases c : e' = e
  · subst c
    rw [mk_offDiag_self, ofCrd_octCrd]
  · rw [mk_offDiag_ne _ c, h e' c]

lemma mk_injective {d : Fin 3 → A} {e : Fin 3} {y y' : Fin 8 → A} (h : mk d e y = mk d e y') :
    y = y' := by
  have := congrArg (fun x ↦ octCrd (x.offDiag e)) h
  simpa only [mk_offDiag_self, octCrd_ofCrd] using this

lemma normB_zero_left (z : Octonion A) : normB 0 z = 0 := by simp [normB]

lemma normB_zero_right (z : Octonion A) : normB z 0 = 0 := by simp [normB]

lemma eq_mk {x : AlbertAlgebra A} {e : Fin 3} (h₁ : cross (E (e + 1)) x = 0)
    (h₂ : cross (E (e + 2)) x = 0) : x = mk 0 e (octCrd (x.offDiag e)) := by
  have d₁ (i) := congrFun (congrArg AlbertAlgebra.diag h₁) i
  have d₂ (i) := congrFun (congrArg AlbertAlgebra.diag h₂) i
  have o₁ := congrFun (congrArg AlbertAlgebra.offDiag h₁) (e + 1)
  have o₂ := congrFun (congrArg AlbertAlgebra.offDiag h₂) (e + 2)
  simp only [cross_diag, cross_offDiag] at d₁ d₂ o₁ o₂
  have hd : x.diag = 0 := by
    have a := d₁ 0
    have b := d₁ 1
    have c := d₁ 2
    have a' := d₂ 0
    have b' := d₂ 1
    have c' := d₂ 2
    funext i
    fin_cases e <;> fin_cases i <;> simp_all [E, normB_zero_left]
  have h : ∀ e', e' ≠ e → x.offDiag e' = 0 := by
    intro e' he
    fin_cases e <;> fin_cases e' <;> simp_all [E]
  exact (mk_eq x h).trans (by rw [hd])

lemma cross_E_mk {e i : Fin 3} (h : i ≠ e) (y : Fin 8 → A) : cross (E i) (mk 0 e y) = 0 := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · rw [cross_diag]
    simp [E, mk, normB_zero_left]
  · rw [cross_offDiag]
    simp only [E, mk, Pi.zero_apply, zero_mul, mul_zero, map_zero, zero_smul, sub_zero, add_zero]
    by_cases c : k = e
    · subst c
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp [Pi.single_eq_of_ne c]

/-- An automorphism that fixes the diagonal idempotents and the basis octonions of the list. -/
def Fixes (L : List (Fin 3 × Fin 8)) (g : F4 A) : Prop :=
  (∀ i, g.1 (E i) = E i) ∧ ∀ p ∈ L, g.1 (B p) = B p

section Blocks

variable {g : F4 A} (hg : ∀ i, g.1 (E i) = E i)

include hg in
lemma exists_block (e : Fin 3) (y : Fin 8 → A) : ∃ y', g.1 (mk 0 e y) = mk 0 e y' := by
  have h (i) (hi : i ≠ e) : cross (E i) (g.1 (mk 0 e y)) = 0 := by
    have := F4.map_cross g.2 (E i) (mk 0 e y)
    rw [cross_E_mk hi, map_zero, hg] at this
    exact this.symm
  exact ⟨_, eq_mk (h _ (by fin_cases e <;> decide)) (h _ (by fin_cases e <;> decide))⟩

/-- The bilinear form of the norm, in coordinates. -/
def nb (y z : Fin 8 → A) : A := normB (ofCrd y) (ofCrd z)

lemma nb_eq (y z : Fin 8 → A) : nb y z = y 0 * z 1 + z 0 * y 1 -
    (y 2 * z 5 + y 3 * z 6 + y 4 * z 7) - (z 2 * y 5 + z 3 * y 6 + z 4 * y 7) := by
  simp [nb, normB, ofCrd, dotProduct, Fin.sum_univ_three]

/-- The product of the octonions in two entries, which lies in the third one, in coordinates. -/
def pr (y z : Fin 8 → A) : Fin 8 → A := octCrd (Octonion.conj (ofCrd y * ofCrd z))

lemma pr_eq (y z : Fin 8 → A) : pr y z = ![y 1 * z 1 + (y 5 * z 2 + y 6 * z 3 + y 7 * z 4),
    y 0 * z 0 + (y 2 * z 5 + y 3 * z 6 + y 4 * z 7),
    -(y 0 * z 2 + z 1 * y 2 - (y 6 * z 7 - y 7 * z 6)),
    -(y 0 * z 3 + z 1 * y 3 - (y 7 * z 5 - y 5 * z 7)),
    -(y 0 * z 4 + z 1 * y 4 - (y 5 * z 6 - y 6 * z 5)),
    -(z 0 * y 5 + y 1 * z 5 + (y 3 * z 4 - y 4 * z 3)),
    -(z 0 * y 6 + y 1 * z 6 + (y 4 * z 2 - y 2 * z 4)),
    -(z 0 * y 7 + y 1 * z 7 + (y 2 * z 3 - y 3 * z 2))] := by
  funext j
  fin_cases j <;>
    simp [pr, octCrd, ofCrd, dotProduct, Fin.sum_univ_three, cross_apply, vecHead, vecTail]
  all_goals ring

lemma cross_mk_self (e : Fin 3) (y z : Fin 8 → A) :
    cross (mk 0 e y) (mk 0 e z) = (-nb y z) • E e := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · rw [cross_diag]
    change 0 * 0 + 0 * 0 - _ = -nb y z * (Pi.single e 1 : Fin 3 → A) k
    by_cases c : k = e
    · subst c
      rw [mk_offDiag_self, mk_offDiag_self, Pi.single_eq_same, nb]
      ring
    · rw [mk_offDiag_ne _ c, mk_offDiag_ne _ c, Pi.single_eq_of_ne c, normB_zero_left]
      ring
  · rw [cross_offDiag]
    change _ + _ - (0 : A) • _ - (0 : A) • _ = -nb y z • (0 : Octonion A)
    have : (mk 0 e y).offDiag (k + 1) * (mk 0 e z).offDiag (k + 2) = 0 ∧
        (mk 0 e z).offDiag (k + 1) * (mk 0 e y).offDiag (k + 2) = 0 := by
      fin_cases e <;> fin_cases k <;> simp [mk]
    rw [this.1, this.2]
    simp

lemma cross_mk_mk (e : Fin 3) (y z : Fin 8 → A) :
    cross (mk 0 (e + 1) y) (mk 0 (e + 2) z) = mk 0 e (pr y z) := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · rw [cross_diag]
    change 0 * 0 + 0 * 0 - _ = (0 : A)
    fin_cases e <;> fin_cases k <;> simp [mk, normB_zero_left, normB_zero_right]
  · rw [cross_offDiag]
    change _ + _ - (0 : A) • _ - (0 : A) • _ = _
    by_cases c : k = e
    · subst c
      rw [mk_offDiag_self, mk_offDiag_self, mk_offDiag_self, pr, ofCrd_octCrd,
        mk_offDiag_ne 0 (by fin_cases k <;> decide), mk_offDiag_ne 0 (by fin_cases k <;> decide)]
      simp
    · rw [mk_offDiag_ne 0 c]
      fin_cases e <;> fin_cases k <;> simp [mk] at c ⊢

lemma sharp_mk (e : Fin 3) (y : Fin 8 → A) :
    sharp (mk 0 e y) = (-Octonion.norm (ofCrd y)) • E e := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · change 0 * 0 - Octonion.norm _ = -Octonion.norm (ofCrd y) * (Pi.single e 1 : Fin 3 → A) k
    by_cases c : k = e
    · subst c
      rw [mk_offDiag_self, Pi.single_eq_same]
      ring
    · rw [mk_offDiag_ne _ c, Pi.single_eq_of_ne c]
      simp [Octonion.norm_def]
  · change Octonion.conj _ - (0 : A) • _ = -Octonion.norm (ofCrd y) • (0 : Octonion A)
    have : (mk 0 e y).offDiag (k + 1) * (mk 0 e y).offDiag (k + 2) = 0 := by
      fin_cases e <;> fin_cases k <;> simp [mk]
    rw [this]
    simp

lemma smul_E_injective {a b : A} {e : Fin 3} (h : a • E e = b • E (A := A) e) : a = b := by
  have h : a * (Pi.single e 1 : Fin 3 → A) e = b * (Pi.single e 1 : Fin 3 → A) e :=
    congrFun (congrArg AlbertAlgebra.diag h) e
  simpa using h

include hg in
lemma nb_eq_of {e : Fin 3} {y z y' z' : Fin 8 → A} (hy : g.1 (mk 0 e y) = mk 0 e y')
    (hz : g.1 (mk 0 e z) = mk 0 e z') : nb y' z' = nb y z := by
  have h := F4.map_cross g.2 (mk 0 e y) (mk 0 e z)
  rw [hy, hz, cross_mk_self, cross_mk_self, map_smul, hg] at h
  exact neg_injective (smul_E_injective h).symm

include hg in
lemma norm_eq_of {e : Fin 3} {y y' : Fin 8 → A} (hy : g.1 (mk 0 e y) = mk 0 e y') :
    Octonion.norm (ofCrd y') = Octonion.norm (ofCrd y) := by
  have h := g.2.2 (mk 0 e y)
  rw [hy, sharp_mk, sharp_mk, map_smul, hg] at h
  exact neg_injective (smul_E_injective h).symm

lemma pr_of (e : Fin 3) {y z y' z' : Fin 8 → A} (hy : g.1 (mk 0 (e + 1) y) = mk 0 (e + 1) y')
    (hz : g.1 (mk 0 (e + 2) z) = mk 0 (e + 2) z') :
    g.1 (mk 0 e (pr y z)) = mk 0 e (pr y' z') := by
  rw [← cross_mk_mk, F4.map_cross g.2, hy, hz, cross_mk_mk]

end Blocks

/-! ## Transitivity on the points of the plane and of the line, inside the group -/

lemma gUpper_mem (t : A) : gUpper t ∈ H A := rootAut_mem (.inl 2) t

lemma gLower_mem (t : A) : gLower t ∈ H A := rootAut_mem (.inr 2) t

lemma baseE_eq : baseE A = E 0 := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) rfl
  fin_cases i <;> rfl

lemma rot_E (i : Fin 3) : rot (E (A := A) i) = E (i + 1) := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · fin_cases i <;> fin_cases k <;> rfl
  · fin_cases k <;> rfl

lemma one_eq : (1 : AlbertAlgebra A) = E 0 + E 1 + E 2 := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · change (1 : A) = (Pi.single 0 1 : Fin 3 → A) k + (Pi.single 1 1 : Fin 3 → A) k +
      (Pi.single 2 1 : Fin 3 → A) k
    fin_cases k <;> simp
  · change (0 : Octonion A) = 0 + 0 + 0
    simp

/-- A linear decomposition of an element. -/
lemma split (x : AlbertAlgebra A) : x = mk x.diag 0 (octCrd (x.offDiag 0)) +
    (mk 0 1 (octCrd (x.offDiag 1)) + mk 0 2 (octCrd (x.offDiag 2))) := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · change x.diag k = x.diag k + (0 + 0)
    simp
  · change x.offDiag k = (mk x.diag 0 (octCrd (x.offDiag 0))).offDiag k +
      ((mk 0 1 (octCrd (x.offDiag 1))).offDiag k + (mk 0 2 (octCrd (x.offDiag 2))).offDiag k)
    fin_cases k <;> simp [mk, ofCrd_octCrd]

lemma rot_rot_mem : (gRot * gRot : F4 A) ∈ H A := mul_mem gRot_mem gRot_mem

lemma rot_rot_E : (gRot * gRot : F4 A).1 (E 1) = E 0 := by
  rw [F4.mul_apply, gRot_apply, gRot_apply, rot_E, rot_E]
  rfl

/-! ## The elimination -/

/-- The image of a basis octonion under an automorphism that fixes the diagonal idempotents. -/
lemma step {L : List (Fin 3 × Fin 8)} {g : F4 A} (hg : Fixes L g) (p : Fin 3 × Fin 8)
    {y : Fin 8 → A} (hy : g.1 (B p) = mk 0 p.1 y) {P : (Fin 8 → A) → Prop} (r : R L p.1 y P)
    (k : ∀ g' : F4 A, Fixes L g' → ∀ y', P y' → g'.1 (B p) = mk 0 p.1 y' → g' ∈ H A) :
    g ∈ H A := by
  obtain ⟨h, hh, y', py, e⟩ := r
  have := k (h * g) ⟨fun i ↦ by rw [F4.mul_apply, hg.1, hh.2.1],
    fun q hq ↦ by rw [F4.mul_apply, hg.2 q hq, hh.2.2 q hq]⟩ y' py (by rw [F4.mul_apply, hy, e])
  have e : g = h⁻¹ * (h * g) := (inv_mul_cancel_left h g).symm
  rw [e]
  exact mul_mem (inv_mem hh.1) this

lemma Fixes.cons {L : List (Fin 3 × Fin 8)} {g : F4 A} (hg : Fixes L g) {p : Fin 3 × Fin 8}
    (h : g.1 (B p) = B p) : Fixes (L ++ [p]) g :=
  ⟨hg.1, fun q hq ↦ by
    rcases List.mem_append.1 hq with hq | hq
    · exact hg.2 q hq
    · rw [List.mem_singleton.1 hq, h]⟩

lemma eq_single {y : Fin 8 → A} {i : Fin 8} (h : y i = 1 ∧ ∀ j, j ≠ i → y j = 0) :
    y = Pi.single i 1 := by
  funext j
  by_cases c : j = i
  · rw [c, h.1, Pi.single_eq_same]
  · rw [h.2 j c, Pi.single_eq_of_ne c]

section Local

variable [IsLocalRing A]

lemma isUnit_iff_residue (x : A) : IsUnit x ↔ IsLocalRing.residue A x ≠ 0 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit x).symm

/-- A point of the line with an invertible coordinate is moved to `E 1`. -/
lemma line_of_unit {x : AlbertAlgebra A} (hx : IsRankOne x) (l : OnLine x)
    (u : ∃ j, IsUnit (octCrd (x.offDiag 0) j)) : ∃ h ∈ H A, h.1 (E 0) = E 0 ∧ h.1 x = E 1 := by
  obtain ⟨h, k, y, ⟨y1, y0⟩, e⟩ := redA u
  have hm : x = mk x.diag 0 (octCrd (x.offDiag 0)) := mk_eq x fun e he ↦ by
    fin_cases e
    · exact absurd rfl he
    · exact l.one
    · exact l.two
  have e := e x.diag
  rw [← hm] at e
  have hr : IsRankOne (mk x.diag 0 y) := e ▸ F4.isRankOne h.2 hx
  have ht : x.diag 1 + x.diag 2 = 1 := by
    have := hx.trace
    rwa [l.diag, zero_add] at this
  have hn : x.diag 1 * x.diag 2 = y 0 := by
    have : x.diag 1 * x.diag 2 = Octonion.norm ((mk x.diag 0 y).offDiag 0) := hr.diag 0
    rw [mk_offDiag_self, Octonion.norm_def] at this
    simpa [ofCrd, y1, y0, dotProduct, Fin.sum_univ_three] using this
  refine ⟨gLower (-1) * gUpper (x.diag 2) * h,
    mul_mem (mul_mem (gLower_mem _) (gUpper_mem _)) k.1, ?_, ?_⟩
  · rw [F4.mul_apply, k.2.1, F4.mul_apply]
    refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
    · simp [gLower, gUpper, F4.mk', lower, upper, E]
    · simp [gLower, gUpper, F4.mk', lower, upper, E]
    · simp [gLower, gUpper, F4.mk', lower, upper, E]
    all_goals
      refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;>
        simp [gLower, gUpper, F4.mk', lower, upper, E]
  · have key : (gUpper (x.diag 2)).1 (mk x.diag 0 y) = ⟨![0, 1, 0], ![⟨0, 1, 0, 0⟩, 0, 0]⟩ := by
      refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
      · exact l.diag
      · change x.diag 1 + x.diag 2 * y 1 = 1
        rw [y1, mul_one, ht]
      · change x.diag 2 - x.diag 2 * y 1 = 0
        rw [y1]
        ring
      · refine oct_ext ?_ y1 (fun j ↦ ?_) fun j ↦ ?_
        · change y 0 + x.diag 2 * x.diag 2 - x.diag 2 * x.diag 1 - x.diag 2 * x.diag 2 * y 1 = 0
          rw [y1, ← hn]
          ring
        · fin_cases j
          · exact y0 2 (by decide) (by decide)
          · exact y0 3 (by decide) (by decide)
          · exact y0 4 (by decide) (by decide)
        · fin_cases j
          · exact y0 5 (by decide) (by decide)
          · exact y0 6 (by decide) (by decide)
          · exact y0 7 (by decide) (by decide)
      · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gUpper, F4.mk', upper, mk]
      · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gUpper, F4.mk', upper, mk]
    rw [F4.mul_apply, e, F4.mul_apply, key]
    refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
    · simp [gLower, F4.mk', lower, E]
    · simp [gLower, F4.mk', lower, E]
    · simp [gLower, F4.mk', lower, E]
    all_goals
      refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gLower, F4.mk', lower, E]

/-- Elements of the group that fix `E 0` move every point of the line to `E 1`. -/
lemma line {x : AlbertAlgebra A} (hx : IsRankOne x) (l : OnLine x) :
    ∃ h ∈ H A, h.1 (E 0) = E 0 ∧ h.1 x = E 1 := by
  by_cases u : ∃ j, IsUnit (octCrd (x.offDiag 0) j)
  · exact line_of_unit hx l u
  set φ := IsLocalRing.residue A
  have z (j) : φ (octCrd (x.offDiag 0) j) = 0 := by
    by_contra h
    exact u ⟨j, (isUnit_iff_residue _).2 h⟩
  have ha : φ (x.offDiag 0).a = 0 := z 0
  have hb : φ (x.offDiag 0).b = 0 := z 1
  have ht : φ (x.diag 1) + φ (x.diag 2) = 1 := by
    have := congrArg φ hx.trace
    rwa [l.diag, zero_add, map_add, map_one] at this
  have hn : φ (x.diag 1) * φ (x.diag 2) = 0 := by
    have := congrArg φ (hx.diag 0)
    rw [Octonion.norm_def, dotProduct, Fin.sum_univ_three] at this
    have h2 : φ ((x.offDiag 0).v 0) = 0 := z 2
    have h3 : φ ((x.offDiag 0).v 1) = 0 := z 3
    have h4 : φ ((x.offDiag 0).v 2) = 0 := z 4
    simpa [ha, h2, h3, h4] using this
  have l' : OnLine ((gLower 1).1 x) := by
    refine ⟨l.diag, ?_, ?_⟩ <;> refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;>
      simp [gLower, F4.mk', lower, l.one, l.two]
  obtain ⟨h, hh, h0, h1⟩ := line_of_unit (F4.isRankOne (gLower 1).2 hx) l' ⟨1, by
    rw [isUnit_iff_residue]
    change φ ((x.offDiag 0).b + 1 * x.diag 1 - 1 * x.diag 2 - 1 * 1 * (x.offDiag 0).a) ≠ 0
    intro e
    simp only [one_mul, map_sub, map_add, ha, hb, zero_add, sub_zero] at e
    have : (1 : IsLocalRing.ResidueField A) = 0 := by
      linear_combination (φ (x.diag 1) - φ (x.diag 2)) * e + 4 * hn -
        (φ (x.diag 1) + φ (x.diag 2) + 1) * ht
    exact one_ne_zero this⟩
  refine ⟨h * gLower 1, mul_mem hh (gLower_mem 1), ?_, by rw [F4.mul_apply, h1]⟩
  have : (gLower 1).1 (E (A := A) 0) = E 0 := by
    refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
    · simp [gLower, F4.mk', lower, E]
    · simp [gLower, F4.mk', lower, E]
    · simp [gLower, F4.mk', lower, E]
    all_goals
      refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gLower, F4.mk', lower, E]
  rw [F4.mul_apply, this, h0]

lemma plane_of_unit {x : AlbertAlgebra A} (hx : IsRankOne x) (u : IsUnit (1 - x.diag 0)) :
    ∃ h ∈ H A, h.1 x = E 0 := by
  obtain ⟨c, hc⟩ := u.exists_right_inv
  obtain ⟨h, hh, -, h1⟩ := line (polarPt_isRankOne hx hc) (polarPt_onLine c)
  let g : F4 A := gRot * gRot * h
  have hg : g.1 (polarPt x c) = baseE A := by
    rw [F4.mul_apply, h1, rot_rot_E, baseE_eq]
  obtain ⟨h', hh', -, k⟩ := line (F4.isRankOne g.2 hx) (onLine_of_cross (by
    have e := congrArg g.1 (cross_polarPt hx hc)
    rwa [F4.map_cross g.2, map_sub, map_sub, hg, g.2.1] at e))
  refine ⟨gRot * gRot * h' * g, mul_mem (mul_mem rot_rot_mem hh') (mul_mem rot_rot_mem hh), ?_⟩
  rw [F4.mul_apply, F4.mul_apply, k, rot_rot_E]

/-- The group acts transitively on the points of the plane. -/
lemma plane {x : AlbertAlgebra A} (hx : IsRankOne x) : ∃ h ∈ H A, h.1 x = E 0 := by
  have of (g : F4 A) (hg : g ∈ H A) (u : IsUnit (1 - (g.1 x).diag 0)) :
      ∃ h ∈ H A, h.1 x = E 0 := by
    obtain ⟨h, hh, e⟩ := plane_of_unit (F4.isRankOne g.2 hx) u
    exact ⟨h * g, mul_mem hh hg, by rw [F4.mul_apply, e]⟩
  by_cases h0 : IsUnit (1 - x.diag 0)
  · exact plane_of_unit hx h0
  by_cases h1 : IsUnit (1 - x.diag 1)
  · exact of (gRot * gRot) rot_rot_mem h1
  by_cases h2 : IsUnit (1 - x.diag 2)
  · exact of gRot gRot_mem h2
  set φ := IsLocalRing.residue A
  have r {a : A} (h : ¬ IsUnit (1 - a)) : φ a = 1 := by
    rw [isUnit_iff_residue, not_not, map_sub, map_one] at h
    linear_combination -h
  have hu : ∃ j, IsUnit (octCrd (x.offDiag 0) j) := by
    by_contra u
    have z (j) : φ (octCrd (x.offDiag 0) j) = 0 := by
      by_contra h
      exact u ⟨j, (isUnit_iff_residue _).2 h⟩
    have e : φ (x.diag 1 * x.diag 2) = φ (Octonion.norm (x.offDiag 0)) := congrArg φ (hx.diag 0)
    rw [Octonion.norm_def, dotProduct, Fin.sum_univ_three, map_mul, r h1, r h2] at e
    have a0 : φ (x.offDiag 0).a = 0 := z 0
    have a2 : φ ((x.offDiag 0).v 0) = 0 := z 2
    have a3 : φ ((x.offDiag 0).v 1) = 0 := z 3
    have a4 : φ ((x.offDiag 0).v 2) = 0 := z 4
    simp [a0, a2, a3, a4] at e
  obtain ⟨h, k, y, ⟨y1, -⟩, e⟩ := redA hu
  obtain ⟨y₁, e₁⟩ := exists_block k.2.1 1 (octCrd (x.offDiag 1))
  obtain ⟨y₂, e₂⟩ := exists_block k.2.1 2 (octCrd (x.offDiag 2))
  have hx' : h.1 x = mk x.diag 0 y + (mk 0 1 y₁ + mk 0 2 y₂) := by
    conv_lhs => rw [split x]
    rw [map_add, map_add, e, e₁, e₂]
  refine of (gRot * gRot * (gUpper 1 * h)) (mul_mem rot_rot_mem (mul_mem (gUpper_mem 1) k.1)) ?_
  rw [F4.mul_apply, F4.mul_apply]
  change IsUnit (1 - ((h.1 x).diag 1 + 1 * ((h.1 x).offDiag 0).b))
  have d1 : (h.1 x).diag 1 = x.diag 1 := by
    rw [hx']
    change x.diag 1 + (0 + 0) = _
    simp
  have b1 : ((h.1 x).offDiag 0).b = 1 := by
    rw [hx']
    change (ofCrd y).b + ((0 : Octonion A).b + (0 : Octonion A).b) = 1
    simpa [ofCrd] using y1
  rw [d1, b1, isUnit_iff_residue, map_sub, map_add, map_mul, map_one, r h1]
  intro e
  exact one_ne_zero (α := IsLocalRing.ResidueField A) (by linear_combination -e)

lemma exists_unit {y z : Fin 8 → A} (h : IsUnit (nb y z)) : ∃ j, IsUnit (y j) := by
  by_contra u
  have k (j) : IsLocalRing.residue A (y j) = 0 := by
    by_contra h
    exact u ⟨j, (isUnit_iff_residue _).2 h⟩
  rw [isUnit_iff_residue, nb_eq] at h
  exact h (by simp [k])

end Local

/-- The signed basis vector. -/
abbrev sg (c : ℤ) (i : Fin 8) : Fin 8 → A := Pi.single i (c : A)

/-- The vector `y` of the entry `e` is fixed. -/
def Fx (g : F4 A) (e : Fin 3) (y : Fin 8 → A) : Prop := g.1 (mk 0 e y) = mk 0 e y

lemma Fx.pr {g : F4 A} (e : Fin 3) {y z w : Fin 8 → A} (hy : Fx g (e + 1) y) (hz : Fx g (e + 2) z)
    (h : RootGroup.pr y z = w) : Fx g e w := h ▸ pr_of e hy hz

lemma mk_neg (e : Fin 3) (y : Fin 8 → A) : mk 0 e (-y) = -mk 0 e y := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · change (0 : A) = -0
    simp
  · change (Pi.single e (ofCrd (-y)) : Fin 3 → Octonion A) k =
      -(Pi.single e (ofCrd y) : Fin 3 → Octonion A) k
    by_cases c : k = e
    · subst c
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact oct_ext rfl rfl (fun j ↦ by fin_cases j <;> rfl) fun j ↦ by fin_cases j <;> rfl
    · rw [Pi.single_eq_of_ne c, Pi.single_eq_of_ne c, neg_zero]

lemma Fx.neg {g : F4 A} {e : Fin 3} {y : Fin 8 → A} (h : Fx g e (-y)) : Fx g e y := by
  rw [Fx, mk_neg, map_neg] at h
  exact neg_injective h

end

end AtlasOfSpheres.OP2.RootGroup
