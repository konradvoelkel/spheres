import AtlasOfSpheres.Theory.Conditional.MapOfStems
import AtlasOfSpheres.Theory.Conditional.Transfer

/-!
# A class $`h_0a` that is not a permanent cycle, through the cofibre of 2

*Conditional.* Let $`a` have $`d_2(a) = b` with $`h_0b = 0`, and let $`x = h_0a`. If $`x` is a
permanent cycle, then so is some class of $`S/2` over $`b`. The proof is a computation in the
Adams tower, and this computation is proved here; what comes before and after it, about how classes
stand for elements, are hypotheses.

* `DoublingStep`: the groups of the tower, the maps between them, and the two hypotheses `reads` and
  `lifts`.
* `DoublingStep.two_nsmul_boundary`: *the computation*. If the class of $`x` is a permanent cycle,
  the boundary of the lift of $`a` is killed by $`2`.
* `eq_zero_of_mem_permanentCycles`: in a group of order $`2` on the page $`2`, a class with a
  differential that is not zero is not a permanent cycle.
* `exists_diff_ne_zero`: a class that is not a permanent cycle has a differential that is not zero.
* `HasRowsExcept.exists_hasRows`: a table with an open line, once it is known that the line supports
  *some* differential.

## Generality

Any positions. The lemma does not say how long the differential on $`x` is, so
`exists_hasRows` does not either.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti

namespace StemSpectralSequence

variable {E : StemSpectralSequence}

/-- The differential out of a position is zero if and only if the one of TauCeti is. -/
lemma dFrom_eq_zero_iff {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    (E.page r hr).dFrom x = 0 ↔ E.diff r x (x + (-1, r)) = 0 := by
  have h : (stemShape r).Rel x (x + (-1, r)) := rfl
  rw [(E.page r hr).dFrom_eq h, Preadditive.IsIso.comp_right_eq_zero]
  exact ⟨fun h0 ↦ by rw [diff, h0]; rfl, fun h0 ↦ AddCommGrpCat.hom_ext h0⟩

/-- *A differential that is not zero, on a group of order $`2`*: no class but zero is a permanent
cycle. -/
theorem eq_zero_of_mem_permanentCycles {x : ℤ × ℤ} (h2 : Nat.card (E.group 2 x) = 2) {r : ℤ}
    (hr : 2 ≤ r) (hd : E.diff r x (x + (-1, r)) ≠ 0) {a : (E.page 2 le_rfl).X x}
    (ha : a ∈ permanentCycles E x) : a = 0 := by
  by_contra h0
  refine hd ((dFrom_eq_zero_iff hr x).1 ((E.cyclesSubobject_add_one_eq_iff x r hr).1 ?_))
  -- the permanent cycles are everything
  have ht : permanentCycles E x = ⊤ := by
    have : Finite (E.group 2 x) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
    refine AddSubgroup.eq_top_of_card_eq _ ?_
    have h1 := AddSubgroup.card_addSubgroup_dvd_card (permanentCycles E x)
    rw [h2] at h1
    refine (((Nat.dvd_prime Nat.prime_two).1 h1).resolve_left fun h3 ↦ h0 ?_).trans h2.symm
    exact (AddSubgroup.mem_bot).1 (AddSubgroup.card_eq_one.1 h3 ▸ ha)
  have hs : Function.Surjective (E.infiniteCycles x).arrow.hom := fun y ↦
    (ht.ge (AddSubgroup.mem_top y) : y ∈ permanentCycles E x)
  have : Epi (E.infiniteCycles x).arrow := (AddCommGrpCat.epi_iff_surjective _).2 hs
  have : IsIso (E.infiniteCycles x).arrow := isIso_of_mono_of_epi _
  have hi : E.infiniteCycles x = ⊤ := Subobject.eq_top_of_isIso_arrow _
  have hc : ∀ t (ht : 2 ≤ t), E.cyclesSubobject x t ht = ⊤ := fun t ht ↦
    top_unique (hi ▸ E.infiniteCycles_le_cyclesSubobject x t ht)
  rw [hc, hc]

/-- *A class that is not a permanent cycle supports a differential.* -/
theorem exists_diff_ne_zero {x : ℤ × ℤ} (h : permanentCycles E x ≠ ⊤) :
    ∃ (r : ℤ) (hr : 2 ≤ r), E.diff r x (x + (-1, r)) ≠ 0 := by
  by_contra h0
  push Not at h0
  have hi := E.infiniteCycles_eq_top_of_forall_dFrom_eq_zero x fun r hr ↦
    (dFrom_eq_zero_iff hr x).2 (h0 r hr)
  refine h (top_unique fun y _ ↦ ?_)
  have : IsIso (E.infiniteCycles x).arrow := by rw [hi]; infer_instance
  exact ((AddCommGrpCat.epi_iff_surjective (E.infiniteCycles x).arrow).1 inferInstance) y

end StemSpectralSequence

open StemSpectralSequence

/-- *Two steps of the Adams tower and the multiplication by $`2`.* The tower is
$`S = S_0 \leftarrow S_1 \leftarrow \dots`, and $`a` is a class of filtration $`s` in the stem $`n`.
`E` is the spectral sequence of $`S`, with $`x = h_0a` at the position `x`; `C` is that of $`S/2`,
with the classes over $`b = d_2(a)` at the position `z`. -/
structure DoublingStep (E C : StemSpectralSequence) (x z : ℤ × ℤ) where
  /-- $`\pi_n(S_{s+1})`. -/
  A : Type
  /-- $`\pi_n(S_s/S_{s+2})`. -/
  Q₀ : Type
  /-- $`\pi_n(S_{s+1}/S_{s+3})`. -/
  Q₁ : Type
  /-- $`\pi_n(S_{s+2}/S_{s+3})`. -/
  L : Type
  /-- $`\pi_{n-1}(S_{s+2})`. -/
  B₀ : Type
  /-- $`\pi_{n-1}(S_{s+3})`. -/
  B₁ : Type
  [groupA : AddCommGroup A]
  [groupQ₀ : AddCommGroup Q₀]
  [groupQ₁ : AddCommGroup Q₁]
  [groupL : AddCommGroup L]
  [groupB₀ : AddCommGroup B₀]
  [groupB₁ : AddCommGroup B₁]
  /-- The boundary of the first quotient. -/
  δ₀ : Q₀ →+ B₀
  /-- The boundary of the second quotient. -/
  δ₁ : Q₁ →+ B₁
  /-- The multiplication by $`2`, which raises the filtration, on the quotients. -/
  m : Q₀ →+ Q₁
  /-- The same on $`S_{s+2} \to S_{s+3}`. -/
  m' : B₀ →+ B₁
  /-- The projection $`S_{s+1} \to S_{s+1}/S_{s+3}`. -/
  j : A →+ Q₁
  /-- The inclusion of $`S_{s+2}/S_{s+3}`. -/
  k : L →+ Q₁
  /-- The map of the tower, $`S_{s+3} \to S_{s+2}`. -/
  i : B₁ →+ B₀
  /-- The multiplication commutes with the boundaries (standard). -/
  comm : ∀ q, δ₁ (m q) = m' (δ₀ q)
  /-- Followed by the map of the tower it is the multiplication by $`2` (standard). -/
  i_m' : ∀ y, i (m' y) = 2 • y
  /-- Exactness (standard). -/
  δ₁_j : ∀ ξ, δ₁ (j ξ) = 0
  /-- Exactness (standard): the boundary of $`S_{s+2}/S_{s+3}` goes to zero in $`S_{s+2}`. -/
  i_δ₁_k : ∀ l, i (δ₁ (k l)) = 0
  /-- A lift of $`a`; it exists because $`a` is a class on the page $`2`. -/
  a : Q₀
  /-- *How $`x` is read* (standard): twice the lift of $`a` stands for $`h_0a`. So if $`x` detects
  $`\xi`, the two differ by something of higher filtration, after a change of $`\xi`. -/
  reads : ∀ c ∈ permanentCycles E x, c ≠ 0 → ∃ ξ l, m a = j ξ + k l
  /-- *How $`b` is read* (standard; uses $`b \neq 0`): the boundary of the lift of $`a` is detected
  by $`b`. If it is killed by $`2`, it lifts to $`S/2`, and the class of the lift is over $`b`. -/
  lifts : 2 • δ₀ a = 0 → ∃ c ∈ permanentCycles C z, c ≠ 0

namespace DoublingStep

attribute [instance] groupA groupQ₀ groupQ₁ groupL groupB₀ groupB₁

variable {E C : StemSpectralSequence} {x z : ℤ × ℤ} (T : DoublingStep E C x z)
include T

/-- *The computation*: $`2\delta(a) = i\delta(2a) = i\delta(j\xi + k\ell) = 0`. -/
theorem two_nsmul_boundary {ξ : T.A} {l : T.L} (h : T.m T.a = T.j ξ + T.k l) :
    2 • T.δ₀ T.a = 0 := by
  rw [← T.i_m', ← T.comm, h, map_add, T.δ₁_j, zero_add, T.i_δ₁_k]

/-- *The lemma.* If the only class over $`b` supports a differential in $`S/2`, then no class but
zero at $`x` is a permanent cycle. -/
theorem eq_zero (h2 : Nat.card (C.group 2 z) = 2) {r : ℤ} (hr : 2 ≤ r)
    (hd : C.diff r z (z + (-1, r)) ≠ 0) {c : (E.page 2 le_rfl).X x}
    (hc : c ∈ permanentCycles E x) : c = 0 := by
  by_contra h0
  obtain ⟨ξ, l, h⟩ := T.reads c hc h0
  obtain ⟨c', hc', h0'⟩ := T.lifts (T.two_nsmul_boundary h)
  exact h0' (eq_zero_of_mem_permanentCycles h2 hr hd hc')

/-- *Hence a differential at $`x`*, if there is a class at all. -/
theorem exists_diff_ne_zero (h2 : Nat.card (C.group 2 z) = 2) {r : ℤ} (hr : 2 ≤ r)
    (hd : C.diff r z (z + (-1, r)) ≠ 0) (hx : Nat.card (E.group 2 x) ≠ 1) :
    ∃ (t : ℤ) (ht : 2 ≤ t), E.diff t x (x + (-1, t)) ≠ 0 := by
  refine StemSpectralSequence.exists_diff_ne_zero fun ht ↦ hx ?_
  have : Subsingleton (E.group 2 x) :=
    ⟨fun a b ↦ (T.eq_zero h2 hr hd (ht.ge (AddSubgroup.mem_top a))).trans
      (T.eq_zero h2 hr hd (ht.ge (AddSubgroup.mem_top b))).symm⟩
  exact Nat.card_unique

end DoublingStep

/-- *A table with an open line that supports some differential.* The lemma does not say which; the
shortest one fills the line. -/
theorem HasRowsExcept.exists_hasRows {E : StemSpectralSequence} {n s₀ r₀ : ℤ} {L : List Row}
    (h : HasRowsExcept E n ((s₀, .supports r₀) :: L) s₀ r₀) (h0 : L.countP (·.1 = s₀) = 0)
    (hd : ∃ (r : ℤ) (hr : 2 ≤ r), E.diff r (n, s₀) (n - 1, s₀ + r) ≠ 0) :
    ∃ r, r₀ ≤ r ∧ 2 ≤ r ∧ HasRows E n ((s₀, .supports r) :: L) := by
  classical
  have hd' : ∃ k : ℕ, E.diff (2 + k) (n, s₀) (n - 1, s₀ + (2 + k)) ≠ 0 := by
    obtain ⟨r, hr, h1⟩ := hd
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = 2 + k := ⟨(r - 2).toNat, by lia⟩
    exact ⟨k, h1⟩
  -- the shortest differential
  obtain ⟨r, hr, h1, hmin⟩ : ∃ (r : ℤ) (hr : 2 ≤ r), E.diff r (n, s₀) (n - 1, s₀ + r) ≠ 0 ∧
      ∀ t (ht : 2 ≤ t), t < r → E.diff t (n, s₀) (n - 1, s₀ + t) = 0 := by
    refine ⟨2 + Nat.find hd', by lia, Nat.find_spec hd', fun t ht hlt ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = 2 + k := ⟨(t - 2).toNat, by lia⟩
    exact not_not.1 (Nat.find_min hd' (m := k) (by lia))
  have hL : ∀ f, (s₀, f) ∉ L := fun f hf ↦ by
    have := List.countP_eq_zero.1 h0 _ hf
    simp at this
  have hle : r₀ ≤ r := by
    by_contra hlt
    refine h1 (h.diff_out_eq_zero hr (fun _ ↦ by lia) fun hm ↦ ?_)
    rcases List.mem_cons.1 hm with he | hm
    · simp only [Prod.mk.injEq, Fate.supports.injEq, true_and] at he
      lia
    · exact hL _ hm
  refine ⟨r, hle, hr, HasRowsExcept.hasRows (s₀ := s₀) (r₀ := r) ⟨fun s ↦ ?_, fun t ht s hs ↦ ?_,
    fun t ht s ↦ ?_⟩ hr ?_ List.mem_cons_self h1⟩
  · rw [h.card_two, List.countP_cons, List.countP_cons]
  · by_cases hs' : s = s₀
    · subst hs'
      rw [hmin t ht (hs rfl), AddMonoidHom.range_zero, AddSubgroup.card_bot,
        List.count_eq_zero.2, pow_zero]
      intro hm
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Prod.mk.injEq, Fate.supports.injEq, true_and] at he
        exact absurd (hs rfl) (by lia)
      · exact hL _ hm
    · rw [h.card_out t ht s fun h2 ↦ absurd h2 hs', List.count_cons, List.count_cons]
      simp [Ne.symm hs']
  · rw [h.card_in t ht s, List.count_cons, List.count_cons]
    simp
  · rw [List.countP_cons, h0]
    simp

end AtlasOfSpheres.Conditional
