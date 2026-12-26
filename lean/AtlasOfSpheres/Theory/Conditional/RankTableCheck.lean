import AtlasOfSpheres.Theory.Conditional.RankTable

/-!
# Checking a table of differentials by computation

`RankTable.Complete` and `RankTable.Fits` can be decided, but the kernel is slow with decidable
propositions about integers: a table of 214 places takes minutes. This file has the same conditions
as Boolean functions of a form that the kernel computes fast, and the proofs that they imply the
readable ones (`RankTable.complete_of_check`, `RankTable.fits_of_check`).

## Generality

Any table. Nothing here is about topology.
-/

namespace AtlasOfSpheres.Conditional

namespace RankTable

noncomputable section

/-- `RankTable.length`, for the kernel. -/
def lengthB (L : List ((ℤ × ℤ) × ℕ)) (n s : ℤ) : ℕ :=
  L.rec 0 fun a _ v ↦ bif Int.beq' a.1.1 n && Int.beq' a.1.2 s then a.2 else v

/-- `RankTable.used`, for the kernel. -/
def usedB (L : List ((ℤ × ℤ × ℤ) × ℕ)) (r n s : ℤ) : ℕ :=
  L.rec 0 fun e _ v ↦
    bif (Int.beq' e.1.2.1 n && Int.beq' e.1.2.2 s ||
      Int.beq' (e.1.2.1 + -1) n && Int.beq' (e.1.2.2 + e.1.1) s) && Int.blt' e.1.1 r
    then e.2 + v else v

/-- `RankTable.rank`, for the kernel. -/
def rankB (L : List ((ℤ × ℤ × ℤ) × ℕ)) (r n s : ℤ) : ℕ :=
  L.rec 0 fun e _ v ↦
    bif Int.beq' e.1.2.1 n && Int.beq' e.1.2.2 s && Int.beq' e.1.1 r then e.2 + v else v

variable (T : RankTable)

/-- `RankTable.left`, for the kernel. -/
def leftB (r n s : ℤ) : ℕ := lengthB T.lengths n s - usedB T.ranks r n s

/-- `RankTable.Known`, for the kernel. -/
def knownB (r n s n' s' : ℤ) : Bool :=
  T.ranks.any (fun e ↦ Int.beq' e.1.2.1 n && Int.beq' e.1.2.2 s && Int.beq' e.1.1 r) ||
  (T.zeros.any (fun e ↦ Int.beq' e.2.1 n && Int.beq' e.2.2 s && Int.beq' e.1 r) ||
  (Nat.beq (T.leftB r n s) 0 || (Nat.beq (T.leftB r n' s') 0 ||
    Nat.ble (T.leftB r n' s') (rankB T.ranks r n' s'))))

/-- `RankTable.Complete`, for the kernel. -/
def completeB : Bool :=
  T.ranks.all (fun e ↦ Int.ble' 2 e.1.1) &&
  T.lengths.all fun a ↦ !Int.ble' T.first a.1.1 || (!Int.ble' a.1.1 (T.last + 1) ||
    T.lengths.all fun b ↦ !Int.beq' (b.1.1 + 1) a.1.1 || (!Int.ble' (a.1.2 + 2) b.1.2 ||
      T.knownB (b.1.2 - a.1.2) a.1.1 a.1.2 b.1.1 b.1.2))

/-- The filtrations of a stem in the table. -/
def filtrations (n : ℤ) : List ℤ :=
  (T.lengths.filter fun a ↦ Int.beq' a.1.1 n).map fun a ↦ a.1.2

/-- The sum of what is left above a filtration. -/
def sumB (N n c : ℤ) (F : List ℤ) : ℕ :=
  F.rec 0 fun s _ v ↦ bif Int.blt' c s then T.leftB N n s + v else v

/-- `RankTable.Fits` for one stem, for the kernel: it runs over the filtrations of the table. -/
def fitsB (N : ℤ) (big : List (ℤ × ℤ)) (P : StemPlan) (F : List ℤ) : Bool :=
  decide F.Nodup && (Int.ble' 2 N && Int.ble' 0 P.cyclic && Int.blt' P.cyclic N) &&
  (Int.ble' T.first P.stem && Int.ble' P.stem T.last) &&
  F.all (fun s ↦ !Int.blt' s P.cyclic || Nat.beq (T.leftB N P.stem s) 0) &&
  Nat.beq (T.leftB N P.stem P.cyclic) P.k && Nat.beq (T.sumB N P.stem P.cyclic F) P.m &&
  F.all fun s ↦ !Int.blt' P.cyclic s || (Nat.beq (T.leftB N P.stem s) 0 ||
    (P.lifts.any (Int.beq' s) ||
      F.all (fun u ↦ !Int.blt' s u || Nat.beq (T.leftB N P.stem u) 0) &&
        (Nat.beq (T.leftB N P.stem s) 1 ||
          !big.any fun x ↦ Int.beq' x.1 P.stem && Int.beq' x.2 s)))

/-- All filtrations are between $`0` and $`N`, for the kernel. -/
def boundedB (N : ℤ) : Bool :=
  T.lengths.all fun a ↦ Int.ble' 0 a.1.2 && Int.blt' a.1.2 N

variable {T}

lemma lengthB_eq (n s : ℤ) : lengthB T.lengths n s = T.length (n, s) := by
  rw [length]
  induction T.lengths with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨⟨m, t⟩, k⟩ := a
    change (bif Int.beq' m n && Int.beq' t s then k else lengthB L n s) = _
    rw [ih, List.lookup_cons]
    by_cases h : m = n ∧ t = s
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h1 : (Int.beq' m n && Int.beq' t s) = false := by
        rw [← Bool.not_eq_true, Bool.and_eq_true, Int.beq'_eq, Int.beq'_eq]
        exact h
      have h2 : ((n, s) == (m, t)) = false := by
        rw [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
        exact fun h3 ↦ h ⟨h3.1.symm, h3.2.symm⟩
      rw [h1, h2, Bool.cond_false]

lemma usedB_eq (r n s : ℤ) : usedB T.ranks r n s = T.used r (n, s) := by
  rw [used]
  induction T.ranks with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨⟨t, m, u⟩, k⟩ := e
    change (bif (Int.beq' m n && Int.beq' u s || Int.beq' (m + -1) n && Int.beq' (u + t) s) &&
      Int.blt' t r then k + usedB L r n s else usedB L r n s) = _
    rw [ih, List.map_cons, List.sum_cons, Bool.cond_eq_ite]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Int.beq'_eq, Int.blt'_eq_true, Prod.mk_add_mk,
      Prod.mk.injEq, and_comm (b := t < r)]
    split_ifs <;> simp

lemma rankB_eq (r n s : ℤ) : rankB T.ranks r n s = T.rank r (n, s) := by
  rw [rank]
  induction T.ranks with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨⟨t, m, u⟩, k⟩ := e
    change (bif Int.beq' m n && Int.beq' u s && Int.beq' t r then k + rankB L r n s
      else rankB L r n s) = _
    rw [ih, List.map_cons, List.sum_cons, Bool.cond_eq_ite]
    simp only [Bool.and_eq_true, Int.beq'_eq, Prod.mk.injEq, and_comm (b := t = r)]
    split_ifs <;> simp

lemma leftB_eq (r n s : ℤ) : T.leftB r n s = T.left r (n, s) := by
  rw [leftB, left, lengthB_eq, usedB_eq]

lemma known_of_check {r n s n' s' : ℤ} (h : T.knownB r n s n' s' = true) :
    T.Known r (n, s) (n', s') := by
  simp only [knownB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Int.beq'_eq,
    Nat.beq_eq, Nat.ble_eq, leftB_eq, rankB_eq] at h
  refine h.imp ?_ (Or.imp_left ?_)
  · rintro ⟨e, he, ⟨h1, h2⟩, h3⟩
    exact ⟨e, he, Prod.ext h3 (Prod.ext h1 h2)⟩
  · rintro ⟨⟨t, m, u⟩, he, ⟨h1, h2⟩, h3⟩
    obtain rfl : m = n := h1
    obtain rfl : u = s := h2
    obtain rfl : t = r := h3
    exact he

/-- *The computation shows that the table is complete.* -/
theorem complete_of_check (h : T.completeB = true) : T.Complete := by
  simp only [completeB, Bool.and_eq_true, List.all_eq_true, Int.ble'_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Int.ble'_eq_false] at h
  refine ⟨h.1, fun a ha h1 h2 b hb h3 h4 ↦ ?_⟩
  have h5 := ((((h.2 a ha).resolve_left (not_not_intro h1)).resolve_left (not_not_intro h2)) b
    hb).resolve_left (by
      rw [Bool.not_eq_false, Int.beq'_eq]
      lia)
  exact known_of_check (h5.resolve_left (by lia))

/-- Nothing is left in a filtration that the table does not have. -/
lemma left_eq_zero {N n s : ℤ} (hs : s ∉ T.filtrations n) : T.left N (n, s) = 0 := by
  have : T.length (n, s) = 0 := by
    by_contra h1
    obtain ⟨a, ha, ha'⟩ := exists_of_length_ne_zero h1
    refine hs (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, ?_⟩, congrArg Prod.snd ha'⟩)
    rw [Int.beq'_eq, ha']
  rw [left, this, Nat.zero_sub]

/-- *The computation shows that a plan fits the table.* -/
theorem fits_of_check {N : ℤ} {big : List (ℤ × ℤ)} {P : StemPlan} (h0 : T.boundedB N = true)
    (h : T.fitsB N big P (T.filtrations P.stem) = true) : T.Fits N big P := by
  have hF := fun s ↦ left_eq_zero (T := T) (N := N) (n := P.stem) (s := s)
  have hB : ∀ a ∈ T.lengths, 0 ≤ a.1.2 ∧ a.1.2 < N := by
    simpa only [boundedB, List.all_eq_true, Bool.and_eq_true, Int.ble'_eq_true,
      Int.blt'_eq_true] using h0
  have hB' : ∀ s ∈ T.filtrations P.stem, 0 ≤ s ∧ s < N := fun s hs ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    exact hB a (List.mem_of_mem_filter ha)
  simp only [fitsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Int.ble'_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Int.blt'_eq_true, Int.blt'_eq_false, Nat.beq_eq, leftB_eq,
    List.any_eq_true, Int.beq'_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨hB, ⟨h2, h3, h4⟩, h5, fun s hs ↦ ?_, h7, ?_, fun s hs ↦ ?_⟩
  · by_cases h10 : s ∈ T.filtrations P.stem
    · exact (h6 s h10).resolve_left (not_not_intro (Finset.mem_Ico.1 hs).2)
    · exact hF s h10
  · -- the sum over all filtrations is the sum over those of the table
    have h10 : ∀ F : List ℤ, T.sumB N P.stem P.cyclic F =
        ((F.filter fun s ↦ P.cyclic < s).map fun s ↦ T.left N (P.stem, s)).sum := fun F ↦ by
      induction F with
      | nil => rfl
      | cons s F ih =>
        change (bif Int.blt' P.cyclic s then T.leftB N P.stem s + T.sumB N P.stem P.cyclic F
          else T.sumB N P.stem P.cyclic F) = _
        rw [ih, leftB_eq, Bool.cond_eq_ite, List.filter_cons]
        simp only [Int.blt'_eq_true, decide_eq_true_eq]
        split_ifs <;> simp
    rw [← h8, h10, ← List.sum_toFinset _ (h1.filter _)]
    refine (Finset.sum_subset (fun s hs ↦ ?_) fun s _ hs ↦ hF s fun h11 ↦ hs ?_).symm
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs
      exact Finset.mem_Ico.2 ⟨hs.2, (hB' s hs.1).2⟩
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨h11, by
        have := (Finset.mem_Ico.1 ‹s ∈ Finset.Ico _ _›).1
        lia⟩
  · by_cases h10 : s ∈ T.filtrations P.stem
    · have h11 := (Finset.mem_Ico.1 hs).1
      refine ((h9 s h10).resolve_left (not_not_intro (by lia))).imp_right (Or.imp ?_ ?_)
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · rintro ⟨h12, h13⟩
        refine ⟨fun u hu ↦ ?_, h13.imp_right fun h14 h15 ↦ ?_⟩
        · by_cases h14 : u ∈ T.filtrations P.stem
          · have := (Finset.mem_Ico.1 hu).1
            exact (h12 u h14).resolve_left (not_not_intro (by lia))
          · exact hF u h14
        · refine Bool.eq_false_iff.1 h14 (List.any_eq_true.2 ⟨_, h15, ?_⟩)
          rw [Bool.and_eq_true, Int.beq'_eq, Int.beq'_eq]
          exact ⟨rfl, rfl⟩
    · exact .inl (hF s h10)

end

end RankTable

end AtlasOfSpheres.Conditional
