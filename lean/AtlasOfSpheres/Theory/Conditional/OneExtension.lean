import AtlasOfSpheres.Theory.Conditional.CyclicTower
import AtlasOfSpheres.Theory.Conditional.GroupInvariants

/-!
# Stems with at most one extension

For some stems the table gives the order, and shows that at most one class can be divisible by $`2`.
Then two groups are left.

* `nonempty_or_of_card_multiples_le`: *if $`|G| = 2^{n+2}` and $`|2G| \leq 2`, then $`G` is
  $`(\mathbb{Z}/2)^{n+2}` or $`(\mathbb{Z}/2)^n \oplus \mathbb{Z}/4`.*
* `FiniteFiltration.two_pow_mul_le_card`: the count of filtrations above a stage that is known.

## Generality

Any abelian group with a finite filtration, at the prime $`2`.
-/

namespace AtlasOfSpheres.Conditional

variable {G : Type*} [AddCommGroup G]

/-- *At most one extension leaves two groups.* -/
theorem nonempty_or_of_card_multiples_le {n : ℕ} (hG : Nat.card G = 2 ^ (n + 2))
    (h2 : Nat.card (multiples G 2) ≤ 2) :
    Nonempty (G ≃+ (Fin (n + 2) → ZMod 2)) ∨ Nonempty (G ≃+ (Fin n → ZMod 2) × ZMod 4) := by
  by_cases h : ∀ x : G, 2 • x = 0
  · exact .inl (nonempty_addEquiv_of_card (p := 2) hG h)
  · push Not at h
    obtain ⟨z, hz⟩ := h
    exact .inr (nonempty_addEquiv_of_tower (p := 2) (r := n) (h := 1) hG h2
      (by rwa [pow_one]))

/-- *A subgroup with elements in $`k` filtrations below $`b` has at least $`2^k` times as many
elements as its part in $`F^b`.* -/
theorem FiniteFiltration.two_pow_mul_le_card [Finite G] (F : FiniteFiltration G)
    (T : AddSubgroup G) {b : ℤ} {l : List ℤ} (hl : (l ++ [b]).Pairwise (· < ·))
    (h : ∀ s ∈ l, ∃ t ∈ T, t ∈ F.stage s ∧ t ∉ F.stage (s + 1)) {m : ℤ}
    (hm : ∀ s ∈ l ++ [b], m ≤ s) :
    2 ^ l.length * Nat.card (T ⊓ F.stage b : AddSubgroup G) ≤
      Nat.card (T ⊓ F.stage m : AddSubgroup G) := by
  induction l generalizing m with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le
      (inf_le_inf_left _ (F.antitone (hm b (by simp)))))
  | cons s l ih =>
    rw [List.cons_append, List.pairwise_cons] at hl
    have h1 := ih hl.2 (fun t ht ↦ h t (List.mem_cons_of_mem _ ht)) (m := s + 1)
      fun t ht ↦ hl.1 t ht
    obtain ⟨t, ht, hs, hs'⟩ := h s List.mem_cons_self
    have hms : m ≤ s := hm s (by simp)
    have h2 : T ⊓ F.stage (s + 1) ≤ T ⊓ F.stage m :=
      inf_le_inf_left _ (F.antitone (by lia))
    obtain ⟨k, hk⟩ := AddSubgroup.card_dvd_of_le h2
    have h4 : Nat.card (T ⊓ F.stage (s + 1) : AddSubgroup G) ≠
        Nat.card (T ⊓ F.stage m : AddSubgroup G) := fun h5 ↦ by
      have h7 : t ∈ T ⊓ F.stage (s + 1) := by
        rw [AddSubgroup.eq_of_le_of_card_ge h2 h5.ge]
        exact ⟨ht, F.antitone hms hs⟩
      exact hs' h7.2
    have h5 : 0 < Nat.card (T ⊓ F.stage m : AddSubgroup G) := Nat.card_pos
    rw [List.length_cons, pow_succ]
    rcases k with _ | _ | k
    · lia
    · lia
    · rw [hk]
      nlinarith

end AtlasOfSpheres.Conditional
