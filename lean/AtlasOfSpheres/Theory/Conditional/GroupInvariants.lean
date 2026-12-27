import AtlasOfSpheres.Theory.Conditional.ImagesAndLayers
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# A finite abelian p-group is known from the orders of its multiples

* `nonempty_addEquiv_of_card_multiples`: *two finite abelian groups killed by $`p^h` are isomorphic
  if $`|p^jG| = |p^jH|` for all $`j`.*
* `nonempty_addEquiv_of_three_layers`: the case of groups killed by $`p^3`.
* `card_multiples_zmod`, `card_multiples_prod`, `card_multiples_pi`: these orders for a product of
  cyclic groups.
* `FiniteFiltration.two_pow_le_card`: a subgroup with elements in $`k` filtrations has at least
  $`2^k` elements.

For a conditional theorem this is the last step: the table gives the orders, and the group follows.

## Generality

Any prime; the count of filtrations is for the prime $`2`.
-/

namespace AtlasOfSpheres.Conditional

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-! ## The orders for products of cyclic groups -/

lemma card_multiples_congr (e : G ≃+ H) (n : ℕ) :
    Nat.card (multiples G n) = Nat.card (multiples H n) := by
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨y, rfl⟩
    exact ⟨e y, (map_nsmul e n y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, e.injective ?_⟩
    change e (n • e.symm y) = e x
    rw [map_nsmul, e.apply_symm_apply]
    exact hy

lemma card_multiples_prod (n : ℕ) :
    Nat.card (multiples (G × H) n) = Nat.card (multiples G n) * Nat.card (multiples H n) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x ↦ (⟨x.1.1, by obtain ⟨_, y, rfl⟩ := x; exact ⟨y.1, rfl⟩⟩,
        ⟨x.1.2, by obtain ⟨_, y, rfl⟩ := x; exact ⟨y.2, rfl⟩⟩)
      invFun := fun x ↦ ⟨(x.1.1, x.2.1), by
        obtain ⟨⟨_, y, rfl⟩, ⟨_, z, rfl⟩⟩ := x
        exact ⟨(y, z), rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma card_multiples_pi {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (n : ℕ) : Nat.card (multiples (∀ i, A i) n) = ∏ i, Nat.card (multiples (A i) n) := by
  rw [← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun x i ↦ ⟨x.1 i, by obtain ⟨_, y, rfl⟩ := x; exact ⟨y i, rfl⟩⟩
      invFun := fun x ↦ ⟨fun i ↦ (x i).1, by
        choose y hy using fun i ↦ (x i).2
        exact ⟨y, funext hy⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma card_multiples_zmod {p : ℕ} (hp : p.Prime) (e j : ℕ) :
    Nat.card (multiples (ZMod (p ^ e)) (p ^ j)) = p ^ (e - j) := by
  have h : multiples (ZMod (p ^ e)) (p ^ j) =
      AddSubgroup.zmultiples ((p ^ j : ℕ) : ZMod (p ^ e)) := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le_of_mem ⟨1, ?_⟩)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
      change k • ((p ^ j : ℕ) : ZMod (p ^ e)) = p ^ j • ((k : ℤ) : ZMod (p ^ e))
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_comm]
    · change p ^ j • (1 : ZMod (p ^ e)) = _
      rw [nsmul_eq_mul, mul_one]
  rw [h, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (pow_ne_zero _ hp.ne_zero)]
  rcases le_total j e with hj | hj
  · rw [Nat.gcd_eq_right (pow_dvd_pow p hj), Nat.pow_div hj hp.pos]
  · rw [Nat.gcd_eq_left (pow_dvd_pow p hj), Nat.div_self (pow_pos hp.pos _),
      Nat.sub_eq_zero_of_le hj, pow_zero]

lemma card_multiples_one : Nat.card (multiples G 1) = Nat.card G := by
  rw [show multiples G 1 = ⊤ from (AddSubgroup.eq_top_iff' _).2 fun x ↦ ⟨x, one_nsmul x⟩]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

lemma card_multiples_eq_one {p h j : ℕ} (hG : ∀ x : G, p ^ h • x = 0) (hj : h ≤ j) :
    Nat.card (multiples G (p ^ j)) = 1 := by
  refine AddSubgroup.card_eq_one.2 ((AddSubgroup.eq_bot_iff_forall _).2 ?_)
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  change p ^ (h + k) • y = 0
  rw [pow_add, mul_nsmul', hG]

/-! ## The exponents -/

/-- *The decomposition*, for a group killed by a power of $`p`. -/
lemma exists_exponents {p h : ℕ} (hp : p.Prime) [Finite G] (hh : ∀ x : G, p ^ h • x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, 0 < e i) ∧
      Nonempty (G ≃+ ∀ i, ZMod (p ^ e i)) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have g : G ≃+ ∀ i, ZMod (n i) := f.trans (DirectSum.addEquivProd _)
  have hd : ∀ i, n i ∣ p ^ h := fun i ↦ by
    have h1 := congrFun (congrArg g (hh (g.symm (Pi.single i 1)))) i
    rw [map_nsmul, g.apply_symm_apply, map_zero, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul,
      mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  choose e he hne using fun i ↦ (Nat.dvd_prime_pow hp).1 (hd i)
  obtain rfl : n = fun i ↦ p ^ e i := funext hne
  exact ⟨ι, inferInstance, e, fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have := hn i
    simp only [h0, pow_zero] at this
    exact absurd this (lt_irrefl _), ⟨g⟩⟩

/-- The orders give the sums of the exponents. -/
lemma sum_sub_eq {p : ℕ} (hp : p.Prime) {ι : Type} [Fintype ι] {e : ι → ℕ}
    (f : G ≃+ ∀ i, ZMod (p ^ e i)) (j : ℕ) :
    Nat.card (multiples G (p ^ j)) = p ^ ∑ i, (e i - j) := by
  rw [card_multiples_congr f, card_multiples_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ card_multiples_zmod hp _ _

/-- Two families of positive numbers with the same truncated sums have the same values, each equally
often. -/
lemma card_fiber_eq {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → ℕ} {d : κ → ℕ}
    (he : ∀ i, 0 < e i) (hd : ∀ i, 0 < d i) (h : ∀ j, ∑ i, (e i - j) = ∑ i, (d i - j)) (c : ℕ) :
    Fintype.card {i // e i = c} = Fintype.card {i // d i = c} := by
  classical
  -- the second difference of the truncated sums counts the value
  have key : ∀ {κ : Type} [Fintype κ] (d : κ → ℕ) (c : ℕ), 0 < c →
      Fintype.card {i // d i = c} + 2 * ∑ i, (d i - c) =
        ∑ i, (d i - (c - 1)) + ∑ i, (d i - (c + 1)) := by
    intro κ _ d c hc
    rw [Fintype.card_subtype, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> lia
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h1 : IsEmpty {i // e i = 0} := ⟨fun i ↦ (he i.1).ne' i.2⟩
    have h2 : IsEmpty {i // d i = 0} := ⟨fun i ↦ (hd i.1).ne' i.2⟩
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  · have h1 := key e c hc
    have h2 := key d c hc
    rw [h, h, h] at h1
    lia

/-- *A finite abelian $`p`-group is known from the orders of its multiples.* -/
theorem nonempty_addEquiv_of_card_multiples {p h : ℕ} (hp : p.Prime) [Finite G] [Finite H]
    (hG : ∀ x : G, p ^ h • x = 0) (hH : ∀ x : H, p ^ h • x = 0)
    (hc : ∀ j < h, Nat.card (multiples G (p ^ j)) = Nat.card (multiples H (p ^ j))) :
    Nonempty (G ≃+ H) := by
  classical
  obtain ⟨ι, _, e, he, ⟨f⟩⟩ := exists_exponents hp hG
  obtain ⟨κ, _, d, hd, ⟨g⟩⟩ := exists_exponents hp hH
  have hs : ∀ j, ∑ i, (e i - j) = ∑ i, (d i - j) := fun j ↦ by
    refine Nat.pow_right_injective hp.two_le ?_
    change p ^ _ = p ^ _
    rw [← sum_sub_eq hp f, ← sum_sub_eq hp g]
    rcases lt_or_ge j h with hj | hj
    · exact hc j hj
    · rw [card_multiples_eq_one hG hj, card_multiples_eq_one hH hj]
  let σ : ι ≃ κ := Equiv.ofFiberEquiv fun c ↦ Fintype.equivOfCardEq (card_fiber_eq he hd hs c)
  have hσ : ∀ i, d (σ i) = e i := fun i ↦ Equiv.ofFiberEquiv_map _ i
  let φ : (∀ i, ZMod (p ^ e i)) ≃+ ∀ k, ZMod (p ^ d k) :=
    (AddEquiv.piCongrRight fun i ↦
      (ZMod.ringEquivCongr (congrArg (p ^ ·) (hσ i).symm)).toAddEquiv).trans
      { Equiv.piCongrLeft (fun k ↦ ZMod (p ^ d k)) σ with
        map_add' := fun x y ↦ (Equiv.piCongrLeft _ σ).symm.injective (by
          funext i
          simp) }
  exact ⟨f.trans (φ.trans g.symm)⟩

/-- *Groups with three layers*, the case needed for the stem $`96`: the orders of $`G`, $`pG`
and $`p^2G` give $`(\mathbb{Z}/p)^n \oplus (\mathbb{Z}/p^2)^k \oplus (\mathbb{Z}/p^3)^m`. -/
theorem nonempty_addEquiv_of_three_layers {p n k m : ℕ} [Fact p.Prime]
    (h1 : Nat.card G = p ^ (n + 2 * k + 3 * m)) (h2 : Nat.card (multiples G p) = p ^ (k + 2 * m))
    (h3 : Nat.card (multiples G (p ^ 2)) = p ^ m) (h4 : ∀ x : G, p ^ 3 • x = 0) :
    Nonempty (G ≃+ (Fin n → ZMod (p ^ 1)) × (Fin k → ZMod (p ^ 2)) × (Fin m → ZMod (p ^ 3))) := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h1]; exact pow_ne_zero _ hp.ne_zero)
  have hc : ∀ j, Nat.card (multiples ((Fin n → ZMod (p ^ 1)) × (Fin k → ZMod (p ^ 2)) ×
      (Fin m → ZMod (p ^ 3))) (p ^ j)) = p ^ ((1 - j) * n + ((2 - j) * k + (3 - j) * m)) :=
    fun j ↦ by
      simp only [card_multiples_prod, card_multiples_pi, card_multiples_zmod hp,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
  have hk : ∀ e : ℕ, e ≤ 3 → ∀ x : ZMod (p ^ e), p ^ 3 • x = 0 := fun e he x ↦ by
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p he), zero_mul]
  refine nonempty_addEquiv_of_card_multiples hp h4 (fun x ↦ Prod.ext (funext fun i ↦
    hk 1 (by lia) _) (Prod.ext (funext fun i ↦ hk 2 (by lia) _)
      (funext fun i ↦ hk 3 (by lia) _))) fun j hj ↦ ?_
  rw [hc]
  have h5 : j = 0 ∨ j = 1 ∨ j = 2 := by lia
  rcases h5 with rfl | rfl | rfl
  · rw [pow_zero, card_multiples_one, h1]
    congr 1
    ring
  · rw [pow_one, h2]
    congr 1
    ring
  · rw [h3]
    congr 1
    ring

/-! ## The count of filtrations -/

/-- *A subgroup with elements in $`k` filtrations has at least $`2^k` elements.* -/
theorem FiniteFiltration.two_pow_le_card {G : Type*} [AddCommGroup G] [Finite G]
    (F : FiniteFiltration G) (T : AddSubgroup G) {l : List ℤ} (hl : l.Pairwise (· < ·))
    (h : ∀ s ∈ l, ∃ t ∈ T, t ∈ F.stage s ∧ t ∉ F.stage (s + 1)) {m : ℤ} (hm : ∀ s ∈ l, m ≤ s) :
    2 ^ l.length ≤ Nat.card (T ⊓ F.stage m : AddSubgroup G) := by
  induction l generalizing m with
  | nil => exact Nat.card_pos
  | cons s l ih =>
    rw [List.pairwise_cons] at hl
    have h1 := ih hl.2 (fun t ht ↦ h t (List.mem_cons_of_mem _ ht)) (m := s + 1)
      fun t ht ↦ hl.1 t ht
    obtain ⟨t, ht, hs, hs'⟩ := h s List.mem_cons_self
    have h2 : T ⊓ F.stage (s + 1) ≤ T ⊓ F.stage m :=
      inf_le_inf_left _ (F.antitone (by have := hm s List.mem_cons_self; lia))
    have h3 := AddSubgroup.card_dvd_of_le h2
    have h4 : Nat.card (T ⊓ F.stage (s + 1) : AddSubgroup G) ≠
        Nat.card (T ⊓ F.stage m : AddSubgroup G) := fun h5 ↦ by
      have h6 := AddSubgroup.eq_of_le_of_card_ge h2 h5.ge
      have h7 : t ∈ T ⊓ F.stage (s + 1) := by
        rw [h6]
        exact ⟨ht, F.antitone (hm s List.mem_cons_self) hs⟩
      exact hs' h7.2
    have h5 : 0 < Nat.card (T ⊓ F.stage m : AddSubgroup G) := Nat.card_pos
    obtain ⟨k, hk⟩ := h3
    rw [List.length_cons, pow_succ]
    rcases k with _ | _ | k
    · lia
    · lia
    · rw [hk]
      nlinarith

end AtlasOfSpheres.Conditional
