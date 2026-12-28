import AtlasOfSpheres.Theory.Classical.StableStemTorsion
import AtlasOfSpheres.Theory.Conditional.ThreePrimary
import AtlasOfSpheres.Theory.Conditional.TwoPrimary110

/-!
# Conditional: the whole stem 110 from named hypotheses

*Conditional.* This file puts `ThreePrimary.lean` and `TwoPrimary110.lean` together. The conclusion
of `stableStem_110` is, word for word, the statement of the atlas entry `classical_stable_pi_110`;
but the theorem has hypotheses that are not proved in Lean, so it does not prove the entry.

*The hypotheses*: those of the two files, and one more (`OnlyTwoAndThree`): the stem has no elements
of prime order $`p \geq 5` (Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd
ed., Theorems 1.1.13 and 1.1.14: the second lists the cokernel of $`J` up to the dimension
$`3pq - 6 \geq 114`, and nothing of it is in the stem 110). That all elements have finite order is a
theorem (`addOrderOf_stableStem_ne_zero`).

## Generality

`nonempty_addEquiv_prod_primaryComponent` is for any abelian group whose elements all have finite
order divisible by no prime but $`2` and $`3`.
-/

namespace AtlasOfSpheres.Conditional

open TauCeti

/-- No element has prime order $`p \geq 5`. -/
structure OnlyTwoAndThree (G : Type*) [AddCommGroup G] : Prop where
  /-- There is nothing at the primes from $`5` on. -/
  no_order : ∀ p, p.Prime → 5 ≤ p → ∀ x : G, addOrderOf x ≠ p

/-- *A torsion group with only $`2` and $`3` is the sum of its 2-primary and its 3-primary part.* -/
theorem nonempty_addEquiv_prod_primaryComponent {G : Type*} [AddCommGroup G]
    (ht : ∀ x : G, addOrderOf x ≠ 0) (h : OnlyTwoAndThree G) :
    Nonempty (G ≃+ AddCommGroup.primaryComponent G 2 × AddCommGroup.primaryComponent G 3) := by
  let f : AddCommGroup.primaryComponent G 2 × AddCommGroup.primaryComponent G 3 →+ G :=
    (AddSubgroup.subtype _).coprod (AddSubgroup.subtype _)
  refine ⟨(AddEquiv.ofBijective f ⟨?_, fun x ↦ ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, m, ha⟩, ⟨b, n, hb⟩⟩ hab
    have hab : a + b = 0 := hab
    have h1 : addOrderOf a ∣ 2 ^ m := addOrderOf_dvd_of_nsmul_eq_zero ha
    have h2 : addOrderOf a ∣ 3 ^ n := by
      rw [eq_neg_of_add_eq_zero_left hab, addOrderOf_neg]
      exact addOrderOf_dvd_of_nsmul_eq_zero hb
    have h3 := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow m n (by decide : Nat.Coprime 2 3)) h1 h2
    have ha0 : a = 0 := AddMonoid.addOrderOf_eq_one_iff.1 h3
    subst ha0
    rw [zero_add] at hab
    exact Prod.ext rfl (Subtype.ext hab)
  · have hn : addOrderOf x ≠ 0 := ht x
    obtain ⟨a, n, h2, hn2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
    have hn0 : n ≠ 0 := fun h0 ↦ hn (by rw [hn2, h0, mul_zero])
    obtain ⟨b, k, h3, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 3 (by decide)
    -- no other prime divides the order
    have hk1 : k = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hne
      have hp2 : p ≠ 2 := fun h0 ↦ h2 (hk ▸ (h0 ▸ hpk).mul_left _)
      have hp3 : p ≠ 3 := fun h0 ↦ h3 (h0 ▸ hpk)
      have hp4 : p ≠ 4 := fun h0 ↦ absurd (h0 ▸ hp) (by decide)
      have hd : p ∣ addOrderOf x := by
        rw [hn2, hk]
        exact (hpk.mul_left _).mul_left _
      have := hp.two_le
      exact h.no_order p hp (by lia) ((addOrderOf x / p) • x)
        (addOrderOf_nsmul_addOrderOf_sub hn hd)
    have ho : addOrderOf x = 2 ^ a * 3 ^ b := by rw [hn2, hk, hk1, mul_one]
    have h0 : (2 ^ a * 3 ^ b) • x = 0 := ho ▸ addOrderOf_nsmul_eq_zero x
    have hc : IsCoprime ((2 : ℤ) ^ a) (3 ^ b) := IsCoprime.pow (by norm_num)
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨(⟨(v * 3 ^ b) • x, a, ?_⟩, ⟨(u * 2 ^ a) • x, b, ?_⟩), ?_⟩
    · rw [mul_smul, smul_comm]
      have : (2 ^ a) • (3 ^ b : ℤ) • x = 0 := by
        rw [← h0, mul_nsmul']
        norm_cast
      rw [this, smul_zero]
    · rw [mul_smul, smul_comm]
      have : (3 ^ b) • (2 ^ a : ℤ) • x = 0 := by
        rw [← h0, mul_comm, mul_nsmul']
        norm_cast
      rw [this, smul_zero]
    · change (v * 3 ^ b) • x + (u * 2 ^ a) • x = x
      rw [← add_smul, add_comm, huv, one_smul]

/-- *The stem from its parts*: without other primes, and with the groups at $`2` and $`3`. -/
theorem stableStem_110_of_parts (h₀ : OnlyTwoAndThree (StableStem 110))
    (h₂ : Nonempty (TwoPrimaryStem 110 ≃+ (Fin 8 → ZMod 2) × (Fin 2 → ZMod 4)))
    (h₃ : Nonempty (ThreePrimaryStem 110 ≃+ (Fin 2 → ZMod 3))) :
    Nonempty (StableStem 110 ≃+
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
        (ZMod 4 × ZMod 4) × (ZMod 3 × ZMod 3)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_primaryComponent
    (addOrderOf_stableStem_ne_zero (by norm_num)) h₀
  obtain ⟨e₂⟩ := h₂
  obtain ⟨e₃⟩ := h₃
  obtain ⟨f⟩ := nonempty_addEquiv_of_card (p := 2) (n := 8)
    (G := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  let g (R : Type) [AddCommGroup R] : (Fin 2 → R) ≃+ R × R :=
    { (finTwoArrowEquiv R) with map_add' := fun _ _ ↦ rfl }
  exact ⟨e.trans ((e₂.prodCongr e₃).trans (AddEquiv.prodAssoc.trans
    (f.symm.prodCongr ((g (ZMod 4)).prodCongr (g (ZMod 3))))))⟩

/-- *Conditional: $`\pi^s_{110}` is
$`(\mathbb{Z}/2)^8 \oplus (\mathbb{Z}/4)^2 \oplus (\mathbb{Z}/3)^2`.* The conclusion is the
statement of the atlas entry `classical_stable_pi_110`; the hypotheses are not proved in Lean. -/
theorem stableStem_110 (h₀ : OnlyTwoAndThree (StableStem 110))
    -- the Adams spectral sequence at 2
    {E₂ : StemSpectralSequence} (h₂ : HasRows E₂ 110 rows110)
    (C₂ : ConvergesTo E₂ 110 (TwoPrimaryStem 110)) (d : Doubles C₂)
    (K : CofibreRows imageRows110 (TwoPrimaryStem 110)) (t : TmfDetection C₂)
    -- the Adams–Novikov spectral sequence at 3
    {E₃ : StemSpectralSequence} (h₃ : PageInputs E₃)
    (C₃ : ConvergesTo E₃ 110 (ThreePrimaryStem 110)) (hx : Lift110 C₃) :
    Nonempty (StableStem 110 ≃+
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
        (ZMod 4 × ZMod 4) × (ZMod 3 × ZMod 3)) :=
  stableStem_110_of_parts h₀ (twoPrimary_stableStem_110 h₂ C₂ d K t)
    (threePrimary_stableStem_110 h₃ C₃ hx)

end AtlasOfSpheres.Conditional
