import AtlasOfSpheres.Theory.Classical.StableStemTorsion
import AtlasOfSpheres.Theory.Conditional.TwoPrimary102
import AtlasOfSpheres.Theory.Conditional.TwoPrimary86
import AtlasOfSpheres.Theory.Conditional.TwoPrimary93
import AtlasOfSpheres.Theory.Conditional.TwoPrimary94
import AtlasOfSpheres.Theory.Conditional.TwoPrimary96

/-!
# Conditional: the whole stems 86, 93, 94, 96 and 102

*Conditional.* The theorems of this file put the 2-primary part of a stem and its odd part together.
The conclusion of each is, word for word, the statement of an atlas entry
(`classical_stable_pi_86`, `_93`, `_94`, `_96`, `_102`), but the hypotheses are not proved in Lean,
so nothing here proves an entry.

The odd part is not deduced: it is a hypothesis (`HasOddPart`), as it stands in the tables of
Ravenel. What Lean adds is that the stem is the sum of the two parts. For this it is enough that its
elements have finite order, and that is a theorem (`addOrderOf_stableStem_ne_zero`); that the stem
is finite is no hypothesis.

* `nonempty_addEquiv_prod_oddPart`: *an abelian group whose elements have finite order is the sum of
  its 2-primary part and of its odd part.*
* `stableStem_86`, `stableStem_93`, `stableStem_94`, `stableStem_96`, `stableStem_102`.

## Generality

The splitting is for any abelian group whose elements have finite order.

## References

* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed.: Theorems 1.1.13
  and 1.1.14, Tables A3.4 and A3.5.
* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres_, Theorem 2.1 and Table 1, for
  the stem $`86`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti

/-- The elements that are killed by an odd number. -/
def oddPart (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | ∃ k : ℕ, Odd k ∧ k • x = 0}
  zero_mem' := ⟨1, odd_one, smul_zero 1⟩
  add_mem' := by
    rintro x y ⟨k, hk, hx⟩ ⟨l, hl, hy⟩
    refine ⟨k * l, hk.mul hl, ?_⟩
    rw [smul_add, mul_nsmul, hx, smul_zero, zero_add, mul_nsmul', hy, smul_zero]
  neg_mem' := by
    rintro x ⟨k, hk, hx⟩
    exact ⟨k, hk, by rw [smul_neg, hx, neg_zero]⟩

/-- *A group with a given odd part.* -/
structure HasOddPart (G : Type*) [AddCommGroup G] (O : Type*) [AddCommGroup O] : Prop where
  /-- The odd part is $`O`. -/
  odd : Nonempty (oddPart G ≃+ O)

/-- *An abelian group whose elements have finite order is the sum of its 2-primary part and of its
odd part.* -/
theorem nonempty_addEquiv_prod_oddPart {G : Type*} [AddCommGroup G]
    (ht : ∀ x : G, addOrderOf x ≠ 0) :
    Nonempty (G ≃+ AddCommGroup.primaryComponent G 2 × oddPart G) := by
  let f : AddCommGroup.primaryComponent G 2 × oddPart G →+ G :=
    (AddSubgroup.subtype _).coprod (AddSubgroup.subtype _)
  refine ⟨(AddEquiv.ofBijective f ⟨?_, fun x ↦ ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, m, ha⟩, ⟨b, k, hk, hb⟩⟩ hab
    have hab : a + b = 0 := hab
    have h1 : addOrderOf a ∣ 2 ^ m := addOrderOf_dvd_of_nsmul_eq_zero ha
    have h2 : addOrderOf a ∣ k := by
      rw [eq_neg_of_add_eq_zero_left hab, addOrderOf_neg]
      exact addOrderOf_dvd_of_nsmul_eq_zero hb
    have h3 := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left m (Nat.coprime_two_left.2 hk)) h1 h2
    have ha0 : a = 0 := AddMonoid.addOrderOf_eq_one_iff.1 h3
    subst ha0
    rw [zero_add] at hab
    exact Prod.ext rfl (Subtype.ext hab)
  · have hn : addOrderOf x ≠ 0 := ht x
    obtain ⟨a, n, h2, ho⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
    have hodd : Odd n := Nat.not_even_iff_odd.1 fun h ↦ h2 (even_iff_two_dvd.1 h)
    have h0 : (2 ^ a * n) • x = 0 := ho ▸ addOrderOf_nsmul_eq_zero x
    obtain ⟨u, v, huv⟩ : IsCoprime ((2 ^ a : ℕ) : ℤ) (n : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hodd))
    refine ⟨(⟨(v * n) • x, a, ?_⟩, ⟨(u * (2 ^ a : ℕ)) • x, n, hodd, ?_⟩), ?_⟩
    · rw [mul_smul, smul_comm, natCast_zsmul, ← mul_nsmul', h0, smul_zero]
    · rw [mul_smul, smul_comm, natCast_zsmul, ← mul_nsmul', mul_comm, h0, smul_zero]
    · change (v * n) • x + (u * (2 ^ a : ℕ)) • x = x
      rw [← add_smul, add_comm, huv, one_smul]

/-- The stem from its two parts. -/
theorem HasOddPart.nonempty_addEquiv {k : ℤ} {O T : Type*} [AddCommGroup O] [AddCommGroup T]
    (h : HasOddPart (StableStem k) O)
    (h2 : Nonempty (AddCommGroup.primaryComponent (StableStem k) 2 ≃+ T))
    (hk : 0 < k := by norm_num) : Nonempty (StableStem k ≃+ T × O) := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_oddPart (addOrderOf_stableStem_ne_zero hk)
  obtain ⟨f⟩ := h.odd
  obtain ⟨g⟩ := h2
  exact ⟨e.trans (g.prodCongr f)⟩

/-- Elementary groups with the same order are isomorphic. -/
lemma nonempty_pi_addEquiv {A : Type*} [AddCommGroup A] {n : ℕ} (hA : Nat.card A = 2 ^ n)
    (h : ∀ x : A, 2 • x = 0) : Nonempty ((Fin n → ZMod 2) ≃+ A) :=
  (nonempty_addEquiv_of_card (p := 2) hA h).map AddEquiv.symm

/-- Two copies, written as a product. -/
def finTwoEquiv (R : Type*) [AddCommGroup R] : (Fin 2 → R) ≃+ R × R :=
  { finTwoArrowEquiv R with map_add' := fun _ _ ↦ rfl }

/-! ## The stems -/

/-- *Conditional: $`\pi^s_{86}` is $`(\mathbb{Z}/2)^4 \oplus (\mathbb{Z}/8)^2 \oplus \mathbb{Z}/3
\oplus \mathbb{Z}/5`*, the statement of `classical_stable_pi_86`. -/
theorem stableStem_86 (h : HasOddPart (StableStem 86) (ZMod 3 × ZMod 5))
    (H : Stem86Two (TwoPrimaryStem 86)) :
    Nonempty (StableStem 86 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 8 × ZMod 8) ×
      ZMod 3 × ZMod 5) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_86 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 4) (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (AddEquiv.prodAssoc.trans (f.prodCongr ((finTwoEquiv _).prodCongr
    (AddEquiv.refl _))))⟩

/-- *Conditional: $`\pi^s_{93}` is $`\mathbb{Z}/16 \oplus (\mathbb{Z}/2)^4 \oplus \mathbb{Z}/9
\oplus \mathbb{Z}/5 \oplus \mathbb{Z}/7`*, the statement of `classical_stable_pi_93`. -/
theorem stableStem_93 (h : HasOddPart (StableStem 93) (ZMod 9 × ZMod 5 × ZMod 7))
    (H : Stem93Two (TwoPrimaryStem 93)) :
    Nonempty (StableStem 93 ≃+ ZMod 16 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
      ZMod 9 × ZMod 5 × ZMod 7) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_93 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 4) (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((AddEquiv.prodComm.trans ((AddEquiv.refl _).prodCongr f)).prodCongr
    (AddEquiv.refl _)).trans AddEquiv.prodAssoc)⟩

/-- *Conditional: $`\pi^s_{94}` is $`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^5 \oplus
(\mathbb{Z}/3)^2`*, the statement of `classical_stable_pi_94`. -/
theorem stableStem_94 (h : HasOddPart (StableStem 94) (ZMod 3 × ZMod 3))
    (H : Stem94Two (TwoPrimaryStem 94)) :
    Nonempty (StableStem 94 ≃+ ZMod 4 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
      (ZMod 3 × ZMod 3)) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_94 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 5) (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((AddEquiv.prodComm.trans ((AddEquiv.refl _).prodCongr f)).prodCongr
    (AddEquiv.refl _)).trans AddEquiv.prodAssoc)⟩

/-- *Conditional: $`\pi^s_{96}` is $`\mathbb{Z}/8 \oplus (\mathbb{Z}/4)^2 \oplus
(\mathbb{Z}/2)^3`*, the statement of `classical_stable_pi_96`. There is no odd part. -/
theorem stableStem_96 (h : HasOddPart (StableStem 96) PUnit)
    (H : Stem96Two (TwoPrimaryStem 96)) :
    Nonempty (StableStem 96 ≃+ ZMod 8 × (ZMod 4 × ZMod 4) × (ZMod 2 × ZMod 2 × ZMod 2)) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_96 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 3) (A := ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (AddEquiv.prodUnique.trans (AddEquiv.prodComm.trans
    (((finTwoEquiv _).prodCongr (AddEquiv.refl _)).trans AddEquiv.prodComm |>.prodCongr f |>.trans
      AddEquiv.prodAssoc)))⟩

/-- *Conditional: $`\pi^s_{102}` is $`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^7 \oplus
(\mathbb{Z}/3)^2`*, the statement of `classical_stable_pi_102`. -/
theorem stableStem_102 (h : HasOddPart (StableStem 102) (ZMod 3 × ZMod 3))
    (H : Stem102Two (TwoPrimaryStem 102)) :
    Nonempty (StableStem 102 ≃+ ZMod 4 ×
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_102 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 7)
    (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((AddEquiv.prodComm.trans ((AddEquiv.refl _).prodCongr f)).prodCongr
    (AddEquiv.refl _)).trans AddEquiv.prodAssoc)⟩

end AtlasOfSpheres.Conditional
