import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# The 2-primary part of an abelian group

What the theorems on unstable groups need: the 2-primary part of a map, of a product, and of a
finite group whose order is known.

* `twoMap`: a homomorphism on the 2-primary parts.
* `twoEquiv`, `twoProd`: isomorphic groups, and products.
* `card_two`: the order of the 2-primary part is the 2-part of the order.
* `card_mul_card`: *counting along an exact sequence.*
* `nonempty_addEquiv_zmod`: a group of order $`n` with an element of order $`n`.

## Generality

Any abelian groups; the prime is $`2`, since `oddPart` is written for it.
-/

namespace AtlasOfSpheres.Conditional

/-- The 2-primary part of an abelian group: the elements of order a power of $`2`. -/
abbrev Two (G : Type*) [AddCommGroup G] : Type _ := AddCommGroup.primaryComponent G 2

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

lemma mem_two {x : A} : x ∈ AddCommGroup.primaryComponent A 2 ↔ ∃ n : ℕ, 2 ^ n • x = 0 := Iff.rfl

/-- A homomorphism on the 2-primary parts. -/
def twoMap (f : A →+ B) : Two A →+ Two B :=
  (f.comp (AddSubgroup.subtype _)).codRestrict _ fun x ↦ by
    obtain ⟨n, hn⟩ := mem_two.1 x.2
    exact mem_two.2 ⟨n, by
      rw [AddMonoidHom.comp_apply, ← map_nsmul]
      exact (congrArg f hn).trans (map_zero f)⟩

@[simp] lemma coe_twoMap (f : A →+ B) (x : Two A) : (twoMap f x : B) = f x := rfl

/-- Isomorphic groups have isomorphic 2-primary parts. -/
def twoEquiv (e : A ≃+ B) : Two A ≃+ Two B where
  toFun := twoMap e.toAddMonoidHom
  invFun := twoMap e.symm.toAddMonoidHom
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  map_add' := map_add _

/-- The 2-primary part of a product. -/
def twoProd : Two (A × B) ≃+ Two A × Two B where
  toFun x := (twoMap (AddMonoidHom.fst A B) x, twoMap (AddMonoidHom.snd A B) x)
  invFun x := twoMap (AddMonoidHom.inl A B) x.1 + twoMap (AddMonoidHom.inr A B) x.2
  left_inv x := Subtype.ext (by simp)
  right_inv x := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
  map_add' x y := by simp

/-- A group that a power of $`2` kills is its 2-primary part. -/
def twoSelf {n : ℕ} (h : ∀ x : A, 2 ^ n • x = 0) : Two A ≃+ A where
  toFun x := x
  invFun x := ⟨x, mem_two.2 ⟨n, h x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The 2-primary part of a group of order $`2`. -/
lemma nonempty_two_of_zmod (e : A ≃+ ZMod 2) : Nonempty (Two A ≃+ ZMod 2) :=
  ⟨(twoEquiv e).trans (twoSelf (n := 1) (by decide))⟩

lemma card_two_of_zmod (h : Nonempty (A ≃+ ZMod 2)) : Nat.card (Two A) = 2 := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := nonempty_two_of_zmod e
  rw [Nat.card_congr f.toEquiv, Nat.card_zmod]

/-- *The order of the 2-primary part*: the 2-part of the order. -/
theorem card_two {k m : ℕ} (h : Nat.card A = 2 ^ k * m) (hm : Odd m) :
    Nat.card (Two A) = 2 ^ k := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [h]; positivity [hm.pos])
  have : Finite (oddPart A) := inferInstance
  obtain ⟨e⟩ := nonempty_addEquiv_prod_oddPart (G := A)
  have h1 : Nat.card (Two A) * Nat.card (oddPart A) = 2 ^ k * m := by
    rw [← Nat.card_prod, ← Nat.card_congr e.toEquiv, h]
  have h2 : IsAddPGroup 2 (Two A) := fun x ↦ by
    obtain ⟨n, hn⟩ := mem_two.1 x.2
    exact ⟨n, Subtype.ext hn⟩
  obtain ⟨l, hl⟩ := h2.exists_card_eq
  have h3 : Odd (Nat.card (oddPart A)) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h4
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 h4
    obtain ⟨n, hn, hx'⟩ := x.2
    have h5 : addOrderOf x ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hx')
    exact Nat.not_even_iff_odd.2 hn (even_iff_two_dvd.2 (hx ▸ h5))
  rw [hl] at h1 ⊢
  have h4 : 2 ^ l ∣ 2 ^ k :=
    (Nat.Coprime.pow_left l (Nat.coprime_two_left.2 hm)).dvd_of_dvd_mul_right (Dvd.intro _ h1)
  have h5 : 2 ^ k ∣ 2 ^ l :=
    (Nat.Coprime.pow_left k (Nat.coprime_two_left.2 h3)).dvd_of_dvd_mul_right (Dvd.intro _ h1.symm)
  exact Nat.dvd_antisymm h4 h5

/-- The order of a finite group and of its 2-primary part. -/
theorem exists_card_eq_two_mul [Finite A] : ∃ m, Odd m ∧ Nat.card A = Nat.card (Two A) * m := by
  obtain ⟨k, m, h2, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := A)).ne' 2
    (by decide)
  have hm : Odd m := Nat.not_even_iff_odd.1 fun h ↦ h2 (even_iff_two_dvd.1 h)
  exact ⟨m, hm, by rw [card_two h hm, h]⟩

/-- *Counting along an exact sequence* $`A \to B \to C \to D`: the order of $`C` times that of the
image of $`A` is the order of $`B` times that of the image in $`D`. -/
theorem card_mul_card {p : A →+ B} {e : B →+ C} {h : C →+ D} (h1 : ∀ x, e x = 0 ↔ x ∈ p.range)
    (h2 : ∀ x, h x = 0 ↔ x ∈ e.range) :
    Nat.card C * Nat.card p.range = Nat.card B * Nat.card h.range := by
  have k1 : e.ker = p.range := AddSubgroup.ext h1
  have k2 : h.ker = e.range := AddSubgroup.ext h2
  rw [← StemSpectralSequence.card_ker_mul_card_range h,
    ← StemSpectralSequence.card_ker_mul_card_range e, k1, k2]
  ring

/-- A group of order $`n` with an element of order $`n` is cyclic. -/
theorem nonempty_addEquiv_zmod {n : ℕ} (hn : n ≠ 0) (h : Nat.card A = n) {x : A}
    (hx : addOrderOf x = n) : Nonempty (A ≃+ ZMod n) := by
  have : Finite A := Nat.finite_of_card_ne_zero (h ▸ hn)
  have : IsAddCyclic A := isAddCyclic_of_addOrderOf_eq_card x (hx.trans h.symm)
  exact ⟨((ZMod.ringEquivCongr h.symm).toAddEquiv.trans
    (zmodAddCyclicAddEquiv inferInstance)).symm⟩

/-- A group of order $`2`. -/
theorem nonempty_addEquiv_of_card_two (h : Nat.card A = 2) : Nonempty (A ≃+ ZMod 2) := by
  have : Finite A := Nat.finite_of_card_ne_zero (h ▸ two_ne_zero)
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (h ▸ one_lt_two)
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact nonempty_addEquiv_zmod two_ne_zero h (addOrderOf_eq_prime
    (addOrderOf_dvd_iff_nsmul_eq_zero.1 (h ▸ addOrderOf_dvd_natCard x)) hx)

end AtlasOfSpheres.Conditional
