import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# The 2-primary part of an abelian group

What the theorems on unstable groups need: the 2-primary part of a map and of a product, and orders.

* `twoMap`: a homomorphism on the 2-primary parts.
* `twoEquiv`, `twoProd`: isomorphic groups, and products.
* `card_mul_card`: *counting along an exact sequence.*
* `nonempty_addEquiv_zmod`: a group of order $`n` with an element of order $`n`.

## Generality

Any abelian groups; the prime is $`2`.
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
