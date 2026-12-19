import AtlasOfSpheres.Theory.Groups.JHomomorphism
import AtlasOfSpheres.Theory.Groups.ClassicalStableGroups
import AtlasOfSpheres.Theory.Classical.Freudenthal

/-!
# The two rules of `J` in the stable range, reduced to the stable `J` and Adams' theorem

The atlas has two rules for `J : πᵢ(SO(n)) → πᵢ₊ₙ(Sⁿ)` (`jHom`) with `n ≥ i + 2`:
`j_stable_injective` (one-to-one for `i ≡ 0, 1 mod 8`) and `j_stable_surjective` (onto for
`i = 1, 3, 7, 11`). Both are Adams' theorems on the stable `J : πᵢ(SO) → πˢᵢ` (*On the groups
J(X) IV*, Topology 5 (1966), Theorems 1.1, 1.3, 1.5, 1.6), carried to `SO(n)` by the stable range.

This file proves the carrying, and states the two theorems it rests on as named hypotheses:

* `StableJ`: **`J` is stable** (G. W. Whitehead): there is a homomorphism `πᵢ(SO) → πˢᵢ` through
  which `J` on `SO(n)` factors, up to sign, for `n ≥ i + 2`. It is constructed in
  `Theory/Groups/JStableHom.lean` (`JSuspension.stableJ`, with the sign `+1`), from the homotopy
  of `Theory/Groups/JSuspensionHomotopy.lean`; it stays a structure here so that this file does
  not depend on that construction.
* `AdamsImageOfJ`: **Adams' theorem** on the image of the stable `J`, in the two forms of the rules.

What is proved: in the stable range both stabilizations are bijective, `πᵢ(SO(n)) → πᵢ(SO)`
(`stabSO_bijective`) and `πᵢ₊ₙ(Sⁿ) → πˢᵢ` (Freudenthal, `bijective_stabClassical`), so `J` on
`SO(n)` is one-to-one, or onto, exactly when the stable `J` is (`injective_jHom_iff`,
`surjective_jHom_iff`). With the two hypotheses this gives both rules (`injective_jHom_of_adams`,
`surjective_jHom_of_adams`), in the form of the generated statements.

## References

* J. F. Adams, *On the groups J(X) IV*, Topology 5 (1966), 21–71, §1.
* G. W. Whitehead, *On the homotopy groups of spheres and rotation groups*, Ann. of Math. 43
  (1942), 634–640.
-/

namespace AtlasOfSpheres

/-- **The stable `J`-homomorphism**, a named hypothesis (G. W. Whitehead): a homomorphism
`πᵢ(SO) → πˢᵢ` through which `J : πᵢ(SO(n)) → πᵢ₊ₙ(Sⁿ)`, followed by the stabilization, factors up
to sign for every `n ≥ i + 2`. -/
structure StableJ where
  /-- The stable `J : πᵢ(SO) → πˢᵢ`. -/
  toHom : ∀ (i : ℕ) [NeZero i], Additive (SOStablePi i) →+ StableStem (i : ℤ)
  /-- `J` on `SO(n)` factors through the stable `J`, up to a sign. -/
  factor : ∀ (n i d : ℕ) [NeZero i] [NeZero d] (hn : 0 < n) (h : d = i + n), i + 2 ≤ n →
    ∃ ε : ℤˣ, ∀ a, stabClassical n d i (jHom n i d hn h a) = (ε : ℤ) • toHom i (stabSO n i a)

/-- **Adams' theorem on the image of `J`**, a named hypothesis: the stable `J` is one-to-one in the
degrees `i ≡ 0, 1 mod 8` (Adams, Theorems 1.1 and 1.3; `πᵢ(SO) = ℤ/2` there, by Bott) and onto
in the degrees `1, 3, 7, 11` (Theorems 1.5, 1.6: its image has the order of the stem there). -/
structure AdamsImageOfJ (J : StableJ) : Prop where
  injective : ∀ (i : ℕ) [NeZero i], i % 8 = 0 ∨ i % 8 = 1 → Function.Injective (J.toHom i)
  surjective : ∀ (i : ℕ) [NeZero i], i = 1 ∨ i = 3 ∨ i = 7 ∨ i = 11 →
    Function.Surjective (J.toHom i)

variable (J : StableJ)

/-- Multiplication by a unit of `ℤ` is bijective. -/
theorem bijective_units_smul {A : Type*} [AddCommGroup A] (ε : ℤˣ) :
    Function.Bijective fun x : A => (ε : ℤ) • x :=
  Function.Involutive.bijective fun x => by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- In the stable range, `J` on `SO(n)` is the stable `J` up to two bijections and a sign. -/
theorem jHom_factor {n i d : ℕ} [NeZero i] [NeZero d] (hn : 0 < n) (h : d = i + n)
    (hi : i + 2 ≤ n) : ∃ ε : ℤˣ, ⇑(stabClassical n d i) ∘ ⇑(jHom n i d hn h) =
      (fun x => (ε : ℤ) • x) ∘ ⇑(J.toHom i) ∘ ⇑(stabSO n i) := by
  obtain ⟨ε, hε⟩ := J.factor n i d hn h hi
  exact ⟨ε, funext hε⟩

/-- In the stable range `n ≥ i + 2`, the stabilization `πᵢ₊ₙ(Sⁿ) → πˢᵢ` is bijective
(Freudenthal). -/
theorem bijective_stabClassical_of_stable {n i d : ℕ} [NeZero d] (h : d = i + n)
    (hi : i + 2 ≤ n) : Function.Bijective (stabClassical n d i) :=
  Freudenthal.bijective_stabClassical (by omega) (by omega)

/-- **In the stable range `J` on `SO(n)` is one-to-one exactly when the stable `J` is.** -/
theorem injective_jHom_iff {n i d : ℕ} [NeZero i] [NeZero d] (hn : 0 < n) (h : d = i + n)
    (hi : i + 2 ≤ n) :
    Function.Injective (jHom n i d hn h) ↔ Function.Injective (J.toHom i) := by
  obtain ⟨ε, hε⟩ := jHom_factor J hn h hi
  rw [← (bijective_stabClassical_of_stable h hi).injective.of_comp_iff, hε,
    (bijective_units_smul ε).injective.of_comp_iff,
    Function.Injective.of_comp_iff' _ (stabSO_bijective n i (by omega))]

/-- **In the stable range `J` on `SO(n)` is onto exactly when the stable `J` is.** -/
theorem surjective_jHom_iff {n i d : ℕ} [NeZero i] [NeZero d] (hn : 0 < n) (h : d = i + n)
    (hi : i + 2 ≤ n) :
    Function.Surjective (jHom n i d hn h) ↔ Function.Surjective (J.toHom i) := by
  obtain ⟨ε, hε⟩ := jHom_factor J hn h hi
  rw [← Function.Surjective.of_comp_iff' (bijective_stabClassical_of_stable h hi), hε,
    Function.Surjective.of_comp_iff' (bijective_units_smul ε),
    Function.Surjective.of_comp_iff _ (stabSO_bijective n i (by omega)).surjective]

/-- The rule `j_stable_injective`, from the two named hypotheses, in the form of the generated
statement. -/
theorem injective_jHom_of_adams (hA : AdamsImageOfJ J) (n i : ℤ)
    (h : i ≥ 1 ∧ n ≥ i + 2 ∧ (i % 8 = 0 ∨ i % 8 = 1)) (h1 : 1 ≤ n) (_h2 : 0 ≤ i)
    (h3 : 0 ≤ n + i) [NeZero i.toNat] [NeZero (Int.toNat (n + i))] :
    Function.Injective (jHom n.toNat i.toNat (Int.toNat (n + i)) (by omega) (by omega)) :=
  (injective_jHom_iff J _ _ (by omega)).2 (hA.injective _ (by omega))

/-- The rule `j_stable_surjective`, from the two named hypotheses, in the form of the generated
statement. -/
theorem surjective_jHom_of_adams (hA : AdamsImageOfJ J) (n i : ℤ)
    (h : n ≥ i + 2 ∧ (i = 1 ∨ i = 3 ∨ i = 7 ∨ i = 11)) (h1 : 1 ≤ n) (h2 : 0 ≤ i)
    (h3 : 0 ≤ n + i) [NeZero i.toNat] [NeZero (Int.toNat (n + i))] :
    Function.Surjective (jHom n.toNat i.toNat (Int.toNat (n + i)) (by omega) (by omega)) :=
  (surjective_jHom_iff J _ _ (by omega)).2 (hA.surjective _ (by omega))

end AtlasOfSpheres
