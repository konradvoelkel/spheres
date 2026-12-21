module

public import Mathlib
public import TauCeti.RingTheory.MilnorK.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic

/-!
# Milnor–Witt K-theory of fields: target signatures

The roadmap is `README.md`; this file is not the roadmap and is not exhaustive. It suggests forms
for the definitions of Layer 1 — the ring `K_*ᴹᵂ(R)` of a commutative ring by its presentation, its
grading, the elements `⟨a⟩`, `h`, `ε`, the map to Tau Ceti's Milnor K-theory and the map to the
Laurent polynomials over the Witt ring — and states, each admitted with `sorry`, the theorems of
Layer 1 that are statable against the pinned Mathlib and Tau Ceti:

* `⟨ab⟩ = ⟨a⟩⟨b⟩` and the centrality of `⟨a⟩` over a ring, and `ε`-graded commutativity over a
  field (§1.1.2, §1.1.3);
* the grading is internal and multiplicative, and the generators of each degree (§1.2.1, §1.2.2);
* `K_*ᴹᵂ(R)/(η) ≅ K_*ᴹ(R)`: the map to `TauCeti.MilnorK` is onto in every degree and its kernel is
  `η K_*ᴹᵂ(R)` (§1.3.1);
* `K_0ᴹᵂ(F) ≅ GW(F)` as rings and `K_{−n}ᴹᵂ(F) ≅ W(F)` for `n ≥ 1`, when `2` is invertible (§1.6.2);
* `K_*ᴹᵂ(F)[η⁻¹] ≅ W(F)[t, t⁻¹]`, as the vanishing of the kernel after multiplying by a power of
  `η` and surjectivity up to a power of `η`, when `2` is invertible (§1.6.3);
* `Kₙᴹᵂ(F) → Iⁿ(F)` has kernel `h Kₙᴹᵂ(F)`, which is `K_*ᵂ(F) ≅ I^*(F)`, and the fibre square, as
  the statement that the kernel of `Kₙᴹᵂ(F) → Kₙᴹ(F)` maps isomorphically onto `Iⁿ⁺¹(F)`, when `2`
  is invertible (§1.7.3, §1.8.1);
* the case of a field in which every unit is a square, in every characteristic (§1.8.2).

Headline theorems of Layer 1 that are not statable at the pins, with what each lacks:

* every statement of §§1.4–1.8 that involves `GW(F)`, `W(F)` or `Iⁿ(F)` in characteristic two:
  Tau Ceti's `TauCeti.WittGrothendieckRing`, `TauCeti.WittRing` and `TauCeti.fundamentalIdeal` are
  rings of quadratic forms and assume `2` invertible, and there is no Grothendieck–Witt ring of
  symmetric bilinear forms, which §1.4.1 constructs;
* the presentation of `GW(F)` (§1.5.1) and of the degree-`n` group (§1.2.3): they are statable, but
  their natural form is a universal property whose statement is longer than its content; the README
  is definitive.
-/

@[expose] public section

namespace TauCetiRoadmap.MilnorWittKTheory

open TauCeti FreeAlgebra

universe u

noncomputable section

/-! ## Layer 1: the presentation and quadratic forms -/

section Ring

variable (R : Type u) [CommRing R]

/-- The generators of Milnor–Witt K-theory: a symbol `[u]` of degree `1` for each unit `u`, and
`η` of degree `−1`. -/
inductive Gen : Type u
  | sym (u : Rˣ)
  | eta

/-- The relations MW1–MW4 of Milnor–Witt K-theory (§1.1.1): the Steinberg relation for units adding
to one, the twisted additivity `[ab] = [a] + [b] + η[a][b]`, the commutation `η[a] = [a]η`, and
`η h = 0` with `h = η[−1] + 2`. -/
inductive Rel : FreeAlgebra ℤ (Gen R) → FreeAlgebra ℤ (Gen R) → Prop
  | steinberg (a b : Rˣ) (h : (a : R) + b = 1) : Rel (ι ℤ (.sym a) * ι ℤ (.sym b)) 0
  | mul (a b : Rˣ) :
      Rel (ι ℤ (.sym (a * b)))
        (ι ℤ (.sym a) + ι ℤ (.sym b) + ι ℤ .eta * ι ℤ (.sym a) * ι ℤ (.sym b))
  | comm (a : Rˣ) : Rel (ι ℤ .eta * ι ℤ (.sym a)) (ι ℤ (.sym a) * ι ℤ .eta)
  | hyperbolic : Rel (ι ℤ .eta * (ι ℤ .eta * ι ℤ (.sym (-1)) + 2)) 0

/-- **Milnor–Witt K-theory** `K_*ᴹᵂ(R)` of a commutative ring (§1.1.1; Morel, Definition 2.1): the
free `ℤ`-algebra on `Gen R` modulo `Rel R`. For a field this is Hopkins–Morel's ring. -/
def MilnorWittK : Type u :=
  RingQuot (Rel R)

/-- The ring structure of `K_*ᴹᵂ(R)`. -/
instance : Ring (MilnorWittK R) :=
  inferInstanceAs (Ring (RingQuot (Rel R)))

/-- The `ℤ`-algebra structure of `K_*ᴹᵂ(R)`. -/
instance : Algebra ℤ (MilnorWittK R) :=
  inferInstanceAs (Algebra ℤ (RingQuot (Rel R)))

/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra ℤ (Gen R) →ₐ[ℤ] MilnorWittK R :=
  RingQuot.mkAlgHom ℤ (Rel R)

/-- The symbol `[u]` of a unit, of degree `1`. -/
def sym (u : Rˣ) : MilnorWittK R :=
  mk R (ι ℤ (.sym u))

/-- The element `η`, of degree `−1`. -/
def eta : MilnorWittK R :=
  mk R (ι ℤ .eta)

/-- The element `⟨a⟩ = 1 + η[a]` of degree `0`. -/
def unitClass (a : Rˣ) : MilnorWittK R :=
  1 + eta R * sym R a

/-- The hyperbolic element `h = 1 + ⟨−1⟩ = 2 + η[−1]`. -/
def hyp : MilnorWittK R :=
  1 + unitClass R (-1)

/-- The element `ε = −⟨−1⟩`, which governs graded commutativity. -/
def eps : MilnorWittK R :=
  -unitClass R (-1)

/-- The degree-`n` part `Kₙᴹᵂ(R)`: the subgroup spanned by the products `η^m [u₁]⋯[u_r]` with
`r − m = n` (§1.2.1). -/
def degree (n : ℤ) : AddSubgroup (MilnorWittK R) :=
  AddSubgroup.closure
    {x | ∃ (m : ℕ) (l : List Rˣ), (l.length : ℤ) - m = n ∧ x = eta R ^ m * (l.map (sym R)).prod}

/-- MW1, the Steinberg relation, in `K_*ᴹᵂ(R)`. -/
theorem sym_mul_sym_of_add_eq_one {a b : Rˣ} (h : (a : R) + b = 1) : sym R a * sym R b = 0 := by
  have := RingQuot.mkAlgHom_rel ℤ (Rel.steinberg a b h)
  rw [map_mul, map_zero] at this
  exact this

/-- MW4, `η h = 0`, in `K_*ᴹᵂ(R)` (§1.1.1). -/
theorem eta_mul_hyp : eta R * hyp R = 0 := by
  sorry

/-- `⟨ab⟩ = ⟨a⟩⟨b⟩` (§1.1.2; Morel, Lemma 2.5). -/
theorem unitClass_mul (a b : Rˣ) : unitClass R (a * b) = unitClass R a * unitClass R b := by
  sorry

/-- The elements `⟨a⟩` are central (§1.1.2; Morel, Lemma 2.5). -/
theorem commute_unitClass (a : Rˣ) (x : MilnorWittK R) : Commute (unitClass R a) x := by
  sorry

/-- The grading is internal: `K_*ᴹᵂ(R)` is the direct sum of the `Kₙᴹᵂ(R)` (§1.2.1). -/
theorem isInternal_degree : DirectSum.IsInternal (degree R) := by
  sorry

/-- The grading is multiplicative (§1.2.1). -/
theorem mul_mem_degree {m n : ℤ} {x y : MilnorWittK R} (hx : x ∈ degree R m)
    (hy : y ∈ degree R n) : x * y ∈ degree R (m + n) := by
  sorry

/-- For `n ≥ 1`, `Kₙᴹᵂ(R)` is spanned by the products of `n` symbols (§1.2.2; Morel, Lemma 2.6). -/
theorem degree_natCast_eq_closure {n : ℕ} (hn : 1 ≤ n) :
    degree R n =
      AddSubgroup.closure {x | ∃ l : List Rˣ, l.length = n ∧ x = (l.map (sym R)).prod} := by
  sorry

/-- For `n ≥ 0`, `K_{−n}ᴹᵂ(R)` is spanned by the elements `ηⁿ⟨u⟩` (§1.2.2; Morel, Lemma 2.6). -/
theorem degree_neg_natCast_eq_closure (n : ℕ) :
    degree R (-n) = AddSubgroup.closure (Set.range fun a : Rˣ ↦ eta R ^ n * unitClass R a) := by
  sorry

/-- The map `K_*ᴹᵂ(R) → K_*ᴹ(R)`, `[u] ↦ {u}`, `η ↦ 0` (§1.3.1). -/
noncomputable def toMilnorK : MilnorWittK R →+* MilnorK R :=
  (RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ fun
      | .sym u => MilnorK.ofUnit u
      | .eta => 0, by
    rintro x y (⟨a, b, h⟩ | ⟨a, b⟩ | ⟨a⟩ | _)
    · simpa using MilnorK.ofUnit_mul_ofUnit_of_add_eq_one h
    · simp [MilnorK.ofUnit_mul]
    · simp
    · simp⟩).toRingHom

/-- `toMilnorK` sends `[u]` to `{u}`. -/
theorem toMilnorK_sym (u : Rˣ) : toMilnorK R (sym R u) = MilnorK.ofUnit u := by
  sorry

/-- `toMilnorK` kills `η`. -/
theorem toMilnorK_eta : toMilnorK R (eta R) = 0 := by
  sorry

/-- `toMilnorK` maps `Kₙᴹᵂ(R)` onto `Kₙᴹ(R)` for `n ≥ 0` (§1.3.1). -/
theorem map_degree_toMilnorK (n : ℕ) :
    (degree R n).map (toMilnorK R).toAddMonoidHom = (MilnorK.degree R n).toAddSubgroup := by
  sorry

/-- **`K_*ᴹᵂ(R)/(η) ≅ K_*ᴹ(R)`**: the kernel of `toMilnorK` is `η K_*ᴹᵂ(R)` (§1.3.1; Morel,
Remark 2.2). -/
theorem toMilnorK_eq_zero_iff (x : MilnorWittK R) :
    toMilnorK R x = 0 ↔ ∃ y, x = eta R * y := by
  sorry

end Ring

section Field

variable (F : Type u) [Field F]

/-- **`ε`-graded commutativity** over a field: `xy = ε^{mn} yx` for `x` of degree `m` and `y` of
degree `n`; `ε² = 1`, so only the parity of `mn` matters (§1.1.3; Morel, Corollary 2.8). -/
theorem mul_comm_of_mem_degree {m n : ℤ} {x y : MilnorWittK F} (hx : x ∈ degree F m)
    (hy : y ∈ degree F n) : x * y = eps F ^ (m * n).natAbs * (y * x) := by
  sorry

/-- **Fields whose units are all squares** (§1.8.2; Morel, Proposition 2.13): `toMilnorK` is
injective in degrees `≥ 0`. -/
theorem eq_zero_of_toMilnorK_eq_zero_of_isSquare (hF : ∀ a : Fˣ, IsSquare a) (n : ℕ)
    {x : MilnorWittK F} (hx : x ∈ degree F n) (h0 : toMilnorK F x = 0) : x = 0 := by
  sorry

end Field

section Forms

variable (F : Type u) [Field F] [Invertible (2 : F)]

open LaurentPolynomial

/-- The class `⟨a⟩ ∈ GW(F)` of the rank-one form `a x²`. -/
noncomputable def gwUnit (a : Fˣ) : WittGrothendieckRing F :=
  toWittGrothendieck (Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩)

/-- The class `⟨a⟩ ∈ W(F)`. -/
noncomputable def wittUnit (a : Fˣ) : WittRing F :=
  WittRing.mk (gwUnit F a)

/-- The map `K_*ᴹᵂ(F) → W(F)[t, t⁻¹]`, `[u] ↦ (⟨u⟩ − 1)t`, `η ↦ t⁻¹` (§1.6.1; Morel,
Corollary 2.11 and Remark 2.12). The relations hold in `W(F)`: MW1 is `⟨⟨a, 1 − a⟩⟩ = 0`, MW2 is
`⟨ab⟩ = ⟨a⟩⟨b⟩`, MW4 is `h = 0`. -/
noncomputable def toWittLaurent : MilnorWittK F →+* LaurentPolynomial (WittRing F) :=
  (RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ fun
      | .sym u => C (wittUnit F u - 1) * T 1
      | .eta => T (-1), by
    sorry⟩).toRingHom

/-- `toWittLaurent` sends `Kₙᴹᵂ(F)` into `Iⁿ(F)tⁿ`, with `Iⁿ = W` for `n ≤ 0` (§1.6.1). -/
theorem exists_toWittLaurent_eq_of_mem_degree (n : ℕ) {x : MilnorWittK F}
    (hx : x ∈ degree F n) :
    ∃ w ∈ fundamentalIdeal F ^ n, toWittLaurent F x = C w * T n := by
  sorry

/-- **`K_0ᴹᵂ(F) ≅ GW(F)` as rings** (§1.6.2; Morel, Lemma 2.10; Déglise, Proposition 2.3.1):
`⟨a⟩ ↦ 1 + η[a]` is an injective ring homomorphism onto the degree-zero part. -/
theorem exists_ringHom_gw_degree_zero :
    ∃ φ : WittGrothendieckRing F →+* MilnorWittK F,
      (∀ a, φ (gwUnit F a) = unitClass F a) ∧ Function.Injective φ ∧
        Set.range φ = degree F 0 := by
  sorry

/-- **`K_{−n}ᴹᵂ(F) ≅ W(F)` for `n ≥ 1`** (§1.6.2; Morel, Lemma 2.10; Déglise,
Proposition 2.3.1): `⟨a⟩ ↦ ηⁿ⟨a⟩` is an injective additive map onto the degree-`−n` part. -/
theorem exists_addMonoidHom_witt_degree_neg (n : ℕ) (hn : 1 ≤ n) :
    ∃ ψ : WittRing F →+ MilnorWittK F,
      (∀ a, ψ (wittUnit F a) = eta F ^ n * unitClass F a) ∧ Function.Injective ψ ∧
        Set.range ψ = degree F (-n) := by
  sorry

/-- **`K_*ᴹᵂ(F)[η⁻¹] ≅ W(F)[t, t⁻¹]`**, injectivity (§1.6.3; Morel, Corollary 2.11): an element
killed by `toWittLaurent` is killed by a power of `η`. -/
theorem exists_eta_pow_mul_eq_zero_of_toWittLaurent_eq_zero {x : MilnorWittK F}
    (hx : toWittLaurent F x = 0) : ∃ k : ℕ, eta F ^ k * x = 0 := by
  sorry

/-- **`K_*ᴹᵂ(F)[η⁻¹] ≅ W(F)[t, t⁻¹]`**, surjectivity (§1.6.3): every `w tⁿ` is in the image after
lowering the degree by a power of `η`. -/
theorem exists_toWittLaurent_eq (w : WittRing F) (n : ℤ) :
    ∃ (k : ℕ) (x : MilnorWittK F),
      x ∈ degree F (n - k) ∧ toWittLaurent F x = C w * T (n - k) := by
  sorry

/-- **`K_*ᵂ(F) ≅ I^*(F)`** in degree `n ≥ 0` (§1.7.3; Morel 2004, Théorème 2.4; Morel,
Remark 2.12): the kernel of `Kₙᴹᵂ(F) → Iⁿ(F)` is `h Kₙᴹᵂ(F)`. Not elementary: it rests on the
Milnor conjecture for the Witt ring. -/
theorem toWittLaurent_eq_zero_iff (n : ℕ) {x : MilnorWittK F} (hx : x ∈ degree F n) :
    toWittLaurent F x = 0 ↔ ∃ y ∈ degree F n, x = hyp F * y := by
  sorry

/-- **The fibre square** `Kₙᴹᵂ(F) ≅ Kₙᴹ(F) ×_{Iⁿ/Iⁿ⁺¹} Iⁿ(F)` for `n ≥ 0`, in the form
`0 → Iⁿ⁺¹(F) → Kₙᴹᵂ(F) → Kₙᴹ(F) → 0` (§1.8.1; Morel 2004, Théorème 5.3 and Corollaire 5.4):
on the kernel of `toMilnorK` in degree `n`, `toWittLaurent` is injective with image `Iⁿ⁺¹(F)tⁿ`.
Together with `map_degree_toMilnorK` this is the cartesian square. -/
theorem fibreSquare (n : ℕ) :
    Set.InjOn (toWittLaurent F) {x | x ∈ degree F n ∧ toMilnorK F x = 0} ∧
      toWittLaurent F '' {x | x ∈ degree F n ∧ toMilnorK F x = 0} =
        {p | ∃ w ∈ fundamentalIdeal F ^ (n + 1), p = C w * T n} := by
  sorry

end Forms

end

end TauCetiRoadmap.MilnorWittKTheory
