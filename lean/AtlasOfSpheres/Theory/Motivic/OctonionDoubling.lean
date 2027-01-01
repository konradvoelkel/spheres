import TauCeti.Algebra.Octonion.Basic
import TauCeti.Algebra.CayleyDickson.Basic

/-!
# The split octonions as an iterated Cayley–Dickson double of `R × R`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

D. Dugger and D. Isaksen, *Motivic Hopf elements and relations* (arXiv:1307.6596), define the split
octonions by doubling `R × R`, with the involution that swaps the factors, twice. `doubleEquiv R` is
an isomorphism of this ring with the octonions of TauCeti, the Zorn vector matrices, for every
commutative ring `R`. It respects the involutions (`doubleEquiv_star`) and the norm
(`norm_doubleEquiv`).
-/

open TauCeti

namespace AtlasOfSpheres.OP2

variable (R : Type*)

/-- The ring `R × R`, with the involution that swaps the factors. -/
def SwapProd := R × R

namespace SwapProd

variable [CommRing R]

instance : CommRing (SwapProd R) := inferInstanceAs (CommRing (R × R))

instance : StarRing (SwapProd R) where
  star x := (x.2, x.1)
  star_involutive _ := rfl
  star_mul x y := Prod.ext (mul_comm x.2 y.2) (mul_comm x.1 y.1)
  star_add _ _ := rfl

variable {R}

@[simp] lemma star_one' (x : SwapProd R) : (star x).1 = x.2 := rfl
@[simp] lemma star_two (x : SwapProd R) : (star x).2 = x.1 := rfl
@[simp] lemma mul_one' (x y : SwapProd R) : (x * y).1 = x.1 * y.1 := rfl
@[simp] lemma mul_two (x y : SwapProd R) : (x * y).2 = x.2 * y.2 := rfl
@[simp] lemma add_one' (x y : SwapProd R) : (x + y).1 = x.1 + y.1 := rfl
@[simp] lemma add_two (x y : SwapProd R) : (x + y).2 = x.2 + y.2 := rfl
@[simp] lemma sub_one' (x y : SwapProd R) : (x - y).1 = x.1 - y.1 := rfl
@[simp] lemma sub_two (x y : SwapProd R) : (x - y).2 = x.2 - y.2 := rfl
@[simp] lemma neg_one' (x : SwapProd R) : (-x).1 = -x.1 := rfl
@[simp] lemma neg_two (x : SwapProd R) : (-x).2 = -x.2 := rfl
@[simp] lemma one_one : (1 : SwapProd R).1 = 1 := rfl
@[simp] lemma one_two : (1 : SwapProd R).2 = 1 := rfl
@[simp] lemma zero_one : (0 : SwapProd R).1 = 0 := rfl
@[simp] lemma zero_two : (0 : SwapProd R).2 = 0 := rfl

end SwapProd

variable [CommRing R]

/-- *The split octonions as an iterated double.* In terms of `i = (0, 1)` in the first double and
`l = (0, 1)` in the second, `((a, b), (c, d))` goes to `(a + b i) + (c + d i) l`, where `R × R` is
the diagonal of the Zorn matrices. -/
def doubleEquiv : CayleyDickson (CayleyDickson (SwapProd R)) ≃+* Octonion R where
  toFun x := ⟨x.fst.fst.1, x.fst.fst.2, ![x.fst.snd.1, x.snd.fst.1, -x.snd.snd.2],
    ![-x.fst.snd.2, -x.snd.fst.2, x.snd.snd.1]⟩
  invFun z := ⟨⟨(z.a, z.b), (z.v 0, -z.w 0)⟩, ⟨(z.v 1, -z.w 1), (z.w 2, -z.v 2)⟩⟩
  left_inv x := by
    ext <;> refine Prod.ext ?_ ?_ <;> simp
  right_inv z := by
    ext i
    · rfl
    · rfl
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  map_add' x y := by
    ext i
    · simp
    · simp
    · fin_cases i <;> simp [add_comm]
    · fin_cases i <;> simp [add_comm]
  map_mul' x y := by
    ext i
    · simp [dotProduct, Fin.sum_univ_three]
      ring
    · simp [dotProduct, Fin.sum_univ_three]
      ring
    · fin_cases i <;> simp [cross_apply] <;> ring
    · fin_cases i <;> simp [cross_apply] <;> ring

variable {R}

/-- The involution of the double is the conjugation of the octonions. -/
theorem doubleEquiv_star (x : CayleyDickson (CayleyDickson (SwapProd R))) :
    doubleEquiv R (star x) = Octonion.conj (doubleEquiv R x) := by
  ext i
  · simp [doubleEquiv]
  · simp [doubleEquiv]
  · fin_cases i <;> simp [doubleEquiv]
  · fin_cases i <;> simp [doubleEquiv]

/-- The norm of the octonions is the split form `a₁ a₂ + b₁ b₂ + c₁ c₂ + d₁ d₂` of the double. -/
theorem norm_doubleEquiv (x : CayleyDickson (CayleyDickson (SwapProd R))) :
    Octonion.norm (doubleEquiv R x) = x.fst.fst.1 * x.fst.fst.2 + x.fst.snd.1 * x.fst.snd.2 +
      x.snd.fst.1 * x.snd.fst.2 + x.snd.snd.1 * x.snd.snd.2 := by
  simp [doubleEquiv, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

end AtlasOfSpheres.OP2
