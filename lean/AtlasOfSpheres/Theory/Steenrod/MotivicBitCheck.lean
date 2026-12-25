import AtlasOfSpheres.Theory.Steenrod.MotivicResolutionCheck

/-!
# A faster check of a resolution over the motivic Steenrod algebra

The check of `MotivicResolutionCheck.lean` works with lists of places and takes most of its time for
the table of coproducts. Here every matrix is one number, and the kernel of Lean computes with such
numbers natively (`xor`, shifts, `log2`); a loop runs over the bits that are set, not over all places.

* A monomial `ξ₁ᵃ ξ₂ᵇ ξ₃ᶜ ξ₄ᵈ` of known degree is given by its slot `b + 11 c + 55 d < 165`; the
  exponent `a` follows from the degree. This suffices for degrees `≤ 30`.
* The coproduct of a monomial of degree `n` is the number with the bits
  `slot R + 165 (deg S + 31 slot S)` for its terms `R ⊗ S`. Multiplication by a term of `Δ ξₖ` is a
  shift (`mulXi`).
* The rows of the differentials and of the contraction in one degree are packed into one number each.

The certificate is untrusted, as before: `MotivicBitResolution.lean` shows that a certificate that
passes describes a resolution.
-/

namespace AtlasOfSpheres

/-- The exponents of `ξ₁, ξ₂, ξ₃, ξ₄`. -/
abbrev Exps : Type := ℕ × ℕ × ℕ × ℕ

/-- A generator `e_j` of `Cₛ`: its degree, its weight, and where it occurs in the differentials:
`(i, v, p)` stands for the term `S e_j` of `d eᵢ`, for the generator `eᵢ` of `Cₛ₊₁` and the
operation `S` dual to the monomial of degree `v` in the slot `p`. -/
abbrev BitGenerator : Type := ℕ × ℕ × List (ℕ × ℕ × ℕ)

/-- A resolution of `𝔽₂[τ]` up to degree `top`, with a contraction, packed into numbers. In the last
four fields the entry `[s][t]` belongs to `Cₛ` in degree `t`. -/
structure BitCertificate where
  /-- The degree up to which it goes. -/
  top : ℕ
  /-- `gens[s]`: the generators of `Cₛ`, with the differential `Cₛ₊₁ → Cₛ`. -/
  gens : List (List BitGenerator)
  /-- `monos[u]`: the monomials of degree `u`. -/
  monos : List (List Exps)
  /-- The number of places. -/
  dims : List (List ℕ)
  /-- The number `165 i + slot` of each place, in 16 bits. -/
  slots : List (List ℕ)
  /-- The weight of each place, in 8 bits. -/
  weights : List (List ℕ)
  /-- The rows of the differential `Cₛ₊₁ → Cₛ`: one row for each place of `Cₛ`. -/
  rows : List (List ℕ)
  /-- The contraction `Cₛ → Cₛ₊₁`: one row for each place of `Cₛ₊₁`. -/
  contr : List (List ℕ)

namespace BitCheck

/-- The `k`-th group of `w` bits of `X`. -/
def field (w X k : ℕ) : ℕ := Nat.mod (Nat.shiftRight X (Nat.mul w k)) (Nat.pow 2 w)

/-- The slot of a monomial. -/
def slot : Exps → ℕ
  | (_, b, c, d) => Nat.add b (Nat.add (Nat.mul 11 c) (Nat.mul 55 d))

/-- The number of a monomial, as in `ExtCheck.code`. -/
def ecode : Exps → ℕ
  | (a, b, c, d) => Nat.mul (Nat.mul (Nat.mul (Nat.pow 2 a) (Nat.pow 3 b)) (Nat.pow 5 c)) (Nat.pow 7 d)

/-- The weight of a monomial. -/
def eweight : Exps → ℕ
  | (a, b, c, d) => DualSteenrod.mwtAt 0 a + DualSteenrod.mwtAt 1 b + DualSteenrod.mwtAt 2 c +
      DualSteenrod.mwtAt 3 d

/-- The degree of the part of a slot in `ξ₂, ξ₃, ξ₄`. -/
def sdeg (p : ℕ) : ℕ := 3 * (p % 11) + 7 * (p / 11 % 5) + 15 * (p / 55)

/-- The exponents of the monomial of degree `u` in a slot. -/
def exps (u p : ℕ) : Exps := (u - sdeg p, p % 11, p / 11 % 5, p / 55)

/-- The shifts that multiply by the terms of `Δ ξₖ`, for `k = 1, …, 4`. The term
`ξ_{k-i}^{2ⁱ} ⊗ ξᵢ` has the shift `slot (ξ_{k-i}^{2ⁱ}) + 165 (2ⁱ - 1 + 31 slot ξᵢ)`. -/
def shifts1 : List ℕ := [0, 165]
/-- See `shifts1`. -/
def shifts2 : List ℕ := [1, 165, 165 * (3 + 31)]
/-- See `shifts1`. -/
def shifts3 : List ℕ := [11, 2 + 165, 165 * (3 + 31), 165 * (7 + 31 * 11)]
/-- See `shifts1`. -/
def shifts4 : List ℕ := [55, 22 + 165, 4 + 165 * (3 + 31), 165 * (7 + 31 * 11), 165 * (15 + 31 * 55)]

/-- The product of a sum of tensors with `Δ ξₖ`. -/
def mulXi (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: l => Nat.xor (Nat.shiftLeft X c) (mulXi X l)

/-- The product with a power of `Δ ξₖ`. Written with `Nat.rec`, so that the kernel meets the same
term again for a smaller power. -/
def mulPow (l : List ℕ) (X r : ℕ) : ℕ := Nat.rec X (fun _ Y ↦ mulXi Y l) r

/-- The coproduct of a monomial. -/
def cop : Exps → ℕ
  | (a, b, c, d) => mulPow shifts1 (mulPow shifts2 (mulPow shifts3 (mulPow shifts4 1 d) c) b) a

/-- Add to `acc` the rows of `X`, of width `w`, at the bits of `m`; is the result `0`? -/
def combZero (w X : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, m, acc => bif Nat.beq m 0 then Nat.beq acc 0 else
      combZero w X f (Nat.xor m (Nat.shiftLeft 1 (Nat.log2 m))) (Nat.xor acc (field w X (Nat.log2 m)))

/-- Add to `acc` the bits at the slots (16 bits each in `X`) of the places in `m`; is the result
`0`? -/
def slotsZero (X : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, m, acc => bif Nat.beq m 0 then Nat.beq acc 0 else
      slotsZero X f (Nat.xor m (Nat.shiftLeft 1 (Nat.log2 m)))
        (Nat.xor acc (Nat.shiftLeft 1 (field 16 X (Nat.log2 m))))

/-- Have the places in `m` weight at least `v`? -/
def weightsGe (V v : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m => bif Nat.beq m 0 then true else
      Nat.ble v (field 8 V (Nat.log2 m)) &&
        weightsGe V v f (Nat.xor m (Nat.shiftLeft 1 (Nat.log2 m)))

/-- The sum of the rows of `X` at the bits of `m`, added to `acc`; `none` if the fuel ends. -/
def comb (w X : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, m, acc => bif Nat.beq m 0 then some acc else
      comb w X f (Nat.xor m (Nat.shiftLeft 1 (Nat.log2 m))) (Nat.xor acc (field w X (Nat.log2 m)))

/-- `f` holds for each element of a list with its position, counted from `k`. -/
def allFrom {α : Type} (f : ℕ → α → Bool) : List α → ℕ → Bool
  | [], _ => true
  | a :: l, k => f k a && allFrom f l (Nat.succ k)

/-- Equality of lists of numbers. -/
def eqList : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && eqList l m
  | _, _ => false

/-- Are the numbers in a list distinct? -/
def distinct : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b ↦ !Nat.beq a b) && distinct l

/-- The numbers of the monomials of degree `t` in the last `k` of the variables, in the order of
`ExtCheck.table`. -/
def codes : ℕ → ℕ → List ℕ
  | 0, t => bif Nat.beq t 0 then [1] else []
  | k + 1, t => (List.range (t / (2 ^ (4 - k) - 1) + 1)).flatMap fun r ↦
      (codes k (t - r * (2 ^ (4 - k) - 1))).map fun p ↦ ExtCheck.var (4 - k) ^ r * p

/-- An entry of one of the tables. -/
def get (T : List (List ℕ)) (s t : ℕ) : ℕ := (T.getD s []).getD t 0

/-- The fuel for the loops over bits; no row has that many. -/
def fuel : ℕ := 400

end BitCheck

open BitCheck

namespace BitCertificate

variable (c : BitCertificate)

/-- The generators of `Cₛ`. -/
def gen (s : ℕ) : List BitGenerator := c.gens.getD s []

/-- The generator `j` of `Cₛ`. -/
def gn (s j : ℕ) : BitGenerator := (c.gen s).getD j (0, 0, [])

/-- The places on one generator in degree `t`: its number, the generator, and a monomial. -/
def placesOn (t j : ℕ) (g : BitGenerator) : List (ℕ × BitGenerator × Exps) :=
  bif Nat.ble g.1 t then (c.monos.getD (t - g.1) []).map fun e ↦ (j, g, e) else []

/-- The places of `Cₛ` in degree `t`. -/
def places (s t : ℕ) : List (ℕ × BitGenerator × Exps) :=
  (List.range (c.gen s).length).flatMap fun j ↦ placesOn c t j (c.gn s j)

/-- The row of the differential at a place, by slots: `X` is the coproduct of its monomial, and the
list says where its generator occurs. -/
def dense (X : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | q :: l => Nat.xor (Nat.shiftLeft (field 165 X (q.2.1 + 31 * q.2.2)) (165 * q.1)) (dense X l)

/-- The check of the place `k` of `Cₛ` in degree `t`, the monomial `e` on the generator `g` with the
number `j`. Its row of the differential is `m`. -/
def checkPlace (s t k j : ℕ) (g : BitGenerator) (e : Exps) (m : ℕ) : Bool :=
  Nat.beq (field 16 (get c.slots s t) k) (165 * j + slot e) &&
  Nat.beq (field 8 (get c.weights s t) k) (g.2.1 + eweight e) &&
  slotsZero (get c.slots (s + 1) t) fuel m (dense (cop e) g.2.2) &&
  combZero (get c.dims (s + 2) t) (get c.rows (s + 1) t) fuel m 0 &&
  match s with
  | 0 => combZero (get c.dims 0 t) (get c.contr 0 t) fuel m
      (bif Nat.beq t 0 then 0 else Nat.shiftLeft 1 k)
  | s + 1 =>
    weightsGe (get c.weights s t) (g.2.1 + eweight e) fuel
      (field (get c.dims s t) (get c.contr s t) k) &&
    match comb (get c.dims (s + 1) t) (get c.rows s t) fuel
      (field (get c.dims s t) (get c.contr s t) k) (Nat.shiftLeft 1 k) with
    | none => false
    | some acc => combZero (get c.dims (s + 1) t) (get c.contr (s + 1) t) fuel m acc

/-- The check of `Cₛ` in degree `t`. -/
def checkAt (s t : ℕ) : Bool :=
  Nat.beq (c.places s t).length (get c.dims s t) &&
  allFrom (fun k p ↦ c.checkPlace s t k p.1 p.2.1 p.2.2
    (field (get c.dims (s + 1) t) (get c.rows s t) k)) (c.places s t) 0

/-- The lists of monomials are the right ones. -/
def checkMonos : Bool :=
  (List.range (c.top + 1)).all fun u ↦ eqList ((c.monos.getD u []).map ecode) (codes 4 u) &&
    distinct ((c.monos.getD u []).map ecode)

/-- The degrees and weights of the generators and of the terms of the differentials. -/
def checkTerms : Bool :=
  (List.range c.gens.length).all fun s ↦ (c.gen s).all fun g ↦
    Nat.ble g.1 c.top && g.2.2.all fun q ↦
      Nat.blt q.1 (c.gen (s + 1)).length && Nat.beq (c.gn (s + 1) q.1).1 (g.1 + q.2.1) &&
      (!Nat.beq s 0 || Nat.blt 0 q.2.1) && Nat.blt q.2.2 165 && Nat.ble (sdeg q.2.2) q.2.1 &&
      Nat.ble (g.2.1 + eweight (exps q.2.1 q.2.2)) (c.gn (s + 1) q.1).2.1

/-- The whole check. -/
def check : Bool :=
  Nat.blt c.top 31 && Nat.beq (c.gen 0).length 1 && Nat.beq (c.gn 0 0).1 0 &&
    Nat.beq (c.gn 0 0).2.1 0 && c.checkMonos && c.checkTerms &&
    (List.range (c.gens.length + 2)).all fun s ↦ (List.range (c.top + 1)).all fun t ↦ c.checkAt s t

end BitCertificate

end AtlasOfSpheres
