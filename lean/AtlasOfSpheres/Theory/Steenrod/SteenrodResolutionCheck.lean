import AtlasOfSpheres.Theory.Steenrod.SteenrodAlgebra
import AtlasOfSpheres.Theory.Steenrod.TruncatedResolution

/-!
# Checking a resolution over the Steenrod algebra

The finite computation behind `Ext` over the Steenrod algebra, as a Boolean function that Lean's
kernel runs.
-/

namespace AtlasOfSpheres

/-- A finite sum of places `(i, T)`: generator `i`, monomial `T`, written as a number. -/
abbrev Places : Type := List (ℕ × ℕ)

/-- The data of a resolution up to the degree `top`, with a contraction. -/
structure ExtCertificate where
  /-- The degree up to which it goes. -/
  top : ℕ
  /-- `gens[s]`: the degrees of the generators of `Cₛ`. -/
  gens : List (List ℕ)
  /-- `diff[s][i]`: the terms `(j, S)` of `d eᵢ`, for the generator `eᵢ` of `Cₛ₊₁`. -/
  diff : List (List Places)
  /-- `contraction[s][t]`: a map `Cₛ → Cₛ₊₁` in degree `t`. -/
  contraction : List (List (List ((ℕ × ℕ) × Places)))

namespace ExtCheck

/-- Equality of places. -/
def eqp (p q : ℕ × ℕ) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2 q.2

/-- Add `x` to a sum modulo 2 written without repetition. -/
def toggle (x : ℕ × ℕ) : Places → Places
  | [] => [x]
  | y :: l => bif eqp x y then l else y :: toggle x l

/-- Cancel equal terms. -/
def reduce : Places → Places
  | [] => []
  | x :: l => toggle x (reduce l)

/-- The variables `ξ₀ = 1, ξ₁, ξ₂, …` as numbers; they suffice below degree `31`. -/
def var : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | _ => 7

/-- `l` times `x ⊗ y`, added to `acc`. -/
def addMul (x y : ℕ) : Places → Places → Places
  | [], acc => acc
  | p :: l, acc => toggle (Nat.mul x p.1, Nat.mul y p.2) (addMul x y l acc)

/-- `l` times the first `k` terms of the coproduct of `ξₙ`. -/
def mulComul (n : ℕ) (l : Places) : ℕ → Places
  | 0 => []
  | k + 1 => addMul (var (n - k) ^ 2 ^ k) (var k) l (mulComul n l k)

/-- `l` times the `r`-th power of the coproduct of `ξₙ`. -/
def mulComulPow (n : ℕ) (l : Places) : ℕ → Places
  | 0 => l
  | r + 1 => mulComul n (mulComulPow n l r) (n + 1)

/-- The monomials of degree `t` in `ξₙ, …, ξ₄`, where `k = 5 - n`, with their coproducts. -/
def table : ℕ → ℕ → List (ℕ × Places)
  | 0, t => bif Nat.beq t 0 then [(1, [(1, 1)])] else []
  | k + 1, t => (List.range (t / (2 ^ (4 - k) - 1) + 1)).flatMap fun r ↦
      (table k (t - r * (2 ^ (4 - k) - 1))).map fun p ↦
        (var (4 - k) ^ r * p.1, mulComulPow (4 - k) p.2 r)

/-- The value at a place. -/
def look (q : ℕ × ℕ) : List ((ℕ × ℕ) × Places) → Option Places
  | [] => none
  | (p, l) :: L => bif eqp q p then some l else look q L

/-- The places with which a term `S` of a differential contributes. -/
def contract (i S : ℕ) : Places → Places
  | [] => []
  | p :: l => bif Nat.beq p.2 S then (i, p.1) :: contract i S l else contract i S l

end ExtCheck

open ExtCheck

namespace ExtCertificate

variable (c : ExtCertificate)

/-- The degrees of the generators of `Cₛ`. -/
def degs (s : ℕ) : List ℕ := c.gens.getD s []

/-- The terms of `d eᵢ`. -/
def terms (s i : ℕ) : Places := (c.diff.getD s []).getD i []

/-- The places that make up `(d z)ⱼ` at a monomial with coproduct `l`. -/
def row (s j : ℕ) (l : Places) : Places :=
  (List.range (c.degs (s + 1)).length).flatMap fun i ↦
    (c.terms s i).flatMap fun q ↦ bif Nat.beq q.1 j then contract i q.2 l else []

/-- The differential `Cₛ₊₁ → Cₛ` in degree `t`, as a list of rows. -/
def matrix (s t : ℕ) : List ((ℕ × ℕ) × Places) :=
  (List.range (c.degs s).length).flatMap fun j ↦
    bif Nat.ble ((c.degs s).getD j 0) t then
      (table 4 (t - (c.degs s).getD j 0)).map fun p ↦ ((j, p.1), c.row s j p.2)
    else []

/-- The differential out of `Cₛ`; for `s = 0` the augmentation. -/
def matrixOut : ℕ → ℕ → List ((ℕ × ℕ) × Places)
  | 0, t => bif Nat.beq t 0 then [((0, 1), [(0, 1)])] else []
  | s + 1, t => c.matrix s t

/-- The contraction. -/
def homotopy (s t : ℕ) : List ((ℕ × ℕ) × Places) := (c.contraction.getD s []).getD t []

/-- The contraction into `Cₛ`. -/
def homotopyIn : ℕ → ℕ → List ((ℕ × ℕ) × Places)
  | 0, t => bif Nat.beq t 0 then [((0, 1), [(0, 1)])] else []
  | s + 1, t => c.homotopy s t

/-- Substitute the rows of a matrix into a sum. -/
def subst (M : List ((ℕ × ℕ) × Places)) (l : Places) : Places :=
  l.flatMap fun p ↦ (look p M).getD []

/-- The check of one row: its places exist, `d d = 0`, and `d H + H d = 1`. -/
def checkRow (M₀ M₂ H₀ H₁ : List ((ℕ × ℕ) × Places)) (r : (ℕ × ℕ) × Places) : Bool :=
  r.2.all (fun p ↦ (look p M₂).isSome) && (reduce (subst M₂ r.2)).isEmpty &&
    (reduce (r.1 :: (subst H₁ r.2 ++ subst M₀ (subst H₀ [r.1])))).isEmpty

/-- The check at `Cₛ` in degree `t`. -/
def checkAt (s t : ℕ) : Bool :=
  (c.matrix s t).all (checkRow (c.matrixOut s t) (c.matrix (s + 1) t) (c.homotopyIn s t)
    (c.homotopy s t))

/-- The differentials are homogeneous, with terms of positive degree. -/
def checkDegrees : Bool :=
  (List.range c.gens.length).all fun s ↦ (List.range (c.degs (s + 1)).length).all fun i ↦
    Nat.ble ((c.degs (s + 1)).getD i 0) c.top && (c.terms s i).all fun q ↦
      Nat.blt q.1 (c.degs s).length &&
        Nat.blt ((c.degs s).getD q.1 0) ((c.degs (s + 1)).getD i 0) &&
        (table 4 ((c.degs (s + 1)).getD i 0 - (c.degs s).getD q.1 0)).any fun p ↦ Nat.beq p.1 q.2

/-- The whole check. -/
def check : Bool :=
  Nat.blt c.top 31 && (c.degs 0 == [0]) && c.checkDegrees &&
    (List.range c.gens.length).all fun s ↦ (List.range (c.top + 1)).all fun t ↦ c.checkAt s t

end ExtCertificate

end AtlasOfSpheres
