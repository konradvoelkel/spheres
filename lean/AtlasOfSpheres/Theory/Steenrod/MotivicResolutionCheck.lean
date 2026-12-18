import AtlasOfSpheres.Theory.Steenrod.SteenrodResolutionTable
import AtlasOfSpheres.Theory.Steenrod.DualSteenrodWeight

/-!
# Checking a resolution over the motivic Steenrod algebra

The data are those of the classical certificate (`ExtCertificate`: generators with their degrees,
differentials, a contraction) and the weight of every generator. The place `(i, a)` of the free module
on generators `eᵢ`, that is the monomial `a` times `eᵢ`, has the weight `wt i + mwt a`. The check is the
classical one (the same lists of places, which cancel in pairs), and in addition that no differential and no
contraction raises the power of `τ` above what is available: the weight of a term of `d eᵢ` is at most
`wt i`, and the places of `H p` have weight at most that of `p`. The classical lists then give the
matrices over `𝔽₂[τ]`: the entry from a place `p` to a place `q` is `τ ^ (wt p - wt q)`.
-/

namespace AtlasOfSpheres

/-- A classical certificate with the weights of its generators. -/
structure ExtCertificateC where
  /-- The generators, differentials and contraction. -/
  base : ExtCertificate
  /-- `wts[s][i]`: the weight of the `i`-th generator of `Cₛ`. -/
  wts : List (List ℕ)

namespace ExtCheck

/-- The exponent of the prime `p` in `n`, by repeated division. -/
def vpAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n % p = 0 ∧ 0 < n then vpAux p f (n / p) + 1 else 0

/-- The exponent of the prime `p` in `n`. -/
def vp (p n : ℕ) : ℕ := vpAux p n n

/-- The weight of the monomial `2ᵃ 3ᵇ 5ᶜ 7ᵈ`. -/
def wcode (n : ℕ) : ℕ :=
  DualSteenrod.mwtAt 0 (vp 2 n) + DualSteenrod.mwtAt 1 (vp 3 n) + DualSteenrod.mwtAt 2 (vp 5 n) +
    DualSteenrod.mwtAt 3 (vp 7 n)

end ExtCheck

open ExtCheck

namespace ExtCertificateC

variable (c : ExtCertificateC)

/-- The weight of the `i`-th generator of `Cₛ`. -/
def gwt (s i : ℕ) : ℕ := (c.wts.getD s []).getD i 0

/-- The weight of a place of `Cₛ`. -/
def pw (s : ℕ) (p : ℕ × ℕ) : ℕ := c.gwt s p.1 + wcode p.2

/-- Terms of the differentials: the degree does not drop, it rises for `s = 0`; and the weights. -/
def checkTerms : Bool :=
  (List.range c.base.gens.length).all fun s ↦ (List.range (c.base.degs (s + 1)).length).all fun i ↦
    Nat.ble ((c.base.degs (s + 1)).getD i 0) c.base.top &&
      (c.base.terms s i).all fun q ↦
        Nat.blt q.1 (c.base.degs s).length &&
          Nat.ble ((c.base.degs s).getD q.1 0) ((c.base.degs (s + 1)).getD i 0) &&
          (!Nat.beq s 0 || Nat.blt ((c.base.degs s).getD q.1 0) ((c.base.degs (s + 1)).getD i 0)) &&
          ((table 4 ((c.base.degs (s + 1)).getD i 0 - (c.base.degs s).getD q.1 0)).any fun p ↦
            Nat.beq p.1 q.2) &&
          Nat.ble (c.gwt s q.1 + wcode q.2) (c.gwt (s + 1) i)

/-- The contraction does not raise the weight. -/
def checkHomotopy : Bool :=
  (List.range c.base.gens.length).all fun s ↦ (List.range (c.base.top + 1)).all fun t ↦
    (c.base.homotopy s t).all fun r ↦
      r.2.all fun p ↦ Nat.ble (c.gwt (s + 1) r.1.1 + wcode r.1.2) (c.gwt s p.1 + wcode p.2)

/-- The whole check. -/
def check : Bool :=
  Nat.blt c.base.top 31 && (c.base.degs 0 == [0]) && (c.wts.getD 0 [] == [0]) && c.checkTerms &&
    c.checkHomotopy &&
    (List.range c.base.gens.length).all fun s ↦ (List.range (c.base.top + 1)).all fun t ↦
      c.base.checkAt s t

end ExtCertificateC

end AtlasOfSpheres
