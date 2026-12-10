import AtlasOfSpheres.EquivariantSuspension

/-!
# The `C₂`-equivariant stable stems `π^{C₂}_{s,w}`

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

The stable stem `π^{C₂}_{s,w}` is the colimit of the unstable groups
`[S^{s,w} ∧ S^V, S^V]^{C₂}_*` as `V` runs through the representations; the multiples of the regular
representation `ρ = 1 + σ` are cofinal among them, so it is the colimit of the sequence

`π^{C₂}_{A,B}(S^{P,Q}) → π^{C₂}_{A+2,B+1}(S^{P+2,Q+1}) → ⋯`

along the `ρ`-suspension `f ↦ f ∧ id_{S^ρ}` (`c2RhoSuspensionHom`, the trivial suspension
followed by the sign suspension of `EquivariantSuspension.lean`), with `A - P = s`, `B - Q = w`
(`C2StablePi`). The indexing is Dugger–Isaksen's: `S^{p,q}` has `p - q` trivial and `q` sign
coordinates, and `π_{s,w} = [S^{s,w}, S^{0,0}]` (Dugger–Isaksen, *Low-dimensional Milnor–Witt
stems over ℝ*, §1.2). The start `(P, Q, A, B)` is chosen so that every term is a group with
`A - B ≥ 2`, hence abelian; dropping finitely many terms does not change a colimit. The colimit is
taken in `AddCommGrpCat`, as for the classical stable stems `StableStem` (`TauCeti.lean`).

Not formalized here: that the colimit does not depend on the start (any two starts have a common
later term), the stabilization map from the unstable groups, and the fixed-point and underlying
maps.

## References

* S. Araki, K. Iriye, *Equivariant stable homotopy groups of spheres with involutions. I*,
  Osaka J. Math. 19 (1982).
* D. Dugger, D. C. Isaksen, *Low-dimensional Milnor–Witt stems over ℝ*, Ann. K-Theory 2 (2017), §1.2.
-/

open CategoryTheory

namespace AtlasOfSpheres

/-- `C2Pi` along equalities of its indices. -/
noncomputable def C2Pi.castHom {p q a b p' q' a' b' : ℕ} [NeZero (a - b)] [NeZero (a' - b')]
    (hp : p = p') (hq : q = q') (ha : a = a') (hb : b = b') : C2Pi p q a b →* C2Pi p' q' a' b' := by
  subst hp hq ha hb
  exact MonoidHom.id _

/-- **The `ρ`-suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+2,b+1}(S^{p+2,q+1})`, `f ↦ f ∧ id_{S^ρ}`
with `S^ρ = S¹ ∧ S^σ`: the trivial suspension followed by the sign suspension. -/
noncomputable def c2RhoSuspensionHom (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)]
    [NeZero (a + 2 - (b + 1))] : C2Pi p q a b →* C2Pi (p + 2) (q + 1) (a + 2) (b + 1) :=
  haveI : NeZero (a + 1 - b) := ⟨by omega⟩
  haveI : NeZero (a + 1 + 1 - (b + 1)) := ⟨by omega⟩
  (c2SignSuspensionHom (p + 1) q (a + 1) b).comp (c2SuspensionHom p q a b hq hb)

/-- The term `π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n})` of the stabilizing sequence, as an abelian group. -/
noncomputable def c2StableTerm (P Q A B : ℕ) (h2 : B + 2 ≤ A) (n : ℕ) : AddCommGrpCat.{0} :=
  haveI : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  haveI : Nontrivial (Fin (A + 2 * n - (B + n))) := Fin.nontrivial_iff_two_le.2 (by omega)
  AddCommGrpCat.of (Additive (C2Pi (P + 2 * n) (Q + n) (A + 2 * n) (B + n)))

/-- The `ρ`-suspension between consecutive terms. -/
noncomputable def c2StableStep (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (n : ℕ) :
    c2StableTerm P Q A B h2 n ⟶ c2StableTerm P Q A B h2 (n + 1) :=
  haveI : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  haveI : NeZero (A + 2 * (n + 1) - (B + (n + 1))) := ⟨by omega⟩
  haveI : Nontrivial (Fin (A + 2 * n - (B + n))) := Fin.nontrivial_iff_two_le.2 (by omega)
  haveI : Nontrivial (Fin (A + 2 * (n + 1) - (B + (n + 1)))) :=
    Fin.nontrivial_iff_two_le.2 (by omega)
  haveI : NeZero (A + 2 * n + 2 - (B + n + 1)) := ⟨by omega⟩
  AddCommGrpCat.ofHom (((C2Pi.castHom (p' := P + 2 * (n + 1)) (q' := Q + (n + 1))
      (a' := A + 2 * (n + 1)) (b' := B + (n + 1)) (by ring) (by ring) (by ring) (by ring)).comp
    (c2RhoSuspensionHom (P + 2 * n) (Q + n) (A + 2 * n) (B + n) (by omega) (by omega))).toAdditive)

/-- The sequence of `ρ`-suspensions `π^{C₂}_{A,B}(S^{P,Q}) → π^{C₂}_{A+2,B+1}(S^{P+2,Q+1}) → ⋯`. -/
noncomputable def c2StableSequence (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) :
    ℕ ⥤ AddCommGrpCat.{0} :=
  Functor.ofSequence (c2StableStep P Q A B hQ h2)

/-- The start of the stabilizing sequence for `π^{C₂}_{s,w}`: `S^V` with `V = K + Lσ`, `L` making
the weight `B = w + L` nonnegative and `K` making `A - B = s - w + K ≥ 2`. -/
def c2StableStart (s w : ℤ) : ℕ × ℕ × ℕ × ℕ :=
  let L := (-w).toNat
  let K := (w - s + 2).toNat
  (K + L, L, (s + K + L).toNat, (w + L).toNat)

theorem c2StableStart_le (s w : ℤ) : (c2StableStart s w).2.1 ≤ (c2StableStart s w).1 := by
  simp only [c2StableStart]
  omega

theorem c2StableStart_two_le (s w : ℤ) :
    (c2StableStart s w).2.2.2 + 2 ≤ (c2StableStart s w).2.2.1 := by
  simp only [c2StableStart]
  omega

/-- The start has stem `s` and weight `w`: `A - P = s`, `B - Q = w`. -/
theorem c2StableStart_stem (s w : ℤ) :
    ((c2StableStart s w).2.2.1 : ℤ) - (c2StableStart s w).1 = s ∧
      ((c2StableStart s w).2.2.2 : ℤ) - (c2StableStart s w).2.1 = w := by
  simp only [c2StableStart]
  omega

/-- The colimit object of `π^{C₂}_{s,w}`. -/
noncomputable def c2StableColimit (s w : ℤ) : AddCommGrpCat.{0} :=
  Limits.colimit (c2StableSequence (c2StableStart s w).1 (c2StableStart s w).2.1
    (c2StableStart s w).2.2.1 (c2StableStart s w).2.2.2 (c2StableStart_le s w)
    (c2StableStart_two_le s w))

/-- **The `C₂`-equivariant stable stem** `π^{C₂}_{s,w} = colim_V [S^{s,w} ∧ S^V, S^V]^{C₂}_*`, for all
integers `s`, `w`: the colimit of `π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n})` under the `ρ`-suspension, with
`A - P = s`, `B - Q = w` (`c2StableStart_stem`). -/
abbrev C2StablePi (s w : ℤ) : Type := c2StableColimit s w

/-- The inclusion of the `n`-th term, `π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n}) → π^{C₂}_{s,w}`. -/
noncomputable def C2StablePi.ι (s w : ℤ) (n : ℕ) :
    (c2StableSequence (c2StableStart s w).1 (c2StableStart s w).2.1 (c2StableStart s w).2.2.1
      (c2StableStart s w).2.2.2 (c2StableStart_le s w) (c2StableStart_two_le s w)).obj n ⟶
      c2StableColimit s w :=
  Limits.colimit.ι _ n

end AtlasOfSpheres
