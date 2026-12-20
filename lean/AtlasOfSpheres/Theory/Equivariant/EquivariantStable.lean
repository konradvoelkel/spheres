module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantSuspension

/-!
# The `C₂`-equivariant stable stems `π^{C₂}_{s,w}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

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

The **stabilization** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a-p,b-q}` (`c2Stab`) suspends `k` times
trivially and then `l` times by the sign, landing in a term of the sequence, and maps to the
colimit; it is a function, since `π^{C₂}_{a,a}(S^{p,q})` is only a pointed set. The order of the
suspension coordinates is a convention: another order changes the map by an automorphism (a
permutation of sphere coordinates), which bijectivity and surjectivity, all the atlas states of it,
do not see.

Not formalized here: that the colimit does not depend on the start (any two starts have a common
later term), that `c2Stab` is a homomorphism for `a > b`, and the fixed-point and underlying maps.

## References

* S. Araki, K. Iriye, *Equivariant stable homotopy groups of spheres with involutions. I*,
  Osaka J. Math. 19 (1982).
* D. Dugger, D. C. Isaksen, *Low-dimensional Milnor–Witt stems over ℝ*, Ann. K-Theory 2 (2017),
  §1.2.
-/

@[expose] public section

open CategoryTheory

namespace AtlasOfSpheres

/-- `C2Pi` along equalities of its indices. -/
noncomputable def C2Pi.castHom {p q a b p' q' a' b' : ℕ} [NeZero (a - b)] [NeZero (a' - b')]
    (hp : p = p') (hq : q = q') (ha : a = a') (hb : b = b') : C2Pi p q a b →* C2Pi p' q' a' b' := by
  subst hp hq ha hb
  exact MonoidHom.id _

/-- **The `ρ`-suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+2,b+1}(S^{p+2,q+1})`,
`f ↦ f ∧ id_{S^ρ}` with `S^ρ = S¹ ∧ S^σ`: the trivial suspension followed by the sign suspension. -/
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

/-- The maps of the stabilizing sequence between consecutive terms are the `ρ`-suspensions. -/
theorem c2StableSequence_map_succ (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (n : ℕ) :
    (c2StableSequence P Q A B hQ h2).map (homOfLE (n.le_add_right 1)) =
      c2StableStep P Q A B hQ h2 n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- The start of the stabilizing sequence for `π^{C₂}_{s,w}`: `S^V` with `V = N ρ`, `N` making the
weight `B = w + N` nonnegative and `A - B = s - w + N ≥ 2`. It is the start of the sequence of the
motivic stable stems (`stablePiStart`, `MotivicStable.lean`), so that the realization maps terms to
terms. -/
def c2StableStart (s w : ℤ) : ℕ × ℕ × ℕ × ℕ :=
  let N := (max (-w) (w - s + 2)).toNat
  (2 * N, N, (s + 2 * N).toNat, (w + N).toNat)

/-- The starting term `[S^{a,b}, S^{p,q}]` of the stabilizing sequence has `q ≤ p`. -/
theorem c2StableStart_le (s w : ℤ) : (c2StableStart s w).2.1 ≤ (c2StableStart s w).1 := by
  simp only [c2StableStart]
  omega

/-- The starting term `[S^{a,b}, S^{p,q}]` of the stabilizing sequence has `b + 2 ≤ a`, so its
homotopy groups are abelian. -/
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

/-- **The `C₂`-equivariant stable stem** `π^{C₂}_{s,w} = colim_V [S^{s,w} ∧ S^V, S^V]^{C₂}_*`, for
all integers `s`, `w`: the colimit of `π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n})` under the `ρ`-suspension,
with `A - P = s`, `B - Q = w` (`c2StableStart_stem`). -/
abbrev C2StablePi (s w : ℤ) : Type := c2StableColimit s w

/-- The inclusion of the `n`-th term, `π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n}) → π^{C₂}_{s,w}`. -/
noncomputable def C2StablePi.ι (s w : ℤ) (n : ℕ) :
    (c2StableSequence (c2StableStart s w).1 (c2StableStart s w).2.1 (c2StableStart s w).2.2.1
      (c2StableStart s w).2.2.2 (c2StableStart_le s w) (c2StableStart_two_le s w)).obj n ⟶
      c2StableColimit s w :=
  Limits.colimit.ι _ n

/-! ## The stabilization -/

/-- `C2Pi` along equalities of its indices, as a function (no group structure needed). -/
def C2Pi.cast {p q a b p' q' a' b' : ℕ} (hp : p = p') (hq : q = q') (ha : a = a') (hb : b = b') :
    C2Pi p q a b → C2Pi p' q' a' b' := by
  subst hp hq ha hb
  exact id

/-- `k` trivial suspensions, `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+k,b}(S^{p+k,q})`. -/
noncomputable def c2SuspensionIter (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) :
    (k : ℕ) → C2Pi p q a b → C2Pi (p + k) q (a + k) b
  | 0 => id
  | k + 1 => c2Suspension (p + k) q (a + k) b (by omega) (by omega) ∘
      c2SuspensionIter p q a b hq hb k

/-- `l` sign suspensions, `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+l,b+l}(S^{p+l,q+l})`. -/
noncomputable def c2SignSuspensionIter (p q a b : ℕ) :
    (l : ℕ) → C2Pi p q a b → C2Pi (p + l) (q + l) (a + l) (b + l)
  | 0 => id
  | l + 1 => c2SignSuspension (p + l) (q + l) (a + l) (b + l) ∘ c2SignSuspensionIter p q a b l

/-- The term of the sequence that `c2Stab` lands in: `n = p + q`. -/
def c2StabIndex (p q : ℕ) : ℕ := p + q

/-- The indices of the `n`-th term of the stable sequence, with `n = p + q`, satisfy the numerical
relations needed to define `c2Stab`. -/
theorem c2Stab_indices (p q a b : ℕ) (s w : ℤ) (hq : q ≤ p) (hs : (a : ℤ) - p = s)
    (hw : (b : ℤ) - q = w) :
    let n := c2StabIndex p q
    let l := (c2StableStart s w).2.1 + n - q
    let k := (c2StableStart s w).1 + 2 * n - p - l
    p + k + l = (c2StableStart s w).1 + 2 * n ∧ q + l = (c2StableStart s w).2.1 + n ∧
      a + k + l = (c2StableStart s w).2.2.1 + 2 * n ∧ b + l = (c2StableStart s w).2.2.2 + n := by
  simp only [c2StableStart, c2StabIndex]
  omega

/-- **The stabilization** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{s,w}` for `s = a - p`, `w = b - q`
(`q ≤ p`, `b ≤ a`): suspend `k` times trivially and `l` times by the sign, to
`π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n})` with `n = p + q`, the `n`-th term of the sequence of
`C2StablePi s w`, and include it into the colimit. -/
noncomputable def c2Stab (p q a b : ℕ) (s w : ℤ) (hq : q ≤ p) (hb : b ≤ a) (hs : (a : ℤ) - p = s)
    (hw : (b : ℤ) - q = w) : C2Pi p q a b → C2StablePi s w :=
  let n := c2StabIndex p q
  let l := (c2StableStart s w).2.1 + n - q
  let k := (c2StableStart s w).1 + 2 * n - p - l
  have h := c2Stab_indices p q a b s w hq hs hw
  fun x => (C2StablePi.ι s w n).hom (Additive.ofMul (C2Pi.cast h.1 h.2.1 h.2.2.1 h.2.2.2
    (c2SignSuspensionIter (p + k) q (a + k) b l (c2SuspensionIter p q a b hq hb k x))))

end AtlasOfSpheres
