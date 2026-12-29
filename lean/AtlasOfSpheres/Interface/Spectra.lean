import AtlasOfSpheres.Interface.Classical
import AtlasOfSpheres.Theory.Stable.Classical.ConnectiveK
import AtlasOfSpheres.Theory.Stable.Classical.KOneLocal

/-!
# Classical spectra, for the statements of the atlas

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `KoPi k`, `KuPi k`: the homotopy groups of the connective K-theory spectra `ko` and `ku`
  (`Theory/Stable/Classical/ConnectiveK.lean`), for every integer `k`.
* `unitKo k`, `unitKu k`, `complexificationPi k`: the maps from the stable stems, and
  complexification.
* `KOneLocalSphere p`, `KOneLocalSphere.Pi L k`, `KOneLocalSphere.unit L k`: a localization of the
  sphere spectrum at `K(1)` for the prime `p`, its homotopy groups and the map from the stable
  stems (`Theory/Stable/Classical/KOneLocal.lean`). A statement is about every localization `L`; two
  of them have the same homotopy groups (`KOneLocalSphere.piEquiv`).
* `primePart p n`: the largest power of the prime `p` that divides `n`, for the orders of these
  groups.
-/

namespace AtlasOfSpheres

/-- *The homotopy group `πₖ(ko)`* of real connective K-theory, for every integer `k`. -/
abbrev KoPi (k : ℤ) : Type := ko.Pi k

/-- *The homotopy group `πₖ(ku)`* of complex connective K-theory, for every integer `k`. -/
abbrev KuPi (k : ℤ) : Type := ku.Pi k

/-- The largest power of the prime `p` that divides `n` (`prime_part` in
`scripts/atlas/expr.py`), for `n` of either sign: `9` for `p = 3` and `n = -18`. The atlas uses it
only for a prime `p` and `n ≠ 0`; elsewhere the value means nothing. -/
noncomputable def primePart (p n : ℤ) : ℕ := p.toNat ^ padicValInt p.toNat n

/-- `primePart p n` divides `n`. -/
theorem primePart_dvd (p n : ℤ) : (primePart p n : ℤ) ∣ n := by
  rw [primePart, Nat.cast_pow]
  exact padicValInt_dvd n

/-- For `n ≠ 0` the next power of `p` does not divide `n`. -/
theorem not_dvd_mul_primePart {p n : ℤ} (hp : p.toNat.Prime) (hn : n ≠ 0) :
    ¬ ((p.toNat * primePart p n : ℕ) : ℤ) ∣ n := by
  have := Fact.mk hp
  rw [primePart, ← pow_succ', Nat.cast_pow, padicValInt_dvd_iff]
  omega

end AtlasOfSpheres
