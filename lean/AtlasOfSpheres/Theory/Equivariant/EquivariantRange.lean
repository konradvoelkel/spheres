module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantFixedPoints
public import AtlasOfSpheres.Theory.Equivariant.EquivariantRestriction
public import TauCeti.Topology.Homotopy.HomotopyGroup.TotallyDisconnected

import all TauCeti.AlgebraicTopology.StableHomotopy.StableStem
/-!
# The range in which fixed points determine equivariant maps

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The fixed-point map `π^{C₂}_{a,b}(S^{p,q}) → π_{a-b}(S^{p-q})` is bijective for `a < p` and onto for
`a ≤ p`, and bijective for `b = 0` (`c2FixedPoints_bijective`, `c2FixedPoints_surjective`), because
`π_j(S^p) = 0` for `j < p` (TauCeti) and `cubeLifting_evalSouth`.

In the stable stems, `π^{C₂}_{s,w} → π^s_{s-w}` is bijective for `s < 0`
(`c2StableFixedPoints_bijective`): for `s < 0` the fixed-point map is bijective on every term of the
stabilizing sequence, and the fixed points of a `ρ`-suspension are a suspension
(`cast_c2FixedPoints_c2StableStep`). A class that dies in the stable stem dies after finitely many
suspensions (`exists_suspendsToOne`), and every stable class comes from all large enough spheres
(`exists_stabClassical_eq`).

These prove the atlas statements `c2_fixed_points_trivial_source`,
`c2_fixed_points_below_underlying`, `c2_fixed_points_underlying_edge`, `c2_unstable_vanishing`,
`c2_unstable_sign_target_vanishing`, `fixed_points_negative` and `c2_stable_negative_vanishing`.

## References

* S. Araki, K. Iriye, *Equivariant stable homotopy groups of spheres with involutions. I*,
  Osaka J. Math. 19 (1982), Proposition 7.0 (the stable statement, proved there by connectivity).
-/

@[expose] public section

open Metric MulAction Topology CategoryTheory
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

/-- `π_j(S^{m+nσ}) = 0` for `j < n + m`, at every base point. -/
theorem subsingleton_pi_repSphere {m n j : ℕ} (hj : j < n + m) (x : RepSphere m n) :
    Subsingleton (π_ j (RepSphere m n) x) :=
  TauCeti.subsingleton_homotopyGroup_sphere_of_lt (E := RepSpace m n) (n := n + m)
    (by simp [RepSpace, add_assoc]) (by simpa using hj) _

/-- Evaluation at the south pole of `S^{bσ}` has the cube lifting property for `S^{p,q}`, when
`b = 0` or `n + b ≤ p`. -/
theorem cubeLifting_evalSouth_repSphere {p q n b : ℕ} (hq : q ≤ p) (h : b = 0 ∨ n + b ≤ p) :
    CubeLifting n (evalSouth (RepSphere (p - q) q) (RepSphere.pt (p - q) q) b) :=
  cubeLifting_evalSouth RepSphere.pt_mem_fixedPoints b
    (h.imp id fun h j hj ↦ subsingleton_pi_repSphere (by omega))

/-- The fixed-point map is onto for `a ≤ p`, and for `b = 0`. -/
theorem c2FixedPoints_surjective {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : b = 0 ∨ a ≤ p) :
    Function.Surjective (c2FixedPoints p q a b) :=
  (Equiv.surjective _).comp ((cubeLifting_evalSouth_repSphere (n := a - b) hq
    (h.imp id fun h ↦ by omega)).surjective_map rfl)

/-- The fixed-point map is bijective for `a < p`, and for `b = 0`. -/
theorem c2FixedPoints_bijective {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : b = 0 ∨ a < p) :
    Function.Bijective (c2FixedPoints p q a b) :=
  ⟨(Equiv.injective _).comp ((cubeLifting_evalSouth_repSphere (n := a - b + 1) hq
    (h.imp id fun h ↦ by omega)).injective_map rfl),
    c2FixedPoints_surjective hq hb (h.imp id le_of_lt)⟩

/-- `π_i(Sⁿ)` is trivial for `i < n`. -/
theorem subsingleton_spherePi_of_lt {n i : ℕ} (h : i < n) : Subsingleton (SpherePi n i) :=
  TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := n) (by simp) (by simpa using h) _

/-- The sphere `S⁰` is finite (two points). -/
instance : Finite (Sphere 0) := by
  refine Finite.of_injective (fun x : Sphere 0 ↦ decide (0 ≤ (x : EuclideanSpace ℝ (Fin 1)) 0)) ?_
  intro x y h
  have hx (x : Sphere 0) : (x : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨
      (x : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 1))
    rw [mem_sphere_zero_iff_norm.1 x.2] at h
    have h' : (x : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 = 1 := by simpa using h.symm
    rcases mul_eq_zero.1 (by linear_combination h' :
      ((x : EuclideanSpace ℝ (Fin 1)) 0 - 1) * ((x : EuclideanSpace ℝ (Fin 1)) 0 + 1) = 0)
        with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  obtain rfl : i = 0 := Fin.ext (by omega)
  rcases hx x with h1 | h1 <;> rcases hx y with h2 | h2 <;> simp [h1, h2] at h ⊢ <;> norm_num at h

/-- `π_i(S⁰)` is trivial for `i ≥ 1`. -/
theorem subsingleton_spherePi_zero {i : ℕ} (h : 1 ≤ i) : Subsingleton (SpherePi 0 i) :=
  have : Nonempty (Fin i) := ⟨⟨0, h⟩⟩
  inferInstance

/-! ## The stable range: from the terms to the colimit -/

/-- Two successive casts of `π_i(Sⁿ)` along equalities of the indices compose to one cast. -/
theorem SpherePi.cast_cast {n n' n'' i i' i'' : ℕ} (hn : n = n') (hi : i = i') (hn' : n' = n'')
    (hi' : i' = i'') (y : SpherePi n i) :
    SpherePi.cast hn' hi' (SpherePi.cast hn hi y) =
      SpherePi.cast (hn.trans hn') (hi.trans hi') y := by
  subst hn hi hn' hi'
  rfl

/-- The `r`-fold suspension of `y ∈ π_{m+1}(Sⁿ)` is trivial. -/
def SuspendsToOne : (r n m : ℕ) → [NeZero n] → SpherePi n (m + 1) → Prop
  | 0, _, _, _, y => y = 1
  | r + 1, n, m, _, y => SuspendsToOne r (n + 1) (m + 1) (TauCeti.sphereSuspensionHom n m y)

/-- `SuspendsToOne` is invariant under casts along equalities of the indices. -/
theorem SuspendsToOne.cast {r n n' m m' : ℕ} [NeZero n] [NeZero n'] (hn : n = n') (hm : m = m')
    {y : SpherePi n (m + 1)} (h : SuspendsToOne r n m y) :
    SuspendsToOne r n' m' (SpherePi.cast hn (congrArg (· + 1) hm) y) := by
  subst hn hm
  exact h

/-- A class whose image under a map of the stabilizing sequence is zero has trivial iterated
suspension, the number of suspensions being the length of the map. -/
theorem suspendsToOne_of_map_eq_zero (k r : ℕ) : ∀ (j j' : ℕ) (_ : j' = j + r) (f : j ⟶ j')
    (a : SpherePi (j + 2) (k + j + 1 + 1)),
    ((TauCeti.stableStemSequence k).map f).hom (Additive.ofMul a) = 0 →
      SuspendsToOne r (j + 2) (k + j + 1) a := by
  induction r with
  | zero =>
    intro j j' hj f a h
    have hj' : j = j' := by omega
    subst hj'
    have e : f = 𝟙 j := Subsingleton.elim _ _
    subst e
    exact (ConcreteCategory.congr_hom
      (CategoryTheory.Functor.map_id (TauCeti.stableStemSequence k) j)
      (Additive.ofMul a)).symm.trans h
  | succ r ih =>
    intro j j' hj f a h
    refine ih (j + 1) j' (by omega) (homOfLE (by omega))
      (TauCeti.sphereSuspensionHom (j + 2) (k + j + 1) a) ?_
    have e : f = homOfLE (Nat.le_add_right j 1) ≫ homOfLE (by omega) := Subsingleton.elim _ _
    subst e
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom
      ((TauCeti.stableStemSequence k).map_comp _ _) (Additive.ofMul a)).symm.trans h)
    refine congrArg ((TauCeti.stableStemSequence k).map _).hom ?_
    have e : (TauCeti.stableStemSequence k).map (homOfLE (Nat.le_add_right j 1)) =
        AddCommGrpCat.ofHom (TauCeti.sphereSuspensionHom (j + 2) (k + j + 1)).toAdditive :=
      Functor.ofSequence_map_homOfLE_succ _ j
    exact (ConcreteCategory.congr_hom e (Additive.ofMul a)).symm

/-- A class with trivial image in the stable stem has a trivial iterated suspension. -/
theorem exists_suspendsToOne {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : 1 ≤ m) {k : ℤ}
    (hk : k = (m + 1 : ℕ) - (n : ℤ)) (y : SpherePi n (m + 1))
    (h : stabClassical n (m + 1) k (Additive.ofMul y) = 0) : ∃ r, SuspendsToOne r n m y := by
  rcases lt_or_ge (m + 1) n with hlt | hle
  · have := subsingleton_spherePi_of_lt hlt
    exact ⟨0, Subsingleton.elim (α := SpherePi n (m + 1)) _ _⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, m = c + j + 1 := ⟨m - j - 1, by omega⟩
    obtain rfl : k = (c : ℤ) := by omega
    rw [stabClassical_of_le j c _ _ rfl rfl] at h
    have h' : (Limits.colimit.ι (TauCeti.stableStemSequence c) j).hom (Additive.ofMul y) =
        (Limits.colimit.ι (TauCeti.stableStemSequence c) j).hom 0 := h.trans (map_zero _).symm
    obtain ⟨j', f, g, hfg⟩ := (Limits.Concrete.colimit_rep_eq_iff_exists _ _ _).1 h'
    have hg : ((TauCeti.stableStemSequence c).map g).hom 0 = 0 := map_zero _
    exact ⟨j' - j, suspendsToOne_of_map_eq_zero c _ j j' (by have := leOfHom f; omega) f y
      (hfg.trans hg)⟩

/-- A class in `π_i(Sⁿ)` with trivial image in the stable stem has a trivial iterated suspension,
after a cast of the index `i = m + 1`. -/
theorem exists_suspendsToOne_cast {n m i : ℕ} [NeZero n] [NeZero i] (hn : 2 ≤ n) (hi : i = m + 1)
    (hm : 1 ≤ m) {k : ℤ} (hk : k = (i : ℤ) - n) (y : SpherePi n i)
    (h : stabClassical n i k (Additive.ofMul y) = 0) :
    ∃ r, SuspendsToOne r n m (SpherePi.cast rfl hi y) := by
  subst hi
  exact exists_suspendsToOne hn hm hk y h

/-- A class of `π_i(Sⁿ)` whose cast is trivial is trivial. -/
theorem SpherePi.eq_one_of_cast_eq_one {n n' i i' : ℕ} [NeZero i] [NeZero i'] (hn : n = n')
    (hi : i = i') {y : SpherePi n i} (h : SpherePi.cast hn hi y = 1) : y = 1 := by
  subst hn hi
  exact h

/-- Every class of a stable stem comes from all large enough spheres. -/
theorem exists_stabClassical_eq {k : ℤ} (z : StableStem k) : ∃ N, ∀ (n i : ℕ) [NeZero i], N ≤ n →
    k = (i : ℤ) - n → ∃ y : SpherePi n i, stabClassical n i k (Additive.ofMul y) = z := by
  rcases lt_or_ge k 0 with hk | hk
  · have := stableStem_subsingleton_of_neg hk
    exact ⟨0, fun n i _ _ _ ↦
      ⟨(Additive.toMul (0 : Additive (SpherePi n i))), Subsingleton.elim _ _⟩⟩
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    obtain ⟨j, a, ha⟩ := Limits.Concrete.colimit_exists_rep (TauCeti.stableStemSequence c) z
    refine ⟨j + 2, fun n i _ hn hi ↦ ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', n = j' + 2 := ⟨n - 2, by omega⟩
    obtain rfl : i = c + j' + 2 := by omega
    refine ⟨Additive.toMul
      (((TauCeti.stableStemSequence c).map (homOfLE (by omega : j ≤ j'))).hom a), ?_⟩
    rw [stabClassical_of_le j' c _ _ rfl rfl]
    exact (ConcreteCategory.congr_hom (Limits.colimit.w (TauCeti.stableStemSequence c) _)
      a).trans ha

/-- The fixed points of the `ρ`-suspension are the suspension of the fixed points. -/
theorem cast_c2FixedPoints_c2RhoSuspension (p q a b m : ℕ) (hq : q ≤ p) (hb : b ≤ a)
    [NeZero (a - b)] [NeZero (p - q)] [NeZero (a + 2 - (b + 1))] (hm : a - b = m + 1)
    (x : C2Pi p q a b) :
    SpherePi.cast (by omega : p + 2 - (q + 1) = p - q + 1) (by omega : a + 2 - (b + 1) = m + 2)
        (c2FixedPoints (p + 2) (q + 1) (a + 2) (b + 1) (c2RhoSuspensionHom p q a b hq hb x)) =
      TauCeti.sphereSuspensionHom (p - q) m (SpherePi.cast rfl hm (c2FixedPoints p q a b x)) := by
  have : NeZero (a + 1 - b) := ⟨by omega⟩
  simp only [c2RhoSuspensionHom, MonoidHom.comp_apply, coe_c2SignSuspensionHom,
    coe_c2SuspensionHom]
  refine Eq.trans (congrArg (SpherePi.cast _ _) (c2FixedPoints_c2SignSuspension (p + 1) q (a + 1) b
    (c2Suspension p q a b hq hb x))) ?_
  rw [SpherePi.cast_cast]
  exact c2FixedPoints_c2Suspension p q a b m hq hb hm x

/-- The fixed-point map commutes with the cast along equalities of the indices. -/
theorem cast_c2FixedPoints_castHom {p q a b p' q' a' b' n i : ℕ} [NeZero (a - b)]
    [NeZero (a' - b')] (hp : p = p') (hq : q = q') (ha : a = a') (hb : b = b') (hn : p' - q' = n)
    (hi : a' - b' = i) (x : C2Pi p q a b) :
    SpherePi.cast hn hi (c2FixedPoints p' q' a' b' (C2Pi.castHom hp hq ha hb x)) =
      SpherePi.cast (by omega) (by omega) (c2FixedPoints p q a b x) := by
  subst hp hq ha hb
  rfl

section Colimit

variable {P Q A B : ℕ} (hQ : Q ≤ P) (h2 : B + 2 ≤ A)

/-- The fixed points of the next term of the stabilizing sequence, as a class of
`π_{m+2}(S^{N+1})`. -/
theorem cast_c2FixedPoints_c2StableStep (n N m : ℕ) [NeZero N] (hN : P + 2 * n - (Q + n) = N)
    (hm : A + 2 * n - (B + n) = m + 1) (x : C2Pi (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    SpherePi.cast (by omega : P + 2 * (n + 1) - (Q + (n + 1)) = N + 1)
        (by omega : A + 2 * (n + 1) - (B + (n + 1)) = m + 2)
        (c2FixedPoints (P + 2 * (n + 1)) (Q + (n + 1)) (A + 2 * (n + 1)) (B + (n + 1))
          (Additive.toMul ((c2StableStep P Q A B hQ h2 n).hom (Additive.ofMul x)))) =
      TauCeti.sphereSuspensionHom N m (SpherePi.cast hN hm (c2FixedPoints _ _ _ _ x)) := by
  subst hN
  have : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * (n + 1) - (B + (n + 1))) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 2 - (B + n + 1)) := ⟨by omega⟩
  refine Eq.trans ?_ (cast_c2FixedPoints_c2RhoSuspension (P + 2 * n) (Q + n) (A + 2 * n) (B + n) m
    (by omega) (by omega) hm x)
  exact cast_c2FixedPoints_castHom (p := P + 2 * n + 2) (q := Q + n + 1) (a := A + 2 * n + 2)
    (b := B + n + 1) (by ring) (by ring) (by ring) (by ring) _ _ _

/-- If the fixed points of `x` suspend to `1`, and the fixed-point maps are injective, then `x` is
trivial in the colimit. -/
theorem ι_eq_zero_of_suspendsToOne
    (hinj : ∀ n, Function.Injective (c2FixedPoints (P + 2 * n) (Q + n) (A + 2 * n) (B + n)))
    (r : ℕ) : ∀ (n N m : ℕ) [NeZero N] (hN : P + 2 * n - (Q + n) = N)
      (hm : A + 2 * n - (B + n) = m + 1) (x : C2Pi (P + 2 * n) (Q + n) (A + 2 * n) (B + n)),
      SuspendsToOne r N m (SpherePi.cast hN hm (c2FixedPoints _ _ _ _ x)) →
      (Limits.colimit.ι (c2StableSequence P Q A B hQ h2) n).hom (Additive.ofMul x) = 0 := by
  induction r with
  | zero =>
    intro n N m _ hN hm x h
    subst hN
    have : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
    have h1 : c2FixedPoints (P + 2 * n) (Q + n) (A + 2 * n) (B + n) x = 1 :=
      SpherePi.eq_one_of_cast_eq_one rfl hm h
    have hx : x = 1 := hinj n (h1.trans (map_one (c2FixedPointsHom (P + 2 * n) (Q + n) (A + 2 * n)
      (B + n))).symm)
    rw [hx]
    exact map_zero (Limits.colimit.ι (c2StableSequence P Q A B hQ h2) n).hom
  | succ r ih =>
    intro n N m _ hN hm x h
    have h' := ih (n + 1) (N + 1) (m + 1) (by omega) (by omega)
      (Additive.toMul ((c2StableStep P Q A B hQ h2 n).hom (Additive.ofMul x)))
      (by rw [cast_c2FixedPoints_c2StableStep hQ h2 n N m hN hm x]; exact h)
    refine Eq.trans ?_ h'
    refine (ConcreteCategory.congr_hom (Limits.colimit.w (c2StableSequence P Q A B hQ h2)
      (homOfLE (Nat.le_add_right n 1))) (Additive.ofMul x)).symm.trans ?_
    exact congrArg (Limits.colimit.ι (c2StableSequence P Q A B hQ h2) (n + 1)).hom
      (ConcreteCategory.congr_hom (c2StableSequence_map_succ P Q A B hQ h2 n) (Additive.ofMul x))

end Colimit

/-- **Geometric fixed points in negative stems**: `π^{C₂}_{s,w} → π^s_{s-w}` is bijective for
`s < 0`, since it is so on every term of the stabilizing sequence. -/
theorem c2StableFixedPoints_bijective {s w : ℤ} (hs : s < 0) :
    Function.Bijective (c2StableFixedPoints s w) := by
  have hst := c2StableStart_stem s w
  have hk := c2StableStart_stem_sub s w
  have hQ := c2StableStart_le s w
  have h2 := c2StableStart_two_le s w
  have hbij (n : ℕ) := c2FixedPoints_bijective (p := (c2StableStart s w).1 + 2 * n)
    (q := (c2StableStart s w).2.1 + n) (a := (c2StableStart s w).2.2.1 + 2 * n)
    (b := (c2StableStart s w).2.2.2 + n) (by omega) (by omega) (.inr (by omega))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n₀, x₀, rfl⟩ := Limits.Concrete.colimit_exists_rep _ x
    obtain ⟨n, x, hn, hx'⟩ : ∃ (n : ℕ) (x : (c2StableSequence (c2StableStart s w).1
        (c2StableStart s w).2.1 (c2StableStart s w).2.2.1 (c2StableStart s w).2.2.2 hQ h2).obj n),
        (c2StableStart s w).2.1 + 2 ≤ (c2StableStart s w).1 + n ∧
          (C2StablePi.ι s w n).hom x = (C2StablePi.ι s w n₀).hom x₀ :=
      ⟨n₀ + ((c2StableStart s w).2.1 + 2), _, by omega,
        ConcreteCategory.congr_hom (Limits.colimit.w _ (homOfLE (Nat.le_add_right _ _))) x₀⟩
    have : NeZero ((c2StableStart s w).1 + 2 * n - ((c2StableStart s w).2.1 + n)) := ⟨by omega⟩
    have : NeZero ((c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) :=
      ⟨by omega⟩
    have h0 := (c2StableFixedPoints_ι s w n hn x).symm.trans
      ((congrArg (c2StableFixedPoints s w) hx').trans hx)
    obtain ⟨r, hr⟩ := exists_suspendsToOne_cast
      (m := (c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n) - 1)
      (by omega) (by omega) (by omega) (by omega) _ h0
    exact hx'.symm.trans (ι_eq_zero_of_suspendsToOne hQ h2 (fun n ↦ (hbij n).1) r n _ _ rfl _
      (Additive.toMul x) hr)
  · intro z
    obtain ⟨N, hN⟩ := exists_stabClassical_eq z
    let n := N + (c2StableStart s w).2.1 + 2
    have : NeZero ((c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) :=
      ⟨by omega⟩
    obtain ⟨y, hy⟩ := hN ((c2StableStart s w).1 + 2 * n - ((c2StableStart s w).2.1 + n))
      ((c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) (by omega) (by omega)
    obtain ⟨x, rfl⟩ := (hbij n).2 y
    exact ⟨(C2StablePi.ι s w n).hom (Additive.ofMul x),
      (c2StableFixedPoints_ι s w n (by omega) _).trans hy⟩

/-- For `s < 0` the stable stem `π^{C₂}_{s,w}` is the classical stable stem `π^s_{s-w}`, by the
fixed-point map. -/
theorem c2StablePi_addEquiv_of_neg {s w : ℤ} (hs : s < 0) {k : ℤ} (hk : s - w = k) :
    Nonempty (C2StablePi s w ≃+ StableStem k) := by
  subst hk
  exact ⟨AddEquiv.ofBijective _ (c2StableFixedPoints_bijective hs)⟩

/-- For `s < 0` and `s < w` the stable stem `π^{C₂}_{s,w}` vanishes. -/
theorem c2StablePi_addEquiv_unit_of_neg {s w : ℤ} (hs : s < 0) (hw : s - w < 0) :
    Nonempty (C2StablePi s w ≃+ Unit) := by
  have := stableStem_subsingleton_of_neg hw
  have := (c2StableFixedPoints_bijective (w := w) hs).1.subsingleton
  exact ⟨addEquivUnitOfSubsingleton _⟩

end AtlasOfSpheres
