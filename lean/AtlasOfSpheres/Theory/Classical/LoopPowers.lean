import AtlasOfSpheres.Theory.Classical.FreudenthalEven

/-!
# Cup powers on the loops of an odd sphere

Let `n = m + 2` be even and `x ∈ Hⁿ(ΩSⁿ⁺¹)` the class with value one on the bottom sphere. For the
multiplication `ρ : Sⁿ × ΩSⁿ⁺¹ → ΩSⁿ⁺¹`, `(s, y) ↦ y · σ(s)`, one has `ρ^* x = 1 × x + s × 1`, and
since `n` is even and `s² = 0`, `ρ^* (xʲ) = 1 × xʲ + j (s × xʲ⁻¹)`. Hence the value of `xʲ⁺¹` on
`ρ_*([Sⁿ] × z)` is `j + 1` times the value of `xʲ` on `z`. Every class of positive degree is such an
image, so over a field of characteristic zero each nonzero class of positive degree is detected by
a power of `x`.

This is the multiplicative part of Serre's theorem that the homotopy groups of an odd sphere are
finite above its dimension: a map to `ΩSⁿ⁺¹` from a space without cohomology in degree `n` is zero
on rational homology in all positive degrees.

## Main definitions

* `AtlasOfSpheres.LoopPowers.cupPow`: the power `xʲ⁺¹`.
* `AtlasOfSpheres.LoopPowers.mulSphere`: the map `z ↦ ρ_*([Sⁿ] × z)`.

## Main results

* `AtlasOfSpheres.LoopPowers.slantEquiv_cupPow`: the two components of `ρ^* (xʲ⁺¹)`.
* `AtlasOfSpheres.LoopPowers.exists_cupPow_ne_zero`: a power of `x` detects each nonzero class.

**Generality.** The formula holds over every commutative ring, the detection over a field of
characteristic zero. The index `j` counts from the first power, because the slant decomposition of
TauCeti is stated for degrees `a + n`.

No source was read for this file; the argument is the standard computation of the cohomology ring
of the loops on an odd sphere.
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Metric Module

namespace AtlasOfSpheres.LoopPowers

open LoopCup Freudenthal

variable (k : Type) [CommRing k] (m : ℕ)

/-- The splitting `H^{a+n}(Sⁿ × ΩSⁿ⁺¹) ≅ H^{a+n}(ΩSⁿ⁺¹) × Hᵃ(ΩSⁿ⁺¹)`, `n = m + 2`. -/
abbrev slantEquiv (a : ℕ) := TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat k)) (ML m)
  (sphereBasePoint (m + 1)) a

/-- The multiplication `Sⁿ × ΩSⁿ⁺¹ → ΩSⁿ⁺¹`, `(s, y) ↦ y · σ(s)`. -/
abbrev loopMul : TopCat.sphere.{0} (m + 1 + 1) ⊗ ML m ⟶ ML m := mulBy (mooreSuspension' (m + 2))

/-- There is a class `x` of degree `n` on `ΩSⁿ⁺¹` whose pullback to `Sⁿ × ΩSⁿ⁺¹` has the components
`x` and `1`. -/
theorem exists_slantEquiv_eq_one : ∃ x : Co k (ML m) (0 + (m + 1 + 1)),
    slantEquiv k m 0 (TopCat.singularCohomologyMap (loopMul m) _ x) =
      (x, (ML m).singularCohomologyZeroOne) := by
  have he : m + 1 + 1 + 0 = 0 + (m + 1 + 1) := by omega
  obtain ⟨x, hxy⟩ := exists_class k m he
  let σ := mooreSuspension' (m + 2)
  let ρ := mulBy σ
  refine ⟨x, ?_⟩
  set x' := TopCat.singularCohomologyMap ρ (0 + (m + 1 + 1)) x with hx'
  let Φ := slantEquiv k m 0
  have hc := TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (k := k)
    (X := ML m) (1 : MooreLoopSphere (m + 2)) (Φ x').2
  have hc₀ : singularCohomologyZeroEval (X := ML m) (1 : MooreLoopSphere (m + 2)) (Φ x').2 = 1 := by
    refine (zeroEval_singularSlant k he (singularHomologyTopCatSphereGenerator k (m + 1)) x'
      (1 : MooreLoopSphere (m + 2))).trans ?_
    refine Eq.trans ?_ hxy
    have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality ρ k
      (0 + (m + 1 + 1)) x) (((singularHomologyFunctor (ModuleCat.{0} k) (0 + (m + 1 + 1))).obj
        (𝟙_ _)).map (CartesianMonoidalCategory.lift (𝟙 (TopCat.sphere.{0} (m + 1 + 1)))
          (TopCat.ofHom (ContinuousMap.const _ (1 : MooreLoopSphere (m + 2)))))
            (gen k (m + 1) he))
    refine n₁.trans (congrArg
      (ConcreteCategory.hom ((ML m).singularKronecker k (0 + (m + 1 + 1)) x)) ?_)
    have hρ : CartesianMonoidalCategory.lift (𝟙 (TopCat.sphere.{0} (m + 1 + 1)))
        (TopCat.ofHom (ContinuousMap.const _ (1 : MooreLoopSphere (m + 2)))) ≫ ρ = σ := by
      refine TopCat.hom_ext (ContinuousMap.ext fun s ↦ ?_)
      exact one_mul (σ s)
    have h := congrArg ((singularHomologyFunctor (ModuleCat.{0} k) (0 + (m + 1 + 1))).obj
      (𝟙_ _)).map hρ
    rw [CategoryTheory.Functor.map_comp] at h
    exact ConcreteCategory.congr_hom h _
  have hb : (Φ x').1 = x := by
    refine (TopCat.singularSlant_singularHomology₀Section (𝟙_ (ModuleCat k)) _ (ML m)
      (λ_ (𝟙_ (ModuleCat.{0} k))).hom _ (sphereBasePoint (m + 1)) 1 (fun s ↦ by simp) x').trans ?_
    exact cohomologyMap_slice_mulBy k σ (sphereBasePoint (m + 1)) _ x
  rw [hc₀, one_smul] at hc
  exact Prod.ext hb hc

/-- The degree `j · n` of the power `xʲ`, written so that the degrees of products agree by
definition. -/
def powDeg : ℕ → ℕ
  | 0 => 0
  | j + 1 => powDeg j + 0 + (m + 1 + 1)

variable {k m}

/-- The power `xʲ⁺¹`, of degree `j · n + n`. -/
def cupPow (x : Co k (ML m) (0 + (m + 1 + 1))) : (j : ℕ) → Co k (ML m) (powDeg m j + (m + 1 + 1))
  | 0 => x
  | j + 1 => (ML m).singularCup k (λ_ _).inv (λ_ _).hom (powDeg m j + (m + 1 + 1))
      (0 + (m + 1 + 1)) (powDeg m j + 0 + (m + 1 + 1) + (m + 1 + 1)) (by omega) (cupPow x j) x

/-- The second component of the pullback of `xʲ⁺¹`: the class `(j + 1) xʲ`, with `x⁰ = 1`. -/
def slantPow (x : Co k (ML m) (0 + (m + 1 + 1))) : (j : ℕ) → Co k (ML m) (powDeg m j)
  | 0 => (ML m).singularCohomologyZeroOne
  | j + 1 => ((j : k) + 2) • cupPow x j

/-- *The pullback of a power*: the components of `ρ^* (xʲ⁺¹)` are `xʲ⁺¹` and `(j + 1) xʲ`, for `n`
even. -/
theorem slantEquiv_cupPow (hm : Even (m + 2)) {x : Co k (ML m) (0 + (m + 1 + 1))}
    (hx : slantEquiv k m 0 (TopCat.singularCohomologyMap (loopMul m) _ x) =
      (x, (ML m).singularCohomologyZeroOne)) (j : ℕ) :
    slantEquiv k m (powDeg m j) (TopCat.singularCohomologyMap (loopMul m) _ (cupPow x j)) =
      (cupPow x j, slantPow x j) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    have key := TopCat.singularCohomologySphereProdSlantEquiv_singularCup (k := k) (Y := ML m)
      (sphereBasePoint (m + 1)) (powDeg m j) 0 (cupPow x j, slantPow x j)
      (x, (ML m).singularCohomologyZeroOne)
    rw [← ih, ← hx, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ih, hx,
      TopCat.singularCup_naturality] at key
    refine key.trans (Prod.ext rfl ?_)
    have hs : ((-1 : ℤ) ^ ((m + 1 + 1) * (powDeg m j + (m + 1 + 1)))) = 1 :=
      (Even.mul_right hm _).neg_one_pow
    dsimp only
    rw [hs, one_smul]
    have h1 : (ML m).singularCup k (λ_ _).inv (λ_ _).hom (powDeg m j + (m + 1 + 1)) 0
        (powDeg m j + 0 + (m + 1 + 1)) (by omega) (cupPow x j)
          (ML m).singularCohomologyZeroOne = cupPow x j :=
      TopCat.singularCup_singularCohomologyZeroOne_right (k := k) (X := ML m) _ _
    rw [h1]
    cases j with
    | zero =>
      have h2 : (ML m).singularCup k (λ_ _).inv (λ_ _).hom 0 (0 + (m + 1 + 1))
          (0 + 0 + (m + 1 + 1)) (by omega) (ML m).singularCohomologyZeroOne x = x :=
        TopCat.singularCup_singularCohomologyZeroOne_left (k := k) (X := ML m) _ _
      refine (congrArg (· + x) h2).trans ?_
      change x + x = ((0 : ℕ) + 2 : k) • x
      rw [show ((0 : ℕ) + 2 : k) = 2 by norm_num, two_smul]
    | succ j =>
      have h2 : (ML m).singularCup k (λ_ _).inv (λ_ _).hom (powDeg m (j + 1)) (0 + (m + 1 + 1))
          (powDeg m (j + 1) + 0 + (m + 1 + 1)) (by omega) (slantPow x (j + 1)) x =
          ((j : k) + 2) • cupPow x (j + 1) := by
        change (ML m).singularCup k _ _ _ _ _ _ (((j : k) + 2) • cupPow x j) x = _
        rw [map_smul, LinearMap.smul_apply]
        rfl
      refine (congrArg (· + cupPow x (j + 1)) h2).trans ?_
      change _ = (((j + 1 : ℕ) : k) + 2) • cupPow x (j + 1)
      push_cast
      module

variable (k m) in
/-- The map `z ↦ ρ_*([Sⁿ] × z)` from `H_q(ΩSⁿ⁺¹)` to `H_{q+n}(ΩSⁿ⁺¹)`. -/
def mulSphere (q : ℕ) (z : Hom' k q (ML m)) : Hom' k (q + (m + 1 + 1)) (ML m) :=
  ((singularHomologyFunctor (ModuleCat.{0} k) (q + (m + 1 + 1))).obj (𝟙_ _)).map (loopMul m)
    (TopCat.singularHomologyCrossBilinear k _ _ (m + 1 + 1) q (q + (m + 1 + 1)) (by omega)
      (singularHomologyTopCatSphereGenerator k (m + 1)) z)

/-- The value of a class `φ` on `ρ_*([Sⁿ] × z)` is the value of the second component of `ρ^* φ` on
`z`. -/
theorem kronecker_mulSphere {a : ℕ} (φ : Co k (ML m) (a + (m + 1 + 1))) (z : Hom' k a (ML m)) :
    (ML m).singularKronecker k (a + (m + 1 + 1)) φ (mulSphere k m a z) =
      (ML m).singularKronecker k a
        (slantEquiv k m a (TopCat.singularCohomologyMap (loopMul m) _ φ)).2 z := by
  have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality (loopMul m) k
    (a + (m + 1 + 1)) φ) (TopCat.singularHomologyCrossBilinear k _ _ (m + 1 + 1) a
      (a + (m + 1 + 1)) (by omega) (singularHomologyTopCatSphereGenerator k (m + 1)) z)
  refine n₁.symm.trans ?_
  refine (congrArg _ (TopCat.singularHomologyCrossBilinear_apply k (TopCat.sphere.{0} (m + 1 + 1))
    (ML m) (m + 1 + 1) a (a + (m + 1 + 1)) (by omega)
    (singularHomologyTopCatSphereGenerator k (m + 1)) z)).trans ?_
  exact (TopCat.singularKronecker_singularSlant (k := k) (M := 𝟙_ (ModuleCat.{0} k))
    (TopCat.sphere.{0} (m + 1 + 1)) (ML m) (λ_ (𝟙_ (ModuleCat.{0} k))).hom (m + 1 + 1) a
    (a + (m + 1 + 1)) (by omega) (singularHomologyTopCatSphereGenerator k (m + 1))
    (TopCat.singularCohomologyMap (loopMul m) _ φ) z).symm

/-- Every class of degree `q + n` is of the form `ρ_*([Sⁿ] × z)`. -/
theorem surjective_mulSphere (q : ℕ) : Function.Surjective (mulSphere k m q) := fun w ↦ by
  obtain ⟨z, hz⟩ := exists_eq_mulBy k m q w
  exact ⟨z, hz.symm⟩

/-- If `x` pulls back to zero, so do its powers. -/
theorem singularCohomologyMap_cupPow_eq_zero (x : Co k (ML m) (0 + (m + 1 + 1))) {S : TopCat.{0}}
    (g : S ⟶ ML m) (hg : TopCat.singularCohomologyMap g _ x = 0) (j : ℕ) :
    TopCat.singularCohomologyMap g _ (cupPow x j) = 0 := by
  cases j with
  | zero => exact hg
  | succ j =>
    refine (TopCat.singularCup_naturality g _ _ _ _ _ _ _ _ _).symm.trans ?_
    rw [hg, map_zero]

section Field

variable {F : Type} [Field F]

/-- Over a field a nonzero homology class is detected by a cohomology class. -/
theorem exists_kronecker_ne_zero {X : TopCat.{0}} {q : ℕ} {z : Hom' F q X} (hz : z ≠ 0) :
    ∃ φ : Co F X q, X.singularKronecker F q φ z ≠ (0 : F) := by
  have : Injective (𝟙_ (ModuleCat.{0} F)) := ModuleCat.injective_of_isSemisimpleRing F _
  obtain ⟨f, hfz⟩ : ∃ f : Module.Dual F (Hom' F q X), f z ≠ 0 := by
    by_contra! h
    exact hz ((Module.forall_dual_apply_eq_zero_iff F z).1 h)
  obtain ⟨φ, hφ⟩ := (X.singularKronecker_bijective F q).2 (ModuleCat.ofHom f)
  exact ⟨φ, by rw [hφ]; exact hfz⟩

/-- The unit class detects each nonzero class of degree zero, because `ΩSⁿ⁺¹` is path connected. -/
theorem kronecker_one_ne_zero {z : Hom' F 0 (ML m)} (hz : z ≠ 0) :
    (ML m).singularKronecker F 0 (ML m).singularCohomologyZeroOne z ≠ (0 : F) := by
  obtain ⟨φ, hφ⟩ := exists_kronecker_ne_zero hz
  rw [TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (k := F)
    (X := ML m) (1 : MooreLoopSphere (m + 2)) φ, map_smul] at hφ
  exact fun h ↦ hφ ((congrArg (singularCohomologyZeroEval (X := ML m)
    (1 : MooreLoopSphere (m + 2)) φ • ·) h).trans (smul_zero _))

/-- The value of `xʲ⁺¹` on `ρ_*([Sⁿ] × z)` is the value of `(j + 1) xʲ` on `z`. -/
theorem kronecker_cupPow_mulSphere [CharZero F] (hm : Even (m + 2))
    {x : Co F (ML m) (0 + (m + 1 + 1))}
    (hx : slantEquiv F m 0 (TopCat.singularCohomologyMap (loopMul m) _ x) =
      (x, (ML m).singularCohomologyZeroOne)) (j : ℕ) (z : Hom' F (powDeg m j) (ML m)) :
    (ML m).singularKronecker F _ (cupPow x j) (mulSphere F m _ z) =
      (ML m).singularKronecker F _ (slantPow x j) z := by
  rw [kronecker_mulSphere, slantEquiv_cupPow hm hx]

/-- *The powers of `x` detect the homology of `ΩSⁿ⁺¹`* over a field of characteristic zero, `n`
even: for each nonzero class of positive degree there is a power of `x` with a nonzero value. -/
theorem exists_cupPow_ne_zero [CharZero F] (hm : Even (m + 2))
    {x : Co F (ML m) (0 + (m + 1 + 1))}
    (hx : slantEquiv F m 0 (TopCat.singularCohomologyMap (loopMul m) _ x) =
      (x, (ML m).singularCohomologyZeroOne))
    (hlow : ∀ i, 0 < i → i < m + 2 → Subsingleton (Hom' F i (ML m))) (e : ℕ) (he : 0 < e)
    (w : Hom' F e (ML m)) (hw : w ≠ 0) :
    ∃ (j : ℕ) (h : powDeg m j + (m + 1 + 1) = e),
      (ML m).singularKronecker F e (h ▸ cupPow x j : Co F (ML m) e) w ≠ (0 : F) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases lt_or_ge e (m + 2) with h | h
    · have := hlow e he h
      exact (hw (Subsingleton.elim _ _)).elim
    obtain ⟨q, rfl⟩ : ∃ q, e = q + (m + 1 + 1) := ⟨e - (m + 2), by omega⟩
    obtain ⟨z, rfl⟩ := surjective_mulSphere q w
    have hz : z ≠ 0 := by
      rintro rfl
      refine hw ((congrArg _ (map_zero _)).trans (map_zero _))
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨0, rfl, ?_⟩
      have := kronecker_cupPow_mulSphere hm hx 0 z
      exact fun h ↦ kronecker_one_ne_zero hz (this.symm.trans h)
    obtain ⟨j, rfl, hj⟩ := ih q (by omega) hq z hz
    refine ⟨j + 1, rfl, fun h ↦ ?_⟩
    have h' := (kronecker_cupPow_mulSphere hm hx (j + 1) z).symm.trans h
    change (ML m).singularKronecker F _ (((j : F) + 2) • cupPow x j) z = (0 : F) at h'
    rw [map_smul] at h'
    have h2 : (j : F) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + 1)
    exact smul_ne_zero h2 hj h'

end Field

end AtlasOfSpheres.LoopPowers
