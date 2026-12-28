import AtlasOfSpheres.Theory.Motivic.MotivicGroups
import AtlasOfSpheres.Theory.Motivic.SplitClifford
import TauCeti.Algebra.Octonion.Automorphism

/-!
# The map from the split `G₂` to the split `Spin₇`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the map `mg2_in_mspin` of the
atlases of the split groups.

`G₂` is the automorphism group of the split octonions `𝕆`. It preserves the octonions of trace `0`,
of rank `7`, and their quadratic form `x ↦ x²`, minus the norm. This gives `G₂ → SO₇`; the lift to
`Spin₇` comes from the spin representation of rank `8`:

* `repSeven`: the split Clifford algebra of rank `7` acts on `𝕆`; a vector acts as the left
  multiplication by an octonion of trace `0` (`octSeven`). Every endomorphism of `𝕆` is the value of
  an even element (`repSeven_even`).
* `gTwoSpin`: the homomorphism of functors `G₂ → Spin₇`, over every commutative ring. The value on
  `g` is the only element of `Spin₇` that acts on `𝕆` as `g` (`apply_gTwoSpin`).

## Main results

* `gTwoSpin_ι`: conjugation by the image of `g` moves the vectors as `g` does. So `G₂ → Spin₇ → SO₇`
  is the action on the octonions of trace `0`.
* `gTwoSpin_injective`: the map is injective over every ring.

## What is not proved

That the quotient `Spin₇ / G₂` is the quadric of the vectors of norm `1` in rank `8`, and any
homotopy sheaf.

## Generality

Every commutative ring, also in characteristic `2`. No source was read for this file.
-/

universe u

open CliffordAlgebra Module CategoryTheory TauCeti Matrix

noncomputable section

namespace AtlasOfSpheres

variable (R : Type u) [CommRing R]

/-! ### The representation on the octonions -/

/-- The octonion of trace `0` with the coordinates of a vector of the split form of rank `7`. -/
def octSeven : SplitModule R 7 →ₗ[R] Octonion R where
  toFun v := ⟨v.2.2 ⟨0, by decide⟩, -v.2.2 ⟨0, by decide⟩, v.1, v.2.1⟩
  map_add' v w := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [add_comm]
  map_smul' r v := by refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp

/-- The vector with the given coordinates. -/
def mkSeven {R : Type u} (x y : Fin 3 → R) (z : R) : SplitModule R 7 := (x, y, ![z])

lemma octSeven_mk (x y : Fin 3 → R) (z : R) : octSeven R (mkSeven x y z) = ⟨z, -z, x, y⟩ := rfl

lemma trace_octSeven (v : SplitModule R 7) : Octonion.trace (octSeven R v) = 0 := by
  simp [octSeven]

lemma octSeven_injective : Function.Injective (octSeven R) := by
  intro v w h
  have h₁ := congrArg Octonion.a h
  refine Prod.ext (congrArg Octonion.v h) (Prod.ext (congrArg Octonion.w h) (funext fun i ↦ ?_))
  change Fin 1 at i
  fin_cases i
  exact h₁

variable {R} in
/-- Every octonion of trace `0` belongs to a vector. -/
lemma exists_octSeven {x : Octonion R} (h : Octonion.trace x = 0) : ∃ v, octSeven R v = x := by
  refine ⟨mkSeven x.v x.w x.a, ?_⟩
  rw [octSeven_mk]
  refine Octonion.ext rfl ?_ rfl rfl
  exact (eq_neg_of_add_eq_zero_right h).symm

lemma octSeven_mul_self (v : SplitModule R 7) :
    octSeven R v * octSeven R v = splitForm R 7 v • 1 := by
  rw [Octonion.mul_self, trace_octSeven, zero_smul, zero_sub, ← neg_smul]
  refine congrArg (· • (1 : Octonion R)) ?_
  rw [splitForm_apply]
  have h : ∑ j, v.2.2 j * v.2.2 j = v.2.2 ⟨0, by decide⟩ * v.2.2 ⟨0, by decide⟩ :=
    Fin.sum_univ_one (fun j : Fin 1 ↦ v.2.2 j * v.2.2 j)
  rw [h]
  simp only [Octonion.norm, octSeven, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
  ring

/-- The representation of the Clifford algebra of rank `7` on the split octonions: a vector acts as
the left multiplication by an octonion of trace `0`. -/
def repSeven : SplitClifford R 7 →ₐ[R] End R (Octonion R) :=
  CliffordAlgebra.lift _ ⟨(LinearMap.mul R (Octonion R)).comp (octSeven R), fun v ↦ by
    ext1 x
    change octSeven R v * (octSeven R v * x) = splitForm R 7 v • x
    rw [← Octonion.left_alternative, octSeven_mul_self, smul_mul_assoc, one_mul]⟩

lemma repSeven_ι (v : SplitModule R 7) (x : Octonion R) :
    repSeven R (ι _ v) x = octSeven R v * x :=
  DFunLike.congr_fun (lift_ι_apply _ _ v) x

/-! ### Every endomorphism is the value of an even element -/

/-- The product of two octonions of trace `0`, as an operator. -/
lemma mul_mul_mem (x y x' y' : Fin 3 → R) (z z' : R) {f : End R (Octonion R)}
    (h : ∀ u, f u = (⟨z, -z, x, y⟩ : Octonion R) * ((⟨z', -z', x', y'⟩ : Octonion R) * u)) :
    f ∈ evenValues (repSeven R) := by
  have h' := vec_mul_vec_mem (φ := repSeven R) (mkSeven x y z) (mkSeven x' y' z')
  convert h' using 1
  ext1 u
  rw [h, mul_apply_eq_comp, repSeven_ι, repSeven_ι]
  rfl

/-- The operator `x ↦ l x • u`. -/
abbrev rankOne (u : Octonion R) (l : Octonion R →ₗ[R] R) : End R (Octonion R) := l.smulRight u

/-- The projection to the first idempotent is the value of an even element. -/
lemma rankOne_corner_mem :
    rankOne R ⟨1, 0, 0, 0⟩ (Octonion.aₗ R) ∈ evenValues (repSeven R) := by
  have k (i : Fin 3) : (LinearMap.mul R (Octonion R) ⟨0, 0, Pi.single i 1, 0⟩ *
      LinearMap.mul R (Octonion R) ⟨0, 0, 0, Pi.single i 1⟩ : End R (Octonion R)) ∈
        evenValues (repSeven R) :=
    mul_mul_mem R (Pi.single i 1) 0 0 (Pi.single i 1) 0 0 fun u ↦ by simp
  convert mul_mem_evenValues (mul_mem_evenValues (k 0) (k 1)) (k 2) using 1
  refine LinearMap.ext fun x ↦ Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp
  · simp
  · fin_cases i <;> simp [cross_apply]
  · fin_cases i <;> simp [cross_apply]

/-- Every operator `x ↦ x.a • u` is the value of an even element. -/
lemma rankOne_col_mem (u : Octonion R) :
    rankOne R u (Octonion.aₗ R) ∈ evenValues (repSeven R) := by
  let U : Submodule R (Octonion R) :=
    (evenValues (repSeven R)).comap ((LinearMap.smulRightₗ (R := R)) (Octonion.aₗ R))
  have hU {u : Octonion R} : u ∈ U ↔ rankOne R u (Octonion.aₗ R) ∈ evenValues (repSeven R) :=
    Iff.rfl
  have step (y : Fin 3 → R) {u : Octonion R} (hu : u ∈ U) :
      (⟨0, 0, 0, y⟩ : Octonion R) * ((⟨1, -1, 0, 0⟩ : Octonion R) * u) ∈ U := by
    have := mul_mem_evenValues (mul_mul_mem R 0 y 0 0 0 1
      (f := LinearMap.mul R _ ⟨0, 0, 0, y⟩ * LinearMap.mul R _ ⟨1, -1, 0, 0⟩)
      fun u ↦ by simp) (hU.1 hu)
    rw [hU]
    convert this using 1
    ext1 x
    simp [rankOne]
  have ha : (⟨1, 0, 0, 0⟩ : Octonion R) ∈ U := rankOne_corner_mem R
  have hw (y : Fin 3 → R) : (⟨0, 0, 0, y⟩ : Octonion R) ∈ U := by
    convert step y ha using 1
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  have hv (y y' : Fin 3 → R) : (⟨0, 0, y ⨯₃ y', 0⟩ : Octonion R) ∈ U := by
    convert step y (hw y') using 1
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  have hb : (⟨0, 1, 0, 0⟩ : Octonion R) ∈ U := by
    convert step (Pi.single 0 1) (hv (Pi.single 1 1) (Pi.single 2 1)) using 1
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [cross_apply]
  have key : u = u.a • ⟨1, 0, 0, 0⟩ + u.b • ⟨0, 1, 0, 0⟩ +
      (u.v 0 • ⟨0, 0, (Pi.single 1 1 : Fin 3 → R) ⨯₃ Pi.single 2 1, 0⟩ +
       u.v 1 • ⟨0, 0, (Pi.single 2 1 : Fin 3 → R) ⨯₃ Pi.single 0 1, 0⟩ +
       u.v 2 • ⟨0, 0, (Pi.single 0 1 : Fin 3 → R) ⨯₃ Pi.single 1 1, 0⟩) + ⟨0, 0, 0, u.w⟩ := by
    refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) ?_
    · simp
    · simp
    · fin_cases i <;> simp [cross_apply]
    · simp
  rw [← hU, key]
  exact add_mem (add_mem (add_mem (U.smul_mem _ ha) (U.smul_mem _ hb))
    (add_mem (add_mem (U.smul_mem _ (hv _ _)) (U.smul_mem _ (hv _ _))) (U.smul_mem _ (hv _ _))))
    (hw _)

/-- Every operator `x ↦ l x • e`, for the first idempotent `e`, is the value of an even element. -/
lemma rankOne_row_mem :
    rankOne R ⟨1, 0, 0, 0⟩ (Octonion.bₗ R) ∈ evenValues (repSeven R) ∧
      (∀ i, rankOne R ⟨1, 0, 0, 0⟩ ((LinearMap.proj i).comp (Octonion.vₗ R)) ∈
        evenValues (repSeven R)) ∧
      ∀ i, rankOne R ⟨1, 0, 0, 0⟩ ((LinearMap.proj i).comp (Octonion.wₗ R)) ∈
        evenValues (repSeven R) := by
  have step (y : Fin 3 → R) {l l' : Octonion R →ₗ[R] R}
      (hl : rankOne R ⟨1, 0, 0, 0⟩ l ∈ evenValues (repSeven R))
      (h : ∀ x, l' x = l ((⟨0, 0, y, 0⟩ : Octonion R) * ((⟨1, -1, 0, 0⟩ : Octonion R) * x))) :
      rankOne R ⟨1, 0, 0, 0⟩ l' ∈ evenValues (repSeven R) := by
    have := mul_mem_evenValues hl (mul_mul_mem R y 0 0 0 0 1
      (f := LinearMap.mul R _ ⟨0, 0, y, 0⟩ * LinearMap.mul R _ ⟨1, -1, 0, 0⟩) fun u ↦ by simp)
    convert this using 1
    ext1 x
    simp [rankOne, h]
  have hw (i) : rankOne R ⟨1, 0, 0, 0⟩ ((LinearMap.proj i).comp (Octonion.wₗ R)) ∈
      evenValues (repSeven R) :=
    step (Pi.single i (-1)) (rankOne_corner_mem R) fun x ↦ by simp
  have hv (i) : rankOne R ⟨1, 0, 0, 0⟩ ((LinearMap.proj i).comp (Octonion.vₗ R)) ∈
      evenValues (repSeven R) := by
    fin_cases i
    · exact step (Pi.single 1 (-1)) (hw 2) fun x ↦ by simp [cross_apply]
    · exact step (Pi.single 2 (-1)) (hw 0) fun x ↦ by simp [cross_apply]
    · exact step (Pi.single 0 (-1)) (hw 1) fun x ↦ by simp [cross_apply]
  exact ⟨step (Pi.single 0 (-1)) (hv 0) fun x ↦ by simp, hv, hw⟩

/-- Every endomorphism of the octonions is the value of an even element. -/
lemma repSeven_even (f : End R (Octonion R)) :
    ∃ x ∈ evenOdd (splitForm R 7) 0, repSeven R x = f := by
  change f ∈ evenValues (repSeven R)
  obtain ⟨hb, hv, hw⟩ := rankOne_row_mem R
  have k (u : Octonion R) {l : Octonion R →ₗ[R] R}
      (hl : rankOne R ⟨1, 0, 0, 0⟩ l ∈ evenValues (repSeven R)) :
      rankOne R u l ∈ evenValues (repSeven R) := by
    convert mul_mem_evenValues (rankOne_col_mem R u) hl using 1
    ext1 x
    simp [rankOne]
  have key : f = rankOne R (f ⟨1, 0, 0, 0⟩) (Octonion.aₗ R) +
      rankOne R (f ⟨0, 1, 0, 0⟩) (Octonion.bₗ R) +
      ∑ i, rankOne R (f ⟨0, 0, Pi.single i 1, 0⟩) ((LinearMap.proj i).comp (Octonion.vₗ R)) +
      ∑ i, rankOne R (f ⟨0, 0, 0, Pi.single i 1⟩) ((LinearMap.proj i).comp (Octonion.wₗ R)) := by
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = x.a • ⟨1, 0, 0, 0⟩ + x.b • ⟨0, 1, 0, 0⟩ +
        ∑ i, x.v i • ⟨0, 0, Pi.single i 1, 0⟩ + ∑ i, x.w i • ⟨0, 0, 0, Pi.single i 1⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · simp
      · simp
      · fin_cases i <;> simp
      · fin_cases i <;> simp
    conv_lhs => rw [hx]
    simp [rankOne, map_sum]
  rw [key]
  exact add_mem (add_mem (add_mem (k _ (rankOne_corner_mem R)) (k _ hb))
    (sum_mem fun i _ ↦ k _ (hv i))) (sum_mem fun i _ ↦ k _ (hw i))

/-- Every endomorphism of the octonions is the value of an odd element. -/
lemma repSeven_odd (f : End R (Octonion R)) :
    ∃ x ∈ evenOdd (splitForm R 7) 1, repSeven R x = f :=
  exists_odd_of_even (e := mkSeven 0 0 1) (by
    have h := congrArg Octonion.a (octSeven_mul_self R (mkSeven 0 0 1))
    rw [octSeven_mk] at h
    simpa using h.symm) (repSeven_even R _)

/-! ### The reversal is the adjoint -/

/-- An octonion that is orthogonal to all others is `0`. -/
lemma eq_of_polar_eq {b c : Octonion R}
    (h : ∀ a, QuadraticMap.polar (Octonion.normQuadraticForm R) a b =
      QuadraticMap.polar (Octonion.normQuadraticForm R) a c) : b = c := by
  simp only [Octonion.polar_normQuadraticForm] at h
  refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa using h ⟨0, 1, 0, 0⟩
  · simpa using h ⟨1, 0, 0, 0⟩
  · simpa using h ⟨0, 0, 0, Pi.single i 1⟩
  · simpa using h ⟨0, 0, Pi.single i 1, 0⟩

/-- The reversal of an even element acts as the adjoint for the polar form of the norm. -/
lemma polar_repSeven {x : SplitClifford R 7} (hx : x ∈ evenOdd (splitForm R 7) 0) :
    ∀ a b, QuadraticMap.polar (Octonion.normQuadraticForm R) (repSeven R x a) b =
      QuadraticMap.polar (Octonion.normQuadraticForm R) a (repSeven R (reverse x) b) := by
  have hv (v a b) : QuadraticMap.polar (Octonion.normQuadraticForm R) (octSeven R v * a) b =
      -QuadraticMap.polar (Octonion.normQuadraticForm R) a (octSeven R v * b) := by
    rw [Octonion.polar_normQuadraticForm_mul_left, Octonion.mem_imaginary_iff_conj_eq_neg.1
      (Octonion.mem_imaginary.2 (trace_octSeven R v)), neg_mul, QuadraticMap.polar_neg_right]
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    intro a b
    rw [reverse.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  | add x y _ _ hx hy =>
    intro a b
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, hx, hy]
  | ι_mul_ι_mul v w x _ hx =>
    intro a b
    rw [reverse.map_mul, reverse.map_mul, reverse_ι, reverse_ι]
    simp only [map_mul, mul_apply_eq_comp, repSeven_ι]
    rw [hv, hv, neg_neg, hx]

/-! ### The lift of `G₂` -/

/-- `G₂` on the octonions. -/
def gTwoRep : OctonionAut R →* End R (Octonion R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (automorphismGroup R (Octonion R)).subtype

lemma gTwoRep_apply (g : OctonionAut R) (x : Octonion R) : gTwoRep R g x = g.1 x := rfl

variable {R} in
/-- An automorphism moves the vectors. -/
lemma gTwoRep_mul_ι {g : OctonionAut R} {v w : SplitModule R 7}
    (h : octSeven R w = g.1 (octSeven R v)) :
    gTwoRep R g * repSeven R (ι _ v) = repSeven R (ι _ w) * gTwoRep R g := by
  ext1 x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, repSeven_ι, repSeven_ι, h]
  exact map_mul_of_mem_automorphismGroup g.2 _ _

/-- The action of `G₂` on the octonions lifts to `Spin₇`. -/
lemma dataSeven : SpinLiftData (repSeven R) (gTwoRep R) where
  even_inj _ := eq_zero_of_even _ (repSeven_even R) (repSeven_odd R)
    (by intro _; rw [finrank_linearMap, Octonion.finrank_eq_eight]; norm_num)
  odd_inj _ := eq_zero_of_odd _ (repSeven_even R) (repSeven_odd R)
    (by intro _; rw [finrank_linearMap, Octonion.finrank_eq_eight]; norm_num)
  exists_even g := repSeven_even R _
  normalizes g v := by
    obtain ⟨w, hw⟩ := exists_octSeven (x := g.1 (octSeven R v))
      ((Octonion.trace_map_of_mem_automorphismGroup g.2 _).trans (trace_octSeven R v))
    exact ⟨w, gTwoRep_mul_ι hw⟩
  reverse_eq g x hx h := by
    refine LinearMap.ext fun b ↦ eq_of_polar_eq R fun a ↦ ?_
    rw [← polar_repSeven R hx, h, gTwoRep_apply, gTwoRep_apply,
      ← Octonion.polar_map_of_mem_automorphismGroup g.2 a]
    congr 1
    exact (DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel g)) b).symm

variable {R} in
/-- The representation is natural in the ring. -/
lemma repSeven_cliffordMap {A : Type u} [CommRing A] (f : R →+* A) (x : SplitClifford R 7)
    (y : Octonion R) : repSeven A (cliffordMap 7 f x) (Octonion.map f y) =
      Octonion.map f (repSeven R x y) := by
  induction x using CliffordAlgebra.induction generalizing y with
  | algebraMap r =>
    rw [cliffordMap_algebraMap, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, Octonion.map_smul]
  | ι v =>
    rw [cliffordMap_ι, repSeven_ι, repSeven_ι, map_mul]
    refine congrArg (· * _) (Octonion.ext rfl ?_ rfl rfl)
    exact (map_neg f _).symm
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, ha]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- *The homomorphism `G₂ → Spin₇`* of split groups, as functors on commutative rings. -/
def gTwoSpin : g2Functor.{u} ⟶ spinFunctor.{u} 7 where
  app R := GrpCat.ofHom (dataSeven R).spinLift
  naturality {R A} f := by
    ext g : 2
    refine (dataSeven A).splitSpin_ext ((((dataSeven A).apply_spinLift _).trans ?_))
    refine octonion_linearMap_ext f.hom fun x ↦ ?_
    refine Eq.trans ?_ (repSeven_cliffordMap f.hom _ x).symm
    refine (octonionAutMap_map f.hom g x).trans (congrArg (Octonion.map f.hom) ?_)
    exact (DFunLike.congr_fun ((dataSeven R).apply_spinLift g) x).symm

variable {R}

/-- The image of `g` in `Spin₇` acts on the octonions as `g`. -/
lemma apply_gTwoSpin (g : OctonionAut R) (x : Octonion R) :
    repSeven R ((splitSpin R 7).subtype ((gTwoSpin.app (.of R)).hom g)) x = g.1 x :=
  DFunLike.congr_fun ((dataSeven R).apply_spinLift g) x

/-- Conjugation by the image of `g` in `Spin₇` moves the vectors, which are the octonions of
trace `0`, as `g` does. -/
theorem gTwoSpin_ι (g : OctonionAut R) {v w : SplitModule R 7}
    (h : octSeven R w = g.1 (octSeven R v)) :
    ((splitSpin R 7).subtype ((gTwoSpin.app (.of R)).hom g) : SplitClifford R 7) * ι _ v =
      ι _ w * ((splitSpin R 7).subtype ((gTwoSpin.app (.of R)).hom g) : SplitClifford R 7) := by
  have he : ((splitSpin R 7).subtype ((gTwoSpin.app (.of R)).hom g) : SplitClifford R 7) ∈
      evenOdd (splitForm R 7) 0 := ((dataSeven R).spinLift g).2.1
  refine (dataSeven R).odd_ext (clifford_mul_ι_odd he v) (clifford_ι_mul_odd he w) ?_
  have ha := (dataSeven R).apply_spinLift g
  rw [map_mul, map_mul]
  exact ((congrArg (· * _) ha).trans (gTwoRep_mul_ι h)).trans (congrArg (_ * ·) ha).symm

/-- The homomorphism `G₂ → Spin₇` is injective over every ring. -/
theorem gTwoSpin_injective : Function.Injective (gTwoSpin.app (.of R)).hom := by
  intro g h hgh
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  refine (apply_gTwoSpin g x).symm.trans (Eq.trans ?_ (apply_gTwoSpin h x))
  exact congrArg (fun u ↦ repSeven R ((splitSpin R 7).subtype u) x) hgh

end AtlasOfSpheres

end
