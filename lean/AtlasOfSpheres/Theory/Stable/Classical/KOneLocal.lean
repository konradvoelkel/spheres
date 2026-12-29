import AtlasOfSpheres.Theory.Stable.Classical.ClassicalSpectrum
import AtlasOfSpheres.ForMathlib.CategoryTheory.Localization.Completion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Periodic K-theory modulo `p` and the `K(1)`-local sphere

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The `K(1)`-local sphere at a prime `p` is the Bousfield localization of the sphere spectrum at
complex K-theory modulo `p`. It is defined here by its universal property in the stable homotopy
category `ClassicalSpectrum.SH`: a reflection of the sphere to the objects that receive no
non-trivial map from an acyclic object. For this the periodic spectrum is needed, not `ku`.

* *The periodic spectrum.* `periodicK` has the spaces `U(2ⁿ) × ΩU(2ⁿ)`. The structure map sends a
  loop `ω` at the time `s` to the block matrix of `ω(s)` and `1`, and a unitary matrix `u` to the
  double loop `(s, t) ↦ b(q(s, t), u)`, with `q` the collapse `I² → S²` and `b` the *Bott map*
  `S² × U(N) → U(2N)`, `b(x, u) = ((1 - Pₓ) ⊗ 1 + Pₓ ⊗ u) ((1 - P_*) ⊗ 1 + P_* ⊗ u)⁻¹`. Here
  `Pₓ` is the projection of `ℂ²` to the line that corresponds to the point `x` of `S²`.
  In alternating degrees these are the spaces `U, ΩU, U, …` of `KU` and the spaces `ΩU, U, ΩU, …`
  of its suspension, so `periodicK` is `KU ∨ ΣKU`.
* *Modulo `p`.* `mooreCotensor p E` is the spectrum of the based maps from the Moore space
  `S¹ ∪ₚ D²` to `E`. A map from the Moore space is a map `f` from the unit disk with
  `f(ζz) = f(z)` on the circle, for `ζ = exp(2πi/p)`.
* *Acyclic objects.* `Z` is `KU/p`-acyclic if every map from `Z` to `periodicK` modulo `p` is
  trivial: the cohomology of `Z` in `KU/p` vanishes in even and in odd degrees.

## Main definitions

* `KOne.lineProjection x`, `KOne.tensorLine x`, `KOne.bott`: the projection `Pₓ`, the homomorphism
  `u ↦ (1 - Pₓ) ⊗ 1 + Pₓ ⊗ u`, and the Bott map.
* `KOne.periodicK`, `KOne.mooreCotensor`, `KOne.modPK p`: the spectra.
* `KOne.IsAcyclic p`: the `KU/p`-acyclic objects of the stable homotopy category.
* `KOneLocalSphere p`: a localization of the sphere spectrum; `KOneLocalSphere.Pi L k`,
  `KOneLocalSphere.unit L k`: its homotopy groups, and the map from the stable stems.

## Main results

* `KOne.lineProjection_mul_self`, `KOne.star_lineProjection`: `Pₓ` is an orthogonal projection.
* `KOne.bott_pt`, `KOne.bott_one`: the Bott map is trivial at the base points.
* `KOneLocalSphere.piEquiv`: the homotopy groups do not depend on the choice of the localization,
  and `KOneLocalSphere.piEquiv_unit`: nor does the map from the stable stems.

## What is not proved

* That a localization exists (Bousfield). The type `KOneLocalSphere p` could be empty as far as Lean
  knows, and a statement about every localization is a statement only as far as one exists.
* That the localization is at the first Morava K-theory `K(1)`. The spectrum `KU/p` is `K(1)` for
  `p = 2` and a sum of `p - 1` shifts of `K(1)` for odd `p` (Adams), and
  `K(1)^*(Z)` is the dual of `K(1)_*(Z)` over the graded field `K(1)_*`, so an object is acyclic
  for homology exactly when it is for cohomology.
* That `periodicK` is `KU ∨ ΣKU` of the literature, which is Bott's periodicity theorem in the form
  `U ≃ Ω²U`.

## References

* A. K. Bousfield, _The localization of spectra with respect to homology_, Topology 18 (1979):
  the localization at K-theory with coefficients (Theorem 4.3 and Corollary 4.7, read for the
  atlas, `docs/VERIFICATION.md`, not again for this file).
* M. F. Atiyah, _K-theory_, Benjamin, 1967: the Bott class as the line bundle of `S²` minus the
  trivial one. Not read for this file, so without a locator.
-/

open CategoryTheory TauCeti
open scoped Topology Kronecker Matrix

noncomputable section

namespace AtlasOfSpheres

/-- The unit interval. -/
local notation "I" => unitInterval

namespace KOne

/-! ### The Bott map -/

/-- *The projection `Pₓ` of `ℂ²` to a line*, for `x = (x₀, x₁, x₂)` in `S²`:
`(1 + x₀σ₁ + x₁σ₂ + x₂σ₃) / 2` with the Pauli matrices. -/
def lineProjection (x : Sphere 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (x.val 2 : ℂ)) / 2, ((x.val 0 : ℂ) - x.val 1 * Complex.I) / 2;
    ((x.val 0 : ℂ) + x.val 1 * Complex.I) / 2, (1 - (x.val 2 : ℂ)) / 2]

/-- The coordinates of a point of `S²` satisfy the equation of the sphere. -/
theorem sphere_two_eq (x : Sphere 2) :
    (x.val 0 : ℂ) ^ 2 + (x.val 1 : ℂ) ^ 2 + (x.val 2 : ℂ) ^ 2 = 1 := by
  have h : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  have h2 := EuclideanSpace.norm_sq_eq x.val
  rw [h, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h2
  exact_mod_cast h2.symm

/-- `Pₓ` is idempotent. -/
theorem lineProjection_mul_self (x : Sphere 2) :
    lineProjection x * lineProjection x = lineProjection x := by
  have h := sphere_two_eq x
  have hI := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lineProjection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one] <;>
    first
      | (ring; done)
      | linear_combination h / 4 - (x.val 1 : ℂ) ^ 2 * hI / 4

/-- `Pₓ` is self-adjoint. -/
theorem star_lineProjection (x : Sphere 2) : star (lineProjection x) = lineProjection x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lineProjection, Matrix.star_apply, sub_eq_add_neg]

/-- `Pₓ` is continuous in `x`. -/
theorem continuous_lineProjection : Continuous lineProjection := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [lineProjection, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> fun_prop

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix `(1 - Pₓ) ⊗ 1 + Pₓ ⊗ u`, which acts by `u` on the line of `x` and by the identity
on its complement. -/
def tensorLineMatrix (x : Sphere 2) (u : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  (1 - lineProjection x) ⊗ₖ (1 : Matrix ι ι ℂ) + lineProjection x ⊗ₖ u

/-- `u ↦ (1 - Pₓ) ⊗ 1 + Pₓ ⊗ u` keeps products. -/
theorem tensorLineMatrix_mul (x : Sphere 2) (u v : Matrix ι ι ℂ) :
    tensorLineMatrix x (u * v) = tensorLineMatrix x u * tensorLineMatrix x v := by
  have h := lineProjection_mul_self x
  have h1 : (1 - lineProjection x) * (1 - lineProjection x) = 1 - lineProjection x := by
    rw [sub_mul, mul_sub, mul_sub, h]; simp
  have h2 : (1 - lineProjection x) * lineProjection x = 0 := by rw [sub_mul, h]; simp
  have h3 : lineProjection x * (1 - lineProjection x) = 0 := by rw [mul_sub, h]; simp
  simp only [tensorLineMatrix, add_mul, mul_add, ← Matrix.mul_kronecker_mul, h, h1, h2, h3,
    Matrix.zero_kronecker, mul_one, add_zero, zero_add]

omit [Fintype ι] in
/-- `u ↦ (1 - Pₓ) ⊗ 1 + Pₓ ⊗ u` keeps the identity. -/
theorem tensorLineMatrix_one (x : Sphere 2) : tensorLineMatrix x (1 : Matrix ι ι ℂ) = 1 := by
  rw [tensorLineMatrix, ← Matrix.add_kronecker, sub_add_cancel, Matrix.one_kronecker_one]

omit [Fintype ι] in
/-- `u ↦ (1 - Pₓ) ⊗ 1 + Pₓ ⊗ u` keeps adjoints. -/
theorem star_tensorLineMatrix (x : Sphere 2) (u : Matrix ι ι ℂ) :
    star (tensorLineMatrix x u) = tensorLineMatrix x (star u) := by
  have h : (lineProjection x)ᴴ = lineProjection x := star_lineProjection x
  simp only [tensorLineMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h]

/-- *The homomorphism `u ↦ (1 - Pₓ) ⊗ 1 + Pₓ ⊗ u`* from `U(N)` to `U(2N)`. -/
def tensorLine (x : Sphere 2) : Matrix.unitaryGroup ι ℂ →* Matrix.unitaryGroup (Fin 2 × ι) ℂ where
  toFun u := ⟨tensorLineMatrix x u.val, Matrix.mem_unitaryGroup_iff.2 (by
    rw [star_tensorLineMatrix, ← tensorLineMatrix_mul, Matrix.mem_unitaryGroup_iff.1 u.property,
      tensorLineMatrix_one])⟩
  map_one' := Subtype.ext (tensorLineMatrix_one x)
  map_mul' u v := Subtype.ext (tensorLineMatrix_mul x u.val v.val)

/-- `(1 - Pₓ) ⊗ 1 + Pₓ ⊗ u` is continuous in `x` and `u` together. -/
theorem continuous_tensorLine :
    Continuous fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦ tensorLine p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hP (a b : Fin 2) : Continuous fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦
      lineProjection p.1 a b := (continuous_lineProjection.matrix_elem a b).comp continuous_fst
  have hu (a b : ι) : Continuous fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦
      (p.2 : Matrix ι ι ℂ) a b :=
    (continuous_subtypeVal.matrix_elem a b).comp continuous_snd
  simp only [tensorLineMatrix, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply]
  exact ((continuous_const.sub (hP _ _)).mul continuous_const).add ((hP _ _).mul (hu _ _))

/-- *The Bott map* `S² × U(N) → U(2N)`: the product of `u` with the class of the line bundle of
`S²` minus the trivial line bundle, normalized to `1` at the base point of `S²`. -/
def bott (x : Sphere 2) (u : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup (Fin 2 × ι) ℂ :=
  tensorLine x u * tensorLine (Sphere.pt 2) (star u)

/-- The Bott map is `1` at the base point of `S²`. -/
@[simp]
theorem bott_pt (u : Matrix.unitaryGroup ι ℂ) : bott (Sphere.pt 2) u = 1 := by
  rw [bott, ← map_mul, Unitary.mul_star_self, map_one]

/-- The Bott map is `1` at the identity matrix. -/
@[simp]
theorem bott_one (x : Sphere 2) : bott x (1 : Matrix.unitaryGroup ι ℂ) = 1 := by
  rw [bott, star_one, map_one, map_one, mul_one]

/-- The product in the Bott map is continuous, with any point `y` in place of the base point. -/
theorem continuous_bott_aux (y : Sphere 2) :
    Continuous fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦
      tensorLine p.1 p.2 * tensorLine y (star p.2) := by
  have hs : Continuous fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦ star p.2 :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd).star _
  have h2 : Continuous fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦ tensorLine y (star p.2) :=
    Continuous.comp (g := fun q : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦ tensorLine q.1 q.2)
      (f := fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦ (y, star p.2)) continuous_tensorLine
      (continuous_const.prodMk hs)
  exact continuous_tensorLine.mul h2

/-- The Bott map is continuous. -/
theorem continuous_bott :
    Continuous fun p : Sphere 2 × Matrix.unitaryGroup ι ℂ ↦ bott p.1 p.2 :=
  continuous_bott_aux (Sphere.pt 2)

attribute [irreducible] bott tensorLine

/-! ### The periodic spectrum -/

variable (ι) in
/-- The space `U(N) × ΩU(N)`, with the identity matrix and the constant loop as base point. -/
abbrev unitaryAndLoops : BasedTopologicalSpace.{0} :=
  ⟨Matrix.unitaryGroup ι ℂ × Path (1 : Matrix.unitaryGroup ι ℂ) 1, (1, Path.refl 1)⟩

/-- The collapse `q : I² → S²`, `(s, t) ↦ q(s, t)`, of TauCeti. -/
def squareToSphere : C(I × I, Sphere 2) where
  toFun p := cubeToSphere 2 ![p.1, p.2]
  continuous_toFun := (cubeToSphere 2).continuous.comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

/-- The collapse sends the boundary of the square to the base point. -/
theorem squareToSphere_eq_pt {s t : I} (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    squareToSphere (s, t) = Sphere.pt 2 := by
  refine cubeToSphere_eq_sphereNorthPole_iff.2 ?_
  rcases h with h | h | h | h
  · exact ⟨0, Or.inl h⟩
  · exact ⟨0, Or.inr h⟩
  · exact ⟨1, Or.inl h⟩
  · exact ⟨1, Or.inr h⟩

attribute [irreducible] squareToSphere

/-- The double loop `(s, t) ↦ b(q(s, t), u)` of a unitary matrix `u`, as a loop in `t`. -/
def bottLoop (u : Matrix.unitaryGroup ι ℂ) (s : I) :
    Path (1 : Matrix.unitaryGroup (Fin 2 × ι) ℂ) 1 where
  toFun t := bott (squareToSphere (s, t)) u
  continuous_toFun := by
    have h : Continuous fun t : I ↦ (squareToSphere (s, t), u) := by fun_prop
    exact continuous_bott.comp h
  source' := by rw [squareToSphere_eq_pt (by simp), bott_pt]
  target' := by rw [squareToSphere_eq_pt (by simp), bott_pt]

/-- The loop of the Bott map is constant at the ends of the interval. -/
theorem bottLoop_eq_refl (u : Matrix.unitaryGroup ι ℂ) {s : I} (h : s = 0 ∨ s = 1) :
    bottLoop u s = Path.refl 1 := by
  refine Path.ext (funext fun t ↦ ?_)
  change bott (squareToSphere (s, t)) u = 1
  rw [squareToSphere_eq_pt (by tauto), bott_pt]

/-- The loop of the Bott map is constant for the identity matrix. -/
theorem bottLoop_one (s : I) : bottLoop (1 : Matrix.unitaryGroup ι ℂ) s = Path.refl 1 :=
  Path.ext (funext fun t ↦ bott_one (squareToSphere (s, t)))

variable (ι) in
/-- The structure map of the periodic spectrum: a loop `ω` goes at the time `s` to the block matrix
of `ω(s)` and `1`, and a unitary matrix `u` to the double loop of the Bott map. -/
def periodicStep :
    C((unitaryAndLoops ι).carrier × I, (unitaryAndLoops (Fin 2 × ι)).carrier) where
  toFun p := (tensorLine (Sphere.pt 2) (p.1.2 p.2), bottLoop p.1.1 p.2)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · have h : Continuous fun p : (unitaryAndLoops ι).carrier × I ↦
          (Sphere.pt 2, p.1.2 p.2) := by fun_prop
      exact continuous_tensorLine.comp h
    · refine Path.continuous_uncurry_iff.1 ?_
      have h : Continuous fun p : ((unitaryAndLoops ι).carrier × I) × I ↦
          (squareToSphere (p.1.2, p.2), p.1.1.1) := by fun_prop
      exact continuous_bott.comp h

/-- The structure map collapses the ends of the cylinder. -/
theorem periodicStep_ends (x : (unitaryAndLoops ι).carrier) {s : I} (h : s = 0 ∨ s = 1) :
    periodicStep ι (x, s) = (unitaryAndLoops (Fin 2 × ι)).basepoint := by
  refine Prod.ext ?_ (bottLoop_eq_refl x.1 h)
  have : x.2 s = 1 := by
    rcases h with rfl | rfl
    · exact x.2.source
    · exact x.2.target
  exact (congrArg (tensorLine (Sphere.pt 2)) this).trans (map_one _)

/-- The structure map collapses the segment over the base point. -/
theorem periodicStep_basepoint (s : I) :
    periodicStep ι ((unitaryAndLoops ι).basepoint, s) =
      (unitaryAndLoops (Fin 2 × ι)).basepoint :=
  Prod.ext (map_one (tensorLine (Sphere.pt 2))) (bottLoop_one s)

/-- An index set with `2ⁿ` elements: `n`-fold products of `Fin 2`. -/
def Index : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 2 × Index n

/-- The index sets are finite. -/
instance instFintypeIndex : (n : ℕ) → Fintype (Index n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := instFintypeIndex n; inferInstanceAs (Fintype (Fin 2 × Index n))

/-- The index sets have decidable equality. -/
instance instDecidableEqIndex : (n : ℕ) → DecidableEq (Index n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => letI := instDecidableEqIndex n; inferInstanceAs (DecidableEq (Fin 2 × Index n))

/-- The index set has `2ⁿ` elements. -/
theorem card_index : ∀ n, Fintype.card (Index n) = 2 ^ n
  | 0 => rfl
  | n + 1 => (Fintype.card_prod (Fin 2) (Index n)).trans (by
      rw [card_index n, Fintype.card_fin, pow_succ, mul_comm])

/-- *The periodic K-theory spectrum* `KU ∨ ΣKU`, with the spaces `U(2ⁿ) × ΩU(2ⁿ)`. -/
def periodicK : ClassicalSpectrum :=
  ClassicalSpectrum.ofCylinder (fun n ↦ unitaryAndLoops (Index n))
    (fun n ↦ periodicStep (Index n)) (fun _ x ↦ periodicStep_ends x (Or.inl rfl))
    (fun _ x ↦ periodicStep_ends x (Or.inr rfl)) (fun _ s ↦ periodicStep_basepoint s)

/-! ### Coefficients modulo `p` -/

/-- The closed unit disk of `ℂ`. -/
abbrev Disk : Type := Metric.closedBall (0 : ℂ) 1

/-- The point `1` of the disk. -/
def Disk.one : Disk := ⟨1, by simp⟩

/-- The rotation of the disk by the angle `2π/p`. -/
def Disk.rotate (p : ℕ) (z : Disk) : Disk :=
  ⟨Complex.exp (2 * Real.pi * Complex.I / p) * z.val, by
    have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.1 z.property
    have h : ‖Complex.exp (2 * Real.pi * Complex.I / p)‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I / p : ℂ) = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [mem_closedBall_zero_iff, norm_mul, h, one_mul]
    exact hz⟩

/-- *The based maps from the Moore space* `S¹ ∪ₚ D²` to `X`, with the compact-open topology: the
maps `f` of the disk with `f(1) = *` and `f(ζz) = f(z)` for `|z| = 1`, where
`ζ = exp(2πi/p)`. -/
abbrev mooreMaps (p : ℕ) (X : BasedTopologicalSpace.{0}) : BasedTopologicalSpace.{0} :=
  ⟨{f : C(Disk, X.carrier) // f Disk.one = X.basepoint ∧
      ∀ z : Disk, ‖z.val‖ = 1 → f (Disk.rotate p z) = f z},
    ⟨ContinuousMap.const _ X.basepoint, rfl, fun _ _ ↦ rfl⟩⟩

/-- The structure map of the spectrum of maps from the Moore space: that of `E` in every point. -/
def mooreStructure (p : ℕ) (E : ClassicalSpectrum) (i : ℕ) :
    C((mooreMaps p (E.obj i)).carrier × I, (mooreMaps p (E.obj (i + 1))).carrier) where
  toFun q := ⟨⟨fun z ↦ (E.σ i).toContinuousMap (ReducedSuspension.mk (q.1.val z, q.2)),
      by fun_prop⟩,
    (congrArg (fun x ↦ (E.σ i).toContinuousMap (ReducedSuspension.mk (x, q.2)))
      q.1.property.1).trans
      ((congrArg _ (ReducedSuspension.mk_basepoint _)).trans (E.σ i).map_basepoint),
    fun z hz ↦ congrArg (fun x ↦ (E.σ i).toContinuousMap (ReducedSuspension.mk (x, q.2)))
      (q.1.property.2 z hz)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine (E.σ i).toContinuousMap.continuous.comp (ReducedSuspension.mk.continuous.comp ?_)
    exact Continuous.prodMk (ContinuousEval.continuous_eval.comp
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)

/-- *The spectrum of based maps from the Moore space* `S¹ ∪ₚ D²` to `E`: up to a shift, `E` with
coefficients modulo `p`. -/
def mooreCotensor (p : ℕ) (E : ClassicalSpectrum) : ClassicalSpectrum :=
  ClassicalSpectrum.ofCylinder (fun i ↦ mooreMaps p (E.obj i)) (mooreStructure p E)
    (fun i _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦
      (congrArg (E.σ i).toContinuousMap (ReducedSuspension.mk_zero _)).trans (E.σ i).map_basepoint))
    (fun i _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦
      (congrArg (E.σ i).toContinuousMap (ReducedSuspension.mk_one _)).trans (E.σ i).map_basepoint))
    (fun i _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦
      (congrArg (E.σ i).toContinuousMap (ReducedSuspension.mk_basepoint _)).trans
        (E.σ i).map_basepoint))

/-- *Periodic K-theory modulo `p`*, `KU/p ∨ ΣKU/p` up to a shift, in the stable homotopy
category. -/
def modPK (p : ℕ) : ClassicalSpectrum.SH :=
  ClassicalSpectrum.toSH.obj (mooreCotensor p periodicK)

/-- *The `KU/p`-acyclic objects* of the stable homotopy category: those with only one map to
`KU/p ∨ ΣKU/p`, that is, without cohomology in `KU/p`. -/
def IsAcyclic (p : ℕ) : ObjectProperty ClassicalSpectrum.SH := fun Z ↦ Subsingleton (Z ⟶ modPK p)

end KOne

/-! ### The local sphere -/

/-- *A `K(1)`-localization of the sphere spectrum at the prime `p`*: a map from the sphere spectrum
to an object that receives at most one map from every `KU/p`-acyclic object, universal among these
maps (`ObjectProperty.Reflection`). -/
abbrev KOneLocalSphere (p : ℕ) : Type 1 :=
  (KOne.IsAcyclic p).complete.Reflection
    (ClassicalSpectrum.toSH.obj ClassicalSpectrum.sphere)

namespace KOneLocalSphere

variable {p : ℕ}

/-- *The homotopy group `πₖ(L_{K(1)}𝕊)`.* -/
abbrev Pi (L : KOneLocalSphere p) (k : ℤ) : Type := ClassicalSpectrum.SH.Pi L.obj k

/-- *The homomorphism `π^s_k → πₖ(L_{K(1)}𝕊)`* induced by the localization map. -/
def unit (L : KOneLocalSphere p) (k : ℤ) : StableStem k →+ L.Pi k :=
  ((ClassicalSpectrum.SH.piMap L.map k).comp
    (ClassicalSpectrum.piToSH ClassicalSpectrum.sphere k).toAddMonoidHom).comp
      (ClassicalSpectrum.stemToSphere k)

/-- *The homotopy groups do not depend on the localization.* -/
def piEquiv (L L' : KOneLocalSphere p) (k : ℤ) : L.Pi k ≃+ L'.Pi k :=
  ((ClassicalSpectrum.homotopyData.stablePiLocalized k 0).mapIso (L.iso L')
    ).addCommGroupIsoToAddEquiv

/-- *The map from the stable stems does not depend on the localization.* -/
theorem piEquiv_unit (L L' : KOneLocalSphere p) (k : ℤ) (a : StableStem k) :
    piEquiv L L' k (L.unit k a) = L'.unit k a := by
  have h := congrArg (ClassicalSpectrum.homotopyData.stablePiLocalized k 0).map (L.map_iso_hom L')
  rw [Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h (ClassicalSpectrum.piToSH ClassicalSpectrum.sphere k
    (ClassicalSpectrum.stemToSphere k a))

end KOneLocalSphere

end AtlasOfSpheres
