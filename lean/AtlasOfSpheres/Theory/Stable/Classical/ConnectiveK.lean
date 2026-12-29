import AtlasOfSpheres.Theory.Stable.Classical.ClassicalSpectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The connective K-theory spectra `ko` and `ku`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `𝕜` be `ℝ` or `ℂ` and `X` a compact Hausdorff space. A homomorphism of real star algebras
`φ : C(X, ℝ) → M_N(𝕜)` is the same as a decomposition of `𝕜ᴺ` into pairwise orthogonal subspaces
labelled by finitely many points of `X`: the common eigenspaces of the commuting self-adjoint
matrices `φ(f)`. We write `LabelledSplittings 𝕜 N X` for the space of these homomorphisms, with the
topology of pointwise convergence. If a label moves to the base point of `X`, its subspace is
forgotten in the colimit over `N`, whose maps add a line labelled by the base point. The colimit is
the space that Segal's special `Γ`-space of finite-dimensional inner product spaces gives for `X`,
and for `X = Sⁿ`, `n ≥ 1`, it is the `n`-th space of the connective spectrum `ko` or `ku`.

`connectiveK 𝕜` has in level `n` the splittings of `𝕜ⁿ` labelled by `Sⁿ`. Its structure map moves
the labels along TauCeti's suspension map `Sⁿ × I → Sⁿ⁺¹` and adds one line at the base point. So
the colimit over `N` and that over the levels are taken at once, which does not change the homotopy
groups.

## Main definitions

* `LabelledSplittings 𝕜 N X`: the space of star homomorphisms `C(X, ℝ) → M_N(𝕜)`.
* `LabelledSplittings.diag d`: the splitting into the coordinate lines with the labels `d i`.
* `LabelledSplittings.push`: moving the labels along a map; `LabelledSplittings.addLine`: adding a
  line with a given label; `LabelledSplittings.complexify`: `V ↦ V ⊗ ℂ`.
* `connectiveK 𝕜`, `ko`, `ku`: the connective K-theory spectra.
* `connectiveKUnit 𝕜 : 𝕊 ⟶ connectiveK 𝕜`: a point `x` goes to the splitting with one line
  labelled by `x`, the others by the base point.
* `complexification : ko ⟶ ku`.
* `unitK 𝕜 k`, `unitKo k`, `unitKu k`: the homomorphisms from the stable stems.

## Main results

* `LabelledSplittings.norm_apply_le`: `|φ(f)ᵢⱼ| ≤ ‖f‖`, and so `LabelledSplittings.continuous_eval`:
  `φ(f)` is continuous in `φ` and `f` together.
* `LabelledSplittings.diag_injective`: the labels of the coordinate lines are determined by the
  splitting; so the unit map is one-to-one on every space (`connectiveKUnit_injective`).
* `connectiveKUnit_comp_complexification`: complexification keeps the unit.

## What is not proved

That this spectrum has the homotopy groups of K-theory: these are the statements of the atlas. That
it is the spectrum `ko` or `ku` of the literature is Segal's theorem on special `Γ`-spaces with the
model of the `Γ`-space by configurations.

## References

* G. Segal, _K-homology theory and algebraic K-theory_, in: K-Theory and Operator Algebras,
  LNM 575 (1977): the space of finite configurations labelled by orthogonal subspaces. Not read for
  this file, so without a locator.
-/

open CategoryTheory TauCeti
open scoped Topology

noncomputable section

namespace AtlasOfSpheres

/-- The unit interval. -/
local notation "I" => unitInterval

/-- *The splittings of `𝕜ᴺ` labelled by points of `X`*: the homomorphisms of real star algebras
from the real continuous functions on `X` to the `N × N`-matrices over `𝕜`. -/
def LabelledSplittings (𝕜 : Type) [RCLike 𝕜] (N : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  C(X, ℝ) →⋆ₐ[ℝ] Matrix (Fin N) (Fin N) 𝕜

namespace LabelledSplittings

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The matrix `φ(f)` of a splitting `φ` and a function `f`. -/
instance : FunLike (LabelledSplittings 𝕜 N X) C(X, ℝ) (Matrix (Fin N) (Fin N) 𝕜) :=
  inferInstanceAs (FunLike (C(X, ℝ) →⋆ₐ[ℝ] Matrix (Fin N) (Fin N) 𝕜) _ _)

/-- A splitting is a homomorphism of algebras. -/
instance : AlgHomClass (LabelledSplittings 𝕜 N X) ℝ C(X, ℝ) (Matrix (Fin N) (Fin N) 𝕜) :=
  inferInstanceAs (AlgHomClass (C(X, ℝ) →⋆ₐ[ℝ] Matrix (Fin N) (Fin N) 𝕜) ℝ _ _)

/-- A splitting is a star homomorphism. -/
instance : StarHomClass (LabelledSplittings 𝕜 N X) C(X, ℝ) (Matrix (Fin N) (Fin N) 𝕜) :=
  inferInstanceAs (StarHomClass (C(X, ℝ) →⋆ₐ[ℝ] Matrix (Fin N) (Fin N) 𝕜) _ _)

/-- Two splittings are equal if their matrices are. -/
@[ext]
theorem ext {φ ψ : LabelledSplittings 𝕜 N X} (h : ∀ f, φ f = ψ f) : φ = ψ := DFunLike.ext _ _ h

/-- *The topology of pointwise convergence*: the coarsest for which `φ ↦ φ(f)` is continuous for
every function `f`. -/
instance : TopologicalSpace (LabelledSplittings 𝕜 N X) :=
  TopologicalSpace.induced (fun φ f ↦ φ f) inferInstance

/-- The matrix `φ(f)` is continuous in `φ`. -/
theorem continuous_apply (f : C(X, ℝ)) : Continuous fun φ : LabelledSplittings 𝕜 N X ↦ φ f :=
  (_root_.continuous_apply f).comp continuous_induced_dom

/-- A map to the splittings is continuous if all matrices `φ(f)` are. -/
theorem continuous_of_apply {Z : Type*} [TopologicalSpace Z] {g : Z → LabelledSplittings 𝕜 N X}
    (h : ∀ f, Continuous fun z ↦ g z f) : Continuous g :=
  continuous_induced_rng.2 (continuous_pi h)

/-! ### The norm bound -/

/-- *The entries of `φ(f)` are at most `‖f‖`*: `‖f‖² - f²` is the square of a function `h`, so
`φ(f)* φ(f) + φ(h)* φ(h) = ‖f‖²`, and the diagonal entries of both summands are sums of squares. -/
theorem norm_apply_le [CompactSpace X] (φ : LabelledSplittings 𝕜 N X) (f : C(X, ℝ))
    (i j : Fin N) : ‖φ f i j‖ ≤ ‖f‖ := by
  let h : C(X, ℝ) := ⟨fun x ↦ √(‖f‖ ^ 2 - f x ^ 2), by fun_prop⟩
  have hfh : star f * f + star h * h = algebraMap ℝ C(X, ℝ) (‖f‖ ^ 2) := by
    ext x
    have hx : 0 ≤ ‖f‖ ^ 2 - f x ^ 2 :=
      sub_nonneg.2 (sq_le_sq' (neg_le_of_abs_le (f.norm_coe_le_norm x))
        (le_of_abs_le (f.norm_coe_le_norm x)))
    change f x * f x + √(‖f‖ ^ 2 - f x ^ 2) * √(‖f‖ ^ 2 - f x ^ 2) = ‖f‖ ^ 2
    rw [Real.mul_self_sqrt hx]
    ring
  have hφ : star (φ f) * φ f + star (φ h) * φ h = algebraMap ℝ _ (‖f‖ ^ 2) := by
    rw [← map_star, ← map_star, ← map_mul, ← map_mul, ← map_add, hfh, AlgHomClass.commutes]
  have diag (A : Matrix (Fin N) (Fin N) 𝕜) :
      (star A * A) j j = ((∑ l, ‖A l j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  have hj := congrFun (congrFun hφ j) j
  rw [Matrix.add_apply, diag, diag, Matrix.algebraMap_matrix_apply, ite_eq_left rfl,
    ← RCLike.ofReal_add, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_inj] at hj
  have h1 : ‖φ f i j‖ ^ 2 ≤ ∑ l, ‖φ f l j‖ ^ 2 :=
    Finset.single_le_sum (f := fun l ↦ ‖φ f l j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ l, ‖φ h l j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact le_of_sq_le_sq (by linarith) (norm_nonneg f)

/-- *The matrix `φ(f)` is continuous in `φ` and `f` together.* -/
theorem continuous_eval [CompactSpace X] :
    Continuous fun p : LabelledSplittings 𝕜 N X × C(X, ℝ) ↦ p.1 p.2 := by
  refine continuous_matrix fun i j ↦ continuous_iff_continuousAt.2 fun ⟨φ₀, f₀⟩ ↦ ?_
  have h1 : Filter.Tendsto (fun p : LabelledSplittings 𝕜 N X × C(X, ℝ) ↦ p.1 (p.2 - f₀) i j)
      (𝓝 (φ₀, f₀)) (𝓝 0) := by
    refine squeeze_zero_norm (fun p ↦ norm_apply_le p.1 (p.2 - f₀) i j) ?_
    have : Continuous fun p : LabelledSplittings 𝕜 N X × C(X, ℝ) ↦ ‖p.2 - f₀‖ := by fun_prop
    simpa using this.tendsto (φ₀, f₀)
  have h2 : Filter.Tendsto (fun p : LabelledSplittings 𝕜 N X × C(X, ℝ) ↦ p.1 f₀ i j)
      (𝓝 (φ₀, f₀)) (𝓝 (φ₀ f₀ i j)) :=
    (((continuous_apply f₀).matrix_elem i j).comp continuous_fst).tendsto (φ₀, f₀)
  refine ((h1.add h2).congr fun p ↦ ?_).trans (by rw [zero_add])
  rw [← Matrix.add_apply, ← map_add, sub_add_cancel]

/-! ### Operations on splittings -/

variable (𝕜) in
/-- *The splitting into the coordinate lines*, the `i`-th labelled by `d i`: `f` goes to the
diagonal matrix of the values `f (d i)`. -/
def diag (d : Fin N → X) : LabelledSplittings 𝕜 N X :=
  { toFun := fun f : C(X, ℝ) ↦ Matrix.diagonal fun i ↦ ((f (d i) : ℝ) : 𝕜)
    map_one' := by simp
    map_mul' := fun f g ↦ by simp
    map_zero' := by simp
    map_add' := fun f g ↦ by simp
    commutes' := fun r ↦ by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
    map_star' := fun f ↦ by
      simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Pi.star_def] :
    C(X, ℝ) →⋆ₐ[ℝ] Matrix (Fin N) (Fin N) 𝕜 }

/-- The matrix of a splitting into coordinate lines. -/
@[simp]
theorem diag_apply (d : Fin N → X) (f : C(X, ℝ)) :
    diag 𝕜 d f = Matrix.diagonal fun i ↦ ((f (d i) : ℝ) : 𝕜) := rfl

/-- The splitting into coordinate lines depends continuously on the labels. -/
theorem continuous_diag : Continuous (diag 𝕜 : (Fin N → X) → LabelledSplittings 𝕜 N X) :=
  continuous_of_apply fun f ↦ Continuous.matrix_diagonal (by fun_prop)

/-- *The labels of the coordinate lines are determined by the splitting*, for a compact Hausdorff
space: continuous functions separate its points. -/
theorem diag_injective [CompactSpace X] [T2Space X] :
    Function.Injective (diag 𝕜 : (Fin N → X) → LabelledSplittings 𝕜 N X) := fun d d' h ↦ by
  funext i
  by_contra hne
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := d i))
    (isClosed_singleton (x := d' i)) (Set.disjoint_singleton.2 hne)
  have := congrFun (congrFun (DFunLike.congr_fun h f) i) i
  simp [h0 rfl, h1 rfl] at this

/-- *Moving the labels along a map* `g : X → Y`: `f` goes to `φ(f ∘ g)`. -/
def push (g : C(X, Y)) (φ : LabelledSplittings 𝕜 N X) : LabelledSplittings 𝕜 N Y :=
  StarAlgHom.comp φ (g.compStarAlgHom' ℝ ℝ)

/-- The matrices of a splitting with moved labels. -/
@[simp]
theorem push_apply (g : C(X, Y)) (φ : LabelledSplittings 𝕜 N X) (f : C(Y, ℝ)) :
    push g φ f = φ (f.comp g) := rfl

/-- Moving the labels of coordinate lines. -/
theorem push_diag (g : C(X, Y)) (d : Fin N → X) : push g (diag 𝕜 d) = diag 𝕜 (g ∘ d) := rfl

/-- *Adding a line* with the label `x` to a splitting. -/
def addLine (x : X) (φ : LabelledSplittings 𝕜 N X) : LabelledSplittings 𝕜 (N + 1) X :=
  { toFun := fun f : C(X, ℝ) ↦
      (Matrix.fromBlocks (φ f) 0 0 (diag 𝕜 (fun _ : Fin 1 ↦ x) f)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
    map_one' := by
      rw [map_one, map_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    map_mul' := fun f g ↦ by
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, map_mul, map_mul]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    map_zero' := by
      rw [map_zero, map_zero, Matrix.fromBlocks_zero, Matrix.submatrix_zero]
      rfl
    map_add' := fun f g ↦ by
      rw [map_add, map_add]
      refine Eq.trans ?_ (congrArg (fun A ↦ Matrix.submatrix A finSumFinEquiv.symm
        finSumFinEquiv.symm) (Matrix.fromBlocks_add (φ f) 0 0 (diag 𝕜 (fun _ : Fin 1 ↦ x) f)
          (φ g) 0 0 (diag 𝕜 (fun _ : Fin 1 ↦ x) g)).symm)
      rw [add_zero, add_zero]
    commutes' := fun r ↦ by
      rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← Matrix.submatrix_one_equiv finSumFinEquiv.symm, ← Matrix.fromBlocks_one]
      refine Eq.trans ?_ (congrArg (fun A ↦ Matrix.submatrix A finSumFinEquiv.symm
        finSumFinEquiv.symm) (Matrix.fromBlocks_smul r (1 : Matrix (Fin N) (Fin N) 𝕜) 0 0
          (1 : Matrix (Fin 1) (Fin 1) 𝕜)).symm)
      rw [smul_zero, smul_zero]
    map_star' := fun f ↦ by
      rw [map_star, map_star, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero] :
    C(X, ℝ) →⋆ₐ[ℝ] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 }

/-- The matrices of a splitting with an added line. -/
theorem addLine_apply (x : X) (φ : LabelledSplittings 𝕜 N X) (f : C(X, ℝ)) :
    addLine x φ f = (Matrix.fromBlocks (φ f) 0 0 (diag 𝕜 (fun _ : Fin 1 ↦ x) f)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Adding a line to the coordinate lines. -/
theorem addLine_diag (x : X) (d : Fin N → X) :
    addLine x (diag 𝕜 d) = diag 𝕜 (Fin.snoc d x : Fin (N + 1) → X) := by
  ext f : 1
  rw [addLine_apply, diag_apply, diag_apply, diag_apply, Matrix.fromBlocks_diagonal,
    Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp
  · simp

/-- Adding a line is continuous. -/
theorem continuous_addLine (x : X) :
    Continuous (addLine x : LabelledSplittings 𝕜 N X → LabelledSplittings 𝕜 (N + 1) X) :=
  continuous_of_apply fun f ↦ ((continuous_apply f).matrix_fromBlocks continuous_const
    continuous_const continuous_const).matrix_submatrix _ _

/-- *Complexification* `V ↦ V ⊗ ℂ` of a real splitting: the entries of the matrices are read as
complex numbers. -/
def complexify (φ : LabelledSplittings ℝ N X) : LabelledSplittings ℂ N X :=
  StarAlgHom.mk (Complex.ofRealAm.mapMatrix.comp (StarAlgHom.toAlgHom φ)) fun f ↦ by
    change (φ (star f)).map (fun r : ℝ ↦ (r : ℂ)) = star ((φ f).map fun r : ℝ ↦ (r : ℂ))
    rw [map_star]
    ext i j
    simp [Matrix.star_eq_conjTranspose]

/-- The matrices of a complexified splitting. -/
@[simp]
theorem complexify_apply (φ : LabelledSplittings ℝ N X) (f : C(X, ℝ)) :
    complexify φ f = (φ f).map fun r : ℝ ↦ (r : ℂ) := rfl

/-- Complexification of the coordinate lines. -/
theorem complexify_diag (d : Fin N → X) : complexify (diag ℝ d) = diag ℂ d := by
  ext f i j
  by_cases h : i = j <;> simp [h]

/-- Complexification is continuous. -/
theorem continuous_complexify :
    Continuous (complexify : LabelledSplittings ℝ N X → LabelledSplittings ℂ N X) :=
  continuous_of_apply fun f ↦ (continuous_apply f).matrix_map Complex.continuous_ofReal

/-- Complexification commutes with adding a line and moving the labels. -/
theorem complexify_addLine_push (y : Y) (g : C(X, Y)) (φ : LabelledSplittings ℝ N X) :
    complexify (addLine y (push g φ)) = addLine y (push g (complexify φ)) := by
  ext f : 1
  rw [complexify_apply, addLine_apply, addLine_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    ← complexify_apply, ← complexify_apply, complexify_diag]
  simp only [Matrix.map_zero _ Complex.ofReal_zero]
  rfl

end LabelledSplittings

/-! ### The spectra -/

open LabelledSplittings

variable (𝕜 : Type) [RCLike 𝕜]

/-- The based space of the splittings of `𝕜ⁿ` labelled by `Sⁿ`, for `n = i + 1`. The base point is
the splitting with all labels at the base point of `Sⁿ`. -/
abbrev connectiveKSpace (i : ℕ) : BasedTopologicalSpace.{0} :=
  ⟨LabelledSplittings 𝕜 (i + 1) (Sphere (i + 1)), diag 𝕜 fun _ ↦ Sphere.pt (i + 1)⟩

/-- The map `x ↦ σ(x, t)` from `Sⁿ` to `Sⁿ⁺¹`, for a fixed time `t` of TauCeti's suspension map. -/
def suspensionAt (n : ℕ) [NeZero n] : C(I, C(Sphere n, Sphere (n + 1))) :=
  ((sphereSuspensionMap n).comp ContinuousMap.prodSwap).curry

/-- The values of `suspensionAt`. -/
@[simp]
theorem suspensionAt_apply (n : ℕ) [NeZero n] (t : I) (x : Sphere n) :
    suspensionAt n t x = sphereSuspensionMap n (x, t) := rfl

/-- *The structure map of connective K-theory*: the labels move along the suspension map, and a line
with the base point as label is added. -/
def connectiveKStructure (i : ℕ) :
    C((connectiveKSpace 𝕜 i).carrier × I, (connectiveKSpace 𝕜 (i + 1)).carrier) where
  toFun p := addLine (Sphere.pt (i + 2)) (push (suspensionAt (i + 1) p.2) p.1)
  continuous_toFun := (continuous_addLine _).comp <| continuous_of_apply fun f ↦
    LabelledSplittings.continuous_eval.comp (continuous_fst.prodMk
      ((ContinuousMap.continuous_postcomp f).comp
        ((suspensionAt (i + 1)).continuous.comp continuous_snd)))

/-- A splitting with all labels moved to the base point is the base point. -/
theorem addLine_push_const {N n m : ℕ} (g : C(Sphere n, Sphere m)) (h : ∀ x, g x = Sphere.pt m)
    (φ : LabelledSplittings 𝕜 N (Sphere n)) :
    addLine (Sphere.pt m) (push g φ) = diag 𝕜 fun _ ↦ Sphere.pt m := by
  have hp : push g φ = diag 𝕜 fun _ ↦ Sphere.pt m := by
    ext f : 1
    have hf : f.comp g = algebraMap ℝ C(Sphere n, ℝ) (f (Sphere.pt m)) :=
      ContinuousMap.ext fun x ↦ congrArg f (h x)
    rw [push_apply, hf, AlgHomClass.commutes, diag_apply]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [hp, addLine_diag]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

/-- *The connective K-theory spectrum over `𝕜`*, `ko` for `𝕜 = ℝ` and `ku` for `𝕜 = ℂ`: in level
`n ≥ 1` the splittings of `𝕜ⁿ` into orthogonal subspaces labelled by points of `Sⁿ`. -/
def connectiveK : ClassicalSpectrum :=
  ClassicalSpectrum.ofCylinder (connectiveKSpace 𝕜) (connectiveKStructure 𝕜)
    (fun i φ ↦ addLine_push_const 𝕜 _ (sphereSuspensionMap_zero (n := i + 1)) φ)
    (fun i φ ↦ addLine_push_const 𝕜 _ (sphereSuspensionMap_one (n := i + 1)) φ)
    (fun i t ↦ by
      change addLine (Sphere.pt (i + 2)) (push (suspensionAt (i + 1) t) (diag 𝕜 _)) = _
      rw [push_diag, addLine_diag]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp
      · simp [sphereSuspensionMap_sphereNorthPole])

/-- *Real connective K-theory `ko`.* -/
abbrev ko : ClassicalSpectrum := connectiveK ℝ

/-- *Complex connective K-theory `ku`.* -/
abbrev ku : ClassicalSpectrum := connectiveK ℂ

/-- The labels of the unit map: `x` for the first line, the base point for the others. -/
def unitLabels (i : ℕ) (x : Sphere (i + 1)) : Fin (i + 1) → Sphere (i + 1) :=
  Fin.cons x fun _ ↦ Sphere.pt (i + 1)

/-- The unit map in one level, as a based map. -/
def connectiveKUnitMap (i : ℕ) : ClassicalSpectrum.sphereSpace i ⟶ connectiveKSpace 𝕜 i :=
  BasedTopologicalSpace.Hom.mk
    ⟨fun x ↦ diag 𝕜 (unitLabels i x), continuous_diag.comp <| continuous_pi fun j ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact continuous_id
      · exact continuous_const⟩
    (congrArg (diag 𝕜) (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))

/-- *The unit map `𝕊 ⟶ ko` or `𝕊 ⟶ ku`*: a point `x` of `Sⁿ` goes to the splitting of `𝕜ⁿ` whose
first line has the label `x` and whose other lines have the base point as label. -/
def connectiveKUnit : ClassicalSpectrum.sphere ⟶ connectiveK 𝕜 :=
  ClassicalSpectrum.ofCylinderHom (connectiveKUnitMap 𝕜) fun i x t ↦ by
    change diag 𝕜 (unitLabels (i + 1) _) =
      addLine (Sphere.pt (i + 2)) (push (suspensionAt (i + 1) t) (diag 𝕜 (unitLabels i x)))
    rw [push_diag, addLine_diag]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      refine Fin.cases rfl (fun j ↦ ?_) j
      exact (sphereSuspensionMap_sphereNorthPole (n := i + 1) t).symm

/-- The unit map is one-to-one on every space of the sphere spectrum. -/
theorem connectiveKUnit_injective (i : ℕ) :
    Function.Injective ((connectiveKUnit 𝕜).app i).toContinuousMap := fun x y h ↦
  congrFun (diag_injective (𝕜 := 𝕜) (a₁ := unitLabels i x) (a₂ := unitLabels i y) h) 0

/-- *Complexification* `c : ko ⟶ ku`, induced by `V ↦ V ⊗ ℂ`. -/
def complexification : ko ⟶ ku :=
  ClassicalSpectrum.ofCylinderHom
    (fun _ ↦ BasedTopologicalSpace.Hom.mk ⟨complexify, continuous_complexify⟩ (complexify_diag _))
    fun _ φ t ↦ complexify_addLine_push _ (suspensionAt _ t) φ

/-- Complexification keeps the unit. -/
theorem connectiveKUnit_comp_complexification :
    connectiveKUnit ℝ ≫ complexification = connectiveKUnit ℂ :=
  SequentialSpectrum.hom_ext fun _ ↦ BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦
    complexify_diag (unitLabels _ x)

/-- *The unit homomorphism* `π^s_k → πₖ(ko)` or `π^s_k → πₖ(ku)`. -/
def unitK (k : ℤ) : StableStem k →+ (connectiveK 𝕜).Pi k :=
  (ClassicalSpectrum.piMap (connectiveKUnit 𝕜) k).comp (ClassicalSpectrum.stemToSphere k)

/-- The unit homomorphism `π^s_k → πₖ(ko)`. -/
abbrev unitKo (k : ℤ) : StableStem k →+ ko.Pi k := unitK ℝ k

/-- The unit homomorphism `π^s_k → πₖ(ku)`. -/
abbrev unitKu (k : ℤ) : StableStem k →+ ku.Pi k := unitK ℂ k

/-- The homomorphism `πₖ(ko) → πₖ(ku)` of complexification. -/
abbrev complexificationPi (k : ℤ) : ko.Pi k →+ ku.Pi k :=
  ClassicalSpectrum.piMap complexification k

end AtlasOfSpheres
