import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.AlbertAlgebra.Compact.Determinant
import TauCeti.Algebra.Algebra.AutomorphismGroup
import TauCeti.Analysis.AlbertAlgebra.Compact

/-!
# The exceptional groups `G₂`, `F₄` and `E₆`

The compact exceptional groups of the atlas `exceptional` (SPEC §13.37), as groups of automorphisms:

* `G2` is the group of automorphisms of the real division octonions `𝕆` (the Cayley–Dickson double of
  Hamilton's quaternions, `TauCeti.DivisionOctonionReal`);
* `F4` is the group of automorphisms of the compact Albert algebra `H₃(𝕆)`, the Jordan algebra of
  Hermitian `3 × 3` matrices over `𝕆` (`TauCeti.CompactAlbertAlgebra ℝ`).

* `E6` is the group of `ℂ`-linear automorphisms of the complex Albert algebra `H₃(𝕆) ⊗ ℂ`
  (`TauCeti.CompactAlbertAlgebra ℂ`) that preserve the determinant, a cubic form, and the positive definite
  Hermitian form `⟨X, Y⟩ = T(τX ∘ Y)`, with `τ` the complex conjugation of the coefficients (`albertConj`)
  and `T` the trace.

`G2` and `F4` are subgroups of the linear automorphisms of a finite-dimensional real vector space `E`, and
carry the topology of the units of the normed algebra `E →L[ℝ] E` (`linearEquivToUnits`). `E6` carries the
topology of the units of the endomorphisms of a finite-dimensional complex vector space with their module
topology (`linearAutModuleTopology`; no norm is chosen). In finite dimension both are the topology of
pointwise convergence. All three are Hausdorff topological groups.

That these groups are the compact, connected, simply connected Lie groups of type `G₂`, `F₄` and `E₆` is
classical (É. Cartan for `G₂`, Chevalley–Schafer for `F₄`; for `E₆` in this form Yokota, §3.1, Definition,
and Theorems 3.1.1 and 3.9.2) and is not proved here; nothing below uses it. What is checked about `E6`: the Hermitian form
is the sum of the squares of the absolute values of the coefficients, the off-diagonal ones twice
(`albertHermitian_self`); the cube roots of unity are in the group (`smul_mem_e6Subgroup`; classically
they are its centre `ℤ/3`, the centre of the simply connected form); and `-1` is not
(`neg_notMem_e6Subgroup`).
The groups `E₇`, `E₈` have no definition here.

## Main definitions

* `linearEquivToUnits`: a linear automorphism of a finite-dimensional real normed space, as a unit of its
  continuous linear maps.
* `linearAutModuleTopology`: the topology of a group of linear automorphisms of a finite-dimensional
  vector space over a topological field.
* `albertConj`, `albertHermitian`: the complex conjugation and the Hermitian form of `H₃(𝕆) ⊗ ℂ`.
* `G2`, `F4`, `E6`, with their group structure and topology, and `G2Pi i`, `F4Pi i`, `E6Pi i`, their
  homotopy groups at the identity.

## References

* I. Yokota, *Exceptional Lie groups*, arXiv:0902.0431v1: §2.1 (the determinant
  `det X = ξ₁ξ₂ξ₃ + 2 Re(x₁x₂x₃) − Σ ξᵢ xᵢ x̄ᵢ` and `(X, Y) = tr(X ∘ Y)`), §2.13 (the Hermitian form
  `⟨X, Y⟩ = (τX, Y)`), §3.1, Definition (`E₆`), Theorem 3.1.1 (compact), Theorem 3.9.1 (the centre) and
  Theorem 3.9.2 (simply connected of type `E₆`).
-/

namespace AtlasOfSpheres

open TauCeti

section Units

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear automorphism of a finite-dimensional real normed space, as a unit of the normed algebra of
its continuous linear maps. -/
noncomputable def linearEquivToUnits : (E ≃ₗ[ℝ] E) →* (E →L[ℝ] E)ˣ where
  toFun g := ContinuousLinearEquiv.toUnit g.toContinuousLinearEquiv
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

@[simp]
theorem linearEquivToUnits_apply (g : E ≃ₗ[ℝ] E) (x : E) :
    (linearEquivToUnits g : E →L[ℝ] E) x = g x :=
  rfl

theorem linearEquivToUnits_injective :
    Function.Injective (linearEquivToUnits : (E ≃ₗ[ℝ] E) →* (E →L[ℝ] E)ˣ) := fun g h hgh =>
  LinearEquiv.ext fun x => by
    simpa using congrArg (fun u : (E →L[ℝ] E)ˣ => (u : E →L[ℝ] E) x) hgh

variable (H : Subgroup (E ≃ₗ[ℝ] E))

/-- The topology of a group of linear automorphisms of a finite-dimensional real normed space: the one
induced from the units of the continuous linear maps. -/
@[reducible]
noncomputable def linearAutTopology : TopologicalSpace H :=
  .induced (linearEquivToUnits.comp H.subtype) inferInstance

theorem isTopologicalGroup_linearAut : @IsTopologicalGroup H (linearAutTopology H) _ :=
  letI := linearAutTopology H
  isTopologicalGroup_induced (linearEquivToUnits.comp H.subtype)

theorem t2Space_linearAut : @T2Space H (linearAutTopology H) :=
  letI := linearAutTopology H
  Topology.IsEmbedding.t2Space (f := linearEquivToUnits.comp H.subtype)
    ⟨⟨rfl⟩, linearEquivToUnits_injective.comp Subtype.val_injective⟩

end Units

section ModuleTopology

variable (𝕜 : Type*) [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

theorem continuousMul_end :
    @ContinuousMul (Module.End 𝕜 E) (moduleTopology 𝕜 (Module.End 𝕜 E)) _ :=
  letI := moduleTopology 𝕜 (Module.End 𝕜 E)
  haveI : IsModuleTopology 𝕜 (Module.End 𝕜 E) := ⟨rfl⟩
  ⟨IsModuleTopology.continuous_mul_of_finite 𝕜 (Module.End 𝕜 E)⟩

theorem t2Space_end [T2Space 𝕜] :
    @T2Space (Module.End 𝕜 E) (moduleTopology 𝕜 (Module.End 𝕜 E)) := by
  let := moduleTopology 𝕜 (Module.End 𝕜 E)
  have : IsModuleTopology 𝕜 (Module.End 𝕜 E) := ⟨rfl⟩
  let b := Module.finBasis 𝕜 (Module.End 𝕜 E)
  exact T2Space.of_injective_continuous b.equivFun.injective
    (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)

/-- A linear automorphism as a unit of the algebra of endomorphisms. -/
def linearAutToUnits : (E ≃ₗ[𝕜] E) →* (Module.End 𝕜 E)ˣ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv 𝕜 E).symm.toMonoidHom

variable (H : Subgroup (E ≃ₗ[𝕜] E))

/-- The topology of a group of linear automorphisms of a finite-dimensional vector space over a
topological field: induced from the units of the endomorphisms with their module topology. -/
@[reducible]
noncomputable def linearAutModuleTopology : TopologicalSpace H :=
  letI := moduleTopology 𝕜 (Module.End 𝕜 E)
  .induced ((linearAutToUnits 𝕜).comp H.subtype) inferInstance

theorem isTopologicalGroup_linearAutModule :
    @IsTopologicalGroup H (linearAutModuleTopology 𝕜 H) _ :=
  letI := moduleTopology 𝕜 (Module.End 𝕜 E)
  haveI := continuousMul_end 𝕜 (E := E)
  letI := linearAutModuleTopology 𝕜 H
  isTopologicalGroup_induced ((linearAutToUnits 𝕜).comp H.subtype)

theorem t2Space_linearAutModule [T2Space 𝕜] : @T2Space H (linearAutModuleTopology 𝕜 H) :=
  letI := moduleTopology 𝕜 (Module.End 𝕜 E)
  haveI := t2Space_end 𝕜 (E := E)
  letI := linearAutModuleTopology 𝕜 H
  Topology.IsEmbedding.t2Space (f := (linearAutToUnits 𝕜).comp H.subtype)
    ⟨⟨rfl⟩, ((LinearMap.GeneralLinearGroup.generalLinearEquiv 𝕜 E).symm.injective.comp
      Subtype.val_injective :)⟩

end ModuleTopology

/-- The compact group `G₂`: the automorphisms of the real division octonions. -/
def G2 : Type := automorphismGroup ℝ DivisionOctonionReal

/-- The compact group `F₄`: the automorphisms of the compact Albert algebra `H₃(𝕆)`. -/
def F4 : Type := automorphismGroup ℝ (CompactAlbertAlgebra ℝ)

noncomputable instance : Group G2 :=
  inferInstanceAs (Group (automorphismGroup ℝ DivisionOctonionReal))

noncomputable instance : TopologicalSpace G2 :=
  linearAutTopology (E := DivisionOctonionReal) (automorphismGroup ℝ DivisionOctonionReal)

instance : IsTopologicalGroup G2 :=
  isTopologicalGroup_linearAut (E := DivisionOctonionReal) (automorphismGroup ℝ DivisionOctonionReal)

instance : T2Space G2 :=
  t2Space_linearAut (E := DivisionOctonionReal) (automorphismGroup ℝ DivisionOctonionReal)

noncomputable instance : Group F4 :=
  inferInstanceAs (Group (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)))

noncomputable instance : TopologicalSpace F4 :=
  linearAutTopology (E := CompactAlbertAlgebra ℝ) (automorphismGroup ℝ (CompactAlbertAlgebra ℝ))

instance : IsTopologicalGroup F4 :=
  isTopologicalGroup_linearAut (E := CompactAlbertAlgebra ℝ) (automorphismGroup ℝ (CompactAlbertAlgebra ℝ))

instance : T2Space F4 :=
  t2Space_linearAut (E := CompactAlbertAlgebra ℝ) (automorphismGroup ℝ (CompactAlbertAlgebra ℝ))

/-- `πᵢ(G₂)` at the identity. -/
abbrev G2Pi (i : ℕ) : Type := HomotopyGroup.Pi i G2 1

/-- `πᵢ(F₄)` at the identity. -/
abbrev F4Pi (i : ℕ) : Type := HomotopyGroup.Pi i F4 1

/-! ## The group `E₆` -/

open scoped Quaternion ComplexConjugate

/-- Complex conjugation of the coefficients of a quaternion over `ℂ`. -/
def quaternionConj (q : ℍ[ℂ]) : ℍ[ℂ] := ⟨conj q.re, conj q.imI, conj q.imJ, conj q.imK⟩

/-- Complex conjugation on the complex Albert algebra `H₃(𝕆) ⊗ ℂ`: the conjugation of the
coefficients, whose fixed points are the compact real form `H₃(𝕆)`. -/
def albertConj (A : CompactAlbertAlgebra ℂ) : CompactAlbertAlgebra ℂ :=
  ⟨fun i => conj (A.diag i),
    fun i => ⟨quaternionConj (A.offDiag i).fst, quaternionConj (A.offDiag i).snd⟩⟩

/-- The positive definite Hermitian form `⟨X, Y⟩ = T(τX ∘ Y)` of the complex Albert algebra. -/
noncomputable def albertHermitian (X Y : CompactAlbertAlgebra ℂ) : ℂ :=
  CompactAlbertAlgebra.trace (albertConj X * Y)

/-- The sum of the squares of the absolute values of the eight coefficients of an octonion over `ℂ`. -/
noncomputable def octonionNormSq (x : CayleyDickson ℍ[ℂ]) : ℝ :=
  Complex.normSq x.fst.re + Complex.normSq x.fst.imI + Complex.normSq x.fst.imJ +
    Complex.normSq x.fst.imK + Complex.normSq x.snd.re + Complex.normSq x.snd.imI +
    Complex.normSq x.snd.imJ + Complex.normSq x.snd.imK

theorem albertHermitian_self (X : CompactAlbertAlgebra ℂ) :
    albertHermitian X X =
      ((∑ i, Complex.normSq (X.diag i) + 2 * ∑ i, octonionNormSq (X.offDiag i) : ℝ) : ℂ) := by
  rw [albertHermitian, CompactAlbertAlgebra.trace_mul]
  simp only [albertConj, quaternionConj, octonionNormSq, CayleyDickson.trace_apply,
    CayleyDickson.mul_fst, CayleyDickson.star_fst, CayleyDickson.star_snd, Fin.sum_univ_three]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  simp
  ring

theorem albertConj_smul (c : ℂ) (X : CompactAlbertAlgebra ℂ) :
    albertConj (c • X) = conj c • albertConj X := by
  ext <;> simp [albertConj, quaternionConj]

theorem albertHermitian_smul_left (c : ℂ) (X Y : CompactAlbertAlgebra ℂ) :
    albertHermitian (c • X) Y = conj c * albertHermitian X Y := by
  rw [albertHermitian, albertConj_smul, smul_mul_assoc, map_smul, smul_eq_mul, albertHermitian]

theorem albertHermitian_smul_right (c : ℂ) (X Y : CompactAlbertAlgebra ℂ) :
    albertHermitian X (c • Y) = c * albertHermitian X Y := by
  rw [albertHermitian, mul_smul_comm, map_smul, smul_eq_mul, albertHermitian]

/-- The compact group `E₆` as a group of linear automorphisms. -/
noncomputable def e6Subgroup : Subgroup (CompactAlbertAlgebra ℂ ≃ₗ[ℂ] CompactAlbertAlgebra ℂ) where
  carrier := {α | (∀ X, CompactAlbertAlgebra.det (α X) = CompactAlbertAlgebra.det X) ∧
    ∀ X Y, albertHermitian (α X) (α Y) = albertHermitian X Y}
  mul_mem' {α β} hα hβ := ⟨fun X => by rw [mul_apply_eq_comp, hα.1, hβ.1],
    fun X Y => by rw [mul_apply_eq_comp, mul_apply_eq_comp, hα.2, hβ.2]⟩
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  inv_mem' {α} hα := ⟨fun X => by
      have := hα.1 (α⁻¹ X)
      rw [← mul_apply_eq_comp, mul_inv_cancel] at this
      exact this.symm,
    fun X Y => by
      have := hα.2 (α⁻¹ X) (α⁻¹ Y)
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_inv_cancel] at this
      exact this.symm⟩

/-- The scalars in `E₆` are the cube roots of unity: its centre `ℤ/3`. -/
theorem smul_mem_e6Subgroup {ω : ℂˣ} (hω : (ω : ℂ) ^ 3 = 1) :
    LinearEquiv.smulOfUnit ω ∈ e6Subgroup := by
  have h : ∀ X : CompactAlbertAlgebra ℂ, LinearEquiv.smulOfUnit ω X = (ω : ℂ) • X := fun _ => rfl
  refine ⟨fun X => ?_, fun X Y => ?_⟩
  · rw [h, CompactAlbertAlgebra.det_smul, hω, one_mul]
  · rw [h, h, albertHermitian_smul_left, albertHermitian_smul_right, ← mul_assoc,
      Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hω (by norm_num)]
    simp

/-- `-1` is not in `E₆`: the determinant is a cubic form. -/
theorem neg_notMem_e6Subgroup :
    LinearEquiv.neg ℂ (M := CompactAlbertAlgebra ℂ) ∉ e6Subgroup := fun h => by
  have := h.1 1
  rw [LinearEquiv.neg_apply, CompactAlbertAlgebra.det_neg, CompactAlbertAlgebra.det_one] at this
  norm_num at this

/-- The compact, simply connected group `E₆`. -/
def E6 : Type := e6Subgroup

noncomputable instance : Group E6 := inferInstanceAs (Group e6Subgroup)

noncomputable instance : TopologicalSpace E6 := linearAutModuleTopology ℂ e6Subgroup

instance : IsTopologicalGroup E6 := isTopologicalGroup_linearAutModule ℂ e6Subgroup

instance : T2Space E6 := t2Space_linearAutModule ℂ e6Subgroup

/-- `πᵢ(E₆)` at the identity. -/
abbrev E6Pi (i : ℕ) : Type := HomotopyGroup.Pi i E6 1

end AtlasOfSpheres
