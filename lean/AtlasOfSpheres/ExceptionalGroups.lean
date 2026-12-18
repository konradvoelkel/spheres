import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.AlbertAlgebra.Compact.Determinant
import TauCeti.Algebra.Algebra.AutomorphismGroup
import TauCeti.Analysis.AlbertAlgebra.Compact
import AtlasOfSpheres.TopologicalGroupPi

/-!
# The exceptional groups `G₂`, `F₄`, `E₆` and `E₇`

The compact exceptional groups of the atlas `exceptional` (SPEC §13.37), as groups of automorphisms:

* `G2` is the group of automorphisms of the real division octonions `𝕆` (the Cayley–Dickson double of
  Hamilton's quaternions, `TauCeti.DivisionOctonionReal`);
* `F4` is the group of automorphisms of the compact Albert algebra `H₃(𝕆)`, the Jordan algebra of
  Hermitian `3 × 3` matrices over `𝕆` (`TauCeti.CompactAlbertAlgebra ℝ`).

* `E6` is the group of `ℂ`-linear automorphisms of the complex Albert algebra `H₃(𝕆) ⊗ ℂ`
  (`TauCeti.CompactAlbertAlgebra ℂ`) that preserve the determinant, a cubic form, and the positive definite
  Hermitian form `⟨X, Y⟩ = T(τX ∘ Y)`, with `τ` the complex conjugation of the coefficients (`albertConj`)
  and `T` the trace.

* `E7` is the group of `ℂ`-linear automorphisms `α` of Freudenthal's vector space
  `𝔓 = 𝔍 ⊕ 𝔍 ⊕ ℂ ⊕ ℂ` over the complex Albert algebra `𝔍` (`FreudenthalSpace`, of dimension `56`) with
  `α (P × Q) α⁻¹ = αP × αQ` for Freudenthal's cross product `P × Q`, an endomorphism of `𝔓`
  (`freudenthalCross`), that preserve the positive definite Hermitian form of `𝔓`
  (`freudenthalHermitian`).

`G2` and `F4` are subgroups of the linear automorphisms of a finite-dimensional real vector space `E`, and
carry the topology of the units of the normed algebra `E →L[ℝ] E` (`linearEquivToUnits`). `E6` and `E7`
carry the topology of the units of the endomorphisms of a finite-dimensional complex vector space with
their module topology (`linearAutModuleTopology`; no norm is chosen). In finite dimension both are the
topology of pointwise convergence. All four are Hausdorff topological groups.

That these groups are the compact, connected, simply connected Lie groups of type `G₂`, `F₄`, `E₆` and `E₇`
is classical (É. Cartan for `G₂`, Chevalley–Schafer for `F₄`; for `E₆` and `E₇` in this form Yokota, §3.1
with Theorems 3.1.1 and 3.9.2, and §§4.1, 4.2 with Theorems 4.2.1 and 4.9.2) and is not proved here;
nothing below uses it. What is checked about `E6`: the Hermitian form
is the sum of the squares of the absolute values of the coefficients, the off-diagonal ones twice
(`albertHermitian_self`); the cube roots of unity are in the group (`smul_mem_e6Subgroup`; classically
they are its centre `ℤ/3`, the centre of the simply connected form); and `-1` is not
(`neg_notMem_e6Subgroup`). What is checked about `E7`, whose cross product is transcribed from Yokota's
formulas: `P × Q = Q × P` (his Lemma 4.1.1 (1), `freudenthalCross_comm`); his Lemma 4.1.1 (2),
`(P × Q) P − (P × P) Q + ⅜ {P, Q} P = 0`, on the elements with scalar matrices
(`freudenthalCross_scalar`), and `1 ∨ 1 = 0` (`albertVee_one_one`), which test the coefficients; `P × Q`
applied to `R` is homogeneous of degree three, so `-1` is in the group (`smul_mem_e7Subgroup`;
classically `±1` is its centre). The group `E₈` has no definition here.

## Main definitions

* `linearEquivToUnits`: a linear automorphism of a finite-dimensional real normed space, as a unit of its
  continuous linear maps.
* `linearAutModuleTopology`: the topology of a group of linear automorphisms of a finite-dimensional
  vector space over a topological field.
* `albertConj`, `albertHermitian`: the complex conjugation and the Hermitian form of `H₃(𝕆) ⊗ ℂ`.
* `albertForm`, `albertCross`, `albertVee`: the trace form, Freudenthal's multiplication `X × Y` and the
  endomorphism `A ∨ B` of `H₃(𝕆) ⊗ ℂ`; `FreudenthalSpace`, `freudenthalCross`, `freudenthalHermitian`.
* `G2`, `F4`, `E6`, `E7`, with their group structure and topology, and `G2Pi i`, `F4Pi i`, `E6Pi i`,
  `E7Pi i`, their homotopy groups at the identity.

## References

* I. Yokota, *Exceptional Lie groups*, arXiv:0902.0431v1: §2.1 (the determinant
  `det X = ξ₁ξ₂ξ₃ + 2 Re(x₁x₂x₃) − Σ ξᵢ xᵢ x̄ᵢ` and `(X, Y) = tr(X ∘ Y)`), §2.13 (the Hermitian form
  `⟨X, Y⟩ = (τX, Y)`), §3.1, Definition (`E₆`), Theorem 3.1.1 (compact), Theorem 3.9.1 (the centre) and
  Theorem 3.9.2 (simply connected of type `E₆`); §2.1 (`X × Y`), §3.4 with Lemma 3.4.1 (`A ∨ B`), §4.1
  (`𝔓`, its forms, `Φ(φ, A, B, ν)` and `P × Q`; Lemma 4.1.1), §4.2, Definition (`E₇`), Theorem 4.2.1
  (compact) and Theorem 4.9.2 (simply connected of type `E₇`).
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

/-! ## The group `E₇` -/

/-- The trace form `(X, Y) = T(X ∘ Y)` of the complex Albert algebra. -/
noncomputable def albertForm (X Y : CompactAlbertAlgebra ℂ) : ℂ :=
  CompactAlbertAlgebra.trace (X * Y)

/-- Freudenthal's multiplication
`X × Y = ½ (2 X ∘ Y − T(X) Y − T(Y) X + (T(X) T(Y) − (X, Y)) 1)`. -/
noncomputable def albertCross (X Y : CompactAlbertAlgebra ℂ) : CompactAlbertAlgebra ℂ :=
  (2⁻¹ : ℂ) • ((2 : ℂ) • (X * Y) - CompactAlbertAlgebra.trace X • Y - CompactAlbertAlgebra.trace Y • X
    + (CompactAlbertAlgebra.trace X * CompactAlbertAlgebra.trace Y - albertForm X Y) • 1)

/-- The endomorphism `A ∨ B` of the complex Albert algebra, an element of the Lie algebra of `E₆`:
`(A ∨ B) X = ½ (B, X) A + ⅙ (A, B) X − 2 B × (A × X)`. -/
noncomputable def albertVee (A B X : CompactAlbertAlgebra ℂ) : CompactAlbertAlgebra ℂ :=
  ((2⁻¹ : ℂ) * albertForm B X) • A + ((6⁻¹ : ℂ) * albertForm A B) • X
    - (2 : ℂ) • albertCross B (albertCross A X)

/-- Freudenthal's vector space `𝔓 = 𝔍 ⊕ 𝔍 ⊕ ℂ ⊕ ℂ` over the complex Albert algebra `𝔍`, of dimension
`56`. -/
abbrev FreudenthalSpace : Type :=
  CompactAlbertAlgebra ℂ × CompactAlbertAlgebra ℂ × ℂ × ℂ

/-- The positive definite Hermitian form of Freudenthal's space. -/
noncomputable def freudenthalHermitian (P Q : FreudenthalSpace) : ℂ :=
  albertHermitian P.1 Q.1 + albertHermitian P.2.1 Q.2.1 + conj P.2.2.1 * Q.2.2.1
    + conj P.2.2.2 * Q.2.2.2

/-- The skew-symmetric form `{P, Q} = (X, W) − (Z, Y) + ξω − ζη` of Freudenthal's space. -/
noncomputable def freudenthalSkew (P Q : FreudenthalSpace) : ℂ :=
  albertForm P.1 Q.2.1 - albertForm Q.1 P.2.1 + P.2.2.1 * Q.2.2.2 - Q.2.2.1 * P.2.2.2

/-- The component `A = −¼ (2 Y × W − ξ Z − ζ X)` of `P × Q`, for `P = (X, Y, ξ, η)`,
`Q = (Z, W, ζ, ω)`. -/
noncomputable def freudenthalA (P Q : FreudenthalSpace) : CompactAlbertAlgebra ℂ :=
  -(4⁻¹ : ℂ) • ((2 : ℂ) • albertCross P.2.1 Q.2.1 - P.2.2.1 • Q.1 - Q.2.2.1 • P.1)

/-- The component `B = ¼ (2 X × Z − η W − ω Y)` of `P × Q`. -/
noncomputable def freudenthalB (P Q : FreudenthalSpace) : CompactAlbertAlgebra ℂ :=
  (4⁻¹ : ℂ) • ((2 : ℂ) • albertCross P.1 Q.1 - P.2.2.2 • Q.2.1 - Q.2.2.2 • P.2.1)

/-- The component `ν = ⅛ ((X, W) + (Z, Y) − 3 (ξω + ζη))` of `P × Q`. -/
noncomputable def freudenthalNu (P Q : FreudenthalSpace) : ℂ :=
  8⁻¹ * (albertForm P.1 Q.2.1 + albertForm Q.1 P.2.1
    - 3 * (P.2.2.1 * Q.2.2.2 + Q.2.2.1 * P.2.2.2))

/-- **Freudenthal's cross product** `P × Q`, an endomorphism of Freudenthal's space, applied to `R`:
for `P = (X, Y, ξ, η)`, `Q = (Z, W, ζ, ω)` it is `Φ(φ, A, B, ν)` with `φ = −½ (X ∨ W + Z ∨ Y)` and
`A`, `B`, `ν` as above, where
`Φ(φ, A, B, ν)(U, V, a, b) = (φU − ⅓νU + 2 B × V + bA, 2 A × U − ᵗφV + ⅓νV + aB, (A, V) + νa,
(B, U) − νb)`. The transpose of `X ∨ W` for the trace form is `W ∨ X`. -/
noncomputable def freudenthalCross (P Q R : FreudenthalSpace) : FreudenthalSpace :=
  (-(2⁻¹ : ℂ) • (albertVee P.1 Q.2.1 R.1 + albertVee Q.1 P.2.1 R.1)
      - (3⁻¹ * freudenthalNu P Q) • R.1 + (2 : ℂ) • albertCross (freudenthalB P Q) R.2.1
      + R.2.2.2 • freudenthalA P Q,
    (2 : ℂ) • albertCross (freudenthalA P Q) R.1
      + (2⁻¹ : ℂ) • (albertVee Q.2.1 P.1 R.2.1 + albertVee P.2.1 Q.1 R.2.1)
      + (3⁻¹ * freudenthalNu P Q) • R.2.1 + R.2.2.1 • freudenthalB P Q,
    albertForm (freudenthalA P Q) R.2.1 + freudenthalNu P Q * R.2.2.1,
    albertForm (freudenthalB P Q) R.1 - freudenthalNu P Q * R.2.2.2)

theorem albertForm_comm (X Y : CompactAlbertAlgebra ℂ) : albertForm X Y = albertForm Y X := by
  rw [albertForm, albertForm, mul_comm]

theorem albertForm_smul_left (c : ℂ) (X Y : CompactAlbertAlgebra ℂ) :
    albertForm (c • X) Y = c * albertForm X Y := by
  rw [albertForm, smul_mul_assoc, map_smul, smul_eq_mul, albertForm]

theorem albertForm_smul_right (c : ℂ) (X Y : CompactAlbertAlgebra ℂ) :
    albertForm X (c • Y) = c * albertForm X Y := by
  rw [albertForm_comm, albertForm_smul_left, albertForm_comm]

theorem albertCross_comm (X Y : CompactAlbertAlgebra ℂ) : albertCross X Y = albertCross Y X := by
  rw [albertCross, albertCross, mul_comm X Y, albertForm_comm X Y,
    mul_comm (CompactAlbertAlgebra.trace X)]
  abel_nf

theorem albertCross_smul_left (c : ℂ) (X Y : CompactAlbertAlgebra ℂ) :
    albertCross (c • X) Y = c • albertCross X Y := by
  simp only [albertCross, albertForm_smul_left, smul_mul_assoc, map_smul, smul_eq_mul]
  module

theorem albertCross_smul_right (c : ℂ) (X Y : CompactAlbertAlgebra ℂ) :
    albertCross X (c • Y) = c • albertCross X Y := by
  rw [albertCross_comm, albertCross_smul_left, albertCross_comm]

theorem albertVee_smul (a b c : ℂ) (A B X : CompactAlbertAlgebra ℂ) :
    albertVee (a • A) (b • B) (c • X) = (a * b * c) • albertVee A B X := by
  simp only [albertVee, albertForm_smul_left, albertForm_smul_right, albertCross_smul_left,
    albertCross_smul_right]
  module

theorem freudenthalA_comm (P Q : FreudenthalSpace) : freudenthalA P Q = freudenthalA Q P := by
  rw [freudenthalA, freudenthalA, albertCross_comm, sub_right_comm]

theorem freudenthalB_comm (P Q : FreudenthalSpace) : freudenthalB P Q = freudenthalB Q P := by
  rw [freudenthalB, freudenthalB, albertCross_comm, sub_right_comm]

theorem freudenthalNu_comm (P Q : FreudenthalSpace) : freudenthalNu P Q = freudenthalNu Q P := by
  rw [freudenthalNu, freudenthalNu, add_comm (albertForm P.1 Q.2.1),
    add_comm (P.2.2.1 * Q.2.2.2)]

/-- `P × Q = Q × P` (Yokota, Lemma 4.1.1 (1)). -/
theorem freudenthalCross_comm (P Q R : FreudenthalSpace) :
    freudenthalCross P Q R = freudenthalCross Q P R := by
  rw [freudenthalCross, freudenthalCross, freudenthalA_comm P Q, freudenthalB_comm P Q,
    freudenthalNu_comm P Q, add_comm (albertVee P.1 Q.2.1 R.1),
    add_comm (albertVee Q.2.1 P.1 R.2.1)]

theorem freudenthalA_smul (c : ℂ) (P Q : FreudenthalSpace) :
    freudenthalA (c • P) (c • Q) = c ^ 2 • freudenthalA P Q := by
  simp only [freudenthalA, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, albertCross_smul_left,
    albertCross_smul_right]
  module

theorem freudenthalB_smul (c : ℂ) (P Q : FreudenthalSpace) :
    freudenthalB (c • P) (c • Q) = c ^ 2 • freudenthalB P Q := by
  simp only [freudenthalB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, albertCross_smul_left,
    albertCross_smul_right]
  module

theorem freudenthalNu_smul (c : ℂ) (P Q : FreudenthalSpace) :
    freudenthalNu (c • P) (c • Q) = c ^ 2 * freudenthalNu P Q := by
  simp only [freudenthalNu, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, albertForm_smul_left,
    albertForm_smul_right]
  ring

/-- `P × Q` applied to `R` is homogeneous of degree three. -/
theorem freudenthalCross_smul (c : ℂ) (P Q R : FreudenthalSpace) :
    freudenthalCross (c • P) (c • Q) (c • R) = c ^ 3 • freudenthalCross P Q R := by
  simp only [freudenthalCross, freudenthalA_smul, freudenthalB_smul, freudenthalNu_smul,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, albertVee_smul, albertCross_smul_left,
    albertCross_smul_right, albertForm_smul_left, albertForm_smul_right, Prod.smul_mk,
    Prod.mk.injEq]
  refine ⟨by module, by module, by ring, by ring⟩

theorem freudenthalHermitian_smul (c : ℂ) (P Q : FreudenthalSpace) :
    freudenthalHermitian (c • P) (c • Q) = conj c * c * freudenthalHermitian P Q := by
  simp only [freudenthalHermitian, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    albertHermitian_smul_left, albertHermitian_smul_right, map_mul]
  ring

theorem albertForm_sub_left (X Y Z : CompactAlbertAlgebra ℂ) :
    albertForm (X - Y) Z = albertForm X Z - albertForm Y Z := by
  rw [albertForm, sub_mul, map_sub, albertForm, albertForm]

theorem albertCross_sub_left (X Y Z : CompactAlbertAlgebra ℂ) :
    albertCross (X - Y) Z = albertCross X Z - albertCross Y Z := by
  simp only [albertCross, albertForm_sub_left, sub_mul, map_sub]
  module

theorem albertForm_one_one : albertForm 1 1 = 3 := by
  rw [albertForm, mul_one]
  simp [CompactAlbertAlgebra.trace_apply]

theorem albertCross_one_one : albertCross 1 1 = 1 := by
  have h : CompactAlbertAlgebra.trace (1 : CompactAlbertAlgebra ℂ) = 3 := by
    simp [CompactAlbertAlgebra.trace_apply]
  rw [albertCross, albertForm_one_one, mul_one, h]
  module

theorem trace_albert_one : CompactAlbertAlgebra.trace (1 : CompactAlbertAlgebra ℂ) = 3 := by
  simp [CompactAlbertAlgebra.trace_apply]

theorem albertCross_one_left (X : CompactAlbertAlgebra ℂ) :
    albertCross 1 X = (2⁻¹ : ℂ) • (CompactAlbertAlgebra.trace X • (1 : CompactAlbertAlgebra ℂ) - X) := by
  rw [albertCross, albertForm, one_mul, trace_albert_one]
  module

/-- `1 ∨ 1 = 0`: a check of the coefficients of `A ∨ B`. -/
theorem albertVee_one_one (X : CompactAlbertAlgebra ℂ) : albertVee 1 1 X = 0 := by
  rw [albertVee, albertCross_one_left X, albertCross_smul_right, albertCross_comm 1,
    albertCross_sub_left, albertCross_smul_left, albertCross_one_one, albertCross_comm X 1,
    albertCross_one_left, albertForm_one_one, albertForm, one_mul]
  module

/-- Yokota's Lemma 4.1.1 (2), `(P × Q) P − (P × P) Q + ⅜ {P, Q} P = 0`, on the elements with scalar
matrices: a check of the coefficients of `P × Q`. -/
theorem freudenthalCross_scalar (a b ξ η c d ζ ω : ℂ) :
    let P : FreudenthalSpace := (a • 1, b • 1, ξ, η)
    let Q : FreudenthalSpace := (c • 1, d • 1, ζ, ω)
    freudenthalCross P Q P - freudenthalCross P P Q + (3 / 8 * freudenthalSkew P Q) • P = 0 := by
  simp only [freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, freudenthalSkew,
    albertVee, albertForm_smul_left, albertForm_smul_right, albertCross_smul_left,
    albertCross_smul_right, albertForm_sub_left, albertCross_sub_left, albertForm_one_one,
    albertCross_one_one, Prod.smul_mk, Prod.mk_sub_mk,
    Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul]
  refine ⟨by module, by module, by ring, by ring⟩

/-- The compact group `E₇` as a group of linear automorphisms of Freudenthal's space. -/
noncomputable def e7Subgroup : Subgroup (FreudenthalSpace ≃ₗ[ℂ] FreudenthalSpace) where
  carrier := {α | (∀ P Q R, α (freudenthalCross P Q R) = freudenthalCross (α P) (α Q) (α R)) ∧
    ∀ P Q, freudenthalHermitian (α P) (α Q) = freudenthalHermitian P Q}
  mul_mem' {α β} hα hβ := ⟨fun P Q R => by simp only [mul_apply_eq_comp, hβ.1, hα.1],
    fun P Q => by simp only [mul_apply_eq_comp, hα.2, hβ.2]⟩
  one_mem' := ⟨fun P Q R => by simp only [FunLike.coe_one_eq_id, id_eq],
    fun P Q => by simp only [FunLike.coe_one_eq_id, id_eq]⟩
  inv_mem' {α} hα := by
    have e : ∀ S, α (α⁻¹ S) = S := fun S => α.apply_symm_apply S
    have e' : ∀ S, α⁻¹ (α S) = S := fun S => α.symm_apply_apply S
    refine ⟨fun P Q R => ?_, fun P Q => ?_⟩
    · have h := hα.1 (α⁻¹ P) (α⁻¹ Q) (α⁻¹ R)
      rw [e, e, e] at h
      rw [← h, e']
    · have h := hα.2 (α⁻¹ P) (α⁻¹ Q)
      rw [e, e] at h
      exact h.symm

/-- `-1` is in `E₇`: a scalar whose square is `1` (classically, `±1` is its centre `ℤ/2`, the centre
of the simply connected form). -/
theorem smul_mem_e7Subgroup {ω : ℂˣ} (hω : (ω : ℂ) ^ 2 = 1) :
    LinearEquiv.smulOfUnit ω ∈ e7Subgroup := by
  have h : ∀ P : FreudenthalSpace, LinearEquiv.smulOfUnit ω P = (ω : ℂ) • P := fun _ => rfl
  refine ⟨fun P Q R => ?_, fun P Q => ?_⟩
  · rw [h, h, h, h, freudenthalCross_smul, pow_succ, hω, one_mul]
  · rw [h, h, freudenthalHermitian_smul, Complex.conj_mul',
      Complex.norm_eq_one_of_pow_eq_one hω (by norm_num)]
    simp

/-- The compact, simply connected group `E₇`. -/
def E7 : Type := e7Subgroup

noncomputable instance : Group E7 := inferInstanceAs (Group e7Subgroup)

noncomputable instance : TopologicalSpace E7 := linearAutModuleTopology ℂ e7Subgroup

instance : IsTopologicalGroup E7 := isTopologicalGroup_linearAutModule ℂ e7Subgroup

instance : T2Space E7 := t2Space_linearAutModule ℂ e7Subgroup

/-- `πᵢ(E₇)` at the identity. -/
abbrev E7Pi (i : ℕ) : Type := HomotopyGroup.Pi i E7 1

end AtlasOfSpheres
