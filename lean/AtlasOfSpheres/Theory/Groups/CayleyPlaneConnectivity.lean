import AtlasOfSpheres.Theory.Groups.CayleyPlane
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.AvoidPoint

/-!
# The Cayley plane is `7`-connected

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

`πₖ(𝕆P²) = 0` for `k < 8` (`subsingleton_pi_cayleyPlane`). A loop of dimension `k < 16` can be moved
off some point of the affine chart `𝕆² ⊂ 𝕆P²` (`exists_genLoop_notMem_range`, from TauCeti's lemma
behind cellular approximation). By transitivity that point is `E₀`, and the plane without `E₀`
contracts to the line `x₀ = 0` by scaling the first homogeneous coordinate
(`puncturedCayleyPlaneHomotopyEquiv`). The line is an `S⁸` (`cayleyLineHomeomorph`).

## Main results

* `subsingleton_pi_of_compl_singleton`: `πₖ(Y) = 0` if it vanishes after removing any point of a
  chart of dimension `> k`.
* `cayleyLineHomeomorph`: the line `x₀ = 0` is `S⁸`.
* `cayleyChart`: the affine chart `x₀ ≠ 0`.
* `subsingleton_pi_cayleyPlane`: the Cayley plane is `7`-connected.

## Generality

The first statement holds for any Hausdorff space with a chart that is a whole normed space. The
rest is special to `𝕆P²`; the same proof would give the projective planes over `ℂ` and `ℍ`, which
the atlas does not use.

## References

* A. Hatcher, *Algebraic Topology*, §4.1: moving a map off a cell of higher dimension (Lemma 4.10),
  as cited by TauCeti's file; not read for this file.
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson Metric Set Topology
open scoped Quaternion Topology.Homotopy unitInterval

/-! ## Moving a cube off a point -/

section AvoidPoint

variable {Y F : Type} [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cube `Iᵏ` as a subset of `ℝᵏ`. -/
private def cubeHomeomorph (k : ℕ) : (Fin k → I) ≃ₜ {x : Fin k → ℝ | ∀ i, x i ∈ I} where
  toFun x := ⟨fun i ↦ x i, fun i ↦ (x i).property⟩
  invFun x i := ⟨x.val i, x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _

/-- **A loop of dimension `k` can be moved off some point of a chart of dimension `> k`** that does
not contain the base point. -/
theorem exists_genLoop_notMem_range {k : ℕ} (φ : OpenPartialHomeomorph Y F) (hφ : φ.target = univ)
    (hk : k < Module.finrank ℝ F) {b : Y} (hb : b ∉ φ.source) (f : Ω^ (Fin k) Y b) :
    ∃ p ∈ φ.source, ∃ g : Ω^ (Fin k) Y b, GenLoop.Homotopic f g ∧ ∀ x, g x ≠ p := by
  let e := cubeHomeomorph k
  have hD : IsClosed {x : Fin k → ℝ | ∀ i, x i ∈ I} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  let f' : C({x : Fin k → ℝ | ∀ i, x i ∈ I}, Y) := f.val.comp ⟨e.symm, e.symm.continuous⟩
  obtain ⟨g', ⟨H⟩, -, p, -, hp⟩ := f'.exists_homotopyRel_notMem_range hD (by simpa using hk) φ
    (c := 0) one_pos (by rw [hφ]; exact subset_univ _)
  have hbd (y : Fin k → I) (hy : y ∈ Cube.boundary (Fin k)) :
      e y ∈ (f' ⁻¹' (φ.symm '' ball 0 1))ᶜ := by
    rintro ⟨q, -, hq⟩
    refine hb ?_
    have h1 : f' (e y) = b := (congrArg f.val (e.symm_apply_apply y)).trans (f.property y hy)
    rw [← h1, ← hq]
    exact φ.map_target (hφ ▸ mem_univ q)
  have hfe : f'.comp ⟨e, e.continuous⟩ = f.val := by
    ext y; exact congrArg f.val (e.symm_apply_apply y)
  let g : Ω^ (Fin k) Y b := ⟨g'.comp ⟨e, e.continuous⟩, fun y hy ↦ by
    have h1 : f' (e y) = b := (congrArg f.val (e.symm_apply_apply y)).trans (f.property y hy)
    exact (H.fst_eq_snd (hbd y hy)).symm.trans h1⟩
  refine ⟨φ.symm p, φ.map_target (hφ ▸ mem_univ p), g, ?_, fun x hx ↦ hp ⟨e x, hx⟩⟩
  refine ⟨{ toFun := fun z ↦ H (z.1, e z.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun y ↦ ?_
            map_one_left := fun y ↦ ?_
            prop' := fun t y hy ↦ ?_ }⟩
  · exact (H.apply_zero (e y)).trans (DFunLike.congr_fun hfe y)
  · exact H.apply_one (e y)
  · exact (H.eq_fst t (hbd y hy)).trans (DFunLike.congr_fun hfe y)

/-- **`πₖ(Y)` vanishes if it does after removing any one point of a chart of dimension `> k`** that
does not contain the base point. -/
theorem subsingleton_pi_of_compl_singleton {k : ℕ} (φ : OpenPartialHomeomorph Y F)
    (hφ : φ.target = univ) (hk : k < Module.finrank ℝ F) {b : Y} (hb : b ∉ φ.source)
    (h : ∀ p ∈ φ.source, ∀ hp : b ∈ ({p}ᶜ : Set Y),
      Subsingleton (π_ k ({p}ᶜ : Set Y) ⟨b, hp⟩)) : Subsingleton (π_ k Y b) := by
  have key (a : π_ k Y b) : a = Quotient.mk _ GenLoop.const := by
    induction a using Quotient.inductionOn with | h f => ?_
    obtain ⟨p, hp, g, hfg, hg⟩ := exists_genLoop_notMem_range φ hφ hk hb f
    have hbp : b ∈ ({p}ᶜ : Set Y) := fun hbp ↦ hb (by rw [mem_singleton_iff.1 hbp]; exact hp)
    have hs := h p hp hbp
    let g₁ : Ω^ (Fin k) ({p}ᶜ : Set Y) ⟨b, hbp⟩ :=
      ⟨⟨fun x ↦ ⟨g x, hg x⟩, by fun_prop⟩, fun y hy ↦ Subtype.ext (g.property y hy)⟩
    have h1 : GenLoop.Homotopic g₁ GenLoop.const :=
      Quotient.exact (Subsingleton.elim (α := π_ k ({p}ᶜ : Set Y) ⟨b, hbp⟩) ⟦g₁⟧ ⟦GenLoop.const⟧)
    exact Quotient.sound (hfg.trans
      (ContinuousMap.HomotopicRel.comp_continuousMap h1 ⟨Subtype.val, continuous_subtypeVal⟩))
  exact ⟨fun a a' ↦ (key a).trans (key a').symm⟩

end AvoidPoint

/-! ## The line `x₀ = 0` is a sphere -/

/-- The points of the Cayley plane with `x₀ = 0`, a line `𝕆P¹` of the plane. -/
def cayleyLine : Set Albert := {X | X ∈ cayleyPlane ∧ X.diag 0 = 0}

/-- The equations of the line: `x₁ + x₂ = 1`, `N(a₀) = x₁ x₂`, and the other two entries vanish. -/
lemma cayleyLine_eq {X : Albert} (h : X ∈ cayleyLine) :
    X.diag 1 + X.diag 2 = 1 ∧ normSq (X.offDiag 0) = X.diag 1 * X.diag 2 ∧
      X.offDiag 1 = 0 ∧ X.offDiag 2 = 0 := by
  obtain ⟨hX, h0⟩ := h
  obtain ⟨ht, ⟨n0, n1, n2⟩, -⟩ := mem_cayleyPlane_iff.1 hX
  rw [h0] at ht n1 n2
  exact ⟨by linarith, n0, normSq_eq_zero.1 (by rw [n1, mul_zero]),
    normSq_eq_zero.1 (by rw [n2, zero_mul])⟩

/-- A solution of the equations of the line is a point of the line. -/
lemma mem_cayleyLine {x y : ℝ} {a : DivisionOctonionReal} (h : x + y = 1)
    (hn : normSq a = x * y) : (⟨![0, x, y], ![a, 0, 0]⟩ : Albert) ∈ cayleyLine := by
  refine ⟨mem_cayleyPlane_iff.2 ?_, rfl⟩
  simp [h, hn]

/-- The euclidean space `ℝ × 𝕆` of dimension `9`. -/
abbrev RealOct : Type := WithLp 2 (ℝ × DivisionOctonionReal)

/-- `ℝ × 𝕆` has dimension `9`. -/
lemma finrank_realOct : Module.finrank ℝ RealOct = 8 + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × DivisionOctonionReal)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, DivisionOctonionReal.finrank_eq_eight]

/-- The equation of the unit sphere of `ℝ × 𝕆`. -/
lemma realOct_mem_sphere {x : RealOct} :
    x ∈ sphere (0 : RealOct) 1 ↔ x.fst ^ 2 + normSq x.snd = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, norm_sq_eq_normSq]

/-- **The line `x₀ = 0` of the Cayley plane is `S⁸`.** -/
noncomputable def cayleyLineHomeomorph : cayleyLine ≃ₜ sphere (0 : RealOct) 1 where
  toFun X := ⟨WithLp.toLp 2 (X.val.diag 1 - X.val.diag 2, (2 : ℝ) • X.val.offDiag 0), by
    obtain ⟨h, hn, -⟩ := cayleyLine_eq X.property
    rw [realOct_mem_sphere]
    change (X.val.diag 1 - X.val.diag 2) ^ 2 + normSq ((2 : ℝ) • X.val.offDiag 0) = 1
    rw [normSq_smul, hn]
    linear_combination (X.val.diag 1 + X.val.diag 2 + 1) * h⟩
  invFun x := ⟨⟨![0, (1 + x.val.fst) / 2, (1 - x.val.fst) / 2], ![(2⁻¹ : ℝ) • x.val.snd, 0, 0]⟩,
    mem_cayleyLine (by ring) (by
      have h := realOct_mem_sphere.1 x.property
      rw [normSq_smul]; linear_combination h / 4)⟩
  left_inv X := by
    obtain ⟨h, -, h1, h2⟩ := cayleyLine_eq X.property
    refine Subtype.ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · match i with
      | 0 => exact X.property.2.symm
      | 1 => change (1 + (X.val.diag 1 - X.val.diag 2)) / 2 = X.val.diag 1; linarith
      | 2 => change (1 - (X.val.diag 1 - X.val.diag 2)) / 2 = X.val.diag 2; linarith
    · match i with
      | 0 => change (2⁻¹ : ℝ) • (2 : ℝ) • X.val.offDiag 0 = X.val.offDiag 0; module
      | 1 => exact h1.symm
      | 2 => exact h2.symm
  right_inv x := by
    refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · change (1 + x.val.fst) / 2 - (1 - x.val.fst) / 2 = x.val.fst; ring
    · change (2 : ℝ) • (2⁻¹ : ℝ) • x.val.snd = x.val.snd; module
  continuous_toFun := by
    refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 _ _).comp ?_) _
    exact (((continuous_diag 1).sub (continuous_diag 2)).prodMk
      ((continuous_offDiag 0).const_smul (2 : ℝ))).comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hf : Continuous fun x : sphere (0 : RealOct) 1 ↦ x.val.fst :=
      continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_subtypeVal)
    have hs : Continuous fun x : sphere (0 : RealOct) 1 ↦ x.val.snd :=
      continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_subtypeVal)
    rw [← continuousOn_univ]
    refine continuousOn_albert (fun i ↦ ?_) (fun i ↦ ?_) <;> rw [continuousOn_univ]
    · match i with
      | 0 => exact continuous_const
      | 1 => exact (continuous_const.add hf).div_const 2
      | 2 => exact (continuous_const.sub hf).div_const 2
    · match i with
      | 0 => exact hs.const_smul (2⁻¹ : ℝ)
      | 1 => exact continuous_const
      | 2 => exact continuous_const

/-- `πₖ` of the line `𝕆P¹` vanishes for `k < 8`. -/
theorem subsingleton_pi_cayleyLine {k : ℕ} (hk : k < 8) (x : cayleyLine) :
    Subsingleton (π_ k cayleyLine x) := by
  have := subsingleton_homotopyGroup_sphere_of_lt finrank_realOct (N := Fin k)
    (by rwa [Nat.card_fin]) (cayleyLineHomeomorph x)
  exact (HomotopyGroup.homeomorphEquiv cayleyLineHomeomorph x).subsingleton

/-! ## The plane without a point retracts to a line -/

/-- The points of the Cayley plane other than `E₀`. -/
def puncturedCayleyPlane : Set Albert := {X | X ∈ cayleyPlane ∧ X.diag 0 ≠ 1}

/-- `E₀` is the only point of the Cayley plane with `x₀ = 1`. -/
lemma eq_albE0 {X : Albert} (hX : X ∈ cayleyPlane) (h : X.diag 0 = 1) : X = albE0 := by
  obtain ⟨ht, ⟨n0, n1, n2⟩, -⟩ := mem_cayleyPlane_iff.1 hX
  have p1 := diag_nonneg hX 1
  have p2 := diag_nonneg hX 2
  have h1 : X.diag 1 = 0 := by linarith
  have h2 : X.diag 2 = 0 := by linarith
  rw [h1, h2] at n0
  rw [h2, h] at n1
  rw [h1, h] at n2
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · match i with
    | 0 => exact h
    | 1 => exact h1
    | 2 => exact h2
  · match i with
    | 0 => exact normSq_eq_zero.1 (by rw [n0, zero_mul])
    | 1 => exact normSq_eq_zero.1 (by rw [n1, zero_mul])
    | 2 => exact normSq_eq_zero.1 (by rw [n2, mul_zero])

/-- The first diagonal entry of a point other than `E₀` is less than `1`. -/
lemma diag_zero_lt_one {X : Albert} (h : X ∈ puncturedCayleyPlane) : X.diag 0 < 1 := by
  have ht := (mem_cayleyPlane_iff.1 h.1).1
  have p1 := diag_nonneg h.1 1
  have p2 := diag_nonneg h.1 2
  exact lt_of_le_of_ne (by linarith) h.2

/-- The factor by which `cayleyContraction` divides. -/
private noncomputable def contrNorm (t : ℝ) (X : Albert) : ℝ := t ^ 2 * X.diag 0 + (1 - X.diag 0)

/-- The factor is positive away from `E₀`. -/
private lemma contrNorm_pos (t : ℝ) {X : Albert} (h : X ∈ puncturedCayleyPlane) :
    0 < contrNorm t X := by
  have := diag_zero_lt_one h
  have := diag_nonneg h.1 0
  unfold contrNorm
  nlinarith [mul_nonneg (sq_nonneg t) this]

/-- The point with the homogeneous coordinates `(t v₀, v₁, v₂)`, for `X` with `(v₀, v₁, v₂)`. -/
private noncomputable def cayleyContraction (t : ℝ) (X : Albert) : Albert :=
  (contrNorm t X)⁻¹ • ⟨![t ^ 2 * X.diag 0, X.diag 1, X.diag 2],
    ![X.offDiag 0, t • X.offDiag 1, t • X.offDiag 2]⟩

/-- The contraction stays in the Cayley plane: its equations are homogeneous in `t`. -/
private lemma cayleyContraction_mem (t : ℝ) {X : Albert} (h : X ∈ puncturedCayleyPlane) :
    cayleyContraction t X ∈ cayleyPlane := by
  have hN := (contrNorm_pos t h).ne'
  obtain ⟨ht, ⟨n0, n1, n2⟩, s0, s1, s2⟩ := mem_cayleyPlane_iff.1 h.1
  have hN' : contrNorm t X = t ^ 2 * X.diag 0 + X.diag 1 + X.diag 2 := by
    unfold contrNorm; linarith
  rw [mem_cayleyPlane_iff]
  set N := contrNorm t X with hNdef
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change N⁻¹ * (t ^ 2 * X.diag 0) + N⁻¹ * X.diag 1 + N⁻¹ * X.diag 2 = 1
    rw [← mul_add, ← mul_add, ← hN', inv_mul_cancel₀ hN]
  · change normSq (N⁻¹ • X.offDiag 0) = N⁻¹ * X.diag 1 * (N⁻¹ * X.diag 2)
    rw [normSq_smul, n0]; ring
  · change normSq (N⁻¹ • t • X.offDiag 1) = N⁻¹ * X.diag 2 * (N⁻¹ * (t ^ 2 * X.diag 0))
    rw [normSq_smul, normSq_smul, n1]; ring
  · change normSq (N⁻¹ • t • X.offDiag 2) = N⁻¹ * (t ^ 2 * X.diag 0) * (N⁻¹ * X.diag 1)
    rw [normSq_smul, normSq_smul, n2]; ring
  · change star ((N⁻¹ • t • X.offDiag 1) * (N⁻¹ • t • X.offDiag 2)) =
      (N⁻¹ * (t ^ 2 * X.diag 0)) • N⁻¹ • X.offDiag 0
    simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, s0]
    module
  · change star ((N⁻¹ • t • X.offDiag 2) * (N⁻¹ • X.offDiag 0)) =
      (N⁻¹ * X.diag 1) • N⁻¹ • t • X.offDiag 1
    simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, s1]
    module
  · change star ((N⁻¹ • X.offDiag 0) * (N⁻¹ • t • X.offDiag 1)) =
      (N⁻¹ * X.diag 2) • N⁻¹ • t • X.offDiag 2
    simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, s2]
    module

/-- The contraction stays away from `E₀`. -/
private lemma cayleyContraction_mem_punctured (t : ℝ) {X : Albert}
    (h : X ∈ puncturedCayleyPlane) : cayleyContraction t X ∈ puncturedCayleyPlane := by
  refine ⟨cayleyContraction_mem t h, ?_⟩
  change (contrNorm t X)⁻¹ * (t ^ 2 * X.diag 0) ≠ 1
  have hN := contrNorm_pos t h
  have := diag_zero_lt_one h
  rw [ne_eq, inv_mul_eq_one₀ hN.ne']
  unfold contrNorm
  intro h'
  linarith

/-- The contraction ends on the line `x₀ = 0`. -/
private lemma cayleyContraction_zero_mem {X : Albert}
    (h : X ∈ puncturedCayleyPlane) : cayleyContraction 0 X ∈ cayleyLine :=
  ⟨cayleyContraction_mem 0 h, by
    change (contrNorm 0 X)⁻¹ * (0 ^ 2 * X.diag 0) = 0
    simp⟩

/-- The contraction starts at the identity. -/
private lemma cayleyContraction_one (X : Albert) : cayleyContraction 1 X = X := by
  have h : contrNorm 1 X = 1 := by unfold contrNorm; ring
  rw [cayleyContraction, h, inv_one, one_smul]
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · match i with
    | 0 => change 1 ^ 2 * X.diag 0 = X.diag 0; ring
    | 1 => rfl
    | 2 => rfl
  · match i with
    | 0 => rfl
    | 1 => exact one_smul ℝ _
    | 2 => exact one_smul ℝ _

/-- The contraction fixes the line at the end. -/
private lemma cayleyContraction_of_line {X : Albert} (hX : X ∈ cayleyLine) :
    cayleyContraction 0 X = X := by
  obtain ⟨-, -, h1, h2⟩ := cayleyLine_eq hX
  have h : contrNorm 0 X = 1 := by unfold contrNorm; rw [hX.2]; ring
  rw [cayleyContraction, h, inv_one, one_smul]
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · match i with
    | 0 => change 0 ^ 2 * X.diag 0 = X.diag 0; rw [hX.2, mul_zero]
    | 1 => rfl
    | 2 => rfl
  · match i with
    | 0 => rfl
    | 1 => change (0 : ℝ) • X.offDiag 1 = X.offDiag 1; rw [h1, smul_zero]
    | 2 => change (0 : ℝ) • X.offDiag 2 = X.offDiag 2; rw [h2, smul_zero]

/-- The contraction is continuous in both variables. -/
private lemma continuous_cayleyContraction :
    Continuous fun p : ℝ × puncturedCayleyPlane ↦ cayleyContraction p.1 p.2 := by
  have hv : Continuous fun p : ℝ × puncturedCayleyPlane ↦ (p.2 : Albert) :=
    continuous_subtypeVal.comp continuous_snd
  have hd (i) := (continuous_diag i).comp hv
  have ho (i) := (continuous_offDiag i).comp hv
  have ht : Continuous fun p : ℝ × puncturedCayleyPlane ↦ p.1 := continuous_fst
  have hN : Continuous fun p : ℝ × puncturedCayleyPlane ↦ contrNorm p.1 p.2 :=
    ((ht.pow 2).mul (hd 0)).add (continuous_const.sub (hd 0))
  refine (hN.inv₀ fun p ↦ (contrNorm_pos p.1 p.2.property).ne').smul ?_
  rw [← continuousOn_univ]
  refine continuousOn_albert (fun i ↦ ?_) (fun i ↦ ?_) <;> rw [continuousOn_univ]
  · match i with
    | 0 => exact (ht.pow 2).mul (hd 0)
    | 1 => exact hd 1
    | 2 => exact hd 2
  · match i with
    | 0 => exact ho 0
    | 1 => exact ht.smul (ho 1)
    | 2 => exact ht.smul (ho 2)

/-- **The Cayley plane without the point `E₀` is homotopy equivalent to the line `x₀ = 0`.** -/
noncomputable def puncturedCayleyPlaneHomotopyEquiv :
    ContinuousMap.HomotopyEquiv puncturedCayleyPlane cayleyLine where
  toFun := ⟨fun X ↦ ⟨cayleyContraction 0 X, cayleyContraction_zero_mem X.property⟩,
    (continuous_cayleyContraction.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  invFun := ⟨fun X ↦ ⟨X, X.property.1, by rw [X.property.2]; exact zero_ne_one⟩,
    continuous_subtypeVal.subtype_mk _⟩
  left_inv := ⟨{
    toFun p := ⟨cayleyContraction p.1 p.2, cayleyContraction_mem_punctured _ p.2.property⟩
    continuous_toFun := (continuous_cayleyContraction.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
    map_zero_left _ := rfl
    map_one_left X := Subtype.ext (cayleyContraction_one X) }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl _ using 1
    ext1 X
    exact Subtype.ext (cayleyContraction_of_line X.property).symm

/-! ## A chart, and the connectivity -/

/-- The point with the affine coordinates `(u, v)`. -/
private noncomputable def affinePoint (p : DivisionOctonionReal × DivisionOctonionReal) : Albert :=
  (1 + normSq p.1 + normSq p.2)⁻¹ •
    ⟨![1, normSq p.2, normSq p.1], ![star (p.1 * p.2), p.1, p.2]⟩

/-- The factor of `affinePoint` is positive. -/
private lemma affine_pos (p : DivisionOctonionReal × DivisionOctonionReal) :
    0 < 1 + normSq p.1 + normSq p.2 := by
  have := normSq_nonneg (x := p.1)
  have := normSq_nonneg (x := p.2)
  linarith

/-- `affinePoint` satisfies the equations of the Cayley plane. -/
private lemma affinePoint_mem (p : DivisionOctonionReal × DivisionOctonionReal) :
    affinePoint p ∈ cayleyPlane := by
  obtain ⟨u, v⟩ := p
  have hN := (affine_pos (u, v)).ne'
  rw [mem_cayleyPlane_iff]
  unfold affinePoint
  simp only at hN ⊢
  set N := 1 + normSq u + normSq v with hNdef
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change N⁻¹ * 1 + N⁻¹ * normSq v + N⁻¹ * normSq u = 1
    rw [← mul_add, ← mul_add, show 1 + normSq v + normSq u = N by rw [hNdef]; ring,
      inv_mul_cancel₀ hN]
  · change normSq (N⁻¹ • star (u * v)) = N⁻¹ * normSq v * (N⁻¹ * normSq u)
    rw [normSq_smul, normSq_star, normSq_mul]; ring
  · change normSq (N⁻¹ • u) = N⁻¹ * normSq u * (N⁻¹ * 1)
    rw [normSq_smul]; ring
  · change normSq (N⁻¹ • v) = N⁻¹ * 1 * (N⁻¹ * normSq v)
    rw [normSq_smul]; ring
  · change star ((N⁻¹ • u) * (N⁻¹ • v)) = (N⁻¹ * 1) • N⁻¹ • star (u * v)
    simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, mul_one]
  · change star ((N⁻¹ • v) * (N⁻¹ • star (u * v))) = (N⁻¹ * normSq v) • N⁻¹ • u
    simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul]
    rw [star_mul, star_star, mul_mul_star_right]
    module
  · change star ((N⁻¹ • star (u * v)) * (N⁻¹ • u)) = (N⁻¹ * normSq u) • N⁻¹ • v
    simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul]
    rw [star_mul, star_star, star_mul_mul_left]
    module

/-- A point of the plane with `x₀ ≠ 0` is the point with its affine coordinates. -/
private lemma affinePoint_eq {X : Albert} (hX : X ∈ cayleyPlane) (h0 : X.diag 0 ≠ 0)
    {u v : DivisionOctonionReal} (hu : X.diag 0 • u = X.offDiag 1)
    (hv : X.diag 0 • v = X.offDiag 2) : affinePoint (u, v) = X := by
  obtain ⟨ht, ⟨-, n1, n2⟩, -⟩ := mem_cayleyPlane_iff.1 hX
  rw [← hu, normSq_smul] at n1
  rw [← hv, normSq_smul] at n2
  have e1 : X.diag 0 * normSq u = X.diag 2 := mul_left_cancel₀ h0 (by linear_combination n1)
  have e2 : X.diag 0 * normSq v = X.diag 1 := mul_left_cancel₀ h0 (by linear_combination n2)
  have hN : (1 + normSq u + normSq v)⁻¹ = X.diag 0 :=
    inv_eq_of_mul_eq_one_left (by linear_combination ht + e1 + e2)
  have hpt : affinePoint (u, v) =
      X.diag 0 • ⟨![1, normSq v, normSq u], ![star (u * v), u, v]⟩ := by
    rw [← hN]; rfl
  have hd : (affinePoint (u, v)).diag = X.diag := by
    rw [hpt]
    funext i
    match i with
    | 0 => exact mul_one _
    | 1 => exact e2
    | 2 => exact e1
  refine cayleyPlane_ext (affinePoint_mem _) hX (by rwa [hd]) hd ?_ ?_
  · rw [hpt]; exact hu
  · rw [hpt]; exact hv

/-- The affine chart `x₀ ≠ 0` of the Cayley plane, with values in `𝕆²`. -/
noncomputable def cayleyChart :
    OpenPartialHomeomorph cayleyPlane (DivisionOctonionReal × DivisionOctonionReal) where
  toFun X := ((X.val.diag 0)⁻¹ • X.val.offDiag 1, (X.val.diag 0)⁻¹ • X.val.offDiag 2)
  invFun p := ⟨affinePoint p, affinePoint_mem p⟩
  source := {X | X.val.diag 0 ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := by
    change (1 + normSq p.1 + normSq p.2)⁻¹ * 1 ≠ 0
    have := (affine_pos p).ne'
    simpa using this
  left_inv' X hX := by
    have h0 : X.val.diag 0 ≠ 0 := hX
    exact Subtype.ext (affinePoint_eq X.property h0 (smul_inv_smul₀ h0 _) (smul_inv_smul₀ h0 _))
  right_inv' p _ := by
    have hN := (affine_pos p).ne'
    refine Prod.ext ?_ ?_
    · change ((1 + normSq p.1 + normSq p.2)⁻¹ * 1)⁻¹ • (1 + normSq p.1 + normSq p.2)⁻¹ • p.1 = p.1
      rw [mul_one, inv_inv, smul_inv_smul₀ hN]
    · change ((1 + normSq p.1 + normSq p.2)⁻¹ * 1)⁻¹ • (1 + normSq p.1 + normSq p.2)⁻¹ • p.2 = p.2
      rw [mul_one, inv_inv, smul_inv_smul₀ hN]
  open_source := isOpen_ne.preimage ((continuous_diag 0).comp continuous_subtypeVal)
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hd := (continuous_diag 0).comp (continuous_subtypeVal (p := (· ∈ cayleyPlane)))
    have ho (i) := (continuous_offDiag i).comp (continuous_subtypeVal (p := (· ∈ cayleyPlane)))
    have hi : ContinuousOn (fun X : cayleyPlane ↦ (X.val.diag 0)⁻¹) {X | X.val.diag 0 ≠ 0} :=
      hd.continuousOn.inv₀ fun _ h ↦ h
    exact (hi.smul (ho 1).continuousOn).prodMk (hi.smul (ho 2).continuousOn)
  continuousOn_invFun := by
    rw [continuousOn_univ]
    refine Continuous.subtype_mk ?_ _
    have hn {f : DivisionOctonionReal × DivisionOctonionReal → DivisionOctonionReal}
        (hf : Continuous f) : Continuous fun p ↦ normSq (f p) :=
      ((continuous_norm.comp hf).pow 2).congr fun p ↦ norm_sq_eq_normSq (f p)
    have h1 := hn continuous_fst
    have h2 := hn continuous_snd
    refine (((continuous_const.add h1).add h2).inv₀ fun p ↦ (affine_pos p).ne').smul ?_
    rw [← continuousOn_univ]
    refine continuousOn_albert (fun i ↦ ?_) (fun i ↦ ?_) <;> rw [continuousOn_univ]
    · match i with
      | 0 => exact continuous_const
      | 1 => exact h2
      | 2 => exact h1
    · match i with
      | 0 => exact (contDiff_star (n := 0)).continuous.comp (continuous_fst.mul continuous_snd)
      | 1 => exact continuous_fst
      | 2 => exact continuous_snd

/-- `πₖ` of the Cayley plane without a point vanishes for `k < 8`: an element of `F₄` moves the
point to `E₀`. -/
lemma subsingleton_pi_cayleyPlane_compl {k : ℕ} (hk : k < 8) (p : cayleyPlane)
    (x : ({p}ᶜ : Set cayleyPlane)) : Subsingleton (π_ k ({p}ᶜ : Set cayleyPlane) x) := by
  obtain ⟨g, hg⟩ := exists_smul_albE0 p.property
  have hgi : g⁻¹ • (p : Albert) = albE0 := by rw [← hg, inv_smul_smul]
  let e : ({p}ᶜ : Set cayleyPlane) ≃ₜ puncturedCayleyPlane :=
    { toFun X := ⟨g⁻¹ • (X.val.val : Albert), smul_mem_cayleyPlane _ X.val.property,
        fun h ↦ X.property <| by
        have h1 := eq_albE0 (smul_mem_cayleyPlane _ X.val.property) h
        rw [← hgi] at h1
        exact Subtype.ext (smul_left_cancel _ h1)⟩
      invFun X := ⟨⟨g • (X.val : Albert), smul_mem_cayleyPlane _ X.property.1⟩,
        fun h ↦ X.property.2 <| by
        have h1 : g • (X.val : Albert) = g • albE0 := (congrArg Subtype.val h).trans hg.symm
        rw [smul_left_cancel _ h1]
        rfl⟩
      left_inv X := Subtype.ext (Subtype.ext (smul_inv_smul g _))
      right_inv X := Subtype.ext (inv_smul_smul g _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 := subsingleton_pi_cayleyLine hk (puncturedCayleyPlaneHomotopyEquiv.toFun (e x))
  have h2 : Subsingleton (π_ k puncturedCayleyPlane (e x)) :=
    (HomotopyGroup.equivOfHomotopyEquiv puncturedCayleyPlaneHomotopyEquiv (e x)).subsingleton
  exact (HomotopyGroup.homeomorphEquiv e x).subsingleton

/-- `F₄` acts on the Cayley plane by homeomorphisms. -/
noncomputable def cayleyPlaneHomeomorph (g : F4) : cayleyPlane ≃ₜ cayleyPlane where
  toFun X := ⟨g • (X : Albert), smul_mem_cayleyPlane g X.property⟩
  invFun X := ⟨g⁻¹ • (X : Albert), smul_mem_cayleyPlane _ X.property⟩
  left_inv X := Subtype.ext (inv_smul_smul g _)
  right_inv X := Subtype.ext (smul_inv_smul g _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The Cayley plane is `7`-connected**: `πₖ(𝕆P²) = 0` for `k < 8`.

Proof: a loop of dimension `k < 16` at `E₁` can be moved off a point of the chart `𝕆²`, which does
not contain `E₁`; the plane without that point is homotopy equivalent to `S⁸`. The other base
points follow by transitivity. -/
theorem subsingleton_pi_cayleyPlane {k : ℕ} (hk : k < 8) (x : cayleyPlane) :
    Subsingleton (π_ k cayleyPlane x) := by
  have h1 : Subsingleton (π_ k cayleyPlane ⟨albE1, albE1_mem⟩) := by
    refine subsingleton_pi_of_compl_singleton cayleyChart rfl ?_ (fun h ↦ h rfl)
      fun p _ hp ↦ subsingleton_pi_cayleyPlane_compl hk p _
    rw [Module.finrank_prod, DivisionOctonionReal.finrank_eq_eight]
    omega
  obtain ⟨g, hg⟩ := exists_smul_albE0 x.property
  obtain ⟨h, hh⟩ := exists_smul_albE0 albE1_mem
  have hx : cayleyPlaneHomeomorph (h * g⁻¹) x = ⟨albE1, albE1_mem⟩ := Subtype.ext <| by
    change (h * g⁻¹) • (x : Albert) = albE1
    rw [mul_smul, ← hg, inv_smul_smul, hh]
  have h2 : Subsingleton (π_ k cayleyPlane (cayleyPlaneHomeomorph (h * g⁻¹) x)) := by
    rw [hx]; exact h1
  exact (HomotopyGroup.homeomorphEquiv (cayleyPlaneHomeomorph (h * g⁻¹)) x).subsingleton

end AtlasOfSpheres
