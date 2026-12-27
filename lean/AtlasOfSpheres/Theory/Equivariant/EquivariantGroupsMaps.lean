import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsValues

/-!
# The maps out of the homotopy groups of `SU(n)` and `Sp(n)` with involution

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the maps of the atlases `c2_su`
and `c2_sp` (SPEC §13.57).

*Fixed points.* The fixed group of $`\operatorname{SU}(n)` is $`\operatorname{SO}(n)`, so evaluation
at the south pole of $`S^{b\sigma}` is a map
$`\pi^{C_2}_{a,b}(\operatorname{SU}(n)) \to \pi_{a-b}(\operatorname{SO}(n))` (`c2SUFixed`). The
fixed group of $`\operatorname{Sp}(n)` is $`\operatorname{U}(n)`, and
$`\pi_i(\operatorname{U}(n)) \cong \pi_i(\operatorname{SU}(n))` for $`i \ge 2` (`c2SpFixed`).

*First column.* $`A \mapsto A e_0` is a based equivariant map from $`\operatorname{SU}(n)` to the
unit sphere of $`\mathbb{C}^n` with complex conjugation, which is $`S^{(n-1)+n\sigma}`, and from
$`\operatorname{Sp}(n)` to the unit sphere of $`\mathbb{H}^n` with conjugation by $`i`, which is
$`S^{(2n-1)+2n\sigma}` (`c2EvalSU`, `c2EvalSp`).

## Main results

* `bijective_c2SUFixed`: the fixed-point map is bijective for $`b = 0` and for $`a \le 2`.
* `surjective_c2SUFixed`: it is onto for $`a \le 3`.
* `bijective_uToSU`: $`\pi_i(\operatorname{U}(n)) \cong \pi_i(\operatorname{SU}(n))` for
  $`i \ge 2`.
* `bijective_c2SpFixed`: the fixed-point map of $`\operatorname{Sp}(n)` is bijective for $`b = 0`
  and $`a \ge 2`.
* `bijective_c2EvalSU_two`: $`\operatorname{SU}(2)` is $`S^{1+2\sigma}`.
* `bijective_c2EvalSp_one`: $`\operatorname{Sp}(1)` is $`S^{1+2\sigma}`.

The inputs: $`\operatorname{SU}(n)` is $`2`-connected (`subsingleton_pi_su`), $`\pi_i(S^1) = 0`
for $`i \ge 2`, and the first column is bijective for these two groups (TauCeti).

*Generality.* `splitCoords` and `unitaryRepEval` are stated over a normed division algebra with
coordinates that split into a sign part and a trivial part; $`\mathbb{C}` and $`\mathbb{H}` are the
instances.

No source was read for this file.
-/

namespace AtlasOfSpheres

open MulAction Topology TauCeti Metric
open scoped Quaternion Topology.Homotopy

/-! ## Composition with an equivariant map of the target -/

namespace BasedEquivariantMaps

variable {G Y X X' : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}

/-- Composition with a based equivariant map $`f : X \to X'` of the target. -/
def postcomp (f : C(X, X')) (h₀ : f x₀ = x₀') (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    C(BasedEquivariantMaps G Y y₀ X x₀, BasedEquivariantMaps G Y y₀ X' x₀') where
  toFun φ := ⟨f.comp φ.1, (congrArg f φ.2.1).trans h₀,
    fun g y ↦ (congrArg f (φ.2.2 g y)).trans (hf g _)⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtypeVal).subtype_mk _

/-- Composition with an equivariant homeomorphism is a homeomorphism. -/
def postcompHomeomorph (f : X ≃ₜ X') (h₀ : f x₀ = x₀') (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    BasedEquivariantMaps G Y y₀ X x₀ ≃ₜ BasedEquivariantMaps G Y y₀ X' x₀' where
  toFun := postcomp ⟨f, f.continuous⟩ h₀ hf
  invFun := postcomp ⟨f.symm, f.symm.continuous⟩ (f.symm_apply_eq.2 h₀.symm)
    fun g x ↦ f.symm_apply_eq.2 (by simp [hf])
  left_inv φ := Subtype.ext (ContinuousMap.ext fun y ↦ f.symm_apply_apply _)
  right_inv φ := Subtype.ext (ContinuousMap.ext fun y ↦ f.apply_symm_apply _)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- Composition with the constant map at the base point is constant. -/
lemma postcomp_const (f : C(X, X')) (h₀ : f x₀ = x₀') (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hx : x₀ ∈ fixedPoints G X) (hx' : x₀' ∈ fixedPoints G X') :
    postcomp (y₀ := y₀) f h₀ hf (const hx) = const hx' :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ h₀)

end BasedEquivariantMaps

namespace GroupInvolution

variable {G : Type*} [Group G] [TopologicalSpace G] (θ : GroupInvolution G) {m q : ℕ}

/-- A map from $`G` to a representation sphere that exchanges `θ` and the action of $`-1` is
equivariant. -/
lemma map_smul_of_neg_one (f : C(θ.Space, RepSphere m q))
    (hf : ∀ g : G, f (θ.toHom g) = (-1 : C₂) • f g) (u : C₂) (g : θ.Space) :
    f (u • g) = u • f g := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [θ.neg_one_smul_eq]; exact hf g

/-- The map $`\pi^{C_2}_{a,b}(G) \to \pi^{C_2}_{a,b}(S^{p,q})` of a based map
$`G \to S^{p,q}` that exchanges the involution and the action of $`-1`. -/
noncomputable def piMap {p : ℕ} (f : C(θ.Space, RepSphere (p - q) q))
    (h₁ : f 1 = RepSphere.pt (p - q) q)
    (hf : ∀ g : G, f (θ.toHom g) = (-1 : C₂) • f g) (a b : ℕ) : θ.C2GroupPi a b → C2Pi p q a b :=
  HomotopyGroup.map (BasedEquivariantMaps.postcomp f h₁ (θ.map_smul_of_neg_one f hf))
    (BasedEquivariantMaps.postcomp_const f h₁ _ _ RepSphere.pt_mem_fixedPoints)

/-- For a bijective map from a compact group, `piMap` is bijective. -/
theorem bijective_piMap [CompactSpace G] {p : ℕ} (f : C(θ.Space, RepSphere (p - q) q))
    (hbij : Function.Bijective f) (h₁ : f 1 = RepSphere.pt (p - q) q)
    (hf : ∀ g : G, f (θ.toHom g) = (-1 : C₂) • f g) (a b : ℕ) :
    Function.Bijective (θ.piMap f h₁ hf a b) := by
  have : CompactSpace θ.Space := inferInstanceAs (CompactSpace G)
  have : T2Space (RepSphere (p - q) q) :=
    inferInstanceAs (T2Space (sphere (0 : RepSpace (p - q) q) 1))
  let e : θ.Space ≃ₜ RepSphere (p - q) q :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) f.continuous
  exact (HomotopyGroup.homeomorphEquivOfEq (N := Fin (a - b))
    (BasedEquivariantMaps.postcompHomeomorph (y₀ := RepSphere.pt 0 b) e h₁
      (θ.map_smul_of_neg_one f hf))
    (BasedEquivariantMaps.postcomp_const f h₁ (θ.map_smul_of_neg_one f hf) θ.one_mem_fixedPoints
      RepSphere.pt_mem_fixedPoints)).bijective

/-- Evaluation at the south pole is onto $`\pi_{a-b}(G^{C_2})` if $`b = 0` or $`\pi_j(G) = 0` for
$`j < a`. -/
theorem surjective_c2GroupFixed {a b : ℕ} (hb : b ≤ a)
    (h : b = 0 ∨ ∀ j, j < a → ∀ x : G, Subsingleton (π_ j G x)) :
    Function.Surjective (HomotopyGroup.map (N := Fin (a - b)) (evalSouth θ.Space 1 b)
      (x := BasedEquivariantMaps.const θ.one_mem_fixedPoints) (y := θ.fixedOne) rfl) :=
  (cubeLifting_evalSouth θ.one_mem_fixedPoints b
    (h.imp id fun h j hj ↦ h j (by omega))).surjective_map rfl

end GroupInvolution

/-! ## The fixed points of `SU(n)` -/

/-- $`\operatorname{SO}(n)` is the fixed group of $`\operatorname{SU}(n)`, as a space. -/
noncomputable def soFixedHomeomorph (n : ℕ) : SO n ≃ₜ fixedPoints C₂ (suInvolution n).Space :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_soToFixed n))
    (soToFixed n).continuous

/-- The fixed-point map
$`\pi^{C_2}_{a,b}(\operatorname{SU}(n)) \to \pi_{a-b}(\operatorname{SO}(n))`: evaluation at the
south pole of $`S^{b\sigma}`, read in $`\operatorname{SU}(n)^{C_2} = \operatorname{SO}(n)`. The map
of the atlas map `fixed_points_c2su`. -/
noncomputable def c2SUFixed (n a b : ℕ) : C2SUPi n a b → SOPi n (a - b) :=
  (HomotopyGroup.homeomorphEquivOfEq (N := Fin (a - b)) (soFixedHomeomorph n)
      (soToFixed_one n)).symm ∘
    HomotopyGroup.map (N := Fin (a - b)) (evalSouth (suInvolution n).Space 1 b)
      (x := BasedEquivariantMaps.const (suInvolution n).one_mem_fixedPoints)
      (y := (suInvolution n).fixedOne) rfl

/-- *The fixed-point map of $`\operatorname{SU}(n)` is bijective* for $`b = 0` and for
$`a \le 2`. -/
theorem bijective_c2SUFixed {n a b : ℕ} (hn : 1 ≤ n) (hb : b ≤ a) (h : b = 0 ∨ a ≤ 2) :
    Function.Bijective (c2SUFixed n a b) :=
  (Equiv.bijective _).comp ((suInvolution n).bijective_c2GroupFixed hb
    (h.imp id fun h _ hj x ↦ subsingleton_pi_su hn (by omega) x))

/-- *The fixed-point map of $`\operatorname{SU}(n)` is onto* for $`a \le 3`. -/
theorem surjective_c2SUFixed {n a b : ℕ} (hn : 1 ≤ n) (hb : b ≤ a) (h : a ≤ 3) :
    Function.Surjective (c2SUFixed n a b) :=
  (Equiv.surjective _).comp ((suInvolution n).surjective_c2GroupFixed hb
    (.inr fun _ hj x ↦ subsingleton_pi_su hn (by omega) x))

/-! ## The fixed points of `Sp(n)` -/

/-- If $`x \in X` can be recovered continuously from $`f(x)` and $`g(x)`, and $`\pi_N` of the
target of `g` is trivial, then `f` is injective on $`\pi_N`. -/
theorem injective_homotopyGroupMap_of_section {N X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] (f : C(X, A)) (g : C(X, B)) (m : C(A × B, X))
    (hm : ∀ x, m (f x, g x) = x) {x : X} [hB : Subsingleton (HomotopyGroup N B (g x))] :
    Function.Injective (HomotopyGroup.map (N := N) f (rfl : f x = f x)) := by
  intro p p' h
  induction p using Quotient.inductionOn with | h γ => ?_
  induction p' using Quotient.inductionOn with | h γ' => ?_
  obtain ⟨F⟩ : ContinuousMap.HomotopicRel (f.comp γ.1) (f.comp γ'.1) (Cube.boundary N) :=
    Quotient.exact h
  obtain ⟨F'⟩ : ContinuousMap.HomotopicRel (g.comp γ.1) (g.comp γ'.1) (Cube.boundary N) :=
    Quotient.exact (hB.elim (HomotopyGroup.map (N := N) g rfl ⟦γ⟧)
      (HomotopyGroup.map (N := N) g rfl ⟦γ'⟧))
  refine Quotient.sound ?_
  have H := (ContinuousMap.HomotopyRel.prod F F').compContinuousMap m
  have h₀ (δ : Ω^ N X x) : m.comp ((f.comp δ.1).prodMk (g.comp δ.1)) = δ.1 :=
    ContinuousMap.ext fun t ↦ hm _
  rw [h₀, h₀] at H
  exact ⟨H⟩

section Retraction

open Matrix

/-- The diagonal unitary matrix with first entry `z` and the other entries $`1`. -/
def diagU (n : ℕ) : C(unitary ℂ, UnitaryU n) where
  toFun z := ⟨diagonal fun i ↦ if i.val = 0 then (z : ℂ) else 1, by
    have h : (starRingEnd ℂ) (z : ℂ) * z = 1 := (Unitary.mem_iff.1 z.2).1
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg _ (funext fun i ↦ ?_)
      by_cases hi : i.val = 0 <;> simp [hi, h]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i ↦ ?_)) _
    by_cases hi : i.val = 0
    · simpa [hi] using continuous_subtypeVal
    · simpa [hi] using continuous_const

/-- The determinant of a unitary matrix. -/
def detU (n : ℕ) : C(UnitaryU n, unitary ℂ) where
  toFun A := ⟨A.1.det, det_of_mem_unitary A.2⟩
  continuous_toFun := (continuous_subtypeVal.matrix_det).subtype_mk _

lemma detU_diagU {n : ℕ} (hn : 0 < n) (z : unitary ℂ) : (diagU n z).1.det = z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine (det_diagonal).trans ?_
  rw [Fin.prod_univ_succ]
  simp

/-- Two diagonal matrices with inverse first entries are inverse. -/
lemma diagU_star_mul {n : ℕ} (z : unitary ℂ) : diagU n (star z) * diagU n z = 1 := by
  refine Subtype.ext ((diagonal_mul_diagonal _ _).trans ?_)
  refine Eq.trans (congrArg _ (funext fun i ↦ ?_)) diagonal_one
  by_cases hi : i.val = 0
  · simpa [hi] using (Unitary.mem_iff.1 z.2).1
  · simp [hi]

/-- The determinant of $`A \cdot d(\overline{\det A})` is $`1`. -/
lemma det_mul_diagU {n : ℕ} (A : UnitaryU n) :
    (A.1 * (diagU n (star (detU n A))).1).det = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact det_isEmpty
  · rw [det_mul, detU_diagU hn]
    exact (Unitary.mem_iff.1 (detU n A).2).2

/-- The retraction $`\operatorname{U}(n) \to \operatorname{SU}(n)`, which divides the first column
by the determinant. -/
def uToSU (n : ℕ) : C(UnitaryU n, SU n) where
  toFun A := ⟨A.1 * (diagU n (star (detU n A))).1, mem_specialUnitaryGroup_iff.2
    ⟨(A * diagU n (star (detU n A))).2, det_mul_diagU A⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtypeVal.mul ?_) _
    exact continuous_subtypeVal.comp
      ((diagU n).continuous.comp (continuous_star.comp (detU n).continuous))

/-- The inclusion $`\operatorname{SU}(n) \to \operatorname{U}(n)`. -/
def suToU (n : ℕ) : C(SU n, UnitaryU n) :=
  ⟨Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup,
    TauCeti.continuous_inclusion_specialUnitaryGroup⟩

lemma diagU_one (n : ℕ) : diagU n 1 = 1 :=
  Subtype.ext (Eq.trans (congrArg diagonal (funext fun i ↦ by simp)) diagonal_one)

/-- `uToSU` is a retraction. -/
lemma uToSU_suToU {n : ℕ} (A : SU n) : uToSU n (suToU n A) = A := by
  have h : detU n (suToU n A) = 1 := Subtype.ext (mem_specialUnitaryGroup_iff.1 A.2).2
  refine Subtype.ext ?_
  change A.1 * (diagU n (star (detU n (suToU n A)))).1 = A.1
  rw [h, star_one, diagU_one]
  exact mul_one _

lemma uToSU_one (n : ℕ) : uToSU n 1 = 1 :=
  (congrArg _ (show (1 : UnitaryU n) = suToU n 1 from rfl)).trans (uToSU_suToU 1)

/-- $`\pi_i` of the circle group is trivial for $`i \ge 2`. -/
theorem subsingleton_pi_unitary {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (HomotopyGroup (Fin i) (unitary ℂ) 1) := by
  have : NeZero i := ⟨by omega⟩
  obtain ⟨e⟩ := spherePi_one_unit (i := i) hi
  have : Subsingleton (SpherePi 1 i) := (Additive.ofMul.trans e.toEquiv).subsingleton
  have h1 : Subsingleton (HomotopyGroup (Fin i) (UnitaryU 1) 1) :=
    (bijective_evalU_one i).1.subsingleton
  have hb : Function.Bijective (detU 1) := by
    refine ⟨fun A B h ↦ Subtype.ext (Matrix.ext fun j k ↦ ?_), fun z ↦
      ⟨diagU 1 z, Subtype.ext (detU_diagU one_pos z)⟩⟩
    have h' := congrArg Subtype.val h
    change A.1.det = B.1.det at h'
    rw [det_fin_one, det_fin_one] at h'
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0, h']
  exact (bijective_homotopyGroupMap (N := Fin i) (detU 1) hb (x := 1) (y := 1)
    (Subtype.ext det_one)).2.subsingleton

/-- *$`\pi_i(\operatorname{U}(n)) \cong \pi_i(\operatorname{SU}(n))`* for $`i \ge 2`: the map of
the retraction, inverse to that of the inclusion. -/
theorem bijective_uToSU (n : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (uToSU n) (uToSU_one n)) := by
  have hd : detU n 1 = 1 := Subtype.ext det_one
  constructor
  · have : Subsingleton (HomotopyGroup (Fin i) (unitary ℂ) (detU n 1)) := by
      rw [hd]; exact subsingleton_pi_unitary hi
    have key := injective_homotopyGroupMap_of_section (N := Fin i) (uToSU n) (detU n)
      ⟨fun p ↦ suToU n p.1 * diagU n p.2,
        ((suToU n).continuous.comp continuous_fst).mul
          ((diagU n).continuous.comp continuous_snd)⟩ (x := 1) fun A ↦ by
        change A * diagU n (star (detU n A)) * diagU n (detU n A) = A
        rw [mul_assoc, diagU_star_mul, mul_one]
    have aux (y : SU n) (h : uToSU n 1 = y) :
        Function.Injective (HomotopyGroup.map (N := Fin i) (uToSU n) h) := by
      subst h; exact key
    exact aux _ _
  · exact Function.RightInverse.surjective
      (g := HomotopyGroup.map (N := Fin i) (suToU n) (x := 1) (y := 1) rfl)
      fun a ↦ HomotopyGroup.map_map_of_comp_eq_id _ _ _ _
        (show (uToSU n).comp (suToU n) = .id _ from ContinuousMap.ext uToSU_suToU) a

end Retraction

/-- $`\operatorname{U}(n)` is the fixed group of $`\operatorname{Sp}(n)`, as a space. -/
noncomputable def uFixedHomeomorph (n : ℕ) :
    UnitaryU n ≃ₜ fixedPoints C₂ (spInvolution n).Space :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_uToFixed n))
    (uToFixed n).continuous

/-- The fixed-point map
$`\pi^{C_2}_{a,b}(\operatorname{Sp}(n)) \to \pi_{a-b}(\operatorname{SU}(n))`: evaluation at the
south pole of $`S^{b\sigma}`, read in $`\operatorname{Sp}(n)^{C_2} = \operatorname{U}(n)`, and the
retraction $`\operatorname{U}(n) \to \operatorname{SU}(n)`. For $`a - b \ge 2` the last step is the
isomorphism $`\pi_{a-b}(\operatorname{U}(n)) \cong \pi_{a-b}(\operatorname{SU}(n))`
(`bijective_uToSU`); for $`a - b = 1` it loses $`\pi_1(\operatorname{U}(n)) = \mathbb{Z}`. The map
of the atlas map `fixed_points_c2sp`. -/
noncomputable def c2SpFixed (n a b : ℕ) : C2SpPi n a b → SUPi n (a - b) :=
  HomotopyGroup.map (N := Fin (a - b)) (uToSU n) (uToSU_one n) ∘
    (HomotopyGroup.homeomorphEquivOfEq (N := Fin (a - b)) (uFixedHomeomorph n)
        (uToFixed_one n)).symm ∘
      HomotopyGroup.map (N := Fin (a - b)) (evalSouth (spInvolution n).Space 1 b)
        (x := BasedEquivariantMaps.const (spInvolution n).one_mem_fixedPoints)
        (y := (spInvolution n).fixedOne) rfl

/-- *The fixed-point map of $`\operatorname{Sp}(n)` is bijective* for $`b = 0` and
$`a \ge 2`. -/
theorem bijective_c2SpFixed {n a : ℕ} (ha : 2 ≤ a) : Function.Bijective (c2SpFixed n a 0) :=
  (bijective_uToSU n ha).comp ((Equiv.bijective _).comp
    ((spInvolution n).bijective_c2GroupFixed (Nat.zero_le a) (.inl rfl)))

/-! ## The first column -/

section Coordinates

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {n u v q m : ℕ}

/-- $`K^n \cong \mathbb{R}^{q\sigma} \oplus \mathbb{R}^{m+1}` from an isometry
$`K \cong \mathbb{R}^{u\sigma} \oplus \mathbb{R}^v`; in the trivial part the first entry of $`K^n`
is last. -/
noncomputable def splitCoords (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hq : n * u = q)
    (hm : n * v = m + 1) : PiLp 2 (fun _ : Fin n ↦ K) ≃ₗᵢ[ℝ] RepSpace m q :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ c).trans <|
    (LinearIsometryEquiv.piLpCurry ℝ 2 fun (_ : Fin n) (_ : Fin u ⊕ Fin v) ↦ ℝ).symm.trans <|
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodSumDistrib _ _ _).trans
          (Equiv.sumCongr (finProdFinEquiv.trans (finCongr hq))
            ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans
              (finProdFinEquiv.trans (finCongr hm))))))

/-- The sign coordinates of `splitCoords`. -/
lemma splitCoords_inl (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hq : n * u = q)
    (hm : n * v = m + 1) (x : PiLp 2 fun _ : Fin n ↦ K) (i : Fin n) (j : Fin u) :
    splitCoords c hq hm x (.inl (finCongr hq (finProdFinEquiv (i, j)))) = c (x i) (.inl j) := by
  simp [splitCoords, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Sigma.uncurry]

/-- The trivial coordinates of `splitCoords`. -/
lemma splitCoords_inr (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hq : n * u = q)
    (hm : n * v = m + 1) (x : PiLp 2 fun _ : Fin n ↦ K) (i : Fin n) (j : Fin v) :
    splitCoords c hq hm x (.inr (finCongr hm (finProdFinEquiv (Fin.rev i, j)))) =
      c (x i) (.inr j) := by
  simp [splitCoords, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Sigma.uncurry]

/-- Every sign coordinate is one of an entry. -/
lemma exists_inl_eq (hq : n * u = q) (k : Fin q) :
    ∃ (i : Fin n) (j : Fin u), k = finCongr hq (finProdFinEquiv (i, j)) := by
  obtain ⟨⟨i, j⟩, h⟩ := (finProdFinEquiv.trans (finCongr hq)).surjective k
  exact ⟨i, j, h.symm⟩

/-- Every trivial coordinate is one of an entry. -/
lemma exists_inr_eq (hm : n * v = m + 1) (k : Fin (m + 1)) :
    ∃ (i : Fin n) (j : Fin v), k = finCongr hm (finProdFinEquiv (Fin.rev i, j)) := by
  obtain ⟨⟨i, j⟩, h⟩ := ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr hm))).surjective k
  exact ⟨i, j, h.symm⟩

/-- An involution of $`K` that is $`-1` on the sign coordinates and $`1` on the others becomes the
action of $`-1`. -/
lemma splitCoords_involution (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hq : n * u = q)
    (hm : n * v = m + 1) (τ : K → K) (hl : ∀ z j, c (τ z) (.inl j) = -c z (.inl j))
    (hr : ∀ z j, c (τ z) (.inr j) = c z (.inr j)) (x : PiLp 2 fun _ : Fin n ↦ K) :
    splitCoords c hq hm (WithLp.toLp 2 fun i ↦ τ (x i)) =
      signInvolution m q (splitCoords c hq hm x) := by
  ext k
  rcases k with k | k
  · obtain ⟨i, j, rfl⟩ := exists_inl_eq hq k
    rw [signInvolution_inl, splitCoords_inl, splitCoords_inl, hl]
  · obtain ⟨i, j, rfl⟩ := exists_inr_eq hm k
    rw [signInvolution_inr, splitCoords_inr, splitCoords_inr, hr]

/-- The first basis vector goes to the last one, if $`1` does in $`K`. -/
lemma splitCoords_single {v' : ℕ} (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin (v' + 1))) {e : K}
    (hc : c e = EuclideanSpace.single (.inr (Fin.last v')) 1) (hq : n * u = q)
    (hm : n * (v' + 1) = m + 1) (hn : 0 < n) :
    splitCoords c hq hm (WithLp.toLp 2 (Pi.single ⟨0, hn⟩ e)) =
      EuclideanSpace.single (.inr (Fin.last m)) 1 := by
  have hl : Fin.last m = finCongr hm (finProdFinEquiv (Fin.rev ⟨0, hn⟩, Fin.last v')) := by
    ext
    have : (v' + 1) * n = (v' + 1) * (n - 1) + (v' + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    simp only [Fin.val_last, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.val_rev,
      Nat.zero_add]
    rw [Nat.mul_comm] at hm
    omega
  ext k
  rcases k with k | k
  · obtain ⟨i, j, rfl⟩ := exists_inl_eq hq k
    rw [splitCoords_inl]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [hc]
    · simp [hi]
  · obtain ⟨i, j, rfl⟩ := exists_inr_eq hm k
    rw [splitCoords_inr, hl]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [hc, PiLp.single_apply]
    · simp [hi]

/-- The unit sphere of $`K^n` is the representation sphere $`S^{m + q\sigma}`. -/
noncomputable def splitSphere (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hq : n * u = q)
    (hm : n * v = m + 1) : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1 ≃ₜ RepSphere m q :=
  ((splitCoords c hq hm).toHomeomorph.subtype fun x ↦ by simp).trans
    RepSphere.homeomorphSphere.symm

end Coordinates

section Column

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]
  {n u v q m : ℕ}

/-- *The first column* $`A \mapsto A e_0` of a unitary matrix, as a point of
$`S^{m + q\sigma}`. -/
noncomputable def unitaryRepEval (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hn : 0 < n)
    (hq : n * u = q) (hm : n * v = m + 1) :
    C(unitary (Matrix (Fin n) (Fin n) K), RepSphere m q) where
  toFun A := splitSphere c hq hm
    (TauCeti.unitarySphereHomeomorph A ⟨WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1), by simp⟩)
  continuous_toFun := (splitSphere c hq hm).continuous.comp
    (TauCeti.continuous_unitarySphereHomeomorph_apply _)

/-- The vector of the first column. -/
lemma coe_unitaryRepEval (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hn : 0 < n)
    (hq : n * u = q) (hm : n * v = m + 1) (A : unitary (Matrix (Fin n) (Fin n) K)) :
    (RepSphere.toSphere (unitaryRepEval c hn hq hm A) : RepSpace m q) =
      splitCoords c hq hm (WithLp.toLp 2 fun i ↦ A.1 i ⟨0, hn⟩) := by
  change splitCoords c hq hm (WithLp.toLp 2 (A.1.mulVec (Pi.single ⟨0, hn⟩ 1))) = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- The identity matrix goes to the base point. -/
lemma unitaryRepEval_one {v' : ℕ} (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin (v' + 1)))
    (hc : c 1 = EuclideanSpace.single (.inr (Fin.last v')) 1) (hn : 0 < n) (hq : n * u = q)
    (hm : n * (v' + 1) = m + 1) : unitaryRepEval c hn hq hm 1 = RepSphere.pt m q := by
  refine RepSphere.ext ?_
  change splitCoords c hq hm (WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) K).mulVec _)) = _
  rw [Matrix.one_mulVec, splitCoords_single c hc hq hm hn]
  rfl

/-- A matrix with the involution applied to its entries goes to the image under $`-1`. -/
lemma unitaryRepEval_involution (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin u ⊕ Fin v)) (hn : 0 < n)
    (hq : n * u = q) (hm : n * v = m + 1) (τ : K → K)
    (hl : ∀ z j, c (τ z) (.inl j) = -c z (.inl j)) (hr : ∀ z j, c (τ z) (.inr j) = c z (.inr j))
    {A B : unitary (Matrix (Fin n) (Fin n) K)} (hB : ∀ i j, B.1 i j = τ (A.1 i j)) :
    unitaryRepEval c hn hq hm B = (-1 : C₂) • unitaryRepEval c hn hq hm A := by
  refine RepSphere.ext ?_
  have hs : signRep m q (-1) = signInvolution m q := by simp [signRep]
  rw [RepSphere.toSphere_smul, hs, coe_unitaryRepEval, coe_unitaryRepEval,
    ← splitCoords_involution c hq hm τ hl hr]
  exact congrArg (fun f ↦ splitCoords c hq hm (WithLp.toLp 2 f)) (funext fun i ↦ hB i _)

end Column

/-- $`\mathbb{C} \cong \mathbb{R}^\sigma \oplus \mathbb{R}`: the imaginary and the real part. -/
noncomputable def splitComplex : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  Complex.orthonormalBasisOneI.repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fin.revPerm.trans (finSumFinEquiv (m := 1) (n := 1)).symm))

/-- $`\mathbb{H} \cong \mathbb{R}^{2\sigma} \oplus \mathbb{R}^2`: the coordinates of $`k`, $`j` and
of $`i`, $`1`. -/
noncomputable def splitQuaternion : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  Quaternion.linearIsometryEquivTuple.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fin.revPerm.trans (finSumFinEquiv (m := 2) (n := 2)).symm))

lemma splitComplex_inl (z : ℂ) (j : Fin 1) : splitComplex z (.inl j) = z.im := by
  fin_cases j
  simp [splitComplex, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Complex.orthonormalBasisOneI, finSumFinEquiv, Fin.rev]

lemma splitComplex_inr (z : ℂ) (j : Fin 1) : splitComplex z (.inr j) = z.re := by
  fin_cases j
  simp [splitComplex, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Complex.orthonormalBasisOneI, finSumFinEquiv, Fin.rev]

lemma splitQuaternion_inl (z : ℍ[ℝ]) (j : Fin 2) :
    splitQuaternion z (.inl j) = ![z.imK, z.imJ] j := by
  fin_cases j <;>
    simp [splitQuaternion, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      finSumFinEquiv, Fin.rev]

lemma splitQuaternion_inr (z : ℍ[ℝ]) (j : Fin 2) :
    splitQuaternion z (.inr j) = ![z.imI, z.re] j := by
  fin_cases j <;>
    simp [splitQuaternion, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      finSumFinEquiv, Fin.rev]

lemma splitComplex_one : splitComplex 1 = EuclideanSpace.single (.inr (Fin.last 0)) 1 := by
  ext k
  rcases k with j | j
  · simp [splitComplex_inl]
  · fin_cases j; simp [splitComplex_inr]

lemma splitQuaternion_one : splitQuaternion 1 = EuclideanSpace.single (.inr (Fin.last 1)) 1 := by
  ext k
  rcases k with j | j
  · fin_cases j <;> simp [splitQuaternion_inl]
  · fin_cases j <;> simp [splitQuaternion_inr]

/-- The first column $`\operatorname{SU}(n) \to S^{(n-1)+n\sigma}`. -/
noncomputable def suRepEval {n m : ℕ} (hn : 0 < n) (hm : n = m + 1) : C(SU n, RepSphere m n) :=
  (unitaryRepEval splitComplex hn (mul_one n) ((mul_one n).trans hm)).comp
    ⟨Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup,
      TauCeti.continuous_inclusion_specialUnitaryGroup⟩

/-- The first column $`\operatorname{Sp}(n) \to S^{(2n-1)+2n\sigma}`. -/
noncomputable def spRepEval {n m q : ℕ} (hn : 0 < n) (hq : n * 2 = q) (hm : n * 2 = m + 1) :
    C(CompactSp n, RepSphere m q) :=
  unitaryRepEval splitQuaternion hn hq hm

lemma suRepEval_one {n m : ℕ} (hn : 0 < n) (hm : n = m + 1) :
    suRepEval hn hm 1 = RepSphere.pt m n :=
  unitaryRepEval_one _ splitComplex_one hn _ _

lemma spRepEval_one {n m q : ℕ} (hn : 0 < n) (hq : n * 2 = q) (hm : n * 2 = m + 1) :
    spRepEval hn hq hm 1 = RepSphere.pt m q :=
  unitaryRepEval_one _ splitQuaternion_one hn _ _

lemma suRepEval_involution {n m : ℕ} (hn : 0 < n) (hm : n = m + 1) (A : SU n) :
    suRepEval hn hm ((suInvolution n).toHom A) = (-1 : C₂) • suRepEval hn hm A :=
  unitaryRepEval_involution _ hn _ _ (starRingEnd ℂ)
    (fun z j ↦ by simp [splitComplex_inl]) (fun z j ↦ by simp [splitComplex_inr]) fun _ _ ↦ rfl

lemma spRepEval_involution {n m q : ℕ} (hn : 0 < n) (hq : n * 2 = q) (hm : n * 2 = m + 1)
    (A : CompactSp n) :
    spRepEval hn hq hm ((spInvolution n).toHom A) = (-1 : C₂) • spRepEval hn hq hm A :=
  unitaryRepEval_involution _ hn _ _ quaternionInvolution
    (fun z j ↦ by fin_cases j <;> simp [splitQuaternion_inl, quaternionInvolution])
    (fun z j ↦ by fin_cases j <;> simp [splitQuaternion_inr, quaternionInvolution]) fun _ _ ↦ rfl

/-- The first column
$`\pi^{C_2}_{a,b}(\operatorname{SU}(n)) \to \pi^{C_2}_{a,b}(S^{(n-1)+n\sigma})`, the map of the
atlas map `eval_c2su`. -/
noncomputable def c2EvalSU (n p a b : ℕ) (hn : 0 < n) (h : 2 * n = p + 1) :
    C2SUPi n a b → C2Pi p n a b :=
  (suInvolution n).piMap (suRepEval hn (by omega)) (suRepEval_one _ _) (suRepEval_involution _ _)
    a b

/-- The first column
$`\pi^{C_2}_{a,b}(\operatorname{Sp}(n)) \to \pi^{C_2}_{a,b}(S^{(2n-1)+2n\sigma})`, the map of the
atlas map `eval_c2sp`. -/
noncomputable def c2EvalSp (n p q a b : ℕ) (hn : 0 < n) (hq : 2 * n = q) (h : 4 * n = p + 1) :
    C2SpPi n a b → C2Pi p q a b :=
  (spInvolution n).piMap (spRepEval hn (by omega) (by omega)) (spRepEval_one _ _ _)
    (spRepEval_involution _ _ _) a b

/-- *$`\operatorname{SU}(2)` is $`S^{1+2\sigma}`*: the first column is bijective on
$`\pi^{C_2}_{a,b}`. -/
theorem bijective_c2EvalSU_two (a b : ℕ) :
    Function.Bijective (c2EvalSU 2 3 a b two_pos rfl) :=
  (suInvolution 2).bijective_piMap _
    ((splitSphere splitComplex _ _).bijective.comp
      (TauCeti.bijective_specialUnitaryFirstColumn_one ℂ)) _ _ a b

/-- *$`\operatorname{Sp}(1)` is $`S^{1+2\sigma}`*: the first column is bijective on
$`\pi^{C_2}_{a,b}`. -/
theorem bijective_c2EvalSp_one (a b : ℕ) :
    Function.Bijective (c2EvalSp 1 3 2 a b one_pos rfl rfl) :=
  (spInvolution 1).bijective_piMap _
    ((splitSphere splitQuaternion _ _).bijective.comp
      (TauCeti.bijective_unitaryFirstColumn_zero ℍ[ℝ])) _ _ a b

end AtlasOfSpheres
