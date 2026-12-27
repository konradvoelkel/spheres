module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantSignDegree
public import AtlasOfSpheres.Theory.Equivariant.EquivariantStableFour
public import AtlasOfSpheres.Theory.Foundations.RationalLine

/-!
# The steps of the exact sequences around stem zero, up to torsion

Let $`X` be a $`C_2`-space with a fixed base point and $`M_b = \operatorname{Map}_*(S^{b\sigma},
X)^{C_2}`. The fibre sequences $`\Omega^{b+1}X \to M_{b+1} \to M_b` compute $`\pi_n(M_b)` up to
torsion once the composites $`\pi_{n+1}(\Omega^{b+1}X) \to \pi_{n+1}(M_{b+1}) \to
\pi_n(\Omega^{b+2}X)` are known. This file states what they give when the generator of $`C_2` acts
on $`\pi_*(\Omega^{c\sigma}X)` by the inverse: then the composite is multiplication by $`-2`, up to
an isomorphism.

As in `EquivariantSignDegree`, the sequences are those of $`W = \Omega^{c\sigma}X` and
$`L = \Omega^\sigma\Omega^{c\sigma}X` for $`b = 0`; the spaces are $`W^{C_2} = M_c`,
$`L^{C_2} = M_{1+c}` and $`\operatorname{Map}_*(S^\sigma, L)^{C_2} = M_{2+c}`.

## Main definitions

* `AtlasOfSpheres.signBoundaryHom`: the boundary map as a homomorphism.
* `AtlasOfSpheres.TauInverts`: the hypothesis on the action of $`C_2`.
* `AtlasOfSpheres.stepIncl`, `AtlasOfSpheres.stepRestrict`: the maps
  $`\pi_*(\Omega W) \to \pi_*(M_{1+c}) \to \pi_*(M_c)`.

## Main results

* `AtlasOfSpheres.exists_mulEquiv_signBoundaryHom_stepIncl`: the composite is $`g \mapsto
  \varphi(g)^{-2}` for an isomorphism $`\varphi`.
* `AtlasOfSpheres.isRationalLine_step_even`, `AtlasOfSpheres.isMulTorsion_step_odd`,
  `AtlasOfSpheres.isMulTorsion_step_one`, `AtlasOfSpheres.isRationalLine_step_diagonal`: the
  consequences for $`M_{1+c}` and $`M_{2+c}`.

*Generality.* Any $`C_2`-space on which the elements act continuously. The index sets of the
homotopy groups have at least two elements, so that all groups are commutative.

No source was read for this file.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)

/-- Being a rational line is invariant under isomorphism. -/
theorem IsRationalLine.of_mulEquiv {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B)
    (h : IsRationalLine B) : IsRationalLine A :=
  .of_hom e.toMonoidHom (fun x hx ↦ by
    rw [show x = 1 from (map_eq_one_iff e e.injective).1 hx]; exact .one)
    (fun y ↦ ⟨1, one_ne_zero, e.symm y, by rw [zpow_one]; exact e.apply_symm_apply y⟩) h

/-- Being torsion is invariant under isomorphism. -/
theorem isMulTorsion_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsMulTorsion B) : IsMulTorsion A := fun x ↦ by
  have := e.symm.toMonoidHom.isOfFinOrder (h (e x))
  rwa [MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at this

section Restrict

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (b : ℕ) {N : Type*} [Finite N] [DecidableEq N] [Nonempty N]

/-- The boundary map as a homomorphism. -/
def signBoundaryHom : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ (Option N) hx₀ →*
    HomotopyGroup N (Ω^ (Fin (b + 1)) X x₀) GenLoop.const :=
  (isFiberSequence_restrictEquator hx₀ b).boundaryOfHom (Equiv.refl (Option N)) GenLoop.const

/-- The homomorphism `signBoundaryHom` is the boundary map. -/
lemma coe_signBoundaryHom : ⇑(signBoundaryHom (N := N) hx₀ b) = signBoundary hx₀ b := by
  rw [signBoundary_eq_boundaryOf]
  exact (isFiberSequence_restrictEquator hx₀ b).coe_boundaryOfHom

/-- The kernel of the restriction is torsion if the homotopy group of the fibre is. -/
lemma isOfFinOrder_of_signRestrictHom_eq_one
    (hF : IsMulTorsion (HomotopyGroup N (Ω^ (Fin (b + 1)) X x₀) GenLoop.const))
    (x : EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (pt 0 (b + 1)) X x₀ N hx₀)
    (hx : signRestrictHom hx₀ b x = 1) : IsOfFinOrder x := by
  obtain ⟨g, rfl⟩ := (mulExact_signFiberMapHom_signRestrictHom hx₀ b x).1 hx
  exact MonoidHom.isOfFinOrder _ (hF g)

/-- A class whose boundary is trivial is a restriction. -/
lemma exists_signRestrictHom_eq
    (y : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ (Option N) hx₀)
    (hy : signBoundaryHom hx₀ b y = 1) : ∃ x, signRestrictHom (N := Option N) hx₀ b x = y := by
  rw [coe_signBoundaryHom] at hy
  exact (mem_range_restrictEquator_iff hx₀ b).2 hy

/-- The boundary of a restriction is trivial. -/
lemma signBoundaryHom_signRestrictHom
    (x : EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (pt 0 (b + 1)) X x₀ (Option N) hx₀) :
    signBoundaryHom (N := N) hx₀ b (signRestrictHom hx₀ b x) = 1 := by
  rw [coe_signBoundaryHom]
  exact (mem_range_restrictEquator_iff hx₀ b).1 ⟨x, rfl⟩

/-- Every class has a nonzero power that is a restriction if the next group of the fibre is
torsion. -/
lemma exists_signRestrictHom_eq_zpow
    (hF : IsMulTorsion (HomotopyGroup N (Ω^ (Fin (b + 1)) X x₀) GenLoop.const))
    (y : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ (Option N) hx₀) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ x, signRestrictHom (N := Option N) hx₀ b x = y ^ k := by
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_zpow_eq_one.1 (hF (signBoundaryHom hx₀ b y))
  exact ⟨k, hk, exists_signRestrictHom_eq hx₀ b _ (by rw [map_zpow, h])⟩

end Restrict

section Steps

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (c : ℕ) {N : Type*} [Finite N] [DecidableEq N] [Nontrivial N]

local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)
local notation "W" => ConjMaps hS hx₀
local notation "cW" => ConjMaps.const hS hx₀
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hx₀
local notation "L" => ConjMaps hpt hW
local notation "cL" => ConjMaps.const hpt hW
local notation "hL" => ConjMaps.const_mem_fixedPoints hpt hW

/-- The groups `π_M(Map_*(S^{bσ}, X)^{C₂})`. -/
abbrev SignPi (b : ℕ) (M : Type*) : Type _ :=
  EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ M hx₀

/-- The generator of `C₂` acts on $`\pi_M(\Omega^{c\sigma}X)` by the inverse. -/
def TauInverts (M : Type*) [DecidableEq M] [Nonempty M] : Prop :=
  ∀ z : HomotopyGroup M W cW, HomotopyGroup.map (tauMap W) (hW (-1)) z = z⁻¹

variable (N) in
/-- The inclusion of the fibre `Ω Ω^{cσ} X` into
`Map_*(S^σ, Ω^{cσ} X)^{C₂} = (Ω^σ Ω^{cσ} X)^{C₂}`. -/
def stepIncl : HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) W cW) GenLoop.const →*
    SignPi hL 0 (Option N) :=
  (HomotopyGroup.homeomorphMulEquivOfEq (conjSouthHomeomorph hpt hW)
    (conjSouthHomeomorph_const hpt hW)).symm.toMonoidHom.comp (signFiberMapHom (N := Option N) hW 0)

variable (N) in
/-- The restriction `(Ω^σ Ω^{cσ} X)^{C₂} = Map_*(S^σ, Ω^{cσ} X)^{C₂} → (Ω^{cσ} X)^{C₂}`. -/
def stepRestrict : SignPi hL 0 (Option N) →* SignPi hW 0 (Option N) :=
  (signRestrictHom (N := Option N) hW 0).comp
    (HomotopyGroup.homeomorphMulEquivOfEq (conjSouthHomeomorph hpt hW)
      (conjSouthHomeomorph_const hpt hW)).toMonoidHom

/-- A class with trivial restriction comes from the fibre. -/
lemma exists_stepIncl_eq (x : SignPi hL 0 (Option N)) (hx : stepRestrict hx₀ c N x = 1) :
    ∃ g, stepIncl hx₀ c N g = x := by
  obtain ⟨g, hg⟩ := (mulExact_signFiberMapHom_signRestrictHom (N := Option N) hW 0 _).1 hx
  exact ⟨g, (MulEquiv.symm_apply_eq _).2 hg⟩

/-- The restriction of a class of the fibre is trivial. -/
lemma stepRestrict_stepIncl
    (g : HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) W cW) GenLoop.const) :
    stepRestrict hx₀ c N (stepIncl hx₀ c N g) = 1 := by
  refine Eq.trans (congrArg (signRestrictHom (N := Option N) hW 0)
    (MulEquiv.apply_symm_apply _ _)) ?_
  exact (mulExact_signFiberMapHom_signRestrictHom (N := Option N) hW 0 _).2 ⟨g, rfl⟩

/-- *The boundary of the fibre class is minus twice the class*, if the generator of `C₂` acts on
`π_*(Ω^{cσ} X)` by the inverse. -/
theorem exists_mulEquiv_signBoundaryHom_stepIncl
    (hτ : TauInverts hx₀ c (Option N ⊕ Fin (0 + 1))) :
    ∃ φ : HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) W cW) GenLoop.const ≃*
        HomotopyGroup N (Ω^ (Fin (0 + 1)) L cL) GenLoop.const,
      ∀ g, signBoundaryHom (N := N) hL 0 (stepIncl hx₀ c N g) = φ g ^ (-2 : ℤ) := by
  let Γ : HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) W cW) GenLoop.const ≃*
      HomotopyGroup (Option N ⊕ Fin (0 + 1)) W cW := HomotopyGroup.loopSpaceMulEquiv
  let ce : HomotopyGroup (Option N ⊕ Fin (0 + 1)) W cW ≃*
      HomotopyGroup ((N ⊕ Fin (0 + 1)) ⊕ Fin 1) W cW :=
    HomotopyGroup.congrMulEquiv (Equiv.sumCongr optionSumFin (Equiv.refl (Fin 1)))
  let Θ := loopLoopMulEquiv (N := N) hW
  refine ⟨(Γ.trans ce).trans Θ.symm, fun g ↦ ?_⟩
  apply Θ.injective
  rw [coe_signBoundaryHom]
  refine (loopLoopMulEquiv_signBoundary_of_signFiberMap hW (stepIncl hx₀ c N g) g
    (MulEquiv.apply_symm_apply (HomotopyGroup.homeomorphMulEquivOfEq (N := Option N)
      (conjSouthHomeomorph hpt hW) (conjSouthHomeomorph_const hpt hW)) _)).trans ?_
  change (ce (Γ g * (HomotopyGroup.map (tauMap W) (hW (-1)) (Γ g))⁻¹))⁻¹ =
    Θ (Θ.symm (ce (Γ g)) ^ (-2 : ℤ))
  rw [hτ, inv_inv, map_zpow, Θ.apply_symm_apply, map_mul, ← zpow_two, ← zpow_neg]

/-- The boundary of a fibre class of infinite order has infinite order. -/
lemma isOfFinOrder_of_signBoundaryHom_stepIncl
    (hτ : TauInverts hx₀ c (Option N ⊕ Fin (0 + 1)))
    (g : HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) W cW) GenLoop.const)
    (h : IsOfFinOrder (signBoundaryHom (N := N) hL 0 (stepIncl hx₀ c N g))) : IsOfFinOrder g := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_signBoundaryHom_stepIncl hx₀ c hτ
  rw [hφ] at h
  have := φ.symm.toMonoidHom.isOfFinOrder (isOfFinOrder_of_zpow (by decide) h)
  rwa [MulEquiv.coe_toMonoidHom, φ.symm_apply_apply] at this

/-- *Stem zero, even weight.* -/
theorem isRationalLine_step_even
    (hτ : TauInverts hx₀ c (Option N ⊕ Fin (0 + 1)))
    (hE : IsMulTorsion (SignPi hW 0 (Option N)))
    (hF : IsRationalLine (HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) W cW) GenLoop.const)) :
    IsRationalLine (SignPi hL 0 (Option N)) := by
  have hc (y : SignPi hL 0 (Option N)) : ∃ k : ℤ, k ≠ 0 ∧ ∃ x, stepIncl hx₀ c N x = y ^ k := by
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_zpow_eq_one.1 (hE (stepRestrict hx₀ c N y))
    exact ⟨k, hk, exists_stepIncl_eq hx₀ c _ (by rw [map_zpow, h])⟩
  have hi (g) (hg : ¬ IsOfFinOrder g) : ¬ IsOfFinOrder (stepIncl hx₀ c N g) := fun h ↦
    hg (isOfFinOrder_of_signBoundaryHom_stepIncl hx₀ c hτ g (MonoidHom.isOfFinOrder _ h))
  exact IsRationalLine.map (stepIncl hx₀ c N) hc hF hi

/-- *Stem zero, odd weight.* -/
theorem isMulTorsion_step_odd
    (hτ : TauInverts hx₀ c (Option N ⊕ Fin (0 + 1)))
    (hE : IsMulTorsion (SignPi hL 0 N)) :
    IsMulTorsion (SignPi hL (0 + 1) N) := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_signBoundaryHom_stepIncl hx₀ c hτ
  have hker (x : SignPi hL (0 + 1) N) (hx : signRestrictHom (N := N) hL 0 x = 1) :
      IsOfFinOrder x := by
    obtain ⟨h, rfl⟩ := (mulExact_signFiberMapHom_signRestrictHom (N := N) hL 0 x).1 hx
    refine isOfFinOrder_iff_zpow_eq_one.2 ⟨-2, by decide, ?_⟩
    rw [← map_zpow, ← φ.apply_symm_apply h, ← hφ, coe_signBoundaryHom]
    exact (mem_range_signBoundary_iff hL 0).1 ⟨_, rfl⟩
  exact isMulTorsion_of_ker (signRestrictHom (N := N) hL 0) hker hE

/-- *Stem one, off the diagonal, even weight below.* -/
theorem isMulTorsion_step_one
    (hτ : TauInverts hx₀ c (Option N ⊕ Fin (0 + 1)))
    (hE : IsMulTorsion (SignPi hW 0 (Option N)))
    (hF : IsMulTorsion (HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) L cL) GenLoop.const)) :
    IsMulTorsion (SignPi hL (0 + 1) (Option N)) := fun x ↦ by
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_zpow_eq_one.1
    (hE (stepRestrict hx₀ c N (signRestrictHom (N := Option N) hL 0 x)))
  rw [← map_zpow, ← map_zpow] at h
  obtain ⟨g, hg⟩ := exists_stepIncl_eq hx₀ c _ h
  have hg' := isOfFinOrder_of_signBoundaryHom_stepIncl hx₀ c hτ g (by
    rw [hg, signBoundaryHom_signRestrictHom]; exact .one)
  obtain ⟨m, hm, h'⟩ := isOfFinOrder_iff_zpow_eq_one.1 ((stepIncl hx₀ c N).isOfFinOrder hg')
  rw [hg, ← map_zpow] at h'
  exact isOfFinOrder_of_zpow hk (isOfFinOrder_of_zpow hm
    (isOfFinOrder_of_signRestrictHom_eq_one hL 0 hF _ h'))

/-- *Stem one on the diagonal.* -/
theorem isRationalLine_step_diagonal
    (hτ : TauInverts hx₀ c (Option N ⊕ Fin (0 + 1)))
    (hE : IsRationalLine (SignPi hW 0 (Option N)))
    (hF : IsMulTorsion (HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) L cL) GenLoop.const))
    (hF₀ : IsMulTorsion (HomotopyGroup N (Ω^ (Fin (0 + 1)) W cW) GenLoop.const)) :
    IsRationalLine (SignPi hL (0 + 1) (Option N)) := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_signBoundaryHom_stepIncl hx₀ c hτ
  refine .of_hom ((stepRestrict hx₀ c N).comp (signRestrictHom (N := Option N) hL 0))
    (fun x hx ↦ ?_) (fun z ↦ ?_) hE
  · obtain ⟨g, hg⟩ := exists_stepIncl_eq hx₀ c _ hx
    have hg' := isOfFinOrder_of_signBoundaryHom_stepIncl hx₀ c hτ g (by
      rw [hg, signBoundaryHom_signRestrictHom]; exact .one)
    obtain ⟨m, hm, h'⟩ := isOfFinOrder_iff_zpow_eq_one.1 ((stepIncl hx₀ c N).isOfFinOrder hg')
    rw [hg, ← map_zpow] at h'
    exact isOfFinOrder_of_zpow hm (isOfFinOrder_of_signRestrictHom_eq_one hL 0 hF _ h')
  · obtain ⟨n, hn, y', hy'⟩ := exists_signRestrictHom_eq_zpow hW 0 hF₀ z
    let y : SignPi hL 0 (Option N) := (HomotopyGroup.homeomorphMulEquivOfEq (N := Option N)
      (conjSouthHomeomorph hpt hW) (conjSouthHomeomorph_const hpt hW)).symm y'
    have hy : stepRestrict hx₀ c N y = z ^ n :=
      (congrArg _ (MulEquiv.apply_symm_apply _ _)).trans hy'
    -- the boundary of `y` is rationally a multiple of the boundary of a fibre class
    refine ⟨n * 2, mul_ne_zero hn two_ne_zero, ?_⟩
    let g := φ.symm (signBoundaryHom (N := N) hL 0 y)
    have h1 : signBoundaryHom (N := N) hL 0 (y ^ (2 : ℤ) * stepIncl hx₀ c N g) = 1 := by
      rw [map_mul, hφ, φ.apply_symm_apply, map_zpow, zpow_neg, mul_inv_cancel]
    obtain ⟨x, hx⟩ := exists_signRestrictHom_eq hL 0 _ h1
    refine ⟨x, ?_⟩
    rw [MonoidHom.comp_apply, hx, map_mul, stepRestrict_stepIncl, mul_one, map_zpow, hy,
      ← zpow_mul]

end Steps

end AtlasOfSpheres
