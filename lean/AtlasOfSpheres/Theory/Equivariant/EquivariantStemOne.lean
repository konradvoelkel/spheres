module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantSignDegree
public import AtlasOfSpheres.Theory.Equivariant.EquivariantStableFour

/-!
# The `C₂`-equivariant stem `1` in the weights `4, 8, 12, …`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`EquivariantStableFour.lean` splits `π_N(M_{2k+2})` for odd `k`, `M_b = Map_*(S^{bσ}, X)^{C₂}`
and `X` with the trivial action, under three hypotheses on the map
`i : π_N(Ω^{2k+1} X) → π_N(M_{2k+1})` from the fibre. This file draws them for `X = Sᵖ` and the
group `π^{C₂}_{p+1,2k+2}(S^{p,0})`. Two of them follow from what is in Lean; the third is
reduced to one statement, `C2StemOneIsTorsion (2k+1)`, which is not proved here.

## Main results

* `C2StemOneIsTorsion w`: **the hypothesis**, that the stable stem `π^{C₂}_{1,w}` is a torsion
  group. A definition, not an axiom: the theorems below take it as an argument.
* `c2StemOneIsTorsion_three`: it holds for `w = 3`, as `π^{C₂}_{1,3} ≅ ℤ/2`.
* `surjective_signFiberMapHom_sphere_self` and `exists_mul_self_of_signFiberMapHom_sphere_self`:
  the hypotheses `hsurj` and `hker`, for an index type with `p - 2k - 1` elements and `k ≥ 1`:
  `i : π_p(Sᵖ) → π^{C₂}_{p,2k+1}(S^{p,0})` is onto, and its kernel are the squares.
* `surjective_signFiberMapHom_sphere_succ`: the third hypothesis `hsurj'`, one degree higher,
  **if `π^{C₂}_{1,2k+1}` is a torsion group**.
* `c2Pi_zero_succ_of_odd`: **`π^{C₂}_{p+1,2k+2}(S^{p,0}) ≅ ℤ/2 × ℤ/2` for odd `k` and
  `p ≥ 2k + 3`, if `π^{C₂}_{1,2k+1}` is a torsion group**; and `c2StablePi_one_of_odd`: **the
  stable stem `π^{C₂}_{1,2k+2} ≅ ℤ/2 × ℤ/2` under the same hypothesis**.
* Weight `4`, where the hypothesis holds: `c2Pi_zero_four_succ`, **`π^{C₂}_{p+1,4}(S^{p,0}) ≅
  ℤ/2 × ℤ/2` for `p ≥ 5`**, and `c2StablePi_one_four`, **the stable stem
  `π^{C₂}_{1,4} ≅ ℤ/2 × ℤ/2`** (Araki–Iriye write `π^S_{4,-3}`): the cohomotopy group
  `[Σ^{p-2} RP³, Sᵖ]`, an extension of `π^{C₂}_{0,3} = ℤ/2` by `π_{p+1}(Sᵖ) = ℤ/2`, which splits.
* `c2Pi_zero_four_add_two` and `c2StablePi_two_four`: one degree higher the extension splits as
  well: `π^{C₂}_{2,4} ≅ ℤ/2 × K`, where `K` is the image of `π_{p+2}(Sᵖ)`.

## The argument

`hsurj`: the next group of the exact sequence is `π^{C₂}_{p-1,2k}(S^{p,0}) = 0`
(`subsingleton_signMaps_of_lt`). `hker`: `i` goes from `π_p(Sᵖ) ≅ ℤ` onto
`π^{C₂}_{p,2k+1}(S^{p,0}) ≅ ℤ/2` (`nonempty_addEquiv_signMaps_add_two_of_odd`), so its kernel are
the even multiples. `hsurj'`: the next group is `π^{C₂}_{p,2k}(S^{p,0}) ≅ ℤ`
(`nonempty_addEquiv_signMaps_add_two_of_even`), which has no torsion besides `0`; so the
restriction kills every element of finite order, and by exactness an element of finite order is
in the image of `i`. The unstable group `π^{C₂}_{p+1,2k+1}(S^{p,0})` is the stable stem
`π^{C₂}_{1,2k+1}` for `p ≥ 3` and `k ≥ 1` (`c2Pi_addEquiv_c2StablePi`).

## What is missing

`C2StemOneIsTorsion w` for odd `w ≥ 5`. In words that Lean does not have: rationally the
`C₂`-equivariant stable stems are those of the underlying sphere and of the fixed points, of the
stems `s` and `s - w`; for `s = 1` and `w ≥ 2` both are `0`, and the groups are finitely
generated. Neither statement is in Lean.

For `π^{C₂}_{2,4}`, two statements, neither in Lean: the second stable stem `π_{p+2}(Sᵖ) ≅ ℤ/2`,
and that `π_{p+2}(Sᵖ) → π^{C₂}_{p+2,4}(S^{p,0})` is injective, for which it is enough that
`π_{p+2}(Sᵖ) → π^{C₂}_{p+2,3}(S^{p,0})` is surjective (`injective_signFiberMapHom_three`).

## References

No source was read for this file. The value `(ℤ/2)²` of `π^{C₂}_{1,4}` is the atlas entry
`araki_iriye_low_stems.s1_w4`, from the table of the low `C₂`-equivariant stable stems after
Araki and Iriye; the source and its locator are recorded with that entry. The values in the
weights `8, 12, …` are not taken from a source here.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

/-! ## The hypothesis -/

/-- **The stable stem `π^{C₂}_{1,w}` is a torsion group**: every element has finite order. The one
hypothesis of `c2StablePi_one_of_odd`; proved here for `w = 3` only. -/
def C2StemOneIsTorsion (w : ℤ) : Prop :=
  IsAddTorsion (C2StablePi 1 w)

/-- `π^{C₂}_{1,3} ≅ ℤ/2` is a torsion group. -/
theorem c2StemOneIsTorsion_three : C2StemOneIsTorsion 3 := by
  obtain ⟨e⟩ := c2StablePi_one_three
  have : Finite (C2StablePi 1 3) := Finite.of_equiv (ZMod 2) e.symm.toEquiv
  exact fun g ↦ isOfFinAddOrder_of_finite g

/-! ## Algebra -/

/-- A homomorphism from a group isomorphic to `ℤ` onto a group isomorphic to `ℤ/2` has only
squares in its kernel. Proof: read in `ℤ` and `ℤ/2` it is $n \mapsto n \cdot F(1)$ with
$F(1) = 1$, as it is surjective; so the kernel is the even numbers. -/
theorem exists_mul_self_of_map_eq_one {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (e : Additive G ≃+ ℤ) (e' : Additive H ≃+ ZMod 2) (g : G)
    (hg : f g = 1) : ∃ c, g = c * c := by
  let F : ℤ →+ ZMod 2 := e'.toAddMonoidHom.comp (f.toAdditive.comp e.symm.toAddMonoidHom)
  have hFe (x : G) : F (e (Additive.ofMul x)) = e' (Additive.ofMul (f x)) := by
    change e' (Additive.ofMul (f (e.symm (e (Additive.ofMul x))).toMul)) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  have hF (n : ℤ) : F n = n * F 1 := by
    have h := map_zsmul F n 1
    rwa [smul_eq_mul, mul_one, zsmul_eq_mul] at h
  have h1 : F 1 = 1 := by
    obtain ⟨h, hh⟩ := hf (e'.symm 1).toMul
    have h2 : F (e (Additive.ofMul h)) = 1 := by
      rw [hFe, hh]
      exact e'.apply_symm_apply 1
    rw [hF] at h2
    generalize F 1 = y at h2
    generalize ((e (Additive.ofMul h) : ℤ) : ZMod 2) = z at h2
    revert y z
    decide
  have h0 : F (e (Additive.ofMul g)) = 0 := by
    rw [hFe, hg]
    exact map_zero e'
  rw [hF, h1, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨k, hk⟩ := h0
  refine ⟨(e.symm k).toMul, ?_⟩
  have h : Additive.ofMul g = e.symm k + e.symm k := e.injective (by
    rw [map_add, e.apply_symm_apply]
    push_cast at hk
    omega)
  exact congrArg Additive.toMul h

/-- A surjective homomorphism between two groups isomorphic to `ℤ/2` is injective. -/
theorem injective_of_surjective_of_addEquiv_zmod_two {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (e : Additive G ≃+ ZMod 2)
    (e' : Additive H ≃+ ZMod 2) : Function.Injective f := by
  have : Finite G := Finite.of_equiv (ZMod 2) (e.symm.toEquiv.trans Additive.toMul)
  exact (Finite.injective_iff_surjective_of_equiv
    ((Additive.ofMul.trans e.toEquiv).trans (e'.symm.toEquiv.trans Additive.toMul))).2 hf

/-- In a group isomorphic to `ℤ` only the neutral element has finite order. -/
theorem eq_one_of_isOfFinOrder_of_addEquiv_int {G : Type*} [Group G] (e : Additive G ≃+ ℤ)
    {g : G} (hg : IsOfFinOrder g) : g = 1 := by
  have h : (orderOf g : ℤ) * e (Additive.ofMul g) = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul, ← ofMul_pow, pow_orderOf_eq_one]
    exact map_zero e
  have h0 : e (Additive.ofMul g) = 0 :=
    (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hg.orderOf_pos.ne')
  exact congrArg Additive.toMul (e.injective (h0.trans (map_zero e).symm))

/-! ## The spheres with trivial action -/

section Sphere

variable (p k : ℕ) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - 0) 0 ∈ fixedPoints C₂ (RepSphere (p - 0) 0))

/-- `π_M(Map_*(S^{(2k+1)σ}, Sᵖ)^{C₂}) ≅ ℤ/2` for `k ≥ 1` and an index type `M` with
`p - 2k - 1` elements: `nonempty_addEquiv_signMaps_add_two_of_odd` in the weight `2k + 1`. -/
theorem nonempty_addEquiv_signMaps_two_mul_add_one (hk : 1 ≤ k)
    (hM : Fintype.card M + (2 * k + 1) = p) :
    Nonempty (Additive (HomotopyGroup M (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0)
      (2 * k + 1)) (BasedEquivariantMaps.const hX)) ≃+ ZMod 2) := by
  have key : ∀ b, b = 2 + (2 * k - 1) → Nonempty (Additive (HomotopyGroup M
      (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0) b) (BasedEquivariantMaps.const hX)) ≃+
        ZMod 2) := by
    rintro _ rfl
    exact nonempty_addEquiv_signMaps_add_two_of_odd p (2 * k - 1) ⟨k - 1, by omega⟩ (by omega)
  exact key _ (by omega)

/-- `π_M(Map_*(S^{2kσ}, Sᵖ)^{C₂}) ≅ ℤ` for `k ≥ 1` and an index type `M` with `p - 2k` elements:
`nonempty_addEquiv_signMaps_add_two_of_even` in the weight `2k`. -/
theorem nonempty_addEquiv_signMaps_two_mul (hk : 1 ≤ k) (hM : Fintype.card M + 2 * k = p) :
    Nonempty (Additive (HomotopyGroup M (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0) (2 * k))
      (BasedEquivariantMaps.const hX)) ≃+ ℤ) := by
  have key : ∀ b, b = 2 + (2 * k - 2) → Nonempty (Additive (HomotopyGroup M
      (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0) b) (BasedEquivariantMaps.const hX)) ≃+ ℤ) := by
    rintro _ rfl
    exact nonempty_addEquiv_signMaps_add_two_of_even p (2 * k - 2) ⟨k - 1, by omega⟩ (by omega)
  exact key _ (by omega)

/-- **`hsurj` for the sphere: `π_p(Sᵖ) → π^{C₂}_{p,2k+1}(S^{p,0})` is onto**, for an index type
`M` with `p - 2k - 1` elements. Proof: the next group of the exact sequence is
`π^{C₂}_{p-1,2k}(S^{p,0}) = 0`. -/
theorem surjective_signFiberMapHom_sphere_self (hM : Fintype.card M + (2 * k + 1) = p) :
    Function.Surjective (signFiberMapHom (X := RepSphere (p - 0) 0) (N := M) hX (2 * k)) :=
  (isFiberSequence_restrictEquator hX (2 * k)).surjective_map_incl (signFiberIncl_const hX (2 * k))
    (subsingleton_signMaps_of_lt p M (2 * k) (by omega))

/-- **`hker` for the sphere: the kernel of `π_p(Sᵖ) → π^{C₂}_{p,2k+1}(S^{p,0})` are the
squares**, for `k ≥ 1` and an index type `M` with `p - 2k - 1` elements. Proof: the map goes from
a group isomorphic to `ℤ` onto a group isomorphic to `ℤ/2`. -/
theorem exists_mul_self_of_signFiberMapHom_sphere_self (hk : 1 ≤ k)
    (hM : Fintype.card M + (2 * k + 1) = p) (a)
    (ha : signFiberMapHom (X := RepSphere (p - 0) 0) (N := M) hX (2 * k) a = 1) :
    ∃ c, a = c * c := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨e0⟩ := spherePi_self' p (by omega)
  obtain ⟨eT⟩ := nonempty_addEquiv_signMaps_two_mul_add_one p k (M := M) hk hM
  exact exists_mul_self_of_map_eq_one _ (surjective_signFiberMapHom_sphere_self p k hM)
    ((trivLoopMulEquiv p M (2 * k + 1) p hM).toAdditive.trans e0) eT a ha

/-- **`hsurj'` for the sphere, from the torsion hypothesis:
`π_{p+1}(Sᵖ) → π^{C₂}_{p+1,2k+1}(S^{p,0})` is onto if `π^{C₂}_{1,2k+1}` is a torsion group**, for
`k ≥ 1`, `p ≥ 3` and an index type `M` with `p - 2k` elements. Proof: the restriction goes to
`π^{C₂}_{p,2k}(S^{p,0}) ≅ ℤ` and kills every element of finite order; exactness. -/
theorem surjective_signFiberMapHom_sphere_succ (hk : 1 ≤ k) (hp : 3 ≤ p)
    (hM : Fintype.card M + 2 * k = p) (hT : C2StemOneIsTorsion (2 * k + 1)) :
    Function.Surjective (signFiberMapHom (X := RepSphere (p - 0) 0) (N := M) hX (2 * k)) :=
    fun c ↦ by
  have : NeZero (p + 1 - (2 * k + 1)) := ⟨by have := Fintype.card_pos (α := M); omega⟩
  obtain ⟨eS⟩ := c2Pi_addEquiv_c2StablePi (p := p) (q := 0) (a := p + 1) (b := 2 * k + 1) (s := 1)
    (w := 2 * k + 1) (Nat.zero_le _) (by omega) (by push_cast; ring) (by push_cast; ring)
    ⟨by omega, by omega, by omega⟩
  let φ := HomotopyGroup.congrMulEquiv (X := SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0)
    (2 * k + 1)) (x := BasedEquivariantMaps.const hX)
    (Fintype.equivFinOfCardEq (by omega : Fintype.card M = p + 1 - (2 * k + 1)))
  have hc : IsOfFinOrder c := by
    have h := AddMonoidHom.isOfFinAddOrder eS.symm.toAddMonoidHom (hT (eS (Additive.ofMul (φ c))))
    rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, isOfFinAddOrder_ofMul_iff] at h
    simpa using MonoidHom.isOfFinOrder φ.symm.toMonoidHom h
  obtain ⟨e2⟩ := nonempty_addEquiv_signMaps_two_mul p k (M := M) hk hM
  exact (mulExact_signFiberMapHom_signRestrictHom hX (2 * k) c).1
    (eq_one_of_isOfFinOrder_of_addEquiv_int e2
      (MonoidHom.isOfFinOrder (signRestrictHom (N := M) hX (2 * k)) hc))

/-- **`π^{C₂}_{p+1,2k+2}(S^{p,0}) ≅ ℤ/2 × ℤ/2`** for odd `k`, an index type `M` with
`p - 2k - 1 ≥ 2` elements, and if `π^{C₂}_{1,2k+1}` is a torsion group. Proof: the general
splitting `nonempty_mulEquiv_signMaps_of_odd` gives `π^{C₂}_{p,2k+1}(S^{p,0}) × π_{p+1}(Sᵖ)`, and
both factors are `ℤ/2`; its three hypotheses are the three lemmas above. -/
theorem nonempty_addEquiv_signMaps_of_odd_succ [Nontrivial M] {k : ℕ} (hk : Odd k)
    (hM : Fintype.card M + (2 * k + 1) = p) (hT : C2StemOneIsTorsion (2 * k + 1)) :
    Nonempty (Additive (HomotopyGroup M (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0)
      (2 * k + 1 + 1)) (BasedEquivariantMaps.const hX)) ≃+ ZMod 2 × ZMod 2) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  have hk1 : 1 ≤ k := hk.pos
  have h2 := Fintype.one_lt_card (α := M)
  obtain ⟨eT⟩ := nonempty_addEquiv_signMaps_two_mul_add_one p k (M := M) hk1 hM
  obtain ⟨e1⟩ := FirstStem.spherePi_succ' (n := p) (i := p + 1) (by omega) rfl
  have eL := (trivLoopMulEquiv p M (2 * k + 1 + 1) (p + 1) (by omega)).toAdditive.trans e1
  obtain ⟨E⟩ := nonempty_mulEquiv_signMaps_of_odd htriv hk
    (surjective_signFiberMapHom_sphere_self p k hM)
    (exists_mul_self_of_signFiberMapHom_sphere_self p k hk1 hM)
    (surjective_signFiberMapHom_sphere_succ p k hk1 (by omega)
      (by simp only [Fintype.card_option]; omega) hT)
  exact ⟨(E.symm.toAdditive.trans (AddEquiv.prodAdditive _ _)).trans (eT.prodCongr eL)⟩

omit [Fintype M] [DecidableEq M] [Nonempty M] in
/-- **`π^{C₂}_{p+1,2k+2}(S^{p,0}) ≅ ℤ/2 × ℤ/2` for odd `k` and `p ≥ 2k + 3`, if `π^{C₂}_{1,2k+1}` is
a torsion group.** -/
theorem c2Pi_zero_succ_of_odd {k : ℕ} (hk : Odd k) (hp : 2 * k + 3 ≤ p)
    (hT : C2StemOneIsTorsion (2 * k + 1)) [NeZero (p + 1 - (2 * k + 1 + 1))] :
    Nonempty (Additive (C2Pi p 0 (p + 1) (2 * k + 1 + 1)) ≃+ ZMod 2 × ZMod 2) :=
  have : Nontrivial (Fin (p + 1 - (2 * k + 1 + 1))) := Fin.nontrivial_iff_two_le.2 (by omega)
  nonempty_addEquiv_signMaps_of_odd_succ p (M := Fin (p + 1 - (2 * k + 1 + 1))) hk
    (by simp only [Fintype.card_fin]; omega)
    hT

end Sphere

/-! ## The stable stems -/

/-- **`π^{C₂}_{1,2k+2} ≅ ℤ/2 × ℤ/2` for odd `k`, if `π^{C₂}_{1,2k+1}` is a torsion group**: the
group `π^{C₂}_{2k+4,2k+2}(S^{2k+3,0})` lies in the stable range. For `k = 1` the hypothesis is
`c2StemOneIsTorsion_three`, and the theorem is `c2StablePi_one_four`. -/
theorem c2StablePi_one_of_odd {k : ℕ} (hk : Odd k) (hT : C2StemOneIsTorsion (2 * k + 1)) :
    Nonempty (C2StablePi 1 (2 * k + 2) ≃+ ZMod 2 × ZMod 2) := by
  have : NeZero (2 * k + 3 + 1 - (2 * k + 1 + 1)) := ⟨by omega⟩
  have hk1 : 1 ≤ k := hk.pos
  obtain ⟨e⟩ := c2Pi_zero_succ_of_odd (2 * k + 3) hk le_rfl hT
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 2 * k + 3) (q := 0) (a := 2 * k + 3 + 1)
    (b := 2 * k + 1 + 1) (s := 1) (w := 2 * k + 2) (Nat.zero_le _) (by omega) (by push_cast; ring)
    (by push_cast; ring) ⟨by omega, by omega, by omega⟩
  exact ⟨e'.symm.trans e⟩

/-! ## Weight `4`: the case `k = 1`, where the hypothesis holds -/

section Four

variable (p : ℕ) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - 0) 0 ∈ fixedPoints C₂ (RepSphere (p - 0) 0))

/-- `π_M(Map_*(S^{3σ}, Sᵖ)^{C₂}) ≅ ℤ/2` for `p ≥ 4` and an index type `M` with `p - 2`
elements: `c2Pi_zero_three_succ` for any index type. -/
theorem nonempty_addEquiv_signMaps_three_succ (hp : 4 ≤ p) (hM : Fintype.card M = p + 1 - 3) :
    Nonempty (Additive (EquivariantHomotopyGroup C₂ (RepSphere 0 3) (pt 0 3)
      (RepSphere (p - 0) 0) (pt (p - 0) 0) M hX) ≃+ ZMod 2) := by
  have : NeZero (p + 1 - 3) := ⟨by omega⟩
  obtain ⟨e⟩ := c2Pi_zero_three_succ p hp
  exact ⟨(HomotopyGroup.congrMulEquiv (Fintype.equivFinOfCardEq hM)).toAdditive.trans e⟩

/-- **`π^{C₂}_{p+2,4}(S^{p,0}) ≅ ℤ/2 × K`**, for `p ≥ 4` and an index type `M` with `p - 2 ≥ 2`
elements, where `K` is the kernel of the restriction to `π^{C₂}_{p+1,3}(S^{p,0})`, the image of
`π_{p+2}(Sᵖ)`. Proof: the general splitting `nonempty_mulEquiv_signMaps_four_ker`; its hypothesis
`hsurj` is `surjective_signFiberMapHom_sphere_succ` for `k = 1` (with
`c2StemOneIsTorsion_three`), and `i : π_{p+1}(Sᵖ) → π^{C₂}_{p+1,3}(S^{p,0})` is then a surjection
between two groups isomorphic to `ℤ/2`, so its kernel is trivial
(`injective_of_surjective_of_addEquiv_zmod_two`). -/
theorem nonempty_addEquiv_signMaps_four_add_two [Nontrivial M] (hp : 4 ≤ p)
    (hM : Fintype.card M = p + 1 - 3) :
    Nonempty (Additive (EquivariantHomotopyGroup C₂ (RepSphere 0 4) (pt 0 4)
        (RepSphere (p - 0) 0) (pt (p - 0) 0) M hX) ≃+
      ZMod 2 × Additive (signRestrictHom (X := RepSphere (p - 0) 0) (N := M) hX 3).ker) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  obtain ⟨e3⟩ := nonempty_addEquiv_signMaps_three_succ p hp hM
  obtain ⟨e1⟩ := FirstStem.spherePi_succ' (n := p) (i := p + 1) (by omega) rfl
  have eL3 := (trivLoopMulEquiv p M 3 (p + 1) (by omega)).toAdditive.trans e1
  have hsurj : Function.Surjective (signFiberMapHom (X := RepSphere (p - 0) 0) (N := M) hX 2) :=
    surjective_signFiberMapHom_sphere_succ p 1 le_rfl (by omega) (by omega)
      c2StemOneIsTorsion_three
  obtain ⟨E⟩ := nonempty_mulEquiv_signMaps_four_ker htriv hsurj fun a ha ↦
    ⟨1, by
      rw [mul_one]
      exact injective_of_surjective_of_addEquiv_zmod_two _ hsurj eL3 e3
        (ha.trans (map_one _).symm)⟩
  exact ⟨(E.symm.toAdditive.trans (AddEquiv.prodAdditive _ _)).trans
    (e3.prodCongr (AddEquiv.refl _))⟩

/-- **`π^{C₂}_{p+1,4}(S^{p,0}) ≅ ℤ/2 × ℤ/2` for `p ≥ 5`**: the case `k = 1` of
`c2Pi_zero_succ_of_odd`, whose hypothesis holds here (`c2StemOneIsTorsion_three`). -/
theorem c2Pi_zero_four_succ (hp : 5 ≤ p) [NeZero (p + 1 - 4)] :
    Nonempty (Additive (C2Pi p 0 (p + 1) 4) ≃+ ZMod 2 × ZMod 2) :=
  haveI : NeZero (p + 1 - (2 * 1 + 1 + 1)) := ‹NeZero (p + 1 - 4)›
  c2Pi_zero_succ_of_odd p odd_one hp c2StemOneIsTorsion_three

omit [Fintype M] [DecidableEq M] [Nonempty M] in
/-- **`π^{C₂}_{p+2,4}(S^{p,0}) ≅ ℤ/2 × K` for `p ≥ 4`**, with `K` the kernel of the restriction
to `π^{C₂}_{p+1,3}(S^{p,0})`. -/
theorem c2Pi_zero_four_add_two (hp : 4 ≤ p) [NeZero (p + 2 - 4)] :
    Nonempty (Additive (C2Pi p 0 (p + 2) 4) ≃+
      ZMod 2 ×
        Additive (signRestrictHom (X := RepSphere (p - 0) 0) (N := Fin (p + 2 - 4)) hX 3).ker) :=
  have : Nontrivial (Fin (p + 2 - 4)) := Fin.nontrivial_iff_two_le.2 (by omega)
  nonempty_addEquiv_signMaps_four_add_two p (M := Fin (p + 2 - 4)) hp
    (by simp only [Fintype.card_fin]; omega)

end Four

/-- **`π^{C₂}_{1,4} ≅ ℤ/2 × ℤ/2`**: the group `π^{C₂}_{6,4}(S^{5,0})` lies in the stable range
of the equivariant suspension theorem (`c2Pi_zero_four_succ`, `c2Pi_addEquiv_c2StablePi`); the
case `k = 1` of `c2StablePi_one_of_odd`. -/
theorem c2StablePi_one_four : Nonempty (C2StablePi 1 4 ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := c2Pi_zero_four_succ 5 (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 5) (q := 0) (a := 6) (b := 4) (s := 1) (w := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨e'.symm.trans e⟩

/-- **`π^{C₂}_{2,4} ≅ ℤ/2 × K`**, where `K` is the kernel of the restriction
`π^{C₂}_{6,4}(S^{4,0}) → π^{C₂}_{5,3}(S^{4,0})`, the image of `π_6(S⁴)`
(`c2Pi_zero_four_add_two`, `c2Pi_addEquiv_c2StablePi`). Not yet the value `ℤ/2 × ℤ/2` of the
atlas: that needs `π_{p+2}(Sᵖ) ≅ ℤ/2` and that `π_6(S⁴)` injects. -/
theorem c2StablePi_two_four :
    Nonempty (C2StablePi 2 4 ≃+ ZMod 2 × Additive (signRestrictHom
      (X := RepSphere (4 - 0) 0) (N := Fin (4 + 2 - 4)) pt_mem_fixedPoints 3).ker) := by
  obtain ⟨e⟩ := c2Pi_zero_four_add_two 4 (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 0) (a := 6) (b := 4) (s := 2) (w := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨e'.symm.trans e⟩

end AtlasOfSpheres
