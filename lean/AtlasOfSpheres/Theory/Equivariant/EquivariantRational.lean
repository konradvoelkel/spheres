import AtlasOfSpheres.Theory.Equivariant.EquivariantRepSign
import AtlasOfSpheres.Theory.Classical.RationalSpheres
import AtlasOfSpheres.Theory.Equivariant.EquivariantStemOne

/-!
# The rational $`C_2`-equivariant stable stems

*Theorem.* $`\pi^{C_2}_{s,w} \otimes \mathbb{Q}` is $`\mathbb{Q}` for $`s = w \neq 0`, and for $`s
= 0` and $`w \neq 0` even (`AtlasOfSpheres.nonempty_c2StablePi_tensor_rat`). For all other $`(s, w)
\neq (0, 0)` the stem $`\pi^{C_2}_{s,w}` is a torsion group
(`AtlasOfSpheres.isAddTorsion_c2StablePi`). For $`(0,0)` see `c2StablePi_zero_zero_rat`.

*Proof.* Every stem is a group $`\pi_n(M_c)`, $`M_c = \operatorname{Map}_*(S^{c\sigma},
S^{p,q})^{C_2}`, with $`p` odd and $`q` even as large as we like; here $`s = n + c - p` and $`w = c
- q`. Fix $`n` and let $`c` grow, by the fibre sequences $`\Omega^{c+1}S^p \to M_{c+1} \to M_c`. So
$`s - w` stays fixed.

1. For $`c = 0` the group is $`\pi_n(S^{p-q})`. By Serre's theorem
   (`RationalSphere.isMulTorsion_spherePi`) it is torsion for $`n \neq p - q`, and $`\mathbb{Z}`
   for $`n = p - q`, that is for $`s = w`.
2. The groups $`\pi_n(\Omega^{c+1}S^p) = \pi_{n+c+1}(S^p)` are torsion, again by Serre's theorem,
   except where the new stem is $`s = 0`. So nothing changes up to torsion as long as $`s < 0`, and
   again from $`s = 1` on.
3. In stem $`0` the fibre contributes a class $`\iota`. Its boundary one step further is $`\pm 2`
   times the generator if $`w` is even, because the generator of $`C_2` acts by $`-1` there
   (`tauInverts_repSphere`). So for even $`w` the class $`\iota` survives in stem $`0`, and it does
   not lift to stem $`1`; the class of odd weight is killed by it.

## Main results

* `AtlasOfSpheres.isMulTorsion_repPi`, `AtlasOfSpheres.isRationalLine_repPi_zero`,
  `AtlasOfSpheres.isRationalLine_repPi_diagonal`: the unstable groups.
* `AtlasOfSpheres.isAddTorsion_c2StablePi`, `AtlasOfSpheres.nonempty_c2StablePi_tensor_zero`,
  `AtlasOfSpheres.nonempty_c2StablePi_tensor_rat`: the stable stems.
* `AtlasOfSpheres.c2StablePi_one_four_mul`: $`\pi^{C_2}_{1,4j} \cong (\mathbb{Z}/2)^2` for $`j \geq
  1`, because the hypothesis of `EquivariantStemOne` now holds.

*Generality.* The restriction to $`p` odd and $`q` even avoids the class of infinite order in
$`\pi_{2n-1}(S^n)`, $`n` even; the stable groups do not see it.

No source was read for the proof, which is ours; the atlas cites the statements.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy TensorProduct

noncomputable section

namespace AtlasOfSpheres

open RepSphere

/-! ## The induction -/

section Induction

variable (p q : ℕ)

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - q) q ∈ fixedPoints C₂ (RepSphere (p - q) q))

/-- The group `π_n(Map_*(S^{cσ}, S^{p,q})^{C₂})`, that is $`\pi^{C_2}_{n+c,c}(S^{p,q})`. -/
abbrev RepPi (c : ℕ) (M : Type*) : Type _ := SignPi hX c M

variable {p q}

/-- `RepPi` depends only on the number of elements of the index type. -/
def repPiCongr (c : ℕ) {M M' : Type*} [DecidableEq M] [DecidableEq M'] [Nonempty M] (e : M ≃ M') :
    letI : Nonempty M' := e.nonempty_congr.mp ‹_›
    RepPi p q c M ≃* RepPi p q c M' := HomotopyGroup.congrMulEquiv e

variable (hp : Odd p) (hq : Even q) (hqp : q < p)

include hp hqp in
/-- Homotopy groups of the underlying sphere are torsion off the degree `p`. -/
lemma isMulTorsion_repSphere {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (h2 : 2 ≤ Fintype.card K) (hK : Fintype.card K ≠ p) :
    IsMulTorsion (HomotopyGroup K (RepSphere (p - q) q) (pt (p - q) q)) :=
  have : NeZero (Fintype.card K) := ⟨by omega⟩
  isMulTorsion_of_mulEquiv (repSpherePi p q hqp.le K _ rfl)
    (RationalSphere.isMulTorsion_spherePi (by omega) h2 hK
      fun h ↦ Nat.not_even_iff_odd.2 hp h.1)

include hqp in
/-- The homotopy group of the underlying sphere in the degree `p` is a rational line. -/
lemma isRationalLine_repSphere {K : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    (hK : Fintype.card K = p) :
    IsRationalLine (HomotopyGroup K (RepSphere (p - q) q) (pt (p - q) q)) := by
  have h2 : 2 ≤ p := hK ▸ Fintype.one_lt_card_iff_nontrivial.2 ‹_›
  have : NeZero p := ⟨by omega⟩
  obtain ⟨e⟩ := spherePi_self' p h2
  exact .of_addEquiv_int ((repSpherePi p q hqp.le K p hK).toAdditive.trans e)

include hp hqp in
/-- The loops `Ω^{b+1}` of the sphere. -/
lemma isMulTorsion_loop_repSphere (b : ℕ) {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (hM : Fintype.card M + (b + 1) ≠ p) :
    IsMulTorsion (HomotopyGroup M (Ω^ (Fin (b + 1)) (RepSphere (p - q) q) (pt (p - q) q))
      GenLoop.const) :=
  isMulTorsion_of_mulEquiv HomotopyGroup.loopSpaceMulEquiv (isMulTorsion_repSphere hp hqp
    (by have := Fintype.card_pos (α := M); simp; omega) (by simpa using hM))

local notation "hS" c => pt_mem_fixedPoints (m := 0) (n := c)
local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)

/-- `π_M(Ω Ω^{cσ} S^{p,q}) ≅ π_{M+1+c}(S^{p,q})`. -/
def loopConjPi (c : ℕ) (M : Type*) [DecidableEq M] [Nonempty M] :
    HomotopyGroup M (Ω^ (Fin (0 + 1)) (ConjMaps (hS c) hX) (ConjMaps.const (hS c) hX))
      GenLoop.const ≃* HomotopyGroup ((M ⊕ Fin (0 + 1)) ⊕ Fin c) (RepSphere (p - q) q)
        (pt (p - q) q) :=
  HomotopyGroup.loopSpaceMulEquiv.trans (conjSpherePi hX c _)

/-- `π_M(Ω Ω^σ Ω^{cσ} S^{p,q}) ≅ π_{M+2+c}(S^{p,q})`. -/
def loopLoopConjPi (c : ℕ) (M : Type*) [DecidableEq M] [Nonempty M] :
    HomotopyGroup M (Ω^ (Fin (0 + 1))
      (ConjMaps hpt (ConjMaps.const_mem_fixedPoints (hS c) hX))
      (ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints (hS c) hX))) GenLoop.const ≃*
      HomotopyGroup (((M ⊕ Fin (0 + 1)) ⊕ Fin 1) ⊕ Fin c) (RepSphere (p - q) q) (pt (p - q) q) :=
  (loopLoopMulEquiv (N := M) (ConjMaps.const_mem_fixedPoints (hS c) hX)).trans (conjSpherePi hX c _)

/-- `(Ω^{cσ} S^{p,q})^{C₂}` is the space of based `C₂`-maps on `S^{cσ}`. -/
def repPiZero (c : ℕ) (M : Type*) [DecidableEq M] [Nonempty M] :
    SignPi (ConjMaps.const_mem_fixedPoints (hS c) hX) 0 M ≃* RepPi p q c M :=
  HomotopyGroup.homeomorphMulEquivOfEq (conjSouthHomeomorph (hS c) hX)
    (conjSouthHomeomorph_const (hS c) hX)

/-- `(Ω^σ Ω^{cσ} S^{p,q})^{C₂}` is the space of based `C₂`-maps on `S^{(1+c)σ}`. -/
def repPiOne (c : ℕ) (M : Type*) [DecidableEq M] [Nonempty M] :
    SignPi (ConjMaps.const_mem_fixedPoints hpt (ConjMaps.const_mem_fixedPoints (hS c) hX)) 0 M ≃*
      RepPi p q (1 + c) M :=
  HomotopyGroup.homeomorphMulEquivOfEq (signMapsAddOneHomeomorph hX c)
    (signMapsAddOneHomeomorph_const hX c)

/-- The based `C₂`-maps `S^σ → Ω^σ Ω^{cσ} S^{p,q}` are the based `C₂`-maps on `S^{(2+c)σ}`. -/
def repPiTwo (c : ℕ) (M : Type*) [DecidableEq M] [Nonempty M] :
    SignPi (ConjMaps.const_mem_fixedPoints hpt (ConjMaps.const_mem_fixedPoints (hS c) hX)) (0 + 1) M
      ≃* RepPi p q (2 + c) M :=
  HomotopyGroup.homeomorphMulEquivOfEq (signMapsAddTwoHomeomorph hX c)
    (signMapsAddTwoHomeomorph_const hX c)

/-- For `b = 0` the group is that of the fixed sphere. -/
def repPiBase (hqp : q < p) (n : ℕ) [NeZero n] : RepPi p q 0 (Fin n) ≃* SpherePi (p - q) n :=
  have : NeZero (n - 0) := ‹NeZero n›
  MulEquiv.ofBijective (c2FixedPointsHom p q n 0)
    (c2FixedPoints_bijective hqp.le (Nat.zero_le n) (.inl rfl))

include hp hq hqp in
/-- *Off the diagonal*: `π_n(Map_*(S^{cσ}, S^{p,q})^{C₂})` is torsion for `n ≠ p - q`, except in
stem zero, `n + c = p`, and even weight. -/
theorem isMulTorsion_repPi (n : ℕ) [NeZero n] (hn : 3 ≤ n) (hnp : n + 2 ≤ p) (hd : n ≠ p - q)
    (c : ℕ) (h : n + c ≠ p ∨ Odd (c + q)) : IsMulTorsion (RepPi p q c (Fin n)) := by
  have : NeZero (p - q) := ⟨by omega⟩
  have hodd : Odd (p - q) := Nat.Odd.sub_even hqp.le hp hq
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    match c, h, ih with
    | 0, _, _ =>
      exact isMulTorsion_of_mulEquiv (repPiBase hqp n) (RationalSphere.isMulTorsion_spherePi
        (by omega) (by omega) hd fun h ↦ Nat.not_even_iff_odd.2 hodd h.1)
    | c + 1, h, ih =>
      by_cases hs : n + (c + 1) = p
      · -- stem zero, odd weight
        have ho := h.resolve_left (not_not.2 hs)
        obtain ⟨c, rfl⟩ : ∃ d, c = 1 + d := ⟨c - 1, by omega⟩
        have hτ := tauInverts_repSphere p q hqp.le (by omega) c
          (M := Option (Fin n) ⊕ Fin (0 + 1)) (by simp; omega) (by
            rw [Nat.odd_iff] at ho ⊢; omega)
        have h1 := isMulTorsion_of_mulEquiv (repPiOne (p := p) (q := q) c (Fin n))
          (ih (1 + c) (by omega) (.inl (by omega)))
        have h2 := isMulTorsion_step_odd hX c hτ h1
        have h3 := isMulTorsion_of_mulEquiv (repPiTwo (p := p) (q := q) c (Fin n)).symm h2
        rwa [show 1 + c + 1 = 2 + c by omega]
      · by_cases hs' : n + c = p ∧ ¬ Odd (c + q)
        · -- stem one, even weight below
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          obtain ⟨c, rfl⟩ : ∃ d, c = 1 + d := ⟨c - 1, by omega⟩
          have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
          let e : Option (Fin m) ≃ Fin (m + 1) := finSuccEquivLast.symm
          have hτ := tauInverts_repSphere p q hqp.le (by omega) c
            (M := Option (Fin m) ⊕ Fin (0 + 1)) (by simp; omega) (by
              have := hs'.2; rw [Nat.odd_iff] at this ⊢; omega)
          have h1 := isMulTorsion_of_mulEquiv ((repPiZero (p := p) (q := q) c _).trans
            (repPiCongr c e)) (ih c (by omega) (.inl (by omega)))
          have h2 := isMulTorsion_step_one hX c hτ h1 (isMulTorsion_of_mulEquiv
            (loopLoopConjPi c _) (isMulTorsion_repSphere hp hqp (by simp; omega)
              (by simp; omega)))
          have h3 := isMulTorsion_of_mulEquiv ((repPiCongr (2 + c) e).symm.trans
            (repPiTwo (p := p) (q := q) c _).symm) h2
          rwa [show 1 + c + 1 = 2 + c by omega]
        · -- the group of the fibre is torsion
          exact isMulTorsion_of_ker (signRestrictHom (N := Fin n) hX c)
            (isOfFinOrder_of_signRestrictHom_eq_one hX c
              (isMulTorsion_loop_repSphere hp hqp c (by simpa using hs)))
            (ih c (by omega) (by tauto))

include hp hq hqp in
/-- *Stem zero, even weight, off the diagonal*: a rational line. -/
theorem isRationalLine_repPi_zero (n : ℕ) [Nontrivial (Fin n)] (hn : 3 ≤ n) (hd : n ≠ p - q)
    (c : ℕ) (hc : 1 ≤ c) (hs : n + c = p) (he : Even (c + q)) :
    IsRationalLine (RepPi p q c (Fin n)) := by
  have : NeZero (p - q) := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ d, c = 1 + d := ⟨c - 1, by omega⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  let e : Option (Fin m) ≃ Fin (m + 1) := finSuccEquivLast.symm
  have hτ := tauInverts_repSphere p q hqp.le (by omega) c
    (M := Option (Fin m) ⊕ Fin (0 + 1)) (by simp; omega) (by
      rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega)
  have h1 := isMulTorsion_of_mulEquiv ((repPiZero (p := p) (q := q) c _).trans (repPiCongr c e))
    (isMulTorsion_repPi hp hq hqp (m + 1) hn (by
      rw [Nat.even_iff] at he hq; omega) hd c (.inl (by omega)))
  have h2 := isRationalLine_step_even hX c hτ h1 (.of_mulEquiv (loopConjPi c _)
    (isRationalLine_repSphere hqp (by simp; omega)))
  exact .of_mulEquiv ((repPiCongr (1 + c) e).symm.trans (repPiOne (p := p) (q := q) c _).symm) h2

include hp hqp in
/-- *The diagonal*: `π_{p-q}(Map_*(S^{cσ}, S^{p,q})^{C₂})` is a rational line for `c ≠ q`. -/
theorem isRationalLine_repPi_diagonal [Nontrivial (Fin (p - q))] (hq1 : 1 ≤ q) (hn : 3 ≤ p - q)
    (c : ℕ) (hc : c ≠ q) :
    IsRationalLine (RepPi p q c (Fin (p - q))) := by
  have : NeZero (p - q) := ⟨by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, p - q = m + 1 := ⟨p - q - 1, by omega⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  let e : Option (Fin m) ≃ Fin (p - q) := finSuccEquivLast.symm.trans (finCongr hm.symm)
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    match c, hc, ih with
    | 0, _, _ =>
      obtain ⟨g⟩ := spherePi_self' (p - q) (by omega)
      exact .of_mulEquiv (repPiBase hqp (p - q)) (.of_addEquiv_int g)
    | c + 1, hc, ih =>
      by_cases hcq : c = q
      · -- two steps at once over stem zero
        obtain ⟨c, rfl⟩ : ∃ d, c = 1 + d := ⟨c - 1, by omega⟩
        have hτ := tauInverts_repSphere p q hqp.le (by omega) c
          (M := Option (Fin m) ⊕ Fin (0 + 1)) (by simp; omega) (by rw [Nat.odd_iff]; omega)
        have h1 := IsRationalLine.of_mulEquiv ((repPiZero (p := p) (q := q) c _).trans
          (repPiCongr c e)) (ih c (by omega) (by omega))
        have h2 := isRationalLine_step_diagonal hX c hτ h1 (isMulTorsion_of_mulEquiv
            (loopLoopConjPi c _) (isMulTorsion_repSphere hp hqp (by simp; omega)
              (by simp; omega)))
          (isMulTorsion_of_mulEquiv (loopConjPi c _) (isMulTorsion_repSphere hp hqp
            (by simp; omega) (by simp; omega)))
        have h3 := IsRationalLine.of_mulEquiv ((repPiCongr (2 + c) e).symm.trans
          (repPiTwo (p := p) (q := q) c _).symm) h2
        rwa [show 1 + c + 1 = 2 + c by omega]
      · have h1 := IsRationalLine.of_mulEquiv (repPiCongr (p := p) (q := q) c e)
          (ih c (by omega) hcq)
        refine .of_mulEquiv (repPiCongr (c + 1) e).symm ?_
        exact .of_hom (signRestrictHom (N := Option (Fin m)) hX c)
          (isOfFinOrder_of_signRestrictHom_eq_one hX c
            (isMulTorsion_loop_repSphere hp hqp c (by simp; omega)))
          (exists_signRestrictHom_eq_zpow hX c
            (isMulTorsion_loop_repSphere hp hqp c (by simp; omega))) h1

end Induction

/-! ## The stable stems -/

/-- Every stable stem is one of the unstable groups above, with `p` odd and `q` even: take
`q` large and `p = 2q + 1`. -/
theorem exists_repPi_addEquiv (s w : ℤ) : ∃ (p q b n : ℕ) (_ : Nontrivial (Fin n)) (_ : NeZero n),
    Odd p ∧ Even q ∧ 1 ≤ q ∧ q < p ∧ 3 ≤ p - q ∧ 3 ≤ n ∧ n + 2 ≤ p ∧ (n : ℤ) = p - q + s - w ∧
      (b : ℤ) = q + w ∧ Nonempty (Additive (RepPi p q b (Fin n)) ≃+ C2StablePi s w) := by
  let q : ℕ := 2 * (s.natAbs + w.natAbs + 2)
  let p : ℕ := 2 * q + 1
  let a : ℕ := (p + s).toNat
  let b : ℕ := (q + w).toNat
  have hn : 2 ≤ a - b := by omega
  have h1 : Nontrivial (Fin (a - b)) := Fin.nontrivial_iff_two_le.2 hn
  have h2 : NeZero (a - b) := ⟨by omega⟩
  refine ⟨p, q, b, a - b, h1, h2, ⟨q, rfl⟩, even_two_mul _, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, ?_⟩
  exact c2Pi_addEquiv_c2StablePi (p := p) (q := q) (a := a) (b := b) (by omega) (by omega)
    (by omega) (by omega) ⟨by omega, by omega, by omega⟩

/-- *The stem `π^{C₂}_{s,w}` is a torsion group* for `s ≠ w`, unless `s = 0` and `w` is even. -/
theorem isAddTorsion_c2StablePi {s w : ℤ} (h : s ≠ w) (h' : s ≠ 0 ∨ Odd w) :
    IsAddTorsion (C2StablePi s w) := fun x ↦ by
  obtain ⟨p, q, b, n, _, _, hp, hq, hq1, hqp, h3, hn, hnp, hs, hb, ⟨e⟩⟩ := exists_repPi_addEquiv s w
  have ht := isMulTorsion_repPi hp hq hqp n hn hnp (by omega) b (h'.imp (by omega) fun hw ↦ by
    rw [Int.odd_iff] at hw; rw [Nat.even_iff] at hq; rw [Nat.odd_iff]; omega)
  have := e.toAddMonoidHom.isOfFinAddOrder
    ((isOfFinAddOrder_ofMul_iff (x := (e.symm x).toMul)).2 (ht _))
  rwa [ofMul_toMul, AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply] at this

/-- `π^{C₂}_{s,w} ⊗ ℚ = 0` for `s ≠ w`, unless `s = 0` and `w` is even. -/
theorem nonempty_c2StablePi_tensor_zero {s w : ℤ} (h : s ≠ w) (h' : s ≠ 0 ∨ Odd w) :
    Nonempty (C2StablePi s w ⊗[ℤ] ℚ ≃+ Unit) :=
  have := RationalSphere.subsingleton_tensorProduct_rat (isAddTorsion_c2StablePi h h')
  RationalSphere.nonempty_addEquiv_unit _

/-- `π^{C₂}_{s,w} ⊗ ℚ ≅ ℚ` for `s = w ≠ 0`, and for `s = 0` and `w ≠ 0` even. -/
theorem nonempty_c2StablePi_tensor_rat {s w : ℤ} (h : s = w ∧ s ≠ 0 ∨ s = 0 ∧ w ≠ 0 ∧ Even w) :
    Nonempty (C2StablePi s w ⊗[ℤ] ℚ ≃+ ℚ) := by
  obtain ⟨p, q, b, n, _, _, hp, hq, hq1, hqp, h3, hn, hnp, hs, hb, ⟨e⟩⟩ := exists_repPi_addEquiv s w
  have hl : IsRationalLine (RepPi p q b (Fin n)) := by
    rcases h with ⟨rfl, h0⟩ | ⟨rfl, h0, he⟩
    · obtain rfl : n = p - q := by omega
      exact isRationalLine_repPi_diagonal hp hqp hq1 h3 b (by omega)
    · refine isRationalLine_repPi_zero hp hq hqp n hn (by omega) b (by omega) (by omega) ?_
      rw [Int.even_iff] at he; rw [Nat.even_iff] at hq ⊢; omega
  obtain ⟨g⟩ := hl.nonempty_tensor
  exact ⟨(TensorProduct.congr e.symm.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)).toAddEquiv.trans g⟩

/-- $`\pi^{C_2}_{1,w} \cong (\mathbb{Z}/2)^2` *for* $`w = 4, 8, 12, \dots`: this is
`c2StablePi_one_of_odd`, whose hypothesis, that $`\pi^{C_2}_{1,w-1}` is torsion, is a case of
`isAddTorsion_c2StablePi`. -/
theorem c2StablePi_one_four_mul (j : ℕ) (hj : 1 ≤ j) :
    Nonempty (C2StablePi 1 (4 * j) ≃+ ZMod 2 × ZMod 2) := by
  have h := c2StablePi_one_of_odd (k := 2 * j - 1) ⟨j - 1, by omega⟩
    (isAddTorsion_c2StablePi (by omega) (.inl one_ne_zero))
  rwa [show (2 * ((2 * j - 1 : ℕ) : ℤ) + 2) = 4 * j by omega] at h

end AtlasOfSpheres
