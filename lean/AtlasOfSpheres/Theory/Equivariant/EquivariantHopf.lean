import AtlasOfSpheres.Theory.Equivariant.EquivariantForget
import AtlasOfSpheres.Theory.Classical.SecondStemValue

/-!
# The equivariant Hopf map and the stable stems 1 and 2

*Theorem.* $`\pi^{C_2}_{1,2} = 0`, $`\pi^{C_2}_{2,2} \cong \mathbb{Z}`, $`\pi^{C_2}_{2,3} = 0` and
$`\pi^{C_2}_{2,4} \cong \mathbb{Z}/2 \oplus \mathbb{Z}/2`.

*Proof.* The exact sequence of the restriction to the equator is
$$`\pi^{C_2}_{s,w-1} \to \pi_s \to \pi^{C_2}_{s,w} \to \pi^{C_2}_{s-1,w-1} \to \pi_{s-1}`
and the maps to $`\pi_s` and $`\pi_{s-1}` forget the action. If the first map is onto, then
$`\pi^{C_2}_{s,w}` is the kernel of the last one (`exists_mulExact_repPi`).

1. The Hopf map $`S^3 \to S^2` is equivariant for two actions: complex conjugation makes it a map
   $`S^{1+2\sigma} \to S^{1+\sigma}` (`hopfConj`), the action $`(a, b) \mapsto (a, -b)` a map
   $`S^{1+2\sigma} \to S^{2\sigma}` (`hopfLin`). It is bijective on $`\pi_k` for $`k \geq 3`.
2. The identity of $`S^{1+2\sigma}` generates $`\pi_3(S^3)`. So composition with the two Hopf maps,
   and suspension, gives equivariant maps for every class of $`\pi_1` in the weights $`0` and $`1`,
   and for every class of $`\pi_2` in the weights $`1` and $`2`
   (`surjective_c2Underlying_one_one` and the three lemmas after it).
3. This gives the groups $`(1, 2)`, $`(2, 2)` and $`(2, 3)` from $`(0, 1)`, $`(1, 1)` and $`(1, 2)`.
4. For $`(2, 4)` the orders are counted: $`\pi^{C_2}_{1,4}` has four elements, so
   $`\pi^{C_2}_{1,3} \to \pi_1` is zero, and $`\pi^{C_2}_{2,4}` has $`2 \cdot 2` elements. By
   `c2StablePi_two_four` it is $`\mathbb{Z}/2` times another group.

## Main results

* `AtlasOfSpheres.hopfConj`, `AtlasOfSpheres.hopfLin`: the equivariant Hopf maps.
* `AtlasOfSpheres.surjective_c2Underlying_comp`: composition with an equivariant map.
* `AtlasOfSpheres.c2StablePi_one_two`, `AtlasOfSpheres.c2StablePi_two_two`,
  `AtlasOfSpheres.c2StablePi_two_three`, `AtlasOfSpheres.c2StablePi_two_four_value`.

*Generality.* The sequence is there for all $`S^{p,q}` and all weights. The Hopf maps are in real
coordinates, with any numbering of the coordinates (`hopfRep`).

No source was read for this file. The values are the atlas entries `araki_iriye_low_stems`.
-/

open MulAction Topology ContinuousMap Set TauCeti Metric
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere Freudenthal

/-! ## The underlying map and the exact sequence -/

section Link

variable (p q : ℕ) (c : ℕ)

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - q) q ∈ fixedPoints C₂ (RepSphere (p - q) q))
local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hX

/-- The inclusion of the fixed points of $`\Omega^{c\sigma}S^{p,q}` is the underlying map. -/
lemma conjSpherePi_fixedInclHom {M : Type*} [DecidableEq M] [Nonempty M] (a : SignPi hW 0 M) :
    conjSpherePi hX c M (fixedInclHom hW M a) =
      underlying (repCube c) (repCube_boundary c) (repPiZero (p := p) (q := q) c M a) := by
  induction a using Quotient.inductionOn with | h γ => ?_
  rfl

/-- The underlying map to $`S^p` is onto exactly if the one to $`S^{p,q}` is. -/
lemma surjective_c2Underlying_iff (a : ℕ) (hq : q ≤ p) (hc : c ≤ a) :
    Function.Surjective (c2Underlying p q a c hq hc) ↔
      Function.Surjective (underlying (hx₀ := hX) (N := Fin (a - c)) (repCube c)
        (repCube_boundary c)) := by
  unfold c2Underlying
  rw [Function.Surjective.of_comp_iff' (Equiv.bijective _),
    Function.Surjective.of_comp_iff' (Equiv.bijective _)]

/-- If the underlying map $`\pi^{C_2}_{a,c}(S^{p,q}) \to \pi_a(S^p)` is onto, so is the inclusion of
the fixed points of $`\Omega^{c\sigma}S^{p,q}` on $`\pi_{a-c}`. -/
lemma surjective_fixedInclHom_of_c2Underlying (a : ℕ) (hq : q ≤ p) (hc : c ≤ a)
    [NeZero (a - c)] (h : Function.Surjective (c2Underlying p q a c hq hc)) :
    Function.Surjective (fixedInclHom hW (Fin (a - c))) := fun y ↦ by
  obtain ⟨x, hx⟩ := (surjective_c2Underlying_iff p q c a hq hc).1 h (conjSpherePi hX c _ y)
  refine ⟨(repPiZero c _).symm x, (conjSpherePi hX c _).injective ?_⟩
  rw [conjSpherePi_fixedInclHom, MulEquiv.apply_symm_apply, hx]

end Link

/-! ## Classes with a given underlying class -/

section Suspend

/-- The class of the identity: $`\pi^{C_2}_{p,q}(S^{p,q}) \to \pi_p(S^p)` is onto. -/
lemma surjective_c2Underlying_self (p q : ℕ) (hq : q ≤ p) (hp : 2 ≤ p) [NeZero (p - q)] :
    Function.Surjective (c2Underlying p q p q hq hq) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨ψ, hψ, hΛ⟩ := exists_homeomorph_of_relHomeo (n := p)
    ⟨idSphereCube p q hq, continuous_idSphereCube p q hq⟩
    (idSphereCube_eq_pt_iff p q hq) (idSphereCube_injOn p q hq)
    (idSphereCube_surjective p q hq)
  let e := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin p) ψ hψ
  have h1 : c2UnderlyingHom p q p q hq hq (⟦idLoop p q⟧ : C2Pi p q p q) =
      e (sphereGenLoopClass p) := by
    rw [c2UnderlyingHom_idLoop, HomotopyGroup.homeomorphMulEquivOfEq_apply,
      sphereGenLoopClass_def, HomotopyGroup.map_mk]
    refine congrArg _ (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
    erw [GenLoop.map_apply, TauCeti.sphereGenLoop_apply]; exact hΛ t
  intro y
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, sphereGenLoopClass p ^ k = e.symm y := by
    subst hn; exact exists_zpow_sphereGenLoopClass n (e.symm y)
  let x : C2Pi p q p q := ⟦idLoop p q⟧
  change c2UnderlyingHom p q p q hq hq x = _ at h1
  refine ⟨x ^ k, ?_⟩
  rw [← coe_c2UnderlyingHom, map_zpow, h1, ← map_zpow, hk, e.apply_symm_apply]

/-- If the underlying map is onto $`\pi_{m+1}(S^p)`, and the suspension is onto
$`\pi_{m+2}(S^{p+1})`, the underlying map is onto after one more sign coordinate. -/
lemma surjective_c2Underlying_sign (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m) (hb1 : 1 ≤ b)
    [NeZero p] (hE : Function.Surjective (sphereSuspensionHom p m))
    (h : Function.Surjective (c2Underlying p q (m + 1) b hq (by omega))) :
    Function.Surjective (c2Underlying (p + 1) (q + 1) (m + 1 + 1) (b + 1) (by omega)
      (by omega)) := fun y ↦ by
  have : NeZero b := ⟨by omega⟩
  have : NeZero (m + 1 - b) := ⟨by omega⟩
  have : NeZero (m + 1 + 1 - (b + 1)) := ⟨by omega⟩
  let e := HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + 1 + 1)) (permSphere (signPerm p q hq))
    (permSphere_pt _)
  obtain ⟨z, hz⟩ := hE (e.symm y)
  obtain ⟨x, rfl⟩ := h z
  refine ⟨c2SignSuspensionHom p q (m + 1) b x, ?_⟩
  rw [← coe_c2UnderlyingHom, c2UnderlyingHom_c2SignSuspensionHom p q m b hq (by omega),
    coe_c2UnderlyingHom, hz]
  exact e.apply_symm_apply y

/-- The same with one more trivial coordinate. -/
lemma surjective_c2Underlying_triv (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m)
    [NeZero p] (hE : Function.Surjective (sphereSuspensionHom p m))
    (h : Function.Surjective (c2Underlying p q (m + 1) b hq (by omega))) :
    Function.Surjective (c2Underlying (p + 1) q (m + 1 + 1) b (by omega) (by omega)) := fun y ↦ by
  have : NeZero (m + 1 - b) := ⟨by omega⟩
  have : NeZero (m + 1 + 1 - b) := ⟨by omega⟩
  let e := HomotopyGroup.congrEquiv (X := Sphere (p + 1)) (x := Sphere.pt (p + 1))
    (trivRot (m + 1) b)
  obtain ⟨z, hz⟩ := hE (e y)
  obtain ⟨x, rfl⟩ := h z
  refine ⟨c2SuspensionHom p q (m + 1) b hq (by omega) x, e.injective ?_⟩
  rw [← hz, ← coe_c2UnderlyingHom, ← coe_c2UnderlyingHom]
  exact c2UnderlyingHom_c2SuspensionHom p q m b hq (by omega) x

end Suspend

/-! ## The Hopf map -/

section Hopf

/-- The unit sphere of $`\mathbb{R}^2 \oplus \mathbb{R}^2 = \mathbb{C}^2`; the real parts
come first. -/
def complexSphere : sphere (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 where
  toFun x := ⟨!₂[⟨x.1 (.inl 0), x.1 (.inl 1)⟩, ⟨x.1 (.inr 0), x.1 (.inr 1)⟩], by
    have h := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h ⊢
    linarith⟩
  invFun v := ⟨WithLp.toLp 2 (Sum.elim ![(v.1 0).re, (v.1 0).im] ![(v.1 1).re, (v.1 1).im]), by
    have h := mem_sphere_zero_iff_norm.1 v.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h ⊢
    linarith⟩
  left_inv x := Subtype.ext (PiLp.ext fun i ↦ by rcases i with i | i <;> fin_cases i <;> rfl)
  right_inv v := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Complex.equivRealProdCLM.symm.continuous.comp (f := fun x :
        sphere (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) 1 ↦ (x.1 (.inl 0), x.1 (.inl 1)))
        (by fun_prop)
    · exact Complex.equivRealProdCLM.symm.continuous.comp (f := fun x :
        sphere (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) 1 ↦ (x.1 (.inr 0), x.1 (.inr 1)))
        (by fun_prop)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    rcases i with i | i <;> fin_cases i
    · exact Complex.continuous_re.comp (f := fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        v.1 0) (by fun_prop)
    · exact Complex.continuous_im.comp (f := fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        v.1 0) (by fun_prop)
    · exact Complex.continuous_re.comp (f := fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        v.1 1) (by fun_prop)
    · exact Complex.continuous_im.comp (f := fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        v.1 1) (by fun_prop)

/-- The coordinates of a unit sphere, renamed. -/
def permCoord {ι ι' : Type} [Fintype ι] [Fintype ι'] (r : ι ≃ ι') :
    sphere (0 : EuclideanSpace ℝ ι) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ ι') 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ r).toHomeomorph.subtype fun x ↦ by simp

/-- The Hopf map in real coordinates, the coordinates renamed by `r` and `r'`. -/
def hopfRep {m n m' n' : ℕ} (r : Fin n ⊕ Fin (m + 1) ≃ Fin 2 ⊕ Fin 2)
    (r' : Fin 3 ≃ Fin n' ⊕ Fin (m' + 1)) : C(RepSphere m n, RepSphere m' n') :=
  ((homeomorphSphere.trans (permCoord r)).trans complexSphere |>.toContinuousMap |>
    hopfSphere2.comp |> ((permCoord r').trans homeomorphSphere.symm).toContinuousMap.comp)

/-- The Hopf map is bijective on $`\pi_k` for $`k \geq 3`. -/
lemma bijective_map_hopfRep {m n m' n' : ℕ} (r : Fin n ⊕ Fin (m + 1) ≃ Fin 2 ⊕ Fin 2)
    (r' : Fin 3 ≃ Fin n' ⊕ Fin (m' + 1)) {N : Type*} [Finite N] (hN : 3 ≤ Nat.card N)
    {x : RepSphere m n} {y : RepSphere m' n'} (h : hopfRep r r' x = y) :
    Function.Bijective (HomotopyGroup.map (N := N) (hopfRep r r') h) := by
  subst h
  let A := (homeomorphSphere.trans (permCoord r)).trans complexSphere
  let B := (permCoord r').trans (homeomorphSphere (m := m') (n := n')).symm
  have h1 := ((HomotopyGroup.homeomorphEquivOfEq (N := N) B rfl).bijective.comp
    (bijective_homotopyGroupMap_hopfSphere2 hN (A x))).comp
      (HomotopyGroup.homeomorphEquivOfEq (N := N) A rfl).bijective
  refine (congrArg Function.Bijective ?_).mp h1
  funext a
  induction a using Quotient.inductionOn with | h γ => ?_
  rfl

/-- The coordinates of the Hopf map. -/
lemma hopfRep_apply {m n m' n' : ℕ} (r : Fin n ⊕ Fin (m + 1) ≃ Fin 2 ⊕ Fin 2)
    (r' : Fin 3 ≃ Fin n' ⊕ Fin (m' + 1)) (x : RepSphere m n) (i : Fin 3) :
    let y : Fin 2 ⊕ Fin 2 → ℝ := fun j ↦ (toSphere x : RepSpace m n) (r.symm j)
    (toSphere (hopfRep r r' x) : RepSpace m' n') (r' i) =
      ![y (.inl 0) ^ 2 + y (.inl 1) ^ 2 - (y (.inr 0) ^ 2 + y (.inr 1) ^ 2),
        2 * (y (.inl 0) * y (.inr 0) + y (.inl 1) * y (.inr 1)),
        2 * (y (.inl 1) * y (.inr 0) - y (.inl 0) * y (.inr 1))] i := by
  intro y
  have h0 : (toSphere (hopfRep r r' x) : RepSpace m' n') (r' i) =
      (hopfSphere2 (complexSphere (permCoord r (homeomorphSphere x))) :
        EuclideanSpace ℝ (Fin 3)) (r'.symm (r' i)) := rfl
  have h1 : (complexSphere (permCoord r (homeomorphSphere x)) : EuclideanSpace ℂ (Fin 2)) =
      !₂[⟨y (.inl 0), y (.inl 1)⟩, ⟨y (.inr 0), y (.inr 1)⟩] := rfl
  rw [h0, coe_hopfSphere2_apply, h1, r'.symm_apply_apply]
  fin_cases i <;> simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring

/-- The coordinates of $`\mathbb{C}^2`, for complex conjugation as the action. -/
def conjIn : Fin 2 ⊕ Fin (1 + 1) ≃ Fin 2 ⊕ Fin 2 where
  toFun := Sum.elim ![.inl 1, .inr 1] ![.inr 0, .inl 0]
  invFun := Sum.elim ![.inr 1, .inl 0] ![.inr 0, .inl 1]
  left_inv := by decide
  right_inv := by decide

/-- The coordinates of $`\mathbb{R}^3`, for complex conjugation as the action. -/
def conjOut : Fin 3 ≃ Fin 1 ⊕ Fin (1 + 1) where
  toFun := ![.inr 1, .inr 0, .inl 0]
  invFun := Sum.elim ![2] ![1, 0]
  left_inv := by decide
  right_inv := by decide

/-- The coordinates of $`\mathbb{C}^2`, for $`(a, b) \mapsto (a, -b)` as the action. -/
def linIn : Fin 2 ⊕ Fin (1 + 1) ≃ Fin 2 ⊕ Fin 2 where
  toFun := Sum.elim ![.inr 0, .inr 1] ![.inl 1, .inl 0]
  invFun := Sum.elim ![.inr 1, .inr 0] ![.inl 0, .inl 1]
  left_inv := by decide
  right_inv := by decide

/-- The coordinates of $`\mathbb{R}^3`, for $`(a, b) \mapsto (a, -b)` as the action. -/
def linOut : Fin 3 ≃ Fin 2 ⊕ Fin (0 + 1) where
  toFun := ![.inr 0, .inl 0, .inl 1]
  invFun := Sum.elim ![1, 2] ![0]
  left_inv := by decide
  right_inv := by decide

/-- *The Hopf map* $`S^{1+2\sigma} \to S^{1+\sigma}`, equivariant for complex conjugation. -/
def hopfConj : C(RepSphere 1 2, RepSphere 1 1) := hopfRep conjIn conjOut

/-- *The Hopf map* $`S^{1+2\sigma} \to S^{2\sigma}`, equivariant for $`(a, b) \mapsto (a, -b)`. -/
def hopfLin : C(RepSphere 1 2, RepSphere 0 2) := hopfRep linIn linOut

/-- `hopfConj` is a based $`C_2`-map. -/
lemma isBasedEquivariant_hopfConj : IsBasedEquivariant hopfConj (pt 1 2) (pt 1 1) where
  base := by
    refine RepSphere.ext (PiLp.ext fun k ↦ ?_)
    obtain ⟨i, rfl⟩ := conjOut.surjective k
    refine (hopfRep_apply _ _ _ i).trans ?_
    fin_cases i <;> simp [pt, conjIn, conjOut]
  smul u x := by
    refine RepSphere.ext (PiLp.ext fun k ↦ ?_)
    obtain ⟨i, rfl⟩ := conjOut.surjective k
    rw [toSphere_smul]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    refine (hopfRep_apply _ _ _ i).trans ?_
    have h := hopfRep_apply conjIn conjOut x i
    fin_cases i <;> simp [toSphere_smul, signRep, conjIn, conjOut] at h ⊢
    · erw [h]
    · erw [h]
    · erw [h]
      ring

/-- `hopfLin` is a based $`C_2`-map. -/
lemma isBasedEquivariant_hopfLin : IsBasedEquivariant hopfLin (pt 1 2) (pt 0 2) where
  base := by
    refine RepSphere.ext (PiLp.ext fun k ↦ ?_)
    obtain ⟨i, rfl⟩ := linOut.surjective k
    refine (hopfRep_apply _ _ _ i).trans ?_
    fin_cases i <;> simp [pt, linIn, linOut]
  smul u x := by
    refine RepSphere.ext (PiLp.ext fun k ↦ ?_)
    obtain ⟨i, rfl⟩ := linOut.surjective k
    rw [toSphere_smul]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    refine (hopfRep_apply _ _ _ i).trans ?_
    have h := hopfRep_apply linIn linOut x i
    fin_cases i <;> simp [toSphere_smul, signRep, linIn, linOut] at h ⊢ <;>
      erw [h] <;> ring

/-- Composition with a based $`C_2`-map sends the constant map to the constant map. -/
lemma signMapsMap_const {m n m' n' : ℕ} {f : C(RepSphere m n, RepSphere m' n')}
    (hf : IsBasedEquivariant f (pt m n) (pt m' n')) (b : ℕ) :
    signMapsMap hf b (BasedEquivariantMaps.const pt_mem_fixedPoints) =
      BasedEquivariantMaps.const pt_mem_fixedPoints :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ hf.base)

/-- *Composition with a based* $`C_2`*-map that is onto on* $`\pi_a` carries a surjective underlying
map to a surjective underlying map. -/
lemma surjective_c2Underlying_comp {p q p' q' : ℕ}
    {f : C(RepSphere (p - q) q, RepSphere (p' - q') q')}
    (hf : IsBasedEquivariant f (pt _ _) (pt _ _)) (a b : ℕ) (hq : q ≤ p) (hq' : q' ≤ p')
    (hb : b ≤ a)
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (a - b) ⊕ Fin b) f hf.base))
    (h : Function.Surjective (c2Underlying p q a b hq hb)) :
    Function.Surjective (c2Underlying p' q' a b hq' hb) := by
  rw [surjective_c2Underlying_iff] at h ⊢
  intro y
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨x, rfl⟩ := h z
  refine ⟨HomotopyGroup.map (signMapsMap hf b)
    (signMapsMap_const hf b) x, ?_⟩
  induction x using Quotient.inductionOn with | h γ => ?_
  rfl

/-- Stem 1, weight 1: $`\pi^{C_2}_{3,2}(S^{2,1}) \to \pi_3(S^2)` is onto. -/
lemma surjective_c2Underlying_one_one : Function.Surjective
    (c2Underlying 2 1 3 2 (by norm_num) (by norm_num)) :=
  have : NeZero (3 - 2) := ⟨by norm_num⟩
  surjective_c2Underlying_comp (p := 3) (q := 2) isBasedEquivariant_hopfConj 3 2 (by norm_num) _ _
    (bijective_map_hopfRep _ _ (by simp) _).2
    (surjective_c2Underlying_self 3 2 (by norm_num) (by norm_num))

/-- Stem 1, weight 0: $`\pi^{C_2}_{3,2}(S^{2,2}) \to \pi_3(S^2)` is onto. -/
lemma surjective_c2Underlying_one_zero : Function.Surjective
    (c2Underlying 2 2 3 2 (by norm_num) (by norm_num)) :=
  have : NeZero (3 - 2) := ⟨by norm_num⟩
  surjective_c2Underlying_comp (p := 3) (q := 2) isBasedEquivariant_hopfLin 3 2 (by norm_num) _ _
    (bijective_map_hopfRep _ _ (by simp) _).2
    (surjective_c2Underlying_self 3 2 (by norm_num) (by norm_num))

/-- Stem 2, weight 2: $`\pi^{C_2}_{4,3}(S^{2,1}) \to \pi_4(S^2)` is onto. -/
lemma surjective_c2Underlying_two_two : Function.Surjective
    (c2Underlying 2 1 4 3 (by norm_num) (by norm_num)) :=
  surjective_c2Underlying_comp (p := 3) (q := 2) isBasedEquivariant_hopfConj 4 3 (by norm_num) _ _
    (bijective_map_hopfRep _ _ (by simp) _).2
    (surjective_c2Underlying_sign 2 1 2 2 (by norm_num) le_rfl (by norm_num)
      (surjective_sphereSuspensionHom (by norm_num)) surjective_c2Underlying_one_one)

/-- Stem 2, weight 1: $`\pi^{C_2}_{4,2}(S^{2,1}) \to \pi_4(S^2)` is onto. -/
lemma surjective_c2Underlying_two_one : Function.Surjective
    (c2Underlying 2 1 4 2 (by norm_num) (by norm_num)) :=
  surjective_c2Underlying_comp (p := 3) (q := 2) isBasedEquivariant_hopfConj 4 2 (by norm_num) _ _
    (bijective_map_hopfRep _ _ (by simp) _).2
    (surjective_c2Underlying_triv 2 2 2 2 (by norm_num) le_rfl
      (surjective_sphereSuspensionHom (by norm_num)) surjective_c2Underlying_one_zero)

end Hopf

/-! ## The exact sequence -/

section Sequence

variable {p q : ℕ}

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - q) q ∈ fixedPoints C₂ (RepSphere (p - q) q))
local notation "hS" c => pt_mem_fixedPoints (m := 0) (n := c)
local notation "hW" c => ConjMaps.const_mem_fixedPoints (hS c) hX

/-- The based $`C_2`-maps $`S^\sigma \to \Omega^{c\sigma}S^{p,q}` are the ones on
$`S^{(1+c)\sigma}`. -/
def repPiSucc (c : ℕ) (M : Type*) [DecidableEq M] [Nonempty M] :
    SignPi (hW c) (0 + 1) M ≃* RepPi p q (1 + c) M :=
  HomotopyGroup.homeomorphMulEquivOfEq (signConjHomeomorph (hS c) hX (isSmash 0 1 0 c))
    (signConjHomeomorph_const hX (hS c) (isSmash 0 1 0 c))

/-- If the underlying map is onto in one stem, the next weight is a subgroup of the one below. -/
lemma exists_injective_repPi (hq : q ≤ p) (n c a : ℕ) [NeZero n] (ha : a = n + 1 + c)
    (h : Function.Surjective (c2Underlying p q a c hq (by omega))) :
    ∃ r : RepPi p q (1 + c) (Fin n) →* RepPi p q c (Fin n), Function.Injective r := by
  have : NeZero (a - c) := ⟨by omega⟩
  have hs := surjective_map_of_equiv fixedIncl rfl
    ((finCongr (by omega : a - c = n + 1)).trans finSuccEquivLast)
    (surjective_fixedInclHom_of_c2Underlying p q c a hq (by omega) h)
  exact ⟨((repPiZero c _).toMonoidHom.comp (signRestrictHom (N := Fin n) (hW c) 0)).comp
    (repPiSucc c _).symm.toMonoidHom, (repPiZero c _).injective.comp
      ((injective_signRestrictHom_zero (hW c) hs).comp (repPiSucc c _).symm.injective)⟩

/-- The same, with the image: it is the kernel of a homomorphism to $`\pi_{n+1+c}(S^p)`, which is
onto if the underlying map is onto in this stem as well. -/
lemma exists_mulExact_repPi (hq : q ≤ p) (n c a : ℕ) [NeZero n] (ha : a = n + 2 + c)
    [NeZero (n + 1 + c)] (h : Function.Surjective (c2Underlying p q a c hq (by omega))) :
    ∃ (r : RepPi p q (1 + c) (Fin (n + 1)) →* RepPi p q c (Fin (n + 1)))
      (j : RepPi p q c (Fin (n + 1)) →* SpherePi p (n + 1 + c)),
      Function.Injective r ∧ Function.MulExact r j ∧
        (Function.Surjective (c2Underlying p q (n + 1 + c) c hq (by omega)) →
          Function.Surjective j) := by
  have : NeZero (a - c) := ⟨by omega⟩
  have : NeZero (n + 1 + c - c) := ⟨by omega⟩
  let o : Fin (n + 1) ≃ Option (Fin n) := finSuccEquivLast
  have hs := surjective_map_of_equiv fixedIncl rfl
    ((finCongr (by omega : a - c = n + 1 + 1)).trans (finSuccEquivLast.trans o.optionCongr))
    (surjective_fixedInclHom_of_c2Underlying p q c a hq (by omega) h)
  let A := (repPiCongr (p := p) (q := q) (1 + c) o).trans (repPiSucc c _).symm
  let B := (repPiCongr (p := p) (q := q) c o).trans (repPiZero c _).symm
  let C := (conjSpherePi hX c (Option (Fin n))).trans (repSpherePi p q hq _ (n + 1 + c) (by simp))
  have he := mulExact_signRestrictHom_fixedInclHom (N := Fin n) (hW c)
  refine ⟨(B.symm.toMonoidHom.comp (signRestrictHom (N := Option (Fin n)) (hW c) 0)).comp
    A.toMonoidHom, (C.toMonoidHom.comp (fixedInclHom (hW c) _)).comp B.toMonoidHom,
    B.symm.injective.comp ((injective_signRestrictHom_zero (hW c) hs).comp A.injective),
    fun x ↦ ?_, fun h' ↦ ?_⟩
  · refine (C.map_eq_one_iff.trans (he (B x))).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact ⟨A.symm y, by simp [hy]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨A y, by simp⟩
  · exact (C.surjective.comp (surjective_map_of_equiv fixedIncl rfl
      ((finCongr (by omega : n + 1 + c - c = n + 1)).trans o)
      (surjective_fixedInclHom_of_c2Underlying p q c (n + 1 + c) hq (by omega) h'))).comp
        B.surjective

end Sequence

/-! ## The stable stems -/

/-- $`\pi^{C_2}_{1,2} = 0`. -/
theorem c2StablePi_one_two : Nonempty (C2StablePi 1 2 ≃+ Unit) := by
  have : NeZero (4 - 3) := ⟨by norm_num⟩
  have : NeZero (3 - 2) := ⟨by norm_num⟩
  obtain ⟨r, hr⟩ := exists_injective_repPi (p := 3) (q := 1) (by norm_num) 1 2 4 rfl
    (surjective_c2Underlying_triv 2 1 2 2 (by norm_num) le_rfl
      (surjective_sphereSuspensionHom (by norm_num)) surjective_c2Underlying_one_one)
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi (p := 3) (q := 1) (a := 4) (b := 3) (s := 1) (w := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨B⟩ := c2Pi_addEquiv_c2StablePi (p := 3) (q := 1) (a := 3) (b := 2) (s := 0) (w := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨e⟩ := c2StablePi_zero_one
  have h0 : Subsingleton (C2Pi 3 1 3 2) := (Additive.ofMul.trans (B.trans e).toEquiv).subsingleton
  have h1 : Subsingleton (C2Pi 3 1 4 3) := hr.subsingleton
  have h2 : Subsingleton (C2StablePi 1 2) := (Additive.ofMul.trans A.toEquiv).symm.subsingleton
  exact RationalSphere.nonempty_addEquiv_unit _

/-- $`\pi^{C_2}_{2,3} = 0`. -/
theorem c2StablePi_two_three : Nonempty (C2StablePi 2 3 ≃+ Unit) := by
  have : NeZero (6 - 4) := ⟨by norm_num⟩
  have : NeZero (5 - 3) := ⟨by norm_num⟩
  obtain ⟨r, hr⟩ := exists_injective_repPi (p := 4) (q := 1) (by norm_num) 2 3 6 rfl
    (surjective_c2Underlying_triv 3 1 4 3 (by norm_num) (by norm_num)
      (surjective_sphereSuspensionHom (by norm_num))
      (surjective_c2Underlying_triv 2 1 3 3 (by norm_num) (by norm_num)
        SecondStem.surjective_sphereSuspensionHom_two_three surjective_c2Underlying_two_two))
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 1) (a := 6) (b := 4) (s := 2) (w := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨B⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 1) (a := 5) (b := 3) (s := 1) (w := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨e⟩ := c2StablePi_one_two
  have h0 : Subsingleton (C2Pi 4 1 5 3) := (Additive.ofMul.trans (B.trans e).toEquiv).subsingleton
  have h1 : Subsingleton (C2Pi 4 1 6 4) := hr.subsingleton
  have h2 : Subsingleton (C2StablePi 2 3) := (Additive.ofMul.trans A.toEquiv).symm.subsingleton
  exact RationalSphere.nonempty_addEquiv_unit _

/-- The kernel of a map from $`\mathbb{Z}` to a group in which every square is trivial is isomorphic
to $`\mathbb{Z}`. -/
lemma nonempty_mulEquiv_int_of_mulExact {A B C : Type*} [Group A] [Group B] [Group C]
    (r : A →* B) (j : B →* C) (hr : Function.Injective r) (he : Function.MulExact r j)
    (e : Additive B ≃+ ℤ) (h2 : ∀ c : C, c * c = 1) : Nonempty (Additive A ≃+ ℤ) := by
  let f : Additive A →+ ℤ := e.toAddMonoidHom.comp r.toAdditive
  have hf : Function.Injective f := e.injective.comp hr
  obtain ⟨y, hy⟩ := (he ((e.symm 1).toMul * (e.symm 1).toMul)).1 (by rw [map_mul, h2])
  have hy2 : f (Additive.ofMul y) = 2 := by
    change e (Additive.ofMul (r y)) = 2
    rw [hy, ofMul_mul, map_add, ofMul_toMul, e.apply_symm_apply]; rfl
  have hc : IsAddCyclic (Additive A) := isAddCyclic_of_injective f hf
  have hi : Infinite (Additive A) := Infinite.of_injective (fun n : ℤ ↦ n • Additive.ofMul y)
    fun m n h ↦ by
      have h' := congrArg f h
      simp only [map_zsmul, hy2, smul_eq_mul] at h'
      omega
  have h0 : Nat.card (Additive A) = 0 := Nat.card_eq_zero_of_infinite
  exact ⟨(zmodAddCyclicAddEquiv hc).symm.trans (ZMod.ringEquivCongr h0).toAddEquiv⟩

/-- $`\pi^{C_2}_{2,2} \cong \mathbb{Z}`. -/
theorem c2StablePi_two_two : Nonempty (C2StablePi 2 2 ≃+ ℤ) := by
  have : NeZero (6 - 4) := ⟨by norm_num⟩
  have : NeZero (5 - 3) := ⟨by norm_num⟩
  obtain ⟨r, j, hr, he, -⟩ := exists_mulExact_repPi (p := 4) (q := 2) (by norm_num) 1 3 6 rfl
    (surjective_c2Underlying_sign 3 1 4 2 (by norm_num) (by norm_num) (by norm_num)
      (surjective_sphereSuspensionHom (by norm_num))
      (surjective_c2Underlying_triv 2 1 3 2 (by norm_num) (by norm_num)
        SecondStem.surjective_sphereSuspensionHom_two_three surjective_c2Underlying_two_one))
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 2) (a := 6) (b := 4) (s := 2) (w := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨B⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 2) (a := 5) (b := 3) (s := 1) (w := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨e⟩ := c2StablePi_one_one
  obtain ⟨E⟩ := nonempty_mulEquiv_int_of_mulExact (A := C2Pi 4 2 6 4) (B := C2Pi 4 2 5 3) r j hr he
    (B.trans e) fun c ↦ by
      obtain ⟨b, rfl⟩ := surjective_sphereSuspensionHom (n := 3) (k := 3) (by norm_num) c
      rw [← map_mul, FirstStem.mul_self_eq_one_pi_four, map_one]
  exact ⟨A.symm.trans E⟩

/-- The order of the middle group of an exact sequence. -/
lemma card_eq_of_mulExact {A B C : Type*} [Group A] [Group B] [Group C] (i : A →* B) (r : B →* C)
    (he : Function.MulExact i r) : Nat.card B = Nat.card r.range * Nat.card i.range := by
  have h : r.ker = i.range := Subgroup.ext fun x ↦ he x
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup r.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange r).toEquiv, h]

section Four

/-- An exact sequence of orders two, four, two begins with an injection. -/
lemma injective_of_card {A B C : Type*} [Group A] [Group B] [Group C] (i : A →* B) (r : B →* C)
    (he : Function.MulExact i r) (hA : Nat.card A = 2) (hB : Nat.card B = 4)
    (hC : Nat.card C = 2) : Function.Injective i := by
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have h1 : Nat.card r.range ≤ 2 := hC ▸ Subgroup.card_le_card_group _
  have h2 : Nat.card i.range ≤ 2 := hA ▸ Nat.card_le_card_of_surjective _
    i.rangeRestrict_surjective
  have h3 : (4 : ℕ) = Nat.card r.range * Nat.card i.range :=
    hB.symm.trans (card_eq_of_mulExact i r he)
  exact (Function.Injective.of_comp_iff Subtype.val_injective i.rangeRestrict).2
    ((Nat.bijective_iff_surjective_and_card _).2
      ⟨i.rangeRestrict_surjective, by rw [hA]; nlinarith⟩).1

/-- A group isomorphic to $`\mathbb{Z}/2` has two elements. -/
lemma card_eq_two {G : Type*} [AddGroup G] (h : Nonempty (G ≃+ ZMod 2)) : Nat.card G = 2 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

local notation "hX" =>
  (pt_mem_fixedPoints : pt (5 - 1) 1 ∈ fixedPoints C₂ (RepSphere (5 - 1) 1))
local notation "F" => fun M : Type ↦
  HomotopyGroup M (Ω^ (Fin (4 + 1)) (RepSphere (5 - 1) 1) (pt (5 - 1) 1)) GenLoop.const

/-- The groups of the fibre are homotopy groups of $`S^5`. -/
lemma card_fibre (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (k : ℕ) [NeZero k]
    (hk : Fintype.card M + 5 = k) : Nat.card (F M) = Nat.card (SpherePi 5 k) :=
  Nat.card_congr (HomotopyGroup.loopSpaceMulEquiv.trans
    (repSpherePi 5 1 (by norm_num) _ k (by simpa using hk))).toEquiv

/-- The first fibre: $`\pi_6(S^5)` has two elements. -/
lemma card_fibre_one : Nat.card (F (Fin 1)) = 2 := by
  have b1 := bijective_sphereSuspensionHom (n := 3) (k := 3) (by norm_num) (by norm_num)
  have b2 := bijective_sphereSuspensionHom (n := 4) (k := 4) (by norm_num) (by norm_num)
  refine (card_fibre _ 6 (by simp)).trans ?_
  rw [← Nat.card_congr (Equiv.ofBijective _ b2), ← Nat.card_congr (Equiv.ofBijective _ b1)]
  exact card_eq_two (G := Additive (SpherePi 3 4)) FirstStem.spherePi_three_four

/-- The second fibre: $`\pi_7(S^5)` has two elements. -/
lemma card_fibre_two : Nat.card (F (Option (Fin 1))) = 2 := by
  obtain ⟨e⟩ := SecondStem.nonempty_spherePi_add_two_addEquiv 2
  obtain ⟨e'⟩ := SecondStem.spherePi_three_five
  exact (card_fibre _ 7 (by simp)).trans
    (card_eq_two (G := Additive (SpherePi 5 7)) ⟨e.trans e'⟩)

/-- The other groups are stable stems. -/
lemma card_repPi_five (a b : ℕ) [NeZero (a - b)] (s w : ℤ) (h1 : b ≤ a) (h2 : (a : ℤ) - (5 : ℕ) = s)
    (h3 : (b : ℤ) - (1 : ℕ) = w) (h4 : C2StableRange 5 1 a b) (M : Type) [DecidableEq M]
    [Nonempty M] (o : M ≃ Fin (a - b)) :
    Nat.card (RepPi 5 1 b M) = Nat.card (C2StablePi s w) := by
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi (p := 5) (q := 1) (by norm_num) h1 h2 h3 h4
  exact Nat.card_congr ((repPiCongr b o).toEquiv.trans (Additive.ofMul.trans A.toEquiv))

/-- The fibre of the first sequence injects: $`\pi^{C_2}_{1,4}` has four elements. -/
lemma injective_signFiberMapHom_one :
    Function.Injective (signFiberMapHom (N := Fin 1) hX 4) := by
  have : NeZero (6 - 5) := ⟨by norm_num⟩
  have : NeZero (5 - 4) := ⟨by norm_num⟩
  refine injective_of_card _ _ (mulExact_signFiberMapHom_signRestrictHom hX 4) card_fibre_one ?_
    ((card_repPi_five 5 4 0 3 (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num, by norm_num⟩ _ (Equiv.refl _)).trans
        (card_eq_two c2StablePi_zero_three))
  refine (card_repPi_five 6 5 1 4 (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ _ (Equiv.refl _)).trans ?_
  obtain ⟨e⟩ := c2StablePi_one_four
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod]

/-- $`\pi^{C_2}_{2,4}` has four elements. -/
lemma card_c2StablePi_two_four : Nat.card (C2StablePi 2 4) = 4 := by
  have : NeZero (7 - 5) := ⟨by norm_num⟩
  have : NeZero (7 - 4) := ⟨by norm_num⟩
  have : NeZero (6 - 4) := ⟨by norm_num⟩
  let o1 : Option (Fin 1) ≃ Fin 2 := finSuccEquivLast.symm
  let o2 : Option (Option (Fin 1)) ≃ Fin 3 := o1.optionCongr.trans finSuccEquivLast.symm
  have g14 : Nat.card (RepPi 5 1 4 (Option (Fin 1))) = 2 :=
    (card_repPi_five 6 4 1 3 (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num, by norm_num⟩ _ o1).trans (card_eq_two c2StablePi_one_three)
  have g24 : Nat.card (RepPi 5 1 4 (Option (Option (Fin 1)))) = 1 := by
    refine (card_repPi_five 7 4 2 3 (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num, by norm_num⟩ _ o2).trans ?_
    obtain ⟨e⟩ := c2StablePi_two_three
    rw [Nat.card_congr e.toEquiv, Nat.card_unique]
  have g25 := card_repPi_five 7 5 2 4 (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ _ o1
  let i := signFiberMapHom (N := Option (Fin 1)) hX 4
  let r := signRestrictHom (N := Option (Fin 1)) hX 4
  have hr : Function.Surjective r := fun y ↦ exists_signRestrictHom_eq hX 4 y <|
    injective_signFiberMapHom_one (((mem_range_signBoundary_iff hX 4).1
      ⟨y, by rw [coe_signBoundaryHom]⟩).trans (map_one (signFiberMapHom (N := Fin 1) hX 4)).symm)
  have hsub : Subsingleton (RepPi 5 1 4 (Option (Option (Fin 1)))) :=
    (Nat.card_eq_one_iff_unique.1 g24).1
  have hi : Function.Injective i := (injective_iff_map_eq_one _).2 fun x hx ↦ by
    obtain ⟨a, rfl⟩ := (mem_range_signBoundary_iff hX 4).2 hx
    rw [← coe_signBoundaryHom, Subsingleton.elim a 1, map_one]
  rw [← g25, card_eq_of_mulExact i r (mulExact_signFiberMapHom_signRestrictHom hX 4),
    MonoidHom.range_eq_top.2 hr, Subgroup.card_top,
    ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, card_fibre_two, g14]

end Four

/-- $`\pi^{C_2}_{2,4} \cong \mathbb{Z}/2 \oplus \mathbb{Z}/2`. -/
theorem c2StablePi_two_four_value : Nonempty (C2StablePi 2 4 ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := c2StablePi_two_four
  have h := card_c2StablePi_two_four
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod] at h
  have h2 := (Nat.mul_left_cancel (by norm_num) (h.trans (by norm_num : 4 = 2 * 2)) : _ = 2)
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := isAddCyclic_of_prime_card h2
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr ((zmodAddCyclicAddEquiv hc).symm.trans
    (ZMod.ringEquivCongr h2).toAddEquiv))⟩

end AtlasOfSpheres
