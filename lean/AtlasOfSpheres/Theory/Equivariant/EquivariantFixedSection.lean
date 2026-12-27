import AtlasOfSpheres.Theory.Equivariant.EquivariantForget
import AtlasOfSpheres.Theory.Equivariant.EquivariantRational

/-!
# The section of the fixed-point map in weights $`\leq 0`, and the stable stem zero

For $`b \leq q` a map $`f : S^n \to S^{p-q}` gives the $`C_2`-map
$`f \wedge (S^{b\sigma} \subset S^{q\sigma})` with fixed points $`f`. So the fixed-point map
$`\pi^{C_2}_{n+b,b}(S^{p,q}) \to \pi_n(S^{p-q})` splits. In stem zero this gives
$$`\pi^{C_2}_{0,-k} \cong \pi_k \oplus \mathbb{Z} \; (k \geq 1 \text{ even}), \qquad
\pi^{C_2}_{0,-k} \cong \pi_k \oplus \mathbb{Z}/2 \; (k \text{ odd}).`

*Proof.* Let $`X = S^{p,q}` and $`M_b = \operatorname{Map}_*(S^{b\sigma}, X)^{C_2}`.

1. The evaluation $`M_b \to X^{C_2} = S^{p-q}` at the south pole has a section
   (`smashSection_south`), and it is injective on $`\pi_n` for $`n + b < p`.
2. So for $`n + b = p` its kernel is the image of the top fibre, $`\pi_n(\Omega^b X) =
   \pi_p(S^p) \cong \mathbb{Z}`, and $`\pi_n(M_b)` is $`\pi_n(S^{p-q})` times this image.
3. The kernel of $`\mathbb{Z} \to \pi_n(M_b)` is the image of the boundary map from
   $`\pi_{n+1}(M_{b-1})`. This group is again a product. The summand $`\pi_{n+1}(S^{p-q})` is
   torsion by Serre's theorem, so its image in $`\mathbb{Z}` is zero. On the image of
   $`\mathbb{Z}` the boundary map is multiplication by $`(-1)^k - 1`, up to an isomorphism,
   because the generator of $`C_2` acts on $`\pi_p(S^p)` by a sign
   (`mem_range_signBoundaryHom_iff`).

## Main results

* `AtlasOfSpheres.southHom`, `AtlasOfSpheres.secHom`: the fixed-point map and its section.
* `AtlasOfSpheres.nonempty_repPi_zero_mulEquiv`: the unstable group.
* `AtlasOfSpheres.c2StablePi_zero_neg_of_even`, `AtlasOfSpheres.c2StablePi_zero_neg_of_odd`: the
  stable stems.

*Generality.* The section is there for all $`S^{p,q}`, $`b \leq q` and all $`n`, so in every stem.

No source was read for this file. The values are atlas entries of the table `araki_iriye_low_stems`
and its continuations.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

namespace RepSphere

/-- Smashing with the south pole of `S^{n'σ}` does not change the trivial coordinates. -/
lemma toSphere_smash_south {m n : ℕ} (n' : ℕ) (x : RepSphere m n) (k : Fin (m + 1)) :
    (toSphere (smash m n 0 n' (x, southPole 0 n')) : RepSpace (m + 0) (n + n')) (Sum.inr k) =
      (toSphere x : RepSpace m n) (Sum.inr k) := by
  have h (m n : ℕ) (z : RepSphere m n) (k : Fin (m + 1)) :
      (toSphere z : RepSpace m n) (Sum.inr k) =
        (toPSph m n z : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m))) (repIndex m n (Sum.inr k)) := by
    rw [toPSph_apply, Equiv.symm_apply_apply]
  have hd : PSph.dep (toPSph 0 n' (southPole 0 n')) = 2 := by
    simp [PSph.dep, toPSph_apply, repIndex, southPole]; norm_num
  have h2 : PSph.den (toPSph m n x) (toPSph 0 n' (southPole 0 n')) = 4 := by
    rw [PSph.den, hd]; ring
  rw [h, h, toPSph_smash, PSph.reindex_apply]
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [repIndex, PSph.smash_apply, PSph.vec, h2, hd]
    simp [PSph.dep]
    ring
  · have h1 : (smashIndex m n 0 n').symm (Sum.inr i) = Sum.inl (Sum.inr i) :=
      (Equiv.symm_apply_eq _).2 rfl
    simp [repIndex, PSph.smash_apply, PSph.vec, hd, h1, h2]
    ring

/-- The smash of the south poles is the south pole. -/
lemma smash_south (n n' : ℕ) :
    smash 0 n 0 n' (southPole 0 n, southPole 0 n') = southPole 0 (n + n') := by
  have hf : smash 0 n 0 n' (southPole 0 n, southPole 0 n') ∈
      fixedPoints C₂ (RepSphere (0 + 0) (n + n')) := fun u ↦ by
    rw [← smash_smul, southPole_mem_fixedPoints u, southPole_mem_fixedPoints u]
  refine RepSphere.ext (PiLp.ext fun s ↦ ?_)
  rcases s with j | k
  · rw [(mem_fixedPoints_iff _).1 hf j]
    simp [southPole]
  · rw [toSphere_smash_south]
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp [southPole]

end RepSphere

open RepSphere

section Section

variable (p q b k : ℕ) (hk : 0 + (b + k) = q)

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - q) q ∈ fixedPoints C₂ (RepSphere (p - q) q))

/-- $`x \wedge y`, for $`x \in S^{p-q}` and $`y \in S^{b\sigma}`, as a point of $`S^{p,q}`. -/
def smashIncl : C(RepSphere (p - q) 0 × RepSphere 0 b, RepSphere (p - q) q) :=
  ⟨fun z ↦ RepSphere.congr rfl hk (smash (p - q) 0 0 (b + k)
      (z.1, smash 0 b 0 k (z.2, southPole 0 k))), by
    fun_prop⟩

/-- The formula for `smashIncl`. -/
lemma smashIncl_apply (x : RepSphere (p - q) 0) (y : RepSphere 0 b) :
    smashIncl p q b k hk (x, y) = RepSphere.congr rfl hk (smash (p - q) 0 0 (b + k)
      (x, smash 0 b 0 k (y, southPole 0 k))) := rfl

/-- The section of the evaluation at the south pole. -/
def smashSection : C(RepSphere (p - q) 0, SignMaps (RepSphere (p - q) q) (pt (p - q) q) b) :=
  signFamily (smashIncl p q b k hk)
    (fun x ↦ by
      rw [smashIncl_apply, (isSmash 0 b 0 k).apply_left]
      exact (congrArg _ ((isSmash (p - q) 0 0 (b + k)).apply_right x)).trans (congr_pt rfl hk))
    (fun x u y ↦ by
      rw [smashIncl_apply, smashIncl_apply, ← congr_smul, ← smash_smul, ← smash_smul,
        southPole_mem_fixedPoints u, smul_eq_self u x])

/-- The section is based. -/
lemma smashSection_pt : smashSection p q b k hk (pt (p - q) 0) = BasedEquivariantMaps.const hX :=
  Subtype.ext (ContinuousMap.ext fun y ↦ by
    refine (smashIncl_apply p q b k hk _ y).trans ?_
    exact (congrArg _ ((isSmash (p - q) 0 0 (b + k)).apply_left _)).trans (congr_pt rfl hk))

/-- The fixed sphere of the sphere with trivial action. -/
def trivSphere (m : ℕ) : Sphere m ≃ₜ RepSphere m 0 :=
  (fixedPointsHomeomorph m 0).symm.trans
    ((Homeomorph.setCongr (Set.eq_univ_of_forall fun x u ↦ smul_eq_self u x)).trans
      (Homeomorph.Set.univ _))

/-- The homeomorphism `trivSphere` is based. -/
lemma trivSphere_pt (m : ℕ) : trivSphere m (Sphere.pt m) = pt m 0 := by
  have h := (Homeomorph.symm_apply_eq _).2 (fixedPointsHomeomorph_pt (m := m) (n := 0)).symm
  exact congrArg Subtype.val h

/-- The value of the section at the south pole, in the fixed sphere. -/
lemma smashSection_south (x : Sphere (p - q)) :
    fixedPointsHomeomorph (p - q) q (evalSouth _ _ b (smashSection p q b k hk (trivSphere _ x))) =
      x := by
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  change (toSphere (smashIncl p q b k hk (trivSphere _ x, southPole 0 b)) :
    RepSpace (p - q) q) (Sum.inr i) = _
  rw [smashIncl_apply, smash_south, toSphere_congr]
  refine (toSphere_smash_south (b + k) (trivSphere _ x) i).trans ?_
  exact congrArg (fun z : Sphere (p - q) ↦ (z : EuclideanSpace ℝ (Fin (p - q + 1))) i)
    ((fixedPointsHomeomorph (p - q) 0).apply_symm_apply x)

end Section

/-! ## The value at the south pole and the adjunction -/

section Compat

universe u
variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (c : ℕ)

local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)
local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)
local notation "W" => ConjMaps hS hx₀
local notation "cW" => ConjMaps.const hS hx₀
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hx₀
local notation "L" => ConjMaps hpt hW
local notation "cL" => ConjMaps.const hpt hW

/-- The adjunction and the value at the south pole. -/
lemma signConjHomeomorph_south (b : ℕ) (f : SignMaps W cW b) :
    (signConjHomeomorph hS hx₀ (isSmash 0 b 0 c) f).1 (southPole 0 (b + c)) =
      (f.1 (southPole 0 b)).map (southPole 0 c) :=
  (congrArg _ (smash_south b c).symm).trans
    (signConjHomeomorph_apply hS hx₀ (isSmash 0 b 0 c) f _ _)

/-- The value at the south pole does not change under the restriction. -/
lemma evalSouth_signMapsAddTwo (f : SignMaps L cL 1) :
    evalSouth X x₀ (2 + c) (signMapsAddTwoHomeomorph hx₀ c f) =
      evalSouth X x₀ (1 + c) (signMapsAddOneHomeomorph hx₀ c (restrictEquator 0 f)) := by
  refine Subtype.ext ((signConjHomeomorph_south hx₀ c 2 _).trans
    (Eq.trans ?_ (signConjHomeomorph_south hx₀ c 1 _).symm))
  refine congrArg (fun w : W ↦ w.map (southPole 0 c)) ?_
  refine ((congrArg _ (smash_south 1 1).symm).trans
    (signConjHomeomorph_apply hpt hW (isSmash 0 1 0 1) f _ _)).trans ?_
  change _ = (f.1 (equator (southPole 0 0))).map (southPole 0 1)
  rw [equator_southPole]

/-- The value at the south pole, one step below. -/
lemma evalSouth_signMapsAddOne (f : SignMaps L cL 0) :
    evalSouth X x₀ (1 + c) (signMapsAddOneHomeomorph hx₀ c f) =
      evalSouth X x₀ c (conjSouthHomeomorph hS hx₀
        (restrictEquator 0 (conjSouthHomeomorph hpt hW f))) := by
  refine Subtype.ext ((signConjHomeomorph_south hx₀ c 1 _).trans ?_)
  refine congrArg (fun w : W ↦ w.map (southPole 0 c)) ?_
  change _ = (conjSouthHomeomorph hpt hW f).1 (equator (southPole 0 0))
  rw [equator_southPole]
  rfl

end Compat

/-! ## The boundary of a class of the fibre -/

section Boundary

universe u
variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (c : ℕ) {N : Type*} [Finite N] [DecidableEq N] [Nontrivial N]

local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)
local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)
local notation "W" => ConjMaps hS hx₀
local notation "cW" => ConjMaps.const hS hx₀
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hx₀
local notation "L" => ConjMaps hpt hW
local notation "cL" => ConjMaps.const hpt hW
local notation "hL" => ConjMaps.const_mem_fixedPoints hpt hW

/-- *The boundary of a class of the fibre*, if the generator of $`C_2` acts on
$`\pi_*(\Omega^{c\sigma}X)` by the power $`e`: it is the power $`e - 1`. -/
theorem exists_mulEquiv_signBoundaryHom_stepIncl_zpow (e : ℤ)
    (hτ : ∀ z : HomotopyGroup (Option N ⊕ Fin (0 + 1)) W cW,
      HomotopyGroup.map (tauMap W) (hW (-1)) z = z ^ e) :
    ∃ φ : HomotopyGroup (Option N) (Ω^ (Fin (0 + 1)) W cW) GenLoop.const ≃*
        HomotopyGroup N (Ω^ (Fin (0 + 1)) L cL) GenLoop.const,
      ∀ g, signBoundaryHom (N := N) hL 0 (stepIncl hx₀ c N g) = φ g ^ (e - 1) := by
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
    Θ (Θ.symm (ce (Γ g)) ^ (e - 1))
  rw [hτ, map_zpow Θ, Θ.apply_symm_apply, ← map_inv, ← map_zpow ce, mul_inv_rev, inv_inv,
    zpow_sub_one]

end Boundary

/-! ## Fixed points and section on homotopy groups -/

section Groups

variable (p q : ℕ)

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - q) q ∈ fixedPoints C₂ (RepSphere (p - q) q))
local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)
local notation "hS" c => pt_mem_fixedPoints (m := 0) (n := c)
local notation "hL" c => ConjMaps.const_mem_fixedPoints hpt
  (ConjMaps.const_mem_fixedPoints (hS c) hX)

variable (M : Type) [DecidableEq M] [Nonempty M]

/-- The fixed-point map, for any index type. -/
def southHom (b : ℕ) : RepPi p q b M →* HomotopyGroup M (Sphere (p - q)) (Sphere.pt (p - q)) :=
  (HomotopyGroup.homeomorphMulEquivOfEq (N := M) (fixedPointsHomeomorph (p - q) q)
    fixedPointsHomeomorph_pt).toMonoidHom.comp (HomotopyGroup.mapHom (evalSouth _ _ b) rfl)

/-- The section of the fixed-point map: $`f \mapsto f \wedge (S^{b\sigma} \subset S^{q\sigma})`. -/
def secHom (b k : ℕ) (hk : 0 + (b + k) = q) :
    HomotopyGroup M (Sphere (p - q)) (Sphere.pt (p - q)) →* RepPi p q b M :=
  HomotopyGroup.mapHom ((smashSection p q b k hk).comp ⟨trivSphere _, (trivSphere _).continuous⟩)
    ((congrArg _ (trivSphere_pt _)).trans (smashSection_pt p q b k hk))

/-- `secHom` is a section of the fixed-point map. -/
lemma southHom_secHom (b k : ℕ) (hk : 0 + (b + k) = q)
    (x : HomotopyGroup M (Sphere (p - q)) (Sphere.pt (p - q))) :
    southHom p q M b (secHom p q M b k hk x) = x := by
  induction x using Quotient.inductionOn with | h γ => ?_
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun w ↦ ?_)
  exact smashSection_south p q b k hk (γ w)

variable {M} in
/-- The fixed-point map is injective below the stem zero. -/
lemma injective_southHom (b n : ℕ) (hq : q ≤ p) (o : M ≃ Fin n) (h : n + b < p) :
    Function.Injective (southHom p q M b) := by
  have h1 : Function.Injective (HomotopyGroup.map (N := Fin n)
      (evalSouth (RepSphere (p - q) q) (pt (p - q) q) b)
      (x := BasedEquivariantMaps.const hX) (y := (⟨pt (p - q) q, hX⟩ : fixedPoints C₂ _)) rfl) :=
    (cubeLifting_evalSouth_repSphere (n := n + 1) hq (.inr (by omega))).injective_map rfl
  intro x y hxy
  replace hxy := (HomotopyGroup.homeomorphMulEquivOfEq (N := M) (fixedPointsHomeomorph (p - q) q)
    fixedPointsHomeomorph_pt).injective hxy
  apply (HomotopyGroup.congrEquiv o).injective
  apply h1
  induction x using Quotient.inductionOn with | h γ => ?_
  induction y using Quotient.inductionOn with | h δ => ?_
  exact congrArg (HomotopyGroup.congrEquiv o) hxy

variable {M}

/-- The fixed-point map does not change under the restriction. -/
lemma southHom_repPiTwo (c : ℕ) (x : SignPi (hL c) (0 + 1) M) :
    southHom p q M (2 + c) (repPiTwo c M x) =
      southHom p q M (1 + c) (repPiOne c M (signRestrictHom (hL c) 0 x)) := by
  induction x using Quotient.inductionOn with | h γ => ?_
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun w ↦ ?_)
  exact congrArg (fixedPointsHomeomorph (p - q) q) (evalSouth_signMapsAddTwo hX c (γ w))

/-- The fixed-point map does not change under the restriction, one step below. -/
lemma southHom_repPiOne (c : ℕ) {N : Type} [Finite N] [DecidableEq N] [Nontrivial N]
    (x : SignPi (hL c) 0 (Option N)) :
    southHom p q (Option N) (1 + c) (repPiOne c _ x) =
      southHom p q (Option N) c (repPiZero c _ (stepRestrict hX c N x)) := by
  induction x using Quotient.inductionOn with | h γ => ?_
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun w ↦ ?_)
  exact congrArg (fixedPointsHomeomorph (p - q) q) (evalSouth_signMapsAddOne hX c (γ w))

variable {n : ℕ} [Nontrivial (Fin n)] (c k : ℕ)

/-- The group of the fibre is $`\pi_p(S^p) \cong \mathbb{Z}`. -/
lemma nonempty_loopLoop_int (hq : q ≤ p) (hn : n + 2 + c = p) :
    Nonempty (Additive (HomotopyGroup (Fin n) (Ω^ (Fin (0 + 1))
      (ConjMaps hpt (ConjMaps.const_mem_fixedPoints (hS c) hX))
      (ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints (hS c) hX))) GenLoop.const) ≃+ ℤ) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨e⟩ := spherePi_self' p (by omega)
  exact ⟨((loopLoopConjPi c (Fin n)).trans
    (repSpherePi p q hq _ p (by simp; omega))).toAdditive.trans e⟩

/-- The generator of $`C_2` acts on $`\pi_{n+2}(\Omega^{c\sigma}S^{p,q})` by the sign
$`(-1)^{c+q}`. -/
lemma map_tauMap_conjRepSphere (hq : q < p) (hn : n + 2 + c = p)
    (z : HomotopyGroup (Option (Fin n) ⊕ Fin (0 + 1)) (ConjMaps (hS c) hX)
      (ConjMaps.const (hS c) hX)) :
    HomotopyGroup.map (tauMap (ConjMaps (hS c) hX))
      (ConjMaps.const_mem_fixedPoints (hS c) hX (-1)) z = z ^ ((-1 : ℤ) ^ (c + q)) := by
  have : NeZero (p - q) := ⟨by omega⟩
  apply (conjSpherePi hX c _).injective
  rw [conjSpherePi_tauMap, map_tauMap_repSphere p q hq.le (by omega) (by simp; omega), ← zpow_mul,
    ← pow_add, add_comm q c, map_zpow]

/-- *The image of the boundary map* $`\pi^{C_2}_{0,-k-1} \to \mathbb{Z}` are the multiples of
$`(-1)^k - 1`. -/
lemma mem_range_signBoundaryHom_iff (hq : q < p) (hn : n + 2 + c = p) (hk : 0 + (1 + c + k) = q)
    (hT : IsMulTorsion (HomotopyGroup (Option (Fin n)) (Sphere (p - q)) (Sphere.pt (p - q))))
    (h : HomotopyGroup (Fin n) (Ω^ (Fin (0 + 1))
      (ConjMaps hpt (ConjMaps.const_mem_fixedPoints (hS c) hX))
      (ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints (hS c) hX))) GenLoop.const) :
    (∃ y, signBoundaryHom (N := Fin n) (hL c) 0 y = h) ↔
      ∃ g, h = g ^ ((-1 : ℤ) ^ (c + q) - 1) := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_signBoundaryHom_stepIncl_zpow (N := Fin n) hX c _
    (map_tauMap_conjRepSphere p q c hq hn)
  obtain ⟨e⟩ := nonempty_loopLoop_int p q (n := n) c hq.le hn
  constructor
  · rintro ⟨y, rfl⟩
    let P := southHom p q (Option (Fin n)) (1 + c)
    let t := (repPiOne (p := p) (q := q) c (Option (Fin n))).symm
      (secHom p q _ (1 + c) k hk (P (repPiOne c _ y)))
    have ht : signBoundaryHom (N := Fin n) (hL c) 0 t = 1 :=
      eq_one_of_isOfFinOrder_of_addEquiv_int e
        (MonoidHom.isOfFinOrder _ (MonoidHom.isOfFinOrder (repPiOne c _).symm.toMonoidHom
          (MonoidHom.isOfFinOrder _ (hT _))))
    have h1 : stepRestrict hX c (Fin n) (y * t⁻¹) = 1 := by
      apply (repPiZero (p := p) (q := q) c _).injective
      apply injective_southHom p q c (n + 1) hq.le finSuccEquivLast.symm (by omega)
      rw [← southHom_repPiOne, map_mul, map_inv, map_mul, map_inv, MulEquiv.apply_symm_apply,
        southHom_secHom, mul_inv_cancel, map_one, map_one]
    obtain ⟨g, hg⟩ := exists_stepIncl_eq hX c _ h1
    refine ⟨φ g, ?_⟩
    rw [← hφ, hg, map_mul, map_inv, ht, inv_one, mul_one]
  · rintro ⟨g, rfl⟩
    exact ⟨stepIncl hX c (Fin n) (φ.symm g), by rw [hφ, φ.apply_symm_apply]⟩

/-- *Stem zero in the weight* $`-k`: the group is $`\pi_n(S^{p-q})` times the quotient of
$`\mathbb{Z}` by the multiples of $`(-1)^k - 1`. -/
theorem nonempty_repPi_zero_mulEquiv (hq : q < p) (hn : n + 2 + c = p) (hk : 0 + (2 + c + k) = q)
    (hT : IsMulTorsion (HomotopyGroup (Option (Fin n)) (Sphere (p - q)) (Sphere.pt (p - q)))) :
    Nonempty (RepPi p q (2 + c) (Fin n) ≃*
      HomotopyGroup (Fin n) (Sphere (p - q)) (Sphere.pt (p - q)) ×
        (signFiberMapHom (N := Fin n) (hL c) 0).range) ∧
    ∀ h, signFiberMapHom (N := Fin n) (hL c) 0 h = 1 ↔ ∃ g, h = g ^ ((-1 : ℤ) ^ k - 1) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · let r := (southHom p q (Fin n) (2 + c)).comp (repPiTwo (p := p) (q := q) c (Fin n)).toMonoidHom
    have hr (x) : r x = 1 ↔ signRestrictHom (hL c) 0 x = 1 := by
      change southHom p q _ (2 + c) (repPiTwo c _ x) = 1 ↔ _
      rw [southHom_repPiTwo, map_eq_one_iff _
        (injective_southHom p q (1 + c) n hq.le (Equiv.refl _) (by omega)), MulEquiv.map_eq_one_iff]
    obtain ⟨E⟩ := nonempty_mulEquiv_prod_of_section
      (signFiberMapHom (N := Fin n) (hL c) 0).range.subtype r Subtype.val_injective
      (fun x ↦ by
        rw [hr, mulExact_signFiberMapHom_signRestrictHom (N := Fin n) (hL c) 0 x]
        exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩)
      ((repPiTwo (p := p) (q := q) c (Fin n)).symm.toMonoidHom.comp (secHom p q _ (2 + c) k hk))
      fun x ↦ by
        change southHom p q _ (2 + c) (repPiTwo c _ ((repPiTwo c _).symm _)) = x
        rw [MulEquiv.apply_symm_apply, southHom_secHom]
    exact ⟨(repPiTwo c _).symm.trans E⟩
  · have h1 := mem_range_signBoundaryHom_iff p q c (k + 1) hq hn (by omega) hT h
    have h2 : (-1 : ℤ) ^ (c + q) = (-1) ^ k := by
      rw [show c + q = 2 * (c + 1) + k by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [h2] at h1
    rw [← h1, coe_signFiberMapHom, coe_signBoundaryHom]
    exact (mem_range_signBoundary_iff (hL c) 0).symm

end Groups

/-! ## The stable stems -/

/-- A stable group in the numbers used below. -/
lemma nonempty_spherePi_addEquiv_stableStem {k m n : ℕ} [NeZero n] (hm : m = k + 1 + 2)
    (hn : n = k + (k + 1) + 2) : Nonempty (Additive (SpherePi m n) ≃+ StableStem (k : ℤ)) := by
  subst hm hn
  exact ⟨AddEquiv.ofBijective (stableStemι k (k + 1))
    (Freudenthal.bijective_stableStemι (by omega))⟩

/-- *Stem zero in negative weights*, with the summand of the fibre still a quotient of
$`\mathbb{Z}`. -/
lemma exists_c2StablePi_neg {k : ℕ} (hk : 1 ≤ k) :
    ∃ (A B : Type) (_ : Group A) (_ : Group B) (f : A →* B), Function.Surjective f ∧
      Nonempty (Additive A ≃+ ℤ) ∧ (∀ h, f h = 1 ↔ ∃ g, h = g ^ ((-1 : ℤ) ^ k - 1)) ∧
      Nonempty (C2StablePi 0 (-(k : ℤ)) ≃+ Additive B × StableStem (k : ℤ)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * k + 5 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = k + 2 := ⟨_, rfl⟩
  have : Nontrivial (Fin (p - 2)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have : NeZero (p - 2) := ⟨by omega⟩
  have hT : IsMulTorsion (HomotopyGroup (Option (Fin (p - 2))) (Sphere (p - q))
      (Sphere.pt (p - q))) :=
    isMulTorsion_of_mulEquiv (HomotopyGroup.congrMulEquiv finSuccEquivLast.symm)
      (RationalSphere.isMulTorsion_spherePi (n := p - q) (i := p - 2 + 1) (by omega) (by omega)
        (by omega) fun h ↦ by omega)
  obtain ⟨⟨E⟩, hE⟩ := nonempty_repPi_zero_mulEquiv p q (n := p - 2) 0 k (by omega) (by omega)
    (by omega) hT
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi (p := p) (q := q) (a := p) (b := 2) (s := 0)
    (w := -(k : ℤ)) (by omega) (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by omega⟩
  obtain ⟨S⟩ := nonempty_spherePi_addEquiv_stableStem (k := k) (m := p - q) (n := p - 2)
    (by omega) (by omega)
  refine ⟨_, _, _, _, _, MonoidHom.rangeRestrict_surjective _,
    nonempty_loopLoop_int p q (n := p - 2) 0 (by omega) (by omega), fun h ↦ ?_,
    ⟨(A.symm.trans E.toAdditive).trans ((AddEquiv.prodAdditive _ _).trans
      (AddEquiv.prodComm.trans ((AddEquiv.refl _).prodCongr S)))⟩⟩
  rw [← hE h, Subtype.ext_iff]
  rfl

/-- $`\pi^{C_2}_{0,-k} \cong \mathbb{Z} \oplus \pi_k` for even $`k \geq 1`. -/
theorem c2StablePi_zero_neg_of_even {k : ℕ} (hk : 1 ≤ k) (he : Even k) :
    Nonempty (C2StablePi 0 (-(k : ℤ)) ≃+ ℤ × StableStem (k : ℤ)) := by
  obtain ⟨A, B, _, _, f, hf, ⟨e⟩, hker, ⟨E⟩⟩ := exists_c2StablePi_neg hk
  have hi : Function.Injective f := (injective_iff_map_eq_one _).2 fun h hh ↦ by
    obtain ⟨g, rfl⟩ := (hker h).1 hh
    rw [he.neg_one_pow, sub_self, zpow_zero]
  let F : Additive B ≃+ ℤ := (MulEquiv.ofBijective f ⟨hi, hf⟩).symm.toAdditive.trans e
  exact ⟨E.trans (F.prodCongr (AddEquiv.refl _))⟩

/-- $`\pi^{C_2}_{0,-k} \cong \mathbb{Z}/2 \oplus \pi_k` for odd $`k`. -/
theorem c2StablePi_zero_neg_of_odd {k : ℕ} (ho : Odd k) :
    Nonempty (C2StablePi 0 (-(k : ℤ)) ≃+ ZMod 2 × StableStem (k : ℤ)) := by
  obtain ⟨A, B, _, _, f, hf, ⟨e⟩, hker, ⟨E⟩⟩ := exists_c2StablePi_neg ho.pos
  have h2 (g : A) : g ^ ((-1 : ℤ) ^ k - 1) = g⁻¹ * g⁻¹ := by
    rw [ho.neg_one_pow, show ((-1 : ℤ) - 1) = -2 from rfl, zpow_neg, zpow_two, mul_inv_rev]
  obtain ⟨F⟩ := nonempty_addEquiv_zmod_two_of_ker f hf (fun g ↦ (hker g).trans
    ⟨fun ⟨h, hh⟩ ↦ ⟨h⁻¹, hh.trans (h2 h)⟩,
      fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [h2, inv_inv, hh]⟩⟩) e
  exact ⟨E.trans (F.prodCongr (AddEquiv.refl _))⟩

end AtlasOfSpheres
