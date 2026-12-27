import AtlasOfSpheres.Theory.Equivariant.EquivariantEvenHopf
import AtlasOfSpheres.Theory.Equivariant.EquivariantFixedSection

/-!
# Composition with the even Hopf map, and $`\pi^{C_2}_{1,0}`

The suspension of the Hopf map is a $`C_2`-map $`S^{4\sigma} \to S^3` (`hopfSusp`). Smashed with
$`S^{m+n\sigma}` it is a map $`S^{m+(4+n)\sigma} \to S^{3+m+n\sigma}`, and composition with it
goes from $`\pi^{C_2}_{s,w}` to $`\pi^{C_2}_{s+1,w+4}`. This gives $`\pi^{C_2}_{1,0}`, with eight
elements and exponent $`2`, and with the splitting in weight $`0` also $`\pi^{C_2}_{2,1}`.

*Proof.*

1. A map that is onto on homotopy groups stays so after a smash with a circle, if the suspension of
   the target is onto (`surjective_map_smashMapLeft_step`). So the composition is $`\eta` times the
   underlying class, and it is bijective from $`\pi_1` to $`\pi_2`.
2. The transfer $`\pi_s \to \pi^{C_2}_{s,w}`, the map from the fibre of the restriction to the
   equator, is natural for composition (`map_signFiberMapHom`).
3. The transfer $`\pi_2 \to \pi^{C_2}_{2,4}` is injective, since $`\pi^{C_2}_{2,3} = 0`. By 1
   and 2 so is $`\pi_1 \to \pi^{C_2}_{1,0}`.
4. The quotient $`\pi^{C_2}_{0,-1}` has exponent $`2`. So a square in $`\pi^{C_2}_{1,0}` is the
   transfer of some $`z`. It goes to a square in $`\pi^{C_2}_{2,4} \cong (\mathbb{Z}/2)^2`, which
   is trivial, so $`\eta z = 0` and $`z = 0`.

## Main results

* `AtlasOfSpheres.exists_hopfShift`: the map $`S^{m+(4+n)\sigma} \to S^{3+m+n\sigma}`.
* `AtlasOfSpheres.map_signFiberMapHom`: the transfer is natural.
* `AtlasOfSpheres.c2StablePi_one_zero`:
  $`\pi^{C_2}_{1,0} \cong (\mathbb{Z}/2)^2 \oplus \pi_1`.
* `AtlasOfSpheres.c2StablePi_two_one`: $`\pi^{C_2}_{2,1} \cong \mathbb{Z}/2 \oplus \pi_1`.

*Generality.* The lemmas on smash products and on the transfer are for all representation spheres
and all $`C_2`-spaces; the Hopf map enters only with `exists_hopfShift`.

No source was read for this file. The values are the atlas entries `araki_iriye_low_stems.s1_w0` and
`araki_iriye_low_stems.s2_w1`.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere Freudenthal

/-! ## Smashing a map with a circle -/

section Step

variable {m n k l m' n' : ℕ}

/-- The map `h ∧ 1` is based. -/
lemma smashMapLeft_pt (h : C(RepSphere m n, RepSphere k l)) (hh : h (pt m n) = pt k l) :
    smashMapLeft (m' := m') (n' := n') h hh (pt (m + m') (n + n')) = pt (k + m') (l + n') :=
  (congrArg _ ((smash_eq_pt_iff (pt m n) (pt m' n')).2 (.inl rfl)).symm).trans
    ((smashMapLeft_smash _ _ _ _).trans ((smash_eq_pt_iff _ _).2 (.inr rfl)))

/-- The map `h ∧ 1` is a $`C_2`-map if `h` is one. -/
lemma isBasedEquivariant_smashMapLeft {h : C(RepSphere m n, RepSphere k l)}
    (hh : IsBasedEquivariant h (pt m n) (pt k l)) :
    IsBasedEquivariant (smashMapLeft (m' := m') (n' := n') h hh.base)
      (pt (m + m') (n + n')) (pt (k + m') (l + n')) where
  base := smashMapLeft_pt h hh.base
  smul u w := by
    obtain ⟨⟨x, y⟩, rfl⟩ := isQuotientMap_smash.surjective w
    rw [← smash_smul, smashMapLeft_smash, smashMapLeft_smash, hh.smul, smash_smul]

/-- *Smashing with a circle keeps a map onto on homotopy groups*, one degree higher, if the
suspension of the target is onto there. -/
lemma surjective_map_smashMapLeft_step {a' b' r j : ℕ} [Unique (Fin b' ⊕ Fin a')] [NeZero r]
    (β : Fin l ⊕ Fin k ≃ Fin r) (κ : C(I, RepSphere a' b'))
    (hκ : ∀ s, PSph.Over (RepSphere.toPSph a' b' (κ s)) s)
    (h0 : ∀ s, s = 0 ∨ s = 1 → κ s = pt a' b')
    (h : C(RepSphere m n, RepSphere k l)) (hh : h (pt m n) = pt k l)
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (j + 1)) h hh))
    (hE : Function.Surjective (sphereSuspensionHom r j)) :
    Function.Surjective (HomotopyGroup.map (N := Fin (j + 2))
      (smashMapLeft (m' := a') (n' := b') h hh) (smashMapLeft_pt h hh)) := fun y ↦ by
  let e := HomotopyGroup.homeomorphEquivOfEq (N := Fin (j + 2)) (repToSphere (stepIndex a' b' β))
    (repToSphere_pt _)
  let e' := HomotopyGroup.homeomorphEquivOfEq (N := Fin (j + 1)) (repToSphere β)
    (repToSphere_pt _)
  obtain ⟨w, hw⟩ := hE (e y)
  obtain ⟨z, hz⟩ := hs (e'.symm w)
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep z
  let Q : GenLoop (Fin (j + 2)) (RepSphere (m + a') (n + b')) (pt _ _) :=
    ⟨⟨fun t ↦ smash m n a' b' (γ (Fin.init t), κ (t (Fin.last (j + 1)))), by
      have : Continuous fun t : I^(Fin (j + 2)) ↦ (Fin.init t : I^(Fin (j + 1))) :=
        continuous_pi fun i ↦ continuous_apply _
      fun_prop⟩, fun t ht ↦ by
      rw [← Fin.snoc_init_self t] at ht
      exact (smash_eq_pt_iff _ _).2 ((Cube.snoc_mem_boundary_iff.1 ht).imp (γ.2 _) (h0 _))⟩
  refine ⟨⟦Q⟧, e.injective (Eq.trans ?_ hw)⟩
  have hw' : w = e' (HomotopyGroup.map h hh ⟦γ⟧) := by
    refine (e'.apply_symm_apply w).symm.trans (congrArg e' hz.symm)
  rw [hw']
  exact underlying_suspension_core (a' := a') (b' := b') β κ hκ
    (GenLoop.map ⟨_, (repToSphere β).continuous⟩ (repToSphere_pt _) (GenLoop.map h hh γ))
    (GenLoop.map ⟨_, (repToSphere (stepIndex a' b' β)).continuous⟩ (repToSphere_pt _)
      (GenLoop.map (smashMapLeft (m' := a') (n' := b') h hh) (smashMapLeft_pt h hh) Q))
    (fun t ↦ h (γ t)) (fun _ ↦ rfl) fun t ↦
      congrArg (repToSphere (stepIndex a' b' β)) (smashMapLeft_smash h hh _ _)

/-- The step with a trivial circle. -/
lemma surjective_map_smashMapLeft_triv {r j : ℕ} [NeZero r] (hr : l + k = r)
    (h : C(RepSphere m n, RepSphere k l)) (hh : h (pt m n) = pt k l)
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (j + 1)) h hh))
    (hE : Function.Surjective (sphereSuspensionHom r j)) :
    Function.Surjective (HomotopyGroup.map (N := Fin (j + 2))
      (smashMapLeft (m' := 1) (n' := 0) h hh) (smashMapLeft_pt h hh)) :=
  surjective_map_smashMapLeft_step (finSumFinEquiv.trans (finCongr hr))
    ⟨fun s ↦ circleCube fun _ ↦ s, by fun_prop⟩ (fun s ↦ over_circleCube s)
    (fun _ hs ↦ circleCube_boundary _ ⟨0, hs⟩) h hh hs hE

/-- The step with a sign circle. -/
lemma surjective_map_smashMapLeft_sign {r j : ℕ} [NeZero r] (hr : l + k = r)
    (h : C(RepSphere m n, RepSphere k l)) (hh : h (pt m n) = pt k l)
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (j + 1)) h hh))
    (hE : Function.Surjective (sphereSuspensionHom r j)) :
    Function.Surjective (HomotopyGroup.map (N := Fin (j + 2))
      (smashMapLeft (m' := 0) (n' := 1) h hh) (smashMapLeft_pt h hh)) :=
  surjective_map_smashMapLeft_step (finSumFinEquiv.trans (finCongr hr))
    ⟨fun s ↦ repCube 1 fun _ ↦ s, by fun_prop⟩ (fun s ↦ over_repCube s)
    (fun _ hs ↦ repCube_boundary 1 _ ⟨0, hs⟩) h hh hs hE

end Step

/-! ## The even Hopf map, smashed with a representation sphere -/

/-- `hopfSusp` is onto on $`\pi_5`. -/
lemma surjective_map_hopfSusp_five : Function.Surjective (HomotopyGroup.map (N := Fin (3 + 2))
    hopfSusp isBasedEquivariant_hopfSusp.base) := fun y ↦ by
  have hc : collapse (pt 0 4) = pt (3 + 1) (0 + 0) :=
    (smash_eq_pt_iff _ _).2 (.inr (height_eq_pt (by simp [radius, sgnCo, pt])))
  obtain ⟨z, rfl⟩ := surjective_map_smashMapLeft_triv (j := 3) (r := 2) rfl hopfEven hopfEven_pt
    (bijective_map_hopfRep evenIn evenOut (by simp) hopfEven_pt).2
    SecondStem.surjective_sphereSuspensionHom_two_three y
  obtain ⟨w, rfl⟩ := (bijective_map_collapse hc).2 z
  refine ⟨w, ?_⟩
  induction w using Quotient.inductionOn with | h γ => ?_
  rfl

/-- There is a based $`C_2`-map $`S^{m+(4+n)\sigma} \to S^{3+m+n\sigma}` that is onto on
$`\pi_{m+n+5}`: the map `hopfSusp`, smashed with $`S^{m+n\sigma}`. -/
lemma exists_hopfShift (m n : ℕ) :
    ∃ (f : C(RepSphere m (4 + n), RepSphere (3 + m) n))
      (hf : IsBasedEquivariant f (pt _ _) (pt _ _)),
      Function.Surjective (HomotopyGroup.map (N := Fin (m + n + 3 + 2)) f hf.base) := by
  induction n with
  | zero =>
    induction m with
    | zero => exact ⟨hopfSusp, isBasedEquivariant_hopfSusp, surjective_map_hopfSusp_five⟩
    | succ m ih =>
      obtain ⟨f, hf, hs⟩ := ih
      refine ⟨smashMapLeft (m' := 1) (n' := 0) f hf.base, isBasedEquivariant_smashMapLeft hf, ?_⟩
      refine surjective_map_of_equiv _ _ (finCongr (by omega : m + 0 + 4 + 2 = m + 1 + 0 + 3 + 2))
        (surjective_map_smashMapLeft_triv (j := m + 0 + 4) (r := 3 + m) (by omega) f hf.base hs
          (surjective_sphereSuspensionHom (by omega)))
  | succ n ih =>
    obtain ⟨f, hf, hs⟩ := ih
    refine ⟨smashMapLeft (m' := 0) (n' := 1) f hf.base, isBasedEquivariant_smashMapLeft hf, ?_⟩
    refine surjective_map_of_equiv _ _ (finCongr (by omega : m + n + 4 + 2 = m + (n + 1) + 3 + 2))
      (surjective_map_smashMapLeft_sign (j := m + n + 4) (r := n + (3 + m)) rfl f hf.base hs
        (surjective_sphereSuspensionHom (by omega)))

/-! ## The transfer is natural -/

section Natural

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction C₂ X] [MulAction C₂ Y]
  [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y] {x₀ : X} {y₀ : Y}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (hy₀ : y₀ ∈ fixedPoints C₂ Y) {e : C(X, Y)}
  (he : IsBasedEquivariant e x₀ y₀) (b : ℕ)

/-- Composition with `e` commutes with the extension of generalized loops. -/
lemma signMapsMap_signFiberIncl (γ : Ω^ (Fin (b + 1)) X x₀) :
    signMapsMap he (b + 1) (signFiberIncl hx₀ b γ) =
      signFiberIncl hy₀ b (GenLoop.map e he.base γ) :=
  signMaps_ext fun x hx ↦ by
    rw [signFiberIncl_apply hy₀ b _ hx]
    exact congrArg e (signFiberIncl_apply hx₀ b γ hx)

/-- The map on generalized loops. -/
def genLoopMap : C(Ω^ (Fin (b + 1)) X x₀, Ω^ (Fin (b + 1)) Y y₀) :=
  ⟨GenLoop.map e he.base, GenLoop.continuous_map _ _⟩

omit [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y] in
/-- The map on generalized loops is based. -/
lemma genLoopMap_const : genLoopMap he b GenLoop.const = GenLoop.const :=
  GenLoop.map_const e he.base

/-- *The transfer is natural.* -/
lemma map_signFiberMapHom {M : Type} [Finite M] [DecidableEq M] [Nonempty M]
    (z : HomotopyGroup M (Ω^ (Fin (b + 1)) X x₀) GenLoop.const)
    (h : signMapsMap he (b + 1) (BasedEquivariantMaps.const hx₀) =
      BasedEquivariantMaps.const hy₀) :
    HomotopyGroup.map (signMapsMap he (b + 1)) h (signFiberMapHom (N := M) hx₀ b z) =
      signFiberMapHom (N := M) hy₀ b
        (HomotopyGroup.map (genLoopMap he b) (genLoopMap_const he b) z) := by
  induction z using Quotient.inductionOn with | h γ => ?_
  exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t ↦
    signMapsMap_signFiberIncl hx₀ hy₀ he b (γ t))

omit [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y] in
/-- The map on generalized loops is onto on homotopy groups if `e` is. -/
lemma surjective_map_genLoopMap {M : Type} [Finite M] [DecidableEq M] [Nonempty M]
    (h : Function.Surjective (HomotopyGroup.map (N := M ⊕ Fin (b + 1)) e he.base)) :
    Function.Surjective (HomotopyGroup.map (N := M) (genLoopMap he b)
      (genLoopMap_const he b)) := fun y ↦ by
  obtain ⟨z, hz⟩ := h (HomotopyGroup.loopSpaceEquiv y)
  obtain ⟨w, rfl⟩ := HomotopyGroup.loopSpaceEquiv.surjective z
  refine ⟨w, HomotopyGroup.loopSpaceEquiv.injective (Eq.trans ?_ hz)⟩
  induction w using Quotient.inductionOn with | h γ => ?_
  refine (HomotopyGroup.loopSpaceEquiv_mk _).trans ?_
  rw [HomotopyGroup.loopSpaceEquiv_mk]
  rfl

end Natural

/-! ## Groups of exponent 2 -/

/-- Two finite groups of exponent $`2` with the same number of elements are isomorphic. -/
lemma nonempty_addEquiv_of_exponent_two {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (hA : ∀ a : A, a + a = 0) (hB : ∀ b : B, b + b = 0)
    (h : Nat.card A = Nat.card B) : Nonempty (A ≃+ B) := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module (ZMod 2) A := AddCommGroup.zmodModule fun a ↦ (two_nsmul a).trans (hA a)
  let _ : Module (ZMod 2) B := AddCommGroup.zmodModule fun b ↦ (two_nsmul b).trans (hB b)
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A)
  have h2 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := B)
  rw [h1, h2, Nat.card_zmod] at h
  exact ⟨(LinearEquiv.ofFinrankEq A B (Nat.pow_right_injective le_rfl h)).toAddEquiv⟩

/-! ## Stem 1, weight 0 -/

section One

local notation "hX" =>
  (pt_mem_fixedPoints : pt (9 - 5) 5 ∈ fixedPoints C₂ (RepSphere (9 - 5) 5))
local notation "hY" =>
  (pt_mem_fixedPoints : pt (8 - 1) 1 ∈ fixedPoints C₂ (RepSphere (8 - 1) 1))

/-- The groups in the range of `C2StableRange` are stable stems. -/
lemma nonempty_repPi_addEquiv {p q : ℕ} (a b : ℕ) [NeZero (a - b)] (s w : ℤ) (hq : q ≤ p)
    (h1 : b ≤ a) (h2 : (a : ℤ) - p = s) (h3 : (b : ℤ) - q = w) (h4 : C2StableRange p q a b)
    (M : Type) [DecidableEq M] [Nonempty M] (o : M ≃ Fin (a - b)) :
    Nonempty (Additive (RepPi p q b M) ≃+ C2StablePi s w) := by
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi hq h1 h2 h3 h4
  exact ⟨(repPiCongr b o).toAdditive.trans A⟩

/-- The group $`\pi_{p+1}(S^p)` in the coordinates of the fibre has two elements. -/
lemma card_repSphere_stem_one {p q k : ℕ} [NeZero k] (hq : q ≤ p) (hp : 3 ≤ p) (hk : k = p + 1)
    (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (hK : Fintype.card K = k) :
    Nat.card (HomotopyGroup K (RepSphere (p - q) q) (pt (p - q) q)) = 2 :=
  (Nat.card_congr (repSpherePi p q hq K k hK).toEquiv).trans
    (card_eq_two (G := Additive (SpherePi p k)) (FirstStem.spherePi_succ' hp hk))

/-- $`\pi^{C_2}_{1,0}` has eight elements and exponent $`2`. -/
theorem c2StablePi_one_zero_aux :
    Nat.card (C2StablePi 1 0) = 8 ∧ ∀ x : C2StablePi 1 0, x + x = 0 := by
  have i1 : NeZero (10 - 5) := ⟨by norm_num⟩
  have i2 : NeZero (10 - 4) := ⟨by norm_num⟩
  have i3 : NeZero (9 - 4) := ⟨by norm_num⟩
  let o : Option (Fin 4) ≃ Fin 5 := finSuccEquivLast.symm
  let o' : Option (Option (Fin 4)) ≃ Fin 6 := o.optionCongr.trans finSuccEquivLast.symm
  -- the four groups
  obtain ⟨G⟩ := nonempty_repPi_addEquiv (p := 9) (q := 5) 10 5 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ _ o
  obtain ⟨Q⟩ := nonempty_repPi_addEquiv (p := 9) (q := 5) 9 4 0 (-1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ _ o
  obtain ⟨H⟩ := nonempty_repPi_addEquiv (p := 8) (q := 1) 10 5 2 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ _ o
  obtain ⟨K⟩ := nonempty_repPi_addEquiv (p := 8) (q := 1) 10 4 2 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ _ o'
  -- their values
  obtain ⟨eQ⟩ := c2StablePi_zero_neg_of_odd (k := 1) (by decide)
  obtain ⟨e1⟩ := FirstStem.stableStem_one
  obtain ⟨eH⟩ := c2StablePi_two_four_value
  obtain ⟨eK⟩ := c2StablePi_two_three
  let Q' : Additive (RepPi 9 5 4 (Option (Fin 4))) ≃+ ZMod 2 × ZMod 2 :=
    (Q.trans eQ).trans ((AddEquiv.refl _).prodCongr e1)
  have v2 : ∀ v : ZMod 2 × ZMod 2, v + v = 0 := by decide
  have hQ (x : RepPi 9 5 4 (Option (Fin 4))) : x * x = 1 :=
    Q'.injective ((map_add Q' (.ofMul x) (.ofMul x)).trans ((v2 _).trans (map_zero Q').symm))
  let H' := H.trans eH
  have hH (x : RepPi 8 1 5 (Option (Fin 4))) : x * x = 1 :=
    H'.injective ((map_add H' (.ofMul x) (.ofMul x)).trans ((v2 _).trans (map_zero H').symm))
  have hK : Subsingleton (RepPi 8 1 4 (Option (Option (Fin 4)))) :=
    (K.trans eK).toEquiv.subsingleton
  -- the transfer in weight 4 is injective
  let j := signFiberMapHom (N := Option (Fin 4)) hY 4
  have hj : Function.Injective j := (injective_iff_map_eq_one _).2 fun x hx ↦ by
    obtain ⟨a, rfl⟩ := (mem_range_signBoundary_iff hY 4).2 hx
    rw [← coe_signBoundaryHom, Subsingleton.elim a 1, map_one]
  -- composition with the Hopf map
  obtain ⟨f', hf', hs⟩ := exists_hopfShift 4 1
  let f : C(RepSphere (9 - 5) 5, RepSphere (8 - 1) 1) := f'
  have hf : IsBasedEquivariant f (pt _ _) (pt _ _) := hf'
  let i := signFiberMapHom (N := Option (Fin 4)) hX 4
  let ω := HomotopyGroup.map (N := Option (Fin 4)) (genLoopMap hf 4) (genLoopMap_const hf 4)
  let φ := HomotopyGroup.mapHom (N := Option (Fin 4)) (signMapsMap hf (4 + 1))
    (signMapsMap_const hf (4 + 1))
  have hφ (z) : φ (i z) = j (ω z) := map_signFiberMapHom hX hY hf 4 z _
  let E := HomotopyGroup.loopSpaceMulEquiv (M := Option (Fin 4)) (N := Fin (4 + 1))
    (X := RepSphere (9 - 5) 5) (x := pt _ _)
  let E' := HomotopyGroup.loopSpaceMulEquiv (M := Option (Fin 4)) (N := Fin (4 + 1))
    (X := RepSphere (8 - 1) 1) (x := pt _ _)
  have cF := (Nat.card_congr E.toEquiv).trans
    (card_repSphere_stem_one (k := 10) (by norm_num) (by norm_num) rfl _ (by simp))
  have cF' : Nat.card (HomotopyGroup (Option (Fin 4)) (Ω^ (Fin (4 + 1)) (RepSphere (8 - 1) 1)
      (pt (8 - 1) 1)) GenLoop.const) = 2 := by
    obtain ⟨e⟩ := SecondStem.nonempty_spherePi_add_two_addEquiv' (n := 8) (i := 10)
      (by norm_num) rfl
    obtain ⟨e'⟩ := SecondStem.spherePi_three_five
    exact (Nat.card_congr (E'.trans (repSpherePi 8 1 (by norm_num) _ 10 (by simp))).toEquiv).trans
      (card_eq_two (G := Additive (SpherePi 8 10)) ⟨e.trans e'⟩)
  have hω : Function.Injective ω := by
    have h1 : Function.Surjective ω := surjective_map_genLoopMap hf 4
      (surjective_map_of_equiv f hf.base (Fintype.equivFinOfCardEq (by simp)).symm hs)
    have : Finite (HomotopyGroup (Option (Fin 4)) (Ω^ (Fin (4 + 1)) (RepSphere (9 - 5) 5)
      (pt (9 - 5) 5)) GenLoop.const) := Nat.finite_of_card_ne_zero (by rw [cF]; norm_num)
    exact (h1.bijective_of_nat_card_le (cF.trans cF'.symm).le).1
  have hω1 : ω 1 = 1 := map_one (HomotopyGroup.mapHom (N := Option (Fin 4)) (genLoopMap hf 4)
    (genLoopMap_const hf 4))
  have hi : Function.Injective i := (injective_iff_map_eq_one _).2 fun z hz ↦ by
    refine hω (Eq.trans (hj ?_) hω1.symm)
    rw [← hφ, hz, map_one, map_one]
  let r := signRestrictHom (N := Option (Fin 4)) hX 4
  have he : Function.MulExact i r := mulExact_signFiberMapHom_signRestrictHom hX 4
  have h2 (x : RepPi 9 5 5 (Option (Fin 4))) : x * x = 1 := by
    obtain ⟨z, hz⟩ := (he (x * x)).1 ((map_mul r x x).trans (hQ _))
    have h3 : j (ω z) = 1 := by rw [← hφ, hz, map_mul]; exact hH _
    have h4 : z = 1 := hω ((hj (h3.trans (map_one j).symm)).trans hω1.symm)
    rw [← hz, h4, map_one]
  -- the restriction is onto
  have hr : Function.Surjective r := fun y ↦ by
    refine exists_signRestrictHom_eq hX 4 y ?_
    let T := (HomotopyGroup.loopSpaceMulEquiv (M := Fin 4) (N := Fin (4 + 1))
      (X := RepSphere (9 - 5) 5) (x := pt _ _)).trans
        (repSpherePi 9 5 (by norm_num) _ 9 (by simp))
    obtain ⟨Z⟩ := spherePi_self' 9 (by norm_num)
    refine T.injective (Additive.ofMul.injective (Z.injective ?_))
    have h5 := congrArg (fun v ↦ Z (.ofMul (T (signBoundaryHom hX 4 v)))) (hQ y)
    simp only [map_mul, map_one, ofMul_mul, ofMul_one, map_add, map_zero] at h5 ⊢
    omega
  have hc := card_eq_of_mulExact i r he
  rw [MonoidHom.range_eq_top.2 hr, Subgroup.card_top,
    ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, cF] at hc
  have cQ : Nat.card (RepPi 9 5 4 (Option (Fin 4))) = 4 := by
    rw [Nat.card_congr (Additive.ofMul.trans Q'.toEquiv), Nat.card_prod, Nat.card_zmod]
  rw [cQ] at hc
  refine ⟨(Nat.card_congr (Additive.ofMul.trans G.toEquiv)).symm.trans hc, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := G.surjective x
  rw [← map_add]
  exact (congrArg G (h2 y)).trans (map_zero G)

end One

/-- $`\pi^{C_2}_{1,0} \cong (\mathbb{Z}/2)^2 \oplus \pi_1`. -/
theorem c2StablePi_one_zero :
    Nonempty (C2StablePi 1 0 ≃+ (ZMod 2 × ZMod 2) × StableStem 1) := by
  obtain ⟨h1, h2⟩ := c2StablePi_one_zero_aux
  obtain ⟨e⟩ := FirstStem.stableStem_one
  have : Finite (C2StablePi 1 0) := Nat.finite_of_card_ne_zero (by rw [h1]; norm_num)
  obtain ⟨F⟩ := nonempty_addEquiv_of_exponent_two h2
    (by decide : ∀ v : (ZMod 2 × ZMod 2) × ZMod 2, v + v = 0)
    (by simp only [Nat.card_prod, Nat.card_zmod]; exact h1)
  exact ⟨F.trans ((AddEquiv.refl _).prodCongr e.symm)⟩

/-- $`\pi^{C_2}_{2,1} \cong \mathbb{Z}/2 \oplus \pi_1`. -/
theorem c2StablePi_two_one : Nonempty (C2StablePi 2 1 ≃+ ZMod 2 × StableStem 1) := by
  obtain ⟨h1, h2⟩ := c2StablePi_one_zero_aux
  obtain ⟨e⟩ := FirstStem.stableStem_one
  obtain ⟨S'⟩ := nonempty_c2StablePi_zero_addEquiv 1
  let S : C2StablePi 1 0 ≃+ StableStem 1 × C2StablePi 2 1 := S'
  have : Finite (C2StablePi 1 0) := Nat.finite_of_card_ne_zero (by rw [h1]; norm_num)
  have hi : Function.Injective fun x : C2StablePi 2 1 ↦ S.symm (0, x) := fun x y h ↦
    (Prod.ext_iff.1 (S.symm.injective h)).2
  have : Finite (C2StablePi 2 1) := Finite.of_injective _ hi
  have h3 (x : C2StablePi 2 1) : x + x = 0 := by
    have h := (map_add S.symm (0, x) (0, x)).trans (h2 _)
    exact (Prod.ext_iff.1 (S.symm.injective (h.trans (map_zero S.symm).symm))).2
  have h4 : Nat.card (C2StablePi 2 1) = 4 := by
    have h := (Nat.card_congr S.toEquiv).symm.trans h1
    rw [Nat.card_prod, Nat.card_congr e.toEquiv, Nat.card_zmod] at h
    exact Nat.mul_left_cancel (by norm_num) (h.trans (by norm_num : 8 = 2 * 4))
  obtain ⟨F⟩ := nonempty_addEquiv_of_exponent_two h3
    (by decide : ∀ v : ZMod 2 × ZMod 2, v + v = 0)
    (by simp only [Nat.card_prod, Nat.card_zmod]; exact h4)
  exact ⟨F.trans ((AddEquiv.refl _).prodCongr e.symm)⟩

end AtlasOfSpheres
