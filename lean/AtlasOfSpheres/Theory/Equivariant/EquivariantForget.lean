import AtlasOfSpheres.Theory.Equivariant.EquivariantRational
import AtlasOfSpheres.Theory.Classical.IteratedSuspension

/-!
# The underlying map in weight zero

*Theorem.* For $`s \geq 0` the forgetful map $`\pi^{C_2}_{s,0} \to \pi_s` has a section, and its
kernel is $`\pi^{C_2}_{s+1,1}`. So $`\pi^{C_2}_{s,0} \cong \pi_s \oplus \pi^{C_2}_{s+1,1}`
(`AtlasOfSpheres.nonempty_c2StablePi_zero_addEquiv`). In particular
$`\pi^{C_2}_{1,1} \cong \mathbb{Z}` (`AtlasOfSpheres.c2StablePi_one_one`).

*Proof.* Let $`L = \Omega^{q\sigma}S^{p,q}` with the action by conjugation, and $`m = p - q`.

1. For every $`C_2`-space $`Y` the boundary map of the fibre sequence
   $`\Omega Y \to \operatorname{Map}_*(S^\sigma, Y)^{C_2} \to Y^{C_2}` is the inclusion
   $`J : Y^{C_2} \to Y` on homotopy groups, up to an isomorphism (`loopSpace_signBoundary`). For
   $`Y = L` the space in the middle is $`\operatorname{Map}_*(S^{(q+1)\sigma}, S^{p,q})^{C_2}`.
2. So $`J` is onto on $`\pi_m`, because the next group is $`\pi^{C_2}_{0,1} = 0`
   (`surjective_fixedInclHom_sphere`).
3. The iterated suspension $`S^m \to \Omega^q S^p \cong L` therefore factors through $`J` up to
   homotopy, which gives a section of $`J_*` in Freudenthal's range
   (`Freudenthal.exists_section_of_surjective`). The long exact sequence becomes split short exact
   sequences.

## Main results

* `AtlasOfSpheres.loopSpace_signBoundary`, `AtlasOfSpheres.surjective_fixedInclHom_iff`: the
  boundary map and the inclusion of the fixed points.
* `AtlasOfSpheres.nonempty_repPi_split`: the splitting of the unstable groups.
* `AtlasOfSpheres.nonempty_c2StablePi_zero_addEquiv`, `AtlasOfSpheres.c2StablePi_one_one`.

*Generality.* The first part holds for every $`C_2`-space. The splitting is for weight $`0`: in
other weights the forgetful map need not be onto on $`\pi_0`.

No source was read for this file. The value of $`\pi^{C_2}_{1,1}` is the atlas entry
`araki_iriye_low_stems.s1_w1`.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere Freudenthal

universe u

/-! ## The boundary map and the inclusion of the fixed points -/

section Fixed

variable {Y : Type u} [TopologicalSpace Y] [MulAction C₂ Y] [ContinuousConstSMul C₂ Y] {y₀ : Y}
  (hy₀ : y₀ ∈ fixedPoints C₂ Y)

/-- The inclusion of the fixed points $`Y^{C_2} = \operatorname{Map}_*(S^0, Y)^{C_2}` into `Y`. -/
def fixedIncl : C(SignMaps Y y₀ 0, Y) :=
  ⟨fun f ↦ (evalSouth Y y₀ 0 f).1, continuous_subtypeVal.comp (evalSouth Y y₀ 0).continuous⟩

/-- The inclusion of the fixed points on homotopy groups. -/
def fixedInclHom (M : Type*) [DecidableEq M] [Nonempty M] :
    HomotopyGroup M (SignMaps Y y₀ 0) (BasedEquivariantMaps.const hy₀) →* HomotopyGroup M Y y₀ :=
  HomotopyGroup.mapHom fixedIncl rfl

variable {N : Type*} [Finite N] [DecidableEq N] [Nonempty N]

/-- *The boundary map over the fixed points is the inverse of their inclusion*, after the
loop-space shift. -/
theorem loopSpace_signBoundary
    (a : HomotopyGroup (Option N) (SignMaps Y y₀ 0) (BasedEquivariantMaps.const hy₀)) :
    HomotopyGroup.loopSpaceMulEquiv (signBoundary hy₀ 0 a) =
      (HomotopyGroup.congrMulEquiv optionSumFin (fixedInclHom hy₀ (Option N) a))⁻¹ := by
  induction a using Quotient.inductionOn with | h α => ?_
  obtain ⟨δ, hδ, hb⟩ := signBoundary_zero_mk hy₀ α
  rw [hb]
  refine (HomotopyGroup.loopSpaceMulEquiv_mk _).trans ?_
  have h1 : HomotopyGroup.congrMulEquiv optionSumFin (fixedInclHom hy₀ (Option N) ⟦α⟧) =
      (⟦GenLoop.congr y₀ optionSumFin (GenLoop.map fixedIncl rfl α)⟧ :
        HomotopyGroup (N ⊕ Fin (0 + 1)) Y y₀) :=
    (HomotopyGroup.congrMulEquiv_apply _ _).trans (HomotopyGroup.congrEquiv_mk _ _)
  rw [h1, HomotopyGroup.inv_spec (i := Sum.inr 0)]
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  erw [GenLoop.genLoopGenLoopEquiv_apply]
  rw [hδ]
  simp only [GenLoop.symmAt, GenLoop.coe_copy, GenLoop.congr_apply]
  have hu : (fun i : Option N ↦ if optionSumFin i = Sum.inr 0 then σ (w (Sum.inr 0))
      else w (optionSumFin i)) = optPt (σ (w (Sum.inr 0))) fun n ↦ w (Sum.inl n) := by
    funext i
    cases i with
    | none => simp [optionSumFin, optPt, piOptionEquivProdHomeomorph_symm_apply_none]
    | some n => simp [optionSumFin, optPt, piOptionEquivProdHomeomorph_symm_apply_some]
  rw [hu]
  erw [GenLoop.map_apply]
  rfl

/-- The boundary of a class is trivial exactly if its image in `Y` is. -/
lemma signBoundaryHom_zero_eq_one_iff
    (a : HomotopyGroup (Option N) (SignMaps Y y₀ 0) (BasedEquivariantMaps.const hy₀)) :
    signBoundaryHom (N := N) hy₀ 0 a = 1 ↔ fixedInclHom hy₀ (Option N) a = 1 := by
  rw [← (HomotopyGroup.loopSpaceMulEquiv (M := N) (N := Fin (0 + 1))).map_eq_one_iff,
    coe_signBoundaryHom, loopSpace_signBoundary, inv_eq_one, MulEquiv.map_eq_one_iff]

/-- The boundary map is onto exactly if the inclusion of the fixed points is. -/
lemma surjective_fixedInclHom_iff :
    Function.Surjective (fixedInclHom hy₀ (Option N)) ↔
      Function.Surjective (signBoundaryHom (N := N) hy₀ 0) := by
  let e := HomotopyGroup.loopSpaceMulEquiv (M := N) (N := Fin (0 + 1)) (X := Y) (x := y₀)
  let e' := HomotopyGroup.congrMulEquiv (X := Y) (x := y₀) (optionSumFin (N := N))
  have h (a) : e (signBoundaryHom (N := N) hy₀ 0 a) = (e' (fixedInclHom hy₀ (Option N) a))⁻¹ := by
    rw [coe_signBoundaryHom]; exact loopSpace_signBoundary hy₀ a
  refine ⟨fun hs y ↦ ?_, fun hs y ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hs (e'.symm (e y)⁻¹)
    exact ⟨a, e.injective (by rw [h, ha, e'.apply_symm_apply, inv_inv])⟩
  · obtain ⟨a, ha⟩ := hs (e.symm (e' y)⁻¹)
    refine ⟨a, e'.injective (inv_injective ?_)⟩
    rw [← h, ha, e.apply_symm_apply]

/-- If the restriction to the fixed points is trivial as a group, the inclusion is onto. -/
lemma surjective_fixedInclHom_of_subsingleton
    (h : Subsingleton (SignPi hy₀ (0 + 1) N)) :
    Function.Surjective (fixedInclHom hy₀ (Option N)) :=
  (surjective_fixedInclHom_iff hy₀).2 fun y ↦ by
    rw [coe_signBoundaryHom]
    exact (mem_range_signBoundary_iff hy₀ 0).2 (Subsingleton.elim (h := h) _ _)

/-- The restriction to the fixed points is injective if their inclusion is onto one degree
higher. -/
lemma injective_signRestrictHom_zero
    (h : Function.Surjective (fixedInclHom hy₀ (Option N))) :
    Function.Injective (signRestrictHom (N := N) hy₀ 0) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := (mulExact_signFiberMapHom_signRestrictHom hy₀ 0 x).1 hx
  obtain ⟨a, rfl⟩ := (surjective_fixedInclHom_iff hy₀).1 h g
  rw [coe_signBoundaryHom]
  exact (mem_range_signBoundary_iff hy₀ 0).1 ⟨a, rfl⟩

/-- The image of the restriction is the kernel of the inclusion of the fixed points. -/
lemma mulExact_signRestrictHom_fixedInclHom :
    Function.MulExact (signRestrictHom (N := Option N) hy₀ 0) (fixedInclHom hy₀ (Option N)) :=
  fun a ↦ (signBoundaryHom_zero_eq_one_iff hy₀ a).symm.trans
    ⟨fun h ↦ exists_signRestrictHom_eq hy₀ 0 a h, by
      rintro ⟨x, rfl⟩; exact signBoundaryHom_signRestrictHom hy₀ 0 x⟩

end Fixed

/-- A split short exact sequence of commutative groups. -/
lemma nonempty_mulEquiv_prod_of_section {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    (r : C →* A) (j : A →* B) (hr : Function.Injective r) (he : Function.MulExact r j)
    (τ : B →* A) (hτ : ∀ b, j (τ b) = b) : Nonempty (A ≃* B × C) := by
  have hj (c : C) : j (r c) = 1 := (he _).2 ⟨c, rfl⟩
  refine ⟨(MulEquiv.ofBijective (τ.coprod r) ⟨(injective_iff_map_eq_one _).2 ?_, fun a ↦ ?_⟩).symm⟩
  · rintro ⟨b, c⟩ h
    rw [MonoidHom.coprod_apply] at h
    have hb : b = 1 := by simpa [hτ, hj] using congrArg j h
    subst hb
    rw [map_one, one_mul] at h
    exact Prod.ext rfl (hr (h.trans (map_one r).symm))
  · obtain ⟨c, hc⟩ := (he ((τ (j a))⁻¹ * a)).1 (by rw [map_mul, map_inv, hτ, inv_mul_cancel])
    exact ⟨(j a, c), by rw [MonoidHom.coprod_apply, hc, mul_inv_cancel_left]⟩

/-! ## The spheres -/

/-- Whether a based map is bijective on homotopy groups depends only on the size of the index
type. -/
lemma bijective_map_of_equiv {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) {M M' : Type*} (e : M ≃ M')
    (h : Function.Bijective (HomotopyGroup.map (N := M) f hf)) :
    Function.Bijective (HomotopyGroup.map (N := M') f hf) := by
  have key : HomotopyGroup.map (N := M') f hf ∘ HomotopyGroup.congrEquiv e =
      HomotopyGroup.congrEquiv e ∘ HomotopyGroup.map (N := M) f hf := by
    funext a
    induction a using Quotient.inductionOn with | h γ => ?_
    change HomotopyGroup.map f hf (HomotopyGroup.congrEquiv e ⟦γ⟧) =
      HomotopyGroup.congrEquiv e (HomotopyGroup.map f hf ⟦γ⟧)
    erw [HomotopyGroup.congrEquiv_mk, HomotopyGroup.map_mk, HomotopyGroup.map_mk,
      HomotopyGroup.congrEquiv_mk]
    refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
    erw [GenLoop.map_apply, GenLoop.congr_apply, GenLoop.congr_apply, GenLoop.map_apply]
    rfl
  rw [← (HomotopyGroup.congrEquiv e).bijective.of_comp_iff, key]
  exact (HomotopyGroup.congrEquiv e).bijective.comp h

/-- The same for surjectivity. -/
lemma surjective_map_of_equiv {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) {M M' : Type*} (e : M ≃ M')
    (h : Function.Surjective (HomotopyGroup.map (N := M) f hf)) :
    Function.Surjective (HomotopyGroup.map (N := M') f hf) := fun b ↦ by
  obtain ⟨a, ha⟩ := h ((HomotopyGroup.congrEquiv e).symm b)
  refine ⟨HomotopyGroup.congrEquiv e a, ?_⟩
  rw [← (HomotopyGroup.congrEquiv e).apply_symm_apply b, ← ha]
  induction a using Quotient.inductionOn with | h γ => ?_
  erw [HomotopyGroup.congrEquiv_mk, HomotopyGroup.map_mk, HomotopyGroup.map_mk,
    HomotopyGroup.congrEquiv_mk]
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  erw [GenLoop.map_apply, GenLoop.congr_apply, GenLoop.congr_apply, GenLoop.map_apply]
  rfl

section Sphere

variable (p q : ℕ) (hq : q ≤ p) (c : ℕ)

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - q) q ∈ fixedPoints C₂ (RepSphere (p - q) q))
local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)
local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hX
local notation "L" => ConjMaps hpt hW
local notation "cL" => ConjMaps.const hpt hW
local notation "hL" => ConjMaps.const_mem_fixedPoints hpt hW

/-- $`\Omega^\sigma\Omega^{c\sigma}S^{p,q} \cong \Omega^{1+c}S^p`, without the action. -/
def conjConjHomeomorph : L ≃ₜ Ω^ (Fin (1 + c)) (Sphere p) (Sphere.pt p) :=
  ((((conjSphereHomeomorph hW 1).trans
    ((conjSphereHomeomorph hX c).genLoopHomeomorph (conjSphereHomeomorph_const hX c))).trans
    (GenLoop.genLoopGenLoopEquiv _)).trans
    ((c2UnderlyingHomeomorph p q hq).genLoopHomeomorph (c2UnderlyingHomeomorph_pt p q hq))).trans
    (GenLoop.congr _ finSumFinEquiv)

/-- The constant map goes to the constant loop. -/
lemma conjConjHomeomorph_const : conjConjHomeomorph p q hq c cL = GenLoop.const := by
  refine GenLoop.ext _ _ fun w ↦ ?_
  exact c2UnderlyingHomeomorph_pt p q hq

variable {p q}

/-- *The inclusion of the fixed points of* $`\Omega^{q\sigma}S^{p,q}`, $`q = 1 + c`, *is onto on*
$`\pi_m`, $`m = p - q`: the next group is $`\pi^{C_2}_{0,1} = 0`. -/
lemma surjective_fixedInclHom_sphere (hqc : q = 1 + c) (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (hp : m + q = p) :
    Function.Surjective (fixedInclHom hL (Fin m)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (p - (2 + c)) := ⟨by omega⟩
  obtain ⟨e⟩ := c2Pi_addEquiv_c2StablePi (p := p) (q := q) (a := p) (b := 2 + c) (s := 0) (w := 1)
    (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
  obtain ⟨e'⟩ := c2StablePi_zero_one
  have h0 : Subsingleton (RepPi p q (2 + c) (Fin (p - (2 + c)))) :=
    ((Additive.ofMul.trans (e.trans e').toEquiv)).subsingleton
  have h1 : Subsingleton (SignPi hL (0 + 1) (Fin n)) :=
    ((repPiTwo (p := p) (q := q) c (Fin n)).trans
      (repPiCongr (2 + c) (finCongr (by omega : n = p - (2 + c))))).toEquiv.subsingleton
  exact surjective_map_of_equiv fixedIncl rfl finSuccEquivLast.symm
    (surjective_fixedInclHom_of_subsingleton hL h1)

/-- *The splitting, unstably*: for `q = 1 + c`, `m = p - q` and `n + 3 < 2m`, the group
$`\pi_{n+1}(\operatorname{Map}_*(S^{q\sigma}, S^{p,q})^{C_2})` is the product of
$`\pi_{n+1+q}(S^p)` and $`\pi_{n+1}(\operatorname{Map}_*(S^{(q+1)\sigma}, S^{p,q})^{C_2})`. -/
theorem nonempty_repPi_split (hqc : q = 1 + c) (m : ℕ) (hm : 3 ≤ m) (hp : m + q = p) (n : ℕ)
    (hn : 1 ≤ n) (hnm : n + 3 < 2 * m) :
    Nonempty (RepPi p q (1 + c) (Fin (n + 1)) ≃*
      SpherePi p (n + 1 + (1 + c)) × RepPi p q (2 + c) (Fin (n + 1))) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hq : q ≤ p := by omega
  obtain ⟨g₀, hg₀, hb⟩ := exists_iteratedSuspension (1 + c) m p (by omega) (by omega)
  let e := conjConjHomeomorph p q hq c
  have he : e.symm GenLoop.const = cL := by
    rw [Homeomorph.symm_apply_eq]; exact (conjConjHomeomorph_const p q hq c).symm
  let g : C(Sphere m, L) := e.symm.toContinuousMap.comp g₀
  have hg : g (Sphere.pt m) = cL := by
    rw [ContinuousMap.comp_apply, hg₀]; exact he
  have hbg (k : ℕ) (hk : k + 2 < 2 * m) :
      Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) g hg) := by
    convert (HomotopyGroup.homeomorphEquivOfEq (N := Fin (k + 1)) e.symm he).bijective.comp
      (hb k hk) using 1
    exact (HomotopyGroup.map_comp_map _ _ _ _).symm
  have hs := surjective_fixedInclHom_sphere c hqc m hm hp
  let o (k : ℕ) : Fin (k + 1) ≃ Option (Fin k) := finSuccEquivLast
  obtain ⟨τ, hτ⟩ := exists_section_of_surjective (K := Option (Fin n)) g hg fixedIncl rfl hs
    (bijective_map_of_equiv g hg (o n) (hbg n (by omega)))
  obtain ⟨τ', hτ'⟩ := exists_section_of_surjective (K := Option (Option (Fin n))) g hg fixedIncl
    rfl hs (bijective_map_of_equiv g hg ((o (n + 1)).trans (o n).optionCongr)
      (hbg (n + 1) (by omega)))
  obtain ⟨E⟩ := nonempty_mulEquiv_prod_of_section (signRestrictHom (N := Option (Fin n)) hL 0)
    (fixedInclHom hL (Option (Fin n)))
    (injective_signRestrictHom_zero hL fun y ↦ ⟨τ' y, hτ' y⟩)
    (mulExact_signRestrictHom_fixedInclHom hL) τ hτ
  let F : HomotopyGroup (Option (Fin n)) L cL ≃* SpherePi p (n + 1 + (1 + c)) :=
    ((HomotopyGroup.congrMulEquiv (o n).symm).trans
      ((HomotopyGroup.homeomorphMulEquivOfEq e (conjConjHomeomorph_const p q hq c)).trans
        HomotopyGroup.loopSpaceMulEquiv)).trans (HomotopyGroup.congrMulEquiv finSumFinEquiv)
  exact ⟨(((repPiCongr (1 + c) (o n)).trans (repPiOne (p := p) (q := q) c _).symm).trans E).trans
    (F.prodCongr ((repPiTwo (p := p) (q := q) c _).trans (repPiCongr (2 + c) (o n).symm)))⟩

end Sphere

/-! ## The stable stems -/

/-- $`\pi^{C_2}_{s,0} \cong \pi_s \oplus \pi^{C_2}_{s+1,1}` *for* $`s \geq 0`. -/
theorem nonempty_c2StablePi_zero_addEquiv (s : ℕ) :
    Nonempty (C2StablePi s 0 ≃+ StableStem s × C2StablePi (s + 1) 1) := by
  obtain ⟨E⟩ := nonempty_repPi_split (p := 2 * s + 5) (q := 1 + (s + 1)) (s + 1) rfl (s + 3)
    (by omega) (by omega) (2 * s + 2) (by omega) (by omega)
  have h1 : NeZero (3 * s + 5 - (1 + (s + 1))) := ⟨by omega⟩
  have h2 : NeZero (3 * s + 6 - (2 + (s + 1))) := ⟨by omega⟩
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi (p := 2 * s + 5) (q := 1 + (s + 1)) (a := 3 * s + 5)
    (b := 1 + (s + 1)) (s := s) (w := 0) (by omega) (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by omega⟩
  obtain ⟨B⟩ := c2Pi_addEquiv_c2StablePi (p := 2 * s + 5) (q := 1 + (s + 1)) (a := 3 * s + 6)
    (b := 2 + (s + 1)) (s := s + 1) (w := 1) (by omega) (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by omega⟩
  let C : Additive (SpherePi (2 * s + 5) (2 * s + 2 + 1 + (1 + (s + 1)))) ≃+ StableStem s :=
    (HomotopyGroup.congrMulEquiv (finCongr (by omega :
      2 * s + 2 + 1 + (1 + (s + 1)) = s + (2 * s + 3) + 2))).toAdditive.trans
      (AddEquiv.ofBijective (stableStemι s (2 * s + 3)) (bijective_stableStemι (by omega)))
  let A' := (repPiCongr (p := 2 * s + 5) (q := 1 + (s + 1)) (1 + (s + 1))
    (finCongr (by omega : 3 * s + 5 - (1 + (s + 1)) = 2 * s + 2 + 1))).toAdditive
  let B' := (repPiCongr (p := 2 * s + 5) (q := 1 + (s + 1)) (2 + (s + 1))
    (finCongr (by omega : 3 * s + 6 - (2 + (s + 1)) = 2 * s + 2 + 1))).toAdditive
  exact ⟨(((A.symm.trans A').trans E.toAdditive).trans (AddEquiv.prodAdditive _ _)).trans
    (C.prodCongr (B'.symm.trans B))⟩

/-- $`\pi^{C_2}_{1,1} \cong \mathbb{Z}`: the complement of $`\pi_0 = \mathbb{Z}` in
$`\pi^{C_2}_{0,0} \cong \mathbb{Z}^2`. -/
theorem c2StablePi_one_one : Nonempty (C2StablePi 1 1 ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_c2StablePi_zero_addEquiv 0
  obtain ⟨e₀⟩ := c2StablePi_zero_zero
  obtain ⟨z⟩ := spherePi_self 0
  let Z : StableStem 0 ≃+ ℤ := (AddEquiv.ofBijective (stableStemι 0 0)
    (bijective_stableStemι le_rfl)).symm.trans z
  let f : (ℤ × ℤ) ≃+ ℤ × C2StablePi 1 1 := (((AddEquiv.refl ℤ).prodCongr Z).symm.trans
    e₀.symm).trans (e.trans (Z.prodCongr (AddEquiv.refl _)))
  let i : C2StablePi 1 1 →ₗ[ℤ] ℤ × ℤ :=
    (f.symm.toAddMonoidHom.comp (AddMonoidHom.inr ℤ _)).toIntLinearMap
  have hi : Function.Injective i := fun a b h ↦ (Prod.ext_iff.1 (f.symm.injective h)).2
  have h1 : Module.Free ℤ (C2StablePi 1 1) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective i hi).symm
  have h2 : Module.Finite ℤ (C2StablePi 1 1) := Module.Finite.of_injective i hi
  have h3 := f.toIntLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h3
  exact ⟨(LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)).toAddEquiv⟩

end AtlasOfSpheres
