import AtlasOfSpheres.Theory.Equivariant.EquivariantHopf

/-!
# The Hopf map on $`S^{4\sigma}`, and $`\pi^{C_2}_{2,5}`

The Hopf map $`h : S^3 \to S^2` has the same value at $`x` and at $`-x`. Its suspension is
therefore a $`C_2`-map $`S^{4\sigma} \to S^3`, with the trivial action on $`S^3`. So $`\eta` and
$`\eta^2` are underlying classes in weight $`4`, and the exact sequence of the forgetful map gives
$`\pi^{C_2}_{2,5} \cong \mathbb{Z}/2`.

*Proof.*

1. The map is $`(x, t) \mapsto h(x/|x|) \wedge s(t)`, for a map $`s` of $`[-1, 1]` to the circle
   that takes both ends to the base point (`hopfSusp`). It is $`(h \wedge 1) \circ c` with the
   collapse $`c(x, t) = x/|x| \wedge s(t)`.
2. The collapse is nowhere antipodal to a linear isometry (`collapse_ne_neg`), so it is a homotopy
   equivalence. The map $`h \wedge 1` is onto on $`\pi_4` by Freudenthal's theorem.
3. So the underlying map $`\pi^{C_2}_{s,4} \to \pi_s` is onto for $`s = 1` and, with one more Hopf
   map, for $`s = 2`.
4. By `exists_mulExact_repPi` the group $`\pi^{C_2}_{2,5}` is the kernel of
   $`\pi^{C_2}_{1,4} \to \pi_1`, a map from a group with four elements onto one with two.

## Main results

* `AtlasOfSpheres.hopfSusp`, `AtlasOfSpheres.isBasedEquivariant_hopfSusp`: the map.
* `AtlasOfSpheres.surjective_c2Underlying_one_four`,
  `AtlasOfSpheres.surjective_c2Underlying_two_four`: the underlying classes in weight $`4`.
* `AtlasOfSpheres.c2StablePi_two_five`: $`\pi^{C_2}_{2,5} \cong \mathbb{Z}/2`.

*Generality.* `continuous_smash_of_continuousAt` and `smashMapLeft` are for all representation
spheres; the rest is for the Hopf map $`S^3 \to S^2`.

No source was read for this file. The value is the atlas entry `araki_iriye_low_stems.s2_w5`.
-/

open MulAction Topology ContinuousMap Set TauCeti Metric
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere Freudenthal

/-! ## Smash products of maps -/

section Smash

variable {m n m' n' : ℕ}

/-- A smash product `u x ∧ s x` is continuous if `s` is, and `u` is where `s` is not the base
point. -/
lemma continuous_smash_of_continuousAt {X : Type*} [TopologicalSpace X] {u : X → RepSphere m n}
    {s : X → RepSphere m' n'} (hs : Continuous s) (hu : ∀ x, s x ≠ pt m' n' → ContinuousAt u x) :
    Continuous fun x ↦ smash m n m' n' (u x, s x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : s x = pt m' n'
  · intro W hW
    change W ∈ 𝓝 (smash m n m' n' (u x, s x)) at hW
    rw [hx, (smash_eq_pt_iff _ _).2 (.inr rfl)] at hW
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := pt m' n')
      (P := fun (y : RepSphere m' n') (v : RepSphere m n) ↦ smash m n m' n' (v, y) ∈ W)
      fun v _ ↦ by
        have hc : Continuous fun z : RepSphere m' n' × RepSphere m n ↦
            smash m n m' n' (z.2, z.1) := by fun_prop
        refine hc.continuousAt.eventually_mem ?_
        change W ∈ 𝓝 (smash m n m' n' (v, pt m' n'))
        rwa [(smash_eq_pt_iff _ _).2 (.inr rfl)]
    rw [← hx] at h
    exact (hs.continuousAt.eventually h).mono fun y hy ↦ hy (u y) (mem_univ _)
  · exact (smash m n m' n').continuous.continuousAt.comp ((hu x hx).prodMk hs.continuousAt)

/-- The smash product is a quotient map. -/
lemma isQuotientMap_smash : IsQuotientMap (smash m n m' n') :=
  (smash m n m' n').continuous.isClosedMap.isQuotientMap (smash m n m' n').continuous
    smash_surjective

variable {k l : ℕ}

/-- Points with the same image in the smash product have the same image after `h ∧ 1`. -/
lemma smash_factorsThrough (h : C(RepSphere m n, RepSphere k l)) (hh : h (pt m n) = pt k l) :
    Function.FactorsThrough ((smash k l m' n').comp (h.prodMap (ContinuousMap.id _)))
      (smash m n m' n') := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
  by_cases h0 : smash m n m' n' (x, y) = pt _ _
  · have h1 (a : RepSphere m n) (b : RepSphere m' n') (hab : smash m n m' n' (a, b) = pt _ _) :
        smash k l m' n' (h a, b) = pt _ _ :=
      (smash_eq_pt_iff _ _).2
        (((smash_eq_pt_iff _ _).1 hab).imp (fun e ↦ (congrArg h e).trans hh) id)
    exact (h1 x y h0).trans (h1 x' y' (hxy ▸ h0)).symm
  · obtain ⟨rfl, rfl⟩ := smash_injOn hxy h0
    rfl

/-- The map `h ∧ 1`. -/
def smashMapLeft (h : C(RepSphere m n, RepSphere k l)) (hh : h (pt m n) = pt k l) :
    C(RepSphere (m + m') (n + n'), RepSphere (k + m') (l + n')) :=
  isQuotientMap_smash.lift _ (smash_factorsThrough h hh)

/-- The value of `h ∧ 1`. -/
lemma smashMapLeft_smash (h : C(RepSphere m n, RepSphere k l)) (hh : h (pt m n) = pt k l)
    (x : RepSphere m n) (y : RepSphere m' n') :
    smashMapLeft h hh (smash m n m' n' (x, y)) = smash k l m' n' (h x, y) :=
  DFunLike.congr_fun (isQuotientMap_smash.lift_comp _ (smash_factorsThrough h hh)) (x, y)

end Smash

/-! ## Radial coordinates on $`S^{4\sigma}` -/

section Radial

/-- The sign coordinates. -/
def sgnCo (x : RepSphere 0 4) (i : Fin 4) : ℝ := (toSphere x : RepSpace 0 4) (.inl i)

/-- The trivial coordinate. -/
def trvCo (x : RepSphere 0 4) : ℝ := (toSphere x : RepSpace 0 4) (.inr 0)

/-- The length of the sign part. -/
def radius (x : RepSphere 0 4) : ℝ := √(∑ i, sgnCo x i ^ 2)

/-- The sign coordinates are continuous. -/
lemma continuous_sgnCo (i : Fin 4) : Continuous fun x ↦ sgnCo x i := RepSphere.continuous_coord _

/-- The trivial coordinate is continuous. -/
lemma continuous_trvCo : Continuous trvCo := RepSphere.continuous_coord _

/-- The length is continuous. -/
lemma continuous_radius : Continuous radius :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦ (continuous_sgnCo i).pow 2)

/-- The length is not negative. -/
lemma radius_nonneg (x : RepSphere 0 4) : 0 ≤ radius x := Real.sqrt_nonneg _

/-- The square of the length. -/
lemma radius_sq (x : RepSphere 0 4) : radius x ^ 2 = ∑ i, sgnCo x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The equation of the sphere. -/
lemma radius_sq_add (x : RepSphere 0 4) : radius x ^ 2 + trvCo x ^ 2 = 1 := by
  have h := sum_sq_eq_one x
  rw [Fintype.sum_sum_type] at h
  rw [radius_sq, ← h]
  simp [sgnCo, trvCo]

/-- The direction of the sign part. -/
def direction (x : RepSphere 0 4) : RepSphere 3 0 :=
  if h : radius x = 0 then pt 3 0 else
    ofCoord (Sum.elim Fin.elim0 fun i ↦ sgnCo x i / radius x) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inr, div_pow, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rw [← Finset.sum_div, ← radius_sq, div_self (pow_ne_zero 2 h)])

/-- The coordinates of the direction. -/
lemma toSphere_direction {x : RepSphere 0 4} (h : radius x ≠ 0) (i : Fin 4) :
    (toSphere (direction x) : RepSpace 3 0) (.inr i) = sgnCo x i / radius x := by
  rw [direction, dite_eq_right h, toSphere_ofCoord]; rfl

/-- The direction is continuous away from the poles. -/
lemma continuousAt_direction {x : RepSphere 0 4} (h : radius x ≠ 0) :
    ContinuousAt direction x := by
  refine (homeomorphSphere (m := 3) (n := 0)).isInducing.continuousAt_iff.2 ?_
  refine (IsInducing.subtypeVal.continuousAt_iff).2 ?_
  refine ((PiLp.homeomorph 2 _).isInducing.continuousAt_iff).2 (continuousAt_pi.2 fun s ↦ ?_)
  rcases s with s | i
  · exact s.elim0
  · have he : ∀ᶠ y in 𝓝 x, sgnCo y i / radius y =
        (toSphere (direction y) : RepSpace 3 0) (.inr i) :=
      (continuous_radius.continuousAt.eventually_ne h).mono fun y hy ↦
        (toSphere_direction hy i).symm
    exact ((continuous_sgnCo i).continuousAt.div continuous_radius.continuousAt h).congr he

/-- The coordinates of the point of the circle that belongs to the height. -/
def heightCoord (x : RepSphere 0 4) : Fin 0 ⊕ Fin (1 + 1) → ℝ :=
  Sum.elim Fin.elim0 ![2 * radius x * trvCo x, 1 - 2 * radius x ^ 2]

/-- The point is on the circle. -/
lemma sum_sq_heightCoord (x : RepSphere 0 4) : ∑ s, heightCoord x s ^ 2 = 1 := by
  rw [Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (Finset.sum_of_isEmpty _) (Fin.sum_univ_two _)).trans ?_
  change 0 + ((2 * radius x * trvCo x) ^ 2 + (1 - 2 * radius x ^ 2) ^ 2) = 1
  linear_combination 4 * radius x ^ 2 * radius_sq_add x

/-- The point of the circle that belongs to the height. -/
def height : C(RepSphere 0 4, RepSphere 1 0) :=
  ⟨fun x ↦ ofCoord (heightCoord x) (sum_sq_heightCoord x),
    continuous_ofCoord sum_sq_heightCoord fun s ↦ by
      have h1 := continuous_radius
      have h2 := continuous_trvCo
      rcases s with s | i
      · exact s.elim0
      · fin_cases i
        · exact (continuous_const.mul h1).mul h2
        · exact continuous_const.sub (continuous_const.mul (h1.pow 2))⟩

/-- The coordinates of the point of the circle. -/
lemma toSphere_height (x : RepSphere 0 4) (i : Fin 2) : (toSphere (height x) : RepSpace 1 0)
    (.inr i) = ![2 * radius x * trvCo x, 1 - 2 * radius x ^ 2] i :=
  rfl

/-- At the poles the height is the base point. -/
lemma height_eq_pt {x : RepSphere 0 4} (h : radius x = 0) : height x = pt 1 0 := by
  refine RepSphere.ext (PiLp.ext fun s ↦ ?_)
  rcases s with s | i
  · exact s.elim0
  · refine (toSphere_height x i).trans ?_
    fin_cases i <;> simp [h, pt]

/-- The collapse $`(x, t) \mapsto x/|x| \wedge s(t)`, $`S^{4\sigma} \to S^3 \wedge S^1`. -/
def collapse : C(RepSphere 0 4, RepSphere (3 + 1) (0 + 0)) :=
  ⟨fun x ↦ smash 3 0 1 0 (direction x, height x),
    continuous_smash_of_continuousAt height.continuous fun _ hx ↦
      continuousAt_direction fun h ↦ hx (height_eq_pt h)⟩

/-- The order of the coordinates. -/
def collapseIndex : Fin 4 ⊕ Fin (0 + 1) ≃ Fin (0 + 0) ⊕ Fin (3 + 1 + 1) where
  toFun := Sum.elim ![.inr 0, .inr 1, .inr 2, .inr 4] ![.inr 3]
  invFun := Sum.elim Fin.elim0 ![.inl 0, .inl 1, .inl 2, .inr 0, .inl 3]
  left_inv := by decide
  right_inv := by decide

/-- The isometry that the collapse is homotopic to. -/
def collapseIso : RepSphere 0 4 ≃ₜ RepSphere (3 + 1) (0 + 0) :=
  (homeomorphSphere.trans (permCoord collapseIndex)).trans homeomorphSphere.symm

/-- The coordinates of the isometry. -/
lemma toSphere_collapseIso (x : RepSphere 0 4) (s : Fin (0 + 0) ⊕ Fin (3 + 1 + 1)) :
    (toSphere (collapseIso x) : RepSpace (3 + 1) (0 + 0)) s =
      (toSphere x : RepSpace 0 4) (collapseIndex.symm s) := rfl

/-- The coordinates of a smash product with a circle. -/
lemma toSphere_smash_circle (u : RepSphere 3 0) (s : RepSphere 1 0) (i : Fin 5) :
    let U : Fin 4 → ℝ := fun j ↦ (toSphere u : RepSpace 3 0) (.inr j)
    let V : Fin 2 → ℝ := fun j ↦ (toSphere s : RepSpace 1 0) (.inr j)
    let D := 2 * (1 - U 3) + 2 * (1 - V 1) - (1 - U 3) * (1 - V 1)
    (toSphere (smash 3 0 1 0 (u, s)) : RepSpace (3 + 1) (0 + 0)) (.inr i) =
      ![2 * (1 - V 1) * U 0 / D, 2 * (1 - V 1) * U 1 / D, 2 * (1 - V 1) * U 2 / D,
        2 * (1 - U 3) * V 0 / D, 1 - 2 * (1 - U 3) * (1 - V 1) / D] i := by
  fin_cases i <;> rfl

/-- The computation behind `collapse_ne_neg`. -/
lemma collapse_aux {r t a b c d : ℝ} (hr : 0 < r) (h1 : r ^ 2 + t ^ 2 = 1)
    (hs : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) {D : ℝ}
    (hD : D = 2 * (1 - d / r) + 2 * (1 - (1 - 2 * r ^ 2)) - (1 - d / r) * (1 - (1 - 2 * r ^ 2)))
    (ha : 2 * (1 - (1 - 2 * r ^ 2)) * (a / r) / D = -a)
    (hb : 2 * (1 - (1 - 2 * r ^ 2)) * (b / r) / D = -b)
    (hc : 2 * (1 - (1 - 2 * r ^ 2)) * (c / r) / D = -c)
    (ht : 2 * (1 - d / r) * (2 * r * t) / D = -t)
    (hd : 1 - 2 * (1 - d / r) * (1 - (1 - 2 * r ^ 2)) / D = -d) : False := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have hdr : d / r ≤ 1 := (div_le_one hr).2 (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
  have hDp : 0 < D := by
    have h2 : 0 ≤ (1 - d / r) * (1 - r ^ 2) := mul_nonneg (by linarith) (by linarith)
    rw [hD]; nlinarith [pow_pos hr 2]
  have key (z : ℝ) (hz : 2 * (1 - (1 - 2 * r ^ 2)) * (z / r) / D = -z) : z = 0 := by
    have h2 : z * (4 * r / D + 1) = 0 := by
      have : 2 * (1 - (1 - 2 * r ^ 2)) * (z / r) / D = z * (4 * r / D) := by
        field_simp; ring
      linarith
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  have ht0 : t = 0 := by
    have h2 : t * (4 * r * (1 - d / r) / D + 1) = 0 := by
      have : 2 * (1 - d / r) * (2 * r * t) / D = t * (4 * r * (1 - d / r) / D) := by ring
      linarith
    have h3 : 0 ≤ 4 * r * (1 - d / r) / D :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hDp.le
    exact (mul_eq_zero.1 h2).resolve_right (by linarith)
  have hr1 : r = 1 := by rw [ht0] at h1; nlinarith
  rw [key a ha, key b hb, key c hc, hr1] at hs
  rw [hr1] at hd hD
  rcases sq_eq_one_iff.1 (by linarith : d ^ 2 = 1) with h | h <;> subst h <;>
    norm_num at hD <;> subst hD <;> norm_num at hd

/-- The collapse is nowhere antipodal to the isometry. -/
lemma collapse_ne_neg (x : RepSphere 0 4) :
    ((homeomorphSphere (collapse x) : sphere (0 : RepSpace (3 + 1) (0 + 0)) 1) :
      RepSpace (3 + 1) (0 + 0)) ≠ -((homeomorphSphere (collapseIso x) :
        sphere (0 : RepSpace (3 + 1) (0 + 0)) 1) : RepSpace (3 + 1) (0 + 0)) := fun h ↦ by
  have hc (i : Fin 5) := congrArg (fun v : RepSpace (3 + 1) (0 + 0) ↦ v (.inr i)) h
  have h0 := radius_nonneg x
  have h1 := radius_sq_add x
  have hs := radius_sq x
  rw [Fin.sum_univ_four] at hs
  have hh (i : Fin 5) : (toSphere (smash 3 0 1 0 (direction x, height x)) :
      RepSpace (3 + 1) (0 + 0)) (.inr i) = -![sgnCo x 0, sgnCo x 1, sgnCo x 2, trvCo x,
        sgnCo x 3] i := by
    refine (hc i).trans ?_
    fin_cases i <;> rfl
  rcases h0.eq_or_lt with hr | hr
  · have h4 := hh 4
    have hp : smash 3 0 1 0 (direction x, height x) = pt _ _ :=
      (smash_eq_pt_iff _ _).2 (.inr (height_eq_pt hr.symm))
    have h3 : sgnCo x 3 = 0 := by rw [← hr] at hs; nlinarith
    rw [hp] at h4
    simp [pt, h3] at h4
  · have hu (i : Fin 4) := toSphere_direction hr.ne' i
    have hv := toSphere_height x
    have h' (i : Fin 5) := (toSphere_smash_circle _ _ i).symm.trans (hh i)
    simp only [hu, hv] at h'
    exact collapse_aux hr h1 hs rfl (h' 0) (h' 1) (h' 2) (h' 3) (h' 4)

/-- The collapse is homotopic to the isometry. -/
lemma homotopic_collapse : collapse.Homotopic collapseIso.toContinuousMap := by
  let j : C(RepSphere (3 + 1) (0 + 0), sphere (0 : RepSpace (3 + 1) (0 + 0)) 1) :=
    homeomorphSphere.toContinuousMap
  have h := ContinuousMap.homotopic_of_forall_ne_neg (f := j.comp collapse)
    (g := j.comp collapseIso.toContinuousMap) collapse_ne_neg
  exact (ContinuousMap.Homotopic.refl (homeomorphSphere.symm.toContinuousMap)).comp h

/-- The collapse is bijective on homotopy groups. -/
lemma bijective_map_collapse {N : Type*} [Finite N] {x : RepSphere 0 4}
    {y : RepSphere (3 + 1) (0 + 0)} (h : collapse x = y) :
    Function.Bijective (HomotopyGroup.map (N := N) collapse h) := by
  subst h
  let e : RepSphere 0 4 ≃ₕ RepSphere (3 + 1) (0 + 0) :=
    { toFun := collapse
      invFun := collapseIso.symm.toContinuousMap
      left_inv := by
        have h := (ContinuousMap.Homotopic.refl collapseIso.symm.toContinuousMap).comp
          homotopic_collapse
        rwa [show collapseIso.symm.toContinuousMap.comp collapseIso.toContinuousMap =
          ContinuousMap.id _ from ContinuousMap.ext collapseIso.symm_apply_apply] at h
      right_inv := by
        have h := homotopic_collapse.comp
          (ContinuousMap.Homotopic.refl collapseIso.symm.toContinuousMap)
        rwa [show collapseIso.toContinuousMap.comp collapseIso.symm.toContinuousMap =
          ContinuousMap.id _ from ContinuousMap.ext collapseIso.apply_symm_apply] at h }
  exact HomotopyGroup.map_bijective_of_homotopyEquiv e x

end Radial

/-! ## The even Hopf map -/

section Even

/-- The coordinates of $`\mathbb{C}^2`, without an action. -/
def evenIn : Fin 0 ⊕ Fin (3 + 1) ≃ Fin 2 ⊕ Fin 2 where
  toFun := Sum.elim Fin.elim0 ![.inl 1, .inr 0, .inr 1, .inl 0]
  invFun := Sum.elim ![.inr 3, .inr 0] ![.inr 1, .inr 2]
  left_inv := by decide
  right_inv := by decide

/-- The coordinates of $`\mathbb{R}^3`, without an action. -/
def evenOut : Fin 3 ≃ Fin 0 ⊕ Fin (2 + 1) where
  toFun := ![.inr 2, .inr 0, .inr 1]
  invFun := Sum.elim Fin.elim0 ![1, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- The Hopf map $`S^3 \to S^2`, without an action. -/
def hopfEven : C(RepSphere 3 0, RepSphere 2 0) := hopfRep evenIn evenOut

/-- The Hopf map is based. -/
lemma hopfEven_pt : hopfEven (pt 3 0) = pt 2 0 := by
  refine RepSphere.ext (PiLp.ext fun k ↦ ?_)
  obtain ⟨i, rfl⟩ := evenOut.surjective k
  refine (hopfRep_apply _ _ _ i).trans ?_
  fin_cases i <;> simp [pt, evenIn, evenOut, Fin.ext_iff]

/-- *The Hopf map is even.* -/
lemma hopfEven_neg {x y : RepSphere 3 0} (h : ∀ i, (toSphere y : RepSpace 3 0) (.inr i) =
    -(toSphere x : RepSpace 3 0) (.inr i)) : hopfEven y = hopfEven x := by
  refine RepSphere.ext (PiLp.ext fun k ↦ ?_)
  obtain ⟨i, rfl⟩ := evenOut.surjective k
  refine (hopfRep_apply _ _ _ i).trans (Eq.trans ?_ (hopfRep_apply _ _ _ i).symm)
  have h' (j : Fin 2 ⊕ Fin 2) : (toSphere y : RepSpace 3 0) (evenIn.symm j) =
      -(toSphere x : RepSpace 3 0) (evenIn.symm j) := by
    generalize evenIn.symm j = s
    rcases s with s | s
    · exact s.elim0
    · exact h s
  simp only [h']
  fin_cases i <;> simp

/-- The radial suspension of the Hopf map, $`(x, t) \mapsto h(x/|x|) \wedge s(t)`. -/
def hopfSusp : C(RepSphere 0 4, RepSphere (2 + 1) (0 + 0)) :=
  (smashMapLeft hopfEven hopfEven_pt).comp collapse

/-- The value of `hopfSusp`. -/
lemma hopfSusp_apply (x : RepSphere 0 4) :
    hopfSusp x = smash 2 0 1 0 (hopfEven (direction x), height x) :=
  smashMapLeft_smash hopfEven hopfEven_pt _ _

/-- *The suspension of the Hopf map is a* $`C_2`*-map from* $`S^{4\sigma}` *to* $`S^3` *with the
trivial action.* -/
lemma isBasedEquivariant_hopfSusp :
    IsBasedEquivariant hopfSusp (pt 0 4) (pt (2 + 1) (0 + 0)) where
  base := by
    refine (hopfSusp_apply _).trans ((smash_eq_pt_iff _ _).2 (.inr (height_eq_pt ?_)))
    simp [radius, sgnCo, pt]
  smul u x := by
    refine Eq.trans ?_ (repSphere_zero_smul (m := 3) u (hopfSusp x)).symm
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul]
    have h1 (i : Fin 4) : sgnCo ((-1 : C₂) • x) i = -sgnCo x i := by
      simp [sgnCo, toSphere_smul, signRep]
    have h2 : trvCo ((-1 : C₂) • x) = trvCo x := by simp [trvCo, toSphere_smul, signRep]
    have h3 : radius ((-1 : C₂) • x) = radius x := by simp [radius, h1]
    have h4 : height ((-1 : C₂) • x) = height x := by
      refine RepSphere.ext (PiLp.ext fun s ↦ ?_)
      rcases s with s | i
      · exact s.elim0
      · refine (toSphere_height _ i).trans (Eq.trans ?_ (toSphere_height _ i).symm)
        rw [h2, h3]
    rw [hopfSusp_apply, hopfSusp_apply, h4]
    by_cases h : radius x = 0
    · rw [direction, direction, dite_eq_left (h3.trans h), dite_eq_left h]
    · have h5 : hopfEven (direction ((-1 : C₂) • x)) = hopfEven (direction x) :=
        hopfEven_neg fun i ↦ by
          rw [toSphere_direction (fun h' ↦ h (h3.symm.trans h')), toSphere_direction h, h1, h3,
            neg_div]
      rw [h5]

/-- $`h \wedge 1` is onto on $`\pi_4`, by Freudenthal's theorem. -/
lemma surjective_map_smashMapLeft :
    Function.Surjective (HomotopyGroup.map (N := Fin (2 + 2))
      (smashMapLeft (m' := 1) (n' := 0) hopfEven hopfEven_pt)
      ((congrArg _ ((smash_eq_pt_iff (pt 3 0) (pt 1 0)).2 (.inl rfl)).symm).trans
        ((smashMapLeft_smash _ _ _ _).trans ((smash_eq_pt_iff _ _).2 (.inr rfl))))) := fun y ↦ by
  let β : Fin 0 ⊕ Fin 2 ≃ Fin 2 := Equiv.emptySum _ _
  let e := HomotopyGroup.homeomorphEquivOfEq (N := Fin (2 + 2)) (repToSphere (stepIndex 1 0 β))
    (repToSphere_pt _)
  let e' := HomotopyGroup.homeomorphEquivOfEq (N := Fin (2 + 1)) (repToSphere β) (repToSphere_pt _)
  obtain ⟨w, hw⟩ := surjective_sphereSuspensionHom (n := 2) (k := 2) (by norm_num) (e y)
  obtain ⟨z, hz⟩ := (bijective_map_hopfRep (N := Fin (2 + 1)) evenIn evenOut (by simp)
    hopfEven_pt).2 (e'.symm w)
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep z
  let Q : GenLoop (Fin (2 + 2)) (RepSphere (3 + 1) (0 + 0)) (pt _ _) :=
    ⟨⟨fun t ↦ smash 3 0 1 0 (γ (Fin.init t), circleCube fun _ ↦ t (Fin.last (2 + 1))), by
      have : Continuous fun t : I^(Fin (2 + 2)) ↦ (Fin.init t : I^(Fin (2 + 1))) :=
        continuous_pi fun i ↦ continuous_apply _
      fun_prop⟩, fun t ht ↦ by
      rw [← Fin.snoc_init_self t] at ht
      refine (smash_eq_pt_iff _ _).2 ((Cube.snoc_mem_boundary_iff.1 ht).imp (γ.2 _) fun h ↦
        circleCube_boundary _ ⟨0, h⟩)⟩
  refine ⟨⟦Q⟧, e.injective (Eq.trans ?_ hw)⟩
  have hw' : w = e' (HomotopyGroup.map hopfEven hopfEven_pt ⟦γ⟧) := by
    refine (e'.apply_symm_apply w).symm.trans (congrArg e' hz.symm)
  rw [hw']
  exact underlying_suspension_core (a' := 1) (b' := 0) β (fun s ↦ circleCube fun _ ↦ s)
    (fun s ↦ over_circleCube s)
    (GenLoop.map ⟨_, (repToSphere β).continuous⟩ (repToSphere_pt _)
      (GenLoop.map hopfEven hopfEven_pt γ))
    (GenLoop.map ⟨_, (repToSphere (stepIndex 1 0 β)).continuous⟩ (repToSphere_pt _)
      (GenLoop.map (smashMapLeft (m' := 1) (n' := 0) hopfEven hopfEven_pt) _ Q))
    (fun t ↦ hopfEven (γ t)) (fun _ ↦ rfl) fun t ↦
      congrArg (repToSphere (stepIndex 1 0 β)) (smashMapLeft_smash hopfEven hopfEven_pt _ _)

/-- `hopfSusp` is onto on $`\pi_4`. -/
lemma surjective_map_hopfSusp : Function.Surjective (HomotopyGroup.map (N := Fin (4 - 4) ⊕ Fin 4)
    hopfSusp isBasedEquivariant_hopfSusp.base) := by
  have hc : collapse (pt 0 4) = pt (3 + 1) (0 + 0) :=
    (smash_eq_pt_iff _ _).2 (.inr (height_eq_pt (by simp [radius, sgnCo, pt])))
  refine surjective_map_of_equiv _ _ (finSumFinEquiv (m := 0) (n := 4)).symm fun y ↦ ?_
  obtain ⟨z, rfl⟩ := surjective_map_smashMapLeft y
  obtain ⟨w, rfl⟩ := (bijective_map_collapse (N := Fin (2 + 2)) hc).2 z
  refine ⟨w, ?_⟩
  induction w using Quotient.inductionOn with | h γ => ?_
  rfl

end Even

/-! ## Underlying classes in weight 4 -/

section Four

/-- The class of the identity of $`S^{4\sigma}` generates $`\pi_4(S^4)`. -/
lemma exists_zpow_underlying_idLoop
    (a : HomotopyGroup (Fin (4 - 4) ⊕ Fin 4) (RepSphere (4 - 4) 4) (pt _ _)) :
    ∃ k : ℤ, (underlying (repCube 4) (repCube_boundary 4) (⟦idLoop 4 4⟧ : C2Pi 4 4 4 4) :
      HomotopyGroup (Fin (4 - 4) ⊕ Fin 4) (RepSphere (4 - 4) 4) (pt _ _)) ^ k = a := by
  let A := (HomotopyGroup.congrMulEquiv (X := RepSphere (4 - 4) 4) (x := pt _ _)
    (c2UnderlyingIndex 4 4 le_rfl)).trans (HomotopyGroup.homeomorphMulEquivOfEq
      (c2UnderlyingHomeomorph 4 4 le_rfl) (c2UnderlyingHomeomorph_pt 4 4 le_rfl))
  obtain ⟨ψ, hψ, hΛ⟩ := exists_homeomorph_of_relHomeo (n := 4)
    ⟨idSphereCube 4 4 le_rfl, continuous_idSphereCube 4 4 le_rfl⟩
    (idSphereCube_eq_pt_iff 4 4 le_rfl) (idSphereCube_injOn 4 4 le_rfl)
    (idSphereCube_surjective 4 4 le_rfl)
  let e := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 4) ψ hψ
  have h1 : A (underlying (repCube 4) (repCube_boundary 4) (⟦idLoop 4 4⟧ : C2Pi 4 4 4 4)) =
      e (sphereGenLoopClass 4) := by
    rw [HomotopyGroup.homeomorphMulEquivOfEq_apply, sphereGenLoopClass_def, HomotopyGroup.map_mk]
    change HomotopyGroup.homeomorphEquivOfEq _ _ (HomotopyGroup.congrEquiv _
      ⟦underlyingLoop (repCube 4) (repCube_boundary 4) (idLoop 4 4)⟧) = _
    erw [HomotopyGroup.congrEquiv_mk, HomotopyGroup.homeomorphEquivOfEq_apply,
      HomotopyGroup.map_mk]
    refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t ↦ ?_)
    refine Eq.trans ?_ ((hΛ t).trans (congrArg ψ (TauCeti.sphereGenLoop_apply _).symm))
    erw [GenLoop.map_apply, GenLoop.congr_apply]
  obtain ⟨k, hk⟩ := exists_zpow_sphereGenLoopClass 2 (e.symm (A a))
  refine ⟨k, A.injective ?_⟩
  rw [map_zpow, h1, ← map_zpow]
  exact (congrArg e hk).trans (e.apply_symm_apply _)

/-- A based $`C_2`-map $`S^{4\sigma} \to S^p` that is onto on $`\pi_4` gives all underlying
classes after one suspension. -/
lemma surjective_c2Underlying_of_map (p : ℕ) [NeZero p]
    {f : C(RepSphere (4 - 4) 4, RepSphere (p - 0) 0)}
    (hf : IsBasedEquivariant f (pt _ _) (pt _ _))
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin (4 - 4) ⊕ Fin 4) f hf.base))
    (hE : Function.Surjective (sphereSuspensionHom p 3)) :
    Function.Surjective (c2Underlying (p + 1) 0 5 4 (by omega) (by omega)) := fun y ↦ by
  have : NeZero (5 - 4) := ⟨by norm_num⟩
  let e := HomotopyGroup.congrMulEquiv (X := Sphere (p + 1)) (x := Sphere.pt (p + 1))
    (trivRot 4 4)
  obtain ⟨z, hz⟩ := hE (e y)
  let x : C2Pi p 0 4 4 := HomotopyGroup.map (signMapsMap hf 4) (signMapsMap_const hf 4)
    (⟦idLoop 4 4⟧ : C2Pi 4 4 4 4)
  have hx : ∃ k : ℤ, c2Underlying p 0 4 4 (by omega) (by omega) x ^ k = z := by
    let B := (HomotopyGroup.congrMulEquiv (X := RepSphere (p - 0) 0) (x := pt _ _)
      (c2UnderlyingIndex 4 4 le_rfl)).trans (HomotopyGroup.homeomorphMulEquivOfEq
        (c2UnderlyingHomeomorph p 0 (by omega)) (c2UnderlyingHomeomorph_pt p 0 (by omega)))
    let F := HomotopyGroup.mapHom (N := Fin (4 - 4) ⊕ Fin 4) f hf.base
    obtain ⟨v, hv⟩ := hs (B.symm z)
    obtain ⟨k, rfl⟩ := exists_zpow_underlying_idLoop v
    refine ⟨k, ?_⟩
    have h1 : c2Underlying p 0 4 4 (by omega) (by omega) x =
        B (F (underlying (repCube 4) (repCube_boundary 4) (⟦idLoop 4 4⟧ : C2Pi 4 4 4 4))) := rfl
    rw [h1, ← map_zpow, ← map_zpow]
    exact (congrArg B hv).trans (B.apply_symm_apply z)
  obtain ⟨k, rfl⟩ := hx
  let X : C2Pi (p + 1) 0 5 4 := c2Suspension p 0 4 4 (by omega) (by omega) x
  refine ⟨X ^ k, e.injective ?_⟩
  rw [← coe_c2UnderlyingHom, map_zpow, map_zpow, ← hz, map_zpow]
  refine congrArg (· ^ k) ?_
  rw [coe_c2UnderlyingHom]
  exact c2Underlying_c2Suspension p 0 3 4 (by omega) (by omega) x

/-- Stem 1, weight 4: $`\pi^{C_2}_{5,4}(S^{4,0}) \to \pi_5(S^4)` is onto. -/
lemma surjective_c2Underlying_one_four : Function.Surjective
    (c2Underlying 4 0 5 4 (by norm_num) (by norm_num)) :=
  surjective_c2Underlying_of_map 3 isBasedEquivariant_hopfSusp surjective_map_hopfSusp
    (surjective_sphereSuspensionHom (by norm_num))

/-- The square of the Hopf map, $`S^{4\sigma} \to S^3 \to S^2`. -/
lemma isBasedEquivariant_hopfSq :
    IsBasedEquivariant (hopfEven.comp hopfSusp) (pt 0 4) (pt 2 0) where
  base := (congrArg hopfEven isBasedEquivariant_hopfSusp.base).trans hopfEven_pt
  smul u x := by
    refine (congrArg hopfEven ((isBasedEquivariant_hopfSusp.smul u x).trans
      (repSphere_zero_smul (m := 3) u _))).trans (repSphere_zero_smul (m := 2) u _).symm

/-- Stem 2, weight 4: $`\pi^{C_2}_{5,4}(S^{3,0}) \to \pi_5(S^3)` is onto. -/
lemma surjective_c2Underlying_two_four : Function.Surjective
    (c2Underlying 3 0 5 4 (by norm_num) (by norm_num)) := by
  refine surjective_c2Underlying_of_map 2 isBasedEquivariant_hopfSq (fun y ↦ ?_)
    SecondStem.surjective_sphereSuspensionHom_two_three
  obtain ⟨z, rfl⟩ := (bijective_map_hopfRep (N := Fin (4 - 4) ⊕ Fin 4) evenIn evenOut (by simp)
    hopfEven_pt).2 y
  obtain ⟨w, rfl⟩ := surjective_map_hopfSusp z
  refine ⟨w, ?_⟩
  induction w using Quotient.inductionOn with | h γ => ?_
  rfl

end Four

/-- $`\pi^{C_2}_{2,5} \cong \mathbb{Z}/2`. -/
theorem c2StablePi_two_five : Nonempty (C2StablePi 2 5 ≃+ ZMod 2) := by
  have : NeZero (6 - 4) := ⟨by norm_num⟩
  have : NeZero (7 - 5) := ⟨by norm_num⟩
  have : NeZero (1 + 1 + 4) := ⟨by norm_num⟩
  obtain ⟨r, j, hr, he, hj⟩ := exists_mulExact_repPi (p := 5) (q := 0) (by norm_num) 1 4 7 rfl
    (surjective_c2Underlying_triv 4 0 5 4 (by norm_num) (by norm_num)
      (surjective_sphereSuspensionHom (by norm_num))
      (surjective_c2Underlying_triv 3 0 4 4 (by norm_num) (by norm_num)
        (surjective_sphereSuspensionHom (by norm_num)) surjective_c2Underlying_two_four))
  have hj' := hj (surjective_c2Underlying_triv 4 0 4 4 (by norm_num) (by norm_num)
    (surjective_sphereSuspensionHom (by norm_num)) surjective_c2Underlying_one_four)
  obtain ⟨A⟩ := c2Pi_addEquiv_c2StablePi (p := 5) (q := 0) (a := 7) (b := 5) (s := 2) (w := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨B⟩ := c2Pi_addEquiv_c2StablePi (p := 5) (q := 0) (a := 6) (b := 4) (s := 1) (w := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨e⟩ := c2StablePi_one_four
  have h4 : Nat.card (RepPi 5 0 4 (Fin (1 + 1))) = 4 := by
    refine (Nat.card_congr (Additive.ofMul.trans (B.trans e).toEquiv)).trans ?_
    rw [Nat.card_prod, Nat.card_zmod]
  have h2 : Nat.card (SpherePi 5 (1 + 1 + 4)) = 2 :=
    card_eq_two (G := Additive (SpherePi 5 6)) (FirstStem.spherePi_succ' (by norm_num) rfl)
  have h := card_eq_of_mulExact r j he
  rw [h4, MonoidHom.range_eq_top.2 hj', Subgroup.card_top, h2,
    ← Nat.card_congr (MonoidHom.ofInjective hr).toEquiv] at h
  have h5 : Nat.card (C2StablePi 2 5) = 2 := by
    refine (Nat.card_congr (Additive.ofMul.trans A.toEquiv)).symm.trans ?_
    exact (Nat.mul_left_cancel (by norm_num) (h.symm.trans (by norm_num : 4 = 2 * 2)))
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := isAddCyclic_of_prime_card h5
  exact ⟨(zmodAddCyclicAddEquiv hc).symm.trans (ZMod.ringEquivCongr h5).toAddEquiv⟩

end AtlasOfSpheres
