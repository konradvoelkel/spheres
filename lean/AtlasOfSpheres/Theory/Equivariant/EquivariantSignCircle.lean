module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantTrivialTarget
public import AtlasOfSpheres.Theory.Classical.SphereReflection

public import TauCeti.Analysis.InnerProductSpace.PiL2
/-!
# The underlying class of the image of the fibre, for the circle `S^σ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a `C₂`-space `X` with a fixed base point `x₀`, the fibre of the restriction
`Map_*(S^σ, X)^{C₂} → X^{C₂}` is `Ω X` (`EquivariantFibration.lean`, `b = 0`): a loop `c` goes to
the map on the circle `S^σ` that is `c` on the upper half and `τ ∘ c` on the lower half, `τ` the
action of the generator of `C₂` (`signFiberFun`, `signFiberFun_upper`, `signFiberFun_lower`).

## Main result

`underlying_signFiberMap`: **the underlying class of the image of `[γ] ∈ π_N(Ω X)` in
`π_N(Map_*(S^σ, X)^{C₂})` is `[Γ] · (τ_* [Γ])⁻¹` in `π_{N ⊕ 1}(X)`**, where `Γ` is `γ` read as a
loop of dimension `N ⊕ 1` (`curryLoop`, `curryClass`) and `τ` is `tauMap`.

Proof: on the cube map of `S^σ` (`toSphere_repCube_sign`, `toCube_repCube_one`) the underlying
loop is `τ ∘ Γ` on the half `s ≤ 1/2` of the last coordinate and `Γ` on the other half, each run
with the parameter `(2s - 1)²`. The homotopy `Hfun` changes the parameter linearly to `|2s - 1|`
(`rhoPt`, `continuous_Hfun`, `Hfun_boundary`), and with that parameter the loop is the
concatenation of the reversed `τ ∘ Γ` and `Γ` in the last coordinate (`transAt_eq_Hfun`).

## Generality

Any `C₂`-space `X` with continuous action and fixed base point, any index type `N` (nonempty for
the statement in the group). The statement is for the circle `S^σ` only. For `S^{bσ}` the same
question is answered through the adjunction, by applying this file to `Ω^{(b-1)σ} X`
(`EquivariantLoopFixed.lean`, `EquivariantSignDegree.lean`).

## References

No source was read for this file.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set Metric
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

namespace RepSphere

/-- The disk coordinate of the cube point `s` in dimension one. -/
noncomputable def circleX (s : I^(Fin 1)) : ℝ :=
  (((TauCeti.diskHomeomorphCube.{0} 1).symm s).down : EuclideanSpace ℝ (Fin 1)) 0

/-- In dimension one TauCeti's homeomorphism from the disk to the cube is `x ↦ (x + 1) / 2`. -/
theorem diskHomeomorphCube_one_apply (z : TopCat.disk.{0} 1) :
    (TauCeti.diskHomeomorphCube.{0} 1 z : I^(Fin 1)) 0 =
      ((((z.down : EuclideanSpace ℝ (Fin 1)) 0) + 1) / 2 : ℝ) := by
  rw [TauCeti.diskHomeomorphCube_apply, TauCeti.coe_cubeHomeomorphClosedBall_symm_apply,
    TauCeti.coe_diskHomeomorphClosedBall_apply]
  rw [ContinuousLinearEquiv.unitBallHomeomorph_apply_of_norm_map]
  · rfl
  · intro x
    rw [EuclideanSpace.norm_fin_one]
    exact (pi_norm_const (ι := Fin 1) (x.ofLp 0)).trans (Real.norm_eq_abs _)


/-- The disk coordinate of a point `s` of the cube `I¹` is `2s - 1`. -/
theorem circleX_eq (s : I^(Fin 1)) : circleX s = 2 * (s 0 : ℝ) - 1 := by
  have h := diskHomeomorphCube_one_apply ((TauCeti.diskHomeomorphCube.{0} 1).symm s)
  rw [Homeomorph.apply_symm_apply] at h
  rw [circleX]
  linarith

/-- The sign coordinate of the cube map `I¹ → S^σ` at `s` is `2 √(1 - x²) x`, where
`x = circleX s`. -/
theorem toSphere_repCube_sign (s : I^(Fin 1)) :
    (toSphere (repCube 1 s) : RepSpace 0 1) (Sum.inl 0) = 2 * √(1 - circleX s ^ 2) * circleX s := by
  have h := TauCeti.closedBallToSphere_apply_castSucc (n := 1)
    ((TauCeti.diskHomeomorphCube.{0} 1).symm s).down 0
  change (TauCeti.cubeToSphere 1 s : EuclideanSpace ℝ (Fin 2)) 0 = _
  rw [TauCeti.cubeToSphere_apply]
  have hn : ‖(((TauCeti.diskHomeomorphCube.{0} 1).symm s).down : EuclideanSpace ℝ (Fin 1))‖ ^ 2
      = circleX s ^ 2 := by
    rw [EuclideanSpace.norm_fin_one, sq_abs]; rfl
  rw [hn] at h
  exact h.trans rfl

/-- The trivial coordinate of the cube map `I¹ → S^σ` at `s` is `2x² - 1`, where `x = circleX s`. -/
theorem toSphere_repCube_triv (s : I^(Fin 1)) :
    (toSphere (repCube 1 s) : RepSpace 0 1) (Sum.inr 0) = 2 * circleX s ^ 2 - 1 := by
  have h := TauCeti.closedBallToSphere_apply_last (n := 1)
    ((TauCeti.diskHomeomorphCube.{0} 1).symm s).down
  change (TauCeti.cubeToSphere 1 s : EuclideanSpace ℝ (Fin 2)) 1 = _
  rw [TauCeti.cubeToSphere_apply]
  have hn : ‖(((TauCeti.diskHomeomorphCube.{0} 1).symm s).down : EuclideanSpace ℝ (Fin 1))‖ ^ 2
      = circleX s ^ 2 := by
    rw [EuclideanSpace.norm_fin_one, sq_abs]; rfl
  rw [hn] at h
  exact h.trans rfl


/-- The height of the cube map `I¹ → S^σ` at `s`, its sign coordinate `2 √(1 - x²) x`. -/
theorem height_repCube_one (s : I^(Fin 1)) :
    height (repCube 1 s) = 2 * √(1 - circleX s ^ 2) * circleX s :=
  toSphere_repCube_sign s

/-- The disk coordinate of the cube map `I¹ → S^σ` at `s` is `2x² - 1`, where `x = circleX s`. -/
theorem diskCoord_repCube_one (s : I^(Fin 1)) :
    diskCoord (repCube 1 s) 0 = 2 * circleX s ^ 2 - 1 := by
  have : (0 : Fin 1) = Fin.last 0 := rfl
  rw [this, diskCoord, Fin.snoc_last]
  exact toSphere_repCube_triv s

/-- **Read back in the cube, the cube map `I¹ → S^σ` at `s` is `x²`, where `x = 2s - 1`**: on
the circle the loop runs with the parameter `(2s - 1)²` (`circleX_eq`). -/
theorem toCube_repCube_one (s : I^(Fin 1)) :
    ((toCube (repCube 1 s) : I^(Fin 1)) 0 : ℝ) = circleX s ^ 2 := by
  have h := diskHomeomorphCube_one_apply (⟨⟨_, diskCoord_mem (repCube 1 s)⟩⟩ : TopCat.disk.{0} 1)
  change ((TauCeti.diskHomeomorphCube.{0} 1 _ : I^(Fin 1)) 0 : ℝ) = _
  rw [h]
  change (diskCoord (repCube 1 s) 0 + 1) / 2 = _
  rw [diskCoord_repCube_one]
  ring

end RepSphere

section Generic

variable {X : Type*} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X)

/-- The map on `S^σ` of a loop `c`: `c` on the upper half and `τ ∘ c` on the lower half, the
inverse of `signFiberHomeomorph` (`signFiberFun_upper`, `signFiberFun_lower`). -/
noncomputable def signFiberFun (c : Ω^ (Fin (0 + 1)) X x₀) : C(RepSphere 0 (0 + 1), X) :=
  ((signFiberHomeomorph hx₀ 0).symm c).1.1

/-- On the upper hemisphere, parametrized by the cube, `signFiberFun c` is the loop `c`. -/
theorem signFiberFun_hemisphere (c : Ω^ (Fin (0 + 1)) X x₀) (z : I^(Fin (0 + 1))) :
    signFiberFun hx₀ c (RepSphere.hemisphere z) = c z :=
  congrArg (fun γ : Ω^ (Fin (0 + 1)) X x₀ ↦ γ z) ((signFiberHomeomorph hx₀ 0).apply_symm_apply c)

/-- On the upper half of the circle (height `≥ 0`) `signFiberFun c` is `c` in the cube
coordinate. -/
theorem signFiberFun_upper (c : Ω^ (Fin (0 + 1)) X x₀) {y : RepSphere 0 (0 + 1)}
    (hy : 0 ≤ RepSphere.height y) : signFiberFun hx₀ c y = c (RepSphere.toCube y) := by
  rw [← signFiberFun_hemisphere hx₀ c, RepSphere.hemisphere_toCube hy]

/-- **On the lower half of the circle (height `≤ 0`) `signFiberFun c` is `τ ∘ c`** in the cube
coordinate. Proof: the map is equivariant, and `-1` maps the lower half to the upper one without
changing the cube coordinate. -/
theorem signFiberFun_lower (c : Ω^ (Fin (0 + 1)) X x₀) {y : RepSphere 0 (0 + 1)}
    (hy : RepSphere.height y ≤ 0) :
    signFiberFun hx₀ c y = (-1 : C₂) • c (RepSphere.toCube y) := by
  have h1 : 0 ≤ RepSphere.height ((-1 : C₂) • y) := by
    rw [RepSphere.height_neg_one_smul]; linarith
  have h2 : signFiberFun hx₀ c ((-1 : C₂) • y) = (-1 : C₂) • signFiberFun hx₀ c y :=
    ((signFiberHomeomorph hx₀ 0).symm c).1.2.2 (-1) y
  have h3 : RepSphere.toCube ((-1 : C₂) • y) = RepSphere.toCube y := by
    have hd : RepSphere.diskCoord ((-1 : C₂) • y) = RepSphere.diskCoord y := by
      funext i
      have : i = Fin.last 0 := Fin.ext (by omega)
      subst this
      simp only [RepSphere.diskCoord, Fin.snoc_last]
      exact RepSphere.toSphere_neg_one_smul_inr y 0
    change TauCeti.diskHomeomorphCube.{0} (0 + 1) _ = TauCeti.diskHomeomorphCube.{0} (0 + 1) _
    congr 3
  rw [signFiberFun_upper hx₀ c h1, h3] at h2
  rw [h2, smul_smul]
  simp

end Generic

section Homotopy

variable {X : Type*} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) {N : Type*}

/-- `|2 s - 1|`. -/
noncomputable def linPt (s : I) : ℝ := |2 * (s : ℝ) - 1|

/-- `|2s - 1|` lies in `[0, 1]`. -/
theorem linPt_mem (s : I) : 0 ≤ linPt s ∧ linPt s ≤ 1 := by
  obtain ⟨h0, h1⟩ := s.2
  refine ⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The parameter `(1 - u) |2s-1|² + u |2s-1|` of the homotopy. -/
noncomputable def rhoPt (u s : I) : I :=
  ⟨(1 - (u : ℝ)) * linPt s ^ 2 + u * linPt s, by
    obtain ⟨a0, a1⟩ := linPt_mem s
    obtain ⟨u0, u1⟩ := u.2
    exact ⟨by nlinarith [mul_nonneg u0 a0, mul_nonneg (sub_nonneg.2 u1) (mul_nonneg a0 a0)],
      by nlinarith [mul_nonneg u0 (sub_nonneg.2 a1),
        mul_nonneg (sub_nonneg.2 u1) (mul_nonneg a0 (sub_nonneg.2 a1))]⟩⟩

/-- The parameter `rhoPt u s` of the homotopy is continuous in both variables. -/
theorem continuous_rhoPt : Continuous fun p : I × I ↦ rhoPt p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have : Continuous fun s : I ↦ linPt s := by
    unfold linPt; fun_prop
  fun_prop

/-- At `u = 0` the parameter is `(2s - 1)²`, the one of the cube map (`toCube_repCube_one`). -/
theorem rhoPt_zero (s : I) : ((rhoPt 0 s : I) : ℝ) = (2 * (s : ℝ) - 1) ^ 2 := by
  simp [rhoPt, linPt, sq_abs]

/-- At `u = 1` the parameter is `|2s - 1|`, the one of the concatenation. -/
theorem rhoPt_one (s : I) : ((rhoPt 1 s : I) : ℝ) = linPt s := by
  simp [rhoPt]

variable (γ : GenLoop N (Ω^ (Fin (0 + 1)) X x₀) GenLoop.const)

/-- The homotopy from the underlying loop of `signFiberMap γ` (`u = 0`) to the concatenation of
the reversed `τ ∘ Γ` and `Γ` (`u = 1`): `τ ∘ γ` for `t ≤ 1/2` and `γ` for `t > 1/2` in the last
coordinate `t`, each run with the parameter `rhoPt u t`. -/
noncomputable def Hfun (u : I) (t : I^(N ⊕ Fin (0 + 1))) : X :=
  if (t (Sum.inr 0) : ℝ) ≤ 1 / 2 then
    (-1 : C₂) • (γ (fun i ↦ t (Sum.inl i))) (fun _ ↦ rhoPt u (t (Sum.inr 0)))
  else (γ (fun i ↦ t (Sum.inl i))) (fun _ ↦ rhoPt u (t (Sum.inr 0)))

/-- **`signFiberFun c` on the cube map `I¹ → S^σ`**: `τ ∘ c` at the parameter `(2s - 1)²` for
`s ≤ 1/2`, and `c` at that parameter for `s > 1/2` (`signFiberFun_lower`, `signFiberFun_upper`,
`toCube_repCube_one`). -/
theorem signFiberFun_repCube (c : Ω^ (Fin (0 + 1)) X x₀) (s : I^(Fin 1)) :
    signFiberFun hx₀ c (repCube 1 s) =
      if (s 0 : ℝ) ≤ 1 / 2 then (-1 : C₂) • c (fun _ ↦ rhoPt 0 (s 0))
      else c (fun _ ↦ rhoPt 0 (s 0)) := by
  have hx := RepSphere.circleX_eq s
  have hρ : (RepSphere.toCube (repCube 1 s) : I^(Fin (0 + 1))) = fun _ ↦ rhoPt 0 (s 0) := by
    funext i
    have : i = 0 := Fin.ext (by omega)
    subst this
    refine Subtype.ext ?_
    rw [RepSphere.toCube_repCube_one, rhoPt_zero, hx]
  split_ifs with h
  · rw [signFiberFun_lower hx₀ c, hρ]
    rw [RepSphere.height_repCube_one, hx]
    have : 2 * (s 0 : ℝ) - 1 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  · rw [signFiberFun_upper hx₀ c, hρ]
    rw [RepSphere.height_repCube_one, hx]
    have : 0 ≤ 2 * (s 0 : ℝ) - 1 := by linarith
    exact mul_nonneg (by positivity) this

omit [MulAction C₂ X] [ContinuousConstSMul C₂ X] in
/-- The evaluation `(c, z) ↦ c z` of loops is continuous. -/
theorem continuous_evalLoop :
    Continuous fun q : (Ω^ (Fin (0 + 1)) X x₀) × I^(Fin (0 + 1)) ↦ q.1.1 q.2 :=
  continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

/-- The constant points `0` and `1` of the cube `I¹` lie on its boundary. -/
theorem mem_boundary_const (a : I) (ha : a = 0 ∨ a = 1) :
    (fun _ : Fin (0 + 1) ↦ a) ∈ Cube.boundary (Fin (0 + 1)) :=
  ⟨0, ha⟩

omit [MulAction C₂ X] [ContinuousConstSMul C₂ X] in
/-- A loop is at the base point at the ends `0` and `1`. -/
theorem loop_apply_boundary (c : Ω^ (Fin (0 + 1)) X x₀) (a : I) (ha : a = 0 ∨ a = 1) :
    c (fun _ ↦ a) = x₀ :=
  c.2 _ (mem_boundary_const a ha)

include hx₀ in
/-- **The homotopy `Hfun` is continuous.** The two branches agree at `t = 1/2`: there the
parameter is `0`, so both give the base point, which `τ` fixes. -/
theorem continuous_Hfun : Continuous fun p : I × I^(N ⊕ Fin (0 + 1)) ↦ Hfun γ p.1 p.2 := by
  have hγ : Continuous fun p : I × I^(N ⊕ Fin (0 + 1)) ↦
      (γ.1 fun i ↦ p.2 (Sum.inl i)) :=
    γ.1.continuous.comp (continuous_pi fun i ↦
      (continuous_apply (Sum.inl i)).comp continuous_snd)
  have hq : Continuous fun p : I × I^(N ⊕ Fin (0 + 1)) ↦ (p.1, p.2 (Sum.inr 0)) :=
    continuous_fst.prodMk ((continuous_apply (Sum.inr 0)).comp continuous_snd)
  have hr : Continuous fun p : I × I^(N ⊕ Fin (0 + 1)) ↦
      (fun _ : Fin (0 + 1) ↦ rhoPt p.1 (p.2 (Sum.inr 0))) :=
    continuous_pi fun _ ↦ (continuous_rhoPt.comp hq :)
  have hv : Continuous fun p : I × I^(N ⊕ Fin (0 + 1)) ↦
      (γ.1 fun i ↦ p.2 (Sum.inl i)).1 (fun _ ↦ rhoPt p.1 (p.2 (Sum.inr 0))) :=
    continuous_evalLoop.comp (hγ.prodMk hr)
  have hs : Continuous fun p : I × I^(N ⊕ Fin (0 + 1)) ↦ ((p.2 (Sum.inr 0) : I) : ℝ) :=
    continuous_subtypeVal.comp ((continuous_apply _).comp continuous_snd)
  have hv' : Continuous fun p : I × I^(N ⊕ Fin (0 + 1)) ↦
      (-1 : C₂) • (γ.1 fun i ↦ p.2 (Sum.inl i)).1 (fun _ ↦ rhoPt p.1 (p.2 (Sum.inr 0))) :=
    hv.const_smul _
  exact Continuous.if_le hv' hv hs continuous_const fun p hp ↦ by
    have h0 : rhoPt p.1 (p.2 (Sum.inr 0)) = 0 := by
      refine Subtype.ext ?_
      have : (2 * ((p.2 (Sum.inr 0) : I) : ℝ) - 1) = 0 := by
        have hp' : ((p.2 (Sum.inr 0) : I) : ℝ) = 1 / 2 := hp
        rw [hp']; norm_num
      simp [rhoPt, linPt, this]
    change (-1 : C₂) • (γ.1 fun i ↦ p.2 (Sum.inl i)).1 (fun _ ↦ rhoPt p.1 (p.2 (Sum.inr 0))) =
      (γ.1 fun i ↦ p.2 (Sum.inl i)).1 (fun _ ↦ rhoPt p.1 (p.2 (Sum.inr 0)))
    rw [h0]
    have e := loop_apply_boundary (γ.1 fun i ↦ p.2 (Sum.inl i)) 0 (Or.inl rfl)
    exact (congrArg ((-1 : C₂) • ·) e).trans ((hx₀ (-1)).trans e.symm)

/-- At the ends `s = 0` and `s = 1` the parameter is `1`, for every `u`. -/
theorem rhoPt_of_boundary (u s : I) (hs : s = 0 ∨ s = 1) : rhoPt u s = 1 := by
  refine Subtype.ext ?_
  have : linPt s = 1 := by
    rcases hs with rfl | rfl <;> norm_num [linPt]
  simp [rhoPt, this]

omit [ContinuousConstSMul C₂ X] in
include hx₀ in
/-- **`Hfun u` sends the boundary of the cube to the base point**: on the faces of the coordinates
in `N` because `γ` is a generalized loop, on the faces of the last coordinate because the
parameter is `1` there (`rhoPt_of_boundary`). -/
theorem Hfun_boundary (u : I) (t : I^(N ⊕ Fin (0 + 1))) (ht : t ∈ Cube.boundary (N ⊕ Fin (0 + 1))) :
    Hfun γ u t = x₀ := by
  obtain ⟨k, hk⟩ := ht
  have key : (γ.1 fun i ↦ t (Sum.inl i)).1 (fun _ ↦ rhoPt u (t (Sum.inr 0))) = x₀ := by
    rcases k with i | j
    · have hb : (fun i ↦ t (Sum.inl i)) ∈ Cube.boundary N := ⟨i, hk⟩
      have h := γ.2 _ hb
      rw [h]
      rfl
    · have j0 : j = 0 := Fin.ext (by omega)
      subst j0
      rw [rhoPt_of_boundary u _ hk]
      exact loop_apply_boundary (γ.1 fun i ↦ t (Sum.inl i)) 1 (Or.inr rfl)
  unfold Hfun
  split_ifs
  · exact (congrArg ((-1 : C₂) • ·) key).trans (hx₀ (-1))
  · exact key

include hx₀ in
/-- The underlying loop of `signFiberMap γ` and the concatenation are homotopic. -/
theorem homotopic_of_Hfun (A B : GenLoop (N ⊕ Fin (0 + 1)) X x₀)
    (hA : ∀ t, A t = Hfun γ 0 t) (hB : ∀ t, B t = Hfun γ 1 t) : GenLoop.Homotopic A B := by
  refine ⟨{ toContinuousMap := ⟨fun p ↦ Hfun γ p.1 p.2, continuous_Hfun hx₀ γ⟩
            map_zero_left := fun t ↦ ?_, map_one_left := fun t ↦ ?_, prop' := ?_ }⟩
  · exact (hA t).symm
  · exact (hB t).symm
  · intro u t ht
    change Hfun γ u t = A.1 t
    rw [Hfun_boundary hx₀ γ u t ht, A.2 t ht]

variable (X x₀) in
/-- The action of the generator of `C₂`, as a based map. -/
def tauMap : C(X, X) := ⟨fun z ↦ (-1 : C₂) • z, continuous_const_smul _⟩

/-- The loop `Γ` of the class `π_N(Ω X) ≃ π_{N ⊕ 1}(X)`. -/
noncomputable def curryLoop : GenLoop (N ⊕ Fin (0 + 1)) X x₀ :=
  GenLoop.genLoopGenLoopEquiv x₀ γ

/-- The class of `curryLoop γ`. -/
noncomputable def curryClass : HomotopyGroup (N ⊕ Fin (0 + 1)) X x₀ := ⟦curryLoop γ⟧

omit [MulAction C₂ X] [ContinuousConstSMul C₂ X] in
/-- `curryLoop γ` at `t` is `γ` at the coordinates of `t` in `N`, evaluated at the last
coordinate. -/
theorem curryLoop_apply (t : I^(N ⊕ Fin (0 + 1))) :
    curryLoop γ t = (γ (fun i ↦ t (Sum.inl i))) (fun j ↦ t (Sum.inr j)) :=
  GenLoop.genLoopGenLoopEquiv_apply _ _

variable [DecidableEq N]

/-- For `s > 1/2` the second half of the concatenation runs with the parameter
`2s - 1 = |2s - 1|`. -/
theorem projIcc_two_sub_one (s : I) (h : ¬ (s : ℝ) ≤ 1 / 2) :
    projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1) = rhoPt 1 s := by
  refine Subtype.ext ?_
  have h1 : (1 / 2 : ℝ) < s := not_le.1 h
  rw [rhoPt_one, linPt, abs_of_nonneg (by linarith)]
  rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith [s.2.2]⟩]

/-- For `s ≤ 1/2` the reversed first half of the concatenation runs with the parameter
`1 - 2s = |2s - 1|`. -/
theorem symm_projIcc_two (s : I) (h : (s : ℝ) ≤ 1 / 2) :
    σ (projIcc 0 1 zero_le_one (2 * (s : ℝ))) = rhoPt 1 s := by
  refine Subtype.ext ?_
  rw [rhoPt_one, linPt, abs_of_nonpos (by linarith)]
  rw [unitInterval.coe_symm_eq, Set.projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩]
  ring

include hx₀ in
/-- **At `u = 1` the homotopy is the concatenation** of the reversed `τ ∘ Γ` and `Γ` in the last
coordinate (`projIcc_two_sub_one`, `symm_projIcc_two`). -/
theorem transAt_eq_Hfun (t : I^(N ⊕ Fin (0 + 1))) :
    (GenLoop.transAt (Sum.inr (0 : Fin (0 + 1)))
      (GenLoop.symmAt (Sum.inr (0 : Fin (0 + 1)))
        (GenLoop.map (tauMap X) (hx₀ (-1)) (curryLoop γ))) (curryLoop γ) : GenLoop _ X x₀) t =
      Hfun γ 1 t := by
  simp only [GenLoop.transAt, GenLoop.symmAt, GenLoop.coe_copy, curryLoop_apply]
  unfold Hfun
  split_ifs with h
  · refine (GenLoop.map_apply (tauMap X) (hx₀ (-1)) (curryLoop γ) _).trans ?_
    change (-1 : C₂) • curryLoop γ _ = _
    rw [curryLoop_apply]
    congr 1
    have e1 : (fun i : N ↦ (if (Sum.inl i : N ⊕ Fin (0 + 1)) = Sum.inr 0 then
          σ (Function.update t (Sum.inr 0)
            (projIcc 0 1 zero_le_one (2 * ↑(t (Sum.inr 0)))) (Sum.inr 0))
        else Function.update t (Sum.inr 0)
          (projIcc 0 1 zero_le_one (2 * ↑(t (Sum.inr 0)))) (Sum.inl i))) =
        fun i ↦ t (Sum.inl i) := by
      funext i; simp
    have e2 : (fun j : Fin (0 + 1) ↦ (if (Sum.inr j : N ⊕ Fin (0 + 1)) = Sum.inr 0 then
          σ (Function.update t (Sum.inr 0)
            (projIcc 0 1 zero_le_one (2 * ↑(t (Sum.inr 0)))) (Sum.inr 0))
        else Function.update t (Sum.inr 0)
          (projIcc 0 1 zero_le_one (2 * ↑(t (Sum.inr 0)))) (Sum.inr j))) =
        fun _ ↦ rhoPt 1 (t (Sum.inr 0)) := by
      funext j
      have : j = 0 := Fin.ext (by omega)
      subst this
      simp only [ite_true, Function.update_self]
      exact symm_projIcc_two _ h
    exact congrArg₂ (fun a b ↦ (γ a) b) e1 e2
  · have e2 : (fun j : Fin (0 + 1) ↦ Function.update t (Sum.inr 0)
        (projIcc 0 1 zero_le_one (2 * ↑(t (Sum.inr 0)) - 1)) (Sum.inr j)) =
        fun _ ↦ rhoPt 1 (t (Sum.inr 0)) := by
      funext j
      have : j = 0 := Fin.ext (by omega)
      subst this
      simp only [Function.update_self]
      exact projIcc_two_sub_one _ h
    have e1 : (fun i ↦ Function.update t (Sum.inr 0)
        (projIcc 0 1 zero_le_one (2 * ↑(t (Sum.inr 0)) - 1)) (Sum.inl i)) =
        fun i ↦ t (Sum.inl i) := by
      funext i; simp
    exact congrArg₂ (fun a b ↦ (γ a) b) e1 e2

/-- The map `Ω X → SignMaps X x₀ 1` of `signFiberMap`, as a continuous map. -/
noncomputable def sfMap : C(Ω^ (Fin (0 + 1)) X x₀, SignMaps X x₀ (0 + 1)) :=
  (⟨Subtype.val, continuous_subtypeVal⟩ : C(SignFiber hx₀ 0, _)).comp
    (signFiberHomeomorph hx₀ 0).symm.toContinuousMap

/-- `sfMap` sends the constant loop to the constant map. -/
theorem sfMap_const : sfMap hx₀ GenLoop.const = BasedEquivariantMaps.const hx₀ :=
  congrArg Subtype.val ((signFiberHomeomorph hx₀ 0).symm_apply_apply (SignFiber.pt hx₀ 0))

include hx₀ in
/-- **The underlying class of `signFiberMap γ`.** For `b = 1`, the underlying map of the image of
`[γ] ∈ π_N(Ω X)` is `[Γ] · (τ_* [Γ])⁻¹` in `π_{N ⊕ 1}(X)`, where `Γ` is `γ` read as a loop of
dimension `N ⊕ 1` and `τ` is the action of the generator of `C₂`. -/
theorem underlying_signFiberMap [Nonempty N] :
    underlying (repCube 1) (repCube_boundary 1)
        (signFiberMap hx₀ 0 (⟦γ⟧ : HomotopyGroup N (Ω^ (Fin (0 + 1)) X x₀) GenLoop.const)) =
      curryClass γ * (HomotopyGroup.map (tauMap X) (hx₀ (-1)) (curryClass γ))⁻¹ := by
  let A := underlyingLoop (repCube 1) (repCube_boundary 1)
    (GenLoop.map (sfMap hx₀) (sfMap_const hx₀) γ)
  let B := GenLoop.transAt (Sum.inr (0 : Fin (0 + 1)))
      (GenLoop.symmAt (Sum.inr (0 : Fin (0 + 1)))
        (GenLoop.map (tauMap X) (hx₀ (-1)) (curryLoop γ))) (curryLoop γ)
  have hA : ∀ t, A t = Hfun γ 0 t := fun t ↦ by
    simp only [A, underlyingLoop_apply]
    erw [GenLoop.map_apply]
    change signFiberFun hx₀ (γ fun i ↦ t (Sum.inl i)) (repCube 1 fun j ↦ t (Sum.inr j)) = _
    rw [signFiberFun_repCube hx₀]
    rfl
  have h1 : underlying (repCube 1) (repCube_boundary 1)
      (signFiberMap hx₀ 0 (⟦γ⟧ : HomotopyGroup N (Ω^ (Fin (0 + 1)) X x₀) GenLoop.const)) =
      (⟦A⟧ : HomotopyGroup (N ⊕ Fin (0 + 1)) X x₀) := rfl
  rw [h1, Quotient.sound (homotopic_of_Hfun hx₀ γ A B hA (transAt_eq_Hfun hx₀ γ))]
  have h2 : (HomotopyGroup.map (tauMap X) (hx₀ (-1)) (curryClass γ))⁻¹ =
      (⟦GenLoop.symmAt (Sum.inr (0 : Fin (0 + 1)))
        (GenLoop.map (tauMap X) (hx₀ (-1)) (curryLoop γ))⟧ :
          HomotopyGroup (N ⊕ Fin (0 + 1)) X x₀) :=
    HomotopyGroup.inv_spec (i := Sum.inr 0)
  rw [h2]
  exact (HomotopyGroup.mul_spec (i := Sum.inr 0)).symm

end Homotopy

end AtlasOfSpheres
