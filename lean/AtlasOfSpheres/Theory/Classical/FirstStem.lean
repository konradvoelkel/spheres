module

public import AtlasOfSpheres.Theory.Foundations.FlipFirst
public import AtlasOfSpheres.Theory.Classical.SphereReflection
public import AtlasOfSpheres.Theory.Classical.LoopCup
public import AtlasOfSpheres.Theory.Classical.ProjectivePlane
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.Topology.ComplexProjectiveSpace.Sphere2
public import Mathlib.Algebra.Field.ZMod

/-!
# The first stem

$`\pi_{n+1}(S^n) \cong \mathbb{Z}/2` for $`n \geq 3`, and the first stable stem is $`\mathbb{Z}/2`.

By Freudenthal's theorem it is enough to know $`\pi_4(S^3)`, which is a quotient of
$`\pi_3(S^2) \cong \mathbb{Z}` under the suspension $`E`. Two facts decide which quotient:

* `sphereSuspensionHom_mul_self`: $`E(a)^2 = 1` for every $`a \in \pi_3(S^2)`. A pointed self-map of
  a sphere that acts by $`-1` on the bottom homotopy group changes the sign of $`E` in every degree
  (`sphereSuspensionHom_map_eq_inv`); the reflection of $`S^2` is such a map, and it acts trivially
  on $`\pi_3(S^2)`, because along the Hopf map it is covered by the complex conjugation of $`S^3`,
  which is homotopic to the identity (`map_flipSphere`).
* `not_subsingleton_pi_four`: $`\pi_4(S^3) \neq 0`. If it were zero, $`\pi_3(\Omega S^3)` would
  vanish, so a map from the complex projective line to $`\Omega S^3` that generates $`H_2` would
  extend over the projective plane. The square of the generator of
  $`H^2(\mathbb{CP}^2; \mathbb{F}_2)` is not zero, while every class of degree two of $`\Omega S^3`
  has square zero modulo two (`LoopCup.singularCup_self_eq_zero`).

## Main results

* `spherePi_three_four`: $`\pi_4(S^3) \cong \mathbb{Z}/2`.
* `spherePi_succ`: $`\pi_{n+1}(S^n) \cong \mathbb{Z}/2` for $`n \geq 3`.
* `spherePi_two_four`: $`\pi_4(S^2) \cong \mathbb{Z}/2`.
* `stableStem_one`: $`\pi^s_1 \cong \mathbb{Z}/2`.

## Generality

`map_reverseLoop` holds for the loops of any space and `homotopicRel_of_map_eq` for maps from a
sphere to any space; `nonempty_addEquiv_zmod_two` is about abelian groups.
`sphereSuspensionHom_map_eq_inv` holds for every $`S^n` with $`n \geq 2`. The conjugation argument
(`map_flipSphere`) is special to $`n = 2`: it uses the Hopf map. The atlas uses the case
$`\pi_4(S^3)` only; an odd prime would need another argument (the suspension of $`\pi_{2p}(S^3)`).

## References

The route is ours. The statement is Freudenthal's (H. Freudenthal, _Über die Klassen der
Sphärenabbildungen I_, Compositio Math. 5 (1938); not read for this file, so without a locator);
the argument with the cup square on $`\mathbb{CP}^2` is the one of the Hopf invariant.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Metric Module

namespace AtlasOfSpheres.FirstStem

open Freudenthal LoopCup ProjectivePlane

/-! ### Reflections and the suspension -/

section Reversal

variable {X : Type} [TopologicalSpace X] (x : X)

/-- The reversal of loops $`\gamma \mapsto \bar\gamma`, $`\bar\gamma(t) = \gamma(1 - t)`, as a
continuous map of the loop space $`\Omega_x X` to itself. -/
def reverseLoop : C(Path x x, Path x x) := ⟨Path.symm, Path.continuous_symm⟩

/-- The reversal fixes the constant loop. -/
lemma reverseLoop_refl : reverseLoop x (Path.refl x) = Path.refl x := Path.refl_symm

/-- *Reversal of loops acts by inversion*: on $`\pi_{m+1}(\Omega_x X)` the map induced by the
reversal of loops is $`a \mapsto a^{-1}`.

Proof: under the isomorphism $`\pi_{m+1}(\Omega_x X) \cong \pi_{m+2}(X)` of TauCeti, the reversal of
loops is the reversal of the last coordinate of a cube, and that represents the inverse. -/
theorem map_reverseLoop (m : ℕ) (a : HomotopyGroup (Fin (m + 1)) (Path x x) (Path.refl x)) :
    HomotopyGroup.map (reverseLoop x) (reverseLoop_refl x) a = a⁻¹ := by
  let e := HomotopyGroup.pathLoopSpaceMulEquiv (X := X) (x := x) m
  induction a using Quotient.inductionOn with | h p => ?_
  let q : HomotopyGroup (Fin (m + 1)) (Path x x) (Path.refl x) := ⟦p⟧
  have h₁ : e (HomotopyGroup.map (reverseLoop x) (reverseLoop_refl x) q) =
      ⟦GenLoop.genLoopLoopHomeomorph x (m + 1)
        (GenLoop.map (reverseLoop x) (reverseLoop_refl x) p)⟧ :=
    HomotopyGroup.pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph m _
  have h₂ : e q⁻¹ = ⟦GenLoop.symmAt (Fin.last (m + 1))
      (GenLoop.genLoopLoopHomeomorph x (m + 1) p)⟧ :=
    ((map_inv e q).trans (congrArg _
      (HomotopyGroup.pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph m p))).trans
        HomotopyGroup.inv_spec
  refine e.injective (h₁.trans (Eq.trans (congrArg _ (GenLoop.ext _ _ fun z ↦ ?_)) h₂.symm))
  rw [GenLoop.genLoopLoopHomeomorph_apply, GenLoop.symmAt_apply,
    GenLoop.genLoopLoopHomeomorph_apply, GenLoop.map_apply]
  have hz : (fun i : Fin (m + 1) ↦ Function.update z (Fin.last (m + 1))
      (unitInterval.symm (z (Fin.last (m + 1)))) i.castSucc) = fun i ↦ z i.castSucc :=
    funext fun i ↦ Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  rw [hz, Function.update_self]
  rfl

end Reversal

/-- Two pointed maps $`f, g \colon S^n \to X` with $`f_*(\iota_n) = g_*(\iota_n)` in $`\pi_n(X)`,
where $`\iota_n \in \pi_n(S^n)` is the class of the identity, are homotopic relative to the base
point. -/
theorem homotopicRel_of_map_eq {X : Type} [TopologicalSpace X] {x : X} {n : ℕ} [NeZero n]
    {f g : C(Sphere n, X)} (hf : f (Sphere.pt n) = x) (hg : g (Sphere.pt n) = x)
    (h : HomotopyGroup.map f hf (sphereGenLoopClass n) =
      HomotopyGroup.map g hg (sphereGenLoopClass n)) : f.HomotopicRel g {Sphere.pt n} := by
  rw [sphereGenLoopClass_def, HomotopyGroup.map_mk, HomotopyGroup.map_mk] at h
  have h' := GenLoop.homotopic_iff_toSphere.1 (Quotient.exact h)
  have hid : GenLoop.toSphere (sphereGenLoop n) = ContinuousMap.id _ := by
    ext1 s
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
    exact (GenLoop.toSphere_cubeToSphere (sphereGenLoop n) z).trans (sphereGenLoop_apply z)
  rwa [GenLoop.toSphere_map, GenLoop.toSphere_map, hid, ContinuousMap.comp_id,
    ContinuousMap.comp_id] at h'

/-- *Antisymmetry of the suspension.* Let $`n = m + 2 \geq 2` and let $`f \colon S^n \to S^n` be a
pointed map that acts on $`\pi_n(S^n)` by inversion. Then $`E(f_* a) = E(a)^{-1}` for every
$`a \in \pi_{k+1}(S^n)`, where $`E \colon \pi_{k+1}(S^n) \to \pi_{k+2}(S^{n+1})` is the suspension.

Proof: $`E` is induced by $`\sigma \colon S^n \to \Omega S^{n+1}`
(`Freudenthal.sphereSuspensionHom_eq`). The maps $`\sigma \circ f` and $`\bar\sigma` (the reversed
loops) take the same value on $`\iota_n`, since $`f` inverts it by hypothesis and the reversal
inverts everything (`map_reverseLoop`). So they are homotopic relative to the base point
(`homotopicRel_of_map_eq`) and induce the same map on every homotopy group, where the reversal is
again the inversion. -/
theorem sphereSuspensionHom_map_eq_inv (m k : ℕ) (f : C(Sphere (m + 2), Sphere (m + 2)))
    (hf : f (Sphere.pt (m + 2)) = Sphere.pt (m + 2))
    (h : ∀ a : SpherePi (m + 2) (m + 2), HomotopyGroup.map f hf a = a⁻¹)
    (a : SpherePi (m + 2) (k + 1)) :
    sphereSuspensionHom (m + 2) k (HomotopyGroup.map f hf a) =
      (sphereSuspensionHom (m + 2) k a)⁻¹ := by
  have hσ := suspensionLoop_pt (m + 2)
  have hr := reverseLoop_refl (Sphere.pt (m + 2 + 1))
  have h1 : ((suspensionLoop (m + 2)).comp f) (Sphere.pt (m + 2)) = Path.refl _ := by
    rw [ContinuousMap.comp_apply, hf, hσ]
  have h2 : ((reverseLoop (Sphere.pt (m + 2 + 1))).comp (suspensionLoop (m + 2)))
      (Sphere.pt (m + 2)) = Path.refl _ := by
    rw [ContinuousMap.comp_apply, hσ, hr]
  have c1 (j : ℕ) (b : SpherePi (m + 2) (j + 1)) :
      HomotopyGroup.map ((suspensionLoop (m + 2)).comp f) h1 b =
        HomotopyGroup.map (suspensionLoop (m + 2)) hσ (HomotopyGroup.map f hf b) :=
    (congrFun (HomotopyGroup.map_comp_map _ _ _ _) b).symm
  have c2 (j : ℕ) (b : SpherePi (m + 2) (j + 1)) :
      HomotopyGroup.map ((reverseLoop (Sphere.pt (m + 2 + 1))).comp (suspensionLoop (m + 2))) h2 b =
        (HomotopyGroup.map (suspensionLoop (m + 2)) hσ b)⁻¹ :=
    (congrFun (HomotopyGroup.map_comp_map _ _ _ _) b).symm.trans (map_reverseLoop _ j _)
  have h₁ : ((suspensionLoop (m + 2)).comp f).HomotopicRel
      ((reverseLoop (Sphere.pt (m + 2 + 1))).comp (suspensionLoop (m + 2))) {Sphere.pt (m + 2)} :=
    homotopicRel_of_map_eq h1 h2 (((c1 (m + 1) _).trans (congrArg _ (h _))).trans
      ((map_inv (HomotopyGroup.mapHom (N := Fin (m + 2)) (suspensionLoop (m + 2)) hσ)
        (sphereGenLoopClass (m + 2))).trans
          (c2 (m + 1) (sphereGenLoopClass (m + 2))).symm))
  rw [sphereSuspensionHom_eq, sphereSuspensionHom_eq, ← map_inv]
  refine congrArg _ ((c1 k a).symm.trans (Eq.trans ?_ (c2 k a)))
  exact congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := Fin (k + 1)) h1
    (Set.mem_singleton _) h₁) a

/-! ### Twice the suspension of the Hopf map is zero -/

/-- The base point $`(1, 0)` of $`S^3 \subset \mathbb{C}^2`. -/
def v₀ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The rotation of $`\mathbb{C}^2 = \mathbb{R}^4` by the angle $`\pi t` in the plane of the two
imaginary parts; the real parts stay fixed. For $`t = 1` it is the complex conjugation. -/
def rotVec (t : ℝ) (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[⟨(v 0).re, Real.cos (Real.pi * t) * (v 0).im - Real.sin (Real.pi * t) * (v 1).im⟩,
    ⟨(v 1).re, Real.sin (Real.pi * t) * (v 0).im + Real.cos (Real.pi * t) * (v 1).im⟩]

/-- The rotation maps the unit sphere to itself. -/
lemma rotVec_mem (t : ℝ) (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    rotVec t v ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  have h := EuclideanSpace.norm_sq_eq (v : EuclideanSpace ℂ (Fin 2))
  rw [norm_eq_of_mem_sphere v, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply] at h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * t)
  simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -h + (((v : EuclideanSpace ℂ (Fin 2)) 0).im ^ 2 +
    ((v : EuclideanSpace ℂ (Fin 2)) 1).im ^ 2) * hcs

/-- The rotation is continuous in the angle and the vector together. -/
lemma continuous_rotVec :
    Continuous fun x : ℝ × EuclideanSpace ℂ (Fin 2) ↦ rotVec x.1 x.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;>
  · refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact Complex.continuous_re.comp (by fun_prop)
    · have h0 : Continuous fun x : ℝ × EuclideanSpace ℂ (Fin 2) ↦ (x.2 0).im :=
        Complex.continuous_im.comp (by fun_prop)
      have h1 : Continuous fun x : ℝ × EuclideanSpace ℂ (Fin 2) ↦ (x.2 1).im :=
        Complex.continuous_im.comp (by fun_prop)
      fun_prop

/-- For $`t = 1` the rotation is the complex conjugation of both coordinates. -/
lemma rotVec_one (v : EuclideanSpace ℂ (Fin 2)) :
    rotVec 1 v = !₂[(starRingEnd ℂ) (v 0), (starRingEnd ℂ) (v 1)] := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [rotVec]

/-- For $`t = 0` the rotation is the identity. -/
lemma rotVec_zero (v : EuclideanSpace ℂ (Fin 2)) : rotVec 0 v = v := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [rotVec]

/-- Every rotation fixes the base point $`(1, 0)`. -/
lemma rotVec_v₀ (t : ℝ) : rotVec t v₀ = v₀ := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [rotVec, v₀]

/-- The complex conjugation $`c(z_1, z_2) = (\bar z_1, \bar z_2)` of $`S^3 \subset \mathbb{C}^2`. -/
def conjSphere :
    C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
  ⟨fun v ↦ ⟨rotVec 1 v, rotVec_mem 1 v⟩,
    (continuous_rotVec.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩

/-- The complex conjugation of $`S^3` is homotopic to the identity relative to the base point: the
rotations `rotVec` by the angles from $`0` to $`\pi` are the homotopy. -/
lemma conjSphere_homotopicRel :
    (ContinuousMap.id (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).HomotopicRel conjSphere {v₀} :=
  ⟨{ toFun := fun x ↦ ⟨rotVec x.1 x.2, rotVec_mem x.1 x.2⟩
     continuous_toFun := (continuous_rotVec.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
     map_zero_left := fun v ↦ Subtype.ext (rotVec_zero v)
     map_one_left := fun v ↦ rfl
     prop' := fun t v hv ↦ by
      obtain rfl := Set.mem_singleton_iff.1 hv
      exact Subtype.ext (rotVec_v₀ t) }⟩

/-- The Hopf map $`h \colon S^3 \to S^2`, followed by the exchange of the first and the last
coordinate of $`\mathbb{R}^3`, so that it sends the base point $`(1, 0)` to the base point of
$`S^2`. -/
def hopfPt : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, Sphere 2) :=
  (sphereHomeomorphOfLinearIsometryEquiv
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2))).toContinuousMap.comp
      hopfSphere2

/-- The coordinates of $`h` are those of TauCeti's Hopf map, the first and the last exchanged. -/
lemma hopfPt_apply (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (i : Fin 3) :
    (hopfPt v : EuclideanSpace ℝ (Fin 3)) i =
      (hopfSphere2 v : EuclideanSpace ℝ (Fin 3)) (Equiv.swap (0 : Fin 3) 2 i) := by
  rfl

/-- $`h` sends the base point $`(1, 0)` of $`S^3` to the base point of $`S^2`. -/
lemma hopfPt_v₀ : hopfPt v₀ = Sphere.pt 2 := by
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  rw [hopfPt_apply, show hopfSphere2 v₀ = Sphere2.north from hopfSphere2_single_zero,
    Sphere2.coe_north]
  fin_cases i <;> simp [Equiv.swap_apply_def, Fin.ext_iff]

/-- The reflection $`r(x_0, x_1, x_2) = (-x_0, x_1, x_2)` of $`S^2`. -/
def flipSphere : C(Sphere 2, Sphere 2) :=
  ⟨(flipFirst 2).toLinearIsometry.unitSphereMap,
    (flipFirst 2).toLinearIsometry.continuous_unitSphereMap⟩

/-- The coordinates of the reflection $`r`. -/
lemma flipSphere_apply (x : Sphere 2) (i : Fin 3) : (flipSphere x : EuclideanSpace ℝ (Fin 3)) i =
    if i = 0 then -(x : EuclideanSpace ℝ (Fin 3)) 0 else (x : EuclideanSpace ℝ (Fin 3)) i := by
  rw [show (flipSphere x : EuclideanSpace ℝ (Fin 3)) = flipFirst 2 x from
    LinearIsometry.coe_unitSphereMap_apply _ x]
  exact flipFirst_apply 2 x i

/-- The reflection $`r` fixes the base point of $`S^2`. -/
lemma flipSphere_pt : flipSphere (Sphere.pt 2) = Sphere.pt 2 := by
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  rw [flipSphere_apply]
  fin_cases i <;> simp [Fin.ext_iff]

/-- The Hopf map carries the complex conjugation of $`S^3` to the reflection of $`S^2`:
$`r \circ h = h \circ c`. -/
lemma flipSphere_comp_hopfPt : flipSphere.comp hopfPt = hopfPt.comp conjSphere := by
  refine ContinuousMap.ext fun v ↦ Subtype.ext (PiLp.ext fun i ↦ ?_)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, flipSphere_apply, hopfPt_apply,
    hopfPt_apply, hopfPt_apply, coe_hopfSphere2_apply, coe_hopfSphere2_apply]
  have h : (conjSphere v : EuclideanSpace ℂ (Fin 2)) =
      !₂[(starRingEnd ℂ) ((v : EuclideanSpace ℂ (Fin 2)) 0),
        (starRingEnd ℂ) ((v : EuclideanSpace ℂ (Fin 2)) 1)] := rotVec_one v
  rw [h]
  fin_cases i <;> simp [Equiv.swap_apply_def, Fin.ext_iff]; ring

/-- *The reflection of $`S^2` acts trivially on $`\pi_3(S^2)`.*

Proof: the Hopf map $`h` is bijective on $`\pi_3` (TauCeti), so every class is $`h_* b`. Since
$`r \circ h = h \circ c` (`flipSphere_comp_hopfPt`) and the conjugation $`c` is homotopic to the
identity relative to the base point (`conjSphere_homotopicRel`),
$`r_* h_* b = h_* c_* b = h_* b`. -/
theorem map_flipSphere (a : SpherePi 2 3) : HomotopyGroup.map flipSphere flipSphere_pt a = a := by
  let P := sphereHomeomorphOfLinearIsometryEquiv
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2))
  have hP : Function.Bijective (HomotopyGroup.map (N := Fin 3) hopfPt hopfPt_v₀) := by
    have h := (HomotopyGroup.homeomorphEquivOfEq (N := Fin 3) P hopfPt_v₀).bijective.comp
      (bijective_homotopyGroupMap_hopfSphere2 (N := Fin 3) (by simp) v₀)
    refine (congrArg Function.Bijective ?_).mp h
    exact HomotopyGroup.map_comp_map _ _ _ _
  obtain ⟨b, rfl⟩ := hP.2 a
  have hc : conjSphere v₀ = v₀ := Subtype.ext (rotVec_v₀ 1)
  have h₀ : HomotopyGroup.map (N := Fin 3) conjSphere hc b = b :=
    (congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := Fin 3) (f := ContinuousMap.id _)
      (y := v₀) rfl (Set.mem_singleton _) conjSphere_homotopicRel) b).symm.trans
        (HomotopyGroup.map_id_apply b)
  have h₁ : HomotopyGroup.map flipSphere flipSphere_pt (HomotopyGroup.map hopfPt hopfPt_v₀ b) =
      HomotopyGroup.map hopfPt hopfPt_v₀ (HomotopyGroup.map (N := Fin 3) conjSphere hc b) := by
    refine (congrFun (HomotopyGroup.map_comp_map _ _ _ _) b).trans
      (Eq.trans ?_ (congrFun (HomotopyGroup.map_comp_map _ _ _ _) b).symm)
    simp only [flipSphere_comp_hopfPt]
  exact h₁.trans (congrArg _ h₀)

/-- *The suspension of every element of $`\pi_3(S^2)` has order two*: $`E(a)^2 = 1` in
$`\pi_4(S^3)`.

Proof: the reflection $`r` of $`S^2` has determinant $`-1` (`det_flipFirst`), so it acts on
$`\pi_2(S^2)` by inversion (`spherePi_map_unitSphereMap_eq_inv`), and therefore
$`E(r_* a) = E(a)^{-1}` (`sphereSuspensionHom_map_eq_inv`). But $`r_* a = a` (`map_flipSphere`). -/
theorem sphereSuspensionHom_mul_self (a : SpherePi 2 3) :
    sphereSuspensionHom 2 2 a * sphereSuspensionHom 2 2 a = 1 := by
  have h := sphereSuspensionHom_map_eq_inv 0 2 flipSphere flipSphere_pt
    (spherePi_map_unitSphereMap_eq_inv 0 (flipFirst 2).toLinearIsometry (det_flipFirst 2)
      flipSphere_pt) a
  rw [map_flipSphere] at h
  exact mul_eq_one_iff_eq_inv.2 h

/-! ### `π₄(S³)` is not zero -/

/-- If $`\pi_4(S^3) = 0`, then $`\pi_3` of the Moore loop space $`\Omega' S^3` vanishes at every
base point: $`\pi_3(\Omega S^3) \cong \pi_4(S^3)`, the Moore loops are weakly equivalent to the
loops (`LoopCup.isWeakHomotopyEquivalence_loopToMoore`), and $`\Omega' S^3` is path-connected
because $`\pi_1(S^3) = 0`. -/
lemma subsingleton_pi_three_moore (h : Subsingleton (SpherePi 3 4)) (x : MooreLoopSphere 2) :
    Subsingleton (HomotopyGroup (Fin 3) (MooreLoopSphere 2) x) := by
  have hw := isWeakHomotopyEquivalence_loopToMoore 2
  have h₀ : Subsingleton (HomotopyGroup (Fin 3) (LoopSphere 2) (Path.refl _)) :=
    (HomotopyGroup.pathLoopSpaceMulEquiv (X := Sphere 3) (x := Sphere.pt 3) 2).toEquiv.subsingleton
  have h₁ : Subsingleton (HomotopyGroup (Fin 3) (MooreLoopSphere 2)
      (loopToMoore 2 (Path.refl _))) :=
    (Equiv.ofBijective _ (hw.bijective 3 (Path.refl _))).symm.subsingleton
  have : PathConnectedSpace (MooreLoopSphere 2) :=
    (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 (pole 2)).2
      (subsingleton_spherePi (n := 3) (by omega) _)
  exact subsingleton_homotopyGroup_of_pathConnectedSpace h₁

/-- *$`\pi_4(S^3)` is not zero.*

Proof: suppose it is. Then $`\pi_3(\Omega' S^3) = 0` (`subsingleton_pi_three_moore`), so a class of
$`H^2(\Omega' S^3; \mathbb{F}_2)` whose square is zero restricts to zero along every map
$`\mathbb{CP}^1 \to \Omega' S^3` (`ProjectivePlane.map_eq_zero_of_singularCup_self_eq_zero`: the map
extends over $`\mathbb{CP}^2`, where a nonzero class of degree two has a nonzero square). Every
class of degree two on $`\Omega' S^3` has square zero modulo two
(`LoopCup.singularCup_self_eq_zero`). So $`\sigma \colon \mathbb{CP}^1 \cong S^2 \to \Omega' S^3` is
zero on $`H^2(-; \mathbb{F}_2)`. But $`\sigma` is $`3`-connected
(`LoopCup.isNConnected_mooreSuspension`), hence an isomorphism on $`H^2`, and
$`H^2(\mathbb{CP}^1; \mathbb{F}_2) \neq 0`. -/
theorem not_subsingleton_pi_four : ¬ Subsingleton (SpherePi 3 4) := by
  intro h
  let k := ZMod 2
  let f : C(ComplexProjectiveSpace 1, MooreLoopSphere 2) :=
    (mooreSuspension 2).comp ComplexProjectiveSpace.homeomorphSphere2.toContinuousMap
  have hf : f.IsNConnected 3 :=
    (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff'.2
      (isNConnected_mooreSuspension 0 (j := 1) le_rfl)
  have hiso := hf.isIso_singularCohomologyMap k k (𝟙_ (ModuleCat.{0} k)) (m := 2) (by omega)
  have hr : finrank k (Coh k (TopCat.of (ComplexProjectiveSpace 1)) 2) = 1 :=
    (ComplexProjectiveSpace.finrank_singularCohomology (n := 1) k 2).trans (by norm_num)
  have : Nontrivial (Coh k (TopCat.of (ComplexProjectiveSpace 1)) 2) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : Coh k (TopCat.of (ComplexProjectiveSpace 1)) 2)
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
    (R := 𝟙_ (ModuleCat.{0} k)) (k := k) (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom f) 2)).2 u
  refine hu (hx.symm.trans ?_)
  exact map_eq_zero_of_singularCup_self_eq_zero k (subsingleton_pi_three_moore h) x
    (LoopCup.singularCup_self_eq_zero k (by decide) 0 x) f

/-- Every element of $`\pi_4(S^3)` has order two: the suspension $`\pi_3(S^2) \to \pi_4(S^3)` is
onto (`Freudenthal.surjective_sphereSuspensionHom`) and its values have order two
(`sphereSuspensionHom_mul_self`). -/
theorem mul_self_eq_one_pi_four (a : SpherePi 3 4) : a * a = 1 := by
  obtain ⟨b, rfl⟩ := surjective_sphereSuspensionHom (n := 2) (k := 2) (by omega) a
  exact sphereSuspensionHom_mul_self b

/-- A nontrivial abelian group $`A` that is a quotient of $`\mathbb{Z}` and in which $`a + a = 0`
for every $`a` is isomorphic to $`\mathbb{Z}/2`. -/
theorem nonempty_addEquiv_zmod_two {A : Type} [AddCommGroup A] [Nontrivial A] (f : ℤ →+ A)
    (hf : Function.Surjective f) (h2 : ∀ a : A, a + a = 0) : Nonempty (A ≃+ ZMod 2) := by
  have h : f (2 : ℕ) = 0 := by
    rw [show ((2 : ℕ) : ℤ) = 1 + 1 by norm_num, map_add, h2]
  let φ : ZMod 2 →+ A := ZMod.lift 2 ⟨f, h⟩
  have hφ (n : ℤ) : φ n = f n := ZMod.lift_coe 2 ⟨f, h⟩ n
  refine ⟨(AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x hx ↦ ?_, fun a ↦ ?_⟩).symm⟩
  · by_contra hne
    obtain rfl : x = 1 := by
      revert hne
      generalize x = y
      decide +revert
    refine not_subsingleton A ⟨fun a b ↦ ?_⟩
    have h0 (a : A) : a = 0 := by
      obtain ⟨n, rfl⟩ := hf a
      have h1 : f 1 = 0 := by simpa using (hφ 1).symm.trans (by simpa using hx)
      rw [← mul_one n, ← smul_eq_mul, map_zsmul, h1, smul_zero]
    rw [h0 a, h0 b]
  · obtain ⟨n, rfl⟩ := hf a
    exact ⟨n, hφ n⟩

/-- *$`\pi_4(S^3) \cong \mathbb{Z}/2`.*

Proof: the suspension $`E \colon \pi_3(S^2) \to \pi_4(S^3)` is onto (the edge of the
Freudenthal theorem, `Freudenthal.surjective_sphereSuspensionHom`) and
$`\pi_3(S^2) \cong \mathbb{Z}` (`spherePi_two_three`), so $`\pi_4(S^3)` is a quotient of
$`\mathbb{Z}`. It is not zero (`not_subsingleton_pi_four`), and each of its elements has order two
(`mul_self_eq_one_pi_four`). Such a group is $`\mathbb{Z}/2` (`nonempty_addEquiv_zmod_two`). -/
theorem spherePi_three_four : Nonempty (Additive (SpherePi 3 4) ≃+ ZMod 2) := by
  have : Nontrivial (Additive (SpherePi 3 4)) := not_subsingleton_iff_nontrivial.1 fun h ↦
    not_subsingleton_pi_four (Additive.ofMul.subsingleton_congr.2 h)
  obtain ⟨e⟩ := spherePi_two_three
  exact nonempty_addEquiv_zmod_two
    ((sphereSuspensionHom 2 2).toAdditive.comp e.symm.toAddMonoidHom)
    ((surjective_sphereSuspensionHom (n := 2) (k := 2) (by omega)).comp e.symm.surjective)
    mul_self_eq_one_pi_four

/-- *$`\pi_{n+1}(S^n) \cong \mathbb{Z}/2` for $`n \geq 3`*, written with $`n = m + 3`.

Proof: by induction on $`m`. The case $`m = 0` is `spherePi_three_four`. The suspension
$`\pi_{m+4}(S^{m+3}) \to \pi_{m+5}(S^{m+4})` is bijective by Freudenthal's theorem
(`Freudenthal.bijective_sphereSuspensionHom`), because $`m + 4 < 2(m + 3) - 1`. -/
theorem spherePi_succ : ∀ m : ℕ, Nonempty (Additive (SpherePi (m + 3) (m + 4)) ≃+ ZMod 2)
  | 0 => spherePi_three_four
  | m + 1 => by
    obtain ⟨e⟩ := spherePi_succ m
    exact ⟨(MulEquiv.ofBijective (sphereSuspensionHom (m + 3) (m + 3))
      (bijective_sphereSuspensionHom (by omega) (by omega))).toAdditive.symm.trans e⟩

/-- $`\pi_i(S^n) \cong \mathbb{Z}/2` for $`n \geq 3` and $`i = n + 1`: `spherePi_succ` with the two
indices free, in the form the statements of the atlas have. -/
theorem spherePi_succ' {n i : ℕ} [NeZero i] (hn : 3 ≤ n) (hi : i = n + 1) :
    Nonempty (Additive (SpherePi n i) ≃+ ZMod 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain rfl : i = m + 4 := by omega
  exact spherePi_succ m

/-- $`\pi_4(S^2) \cong \mathbb{Z}/2`: the Hopf map gives $`\pi_4(S^2) \cong \pi_4(S^3)`
(`spherePi_two_addEquiv_three`), and $`\pi_4(S^3) \cong \mathbb{Z}/2` (`spherePi_three_four`). -/
theorem spherePi_two_four : Nonempty (Additive (SpherePi 2 4) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := spherePi_two_addEquiv_three (i := 4) (by omega)
  obtain ⟨e'⟩ := spherePi_three_four
  exact ⟨e.trans e'⟩

/-- *The first stable stem is $`\mathbb{Z}/2`*: $`\pi_4(S^3)` is in the stable range, so it maps
isomorphically to $`\pi^s_1` (`bijective_stableStemι`), and $`\pi_4(S^3) \cong \mathbb{Z}/2`
(`spherePi_succ`). -/
theorem stableStem_one : Nonempty (StableStem 1 ≃+ ZMod 2) := by
  obtain ⟨e⟩ := spherePi_succ 0
  let φ : Additive (SpherePi 3 4) ≃+ StableStem (1 : ℕ) :=
    AddEquiv.ofBijective (stableStemι 1 1) (bijective_stableStemι le_rfl)
  exact ⟨φ.symm.trans e⟩

end AtlasOfSpheres.FirstStem
