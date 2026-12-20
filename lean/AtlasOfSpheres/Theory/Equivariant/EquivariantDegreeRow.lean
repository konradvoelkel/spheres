module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantSignRow
public import AtlasOfSpheres.Theory.Equivariant.RepCubeSign

/-!
# An element of `π^{C₂}_{p,q}(S^{p,q})` whose underlying class has infinite order

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The class of the identity of `S^{p,q}` is an element of `C2Pi p q p q`. Its underlying class is the
class of a map `I^p → S^p` that collapses exactly the boundary and is injective off it, that is
of a homeomorphism of the cube modulo its boundary with the sphere, so it is a generator
of `π_p(S^p)` up to a self-homeomorphism: it has infinite order (`TauCeti.orderOf_sphereGenLoopClass`).
-/

@[expose] public section

open TauCeti Topology MulAction
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

section RelativeHomeomorphism

variable {n : ℕ}

/-- **A relative homeomorphism `(Iⁿ, ∂Iⁿ) → (Sⁿ, *)` is TauCeti's collapse up to a
self-homeomorphism of the sphere.** -/
theorem exists_homeomorph_of_relHomeo [NeZero n] (Λ : C(I^(Fin n), Sphere n))
    (h0 : ∀ t, Λ t = Sphere.pt n ↔ t ∈ Cube.boundary (Fin n))
    (hinj : ∀ t t', Λ t = Λ t' → Λ t ≠ Sphere.pt n → t = t')
    (hsurj : Function.Surjective Λ) :
    ∃ ψ : Sphere n ≃ₜ Sphere n, ψ (Sphere.pt n) = Sphere.pt n ∧
      ∀ t, Λ t = ψ (TauCeti.cubeToSphere n t) := by
  have hq := TauCeti.isQuotientMap_cubeToSphere n
  have hfac : Function.FactorsThrough Λ (TauCeti.cubeToSphere n) := fun t t' h ↦ by
    rcases TauCeti.cubeToSphere_eq_cubeToSphere_iff.1 h with rfl | ⟨ht, ht'⟩
    · rfl
    · rw [(h0 t).2 ht, (h0 t').2 ht']
  let ψ₀ : C(Sphere n, Sphere n) := hq.lift Λ hfac
  have hψ₀ : ∀ t, ψ₀ (TauCeti.cubeToSphere n t) = Λ t := fun t ↦
    DFunLike.congr_fun (hq.lift_comp Λ hfac) t
  have hb : Function.Bijective ψ₀ := by
    refine ⟨fun a b hab ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := hq.surjective a
      obtain ⟨t', rfl⟩ := hq.surjective b
      rw [hψ₀, hψ₀] at hab
      by_cases hpt : Λ t = Sphere.pt n
      · rw [(h0 t).1 hpt |> fun ht ↦ TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 ht]
        have := (h0 t').1 (hab ▸ hpt)
        rw [TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 this]
      · rw [hinj t t' hab hpt]
    · obtain ⟨t, rfl⟩ := hsurj z
      exact ⟨TauCeti.cubeToSphere n t, hψ₀ t⟩
  refine ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ₀ hb) ψ₀.continuous),
    ?_, fun t ↦ (hψ₀ t).symm⟩
  have h1 : (fun _ : Fin n ↦ (0 : I)) ∈ Cube.boundary (Fin n) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Or.inl rfl⟩
  have h2 := hψ₀ (fun _ ↦ 0)
  rw [TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 h1] at h2
  exact h2.trans ((h0 _).2 h1)

end RelativeHomeomorphism

section Identity

variable (p q : ℕ) (hq : q ≤ p)

/-- The identity of `S^{p,q}` as a map on the cube `I^{(p-q)+q}`: `(t, s) ↦ t ∧ κ s`. -/
def idCube (t : Fin (p - q) ⊕ Fin q → I) : RepSphere (p - q) q :=
  cubeSmashMap (p - q) q (fun i ↦ t (Sum.inl i), repCube q fun j ↦ t (Sum.inr j))

/-- The cube map `idCube` is continuous. -/
lemma continuous_idCube : Continuous (idCube p q) :=
  (cubeSmashMap (p - q) q).continuous.comp
    ((continuous_pi fun i ↦ (continuous_apply (Sum.inl i))).prodMk
      ((repCube q).continuous.comp (continuous_pi fun j ↦ continuous_apply (Sum.inr j))))

/-- The map on the cube `I^p` read in the sphere `Sᵖ`. -/
def idSphereCube (t : Fin p → I) : Sphere p :=
  c2UnderlyingHomeomorph p q hq (idCube p q fun k ↦ t (c2UnderlyingIndex p q hq k))

/-- The map `idSphereCube : I^p → Sᵖ` is continuous. -/
lemma continuous_idSphereCube : Continuous (idSphereCube p q hq) :=
  (c2UnderlyingHomeomorph p q hq).continuous.comp ((continuous_idCube p q).comp
    (continuous_pi fun k ↦ continuous_apply _))

/-- A point of the cube `I^p` lies on the boundary exactly when its first `p - q` or its last `q`
coordinates (under the reindexing `c2UnderlyingIndex`) lie on the boundary of the smaller cube. -/
lemma mem_boundary_iff_idx (t : Fin p → I) :
    t ∈ Cube.boundary (Fin p) ↔
      (fun i : Fin (p - q) ↦ t (c2UnderlyingIndex p q hq (Sum.inl i))) ∈ Cube.boundary (Fin (p - q)) ∨
      (fun j : Fin q ↦ t (c2UnderlyingIndex p q hq (Sum.inr j))) ∈ Cube.boundary (Fin q) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, rfl⟩ := (c2UnderlyingIndex p q hq).surjective k
    rcases i with i | j
    · exact Or.inl ⟨i, hk⟩
    · exact Or.inr ⟨j, hk⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨_, hi⟩
    · exact ⟨_, hj⟩

/-- `idSphereCube` sends a point of the cube to the base point of `Sᵖ` exactly when the point lies
on the boundary of the cube. -/
lemma idSphereCube_eq_pt_iff (t : Fin p → I) :
    idSphereCube p q hq t = Sphere.pt p ↔ t ∈ Cube.boundary (Fin p) := by
  rw [mem_boundary_iff_idx p q hq, ← c2UnderlyingHomeomorph_pt p q hq,
    idSphereCube, (c2UnderlyingHomeomorph p q hq).injective.eq_iff, idCube,
    (isSmashMap_cubeSmashMap (p - q) q).eq_basepoint_iff, repCube_eq_pt_iff]

/-- `idSphereCube` is injective away from the preimage of the base point. -/
lemma idSphereCube_injOn (t t' : Fin p → I) (h : idSphereCube p q hq t = idSphereCube p q hq t')
    (hne : idSphereCube p q hq t ≠ Sphere.pt p) : t = t' := by
  have hΨ := isSmashMap_cubeSmashMap (p - q) q
  have h1 : idCube p q (fun k ↦ t (c2UnderlyingIndex p q hq k)) =
      idCube p q (fun k ↦ t' (c2UnderlyingIndex p q hq k)) :=
    (c2UnderlyingHomeomorph p q hq).injective h
  have h2 : idCube p q (fun k ↦ t (c2UnderlyingIndex p q hq k)) ≠ RepSphere.pt (p - q) q :=
    fun h' ↦ hne (by unfold idSphereCube; rw [h', c2UnderlyingHomeomorph_pt])
  obtain ⟨hN, hy⟩ := Prod.mk.inj (hΨ.injOn _ _ h1 h2)
  have hM : (fun j : Fin q ↦ t (c2UnderlyingIndex p q hq (Sum.inr j))) =
      fun j ↦ t' (c2UnderlyingIndex p q hq (Sum.inr j)) := by
    rcases (repCube_eq_iff q _ _).1 hy with h' | ⟨hb, _⟩
    · exact h'
    · exfalso
      apply h2
      unfold idCube
      exact (hΨ.eq_basepoint_iff _ _).2 (Or.inr ((repCube_eq_pt_iff q _).2 hb))
  funext k
  obtain ⟨i, rfl⟩ := (c2UnderlyingIndex p q hq).surjective k
  rcases i with i | j
  · exact congrFun hN i
  · exact congrFun hM j

/-- `idSphereCube : I^p → Sᵖ` is surjective when `p - q ≠ 0`. -/
lemma idSphereCube_surjective [NeZero (p - q)] : Function.Surjective (idSphereCube p q hq) := by
  intro z
  have hΨ := isSmashMap_cubeSmashMap (p - q) q
  obtain ⟨⟨tN, y⟩, hw⟩ := hΨ.surjective ((c2UnderlyingHomeomorph p q hq).symm z)
  by_cases hz : (c2UnderlyingHomeomorph p q hq).symm z = RepSphere.pt (p - q) q
  · have hp : 0 < p := by have := NeZero.ne (p - q); omega
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [(idSphereCube_eq_pt_iff p q hq _).2 ⟨⟨0, hp⟩, Or.inl rfl⟩]
    rw [← c2UnderlyingHomeomorph_pt p q hq, ← hz, Homeomorph.apply_symm_apply]
  · have hy : y ≠ RepSphere.pt 0 q := fun h ↦ hz (by
      rw [← hw]; exact (hΨ.eq_basepoint_iff _ _).2 (Or.inr h))
    obtain ⟨tM, rfl⟩ := exists_repCube_eq q y hy
    refine ⟨fun k ↦ Sum.elim tN tM ((c2UnderlyingIndex p q hq).symm k), ?_⟩
    unfold idSphereCube idCube
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    change (c2UnderlyingHomeomorph p q hq) (cubeSmashMap (p - q) q (tN, repCube q tM)) = z
    rw [show cubeSmashMap (p - q) q (tN, repCube q tM) = _ from hw,
      Homeomorph.apply_symm_apply]

/-- The identity of `S^{p,q}` as a generalized loop of based equivariant maps. -/
def idLoop : EquivLoop C₂ (RepSphere 0 q) (RepSphere (p - q) q) (RepSphere.pt 0 q)
    (RepSphere.pt (p - q) q) (Fin (p - q)) RepSphere.pt_mem_fixedPoints :=
  (isSmashMap_cubeSmashMap (p - q) q).loopEquiv.symm
    ⟨ContinuousMap.id _, rfl, fun _ _ ↦ rfl⟩

/-- The map underlying the loop `idLoop` is the identity of `S^{p,q}`. -/
lemma loopEquiv_idLoop (x : RepSphere (p - q) q) :
    ((isSmashMap_cubeSmashMap (p - q) q).loopEquiv (idLoop p q)).1 x = x := by
  unfold idLoop
  rw [Equiv.apply_symm_apply]
  rfl

variable [NeZero (p - q)] [NeZero p]

/-- **The underlying class of the identity is the class of `idSphereCube`.** -/
theorem c2UnderlyingHom_idLoop :
    c2UnderlyingHom p q p q hq hq (⟦idLoop p q⟧ : C2Pi p q p q) =
      (⟦⟨⟨idSphereCube p q hq, continuous_idSphereCube p q hq⟩,
        fun t ht ↦ (idSphereCube_eq_pt_iff p q hq t).2 ht⟩⟧ : SpherePi p p) := by
  rw [coe_c2UnderlyingHom]
  change HomotopyGroup.homeomorphEquivOfEq _ _ (HomotopyGroup.congrEquiv _
    ⟦underlyingLoop (repCube q) (repCube_boundary q) (idLoop p q)⟧) = _
  erw [HomotopyGroup.congrEquiv_mk, HomotopyGroup.homeomorphEquivOfEq_apply, HomotopyGroup.map_mk]
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
  erw [GenLoop.map_apply, GenLoop.congr_apply]
  rw [underlyingLoop_apply]
  erw [(isSmashMap_cubeSmashMap (p - q) q).ofMap_apply]
  rfl

/-- **The underlying class of the identity of `S^{p,q}` has infinite order in `π_p(S^p)`.** -/
theorem c2UnderlyingHom_idLoop_orderOf :
    orderOf (c2UnderlyingHom p q p q hq hq (⟦idLoop p q⟧ : C2Pi p q p q)) = 0 := by
  rw [c2UnderlyingHom_idLoop]
  haveI : NeZero p := inferInstance
  obtain ⟨ψ, hψ, hΛ⟩ := exists_homeomorph_of_relHomeo (n := p)
    ⟨idSphereCube p q hq, continuous_idSphereCube p q hq⟩
    (idSphereCube_eq_pt_iff p q hq) (idSphereCube_injOn p q hq)
    (idSphereCube_surjective p q hq)
  have hloop : (⟨⟨idSphereCube p q hq, continuous_idSphereCube p q hq⟩,
        fun t ht ↦ (idSphereCube_eq_pt_iff p q hq t).2 ht⟩ : GenLoop (Fin p) (Sphere p) (Sphere.pt p)) =
      GenLoop.map ⟨ψ, ψ.continuous⟩ hψ (TauCeti.sphereGenLoop p) :=
    Subtype.ext (ContinuousMap.ext fun t ↦ by
      erw [GenLoop.map_apply, TauCeti.sphereGenLoop_apply]; exact hΛ t)
  rw [hloop]
  have h1 : (⟦GenLoop.map ⟨ψ, ψ.continuous⟩ hψ (TauCeti.sphereGenLoop p)⟧ : SpherePi p p) =
      HomotopyGroup.homeomorphMulEquivOfEq ψ hψ (TauCeti.sphereGenLoopClass p) := by
    rw [HomotopyGroup.homeomorphMulEquivOfEq_apply, TauCeti.sphereGenLoopClass_def,
      HomotopyGroup.map_mk]
  rw [h1, MulEquiv.orderOf_eq]
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := NeZero.ne p; omega⟩
  subst hn
  exact TauCeti.orderOf_sphereGenLoopClass n

end Identity

section Reflection

variable (p q : ℕ) (hq : q ≤ p)

/-- The reflection of `S^{p,q}` in the first sign coordinate (for `q ≥ 1`), through `Sᵖ`. -/
noncomputable def rhoMap (x : RepSphere (p - q) q) : RepSphere (p - q) q :=
  (c2UnderlyingHomeomorph p q hq).symm
    ((flipFirst p).toLinearIsometry.unitSphereMap (c2UnderlyingHomeomorph p q hq x))

/-- The reflection `rhoMap` of `S^{p,q}` is continuous. -/
lemma continuous_rhoMap : Continuous (rhoMap p q hq) :=
  (c2UnderlyingHomeomorph p q hq).symm.continuous.comp
    ((flipFirst p).toLinearIsometry.continuous_unitSphereMap.comp
      (c2UnderlyingHomeomorph p q hq).continuous)

/-- Under the identification with `Sᵖ`, `rhoMap` is the reflection in the first coordinate. -/
lemma c2UH_rhoMap (x : RepSphere (p - q) q) :
    c2UnderlyingHomeomorph p q hq (rhoMap p q hq x) =
      (flipFirst p).toLinearIsometry.unitSphereMap (c2UnderlyingHomeomorph p q hq x) :=
  Homeomorph.apply_symm_apply _ _

/-- The coordinates of the underlying sphere: the first `q` are the sign coordinates. -/
lemma c2UH_smul_coord (x : RepSphere (p - q) q) (k : Fin (p + 1)) :
    (c2UnderlyingHomeomorph p q hq ((-1 : C₂) • x) : EuclideanSpace ℝ (Fin (p + 1))) k =
      if k.val < q then -(c2UnderlyingHomeomorph p q hq x : EuclideanSpace ℝ (Fin (p + 1))) k
      else (c2UnderlyingHomeomorph p q hq x : EuclideanSpace ℝ (Fin (p + 1))) k := by
  change (sphereCongr (Nat.add_sub_of_le hq) (RepSphere.underlyingHomeomorph (p - q) q
    ((-1 : C₂) • x)) : EuclideanSpace ℝ (Fin (p + 1))) k = if k.val < q then
      -(sphereCongr (Nat.add_sub_of_le hq) (RepSphere.underlyingHomeomorph (p - q) q x) :
        EuclideanSpace ℝ (Fin (p + 1))) k else (sphereCongr (Nat.add_sub_of_le hq)
          (RepSphere.underlyingHomeomorph (p - q) q x) : EuclideanSpace ℝ (Fin (p + 1))) k
  simp only [sphereCongr_apply_coord, underlyingHomeomorph_apply_coord]
  have hs : (RepSphere.toSphere ((-1 : C₂) • x) : RepSpace (p - q) q) =
      signRep (p - q) q (-1) (RepSphere.toSphere x) := RepSphere.toSphere_smul _ _
  rw [hs]
  have hneg : signRep (p - q) q (-1) = signInvolution (p - q) q := by simp [signRep]
  rw [hneg]
  by_cases hk : k.val < q
  · have : (finSumFinEquiv.symm (Fin.cast (by omega) k) : Fin q ⊕ Fin (p - q + 1)) =
        Sum.inl ⟨k.val, hk⟩ := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)
    rw [ite_eq_left hk, this, signInvolution_inl]
  · have : (finSumFinEquiv.symm (Fin.cast (by omega) k) : Fin q ⊕ Fin (p - q + 1)) =
        Sum.inr ⟨k.val - q, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp; omega)
    rw [ite_eq_right hk, this, signInvolution_inr]

variable (hq1 : 1 ≤ q)
include hq1

/-- The reflection `rhoMap` commutes with the action of `C₂` (for `q ≥ 1`). -/
lemma rhoMap_smul (x : RepSphere (p - q) q) :
    rhoMap p q hq ((-1 : C₂) • x) = (-1 : C₂) • rhoMap p q hq x := by
  apply (c2UnderlyingHomeomorph p q hq).injective
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  rw [c2UH_rhoMap]
  rw [LinearIsometry.coe_unitSphereMap_apply]
  change (flipFirst p) (c2UnderlyingHomeomorph p q hq ((-1 : C₂) • x) :
      EuclideanSpace ℝ (Fin (p + 1))) k = _
  rw [c2UH_smul_coord, flipFirst_apply, c2UH_smul_coord, c2UH_rhoMap]
  have hflip : ∀ y : Sphere p, ((flipFirst p).toLinearIsometry.unitSphereMap y :
      EuclideanSpace ℝ (Fin (p + 1))) k = flipFirst p (y : EuclideanSpace ℝ (Fin (p + 1))) k :=
    fun y ↦ by rw [LinearIsometry.coe_unitSphereMap_apply]; rfl
  simp only [hflip, flipFirst_apply]
  by_cases h0 : k = 0
  · subst h0
    have : 0 < q := hq1
    simp [this]
  · simp only [h0, ite_false]
    rw [c2UH_smul_coord]

/-- The reflection `rhoMap` fixes every `C₂`-fixed point of `S^{p,q}`. -/
lemma rhoMap_of_fixed (x : RepSphere (p - q) q) (hx : (-1 : C₂) • x = x) : rhoMap p q hq x = x := by
  apply (c2UnderlyingHomeomorph p q hq).injective
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  rw [c2UH_rhoMap]
  rw [LinearIsometry.coe_unitSphereMap_apply]
  change (flipFirst p) (c2UnderlyingHomeomorph p q hq x : EuclideanSpace ℝ (Fin (p + 1))) k = _
  rw [flipFirst_apply]
  by_cases h0 : k = 0
  · subst h0
    have h := c2UH_smul_coord p q hq x 0
    rw [hx] at h
    have : (0 : Fin (p + 1)).val < q := hq1
    rw [ite_eq_left this] at h
    simp only [ite_true]
    linarith
  · rw [ite_eq_right h0]

/-- Postcomposition with `ρ` on the based equivariant maps `S^{bσ} → S^{p,q}`. -/
noncomputable def rhoMaps (b : ℕ) : C(SignMaps (RepSphere (p - q) q) (RepSphere.pt (p - q) q) b,
    SignMaps (RepSphere (p - q) q) (RepSphere.pt (p - q) q) b) where
  toFun f := ⟨(⟨rhoMap p q hq, continuous_rhoMap p q hq⟩ : C(RepSphere (p - q) q,
      RepSphere (p - q) q)).comp f.1, by
    change rhoMap p q hq (f.1 (RepSphere.pt 0 b)) = RepSphere.pt (p - q) q
    rw [f.2.1]
    exact rhoMap_of_fixed p q hq hq1 _ (RepSphere.pt_mem_fixedPoints (-1)), fun u y ↦ by
    change rhoMap p q hq (f.1 (u • y)) = u • rhoMap p q hq (f.1 y)
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [f.2.2, rhoMap_smul p q hq hq1]⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp ⟨rhoMap p q hq, continuous_rhoMap p q hq⟩).comp
      continuous_subtypeVal).subtype_mk _

/-- Postcomposition with `ρ` sends the constant map to the constant map. -/
lemma rhoMaps_const (b : ℕ) :
    rhoMaps p q hq hq1 b (BasedEquivariantMaps.const RepSphere.pt_mem_fixedPoints) =
      BasedEquivariantMaps.const RepSphere.pt_mem_fixedPoints :=
  Subtype.ext (ContinuousMap.ext fun _ ↦
    rhoMap_of_fixed p q hq hq1 _ (RepSphere.pt_mem_fixedPoints (-1)))

variable [NeZero (p - q)]

/-- The reflection acts on `π^{C₂}_{p,q}(S^{p,q})`. -/
noncomputable def rhoHom : C2Pi p q p q →* C2Pi p q p q :=
  HomotopyGroup.mapHom (rhoMaps p q hq hq1 q) (rhoMaps_const p q hq hq1 q)

/-- The reflection does not change the fixed-point class. -/
theorem c2FixedPointsHom_rhoHom (a : C2Pi p q p q) :
    c2FixedPointsHom p q p q (rhoHom p q hq hq1 a) = c2FixedPointsHom p q p q a := by
  unfold c2FixedPointsHom rhoHom
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, HomotopyGroup.coe_mapHom]
  congr 1
  refine (HomotopyGroup.map_comp_apply _ _ _ _ a).trans (HomotopyGroup.map_congr ?_ _ _ a)
  refine ContinuousMap.ext fun f ↦ Subtype.ext ?_
  have h := f.2.2 (-1) (RepSphere.southPole 0 q)
  rw [RepSphere.southPole_mem_fixedPoints (-1)] at h
  exact rhoMap_of_fixed p q hq hq1 _ h.symm

omit hq1 in
/-- The reflection of `Sᵖ` in the first coordinate fixes the base point (for `p ≥ 1`). -/
lemma flipFirst_pt (p : ℕ) (hp : 1 ≤ p) :
    (flipFirst p).toLinearIsometry.unitSphereMap (Sphere.pt p) = Sphere.pt p := by
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  rw [LinearIsometry.coe_unitSphereMap_apply]
  change flipFirst p (Sphere.pt p : EuclideanSpace ℝ (Fin (p + 1))) k = _
  rw [flipFirst_apply]
  split_ifs with hk
  · subst hk
    have : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [Sphere.pt, TauCeti.coe_sphereNorthPole, this]
  · rfl

/-- The reflection acts on the underlying class by the reflection of `Sᵖ`. -/
theorem c2UnderlyingHom_rhoHom [NeZero p] (a : C2Pi p q p q) :
    c2UnderlyingHom p q p q hq hq (rhoHom p q hq hq1 a) =
      HomotopyGroup.map (⟨(flipFirst p).toLinearIsometry.unitSphereMap,
        (flipFirst p).toLinearIsometry.continuous_unitSphereMap⟩ : C(Sphere p, Sphere p))
        (flipFirst_pt p (by omega)) (c2UnderlyingHom p q p q hq hq a) := by
  induction a using Quotient.inductionOn with
  | h γ =>
  unfold c2UnderlyingHom rhoHom
  simp only [MonoidHom.coe_comp, Function.comp_def, MulEquiv.coe_toMonoidHom,
    HomotopyGroup.coe_mapHom, coe_underlyingHom, HomotopyGroup.map_mk, underlying_mk,
    HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.congrEquiv_mk,
    HomotopyGroup.homeomorphMulEquivOfEq_apply]
  erw [HomotopyGroup.homeomorphMulEquivOfEq_apply, HomotopyGroup.homeomorphMulEquivOfEq_apply,
    HomotopyGroup.map_mk, HomotopyGroup.map_mk]
  congr 1
  refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  erw [GenLoop.map_apply, GenLoop.map_apply, GenLoop.map_apply, GenLoop.congr_apply,
    GenLoop.congr_apply, underlyingLoop_apply, underlyingLoop_apply]
  erw [GenLoop.map_apply]
  exact c2UH_rhoMap p q hq _

end Reflection

section Assembly

/-- `π_k(S^k) ≅ ℤ` for `k ≥ 2`. -/
theorem spherePi_self' (k : ℕ) [NeZero k] (hk : 2 ≤ k) : Nonempty (Additive (SpherePi k k) ≃+ ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact spherePi_self m

/-- The reflection of `Sᵖ` in the first coordinate acts on `π_p(S^p)` (`p ≥ 2`) by inversion. -/
theorem spherePi_flip_inv (p : ℕ) [NeZero p] (hp : 2 ≤ p) (a : SpherePi p p) :
    HomotopyGroup.map (⟨(flipFirst p).toLinearIsometry.unitSphereMap,
      (flipFirst p).toLinearIsometry.continuous_unitSphereMap⟩ : C(Sphere p, Sphere p))
      (flipFirst_pt p (by omega)) a = a⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  exact spherePi_map_unitSphereMap_eq_inv n (flipFirst (n + 2)).toLinearIsometry
    (det_flipFirst (n + 2)) (flipFirst_pt _ (by omega)) a

/-- **Exactness of the fixed-point map**, `π^{C₂}_{p,b+1}(S^{p,b+1})`. -/
theorem c2FixedPointsHom_eq_one_iff_gen (P b : ℕ) (hPb : b + 1 + 1 ≤ P) [NeZero (P - (b + 1))]
    (a : C2Pi P (b + 1) P (b + 1)) :
    c2FixedPointsHom P (b + 1) P (b + 1) a = 1 ↔
      a ∈ Set.range (signFiberMap (RepSphere.pt_mem_fixedPoints (m := P - (b + 1)) (n := b + 1)) b
        (N := Fin (P - (b + 1)))) := by
  have hx₀ := RepSphere.pt_mem_fixedPoints (m := P - (b + 1)) (n := b + 1)
  rw [← evalSouth_succ_eq_one_iff (n := P - (b + 1)) (b := b) hx₀ (Or.inr fun j hj x ↦
    subsingleton_pi_repSphere (by omega) x) a]
  unfold c2FixedPointsHom
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]
  rfl

/-- **`π^{C₂}_{p,q}(S^{p,q}) ≅ ℤ × ℤ`** for `q ≥ 2` and `p - q ≥ 2`. -/
theorem c2_degree_main (P b : ℕ) (hb : 1 ≤ b) (hPb : b + 1 + 2 ≤ P) :
    haveI : NeZero (P - (b + 1)) := ⟨by omega⟩
    Nonempty (Additive (C2Pi P (b + 1) P (b + 1)) ≃+ ℤ × ℤ) := by
  haveI : NeZero (P - (b + 1)) := ⟨by omega⟩
  haveI : NeZero P := ⟨by omega⟩
  haveI : Nontrivial (Fin (P - (b + 1))) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hx₀ := RepSphere.pt_mem_fixedPoints (m := P - (b + 1)) (n := b + 1)
  obtain ⟨eP⟩ := spherePi_self' P (by omega)
  obtain ⟨eB⟩ := spherePi_self' (P - (b + 1)) (by omega)
  let i := signFiberMapHom (N := Fin (P - (b + 1))) hx₀ b
  let φ := c2FixedPointsHom P (b + 1) P (b + 1)
  have hq : b + 1 ≤ P := by omega
  have hker : ∀ g, φ g = 1 ↔ g ∈ i.range := fun g ↦
    c2FixedPointsHom_eq_one_iff_gen P b (by omega) g
  have hφ : Function.Surjective φ := fun y ↦
    c2FixedPoints_surjective (p := P) (q := b + 1) (a := P) (b := b + 1) hq hq (Or.inr le_rfl) y
  let e1 := (HomotopyGroup.loopSpaceMulEquiv (M := Fin (P - (b + 1))) (N := Fin (b + 1))
    (X := RepSphere (P - (b + 1)) (b + 1)) (x := RepSphere.pt (P - (b + 1)) (b + 1)))
  let e2 := (HomotopyGroup.congrMulEquiv (X := RepSphere (P - (b + 1)) (b + 1))
    (x := RepSphere.pt (P - (b + 1)) (b + 1)) (c2UnderlyingIndex P (b + 1) hq))
  let e3 := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin P) (c2UnderlyingHomeomorph P (b + 1) hq)
    (c2UnderlyingHomeomorph_pt P (b + 1) hq)
  let eG : HomotopyGroup (Fin (P - (b + 1))) (Ω^ (Fin (b + 1)) (RepSphere (P - (b + 1)) (b + 1))
      (RepSphere.pt (P - (b + 1)) (b + 1))) GenLoop.const ≃* SpherePi P P := e1.trans (e2.trans e3)
  -- the element of infinite order in the image of `i`
  have hi : Function.Injective i := by
    let e : C2Pi P (b + 1) P (b + 1) := ⟦idLoop P (b + 1)⟧
    have hq1 : 1 ≤ b + 1 := by omega
    let x := e * (rhoHom P (b + 1) hq hq1 e)⁻¹
    have hx : φ x = 1 := by
      change c2FixedPointsHom P (b + 1) P (b + 1) (e * (rhoHom P (b + 1) hq hq1 e)⁻¹) = 1
      rw [map_mul, map_inv, c2FixedPointsHom_rhoHom, mul_inv_cancel]
    have hxi : x ∈ i.range := (hker x).1 hx
    have hux : c2UnderlyingHom P (b + 1) P (b + 1) hq hq x =
        c2UnderlyingHom P (b + 1) P (b + 1) hq hq e ^ 2 := by
      change c2UnderlyingHom P (b + 1) P (b + 1) hq hq (e * (rhoHom P (b + 1) hq hq1 e)⁻¹) = _
      rw [map_mul, map_inv, c2UnderlyingHom_rhoHom P (b + 1) hq hq1,
        spherePi_flip_inv P (by omega)]
      simp only [inv_inv, sq]
    have hord : orderOf (c2UnderlyingHom P (b + 1) P (b + 1) hq hq x) = 0 := by
      rw [hux, orderOf_pow' _ (by norm_num), c2UnderlyingHom_idLoop_orderOf]
      simp
    have hinf : ¬ IsOfFinAddOrder (Additive.ofMul x) := by
      rw [isOfFinAddOrder_ofMul_iff]
      intro h
      have := (MonoidHom.isOfFinOrder (c2UnderlyingHom P (b + 1) P (b + 1) hq hq) h)
      exact (orderOf_eq_zero_iff.1 hord) this
    have hinj := injective_of_infinite_order (eG.toAdditive.trans eP) (MonoidHom.toAdditive i)
      (Additive.ofMul x) (by obtain ⟨a, ha⟩ := hxi; exact ⟨Additive.ofMul a, ha⟩) hinf
    intro a a' h
    exact Additive.ofMul.injective (hinj (congrArg Additive.ofMul h))
  exact nonempty_addEquiv_prod_int (eG.toAdditive.trans eP) eB (MonoidHom.toAdditive i)
    (MonoidHom.toAdditive φ) hi hφ (fun g ↦ hker g)

end Assembly

end AtlasOfSpheres

end
