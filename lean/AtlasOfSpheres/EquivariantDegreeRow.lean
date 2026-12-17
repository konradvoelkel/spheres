import AtlasOfSpheres.EquivariantSignRow
import AtlasOfSpheres.RepCubeSign

/-!
# An element of `π^{C₂}_{p,q}(S^{p,q})` whose underlying class has infinite order

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The class of the identity of `S^{p,q}` is an element of `C2Pi p q p q`. Its underlying class is the
class of a map `I^p → S^p` that collapses exactly the boundary and is injective off it, that is
of a homeomorphism of the cube modulo its boundary with the sphere, so it is a generator
of `π_p(S^p)` up to a self-homeomorphism: it has infinite order (`TauCeti.orderOf_sphereGenLoopClass`).
-/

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

lemma continuous_idCube : Continuous (idCube p q) :=
  (cubeSmashMap (p - q) q).continuous.comp
    ((continuous_pi fun i ↦ (continuous_apply (Sum.inl i))).prodMk
      ((repCube q).continuous.comp (continuous_pi fun j ↦ continuous_apply (Sum.inr j))))

/-- The map on the cube `I^p` read in the sphere `Sᵖ`. -/
def idSphereCube (t : Fin p → I) : Sphere p :=
  c2UnderlyingHomeomorph p q hq (idCube p q fun k ↦ t (c2UnderlyingIndex p q hq k))

lemma continuous_idSphereCube : Continuous (idSphereCube p q hq) :=
  (c2UnderlyingHomeomorph p q hq).continuous.comp ((continuous_idCube p q).comp
    (continuous_pi fun k ↦ continuous_apply _))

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

lemma idSphereCube_eq_pt_iff (t : Fin p → I) :
    idSphereCube p q hq t = Sphere.pt p ↔ t ∈ Cube.boundary (Fin p) := by
  rw [mem_boundary_iff_idx p q hq, ← c2UnderlyingHomeomorph_pt p q hq,
    idSphereCube, (c2UnderlyingHomeomorph p q hq).injective.eq_iff, idCube,
    (isSmashMap_cubeSmashMap (p - q) q).eq_basepoint_iff, repCube_eq_pt_iff]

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
  unfold c2UnderlyingHom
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
    Subtype.ext (ContinuousMap.ext fun t ↦ hΛ t)
  rw [hloop]
  have h1 : (⟦GenLoop.map ⟨ψ, ψ.continuous⟩ hψ (TauCeti.sphereGenLoop p)⟧ : SpherePi p p) =
      HomotopyGroup.homeomorphMulEquivOfEq ψ hψ (TauCeti.sphereGenLoopClass p) :=
    (HomotopyGroup.map_mk _ hψ _).symm
  rw [h1, MulEquiv.orderOf_eq]
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := NeZero.ne p; omega⟩
  subst hn
  exact TauCeti.orderOf_sphereGenLoopClass n

end Identity

end AtlasOfSpheres

end
