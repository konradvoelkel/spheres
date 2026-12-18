import AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues
import AtlasOfSpheres.Theory.Classical.Freudenthal
import AtlasOfSpheres.Theory.Classical.HopfBundle
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.Homotopy.SerreFibration.CWComplex

/-!
# The suspension on `S³` and `S⁷` is split injective

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `p : E → Sⁿ⁺¹` be a Serre fibration with fibre `Sⁿ`, `n ≥ 2`, and `πₙ(E) = 0`. The suspension
map `Sⁿ × I → Sⁿ⁺¹` lifts to `E`, constantly at the base point, and the end of the lift is a map
`φ : Sⁿ → F` to the fibre. The boundary map `∂ : πₖ₊₁(Sⁿ⁺¹) → πₖ(F)` after the suspension
`E : πₖ(Sⁿ) → πₖ₊₁(Sⁿ⁺¹)` is `φ_*`. It is onto for `k = n`, so `φ` is a weak homotopy equivalence,
and `∂ ∘ E` is bijective for all `k`. Hence the suspension is injective and the long exact sequence
splits.

* `bijective_of_surjective`: a self-map of `Sⁿ` which is onto on `πₙ` is bijective on every `πₖ`;
* `fibrationBoundary_suspension`: `∂ ∘ E = φ_*`;
* `bijective_boundary_comp_suspension`, `injective_suspension`, `bijective_coprod`: the splitting
  `πₖ₊₂(Sⁿ⁺¹) ≅ πₖ₊₁(Sⁿ) × πₖ₊₂(E)`;
* `nonempty_splitting_four'`, `nonempty_splitting_eight'`: for the Hopf fibrations of the
  quaternions and the octonions (`HopfBundle.lean`), `πᵢ(S⁴) ≅ πᵢ₋₁(S³) × πᵢ(S⁷)` and
  `πᵢ(S⁸) ≅ πᵢ₋₁(S⁷) × πᵢ(S¹⁵)`;
* `bijective_stabClassical_hopf`: `π₂ₙ₋₁(Sⁿ) → πˢₙ₋₁` is bijective for `n = 1, 3, 7`.
-/

noncomputable section

open CategoryTheory Limits Set Metric AlgebraicTopology TauCeti TauCeti.TopCat unitInterval
open scoped Topology Topology.Homotopy ContinuousMap

namespace AtlasOfSpheres.HopfSplitting

open Freudenthal
open FibreHomology (H)

/-! ### Self-maps of a sphere -/

/-- A self-map of `Sⁿ`, `n ≥ 2`, which is onto on `πₙ` is a weak homotopy equivalence. -/
theorem isNConnected_of_surjective {m : ℕ} (f : C(Sphere (m + 2), Sphere (m + 2)))
    (hf : f (Sphere.pt _) = Sphere.pt _)
    (h : Function.Surjective (HomotopyGroup.map (N := Fin (m + 2)) f hf)) :
    ∀ j, f.IsNConnected (m + j + 2)
  | 0 => by
    have hc : PathConnectedSpace (Sphere (m + 2)) :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (Sphere.pt (m + 2))).2
        (subsingleton_spherePi (k := 0) (by omega) _)
    refine ⟨fun y ↦ ⟨Sphere.pt _, PathConnectedSpace.joined _ _⟩, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
    · have := subsingleton_spherePi hk x
      exact Function.injective_of_subsingleton _
    · refine (ContinuousMap.surjective_map_iff_of_path _
        (PathConnectedSpace.somePath (Sphere.pt (m + 2)) x)).1 ?_
      rcases hk.lt_or_eq with hk | rfl
      · have := subsingleton_spherePi hk (f (Sphere.pt _))
        exact fun b ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
      · have aux : ∀ y (hy : f (Sphere.pt (m + 2)) = y),
            Function.Surjective (HomotopyGroup.map (N := Fin (m + 2)) f hy) →
            Function.Surjective (HomotopyGroup.map (N := Fin (m + 2)) f
              (rfl : _ = f (Sphere.pt (m + 2)))) := by
          rintro _ rfl h; exact h
        exact aux _ hf h
  | j + 1 => by
    have : SimplyConnectedSpace (Sphere (m + 2)) := by
      have hc : PathConnectedSpace (Sphere (m + 2)) :=
        (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (Sphere.pt (m + 2))).2
          (subsingleton_spherePi (k := 0) (by omega) _)
      have := subsingleton_spherePi (n := m + 2) (k := 1) (by omega) (Sphere.pt _)
      have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 this
      exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (Sphere.pt (m + 2))
    have ih := isNConnected_of_surjective f hf h j
    have hz (q : ℕ) (hq : m + 2 < q) : IsZero ((H ℤ q).obj (TopCat.of (Sphere (m + 2)))) :=
      (ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
        (ModuleCat.of ℤ ℤ) (n := m + 2) (by simp) (by omega) (by omega)
    refine isNConnected_succ (m := m + j) ih ?_ ?_
    · rcases eq_or_ne j 0 with rfl | hj0
      · have := ih.epi_singularHomologyMap ℤ le_rfl
        have e := (ContinuousMap.HomotopyEquiv.refl (Sphere (m + 2))).singularHomologySphereIso
          (ModuleCat.of ℤ ℤ) (n := m + 2) (by simp) (by omega)
        exact mono_of_epi_int e e _
      · exact ⟨fun _ _ _ ↦ (hz _ (by omega)).eq_of_tgt _ _⟩
    · exact ⟨fun _ _ _ ↦ (hz _ (by omega)).eq_of_src _ _⟩

/-- A self-map of `Sⁿ`, `n ≥ 2`, which is onto on `πₙ` is bijective on all homotopy groups. -/
theorem bijective_of_surjective {m : ℕ} (f : C(Sphere (m + 2), Sphere (m + 2)))
    (hf : f (Sphere.pt _) = Sphere.pt _)
    (h : Function.Surjective (HomotopyGroup.map (N := Fin (m + 2)) f hf)) (k : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) f hf) := by
  have hc := isNConnected_of_surjective f hf h k
  have aux : ∀ y (hy : f (Sphere.pt (m + 2)) = y),
      Function.Bijective (HomotopyGroup.map (N := Fin k) f hy) := by
    rintro _ rfl
    exact ⟨hc.injective _ (by omega) _, hc.surjective _ (by omega) _⟩
  exact aux _ hf

/-! ### A lift of the suspension -/

/-- The boundary of a family of loops which lifts to the total space is the family of ends. -/
theorem fibrationBoundary_of_lift {X : Type} [TopologicalSpace X] {x₀ : X} {E B : TopCat.{0}}
    {p : E ⟶ B} {b : B} (hp : serreFibrations p) (e : p.fiber b) (S : X × I → B) (G : C(I × X, E))
    (h1 : ∀ t x, p (G (t, x)) = S (x, t)) (h2 : ∀ x, G (0, x) = e.val)
    (h3 : ∀ t, G (t, x₀) = e.val) (φ : C(X, p.fiber b)) (hφ : ∀ x, (φ x).val = G (1, x))
    (hφ₀ : φ x₀ = e) {k : ℕ} (γ : Ω^ (Fin k) X x₀) (q : Ω^ (Fin (k + 1)) B b)
    (hq : ∀ t, q t = S (γ (Fin.init t), t (Fin.last k))) :
    fibrationBoundary hp e (HomotopyGroup.congrEquiv finSuccEquivLast ⟦q⟧) =
      HomotopyGroup.map φ hφ₀ ⟦γ⟧ := by
  have hG : IsBoundaryLift p e (GenLoop.congr b finSuccEquivLast q)
      (G.comp ⟨fun z : I × (Fin k → I) ↦ (z.1, γ z.2), by fun_prop⟩) :=
    { proj_apply := fun y ↦ by
        refine (h1 _ _).trans ?_
        rw [GenLoop.congr_apply, hq]
        refine congrArg S (Prod.ext (congrArg γ (funext fun i ↦ ?_)) ?_)
        · change y.2 i = (piOptionEquivProdHomeomorph fun _ ↦ I).symm y
            (finSuccEquivLast (Fin.castSucc i))
          rw [finSuccEquivLast_castSucc, piOptionEquivProdHomeomorph_symm_apply_some]
        · change y.1 = (piOptionEquivProdHomeomorph fun _ ↦ I).symm y
            (finSuccEquivLast (Fin.last k))
          rw [finSuccEquivLast_last, piOptionEquivProdHomeomorph_symm_apply_none]
      apply_zero := fun t ↦ h2 _
      apply_of_mem_boundary := fun s t ht ↦ by
        change G (s, γ t) = _
        rw [show γ t = x₀ from γ.2 t ht]
        exact h3 s }
  rw [HomotopyGroup.congrEquiv_mk, HomotopyGroup.map_mk, fibrationBoundary_mk hp hG]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ Subtype.ext (hφ _).symm)

section Lift

variable {n : ℕ} [NeZero n] {E : TopCat.{0}} {p : E ⟶ TopCat.of (Sphere (n + 1))}

/-- The suspension map `Sⁿ × I → Sⁿ⁺¹` lifts along a Serre fibration, constantly at the base
point. -/
theorem exists_lift (hp : serreFibrations p) (e : p.fiber (Sphere.pt (n + 1))) :
    ∃ G : C(I × Sphere n, E), (∀ t x, p (G (t, x)) = sphereSuspensionMap n (x, t)) ∧
      (∀ x, G (0, x) = e.val) ∧ ∀ t, G (t, Sphere.pt n) = e.val := by
  let h : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin _
  let _ := sphereCWComplex h
  let τ := sphereMove (spherePolePoint h) (Sphere.pt n)
  have hn : ((1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast NeZero.one_le (n := n)
  have hτ : τ (spherePolePoint h) = Sphere.pt n := sphereMove_apply _ _
  have hs (x : Sphere n) : x.1 ∈ (Topology.RelCWComplex.skeletonLT
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ((1 : ℕ) : ℕ∞) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔ x = spherePolePoint h := by
    rw [skeletonLT_sphereCWComplex h (k := ((1 : ℕ) : ℕ∞)) (by norm_num) hn]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have he : p e.val = Sphere.pt (n + 1) := Set.mem_singleton_iff.1 e.property
  obtain ⟨G, h1, h2, h3⟩ := exists_lift_skeletonLT_of_mem_serreFibrations hp 1
    (C := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (ContinuousMap.const _ e.val)
    ((sphereSuspensionMap n).comp ⟨fun z : I × Sphere n ↦ (τ z.2, z.1), by fun_prop⟩)
    (fun x ↦ (sphereSuspensionMap_zero _).trans he.symm) (ContinuousMap.const _ e.val)
    (fun t a ↦ by
      change p e.val = sphereSuspensionMap n (τ a.1, t)
      rw [(hs a.1).1 a.2, hτ, he]
      exact (sphereSuspensionMap_sphereNorthPole t).symm)
    (fun a ↦ rfl)
  refine ⟨G.comp ⟨fun z ↦ (z.1, τ.symm z.2), by fun_prop⟩, fun t x ↦ ?_, fun x ↦ h2 _, fun t ↦ ?_⟩
  · refine (congrFun h1 (t, τ.symm x)).trans ?_
    change sphereSuspensionMap n (τ (τ.symm x), t) = _
    rw [Homeomorph.apply_symm_apply]
  · have hpt : τ.symm (Sphere.pt n) = spherePolePoint h := by rw [← hτ, Homeomorph.symm_apply_apply]
    refine (congrArg (fun x ↦ G (t, x)) hpt).trans (h3 t ⟨spherePolePoint h, (hs _).2 rfl⟩)

variable {e : p.fiber (Sphere.pt (n + 1))} {G : C(I × Sphere n, E)}

/-- The end of a lift of the suspension map, as a map to the fibre. -/
def endMap (G : C(I × Sphere n, E))
    (h1 : ∀ t x, p (G (t, x)) = sphereSuspensionMap n (x, t)) :
    C(Sphere n, p.fiber (Sphere.pt (n + 1))) :=
  ⟨fun x ↦ ⟨G (1, x), (h1 1 x).trans (sphereSuspensionMap_one x)⟩, by fun_prop⟩

/-- The boundary of a suspension is the image under the end of the lift. -/
theorem fibrationBoundary_suspension (hp : serreFibrations p)
    (h1 : ∀ t x, p (G (t, x)) = sphereSuspensionMap n (x, t)) (h2 : ∀ x, G (0, x) = e.val)
    (h3 : ∀ t, G (t, Sphere.pt n) = e.val) (k : ℕ) (a : SpherePi n (k + 1)) :
    fibrationBoundary hp e (HomotopyGroup.congrEquiv finSuccEquivLast (sphereSuspensionHom n k a)) =
      HomotopyGroup.map (endMap G h1) (Subtype.ext (h3 1)) a := by
  induction a using Quotient.inductionOn with
  | h γ =>
    let q : Ω^ (Fin (k + 2)) (Sphere (n + 1)) (Sphere.pt (n + 1)) :=
      ⟨⟨fun t ↦ sphereSuspensionMap n (γ (Fin.init t), t (Fin.last (k + 1))), by
        have : Continuous fun t : Fin (k + 2) → I ↦ (Fin.init t : Fin (k + 1) → I) :=
          continuous_pi fun i ↦ continuous_apply _
        exact (sphereSuspensionMap n).continuous.comp
          ((γ.1.continuous.comp this).prodMk (continuous_apply _))⟩, by
        rintro t ⟨i, hi⟩
        refine sphereSuspensionMap_eq_sphereNorthPole_iff.2 ?_
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl (γ.2 _ ⟨i, hi⟩)⟩
    rw [sphereSuspensionHom_mk γ q fun t ↦ rfl]
    exact fibrationBoundary_of_lift hp e (sphereSuspensionMap n) G h1 h2 h3 _ (fun x ↦ rfl) _ γ q
      fun t ↦ rfl

end Lift

/-! ### The splitting -/

section Splitting

variable {m : ℕ} {E : TopCat.{0}} {p : E ⟶ TopCat.of (Sphere (m + 2 + 1))}

/-- **The boundary after the suspension is bijective.** Let `p : E → Sⁿ⁺¹` be a Serre fibration with
fibre `Sⁿ`, `n ≥ 2`, and `πₙ(E) = 0`. Then `πₖ(Sⁿ) → πₖ₊₁(Sⁿ⁺¹) → πₖ(F)` is bijective. -/
theorem bijective_boundary_comp_suspension (hp : serreFibrations p)
    (e : p.fiber (Sphere.pt (m + 2 + 1))) (h : p.fiber (Sphere.pt (m + 2 + 1)) ≃ₜ Sphere (m + 2))
    (he : h e = Sphere.pt (m + 2)) (hE : Subsingleton (π_ (m + 2) E e.val)) (k : ℕ) :
    Function.Bijective fun a : SpherePi (m + 2) (k + 1) ↦
      fibrationBoundary hp e
        (HomotopyGroup.congrEquiv finSuccEquivLast (sphereSuspensionHom (m + 2) k a)) := by
  obtain ⟨G, h1, h2, h3⟩ := exists_lift hp e
  have hφ₀ : endMap G h1 (Sphere.pt _) = e := Subtype.ext (h3 1)
  have key (k : ℕ) (a : SpherePi (m + 2) (k + 1)) := fibrationBoundary_suspension hp h1 h2 h3 k a
  let H : C(p.fiber (Sphere.pt (m + 2 + 1)), Sphere (m + 2)) := ⟨h, h.continuous⟩
  have hH (N : Type) : Function.Bijective (HomotopyGroup.map (N := N) H he) :=
    (HomotopyGroup.homeomorphEquivOfEq (N := N) h he).bijective
  have hcomp (N : Type) : HomotopyGroup.map (N := N) (H.comp (endMap G h1))
      ((congrArg h hφ₀).trans he) = HomotopyGroup.map H he ∘ HomotopyGroup.map _ hφ₀ :=
    (HomotopyGroup.map_comp_map _ _ _ _).symm
  have hsurj : Function.Surjective (HomotopyGroup.map (N := Fin (m + 2)) (H.comp (endMap G h1))
      ((congrArg h hφ₀).trans he)) := by
    rw [hcomp]
    refine (hH _).surjective.comp fun b ↦ ?_
    obtain ⟨c, rfl⟩ := surjective_fibrationBoundary_of_subsingleton hp b
    obtain ⟨c, rfl⟩ := (HomotopyGroup.congrEquiv finSuccEquivLast).surjective c
    obtain ⟨a, rfl⟩ := surjective_sphereSuspensionHom_top (m + 1) c
    exact ⟨a, (key _ a).symm⟩
  have hb := bijective_of_surjective _ _ hsurj (k + 1)
  rw [hcomp] at hb
  exact (funext (key k)) ▸ ((hH _).of_comp_iff' _).1 hb

/-- The suspension is injective in all degrees if the next sphere is the base of such a
fibration. -/
theorem injective_suspension (hp : serreFibrations p)
    (e : p.fiber (Sphere.pt (m + 2 + 1))) (h : p.fiber (Sphere.pt (m + 2 + 1)) ≃ₜ Sphere (m + 2))
    (he : h e = Sphere.pt (m + 2)) (hE : Subsingleton (π_ (m + 2) E e.val)) (k : ℕ) :
    Function.Injective (sphereSuspensionHom (m + 2) k) :=
  Function.Injective.of_comp (f := fun b ↦ fibrationBoundary hp e
    (HomotopyGroup.congrEquiv finSuccEquivLast b))
    (bijective_boundary_comp_suspension hp e h he hE k).injective

/-- **The splitting.** `πₖ₊₁(Sⁿ) × πₖ₊₂(E) ≅ πₖ₊₂(Sⁿ⁺¹)`, by the suspension and the projection. -/
theorem bijective_coprod (hp : serreFibrations p)
    (e : p.fiber (Sphere.pt (m + 2 + 1))) (h : p.fiber (Sphere.pt (m + 2 + 1)) ≃ₜ Sphere (m + 2))
    (he : h e = Sphere.pt (m + 2)) (hE : Subsingleton (π_ (m + 2) E e.val)) (k : ℕ) :
    Function.Bijective ((sphereSuspensionHom (m + 2) k).coprod
      (HomotopyGroup.mapHom (N := Fin (k + 2)) p.hom (Set.mem_singleton_iff.1 e.property))) := by
  let D : SpherePi (m + 2 + 1) (k + 2) →* HomotopyGroup (Fin (k + 1)) (p.fiber _) e :=
    (fibrationBoundaryHom hp e).comp (HomotopyGroup.congrMulEquiv finSuccEquivLast).toMonoidHom
  have hD (b) : D b = fibrationBoundary hp e (HomotopyGroup.congrEquiv finSuccEquivLast b) := by
    simp only [D, MonoidHom.comp_apply]
    exact congrArg _ (HomotopyGroup.congrMulEquiv_apply _ _)
  have hb (k : ℕ) := bijective_boundary_comp_suspension hp e h he hE k
  have hDE : Function.Bijective fun a ↦ D (sphereSuspensionHom (m + 2) k a) := by
    simpa only [hD] using hb k
  let P := HomotopyGroup.mapHom (N := Fin (k + 2)) p.hom (Set.mem_singleton_iff.1 e.property)
  -- exactness at the base
  have hex (b : SpherePi (m + 2 + 1) (k + 2)) : D b = 1 ↔ ∃ c, P c = b := by
    rw [hD, _root_.HomotopyGroup.one_def, ← mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨(HomotopyGroup.congrEquiv finSuccEquivLast).symm c,
        (HomotopyGroup.congrEquiv finSuccEquivLast).injective ?_⟩
      rw [← hc]
      change HomotopyGroup.congrEquiv _ (HomotopyGroup.map _ _ _) = _
      rw [← HomotopyGroup.map_congrEquiv, Equiv.apply_symm_apply]
    · rintro ⟨c, rfl⟩
      exact ⟨HomotopyGroup.congrEquiv finSuccEquivLast c, HomotopyGroup.map_congrEquiv _ _ _ _⟩
  -- the projection is injective, since all classes of the fibre are boundaries
  have hP : Function.Injective P := by
    refine (injective_iff_map_eq_one P).2 fun c hc ↦ ?_
    obtain ⟨f, rfl⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp).2
      (hc.trans _root_.HomotopyGroup.one_def)
    obtain ⟨a, rfl⟩ := (hb (k + 1)).surjective f
    exact ((mem_range_fibrationBoundary_iff hp).1 ⟨_, rfl⟩).trans _root_.HomotopyGroup.one_def.symm
  constructor
  · refine (injective_iff_map_eq_one _).2 fun ⟨a, c⟩ hac ↦ ?_
    have hac' : sphereSuspensionHom (m + 2) k a * P c = 1 := hac
    have h1 : D (sphereSuspensionHom (m + 2) k a) = 1 := by
      have := congrArg D hac'
      rwa [map_mul, (hex (P c)).2 ⟨c, rfl⟩, mul_one, map_one] at this
    have ha : a = 1 := hDE.injective (by simp only [h1, map_one])
    subst ha
    rw [map_one, one_mul] at hac'
    exact Prod.ext rfl (hP (hac'.trans (map_one P).symm))
  · intro b
    obtain ⟨a, ha⟩ := hDE.surjective (D b)
    obtain ⟨c, hc⟩ := (hex ((sphereSuspensionHom (m + 2) k a)⁻¹ * b)).1 (by
      rw [map_mul, map_inv]; exact inv_mul_eq_one.2 ha)
    exact ⟨(a, c), by rw [MonoidHom.coprod_apply]; exact (congrArg _ hc).trans (mul_inv_cancel_left _ _)⟩

end Splitting

/-! ### Normed multiplications -/

section NormedMul

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The unit sphere of a Euclidean space of dimension `n + 1` is `Sⁿ`. -/
theorem exists_sphereHomeomorph {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {n : ℕ} (h : Module.finrank ℝ W = n + 1) (x : sphere (0 : W) 1) :
    ∃ f : sphere (0 : W) 1 ≃ₜ Sphere n, f x = Sphere.pt n := by
  have h' : Module.finrank ℝ W = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [h, finrank_euclideanSpace_fin]
  let f : sphere (0 : W) 1 ≃ₜ Sphere n := TauCeti.sphereHomeomorphOfFinrankEq h'
  exact ⟨f.trans (sphereMove (f x) (Sphere.pt n)), sphereMove_apply (f x) (Sphere.pt n)⟩

theorem subsingleton_homotopyGroup_unitSphere {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {d m : ℕ} (hW : Module.finrank ℝ W = d + 1) (h : m < d)
    (x : sphere (0 : W) 1) : Subsingleton (π_ m (sphere (0 : W) 1) x) :=
  subsingleton_homotopyGroup_sphere_of_lt hW (by rw [Nat.card_fin]; exact h) x

/-- The Hopf fibration of a normed multiplication on `V`, over `Sⁿ⁺¹` for `dim V = n + 1 ≥ 3`. -/
theorem exists_fibration (μ : NormedMul V) {m : ℕ} (hV : Module.finrank ℝ V = m + 3) :
    ∃ (p : TopCat.of (NormedMul.Total V) ⟶ TopCat.of (Sphere (m + 2 + 1)))
      (_ : serreFibrations p) (e : p.fiber (Sphere.pt (m + 2 + 1)))
      (h : p.fiber (Sphere.pt (m + 2 + 1)) ≃ₜ Sphere (m + 2)), h e = Sphere.pt (m + 2) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a, ha⟩ := (NormedSpace.sphere_nonempty (x := (0 : V)) (r := 1)).2 zero_le_one
  let e₀ : NormedMul.Total V := ⟨WithLp.toLp 2 (a, (0 : V)), NormedMul.mem_sphere_prod (by
    rw [mem_sphere_zero_iff_norm.1 ha]; simp)⟩
  have hB : Module.finrank ℝ (WithLp 2 (V × ℝ)) = (m + 2 + 1) + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (V × ℝ)).finrank_eq, Module.finrank_prod, hV, Module.finrank_self]
  obtain ⟨β, hβ⟩ := exists_sphereHomeomorph hB (μ.hopf 1 (one_pow 2) e₀)
  let p : TopCat.of (NormedMul.Total V) ⟶ TopCat.of (Sphere (m + 2 + 1)) :=
    TopCat.ofHom ⟨β ∘ μ.hopf 1 (one_pow 2), β.continuous.comp (μ.continuous_hopf 1 _)⟩
  have hp (b : Sphere (m + 2 + 1)) :
      ∃ t : Bundle.Trivialization (sphere (0 : V) 1) p, b ∈ t.baseSet := by
    obtain ⟨t, ht⟩ := μ.exists_trivialization (β.symm b)
    exact ⟨t.homeomorphComp β, ht⟩
  let e : p.fiber (Sphere.pt (m + 2 + 1)) := ⟨e₀, hβ⟩
  obtain ⟨t, ht⟩ := hp (Sphere.pt (m + 2 + 1))
  let f : p.fiber (Sphere.pt (m + 2 + 1)) ≃ₜ sphere (0 : V) 1 := t.preimageSingletonHomeomorph ht
  obtain ⟨g, hg⟩ := exists_sphereHomeomorph hV (f e)
  exact ⟨p, mem_serreFibrations_of_exists_trivialization hp, e, f.trans g, hg⟩

theorem finrank_total {m d : ℕ} (hV : Module.finrank ℝ V = m + 3) (hd : d = 2 * m + 5) :
    Module.finrank ℝ (WithLp 2 (V × V)) = d + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (V × V)).finrank_eq, Module.finrank_prod, hV]
  omega

theorem subsingleton_total {m : ℕ} (hV : Module.finrank ℝ V = m + 3) (x : NormedMul.Total V) :
    Subsingleton (π_ (m + 2) (NormedMul.Total V) x) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * m + 5 := ⟨_, rfl⟩
  have h1 := finrank_total hV hd
  have h2 : m + 2 < d := by omega
  exact subsingleton_homotopyGroup_unitSphere h1 h2 x

/-- The suspension `πₖ(Sⁿ) → πₖ₊₁(Sⁿ⁺¹)` is injective in all degrees if `ℝⁿ⁺¹` has a normed
multiplication. -/
theorem injective_suspension_of_normedMul (μ : NormedMul V) {m : ℕ}
    (hV : Module.finrank ℝ V = m + 3) (k : ℕ) :
    Function.Injective (sphereSuspensionHom (m + 2) k) := by
  obtain ⟨p, hp, e, h, he⟩ := exists_fibration μ hV
  have hE := subsingleton_total hV e.val
  exact injective_suspension hp e h he hE k

/-- `πₖ₊₂(Sⁿ⁺¹) ≅ πₖ₊₁(Sⁿ) × πₖ₊₂(S²ⁿ⁺¹)` if `ℝⁿ⁺¹` has a normed multiplication. -/
theorem nonempty_splitting_of_normedMul (μ : NormedMul V) {m d : ℕ}
    (hV : Module.finrank ℝ V = m + 3) (hd : d = 2 * m + 5) (k : ℕ) :
    Nonempty (SpherePi (m + 2 + 1) (k + 2) ≃* SpherePi (m + 2) (k + 1) × SpherePi d (k + 2)) := by
  obtain ⟨p, hp, e, h, he⟩ := exists_fibration μ hV
  have hE := subsingleton_total hV e.val
  have hb := bijective_coprod hp e h he hE k
  have h1 := finrank_total hV hd
  obtain ⟨g, hg⟩ := exists_sphereHomeomorph h1 e.val
  let g' : HomotopyGroup.Pi (k + 2) (NormedMul.Total V) e.val ≃* SpherePi d (k + 2) :=
    HomotopyGroup.homeomorphMulEquivOfEq g hg
  exact ⟨(MulEquiv.ofBijective _ hb).symm.trans (MulEquiv.prodCongr (MulEquiv.refl _) g')⟩

/-- The normed multiplication of a matrix which depends linearly on a vector. -/
def normedMulOfMatrix {n : ℕ} (M : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ a b, ∑ i, (M a).mulVec b i ^ 2 = (∑ i, a i ^ 2) * ∑ i, b i ^ 2) :
    NormedMul (EuclideanSpace ℝ (Fin n)) where
  mul := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
      (fun a b : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 ((M a.ofLp).mulVec b.ofLp))
      (fun a a' b ↦ by simp [Matrix.add_mulVec]) (fun c a b ↦ by simp [Matrix.smul_mulVec])
      (fun a b b' ↦ by simp [Matrix.mulVec_add]) (fun c a b ↦ by simp [Matrix.mulVec_smul]))
  norm_mul a b := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact h _ _

/-- The multiplication of the quaternions. -/
def quaternionMul : NormedMul (EuclideanSpace ℝ (Fin 4)) :=
  normedMulOfMatrix
    { toFun := quaternionMat
      map_add' := fun a b ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [quaternionMat] <;> ring
      map_smul' := fun a b ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [quaternionMat] }
    fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Matrix.mulVec, dotProduct]
      simp [quaternionMat]
      ring

/-- The multiplication of the octonions. -/
def octonionMul : NormedMul (EuclideanSpace ℝ (Fin 8)) :=
  normedMulOfMatrix
    { toFun := octonionMat
      map_add' := fun a b ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [octonionMat] <;> ring
      map_smul' := fun a b ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [octonionMat] }
    fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_eight, Matrix.mulVec, dotProduct]
      simp [octonionMat]
      ring

end NormedMul

/-! ### The statements of the atlas -/

/-- `πₖ(S³) → πₖ₊₁(S⁴)` is injective in all degrees. -/
theorem injective_suspension_three (k : ℕ) : Function.Injective (sphereSuspensionHom 3 k) :=
  injective_suspension_of_normedMul quaternionMul (m := 1) (by simp) k

/-- `πₖ(S⁷) → πₖ₊₁(S⁸)` is injective in all degrees. -/
theorem injective_suspension_seven (k : ℕ) : Function.Injective (sphereSuspensionHom 7 k) :=
  injective_suspension_of_normedMul octonionMul (m := 5) (by simp) k

/-- `πₖ₊₂(S⁴) ≅ πₖ₊₁(S³) × πₖ₊₂(S⁷)`. -/
theorem nonempty_splitting_four (k : ℕ) :
    Nonempty (SpherePi 4 (k + 2) ≃* SpherePi 3 (k + 1) × SpherePi 7 (k + 2)) :=
  nonempty_splitting_of_normedMul quaternionMul (m := 1) (by simp) rfl k

/-- `πₖ₊₂(S⁸) ≅ πₖ₊₁(S⁷) × πₖ₊₂(S¹⁵)`. -/
theorem nonempty_splitting_eight (k : ℕ) :
    Nonempty (SpherePi 8 (k + 2) ≃* SpherePi 7 (k + 1) × SpherePi 15 (k + 2)) :=
  nonempty_splitting_of_normedMul octonionMul (m := 5) (by simp) rfl k

/-- `πᵢ(S⁴) ≅ πᵢ₋₁(S³) × πᵢ(S⁷)` for `i ≥ 2`. -/
theorem nonempty_splitting_four' {i j : ℕ} [NeZero i] [NeZero j] (h : i = j + 1) :
    Nonempty (Additive (SpherePi 4 i) ≃+ Additive (SpherePi 3 j) × Additive (SpherePi 7 i)) := by
  subst h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne j)
  obtain ⟨e⟩ := nonempty_splitting_four k
  exact ⟨e.toAdditive.trans (AddEquiv.prodAdditive _ _)⟩

/-- `πᵢ(S⁸) ≅ πᵢ₋₁(S⁷) × πᵢ(S¹⁵)` for `i ≥ 2`. -/
theorem nonempty_splitting_eight' {i j : ℕ} [NeZero i] [NeZero j] (h : i = j + 1) :
    Nonempty (Additive (SpherePi 8 i) ≃+ Additive (SpherePi 7 j) × Additive (SpherePi 15 i)) := by
  subst h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne j)
  obtain ⟨e⟩ := nonempty_splitting_eight k
  exact ⟨e.toAdditive.trans (AddEquiv.prodAdditive _ _)⟩

/-- `πₖ₊ⱼ₊₂(Sʲ⁺²) → πˢₖ` is bijective for `k = j + 1` if the suspension is injective there. -/
theorem bijective_stableStemι_edge (j : ℕ)
    (h : Function.Injective (sphereSuspensionHom (j + 2) (j + 1 + j + 1))) :
    Function.Bijective (stableStemι (j + 1) j) := by
  refine ⟨?_, surjective_stableStemι le_rfl⟩
  have h1 := (bijective_stableStemι (k := j + 1) (j := j + 1) le_rfl).injective
  have h2 : ⇑(stableStemι (j + 1) j) =
      fun a ↦ stableStemι (j + 1) (j + 1)
        (Additive.ofMul (sphereSuspensionHom (j + 2) (j + 1 + j + 1) a.toMul)) :=
    funext fun a ↦ (TauCeti.stableStem.ι_sphereSuspensionHom (j + 1) j a.toMul).symm
  rw [h2]
  exact h1.comp (Additive.ofMul.injective.comp (h.comp Additive.toMul.injective))

/-- **The edge for the Hopf dimensions**: `π₂ₙ₋₁(Sⁿ) → πˢₙ₋₁` is bijective for `n = 1, 3, 7`. -/
theorem bijective_stabClassical_hopf {n i : ℕ} [NeZero i] {k : ℤ} (hk : k = (i : ℤ) - n)
    (hi : i + 1 = 2 * n) (hn : n = 1 ∨ n = 3 ∨ n = 7) :
    Function.Bijective (stabClassical n i k) := by
  have key (j : ℕ) (h : Function.Injective (sphereSuspensionHom (j + 2) (j + 1 + j + 1)))
      (hi : i + 1 = 2 * (j + 2)) (hk : k = (i : ℤ) - (j + 2 : ℕ)) :
      Function.Bijective (stabClassical (j + 2) i k) := by
    have aux (l : ℕ) (hl : l = j + 1) : Function.Bijective (stableStemι l j) := by
      subst hl; exact bijective_stableStemι_edge j h
    rw [stabClassical, dite_eq_left ⟨by omega, hk⟩]
    exact (bijective_stableStemCastHom _).comp
      ((aux _ (by omega)).comp (bijective_spherePiCastHom _))
  rcases hn with rfl | rfl | rfl
  · obtain rfl : i = 1 := by omega
    obtain rfl : k = 0 := by simpa using hk
    refine ⟨?_, surjective_stabClassical (by simp) rfl⟩
    obtain ⟨e⟩ := spherePi_one_one
    obtain ⟨e'⟩ := spherePi_self 0
    let e'' : Additive (SpherePi 2 2) ≃+ StableStem 0 :=
      AddEquiv.ofBijective (stableStemι 0 0) (bijective_stableStemι le_rfl)
    let f : ℤ →+ ℤ := ((e'.toAddMonoidHom.comp e''.symm.toAddMonoidHom).comp
      (stabClassical 1 1 0)).comp e.symm.toAddMonoidHom
    have hf : Function.Surjective f := (e'.surjective.comp e''.symm.surjective).comp
      ((surjective_stabClassical (by simp) rfl).comp e.symm.surjective)
    have hf' : Function.Injective f :=
      OrzechProperty.injective_of_surjective_endomorphism f.toIntLinearMap hf
    have : Function.Injective (f ∘ e) := hf'.comp e.injective
    refine Function.Injective.of_comp (f := e' ∘ e''.symm) ?_
    convert this using 1
    funext x
    simp [f]
  · exact key 1 (injective_suspension_three _) hi hk
  · exact key 5 (injective_suspension_seven _) hi hk

end AtlasOfSpheres.HopfSplitting
