import AtlasOfSpheres.Theory.Classical.CoverHomology
import AtlasOfSpheres.Theory.Classical.ProjectivePlane
import AtlasOfSpheres.Theory.Classical.LoopCup
import TauCeti.Topology.ComplexProjectiveSpace.Sphere2
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop

/-!
# The products in the loops on `K(ℤ, 3)` modulo two

Let `K = K(ℤ, 3)` be the space of `CoverModel` (`S³` with its homotopy groups from `π₄` on
killed) and `L` the Moore loops on `K` at the pole. This file proves the two facts about `L` that
`CoverHomology.not_subsingleton_spherePi_three_five_of` asks for, so that `π₅(S³) ≠ 0`:

* `H₃(L; 𝔽₂) = 0`;
* `H₆(L; 𝔽₂)` is spanned by the products `z · y` of classes `z` of degree four with the boundary
  loop `y` of the `3`-cell of `K`.

The route. The suspension `S² → ΩS³` followed by the loop map of `S³ → K` is a map `g : S² → L`
which is `3`-connected. Since `π₃(L) = π₅(L) = 0`, it extends over `CP³ ⊇ CP² ⊇ CP¹ ≅ S²`, and the
extension `φ : CP³ → L` is `6`-connected (`π_k(CP³) = 0` for `3 ≤ k ≤ 6`, Hopf). So `H₆(L; 𝔽₂)` is
spanned by one class, and a class `x ∈ H²(L; 𝔽₂)` with `x(g_*[S²]) = 1` has `x ⌣ x ≠ 0`
(Poincaré duality on `CP²`). On a product `z · g_*[S²]` the class `x ⌣ x ⌣ x` takes the value
`(x ⌣ x)(z)` (the product formula for `S² × L`), so some such product is not zero. Finally the
boundary loop `y` is homologous to `g` (`H₂(L; 𝔽₂)` has one nonzero class, and `y` is not
null-homologous since the products with it span `H₂(L)`, `CoverHomology`).

No source was read for this file; the argument is the classical computation of `H_*(K(ℤ, 2))`
from `CP^∞`, cut down to `CP³`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits HomologicalComplex Topology Set Metric
  Topology.RelCWComplex Module

open scoped unitInterval

open TauCeti AlgebraicTopology HomotopyGroup

namespace AtlasOfSpheres.CoverProducts

/-! ### Extending maps over projective spaces -/

section Extension

/-- A map from the unit sphere of `ℝᵐ⁺¹` with the maximum norm is null-homotopic when `πₘ`
vanishes. -/
theorem nullhomotopic_of_subsingleton_pi {X : Type} [TopologicalSpace X] {m : ℕ} [NeZero m]
    (h : ∀ x : X, Subsingleton (HomotopyGroup (Fin m) X x))
    (g : C(sphere (0 : Fin (m + 1) → ℝ) 1, X)) : g.Nullhomotopic := by
  -- The two unit spheres are identified by rescaling.
  let L := EuclideanSpace.equiv (Fin (m + 1)) ℝ
  have hne {x : EuclideanSpace ℝ (Fin (m + 1))}
      (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : ‖L x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, map_eq_zero_iff L L.injective]
    rintro rfl
    simp at hx
  have hne' {x : Fin (m + 1) → ℝ} (hx : x ∈ sphere (0 : Fin (m + 1) → ℝ) 1) :
      ‖L.symm x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, map_eq_zero_iff L.symm L.symm.injective]
    rintro rfl
    simp at hx
  have ha (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      ‖L x‖⁻¹ • L x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x.property)]
  have hb (x : sphere (0 : Fin (m + 1) → ℝ) 1) :
      ‖L.symm x‖⁻¹ • L.symm x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne' x.property)]
  let a : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, sphere (0 : Fin (m + 1) → ℝ) 1) :=
    ⟨fun x ↦ ⟨‖L x‖⁻¹ • L x, ha x⟩,
      Continuous.subtype_mk (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        ‖L x‖⁻¹ • L x) (Continuous.smul (Continuous.inv₀ (by fun_prop) fun x ↦ hne x.property)
        (by fun_prop)) ha⟩
  let b : C(sphere (0 : Fin (m + 1) → ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨fun x ↦ ⟨‖L.symm x‖⁻¹ • L.symm x, hb x⟩,
      Continuous.subtype_mk (f := fun x : sphere (0 : Fin (m + 1) → ℝ) 1 ↦
        ‖L.symm x‖⁻¹ • L.symm x)
        (Continuous.smul (Continuous.inv₀ (by fun_prop) fun x ↦ hne' x.property) (by fun_prop)) hb⟩
  have hab : (g.comp a).comp b = g := by
    ext x
    refine congrArg g (Subtype.ext ?_)
    change ‖L (‖L.symm x‖⁻¹ • L.symm x)‖⁻¹ • L (‖L.symm x‖⁻¹ • L.symm x) = x
    have hx := hne' x.property
    rw [map_smul, L.apply_symm_apply, norm_smul, norm_inv, norm_norm, norm_eq_of_mem_sphere,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hx, one_smul]
  rw [← hab]
  exact ((g.comp a).nullhomotopic_of_subsingleton_homotopyGroup (h _)).comp_left b

/-- **Every map `CPⁿ → X` extends over `CPⁿ⁺¹` when `π₂ₙ₊₁(X)` vanishes**: `CPⁿ⁺¹` is `CPⁿ` with
one cell of dimension `2n + 2` attached (TauCeti), and a map extends over a cell when its
restriction to the boundary sphere is null-homotopic (`nullhomotopic_of_subsingleton_pi`). This
is `ProjectivePlane.exists_extension` for every `n`. -/
theorem exists_extension {X : Type} [TopologicalSpace X] (n : ℕ)
    (h : ∀ x : X, Subsingleton (HomotopyGroup (Fin (2 * n + 1)) X x))
    (f : C(ComplexProjectiveSpace n, X)) :
    ∃ F : C(ComplexProjectiveSpace (n + 1), X),
      F.comp (ComplexProjectiveSpace.inclusion n) = f := by
  let _ := ComplexProjectiveSpace.cwComplex (n + 1)
  have hr := ComplexProjectiveSpace.skeletonLT_eq_range_inclusion n
  let e := (ComplexProjectiveSpace.isClosedEmbedding_inclusion n).isEmbedding.toHomeomorph
  let f' : C((skeletonLT (univ : Set (ComplexProjectiveSpace (n + 1))) ((2 * n + 2 : ℕ) : ℕ∞) :
      Set (ComplexProjectiveSpace (n + 1))), X) :=
    f.comp ((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
      ⟨Set.inclusion hr.le, continuous_inclusion hr.le⟩)
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  obtain ⟨F, hF⟩ := exists_extension_skeletonLT_of_nullhomotopic (2 * n + 2)
    (fun m hm hc g ↦ by
      have h1 := ComplexProjectiveSpace.nat_card_cell_cwComplex (n := n + 1) m
      obtain rfl : m = 2 * n + 1 + 1 := by
        have h2 := (ComplexProjectiveSpace.finite_cwComplex (n := n + 1)).finite_cell m
        have h3 : Nat.card (cell (univ : Set (ComplexProjectiveSpace (n + 1))) m) ≠ 0 :=
          Nat.card_ne_zero.2 ⟨hc, h2⟩
        rw [h1] at h3
        have h4 : Even m ∧ m ≤ 2 * (n + 1) := by
          by_contra h5
          exact h3 (ite_eq_right h5)
        obtain ⟨⟨r, hr⟩, h6⟩ := h4
        omega
      exact nullhomotopic_of_subsingleton_pi h g) f'
  refine ⟨F.comp ⟨fun x ↦ ⟨x, mem_univ _⟩, by fun_prop⟩, ?_⟩
  ext x
  have hx : ComplexProjectiveSpace.inclusion n x ∈
      (skeletonLT (univ : Set (ComplexProjectiveSpace (n + 1))) ((2 * n + 2 : ℕ) : ℕ∞) :
        Set (ComplexProjectiveSpace (n + 1))) := hr.ge ⟨x, rfl⟩
  refine (hF ⟨_, hx⟩).trans ?_
  change f (e.symm ⟨ComplexProjectiveSpace.inclusion n x, _⟩) = f x
  exact congrArg f (e.symm_apply_apply x)

end Extension

/-! ### Homotopy groups -/

section HomotopyGroups

/-- A homotopy group of a path-connected space is trivial at every point once it is at one. -/
theorem subsingleton_of_joined {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {k : ℕ}
    (x y : X) (h : Subsingleton (HomotopyGroup (Fin k) X x)) :
    Subsingleton (HomotopyGroup (Fin k) X y) :=
  (homotopyGroupEquivOfPath (PathConnectedSpace.somePath x y)).symm.subsingleton

/-- **`π_k(CP³)` vanishes for `k ≠ 2`**, at every point: `CP³` is simply connected, and for
`3 ≤ k ≤ 6` the Hopf fibration identifies `π_k(CP³)` with `π_{k-1}(S¹) = 0` (TauCeti). -/
theorem subsingleton_pi_projective (k : ℕ) (hk : k ≠ 2) (hk' : k ≤ 6)
    (x : ComplexProjectiveSpace 3) : Subsingleton (HomotopyGroup (Fin k) _ x) := by
  have hpc : PathConnectedSpace (ComplexProjectiveSpace 3) := inferInstance
  rcases k with _ | _ | m
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 hpc
  · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  · obtain ⟨v, rfl⟩ := ComplexProjectiveSpace.mk_surjective 3 x
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    have := ComplexProjectiveSpace.subsingleton_homotopyGroup (n := 3) (N := Fin (m + 1)) v
      (by simp; omega)
    exact (HomotopyGroup.congrEquiv (finSuccEquiv (m + 1))).subsingleton

end HomotopyGroups

/-! ### The loops on `K(ℤ, 3)` -/

section Loops

open CoverModel

attribute [local instance] CoverModel.kCWComplex

/-- The Moore loops on `K = K(ℤ, 3)` at the pole. -/
abbrev L : Type := MooreLoopSpace (K : Type) (j pole)

/-- `L` is path-connected: `K` is simply connected, its `2`-skeleton being a point. -/
instance pathConnectedSpace_L : PathConnectedSpace L :=
  (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 (j pole)).2
    (SuspensionKernel.subsingleton_homotopyGroup_of_skeletonLT_eq skeletonLT_three 1 (by omega))

/-- **`π_k(L) = π_{k+1}(K)` vanishes for `k ≠ 2`**, at every point. -/
theorem subsingleton_pi_L (k : ℕ) (hk : k ≠ 2) (y : L) :
    Subsingleton (HomotopyGroup (Fin k) L y) := by
  refine subsingleton_of_joined 1 y ?_
  rcases k with _ | m
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero 1).1 inferInstance
  · refine (MooreLoopSpace.homotopyGroupMulEquiv (j pole) m).toEquiv.subsingleton_congr.2 ?_
    rcases m with _ | _ | m
    · exact SuspensionKernel.subsingleton_homotopyGroup_of_skeletonLT_eq skeletonLT_three 2
        (by omega)
    · omega
    · exact subsingleton_homotopyGroup_killHomotopyGroups 4 S3 pole (by omega)

/-- The loop map of `S³ → K` on Moore loops. -/
abbrev loopJ : C(MooreLoopSpace (S3 : Type) pole, L) :=
  (MooreLoopSpace.map j.hom rfl).toContinuousMap

/-- **The loop map of `S³ → K` is `3`-connected**: `S³ → K` is `4`-connected (TauCeti), loop maps
lower connectivity by one, and Moore loops are weakly equivalent to loops. -/
theorem isNConnected_loopJ : loopJ.IsNConnected 3 := by
  have hj : j.hom.IsNConnected 4 := isNConnected_killHomotopyGroupsIncl 4 S3 pole
  refine ((MooreLoopSpace.homotopyEquivPath pole).isWeakHomotopyEquivalence
    |>.isNConnected_iff_of_comp_eq
      (MooreLoopSpace.homotopyEquivPath (j pole)).isWeakHomotopyEquivalence ?_).1
      (hj.loopMap (rfl : j.hom pole = j pole))
  ext γ : 1
  exact MooreLoopSpace.toPath_map j.hom γ

/-- The map `g : S² → L`: the suspension `S² → ΩS³` followed by the loop map of `S³ → K`. -/
abbrev g : C(Sphere 2, L) := loopJ.comp (LoopCup.mooreSuspension 2)

/-- **`g : S² → L` is `3`-connected**: the suspension is (Freudenthal) and so is the loop map. -/
theorem isNConnected_g : g.IsNConnected 3 :=
  isNConnected_loopJ.comp (LoopCup.isNConnected_mooreSuspension 0 (j := 1) le_rfl)

/-- `g` on the standard sphere of mathlib's `TopCat`. -/
def gT : TopCat.sphere.{0} 2 ⟶ TopCat.of L :=
  TopCat.ofHom (g.comp ⟨ULift.down, continuous_uliftDown⟩)

/-- `gT`, the map `g` on TauCeti's sphere, is `3`-connected like `g`. -/
theorem isNConnected_gT : (gT.hom).IsNConnected 3 :=
  (Homeomorph.ulift.isWeakHomotopyEquivalence.isNConnected_comp_iff').2 isNConnected_g

/-- The extension of `g` over `CP²`. -/
def phi₂ : C(ComplexProjectiveSpace 2, L) :=
  (exists_extension 1 (subsingleton_pi_L 3 (by omega))
    (g.comp ComplexProjectiveSpace.homeomorphSphere2.toContinuousMap)).choose

/-- **The map `φ : CP³ → L`**, extending `g` on `CP¹ ≅ S²`. -/
def phi : C(ComplexProjectiveSpace 3, L) :=
  (exists_extension 2 (subsingleton_pi_L 5 (by omega)) phi₂).choose

/-- The inclusion `CP¹ → CP³`. -/
abbrev incl₁₃ : C(ComplexProjectiveSpace 1, ComplexProjectiveSpace 3) :=
  (ComplexProjectiveSpace.inclusion 2).comp (ComplexProjectiveSpace.inclusion 1)

/-- `φ` restricted to `CP¹` is `g`, through `CP¹ ≃ S²`. -/
theorem phi_comp_incl₁₃ :
    phi.comp incl₁₃ = g.comp ComplexProjectiveSpace.homeomorphSphere2.toContinuousMap := by
  have h₃ : phi.comp (ComplexProjectiveSpace.inclusion 2) = phi₂ :=
    (exists_extension 2 (subsingleton_pi_L 5 (by omega)) phi₂).choose_spec
  have h₂ : phi₂.comp (ComplexProjectiveSpace.inclusion 1) =
      g.comp ComplexProjectiveSpace.homeomorphSphere2.toContinuousMap :=
    (exists_extension 1 (subsingleton_pi_L 3 (by omega)) _).choose_spec
  rw [← ContinuousMap.comp_assoc, h₃, h₂]

/-- **`φ : CP³ → L` is `6`-connected.** Away from degree two both sides have no homotopy in the
range (`subsingleton_pi_projective`, `subsingleton_pi_L`). In degree two, `φ` restricted to `CP¹`
is `g` up to a homeomorphism, and both `g` and `CP¹ → CP³` are bijective on `π₂`. -/
theorem isNConnected_phi : phi.IsNConnected 6 := by
  refine ⟨fun y ↦ ⟨incl₁₃ (ComplexProjectiveSpace.homeomorphSphere2.symm (Classical.arbitrary _)),
    PathConnectedSpace.joined _ _⟩, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
  · by_cases h2 : k = 2
    · subst h2
      exact (bijective_two x).1
    · have := subsingleton_pi_projective k h2 (by omega) x
      exact fun a b _ ↦ Subsingleton.elim a b
  · by_cases h2 : k = 2
    · subst h2
      exact (bijective_two x).2
    · have := subsingleton_pi_L k h2 (phi x)
      exact fun b ↦ ⟨default, Subsingleton.elim _ _⟩
where
  bijective_two (x : ComplexProjectiveSpace 3) :
      Function.Bijective (HomotopyGroup.map (N := Fin 2) phi (rfl : phi x = phi x)) := by
    let e := ComplexProjectiveSpace.homeomorphSphere2
    let p : ComplexProjectiveSpace 1 := e.symm (Classical.arbitrary _)
    refine (phi.bijective_map_iff_of_path (PathConnectedSpace.somePath (incl₁₃ p) x)).1 ?_
    have hi : (incl₁₃).IsNConnected 3 :=
      ((ComplexProjectiveSpace.isNConnected_inclusion 2).mono (by omega)).comp
        (ComplexProjectiveSpace.isNConnected_inclusion 1)
    have he : e.toContinuousMap.IsNConnected 3 :=
      e.isWeakHomotopyEquivalence.isNConnected 3
    have hc : (phi.comp incl₁₃).IsNConnected 3 := by
      rw [phi_comp_incl₁₃]
      exact isNConnected_g.comp he
    have h₁ : Function.Bijective (HomotopyGroup.map (N := Fin 2) (phi.comp incl₁₃)
        (rfl : (phi.comp incl₁₃) p = _)) :=
      ⟨hc.injective 2 (by omega) p, hc.surjective 2 (by omega) p⟩
    have h₂ : Function.Bijective (HomotopyGroup.map (N := Fin 2) incl₁₃
        (rfl : incl₁₃ p = incl₁₃ p)) :=
      ⟨hi.injective 2 (by omega) p, hi.surjective 2 (by omega) p⟩
    have hcomp : HomotopyGroup.map (N := Fin 2) (phi.comp incl₁₃) (rfl : (phi.comp incl₁₃) p = _) =
        HomotopyGroup.map phi rfl ∘ HomotopyGroup.map incl₁₃ rfl :=
      funext fun a ↦ (HomotopyGroup.map_comp_apply phi rfl incl₁₃ rfl a).symm
    rw [hcomp] at h₁
    exact (Function.Bijective.of_comp_iff _ h₂).1 h₁

/-- `φ` restricted to `CP²` is `5`-connected. -/
theorem isNConnected_phi₂' : (phi.comp (ComplexProjectiveSpace.inclusion 2)).IsNConnected 5 :=
  (isNConnected_phi.mono (by omega)).comp (ComplexProjectiveSpace.isNConnected_inclusion 2)

end Loops

/-! ### Homology and cohomology of the loops -/

section Classes

open CoverModel LoopCup

/-- `g_*[S²] ∈ H₂(L; 𝔽₂)`. -/
abbrev sigma₂ : Hom' (ZMod 2) (1 + 1) (TopCat.of L) :=
  ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj (𝟙_ _)).map gT
    (singularHomologyTopCatSphereGenerator (ZMod 2) 1)

/-- `gT` is an isomorphism on `H₂(-; 𝔽₂)`, being `3`-connected. -/
theorem isIso_gT_two :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj (𝟙_ _)).map gT) :=
  isNConnected_gT.isIso_singularHomologyMap (R := ZMod 2) (m := 1 + 1) (by omega)

/-- `g_*[S²] ≠ 0`: `g` is an isomorphism on `H₂` and `[S²] ≠ 0`. -/
theorem sigma₂_ne_zero : sigma₂ ≠ 0 := by
  have := isIso_gT_two
  intro h
  have h₁ : singularHomologyTopCatSphereGenerator (ZMod 2) 1 = 0 :=
    (ConcreteCategory.bijective_of_isIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2))
      (1 + 1)).obj (𝟙_ _)).map gT)).1 (h.trans (map_zero _).symm)
  have h₂ := singularHomologyTopCatSphereGeneratorCoord_singularHomologyTopCatSphereGenerator
    (ZMod 2) 1
  rw [h₁, map_zero] at h₂
  exact zero_ne_one h₂

/-- **`H₂(L; 𝔽₂)` is spanned by `g_*[S²]`.** -/
theorem eq_smul_sigma₂ (ξ : Hom' (ZMod 2) (1 + 1) (TopCat.of L)) :
    ∃ c : ZMod 2, ξ = c • sigma₂ := by
  have := isIso_gT_two
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (((singularHomologyFunctor
    (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj (𝟙_ _)).map gT)).2 ξ
  obtain ⟨c, rfl⟩ := exists_eq_smul_singularHomologyTopCatSphereGenerator (ZMod 2) 1 w
  exact ⟨c, map_smul _ c _⟩

/-- **`H₆(L; 𝔽₂)` is spanned by one class**: `φ : CP³ → L` is `6`-connected, so it is onto in
`H₆`, and `H₆(CP³; 𝔽₂) ≅ 𝔽₂` (TauCeti). -/
theorem exists_eq_smul_six :
    ∃ v : Hom' (ZMod 2) 6 (TopCat.of L), ∀ ξ : Hom' (ZMod 2) 6 (TopCat.of L),
      ∃ c : ZMod 2, ξ = c • v := by
  let φ₆ := ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 6).obj
    (𝟙_ (ModuleCat.{0} (ZMod 2)))).map (TopCat.ofHom phi)
  have hφ : Epi φ₆ := isNConnected_phi.epi_singularHomologyMap (R := ZMod 2) (m := 6) le_rfl
  let e : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 6).obj
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj (TopCat.of (ComplexProjectiveSpace 3)) ≅
        𝟙_ (ModuleCat.{0} (ZMod 2)) :=
    ComplexProjectiveSpace.singularHomologyIso (n := 3) (A := ModuleCat.{0} (ZMod 2))
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (i := 3) le_rfl
  refine ⟨φ₆ (e.inv (1 : ZMod 2)), fun ξ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective φ₆).1 hφ ξ
  refine ⟨e.hom w, ?_⟩
  have hw : w = e.hom w • e.inv (1 : ZMod 2) := by
    have h₁ : e.inv (e.hom w) = w := ConcreteCategory.congr_hom e.hom_inv_id w
    conv_lhs => rw [← h₁]
    rw [← map_smul]
    congr 1
    exact (mul_one _).symm
  conv_lhs => rw [hw]
  exact map_smul φ₆.hom _ _

/-- `x(g_*[S²])`, the value of a class of degree two on `g_*[S²]`. -/
abbrev valueOnSigma (x : ProjectivePlane.Coh (ZMod 2) (TopCat.of L) (1 + 1)) : ZMod 2 :=
  ((TopCat.of L).singularKronecker (ZMod 2) (1 + 1) x).hom sigma₂

/-- There is a class `x ∈ H²(L; 𝔽₂)` with `x(g_*[S²]) ≠ 0`: over a field the Kronecker map is
onto the dual, and `g_*[S²] ≠ 0`. -/
theorem exists_valueOnSigma_ne_zero :
    ∃ x : ProjectivePlane.Coh (ZMod 2) (TopCat.of L) (1 + 1), valueOnSigma x ≠ 0 := by
  have : Injective (𝟙_ (ModuleCat.{0} (ZMod 2))) :=
    ModuleCat.injective_of_isSemisimpleRing (ZMod 2) _
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) sigma₂_ne_zero
  obtain ⟨x, hx⟩ := ((TopCat.of L).singularKronecker_bijective (ZMod 2) (1 + 1)).2
    (ModuleCat.ofHom f)
  refine ⟨x, ?_⟩
  rw [valueOnSigma, hx]
  exact hf

/-- **`x ⌣ x ≠ 0` for a class `x ∈ H²(L; 𝔽₂)` with `x(g_*[S²]) ≠ 0`**: `φ` restricted to `CP²` is
`5`-connected, so it pulls `x` back to a nonzero class of `H²(CP²; 𝔽₂)`, whose square is not zero
(`ProjectivePlane.singularCup_self_ne_zero`). -/
theorem cup_self_ne_zero (x : ProjectivePlane.Coh (ZMod 2) (TopCat.of L) (1 + 1))
    (hx : valueOnSigma x ≠ 0) :
    ProjectivePlane.cup (ZMod 2) (TopCat.of L) 2 2 4 rfl x x ≠ 0 := by
  let ψ := phi.comp (ComplexProjectiveSpace.inclusion 2)
  have hψ := isIso_singularCohomologyMap_of_lt ψ isNConnected_phi₂'
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (by rw [valueOnSigma, map_zero]; rfl)
  have h₁ : TopCat.singularCohomologyMap (TopCat.ofHom ψ) 2 x ≠ 0 := by
    intro h
    have := hψ 2 (by omega)
    exact hx0 ((ConcreteCategory.bijective_of_isIso
      (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom ψ) 2)).1 (h.trans (map_zero _).symm))
  intro h
  refine ProjectivePlane.singularCup_self_ne_zero (ZMod 2) _ h₁ ?_
  exact (TopCat.singularCup_naturality (TopCat.ofHom ψ) (ZMod 2) _ _ 2 2 4 rfl x x).trans
    ((congrArg _ h).trans (map_zero _))
where
  isIso_singularCohomologyMap_of_lt (ψ : C(ComplexProjectiveSpace 2, L))
      (hψ : ψ.IsNConnected 5) (m : ℕ) (hm : m < 5) :
      IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom ψ) m) :=
    hψ.isIso_singularCohomologyMap (ZMod 2) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) hm

end Classes

/-! ### The cube on a product with the sphere -/

section Cube

variable {X Y : TopCat.{0}} (ρ : TopCat.sphere.{0} (1 + 1) ⊗ Y ⟶ X)

/-- The two components `(b, c) ∈ H²(Y) × H⁰(Y)` of `ρ^* x` on `S² × Y`: the restriction to the
slice through the base point and the slant product with `[S²]`. -/
abbrev slantPair (x : X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (0 + (1 + 1))) :=
  TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{0} (ZMod 2))) Y (sphereBasePoint 1)
    0
    (TopCat.singularCohomologyMap ρ (0 + (1 + 1)) x)

/-- **The cube on a product with `S²`, modulo two.** For `ρ : S² × Y → X`, a class `x` of
degree two on `X` with `ρ^* x = pr₂^* b + pr₁^* θ ⌣ pr₂^* c` (`slantPair`), and a class `z` of
degree four on a path-connected `Y`:
`⟨(x ⌣ x) ⌣ x, ρ_*([S²] × z)⟩ = c(y₀) ⟨(b ⌣ b) ⌣ 1, z⟩`.

Proof: by naturality the left side is the value on `z` of the slant product of
`(ρ^* x ⌣ ρ^* x) ⌣ ρ^* x` with `[S²]`. By TauCeti's product formula the slant parts of
`ρ^* x ⌣ ρ^* x` and of the cube are `2 b ⌣ c = 0` and `0 ⌣ b ± (b ⌣ b) ⌣ c`, the sign is `+`, and
`c = c(y₀) · 1` on a path-connected space. -/
theorem kronecker_cube [PathConnectedSpace Y] (y₀ : Y)
    (x : X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (0 + (1 + 1)))
    (z : LoopCup.Hom' (ZMod 2) (0 + 0 + (1 + 1) + 0 + (1 + 1)) Y) :
    X.singularKronecker (ZMod 2) (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1))
        (X.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + 0 + (1 + 1) + (1 + 1)) (0 + (1 + 1))
          (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1)) (by omega)
          (X.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + (1 + 1)) (0 + (1 + 1))
            (0 + 0 + (1 + 1) + (1 + 1)) (by omega) x x) x)
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2))
          (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1))).obj (𝟙_ _)).map ρ
          (TopCat.singularHomologyCrossBilinear (ZMod 2) _ _ (1 + 1)
            (0 + 0 + (1 + 1) + 0 + (1 + 1)) (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1)) (by omega)
            (singularHomologyTopCatSphereGenerator (ZMod 2) 1) z)) =
      singularCohomologyZeroEval y₀ (slantPair ρ x).2 •
        Y.singularKronecker (ZMod 2) (0 + 0 + (1 + 1) + 0 + (1 + 1))
          (Y.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + 0 + (1 + 1) + (1 + 1)) 0
            (0 + 0 + (1 + 1) + 0 + (1 + 1)) (by omega)
            (Y.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + (1 + 1)) (0 + (1 + 1))
              (0 + 0 + (1 + 1) + (1 + 1)) (by omega) (slantPair ρ x).1 (slantPair ρ x).1)
            Y.singularCohomologyZeroOne) z := by
  let x' := TopCat.singularCohomologyMap ρ (0 + (1 + 1)) x
  let Φ₀ := TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{0} (ZMod 2))) Y
    (sphereBasePoint 1) 0
  let Φ₂ := TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{0} (ZMod 2))) Y
    (sphereBasePoint 1) (0 + 0 + (1 + 1))
  let sq := (TopCat.sphere.{0} (1 + 1) ⊗ Y).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom
    (0 + (1 + 1)) (0 + (1 + 1)) (0 + 0 + (1 + 1) + (1 + 1)) (by omega) x' x'
  -- the slant parts of the square and of the cube
  have k₁ := TopCat.singularCohomologySphereProdSlantEquiv_singularCup_self (k := ZMod 2) Y
    (sphereBasePoint 1) (p := 0) (by decide) x'
  have k₂ := TopCat.singularCohomologySphereProdSlantEquiv_singularCup (k := ZMod 2) (Y := Y)
    (sphereBasePoint 1) (0 + 0 + (1 + 1)) 0 (Φ₂ sq) (Φ₀ x')
  rw [show Φ₂.symm (Φ₂ sq) = sq from Φ₂.symm_apply_apply sq,
    show Φ₀.symm (Φ₀ x') = x' from Φ₀.symm_apply_apply x'] at k₂
  have k₃ := congrArg Prod.snd k₂
  rw [TopCat.singularCohomologySphereProdSlantEquiv_apply] at k₃
  -- move to `S² × Y`
  have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality ρ (ZMod 2)
    (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1)) (X.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom
      (0 + 0 + (1 + 1) + (1 + 1)) (0 + (1 + 1)) (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1))
      (by omega) (X.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + (1 + 1)) (0 + (1 + 1))
        (0 + 0 + (1 + 1) + (1 + 1)) (by omega) x x) x))
    (TopCat.singularHomologyCrossBilinear (ZMod 2) _ _ (1 + 1) (0 + 0 + (1 + 1) + 0 + (1 + 1))
      (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1)) (by omega)
      (singularHomologyTopCatSphereGenerator (ZMod 2) 1) z)
  rw [← TopCat.singularCup_naturality, ← TopCat.singularCup_naturality] at n₁
  refine n₁.symm.trans ?_
  have e := TopCat.singularKronecker_singularSlant (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.sphere.{0} (1 + 1)) Y
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom (1 + 1) (0 + 0 + (1 + 1) + 0 + (1 + 1))
    (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1)) (by omega)
    (singularHomologyTopCatSphereGenerator (ZMod 2) 1)
    ((TopCat.sphere.{0} (1 + 1) ⊗ Y).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom
      (0 + 0 + (1 + 1) + (1 + 1)) (0 + (1 + 1)) (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1))
      (by omega) sq x') z
  refine e.symm.trans ?_
  refine (congrArg (fun w ↦ (Y.singularKronecker (R := 𝟙_ (ModuleCat (ZMod 2)))
    (M := 𝟙_ (ModuleCat (ZMod 2))) (ZMod 2) (0 + 0 + (1 + 1) + 0 + (1 + 1)) w).hom z) k₃).trans ?_
  rw [k₁]
  dsimp only
  rw [show (2 : ZMod 2) = 0 from rfl, zero_smul, map_zero, LinearMap.zero_apply,
    @zero_add (Y.singularCohomology (𝟙_ (ModuleCat (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat (ZMod 2)))
      (0 + 0 + (1 + 1) + 0 + (1 + 1))) _,
    show ((-1 : ℤ) ^ ((1 + 1) * (0 + 0 + (1 + 1) + (1 + 1)))) = 1 by norm_num, one_smul]
  conv_lhs => rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne y₀ (Φ₀ x').2]
  rw [map_smul, map_smul]
  rfl

end Cube

/-! ### The two components of `x` on `S² × L` -/

section Specialize

open CoverModel LoopCup

/-- `ρ : S² × L → L`, `(s, z) ↦ z · g(s)`. -/
abbrev ρL : TopCat.sphere.{0} (1 + 1) ⊗ TopCat.of L ⟶ TopCat.of L := mulBy gT

/-- **The slice component of `ρ^* x` is `x`**: it is the pull-back of `x` along
`z ↦ z · g(s₀)`, which is homotopic to the identity since `L` is path connected; over a field
a class is determined by its values (Kronecker), and homotopic maps agree on homology. -/
theorem slantPair_fst (x : ProjectivePlane.Coh (ZMod 2) (TopCat.of L) (0 + (1 + 1))) :
    (slantPair ρL x).1 = x := by
  let r : TopCat.of L ⟶ TopCat.of L := CartesianMonoidalCategory.lift
    (TopCat.ofHom (ContinuousMap.const _ (sphereBasePoint 1))) (𝟙 _) ≫ ρL
  have h₁ : (slantPair ρL x).1 = TopCat.singularCohomologyMap r (0 + (1 + 1)) x := by
    rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    dsimp only [slantPair]
    rw [TopCat.singularCohomologySphereProdSlantEquiv_apply]
    exact TopCat.singularSlant_singularHomology₀Section _ _ _ _ _ _ _ (fun s ↦ by simp) _
  rw [h₁]
  have hr (z : L) : r z = z * gT (sphereBasePoint 1) := rfl
  obtain ⟨γ⟩ : Joined (gT (sphereBasePoint 1)) (1 : L) := PathConnectedSpace.joined _ _
  have H : r.hom.Homotopic (ContinuousMap.id L) :=
    ⟨{ toFun := fun p ↦ p.2 * γ p.1
       continuous_toFun := by fun_prop
       map_zero_left := fun z ↦ by simp [hr]
       map_one_left := fun z ↦ by simp }⟩
  have hH : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (0 + (1 + 1))).obj
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).map r = 𝟙 _ := by
    have := ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (0 + (1 + 1)) H
    rw [TopCat.ofHom_hom] at this
    rw [this, show TopCat.ofHom (ContinuousMap.id L) = 𝟙 (TopCat.of L) from rfl,
      CategoryTheory.Functor.map_id]
  have : Injective (𝟙_ (ModuleCat.{0} (ZMod 2))) :=
    ModuleCat.injective_of_isSemisimpleRing (ZMod 2) _
  refine ((TopCat.of L).singularKronecker_bijective (ZMod 2) (0 + (1 + 1))).1 ?_
  rw [TopCat.singularKronecker_naturality]
  rw [hH, Category.id_comp]

/-- **The slant component of `ρ^* x` is the constant `x(g_*[S²])`**: its value at the unit loop
is the value of `ρ^* x` on `[S²] × [1] = (s ↦ (s, 1))_*[S²]`, and `ρ(s, 1) = g(s)`. -/
theorem eval_slantPair_snd (x : ProjectivePlane.Coh (ZMod 2) (TopCat.of L) (0 + (1 + 1))) :
    singularCohomologyZeroEval (1 : L) (slantPair ρL x).2 = valueOnSigma x := by
  rw [singularCohomologyZeroEval_apply]
  dsimp only [slantPair]
  rw [TopCat.singularCohomologySphereProdSlantEquiv_apply]
  rw [ConcreteCategory.comp_apply, TopCat.singularKronecker_singularSlant]
  let S2 := TopCat.sphere.{0} (1 + 1)
  let U₁ := 𝟙_ (ModuleCat.{0} (ZMod 2))
  let gen := singularHomologyTopCatSphereGenerator (ZMod 2) 1
  let i₁ : S2 ⟶ S2 ⊗ TopCat.of L :=
    CartesianMonoidalCategory.lift (𝟙 S2) (TopCat.ofHom (ContinuousMap.const S2 (1 : L)))
  change ((S2 ⊗ TopCat.of L).singularKronecker (ZMod 2) (1 + 1)
      (TopCat.singularCohomologyMap ρL (1 + 1) x)).hom
    ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).map (λ_ U₁).hom).app _)
      ((S2.singularHomologyCross (TopCat.of L) U₁ U₁ (1 + 1) 0 (1 + 1) (add_zero _))
        (gen ⊗ₜ (singularHomology₀Section U₁ (1 : L)).hom 1))) = valueOnSigma x
  -- the cross product with the class of the unit loop
  have hc := ConcreteCategory.congr_hom (TopCat.singularHomology₀Section_singularHomologyCross
    S2 (TopCat.of L) U₁ U₁ (1 + 1) (1 : L) (𝟙 _)) gen
  simp only [ConcreteCategory.comp_apply, Category.id_comp] at hc
  rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at hc
  rw [hc]
  -- the coefficient maps cancel
  have hnat := ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).map (λ_ U₁).hom).naturality i₁)
    ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).map
      ((ρ_ U₁).inv ≫ U₁ ◁ 𝟙 _)).app S2) gen)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  refine (congrArg (ModuleCat.Hom.hom _) hnat).trans ?_
  have hcoef : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).map (λ_ U₁).hom).app S2)
      ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).map
        ((ρ_ U₁).inv ≫ U₁ ◁ 𝟙 _)).app S2) gen) = gen := by
    have hu : (ρ_ U₁).inv ≫ (λ_ U₁).hom = 𝟙 _ := by
      simp only [U₁]
      rw [unitors_equal, Iso.inv_hom_id]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, hu,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
    rfl
  rw [hcoef]
  -- Kronecker naturality and `ρ(s, 1) = g(s)`
  have hk := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality ρL (ZMod 2) (1 + 1) x)
    ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj U₁).map i₁) gen)
  have hg : i₁ ≫ ρL = gT := ConcreteCategory.hom_ext _ _ fun s ↦ one_mul (gT s : L)
  have hm : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj U₁).map ρL)
      ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj U₁).map i₁) gen) =
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (1 + 1)).obj U₁).map gT) gen := by
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hg]
  rw [hk, ConcreteCategory.comp_apply, hm]

/-- **A product with `g_*[S²]` that is not zero**: there is `ζ ∈ H₄(L; 𝔽₂)` with
`ζ · g_*[S²] ≠ 0`. Take `x ∈ H²(L; 𝔽₂)` with `x(g_*[S²]) ≠ 0` and `ζ` with `(x ⌣ x)(ζ) ≠ 0`
(`cup_self_ne_zero`); then `(x ⌣ x ⌣ x)(ζ · g_*[S²]) = x(g_*[S²]) (x ⌣ x)(ζ) ≠ 0`
(`kronecker_cube`, `slantPair_fst`, `eval_slantPair_snd`). -/
theorem exists_pontryaginMul_ne_zero :
    ∃ ζ : Hom' (ZMod 2) (0 + 0 + (1 + 1) + 0 + (1 + 1)) (TopCat.of L),
      TopCat.pontryaginMul (ZMod 2) (TopCat.of L) (0 + 0 + (1 + 1) + 0 + (1 + 1)) (1 + 1)
        (0 + 0 + (1 + 1) + 0 + (1 + 1) + (1 + 1)) rfl ζ sigma₂ ≠ 0 := by
  have : Injective (𝟙_ (ModuleCat.{0} (ZMod 2))) :=
    ModuleCat.injective_of_isSemisimpleRing (ZMod 2) _
  obtain ⟨x, hx⟩ := exists_valueOnSigma_ne_zero
  let sq := (TopCat.of L).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + (1 + 1)) (0 + (1 + 1))
    (0 + 0 + (1 + 1) + (1 + 1)) (by omega) x x
  have hsq : (TopCat.of L).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + 0 + (1 + 1) + (1 + 1)) 0
      (0 + 0 + (1 + 1) + 0 + (1 + 1)) (by omega) sq
      (TopCat.of L).singularCohomologyZeroOne ≠ 0 := by
    have hu : (TopCat.of L).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + 0 + (1 + 1) + (1 + 1)) 0
        (0 + 0 + (1 + 1) + 0 + (1 + 1)) (by omega) sq
        (TopCat.of L).singularCohomologyZeroOne = sq :=
      (TopCat.of L).singularCup_singularCohomologyZeroOne_right (p := 0 + 0 + (1 + 1) + (1 + 1))
        rfl sq
    rw [hu]
    exact cup_self_ne_zero x hx
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ((TopCat.of L).singularKronecker (ZMod 2) (0 + 0 + (1 + 1) + 0 + (1 + 1))
      ((TopCat.of L).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom (0 + 0 + (1 + 1) + (1 + 1)) 0
        (0 + 0 + (1 + 1) + 0 + (1 + 1)) (by omega) sq
        (TopCat.of L).singularCohomologyZeroOne)).hom ζ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hsq (((TopCat.of L).singularKronecker_bijective (ZMod 2) _).1 ?_)
    rw [map_zero]
    ext ζ
    exact h ζ
  refine ⟨ζ, fun h0 ↦ ?_⟩
  have hc := kronecker_cube ρL (1 : L) x ζ
  rw [eval_slantPair_snd, slantPair_fst] at hc
  have hp := pontryaginMul_map_right (ZMod 2) gT (p := 1 + 1)
    (q := 0 + 0 + (1 + 1) + 0 + (1 + 1)) rfl (singularHomologyTopCatSphereGenerator (ZMod 2) 1) ζ
  rw [show ((-1 : ℤ) ^ ((1 + 1) * (0 + 0 + (1 + 1) + 0 + (1 + 1)))) = 1 by norm_num, one_smul] at hp
  rw [← hp, h0, map_zero] at hc
  exact mul_ne_zero hx hζ hc.symm

end Specialize

/-! ### `π₅(S³) ≠ 0` -/

section Assembly

open CoverModel CoverHomology LoopCup SuspensionKernel

attribute [local instance] CoverModel.s3CWComplex CoverModel.kCWComplex

/-- **`H₃(L; 𝔽₂) = 0`**: `φ : CP³ → L` is an isomorphism on `H₃`, and `CP³` has no odd homology. -/
theorem isZero_homology_three : IsZero (Hom' (ZMod 2) 3 (TopCat.of L)) := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).map (TopCat.ofHom phi)) :=
    isNConnected_phi.isIso_singularHomologyMap (R := ZMod 2) (m := 3) (by omega)
  exact (ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 3)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (k := 3) ⟨1, rfl⟩).of_iso
      (asIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).map (TopCat.ofHom phi))).symm

/-- The model has no homology in degrees `1` to `3`: it is homotopy equivalent to the
`3`-connected cover of `S³` (Hurewicz). -/
theorem isZero_homology_model (n : ℕ) (hn₀ : n ≠ 0) (hn : n ≤ 3) :
    IsZero (((normalizedCubicalChainComplex (ZMod 2)).obj (TopCat.of model)).homology n) := by
  have hc : IsZero (Hom' (ZMod 2) n (nConnectedCover 3 S3 pole)) :=
    isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (n := 4)
      (x := nConnectedCoverBasepoint 3 S3 pole)
      (fun k hk ↦ subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace 3 S3 pole _
        (by omega))
      (ZMod 2) hn₀ (by omega)
  have hw := ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence modelHomotopyEquiv
  have := hw.isIso_singularHomologyMap (R := ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n
  exact (hc.of_iso (asIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
    (𝟙_ _)).map (TopCat.ofHom modelHomotopyEquiv.toFun)))).of_iso
      (singularCubicalHomologyIso (ZMod 2) (TopCat.of model) n).symm

/-- The boundary loops `y_j` of the `3`-cells of `K`, a cycle of degree two of `L`. -/
abbrev y (c : cell (univ : Set K) (1 + 1 + 1)) :
    ((normalizedCubicalChainComplex (ZMod 2)).obj (TopCat.of L)).cycles (1 + 1) :=
  MoorePathPullback.boundaryLoopCycle (fun _ hd ↦ cellCube_of_mem_boundary skeletonLT_three c hd)
    (tau c) (source_tau c) (target_tau c) (ZMod 2)

/-- The class of `y_j` in singular homology. -/
abbrev clsY (c : cell (univ : Set K) (1 + 1 + 1)) : Hom' (ZMod 2) (1 + 1) (TopCat.of L) :=
  (singularCubicalHomologyIso (ZMod 2) (TopCat.of L) (1 + 1)).inv
    (((normalizedCubicalChainComplex (ZMod 2)).obj (TopCat.of L)).homologyπ (1 + 1) (y c))

/-- **Some boundary loop `y_j` is not null-homologous**: the model has no `H₂`, so every class of
`H₂(L; 𝔽₂)` is a sum of products `z · y_j` with `z` of degree zero
(`CoverHomology.mem_boundaryLoopProducts_of_isZero`); if all `y_j` were null-homologous,
`H₂(L; 𝔽₂)` would vanish, but `g_*[S²] ≠ 0`. -/
theorem exists_clsY_ne_zero : ∃ c, clsY c ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hspan := mem_boundaryLoopProducts_of_isZero (ZMod 2) skeletonLT_three tau source_tau
    target_tau 0 (by
      rw [show skel (univ : Set K) 1 = range j from skeletonLT_four]
      exact isZero_homology_model (0 + (1 + 1)) (by omega) (by omega))
  have hker : boundaryLoopProducts (fun c _ hd ↦ cellCube_of_mem_boundary skeletonLT_three c hd)
      tau source_tau target_tau (ZMod 2) 0 ≤
        LinearMap.ker
          (singularCubicalHomologyIso (ZMod 2) (TopCat.of L) (0 + (1 + 1))).inv.hom := by
    refine Submodule.span_le.2 ?_
    rintro _ hg
    obtain ⟨c, z, rfl⟩ := Set.mem_iUnion.1 hg
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have := homologyπ_mulCycles (ZMod 2) (G := L) z (y c)
    rw [this]
    rw [show (singularCubicalHomologyIso (ZMod 2) (TopCat.of L) (1 + 1)).inv
      (((normalizedCubicalChainComplex (ZMod 2)).obj (TopCat.of L)).homologyπ (1 + 1) (y c)) = 0
        from h c]
    exact (TopCat.pontryaginMul (ZMod 2) (TopCat.of L) 0 (1 + 1) (0 + (1 + 1)) rfl _).map_zero
  apply sigma₂_ne_zero
  have h₁ := hker (hspan ((singularCubicalHomologyIso (ZMod 2) (TopCat.of L) (0 + (1 + 1))).hom
    sigma₂))
  rw [LinearMap.mem_ker] at h₁
  exact (Iso.hom_inv_id_apply _ sigma₂).symm.trans h₁

/-- If `u = b • v` and `w = a • v` with `a ≠ 0`, then `u = (b / a) • w`. -/
private theorem smul_aux {M : Type} [AddCommGroup M] [Module (ZMod 2) M] {u w v : M}
    {a b : ZMod 2} (ha0 : a ≠ 0) (hu : u = b • v) (hw : w = a • v) : u = (b * a⁻¹) • w := by
  rw [hu, hw, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]

/-- **The products with the boundary loop span `H₆(L; 𝔽₂)`.** A boundary loop `y_j` which is not
null-homologous is homologous to `g` (`H₂(L; 𝔽₂)` has one nonzero class), so some product
`z · y_j` is not zero (`exists_pontryaginMul_ne_zero`), and `H₆(L; 𝔽₂)` is spanned by one class
(`exists_eq_smul_six`). -/
theorem productsSix_eq_top : productsSix = ⊤ := by
  obtain ⟨c, hc⟩ := exists_clsY_ne_zero
  have hcs : clsY c = sigma₂ := by
    obtain ⟨a, ha⟩ := eq_smul_sigma₂ (clsY c)
    rw [ha]
    fin_cases a
    · exact absurd (ha.trans (zero_smul _ _)) hc
    · exact one_smul _ _
  obtain ⟨ζ, hζ⟩ := exists_pontryaginMul_ne_zero
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (((normalizedCubicalChainComplex (ZMod 2)).obj
    (TopCat.of L)).homologyπ (3 + 1))).1 inferInstance
      ((singularCubicalHomologyIso (ZMod 2) (TopCat.of L) (3 + 1)).hom ζ)
  let G := (((normalizedCubicalChainComplex (ZMod 2)).obj (TopCat.of L)).homologyπ
    (3 + 1 + (1 + 1))).hom (NormalizedCubicalChain.mulCycles (ZMod 2) z (y c))
  have hG : G ∈ productsSix := Submodule.subset_span (Set.mem_iUnion.2 ⟨c, z, rfl⟩)
  let iso := singularCubicalHomologyIso (ZMod 2) (TopCat.of L) (3 + 1 + (1 + 1))
  have hGv : iso.inv G = TopCat.pontryaginMul (ZMod 2) (TopCat.of L) (3 + 1) (1 + 1)
      (3 + 1 + (1 + 1)) rfl ζ sigma₂ := by
    have := homologyπ_mulCycles (ZMod 2) (G := L) z (y c)
    rw [this, hz, ← hcs]
    exact congrArg (fun t ↦ TopCat.pontryaginMul (ZMod 2) (TopCat.of L) (3 + 1) (1 + 1)
      (3 + 1 + (1 + 1)) rfl t (clsY c)) (Iso.hom_inv_id_apply _ ζ)
  have hne : iso.inv G ≠ 0 := by
    rw [hGv]
    exact hζ
  obtain ⟨v, hv⟩ := exists_eq_smul_six
  obtain ⟨a, ha⟩ := hv (iso.inv G)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hne (ha.trans (zero_smul _ _))
  refine eq_top_iff.2 fun ξ _ ↦ ?_
  obtain ⟨b, hb⟩ := hv (iso.inv ξ)
  have hξ : ξ = (b * a⁻¹) • G := by
    apply (ConcreteCategory.bijective_of_isIso iso.inv).1
    rw [map_smul]
    exact smul_aux ha0 hb ha
  rw [hξ]
  exact Submodule.smul_mem _ _ hG

/-- **`π₅(S³) ≠ 0`.** -/
theorem not_subsingleton_spherePi_three_five : ¬ Subsingleton (SpherePi 3 5) :=
  not_subsingleton_spherePi_three_five_of isZero_homology_three productsSix_eq_top

end Assembly

end AtlasOfSpheres.CoverProducts
