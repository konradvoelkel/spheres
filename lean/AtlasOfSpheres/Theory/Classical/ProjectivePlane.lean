module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Inclusion
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.AlgebraicTopology.Sphere.PointedMap
public import TauCeti.Topology.CWComplex.Classical.Extension

/-!
# The square on the complex projective plane

A map `CP¹ → X` into a space whose `π₃` vanishes extends over `CP²`. The square of a nonzero class
of `H²(CP²; k)`, `k` a field, is nonzero (Poincaré duality). So a class `x ∈ H²(X; k)` with
`x ⌣ x = 0` restricts to zero on every `CP¹ → X`
(`AtlasOfSpheres.ProjectivePlane.map_eq_zero_of_singularCup_self_eq_zero`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Metric Set Topology
  Topology.RelCWComplex Module

namespace AtlasOfSpheres.ProjectivePlane

/-- `Hᵈ(X; k)` in the form on which the cup product is defined. -/
abbrev Coh (k : Type) [CommRing k] (X : TopCat.{0}) (d : ℕ) :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) d

/-- The cup product of `Hᵖ(X; k)` and `H^q(X; k)`. -/
abbrev cup (k : Type) [CommRing k] (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n) :=
  X.singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (λ_ (𝟙_ (ModuleCat.{0} k))).hom p q n h

variable (k : Type) [Field k]

/-- *The square of a nonzero class of `H²(CP²; k)` is nonzero*, by Poincaré duality. -/
theorem singularCup_self_ne_zero (u : Coh k (TopCat.of (ComplexProjectiveSpace 2)) 2)
    (hu : u ≠ 0) : cup k (TopCat.of (ComplexProjectiveSpace 2)) 2 2 4 rfl u u ≠ 0 := by
  have hd : finrank ℝ (Fin 2 → ℂ) = 4 := by
    rw [finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := ComplexProjectiveSpace 2) (E := Fin 2 → ℂ) hd
  have hnd := (o.nondegenerate_singularCupPairing_fundamentalClassOver hd (k := k)
    (p := 2) (q := 2) rfl).1
  have hr : finrank k (Coh k (TopCat.of (ComplexProjectiveSpace 2)) 2) = 1 :=
    (ComplexProjectiveSpace.finrank_singularCohomology (n := 2) k 2).trans (by norm_num)
  intro h0
  refine hu (hnd u fun v ↦ ?_)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).1 hr v
  rw [map_smul, TopCat.singularCupPairing_apply]
  have : (TopCat.of (ComplexProjectiveSpace 2)).singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
      (λ_ (𝟙_ (ModuleCat.{0} k))).hom 2 2 4 rfl u u = 0 := h0
  rw [this]
  simp

/-- A map from the unit sphere of `ℝ⁴` with the maximum norm is null-homotopic when `π₃`
vanishes. -/
theorem nullhomotopic_of_subsingleton_pi_three {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, Subsingleton (HomotopyGroup (Fin 3) X x))
    (g : C(sphere (0 : Fin 4 → ℝ) 1, X)) : g.Nullhomotopic := by
  -- The two unit spheres are identified by rescaling.
  let L := EuclideanSpace.equiv (Fin 4) ℝ
  have hne {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ‖L x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, map_eq_zero_iff L L.injective]
    rintro rfl
    simp at hx
  have hne' {x : Fin 4 → ℝ} (hx : x ∈ sphere (0 : Fin 4 → ℝ) 1) : ‖L.symm x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, map_eq_zero_iff L.symm L.symm.injective]
    rintro rfl
    simp at hx
  have ha (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ‖L x‖⁻¹ • L x ∈ sphere (0 : Fin 4 → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x.property)]
  have hb (x : sphere (0 : Fin 4 → ℝ) 1) :
      ‖L.symm x‖⁻¹ • L.symm x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne' x.property)]
  let a : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : Fin 4 → ℝ) 1) :=
    ⟨fun x ↦ ⟨‖L x‖⁻¹ • L x, ha x⟩,
      Continuous.subtype_mk (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        ‖L x‖⁻¹ • L x) (Continuous.smul (Continuous.inv₀ (by fun_prop) fun x ↦ hne x.property)
        (by fun_prop)) ha⟩
  let b : C(sphere (0 : Fin 4 → ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun x ↦ ⟨‖L.symm x‖⁻¹ • L.symm x, hb x⟩,
      Continuous.subtype_mk (f := fun x : sphere (0 : Fin 4 → ℝ) 1 ↦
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

/-- Every map `CP¹ → X` extends over `CP²` when `π₃(X)` vanishes.

Proof: $`\mathbb{CP}^2` is a CW complex with one cell in each of the dimensions $`0`, $`2`, $`4`,
and $`\mathbb{CP}^1` is its skeleton below dimension $`4` (TauCeti). A map extends from that
skeleton when every map from the boundary sphere of a cell of dimension $`4` is null-homotopic
(TauCeti), which is `nullhomotopic_of_subsingleton_pi_three`. -/
theorem exists_extension {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, Subsingleton (HomotopyGroup (Fin 3) X x))
    (f : C(ComplexProjectiveSpace 1, X)) :
    ∃ F : C(ComplexProjectiveSpace 2, X), F.comp (ComplexProjectiveSpace.inclusion 1) = f := by
  let _ := ComplexProjectiveSpace.cwComplex 2
  have hr := ComplexProjectiveSpace.skeletonLT_eq_range_inclusion 1
  let e := (ComplexProjectiveSpace.isClosedEmbedding_inclusion 1).isEmbedding.toHomeomorph
  let f' : C((skeletonLT (univ : Set (ComplexProjectiveSpace 2)) ((2 * 1 + 2 : ℕ) : ℕ∞) :
      Set (ComplexProjectiveSpace 2)), X) :=
    f.comp ((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
      ⟨Set.inclusion hr.le, continuous_inclusion hr.le⟩)
  obtain ⟨F, hF⟩ := exists_extension_skeletonLT_of_nullhomotopic (2 * 1 + 2)
    (fun n hn hc g ↦ by
      have h1 := ComplexProjectiveSpace.nat_card_cell_cwComplex (n := 2) n
      obtain rfl : n = 4 := by
        have h2 := (ComplexProjectiveSpace.finite_cwComplex (n := 2)).finite_cell n
        have h3 : Nat.card (cell (univ : Set (ComplexProjectiveSpace 2)) n) ≠ 0 :=
          Nat.card_ne_zero.2 ⟨hc, h2⟩
        rw [h1] at h3
        have h4 : Even n ∧ n ≤ 2 * 2 := by
          by_contra h5
          exact h3 (ite_eq_right h5)
        omega
      exact nullhomotopic_of_subsingleton_pi_three h g) f'
  refine ⟨F.comp ⟨fun x ↦ ⟨x, mem_univ _⟩, by fun_prop⟩, ?_⟩
  ext x
  have hx : ComplexProjectiveSpace.inclusion 1 x ∈
      (skeletonLT (univ : Set (ComplexProjectiveSpace 2)) ((2 * 1 + 2 : ℕ) : ℕ∞) :
        Set (ComplexProjectiveSpace 2)) := hr.ge ⟨x, rfl⟩
  refine (hF ⟨_, hx⟩).trans ?_
  change f (e.symm ⟨ComplexProjectiveSpace.inclusion 1 x, _⟩) = f x
  exact congrArg f (e.symm_apply_apply x)

/-- *A class of square zero restricts to zero on every `CP¹ → X`* when `π₃(X)` vanishes.

Proof: extend $`f \colon \mathbb{CP}^1 \to X` to $`F \colon \mathbb{CP}^2 \to X`
(`exists_extension`). The cup product is natural, so $`F^* x` has square zero, and therefore
$`F^* x = 0` (`singularCup_self_ne_zero`). Then $`f^* x`, its restriction to $`\mathbb{CP}^1`, is
zero as well. -/
theorem map_eq_zero_of_singularCup_self_eq_zero {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, Subsingleton (HomotopyGroup (Fin 3) X x))
    (x : Coh k (TopCat.of X) 2) (hx : cup k (TopCat.of X) 2 2 4 rfl x x = 0)
    (f : C(ComplexProjectiveSpace 1, X)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 x = 0 := by
  obtain ⟨F, rfl⟩ := exists_extension h f
  have h1 : TopCat.singularCohomologyMap (TopCat.ofHom F) 2 x = 0 := by
    by_contra hne
    refine singularCup_self_ne_zero k _ hne ?_
    exact (TopCat.singularCup_naturality (TopCat.ofHom F) k _ _ 2 2 4 rfl x x).trans
      ((congrArg _ hx).trans (map_zero _))
  rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, h1,
    map_zero]

end AtlasOfSpheres.ProjectivePlane
