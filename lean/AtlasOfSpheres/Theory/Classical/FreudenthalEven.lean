import AtlasOfSpheres.Theory.Foundations.FibreLifting
import AtlasOfSpheres.Theory.Classical.LoopCup
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap

/-!
# Freudenthal's theorem one step past the edge

For `n` even the suspension `π₂ₙ(Sⁿ) → π₂ₙ₊₁(Sⁿ⁺¹)` is onto
(`AtlasOfSpheres.Freudenthal.surjective_sphereSuspensionHom_of_even`), and so is the stabilization
`π₂ₙ(Sⁿ) → πˢₙ` (`AtlasOfSpheres.Freudenthal.surjective_stabClassical_of_even`).

The cokernel of the suspension is detected by the homology of `ΩSⁿ⁺¹` in degree `2n`
(`AtlasOfSpheres.Freudenthal.exists_map_eq_of_homology_eq_zero`): a map `S²ⁿ → ΩSⁿ⁺¹` which is zero
on `H₂ₙ` lifts to `Sⁿ`. For `n` even every map is zero there (`homologyMap_eq_zero`): the square of
a class of `Hⁿ(ΩSⁿ⁺¹)` is twice a class which does not vanish on the generator of `H₂ₙ(ΩSⁿ⁺¹)`
(`exists_square`), and its pullback to `S²ⁿ` is the square of a class of `Hⁿ(S²ⁿ) = 0`. For `n` odd
the same class is the obstruction, the Hopf invariant.
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Metric Module

namespace AtlasOfSpheres.Freudenthal

open LoopCup FibreHomology

variable (k : Type) [CommRing k] (m : ℕ)

/-- The Moore loops as a topological space. -/
abbrev ML : TopCat.{0} := TopCat.of (MooreLoopSphere (m + 2))

/-- The cohomology of a space with coefficients in `k`. -/
abbrev Co (X : TopCat.{0}) (d : ℕ) :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) d

/-- The standard generator of the homology of the sphere, in a degree equal to its dimension. -/
def gen (d : ℕ) {e : ℕ} (he : d + 1 + 0 = e) : Hom' k e (TopCat.sphere.{0} (d + 1)) :=
  he ▸ singularHomologyTopCatSphereGenerator k d

/-- There is a class on `ΩSⁿ⁺¹` with value one on the bottom sphere. -/
theorem exists_class {e : ℕ} (he : m + 1 + 1 + 0 = e) : ∃ x : Co k (ML m) e,
    (ML m).singularKronecker k e x (((singularHomologyFunctor (ModuleCat.{0} k) e).obj (𝟙_ _)).map
      (mooreSuspension' (m + 2)) (gen k (m + 1) he)) = (1 : k) := by
  subst he
  have h : ((mooreSuspension (m + 2)).comp
      ⟨ULift.down.{0}, continuous_uliftDown⟩).IsNConnected (m + 1 + 2) :=
    (Homeomorph.ulift.{0}.isWeakHomotopyEquivalence).isNConnected_comp_iff'.2
      (isNConnected_mooreSuspension m (by omega))
  have := h.isIso_singularCohomologyMap k k (𝟙_ (ModuleCat.{0} k)) (m := m + 1 + 1) (by omega)
  obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2
    (singularCohomologyTopCatSphereGenerator k (m + 1))
  refine ⟨x, ?_⟩
  have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality
    (mooreSuspension' (m + 2)) k (m + 1 + 1) x) (singularHomologyTopCatSphereGenerator k (m + 1))
  refine n₁.symm.trans ?_
  refine Eq.trans ?_ (singularKronecker_singularCohomologyTopCatSphereGenerator k (m + 1))
  exact ConcreteCategory.congr_hom (congrArg
    ((TopCat.sphere.{0} (m + 1 + 1)).singularKronecker k (m + 1 + 1)) hx)
    (singularHomologyTopCatSphereGenerator k (m + 1))

/-- `ΩSⁿ⁺¹` is path connected. -/
instance pathConnectedSpace_moore : PathConnectedSpace (MooreLoopSphere (m + 2)) :=
  (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 _).2 (subsingleton_spherePi (by omega) _)

/-- The slice `y ↦ (s, y)`. -/
abbrev slice {S : TopCat.{0}} (Y : TopCat.{0}) (s : S) : Y ⟶ S ⊗ Y :=
  CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const Y s)) (𝟙 Y)

/-- Right multiplication by an element of a path-connected monoid acts trivially on
cohomology. -/
theorem cohomologyMap_slice_mulBy {G : Type} [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [PathConnectedSpace G] {S : TopCat.{0}} (g : S ⟶ TopCat.of G) (s : S) (e : ℕ)
    (x : Co k (TopCat.of G) e) :
    TopCat.singularCohomologyMap (slice (TopCat.of G) s) e
      (TopCat.singularCohomologyMap (mulBy g) e x) = x := by
  let γ : Path (1 : G) (g s) := PathConnectedSpace.somePath _ _
  let K : TopCat.Homotopy (𝟙 (TopCat.of G)) (slice (TopCat.of G) s ≫ mulBy g) :=
    { toFun := fun x ↦ x.2 * γ x.1
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp [mulBy]; rfl }
  have h := ConcreteCategory.congr_hom
    (K.congr_singularCohomologyMap (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) e) x
  rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_id] at h
  exact h.symm

/-- The value at a point of `Y` of the slant product of a class `φ` of degree `p` on `S × Y` by a
class `a` of degree `p` on `S` is the value of `φ` on `a`, placed in `S × {y}`. -/
theorem zeroEval_singularSlant {S Y : TopCat.{0}} {p n : ℕ} (h : p + 0 = n) (a : Hom' k p S)
    (φ : Co k (S ⊗ Y) n) (y : Y) :
    singularCohomologyZeroEval y (TopCat.singularSlant k (𝟙_ (ModuleCat.{0} k)) S Y
        (λ_ (𝟙_ (ModuleCat.{0} k))).hom p 0 n h a φ) =
      (S ⊗ Y).singularKronecker k n φ (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
        (𝟙_ _)).map (CartesianMonoidalCategory.lift (𝟙 S) (TopCat.ofHom (ContinuousMap.const S y)))
          (h ▸ a : Hom' k n S)) := by
  subst h
  rw [singularCohomologyZeroEval_apply]
  have e := TopCat.singularKronecker_singularSlant (k := k) (M := 𝟙_ (ModuleCat.{0} k)) S Y
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom p 0 (p + 0) rfl a φ
    (singularHomology₀Section (𝟙_ (ModuleCat.{0} k)) y (1 : k))
  refine e.trans (congrArg _ ?_)
  have c := ConcreteCategory.congr_hom (TopCat.singularHomology₀Section_singularHomologyCross S Y
    (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) p y (𝟙 _)) a
  rw [Category.id_comp] at c
  refine (congrArg _ ?_ : _ = _).trans ((congrArg (((singularHomologyFunctor (ModuleCat.{0} k)
    (p + 0)).map (λ_ (𝟙_ (ModuleCat.{0} k))).hom).app (S ⊗ Y)) c).trans ?_)
  · refine congrArg (TopCat.singularHomologyCross S Y (𝟙_ (ModuleCat.{0} k))
      (𝟙_ (ModuleCat.{0} k)) p 0 (p + 0) rfl).hom ?_
    simp
    rfl
  · let F := singularHomologyFunctor (ModuleCat.{0} k) (p + 0)
    let i : S ⟶ S ⊗ Y :=
      CartesianMonoidalCategory.lift (𝟙 S) (TopCat.ofHom (ContinuousMap.const S y))
    have hu : ((ρ_ (𝟙_ (ModuleCat.{0} k))).inv ≫ 𝟙_ (ModuleCat.{0} k) ◁ 𝟙 _) ≫
        (λ_ (𝟙_ (ModuleCat.{0} k))).hom = 𝟙 _ := by
      rw [whiskerLeft_id, Category.comp_id, unitors_equal, Iso.inv_hom_id]
    have h : ((F.map ((ρ_ (𝟙_ (ModuleCat.{0} k))).inv ≫ 𝟙_ (ModuleCat.{0} k) ◁ 𝟙 _)).app S ≫
        (F.obj _).map i) ≫ (F.map (λ_ (𝟙_ (ModuleCat.{0} k))).hom).app (S ⊗ Y) =
        (F.obj _).map i := by
      rw [Category.assoc, NatTrans.naturality, ← Category.assoc, ← NatTrans.comp_app,
        ← CategoryTheory.Functor.map_comp, hu, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp]
    exact ConcreteCategory.congr_hom h a

/-- **The square of a class of degree `n` on `ΩSⁿ⁺¹`**, for `n` even, takes a value `2 c` with
`c ≠ 0`. -/
theorem exists_square [Nontrivial k] (hm : Even (m + 2)) :
    ∃ (x : Co k (ML m) (0 + (m + 1 + 1))) (w : Hom' k (0 + 0 + (m + 1 + 1) + (m + 1 + 1)) (ML m))
      (c : k), c ≠ 0 ∧
      (ML m).singularKronecker k (0 + 0 + (m + 1 + 1) + (m + 1 + 1))
        ((ML m).singularCup k (λ_ _).inv (λ_ _).hom (0 + (m + 1 + 1)) (0 + (m + 1 + 1))
          (0 + 0 + (m + 1 + 1) + (m + 1 + 1)) (by omega) x x) w = 2 * c := by
  have he : m + 1 + 1 + 0 = 0 + (m + 1 + 1) := by omega
  obtain ⟨x, hxy⟩ := exists_class k m he
  let σ := mooreSuspension' (m + 2)
  let ρ := mulBy σ
  let z : Hom' k (0 + 0 + (m + 1 + 1)) (ML m) :=
    ((singularHomologyFunctor (ModuleCat.{0} k) (0 + (m + 1 + 1))).obj (𝟙_ _)).map σ
      (gen k (m + 1) he)
  have key := kronecker_square k ρ hm x z
  set x' := TopCat.singularCohomologyMap ρ (0 + (m + 1 + 1)) x with hx'
  let Φ := TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat k)) (ML m)
    (sphereBasePoint (m + 1)) 0
  have hc := TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (k := k)
    (X := ML m) (1 : MooreLoopSphere (m + 2)) (Φ x').2
  have hc₀ : singularCohomologyZeroEval (X := ML m) (1 : MooreLoopSphere (m + 2)) (Φ x').2 = 1 := by
    refine (zeroEval_singularSlant k he (singularHomologyTopCatSphereGenerator k (m + 1)) x'
      (1 : MooreLoopSphere (m + 2))).trans ?_
    refine Eq.trans ?_ hxy
    have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality ρ k
      (0 + (m + 1 + 1)) x) (((singularHomologyFunctor (ModuleCat.{0} k) (0 + (m + 1 + 1))).obj
        (𝟙_ _)).map (CartesianMonoidalCategory.lift (𝟙 (TopCat.sphere.{0} (m + 1 + 1)))
          (TopCat.ofHom (ContinuousMap.const _ (1 : MooreLoopSphere (m + 2)))))
            (gen k (m + 1) he))
    refine n₁.trans (congrArg
      (ConcreteCategory.hom ((ML m).singularKronecker k (0 + (m + 1 + 1)) x)) ?_)
    have hρ : CartesianMonoidalCategory.lift (𝟙 (TopCat.sphere.{0} (m + 1 + 1)))
        (TopCat.ofHom (ContinuousMap.const _ (1 : MooreLoopSphere (m + 2)))) ≫ ρ = σ := by
      refine TopCat.hom_ext (ContinuousMap.ext fun s ↦ ?_)
      exact one_mul (σ s)
    have h := congrArg ((singularHomologyFunctor (ModuleCat.{0} k) (0 + (m + 1 + 1))).obj
      (𝟙_ _)).map hρ
    rw [CategoryTheory.Functor.map_comp] at h
    exact ConcreteCategory.congr_hom h _
  have hb : (Φ x').1 = x := by
    refine (TopCat.singularSlant_singularHomology₀Section (𝟙_ (ModuleCat k)) _ (ML m)
      (λ_ (𝟙_ (ModuleCat.{0} k))).hom _ (sphereBasePoint (m + 1)) 1 (fun s ↦ by simp) x').trans ?_
    exact cohomologyMap_slice_mulBy k σ (sphereBasePoint (m + 1)) _ x
  refine ⟨x, _, 1, one_ne_zero, key.trans ?_⟩
  rw [hc₀, one_smul] at hc
  have hcup : (ML m).singularCup k (λ_ _).inv (λ_ _).hom (0 + (m + 1 + 1)) 0 (0 + 0 + (m + 1 + 1))
      (by omega) (Φ x').1 (Φ x').2 = x := by
    rw [hb, hc]
    exact TopCat.singularCup_singularCohomologyZeroOne_right (k := k) (X := ML m) _ x
  refine (congrArg (fun w : Co k (ML m) (0 + (m + 1 + 1)) ↦ (2 : k) • (ConcreteCategory.hom
    ((ML m).singularKronecker k (0 + (m + 1 + 1)) w) z)) hcup).trans ?_
  exact congrArg ((2 : k) • ·) hxy

/-- `H₂ₙ(ΩSⁿ⁺¹)` is generated by one class. -/
theorem exists_generator {e : ℕ} (he : m + 2 = e) : ∃ t : Hom' k (e + (m + 1 + 1)) (ML m),
    ∀ w : Hom' k (e + (m + 1 + 1)) (ML m), ∃ r : k, w = r • t := by
  subst he
  let B := TopCat.singularHomologyCrossBilinear k (TopCat.sphere.{0} (m + 2)) (ML m) (m + 2)
    (m + 2) (m + 2 + (m + 2)) (by omega) (singularHomologyTopCatSphereGenerator k (m + 1))
  let A := ((singularHomologyFunctor (ModuleCat.{0} k) (m + 2 + (m + 2))).obj (𝟙_ _)).map
    (mulBy (mooreSuspension' (m + 2)))
  let z₀ := ((singularHomologyFunctor (ModuleCat.{0} k) (m + 2)).obj (𝟙_ _)).map
    (mooreSuspension' (m + 2)) (singularHomologyTopCatSphereGenerator k (m + 1))
  refine ⟨A (B z₀), fun w ↦ ?_⟩
  obtain ⟨z, rfl⟩ := exists_eq_mulBy k m (m + 2) w
  obtain ⟨r, rfl⟩ := exists_eq_map_mooreSuspension' k m z
  refine ⟨r, (congrArg (fun z ↦ A (B z)) (map_smul (ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} k) (m + 2)).obj (𝟙_ _)).map
      (mooreSuspension' (m + 2)))) r _)).trans ?_⟩
  exact (congrArg A (B.map_smul r z₀)).trans (map_smul A.hom r (B z₀))

/-- **A map `S²ⁿ → ΩSⁿ⁺¹` is zero on homology**, for `n` even; here for a map from any space
without cohomology in degree `n`. -/
theorem homologyMap_eq_zero [IsDomain k] (h2 : (2 : k) ≠ 0) (hm : Even (m + 2)) {S : TopCat.{0}}
    (hS : Limits.IsZero (Co k S (0 + (m + 1 + 1)))) (g : S ⟶ ML m) :
    ((singularHomologyFunctor (ModuleCat.{0} k) (0 + 0 + (m + 1 + 1) + (m + 1 + 1))).obj
      (𝟙_ _)).map g = 0 := by
  obtain ⟨x, w, c, hc, hw⟩ := exists_square k m hm
  obtain ⟨t, ht⟩ := exists_generator k m (e := 0 + 0 + (m + 1 + 1)) (by omega)
  let D := 0 + 0 + (m + 1 + 1) + (m + 1 + 1)
  let sq := (ML m).singularCup k (λ_ _).inv (λ_ _).hom (0 + (m + 1 + 1)) (0 + (m + 1 + 1))
          D (by omega) x x
  let L : Hom' k D (ML m) →ₗ[k] k := ((ML m).singularKronecker k D sq).hom
  refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  obtain ⟨a, ha⟩ := ht (((singularHomologyFunctor (ModuleCat.{0} k) D).obj (𝟙_ _)).map g v)
  obtain ⟨b, hb⟩ := ht w
  have h₁ : L w = 2 * c := hw
  have h₂ : L (((singularHomologyFunctor (ModuleCat.{0} k) D).obj (𝟙_ _)).map g v) = 0 := by
    have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality g k D sq) v
    refine n₁.symm.trans ?_
    rw [show TopCat.singularCohomologyMap g D sq = _ from
      (TopCat.singularCup_naturality g _ _ _ _ _ _ _ _ _).symm]
    have : Subsingleton (Co k S (0 + (m + 1 + 1))) := ModuleCat.subsingleton_of_isZero hS
    rw [Subsingleton.elim (TopCat.singularCohomologyMap g (0 + (m + 1 + 1)) x) 0]
    simp
  rw [hb, map_smul, smul_eq_mul] at h₁
  rw [ha, map_smul, smul_eq_mul] at h₂
  have hLt : L t ≠ 0 := fun h ↦ by rw [h, mul_zero] at h₁; exact mul_ne_zero h2 hc h₁.symm
  have ha0 : a = 0 := (mul_eq_zero.1 h₂).resolve_right hLt
  rw [ha0, zero_smul] at ha
  exact ha

/-- For `n` even every map `S²ⁿ → ΩSⁿ⁺¹` is zero on the homology of degree `2n`. -/
theorem homologyMap_loopSphere_eq_zero (hm : Even (m + 2)) {N : ℕ} (hN : 2 * (m + 2) = N)
    (g : C(Sphere N, LoopSphere (m + 2))) : (H ℤ N).map (TopCat.ofHom g) = 0 := by
  obtain rfl : 0 + 0 + (m + 1 + 1) + (m + 1 + 1) = N := by omega
  let N := 0 + 0 + (m + 1 + 1) + (m + 1 + 1)
  let d : TopCat.sphere.{0} N ⟶ TopCat.of (Sphere N) :=
    TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩
  let l : TopCat.of (LoopSphere (m + 2)) ⟶ ML m := TopCat.ofHom (loopToMoore (m + 2))
  have hd : IsIso ((H ℤ N).map d) :=
    (Homeomorph.ulift.{0}.isWeakHomotopyEquivalence).isIso_singularHomologyMap _ N
  have hl : IsIso ((H ℤ N).map l) :=
    (isWeakHomotopyEquivalence_loopToMoore _).isIso_singularHomologyMap _ N
  have h := homologyMap_eq_zero ℤ m two_ne_zero hm
    (isZero_singularCohomology_topCatSphere_of_ne ℤ (𝟙_ (ModuleCat.{0} ℤ)) N (0 + (m + 1))
      (by omega)) (d ≫ TopCat.ofHom g ≫ l)
  have h' : (H ℤ N).map d ≫ (H ℤ N).map (TopCat.ofHom g) ≫ (H ℤ N).map l = 0 := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact h
  refine (cancel_epi ((H ℤ N).map d)).1 ((cancel_mono ((H ℤ N).map l)).1 ?_)
  rw [Category.assoc]
  exact h'.trans (by simp)

/-- **Freudenthal's theorem one step past the edge**: `π₂ₙ(Sⁿ) → π₂ₙ₊₁(Sⁿ⁺¹)` is onto for `n`
even. -/
theorem surjective_sphereSuspensionHom_of_even (hm : Even (m + 2)) :
    Function.Surjective (sphereSuspensionHom (m + 2) (2 * m + 3)) := fun b ↦ by
  have hf : (suspensionLoop (m + 2)).IsNConnected (2 * m + 1 + 2) := by
    convert isNConnected_suspensionLoop m (m + 1) le_rfl using 1; omega
  obtain ⟨c, rfl⟩ := (HomotopyGroup.pathLoopSpaceMulEquiv (2 * m + 3)).surjective b
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  obtain ⟨a, ha⟩ := exists_map_eq_of_homology_eq_zero hf (suspensionLoop_pt _)
    (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p)
    (homologyMap_loopSphere_eq_zero m hm (by omega) _)
  refine ⟨a, (sphereSuspensionHom_eq _ _ a).trans (congrArg _ (ha.trans ?_))⟩
  rw [sphereGenLoopClass_def, HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.map_toSphere_sphereGenLoop p)

/-- The stabilization `π₂ₙ(Sⁿ) → πˢₙ` is onto for `n` even. -/
theorem surjective_stableStemι_of_even {j : ℕ} (hj : Even (j + 2)) :
    Function.Surjective (stableStemι (j + 2) j) := fun b ↦ by
  obtain ⟨c, rfl⟩ := surjective_stableStemι (k := j + 2) (j := j + 1) le_rfl b
  have h : ∀ k (_ : k = 2 * j + 3), Function.Surjective (sphereSuspensionHom (j + 2) k) := by
    rintro _ rfl; exact surjective_sphereSuspensionHom_of_even j hj
  obtain ⟨a, ha⟩ := h (j + 2 + j + 1) (by omega) (Additive.toMul c)
  exact ⟨Additive.ofMul a, (stableStem.ι_sphereSuspensionHom _ j a).symm.trans
    (congrArg (stableStemι _ (j + 1)) (congrArg Additive.ofMul ha))⟩

/-- The stabilization `π₂ₙ(Sⁿ) → πˢₙ` of the atlas is onto for `n ≥ 2` even. -/
theorem surjective_stabClassical_of_even {n i : ℕ} [NeZero i] {k : ℤ} (hk : k = (i : ℤ) - n)
    (hn : Even n) (h2 : 2 ≤ n) (h : i = 2 * n) : Function.Surjective (stabClassical n i k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [stabClassical, dite_eq_left ⟨by omega, hk⟩]
  have h' : ∀ k (_ : k = j + 2), Function.Surjective (stableStemι k j) := by
    rintro _ rfl; exact surjective_stableStemι_of_even hn
  exact (bijective_stableStemCastHom _).surjective.comp
    ((h' _ (by omega)).comp (bijective_spherePiCastHom _).surjective)

end AtlasOfSpheres.Freudenthal
