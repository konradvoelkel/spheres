import AtlasOfSpheres.Theory.Classical.RationalOddSpheres
import AtlasOfSpheres.Theory.Classical.HopfSplitting

/-!
# The rational homotopy groups of spheres and the stable stems

*Theorem* (Serre). For $`i \geq 2` the group $`\pi_i(S^n)` is torsion, unless $`i = n`, or $`n` is
even and $`i = 2n - 1` (`AtlasOfSpheres.RationalSphere.isMulTorsion_spherePi`). In these two cases
$`\pi_i(S^n) \otimes \mathbb{Q} \cong \mathbb{Q}`. The stable stems of positive degree are torsion.

*Proof.* Odd spheres are in `RationalOddSpheres`. For $`n` even let $`E \to S^n` be the
$`n`-connected cover.

1. Its fibres are spaces $`K(\mathbb{Z}, n - 1)` with $`n - 1` odd, so they have the rational
   homology of $`S^{n-1}`. The exact sequence of a fibration with such fibres shows that $`E` has
   the rational homology of $`S^{2n-1}`.
2. By the Hurewicz theorem modulo torsion the groups $`\pi_i(E)` are torsion for $`i < 2n - 1`, and
   $`\pi_{2n-1}(E)` has rank one.
3. A class of $`\pi_{2n-1}(E)` that is not zero in rational homology is a map $`S^{2n-1} \to E`
   which is an isomorphism on rational homology. Its homotopy fibre has no rational homology, hence
   torsion homotopy groups. So $`\pi_i(E)` is torsion for $`i > 2n - 1`, as $`\pi_i(S^{2n-1})` is.

The stable stems follow by Freudenthal's theorem from the odd spheres.

## Main definitions

* `AtlasOfSpheres.RationalSphere.cover`: the $`(m + 2)`-connected cover of $`S^{m+2}`.

## Main results

* `AtlasOfSpheres.RationalSphere.isMulTorsion_of_isIso_homologyMap`: a rational homology isomorphism
  onto a simply connected space carries torsion homotopy groups to torsion homotopy groups.
* `AtlasOfSpheres.RationalSphere.hasSphereHomology_cover`: step 1.
* `AtlasOfSpheres.RationalSphere.isMulTorsion_spherePi`: the theorem.
* `AtlasOfSpheres.RationalSphere.nonempty_spherePi_tensor_zero`,
  `AtlasOfSpheres.RationalSphere.nonempty_spherePi_tensor_rat`,
  `AtlasOfSpheres.RationalSphere.nonempty_stableStem_tensor_zero`: the forms used by the atlas.

**Generality.** The coefficients are $`\mathbb{Q}`, because the Hurewicz theorem modulo torsion is
stated for it. The homotopy fibre is only studied for $`2`-connected maps, where it is simply
connected. All spaces are in `Type`.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505. The theorem is his; no statement was read for this file, and the arrangement of the proof
  with the connected cover is ours.
-/

open CategoryTheory Limits AlgebraicTopology TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy ContinuousMap TensorProduct

namespace AtlasOfSpheres.RationalSphere

open FibreHomology LoopPowers Freudenthal

noncomputable section

/-- A map between one-dimensional spaces is an isomorphism if one value is not zero. -/
theorem isIso_of_ne_zero {F : Type} [Field F] {M N : ModuleCat.{0} F} (g : M ⟶ N)
    (hM : Module.finrank F M = 1) (hN : Module.finrank F N = 1) {z : M} (hz : g z ≠ 0) :
    IsIso g := by
  have : Module.Finite F M := Module.finite_of_finrank_eq_succ hM
  have : Module.Finite F N := Module.finite_of_finrank_eq_succ hN
  have hs : Function.Surjective g.hom := fun w ↦ by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (g z) hz).1 hN w
    exact ⟨c • z, (map_smul g.hom c z).trans hc⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hM.trans hN.symm)).2 hs
  exact (ConcreteCategory.isIso_iff_bijective g).2 ⟨hi, hs⟩

/-- Torsion homotopy groups are preserved by weak homotopy equivalences. -/
theorem isMulTorsion_of_isWeakHomotopyEquivalence {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) {x : X} {y : Y}
    (hxy : f x = y) (k : ℕ) (hX : IsMulTorsion (π_ (k + 1) X x)) :
    IsMulTorsion (π_ (k + 1) Y y) := by
  subst hxy
  intro a
  obtain ⟨b, rfl⟩ := (hf.bijective (k + 1) x).2 a
  exact (HomotopyGroup.mapHom (N := Fin (k + 1)) f rfl).isOfFinOrder (hX b)

/-- *A rational homology isomorphism onto a simply connected space.* Let $`f \colon X \to Y` be
$`2`-connected, $`Y` simply connected, and $`f` an isomorphism on rational homology. If
$`\pi_{k+3}(X)` is torsion, so is $`\pi_{k+3}(Y)`.

Proof: the homotopy fibres of $`f` are simply connected without rational homology in positive
degrees (`isZero_homology_mappingPathFiber`), so their homotopy groups are torsion by the Hurewicz
theorem modulo torsion (TauCeti). In the exact sequence
$`\pi_{k+3}(X) \to \pi_{k+3}(Y) \to \pi_{k+2}(F)` the outer groups are torsion. -/
theorem isMulTorsion_of_isIso_homologyMap {X Y : TopCat.{0}} [SimplyConnectedSpace Y] (f : X ⟶ Y)
    (hf : f.hom.IsNConnected 2) (h : ∀ n, IsIso ((H ℚ n).map f)) {x : X} {y : Y} (hxy : f x = y)
    (k : ℕ) (hX : IsMulTorsion (π_ (k + 3) X x)) : IsMulTorsion (π_ (k + 3) Y y) := by
  let e : TopCat.of (MappingPathSpace f.hom) ⟶ Y := TopCat.ofHom (MappingPathSpace.endpoint f.hom)
  have he : serreFibrations e :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} _).mem_serreFibrations
  let c₀ := MappingPathSpace.incl f.hom x
  have hc₀ : e c₀ = y := ((MappingPathSpace.endpoint_apply f.hom c₀).trans
    (congrArg (fun z ↦ z.2 1) (MappingPathSpace.incl_val f.hom x))).trans hxy
  let w : e.fiber y := ⟨c₀, hc₀⟩
  obtain ⟨⟨z⟩, hz⟩ := (ContinuousMap.isNConnected_iff_forall_mappingPathFiber _ 2).1 hf y
  let t := MappingPathFiber.endpointHomeomorph f.hom y
  have hW : SimplyConnectedSpace (MappingPathFiber f.hom y) := by
    have : PathConnectedSpace (MappingPathFiber f.hom y) :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).2 (hz z 0 (by omega))
    have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 (hz z 1 (by omega))
    exact simplyConnectedSpace_of_subsingleton_fundamentalGroup z
  have hF : IsMulTorsion (π_ (k + 2) (e.fiber y) w) := by
    have h₁ := (forall_isMulTorsion_homotopyGroup_iff_forall_subsingleton_singularHomology
      (t.symm w) (k + 2)).2 (fun i hi _ ↦ ModuleCat.isZero_iff_subsingleton.1
        (isZero_homology_mappingPathFiber f hf h y i hi)) k le_rfl
    exact isMulTorsion_of_isWeakHomotopyEquivalence t.toHomotopyEquiv.isWeakHomotopyEquivalence
      (t.apply_symm_apply w) (k + 1) h₁
  have hP : IsMulTorsion (π_ (k + 3) (MappingPathSpace f.hom) c₀) :=
    isMulTorsion_of_isWeakHomotopyEquivalence
      (MappingPathSpace.homotopyEquiv f.hom).isWeakHomotopyEquivalence rfl (k + 2) hX
  have hex := TopCat.mulExact_proj_boundaryOf_fiberι he w (finSuccEquivLast (n := k + 2))
  intro b
  obtain ⟨N, hN, hb⟩ := isOfFinOrder_iff_pow_eq_one.1
    (hF ((TopCat.isFiberSequence_fiberι he y).boundaryOfHom finSuccEquivLast w b))
  rw [← map_pow] at hb
  obtain ⟨a, ha⟩ := (hex _).1 hb
  refine IsOfFinOrder.of_pow (n := N) ?_ hN.ne'
  rw [← ha]
  exact MonoidHom.isOfFinOrder _ (hP a)

variable (m : ℕ)

/-- The unit sphere $`S^{m+2}` as an object of the category of topological spaces. -/
abbrev sphereTop : TopCat.{0} := TopCat.of (Sphere (m + 2))

/-- The sphere $`S^{m+2}` is path-connected. -/
instance pathConnectedSpace_sphereTop : PathConnectedSpace (sphereTop m) :=
  (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (Sphere.pt (m + 2))).2
    (subsingleton_spherePi (k := 0) (by omega) _)

/-- The sphere $`S^{m+2}` is simply connected. -/
instance simplyConnectedSpace_sphereTop : SimplyConnectedSpace (sphereTop m) := by
  have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1
    (subsingleton_spherePi (n := m + 2) (k := 1) (by omega) (Sphere.pt _))
  have : PathConnectedSpace (Sphere (m + 2)) := pathConnectedSpace_sphereTop m
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (Sphere.pt (m + 2))

/-- The unit sphere $`S^{m+2}` has the homology of $`S^{m+2}` in the sense of `HasSphereHomology`.
-/
theorem hasSphereHomology_sphereTop (F : Type) [Field F] :
    HasSphereHomology F (m + 2) (sphereTop m) :=
  (hasSphereHomology_sphere (m + 2) (by omega)).of_iso fun q ↦
    ⟨(H F q).mapIso (TopCat.isoOfHomeo (sphereHomeomorphTopCatSphere.{0} (by simp)))⟩

/-- If the homotopy groups of a simply connected space $`Y` are torsion below degree $`n + 2` and
$`H_{n+2}(Y; \mathbb{Q}) \neq 0`, some class in $`\pi_{n+2}(Y)` has a nonzero rational Hurewicz
image. -/
theorem exists_rationalHurewicz_ne_zero {Y : TopCat.{0}} [SimplyConnectedSpace Y] (y : Y) {n : ℕ}
    (hlow : ∀ i < n, IsMulTorsion (π_ (i + 2) Y y)) (h : Nontrivial ((H ℚ (n + 2)).obj Y)) :
    ∃ a : Additive (π_ (n + 2) Y y), HomotopyGroup.rationalHurewicz Y y n (1 ⊗ₜ a) ≠ 0 := by
  let r := HomotopyGroup.rationalHurewicz Y y n
  have hr := bijective_rationalHurewicz_of_isMulTorsion_homotopyGroup y n hlow
  by_contra! h0
  have hr0 (t) : r t = 0 := by
    induction t with
    | add s t hs ht => rw [map_add, hs, ht, add_zero]
    | tmul q a =>
      have : q ⊗ₜ[ℤ] a = q • ((1 : ℚ) ⊗ₜ[ℤ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul, h0 a, smul_zero]
  have : Subsingleton ((H ℚ (n + 2)).obj Y) := ⟨fun u v ↦ by
    obtain ⟨u, rfl⟩ := hr.2 u
    obtain ⟨v, rfl⟩ := hr.2 v
    exact (hr0 u).trans (hr0 v).symm⟩
  exact not_subsingleton _ this

/-- A map between path-connected spaces with the homology of $`S^d` over a field is an isomorphism
on homology if it is not zero on one class of degree $`d`. -/
theorem isIso_homologyMap_of_ne_zero {F : Type} [Field F] {X Y : TopCat.{0}} [PathConnectedSpace X]
    [PathConnectedSpace Y] {d : ℕ} (hX : HasSphereHomology F d X) (hY : HasSphereHomology F d Y)
    (f : X ⟶ Y) {s : (H F d).obj X} (hs : (H F d).map f s ≠ 0) (q : ℕ) :
    IsIso ((H F q).map f) := by
  rcases eq_or_ne q 0 with rfl | h₀
  · have hm := mono_singularHomologyMap_zero_of_pathConnectedSpace (ModuleCat.of F F) f
    have h₁ := finrank_singularHomology₀_eq_one (k := F) X
    have : Nontrivial ((H F 0).obj X) := Module.nontrivial_of_finrank_eq_succ h₁
    obtain ⟨z, hz⟩ := exists_ne (0 : (H F 0).obj X)
    refine isIso_of_ne_zero _ h₁ (finrank_singularHomology₀_eq_one (k := F) Y) (z := z) ?_
    exact fun h ↦ hz ((ModuleCat.mono_iff_injective _).1 hm (h.trans (map_zero _).symm))
  rcases eq_or_ne q d with rfl | h₁
  · exact isIso_of_ne_zero _ hX.finrank_eq_one hY.finrank_eq_one hs
  · exact (hX.isZero q h₀ h₁).isIso (hY.isZero q h₀ h₁) _

/-- *Spaces with the rational homology of an odd sphere.* Let $`Y` be $`2`-connected with the
rational homology of $`S^{j+3}` and with torsion homotopy groups below degree $`j + 3`. If
$`\pi_{k+3}(S^{j+3})` is torsion, so is $`\pi_{k+3}(Y)`.

Proof: a class in $`\pi_{j+3}(Y)` with nonzero rational Hurewicz image
(`exists_rationalHurewicz_ne_zero`) is a map $`S^{j+3} \to Y` that is an isomorphism on rational
homology (`isIso_homologyMap_of_ne_zero`); now `isMulTorsion_of_isIso_homologyMap` applies. -/
theorem isMulTorsion_of_hasSphereHomology {Y : TopCat.{0}} [SimplyConnectedSpace Y] (y : Y) {j : ℕ}
    (hY : Subsingleton (π_ 2 Y y)) (hlow : ∀ i < j + 1, IsMulTorsion (π_ (i + 2) Y y))
    (h : HasSphereHomology ℚ (j + 3) Y) (k : ℕ)
    (hS : IsMulTorsion (SpherePi (j + 3) (k + 3))) : IsMulTorsion (π_ (k + 3) Y y) := by
  obtain ⟨a, ha⟩ := exists_rationalHurewicz_ne_zero y hlow
    (Module.nontrivial_of_finrank_eq_succ h.finrank_eq_one)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep a.toMul
  let f : sphereTop (j + 1) ⟶ Y := TopCat.ofHom (GenLoop.toSphere γ)
  have hfy : f (Sphere.pt (j + 3)) = y := GenLoop.toSphere_sphereNorthPole γ
  have hfa : HomotopyGroup.map (N := Fin (j + 3)) f.hom hfy (sphereGenLoopClass (j + 3)) =
      a.toMul := by
    rw [sphereGenLoopClass_def, HomotopyGroup.map_mk, ← hγ]
    exact congrArg _ (GenLoop.map_toSphere_sphereGenLoop γ)
  have hiso := isIso_homologyMap_of_ne_zero (hasSphereHomology_sphereTop (j + 1) ℚ) h f
    (s := HomotopyGroup.rationalHurewicz (Sphere (j + 3)) (Sphere.pt (j + 3)) (j + 1)
      (1 ⊗ₜ Additive.ofMul (sphereGenLoopClass (j + 3)))) (by
    have hn := LinearMap.congr_fun (HomotopyGroup.rationalHurewicz_naturality f.hom hfy (j + 1))
      (1 ⊗ₜ Additive.ofMul (sphereGenLoopClass (j + 3)))
    refine fun h0 ↦ ha (Eq.trans ?_ (hn.trans h0))
    exact congrArg (fun b : π_ (j + 3) Y y ↦ HomotopyGroup.rationalHurewicz Y y (j + 1)
      (1 ⊗ₜ Additive.ofMul b)) hfa.symm)
  refine isMulTorsion_of_isIso_homologyMap f ?_ hiso hfy k hS
  refine ⟨fun z ↦ ⟨Sphere.pt _, PathConnectedSpace.joined _ _⟩, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
  · have := subsingleton_spherePi (n := j + 3) (k := k) (by omega) x
    exact Function.injective_of_subsingleton _
  · refine (ContinuousMap.surjective_map_iff_of_path _
      (PathConnectedSpace.somePath (X := sphereTop (j + 1)) (Sphere.pt (j + 3)) x)).1 ?_
    have : Subsingleton (π_ k Y (f (Sphere.pt (j + 3)))) := by
      rw [hfy]
      rcases (by omega : k < 2 ∨ k = 2) with h | rfl
      · exact subsingleton_homotopyGroup_of_lt_two y h
      · exact hY
    exact Function.surjective_to_subsingleton _


/-- The $`(m + 2)`-connected cover of the sphere $`S^{m+2}`, taken at `Sphere.pt`. -/
abbrev cover : TopCat.{0} := nConnectedCover (m + 2) (sphereTop m) (Sphere.pt (m + 2))

/-- The base point of `cover m`, over `Sphere.pt`. -/
abbrev coverPt : cover m := nConnectedCoverBasepoint (m + 2) (sphereTop m) (Sphere.pt (m + 2))

/-- The homotopy groups of the cover vanish up to degree $`m + 2`. -/
theorem subsingleton_cover (k : ℕ) (hk : k ≤ m + 2) : Subsingleton (π_ k (cover m) (coverPt m)) :=
  subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 2) (sphereTop m) _ _ hk

/-- The cover is simply connected. -/
instance simplyConnectedSpace_cover : SimplyConnectedSpace (cover m) := by
  have : PathConnectedSpace (cover m) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (coverPt m)).2
      (subsingleton_cover m 0 (by omega))
  have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1
    (subsingleton_cover m 1 (by omega))
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (coverPt m)

variable {m}

/-- *The rational homology of the cover of an even sphere*: for $`n = m + 2` even the $`n`-connected
cover of $`S^n` has the rational homology of $`S^{2n-1}`.

Proof: the fibres of the cover are spaces $`K(\mathbb{Z}, n - 1)`, which have the rational homology
of $`S^{n-1}` (`eilenbergMacLaneSphere_odd`). Above degree $`n` the exact sequence of the fibration
(`Gysin.nonempty_homologyIso_of_simplyConnected`) identifies the homology of the cover with that of
$`S^n`, shifted by $`n - 1`; up to degree $`n` the cover has no homology. -/
theorem hasSphereHomology_cover (hm : Even m) : HasSphereHomology ℚ (2 * m + 3) (cover m) := by
  let x : sphereTop m := Sphere.pt (m + 2)
  let p : cover m ⟶ sphereTop m := nConnectedCoverProj (m + 2) (sphereTop m) x
  have hK : EilenbergMacLaneSphere ℚ (m + 1) := by
    obtain ⟨j, rfl⟩ := hm
    have := eilenbergMacLaneSphere_odd j
    rwa [two_mul] at this
  have hfib (b : sphereTop m) :
      ∃ y, IsEilenbergMacLaneSpace (Multiplicative ℤ) (m + 1) (p.fiber b) y := by
    obtain ⟨y, hy⟩ := isEilenbergMacLaneSpace_fiber_nConnectedCoverProj (sphereTop m) x m
      (fun k _ hk ↦ subsingleton_spherePi hk _) b
    obtain ⟨e⟩ := spherePi_self m
    exact ⟨y, hy.of_mulEquiv (AddEquiv.toMultiplicativeRight e)⟩
  have hF (b : sphereTop m) : HasSphereHomology ℚ (m + 1) (p.fiber b) := hK _ _ (hfib b).choose_spec
  have hB := hasSphereHomology_sphereTop m ℚ
  have key (i q : ℕ) (hq : m + 3 ≤ q) (hi : i + (m + 1) = q) :
      Nonempty ((H ℚ i).obj (sphereTop m) ≅ (H ℚ q).obj (cover m)) :=
    Gysin.nonempty_homologyIso_of_simplyConnected ℚ (p := p)
      (serreFibrations_nConnectedCoverProj _ _ _) (d := m + 1) (by omega)
      (fun b ↦ (isEilenbergMacLaneSpace_iff.1 (hfib b).choose_spec).1)
      (fun b ↦ (hF b).isZero) (fun b ↦ (hF b).finrank_eq_one) i q (by omega) hi
      (hB.isZero q (by omega) (by omega)) (hB.isZero (q + 1) (by omega) (by omega))
  refine ⟨fun q h₀ h₁ ↦ ?_, ?_⟩
  · rcases le_or_gt q (m + 2) with h | h
    · exact ModuleCat.isZero_iff_subsingleton.2
        ((forall_isMulTorsion_homotopyGroup_iff_forall_subsingleton_singularHomology
          (coverPt m) (m + 2)).1 (fun j hj ↦ have := subsingleton_cover m (j + 2) hj
            isMulTorsion_of_subsingleton _) q h₀ h)
    · obtain ⟨e⟩ := key (q - (m + 1)) q (by omega) (by omega)
      exact (hB.isZero (q - (m + 1)) (by omega) (by omega)).of_iso e.symm
  · obtain ⟨e⟩ := key (m + 2) (2 * m + 3) (by omega) (by omega)
    exact e.toLinearEquiv.finrank_eq.symm.trans hB.finrank_eq_one

/-- A group with one element is isomorphic to `Unit`, the zero group of the atlas statements. -/
theorem nonempty_addEquiv_unit (A : Type) [AddCommGroup A] [Subsingleton A] :
    Nonempty (A ≃+ Unit) :=
  ⟨{ toFun := fun _ ↦ (), invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }⟩

/-- The tensor product of a torsion group with $`\mathbb{Q}` is zero. -/
theorem subsingleton_tensorProduct_rat {A : Type} [AddCommGroup A] (h : IsAddTorsion A) :
    Subsingleton (A ⊗[ℤ] ℚ) := by
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  induction t with
  | add s t hs ht => rw [hs, ht, add_zero]
  | tmul a q =>
    obtain ⟨N, hN, ha⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h a)
    have hq : q = (N : ℤ) • (q / N) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]
    rw [hq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', natCast_zsmul, ha,
      TensorProduct.zero_tmul]

/-- The homotopy groups of the cover are torsion below degree $`2n - 1 = 2m + 3`. -/
theorem isMulTorsion_cover_low (hm : Even m) (i : ℕ) (hi : i < 2 * m + 1) :
    IsMulTorsion (π_ (i + 2) (cover m) (coverPt m)) :=
  (forall_isMulTorsion_homotopyGroup_iff_forall_subsingleton_singularHomology
    (coverPt m) (2 * m + 2)).2 (fun q h₀ hq ↦ ModuleCat.isZero_iff_subsingleton.1
      ((hasSphereHomology_cover hm).isZero q h₀ (by omega))) i (by omega)

/-- *Serre's theorem for even spheres*: $`\pi_i(S^n)` is torsion for $`n` even, $`i > n` and
$`i \neq 2n - 1`. Here $`n = m + 2` and $`i = k + 3`.

Proof: above degree $`n` these are the groups of the $`n`-connected cover, which has the rational
homology of $`S^{2n-1}` (`hasSphereHomology_cover`). Below degree $`2n - 1` they are torsion
(`isMulTorsion_cover_low`), above it they are torsion because those of the odd sphere $`S^{2n-1}`
are (`isMulTorsion_of_hasSphereHomology`, `isMulTorsion_spherePi_odd`). -/
theorem isMulTorsion_spherePi_even (hm : Even m) (k : ℕ) (hk : m + 2 < k + 3) (hne : k ≠ 2 * m) :
    IsMulTorsion (SpherePi (m + 2) (k + 3)) := by
  have hS := hasSphereHomology_cover hm
  have key : IsMulTorsion (π_ (k + 3) (cover m) (coverPt m)) := by
    have hlow := isMulTorsion_cover_low hm
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlow (k + 1) (by omega)
    · exact isMulTorsion_of_hasSphereHomology (coverPt m) (j := 2 * m)
        (subsingleton_cover m 2 (by omega)) hlow hS k
        (isMulTorsion_spherePi_odd m (k + 1) (by omega))
  let e := nConnectedCoverHomotopyGroupMulEquiv (m + 2) (sphereTop m) (Sphere.pt (m + 2)) (k + 3) hk
  intro a
  obtain ⟨b, rfl⟩ := e.surjective a
  exact e.toMonoidHom.isOfFinOrder (key b)

/-- *The rank of* $`\pi_{2n-1}(S^n)` *is one* for $`n = m + 2` even.

Proof: the group is $`\pi_{2n-1}` of the $`n`-connected cover, whose lower groups are torsion
(`isMulTorsion_cover_low`). By the Hurewicz theorem modulo torsion (TauCeti) its tensor product with
$`\mathbb{Q}` is the rational homology in degree $`2n - 1`, a line (`hasSphereHomology_cover`). -/
theorem nonempty_rational_hopf (hm : Even m) :
    Nonempty (Additive (SpherePi (m + 2) (2 * m + 3)) ⊗[ℤ] ℚ ≃+ ℚ) := by
  have hS := hasSphereHomology_cover hm
  have hlow := isMulTorsion_cover_low hm
  let r := LinearEquiv.ofBijective _
    (bijective_rationalHurewicz_of_isMulTorsion_homotopyGroup (coverPt m) (2 * m + 1) hlow)
  let e : Additive (π_ (2 * m + 3) (cover m) (coverPt m)) ≃+
      Additive (SpherePi (m + 2) (2 * m + 3)) := MulEquiv.toAdditive
    (nConnectedCoverHomotopyGroupMulEquiv (m + 2) (sphereTop m) (Sphere.pt (m + 2)) (2 * m + 3)
      (by omega))
  let l := (Gysin.lineIso ℚ hS.finrank_eq_one).toLinearEquiv
  exact ⟨((TensorProduct.congr e.symm.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)).trans
    (TensorProduct.comm ℤ _ ℚ)).toAddEquiv.trans (r.toAddEquiv.trans l.toAddEquiv)⟩

/-- *Serre's theorem*: $`\pi_i(S^n)` is torsion for $`i \geq 2`, unless $`i = n`, or $`n` is even
and $`i = 2n - 1`.

Proof: below the diagonal and for $`n = 1` the groups vanish; above it the theorem is
`isMulTorsion_spherePi_even` for even $`n` and `isMulTorsion_spherePi_odd` for odd $`n \geq 3`. -/
theorem isMulTorsion_spherePi {n i : ℕ} [NeZero i] (hn : 1 ≤ n) (hi : 2 ≤ i) (h : i ≠ n)
    (h' : ¬ (Even n ∧ i + 1 = 2 * n)) : IsMulTorsion (SpherePi n i) := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have := subsingleton_spherePi hlt (Sphere.pt n)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact isMulTorsion_of_subsingleton _
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by obtain ⟨a, rfl⟩ := he; omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
    exact isMulTorsion_spherePi_even ((Nat.even_add.1 he).2 even_two) k hlt
      fun hk ↦ h' ⟨he, by omega⟩
  · obtain ⟨j, rfl⟩ := ho
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rcases j with _ | j
    · obtain ⟨e⟩ := spherePi_one_unit (i := k + 2) (by omega)
      have : Subsingleton (SpherePi 1 (k + 2)) := (Additive.ofMul.trans e.toEquiv).subsingleton
      exact isMulTorsion_of_subsingleton _
    · exact isMulTorsion_spherePi_odd j k hlt

/-- $`\pi_i(S^n) \otimes \mathbb{Q} = 0` for $`i \geq 2` unless $`i = n`, or $`n` is even and
$`i = 2n - 1`. -/
theorem nonempty_spherePi_tensor_zero {n i : ℕ} [Nontrivial (Fin i)] [NeZero i] (hn : 1 ≤ n)
    (h : i ≠ n) (h' : ¬ (Even n ∧ i + 1 = 2 * n)) :
    Nonempty (Additive (SpherePi n i) ⊗[ℤ] ℚ ≃+ Unit) := by
  have hi : 2 ≤ i := Fin.nontrivial_iff_two_le.1 inferInstance
  have ht := isMulTorsion_spherePi hn hi h h'
  have : Subsingleton (Additive (SpherePi n i) ⊗[ℤ] ℚ) := by
    refine subsingleton_tensorProduct_rat fun a ↦ ?_
    exact (isOfFinAddOrder_ofMul_iff (x := a.toMul)).2 (ht a.toMul)
  exact nonempty_addEquiv_unit _

/-- $`\pi_i(S^n) \otimes \mathbb{Q} \cong \mathbb{Q}` for $`i = n`, and for $`n` even and
$`i = 2n - 1`. -/
theorem nonempty_spherePi_tensor_rat {n i : ℕ} [Nontrivial (Fin i)] [NeZero i]
    (h : i = n ∨ (Even n ∧ i + 1 = 2 * n)) :
    Nonempty (Additive (SpherePi n i) ⊗[ℤ] ℚ ≃+ ℚ) := by
  have hi : 2 ≤ i := Fin.nontrivial_iff_two_le.1 inferInstance
  rcases h with rfl | ⟨he, h⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨e⟩ := spherePi_self m
    exact ⟨((TensorProduct.congr e.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)).trans
      (TensorProduct.lid ℤ ℚ)).toAddEquiv⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    obtain rfl : i = 2 * m + 3 := by omega
    exact nonempty_rational_hopf ((Nat.even_add.1 he).2 even_two)

/-- $`\pi^s_k \otimes \mathbb{Q} = 0` for $`k > 0`: by Freudenthal's theorem
(`surjective_stableStemι`) the stable stem is a quotient of $`\pi_{k+n}(S^n)` with $`n = 2k + 3`
odd, a torsion group. -/
theorem nonempty_stableStem_tensor_zero {k : ℕ} (hk : k ≠ 0) :
    Nonempty (StableStem (k : ℤ) ⊗[ℤ] ℚ ≃+ Unit) := by
  have : Subsingleton (StableStem (k : ℤ) ⊗[ℤ] ℚ) := by
    refine subsingleton_tensorProduct_rat fun a ↦ ?_
    obtain ⟨b, rfl⟩ := surjective_stableStemι (k := k) (j := 2 * k + 1) (by omega) a
    have hodd : ¬ (Even (2 * k + 1 + 2) ∧ k + (2 * k + 1) + 2 + 1 = 2 * (2 * k + 1 + 2)) := by
      rintro ⟨⟨a, ha⟩, -⟩
      omega
    have ht := isMulTorsion_spherePi (n := 2 * k + 1 + 2) (i := k + (2 * k + 1) + 2)
      (by omega) (by omega) (by omega) hodd b.toMul
    exact AddMonoidHom.isOfFinAddOrder _ ((isOfFinAddOrder_ofMul_iff (x := b.toMul)).2 ht)
  exact nonempty_addEquiv_unit _

end

end AtlasOfSpheres.RationalSphere
