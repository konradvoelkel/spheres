import AtlasOfSpheres.Theory.Classical.LoopPowers
import AtlasOfSpheres.Theory.Foundations.RationalSphere
import AtlasOfSpheres.Theory.Foundations.SerreAcyclic

/-!
# The homotopy groups of odd spheres are torsion above the dimension

*Theorem* (Serre). For `n ≥ 3` odd and `k > n`, every element of `πₖ(Sⁿ)` has finite order
(`AtlasOfSpheres.LoopPowers.isMulTorsion_spherePi_odd`).

*Proof*, by induction on `n`, together with the statement that every `K(ℤ, n)` has the rational
homology of `Sⁿ`. Write `n = m + 3` with `m` even.

1. The powers of the class of degree `m + 2` detect the rational homology of `ΩSⁿ`
   (`AtlasOfSpheres.LoopPowers.exists_cupPow_ne_zero`). Hence `H_q(ΩSⁿ) ≅ H_{q+m+2}(ΩSⁿ)`, and a map
   to `ΩSⁿ` from a space without rational homology in degree `m + 2` is zero on rational homology in
   positive degrees.
2. Let `E → ΩSⁿ` be the `(m + 2)`-connected cover. Its fibres are spaces `K(ℤ, m + 1)`, which by
   induction have the rational homology of `Sᵐ⁺¹`. So
   `AtlasOfSpheres.Gysin.isZero_homology_of_simplyConnected` applies: `E` has no rational homology
   in positive degrees.
3. By the Hurewicz theorem modulo torsion the homotopy groups of `E` are torsion. They are those of
   `ΩSⁿ` above degree `m + 2`.
4. The homotopy fibre of `Sⁿ → K(ℤ, n)` then has torsion homotopy groups, hence no rational
   homology, and `Sⁿ → K(ℤ, n)` is an isomorphism on rational homology.

## Main results

* `AtlasOfSpheres.LoopPowers.mulSphereEquiv`: `H_q(ΩSⁿ⁺¹) ≅ H_{q+n}(ΩSⁿ⁺¹)`, `n` even.
* `AtlasOfSpheres.LoopPowers.homologyMap_eq_zero`: the vanishing in step 1.
* `AtlasOfSpheres.LoopPowers.eilenbergMacLaneSphere_odd`: the rational homology of `K(ℤ, n)`, `n`
  odd.
* `AtlasOfSpheres.LoopPowers.isMulTorsion_spherePi_odd`: the theorem.

*Generality.* The results on the homology of `ΩSⁿ⁺¹` hold over every field of characteristic zero.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505. The theorem is his; no statement was read for this file, and the arrangement of the proof
  with the loops and their cover is ours.
-/

open CategoryTheory Limits AlgebraicTopology TauCeti TauCeti.TopCat MonoidalCategory
open scoped Topology Topology.Homotopy ContinuousMap

namespace AtlasOfSpheres.LoopPowers

open FibreHomology LoopCup Freudenthal

noncomputable section

section Dimensions

variable {F : Type} [Field F] [CharZero F] {m : ℕ}

/-- The map `z ↦ ρ_*([Sⁿ] × z)` is injective: if a power of `x` detects `z`, the next one detects
its image. -/
theorem injective_mulSphere (hm : Even (m + 2))
    (hlow : ∀ i, 0 < i → i < m + 2 → Subsingleton (Hom' F i (ML m))) (q : ℕ) (z : Hom' F q (ML m))
    (h : mulSphere F m q z = 0) : z = 0 := by
  obtain ⟨x, hx⟩ := exists_slantEquiv_eq_one F m
  by_contra hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine kronecker_one_ne_zero hz ((kronecker_cupPow_mulSphere hm hx 0 z).symm.trans ?_)
    exact (congrArg _ h).trans (map_zero _)
  obtain ⟨j, rfl, hj⟩ := exists_cupPow_ne_zero hm hx hlow q hq z hz
  have h' := (kronecker_cupPow_mulSphere hm hx (j + 1) z).symm.trans
    ((congrArg _ h).trans (map_zero _))
  change (ML m).singularKronecker F _ (((j : F) + 2) • cupPow x j) z = (0 : F) at h'
  rw [map_smul] at h'
  have h2 : (j : F) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + 1)
  exact smul_ne_zero h2 hj h'

/-- *The rational homology of `ΩSⁿ⁺¹` is periodic*: `H_q(ΩSⁿ⁺¹) ≅ H_{q+n}(ΩSⁿ⁺¹)` for `n` even, over
a field of characteristic zero. -/
def mulSphereEquiv (hm : Even (m + 2))
    (hlow : ∀ i, 0 < i → i < m + 2 → Subsingleton (Hom' F i (ML m))) (q : ℕ) :
    Hom' F q (ML m) ≃ₗ[F] Hom' F (q + (m + 1 + 1)) (ML m) :=
  let l : Hom' F q (ML m) →ₗ[F] Hom' F (q + (m + 1 + 1)) (ML m) :=
    (((singularHomologyFunctor (ModuleCat.{0} F) (q + (m + 1 + 1))).obj (𝟙_ _)).map
      (loopMul m)).hom ∘ₗ TopCat.singularHomologyCrossBilinear F _ _ (m + 1 + 1) q
        (q + (m + 1 + 1)) (by omega) (singularHomologyTopCatSphereGenerator F (m + 1))
  LinearEquiv.ofBijective l ⟨(injective_iff_map_eq_zero l).2 fun z hz ↦
    injective_mulSphere hm hlow q z hz, surjective_mulSphere q⟩

/-- The homology of `ΩSⁿ⁺¹` is finite-dimensional in each degree. -/
theorem finite_homology (hm : Even (m + 2))
    (hlow : ∀ i, 0 < i → i < m + 2 → Subsingleton (Hom' F i (ML m))) (q : ℕ) :
    Module.Finite F (Hom' F q (ML m)) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Module.finite_of_finrank_eq_succ (n := 0)
        (TauCeti.finrank_singularHomology₀_eq_one (k := F) (ML m))
    rcases lt_or_ge q (m + 2) with h | h
    · have := hlow q hq h
      infer_instance
    obtain ⟨r, rfl⟩ : ∃ r, q = r + (m + 1 + 1) := ⟨q - (m + 2), by omega⟩
    have := ih r (by omega)
    exact Module.Finite.equiv (mulSphereEquiv hm hlow r)

/-- A map to the loops of an odd sphere from a space without cohomology in degree `n` is zero on
homology in positive degrees. -/
theorem homologyMap_eq_zero (hm : Even (m + 2))
    (hlow : ∀ i, 0 < i → i < m + 2 → Subsingleton (Hom' F i (ML m))) {S : TopCat.{0}}
    (hS : IsZero ((H F (m + 2)).obj S)) (g : S ⟶ ML m) (e : ℕ) (he : e ≠ 0) :
    (H F e).map g = 0 := by
  obtain ⟨x, hx⟩ := exists_slantEquiv_eq_one F m
  have hgx : TopCat.singularCohomologyMap g _ x = 0 := by
    have : Injective (𝟙_ (ModuleCat.{0} F)) := ModuleCat.injective_of_isSemisimpleRing F _
    refine (S.singularKronecker_bijective F (0 + (m + 1 + 1))).1 ?_
    refine IsZero.eq_of_src ?_ _ _
    have h : 0 + (m + 1 + 1) = m + 2 := by omega
    rw [h]
    exact hS
  ext z
  by_contra hz
  obtain ⟨j, rfl, hj⟩ := exists_cupPow_ne_zero hm hx hlow e (Nat.pos_of_ne_zero he) _ hz
  have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality g F _ (cupPow x j)) z
  refine hj (n₁.symm.trans ?_)
  rw [singularCohomologyMap_cupPow_eq_zero x g hgx j, map_zero]
  rfl

end Dimensions

section Torsion

open RationalSphere

variable (m : ℕ)

/-- The trivial group is torsion. -/
theorem isMulTorsion_of_subsingleton (G : Type) [Monoid G] [Subsingleton G] : IsMulTorsion G :=
  fun g ↦ Subsingleton.elim 1 g ▸ IsOfFinOrder.one

/-- The loops of a sphere form a Hausdorff space. -/
instance t2Space_loopSphere (n : ℕ) : T2Space (LoopSphere n) := by
  have hc : Continuous fun γ : LoopSphere n ↦ γ.toContinuousMap := continuous_induced_dom
  exact T2Space.of_injective_continuous
    (fun _ _ h ↦ Path.ext (congrArg (fun f : C(unitInterval, _) ↦ ⇑f) h)) hc

/-- The loops of `Sⁿ⁺¹` as a topological space. -/
abbrev LS : TopCat.{0} := TopCat.of (LoopSphere (m + 2))

/-- The comparison of the loops with the Moore loops is an isomorphism on homology. -/
theorem isIso_loopToMoore (F : Type) [Field F] (q : ℕ) :
    IsIso ((H F q).map (TopCat.ofHom (loopToMoore (m + 2)) : LS m ⟶ ML m)) :=
  (isWeakHomotopyEquivalence_loopToMoore (m + 2)).isIso_singularHomologyMap (ModuleCat.of F F) q

/-- `ΩSᵐ⁺³` has no rational homology in the degrees `1, …, m + 1`. -/
theorem subsingleton_homology_low (i : ℕ) (hi : 0 < i) (h : i < m + 2) :
    Subsingleton (Hom' ℚ i (ML m)) := by
  have h₁ := (forall_isMulTorsion_homotopyGroup_iff_forall_subsingleton_singularHomology
    (Path.refl (Sphere.pt (m + 2 + 1))) (m + 1)).1 (fun j hj ↦ by
      have : Subsingleton (π_ (j + 2) (LoopSphere (m + 2)) (Path.refl _)) :=
        (subsingleton_homotopyGroup_loopSpace_iff _ _).2 (subsingleton_spherePi (by omega) _)
      exact isMulTorsion_of_subsingleton _) i hi.ne' (by omega)
  have := isIso_loopToMoore m ℚ i
  exact (asIso ((H ℚ i).map (TopCat.ofHom (loopToMoore (m + 2)) :
    LS m ⟶ ML m))).toLinearEquiv.toEquiv.subsingleton_congr.1 h₁

variable {m}

/-- The `(m + 2)`-connected cover of the loops has no rational homology in positive degrees. -/
theorem isZero_homology_nConnectedCover (hm : Even (m + 2)) (hK : EilenbergMacLaneSphere ℚ (m + 1))
    (q : ℕ) (hq : q ≠ 0) :
    IsZero ((H ℚ q).obj (nConnectedCover (m + 2) (LS m) (Path.refl (Sphere.pt (m + 2 + 1))))) := by
  let x : LS m := Path.refl (Sphere.pt (m + 2 + 1))
  let E := nConnectedCover (m + 2) (LS m) x
  let p : E ⟶ LS m := nConnectedCoverProj (m + 2) (LS m) x
  let l : LS m ⟶ ML m := TopCat.ofHom (loopToMoore (m + 2))
  have hl (i : ℕ) : IsIso ((H ℚ i).map l) := isIso_loopToMoore m ℚ i
  have hlow := subsingleton_homology_low m
  have : PathConnectedSpace (LS m) := inferInstanceAs (PathConnectedSpace (LoopSphere (m + 2)))
  have : SimplyConnectedSpace (LS m) := inferInstanceAs (SimplyConnectedSpace (LoopSphere (m + 2)))
  have : T2Space (LS m) := inferInstanceAs (T2Space (LoopSphere (m + 2)))
  let y : E := nConnectedCoverBasepoint (m + 2) (LS m) x
  have hE (k : ℕ) (hk : k ≤ m + 2) : Subsingleton (π_ k E y) :=
    subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 2) (LS m) x y hk
  have : SimplyConnectedSpace E := by
    have : PathConnectedSpace E :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).2 (hE 0 (by omega))
    have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 (hE 1 (by omega))
    exact simplyConnectedSpace_of_subsingleton_fundamentalGroup y
  have hElow (i : ℕ) (hi : i ≠ 0) (hi' : i ≤ m + 2) : IsZero ((H ℚ i).obj E) :=
    ModuleCat.isZero_iff_subsingleton.2
      ((forall_isMulTorsion_homotopyGroup_iff_forall_subsingleton_singularHomology y (m + 2)).1
        (fun j hj ↦ have := hE (j + 2) hj; isMulTorsion_of_subsingleton _) i hi hi')
  rcases le_or_gt q (m + 2) with h | h
  · exact hElow q hq h
  have h0 (i : ℕ) (hi : i ≠ 0) : (H ℚ i).map p = 0 := by
    have h' := homologyMap_eq_zero hm hlow (hElow (m + 2) (by omega) le_rfl) (p ≫ l) i hi
    rw [Functor.map_comp] at h'
    exact (cancel_mono ((H ℚ i).map l)).1 (h'.trans zero_comp.symm)
  have hπ : ∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k (LS m) x) := fun k _ hk ↦
    (subsingleton_homotopyGroup_loopSpace_iff _ _).2 (subsingleton_spherePi (by omega) _)
  have hfib (b : LS m) : ∃ y, IsEilenbergMacLaneSpace (Multiplicative ℤ) (m + 1) (p.fiber b) y := by
    obtain ⟨y, hy⟩ := isEilenbergMacLaneSpace_fiber_nConnectedCoverProj (LS m) x m hπ b
    obtain ⟨e⟩ := spherePi_self (m + 1)
    exact ⟨y, hy.of_mulEquiv ((HomotopyGroup.pathLoopSpaceMulEquiv (m + 1)).trans
      (AddEquiv.toMultiplicativeRight e))⟩
  have hS (b : LS m) : HasSphereHomology ℚ (m + 1) (p.fiber b) := hK _ _ (hfib b).choose_spec
  let e (i : ℕ) := asIso ((H ℚ i).map l)
  exact Gysin.isZero_homology_of_simplyConnected ℚ (serreFibrations_nConnectedCoverProj _ _ _)
    (d := m + 1) (by omega) (fun b ↦ (isEilenbergMacLaneSpace_iff.1 (hfib b).choose_spec).1)
    (fun b ↦ (hS b).isZero) (fun b ↦ (hS b).finrank_eq_one) h0
    (fun i ↦ have := finite_homology hm hlow i; Module.Finite.equiv (e i).toLinearEquiv.symm)
    (fun i ↦ (e _).toLinearEquiv.finrank_eq.trans
      ((mulSphereEquiv hm hlow i).finrank_eq.symm.trans (e i).toLinearEquiv.finrank_eq.symm))
    q (by omega)

/-- *The homotopy groups of an odd sphere are torsion above its dimension*, given the rational
homology of `K(ℤ, n - 1)`. -/
theorem isMulTorsion_spherePi_of_eilenbergMacLaneSphere (hm : Even (m + 2))
    (hK : EilenbergMacLaneSphere ℚ (m + 1)) (k : ℕ) (hk : m + 3 < k + 2) :
    IsMulTorsion (SpherePi (m + 3) (k + 2)) := by
  let x : LS m := Path.refl (Sphere.pt (m + 2 + 1))
  have : PathConnectedSpace (LS m) := inferInstanceAs (PathConnectedSpace (LoopSphere (m + 2)))
  have : T2Space (LS m) := inferInstanceAs (T2Space (LoopSphere (m + 2)))
  let y := nConnectedCoverBasepoint (m + 2) (LS m) x
  have : SimplyConnectedSpace (nConnectedCover (m + 2) (LS m) x) := by
    have : PathConnectedSpace (nConnectedCover (m + 2) (LS m) x) :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).2 (
        subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 2) (LS m) x y
          (Nat.zero_le _))
    have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1
      (subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 2) (LS m) x y
        (k := 1) (by omega))
    exact simplyConnectedSpace_of_subsingleton_fundamentalGroup y
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := (forall_isMulTorsion_homotopyGroup_iff_forall_subsingleton_singularHomology y (j + 2)).2
    (fun i hi _ ↦ ModuleCat.isZero_iff_subsingleton.1
      (isZero_homology_nConnectedCover hm hK i hi)) j le_rfl
  let e := (nConnectedCoverHomotopyGroupMulEquiv (m + 2) (LS m) x (j + 2) (by omega)).trans
    (HomotopyGroup.pathLoopSpaceMulEquiv (j + 1))
  exact fun g ↦ by
    obtain ⟨a, rfl⟩ := e.surjective g
    exact e.toMonoidHom.isOfFinOrder (h a)

/-- If the homotopy groups of `Sᵈ` are torsion above its dimension, then `K(ℤ, d)` has the rational
homology of `Sᵈ`. -/
theorem eilenbergMacLaneSphere_of_isMulTorsion {n : ℕ}
    (h : ∀ k, n + 2 < k + 2 → IsMulTorsion (SpherePi (n + 2) (k + 2))) :
    EilenbergMacLaneSphere ℚ (n + 2) := by
  let S : TopCat.{0} := TopCat.of (Sphere (n + 2))
  let x : S := Sphere.pt (n + 2)
  have : T2Space S := inferInstanceAs (T2Space (Sphere (n + 2)))
  have hlow (k : ℕ) (hk : k < n + 2) : Subsingleton (π_ k S x) := subsingleton_spherePi hk _
  have : PathConnectedSpace S :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).2 (hlow 0 (by omega))
  obtain ⟨e⟩ := spherePi_self n
  have hK := (isEilenbergMacLaneSpace_killHomotopyGroups (n + 2) S x fun k _ ↦ hlow k).of_mulEquiv
    (AddEquiv.toMultiplicativeRight e)
  refine eilenbergMacLaneSphere_of_exists hK ?_
  let C := nConnectedCover (n + 2) S x
  let y : C := nConnectedCoverBasepoint (n + 2) S x
  have hC (k : ℕ) (hk : k ≤ n + 2) : Subsingleton (π_ k C y) :=
    subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 2) S x y hk
  have : SimplyConnectedSpace C := by
    have : PathConnectedSpace C :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).2 (hC 0 (by omega))
    have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 (hC 1 (by omega))
    exact simplyConnectedSpace_of_subsingleton_fundamentalGroup y
  have hπ (j : ℕ) : IsMulTorsion (π_ (j + 2) C y) := by
    rcases le_or_gt (j + 2) (n + 2) with hj | hj
    · have := hC _ hj
      exact isMulTorsion_of_subsingleton _
    · let e := nConnectedCoverHomotopyGroupMulEquiv (n + 2) S x (j + 2) hj
      intro a
      obtain ⟨b, rfl⟩ := e.symm.surjective a
      exact e.symm.toMonoidHom.isOfFinOrder (h j hj b)
  have := (isEilenbergMacLaneSpace_iff.1 hK).1
  have hi (q : ℕ) := isIso_homologyMap_of_mappingPathFiber (F := ℚ)
    (killHomotopyGroupsIncl (n + 3) S x) (killHomotopyGroupsIncl (n + 3) S x x)
    (inferInstanceAs (PathConnectedSpace C)) (fun i hi ↦ ModuleCat.isZero_iff_subsingleton.2
      ((forall_isMulTorsion_homotopyGroup_iff_forall_subsingleton_singularHomology y i).1
        (fun j _ ↦ hπ j) i hi le_rfl)) q
  have hS : HasSphereHomology ℚ (n + 2) S :=
    (hasSphereHomology_sphere (n + 2) (by omega)).of_iso fun q ↦
      ⟨(H ℚ q).mapIso (TopCat.isoOfHomeo (sphereHomeomorphTopCatSphere.{0} (by simp)))⟩
  exact hS.of_iso fun q ↦ ⟨(asIso ((H ℚ q).map (killHomotopyGroupsIncl (n + 3) S x))).symm⟩

/-- *The rational homology of `K(ℤ, n)` for `n` odd* is that of `Sⁿ`. -/
theorem eilenbergMacLaneSphere_odd (j : ℕ) : EilenbergMacLaneSphere ℚ (2 * j + 1) := by
  induction j with
  | zero => exact eilenbergMacLaneSphere_one
  | succ j ih =>
    exact eilenbergMacLaneSphere_of_isMulTorsion (n := 2 * j + 1) fun k hk ↦
      isMulTorsion_spherePi_of_eilenbergMacLaneSphere (m := 2 * j) ⟨j + 1, by ring⟩ ih k hk

/-- *Serre's theorem for odd spheres*: `πₖ(Sⁿ)` is torsion for `n` odd and `k > n ≥ 3`. -/
theorem isMulTorsion_spherePi_odd (j k : ℕ) (hk : 2 * j + 3 < k + 2) :
    IsMulTorsion (SpherePi (2 * j + 3) (k + 2)) :=
  isMulTorsion_spherePi_of_eilenbergMacLaneSphere (m := 2 * j) ⟨j + 1, by ring⟩
    (eilenbergMacLaneSphere_odd j) k hk

end Torsion

end

end AtlasOfSpheres.LoopPowers
