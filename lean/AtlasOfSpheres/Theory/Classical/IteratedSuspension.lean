module

public import AtlasOfSpheres.Theory.Classical.Freudenthal

/-!
# The iterated suspension as a map, and sections of maps to iterated loop spaces

For $`m \geq 2` there is a based map $`g : S^m \to \Omega^c S^{m+c}` that induces bijections on
$`\pi_k` for $`1 \leq k \leq 2m - 2` (`AtlasOfSpheres.Freudenthal.exists_iteratedSuspension`): the
composite of the maps $`\sigma : S^n \to \Omega S^{n+1}`, by Freudenthal's theorem.

Let $`J : Z \to L` be a based map to a space that receives such a map $`g : S^m \to L`. If $`J` is
onto on $`\pi_m`, then $`g` factors through $`J` up to homotopy, and so the homomorphism $`J_*` has
a section on every $`\pi_k` on which $`g_*` is bijective
(`AtlasOfSpheres.Freudenthal.exists_section_of_surjective`).

## Main results

* `AtlasOfSpheres.Freudenthal.exists_iteratedSuspension`
* `AtlasOfSpheres.Freudenthal.exists_section_of_surjective`

*Generality.* The second theorem holds for all based spaces. The first is Freudenthal's range
without the edge $`k = 2m - 1`, where $`g_*` is only onto.

No source was read for this file.
-/

@[expose] public section

open TauCeti ContinuousMap Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres.Freudenthal

universe u v

/-- `Ω(Ω^c Y) ≅ Ω^{c+1} Y`. -/
def loopIteratedHomeomorph (Y : Type u) [TopologicalSpace Y] (y : Y) (c : ℕ) :
    Path (GenLoop.const : Ω^ (Fin c) Y y) GenLoop.const ≃ₜ Ω^ (Fin (c + 1)) Y y :=
  ((GenLoop.homeomorphOfUnique (Fin 1)).symm.trans (GenLoop.genLoopGenLoopEquiv y)).trans
    (GenLoop.congr y (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 c))))

/-- The constant loop goes to the constant cube. -/
lemma loopIteratedHomeomorph_refl (Y : Type u) [TopologicalSpace Y] (y : Y) (c : ℕ) :
    loopIteratedHomeomorph Y y c (Path.refl _) = GenLoop.const := by
  have h : (GenLoop.homeomorphOfUnique (X := Ω^ (Fin c) Y y) (x := GenLoop.const) (Fin 1)).symm
      (Path.refl _) = GenLoop.const := by
    rw [Homeomorph.symm_apply_eq, GenLoop.homeomorphOfUnique_const]
  rw [loopIteratedHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply, h]
  rfl

/-- A bijection on `π_{k+2}` gives a bijection of the loop map on `π_{k+1}`. -/
lemma bijective_map_loopMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (k : ℕ)
    (h : Function.Bijective (HomotopyGroup.map (N := Fin (k + 2)) f hf)) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) (f.loopMap hf)
      (f.loopMap_refl hf)) := by
  rw [← (HomotopyGroup.pathLoopSpaceMulEquiv k).bijective.of_comp_iff']
  have key : HomotopyGroup.pathLoopSpaceMulEquiv k ∘ HomotopyGroup.map (N := Fin (k + 1))
      (f.loopMap hf) (f.loopMap_refl hf) =
      HomotopyGroup.map f hf ∘ HomotopyGroup.pathLoopSpaceMulEquiv k :=
    funext fun a ↦ f.pathLoopSpaceMulEquiv_map hf (f.loopMap hf) (f.loopMap_apply hf) k a
  rw [key]
  exact h.comp (HomotopyGroup.pathLoopSpaceMulEquiv k).bijective

/-- The map `σ` is bijective on `π_{k+1}` in Freudenthal's range. -/
lemma bijective_map_suspensionLoop {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : k + 2 < 2 * n) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) (suspensionLoop n)
      (suspensionLoop_pt n)) := by
  rw [← (HomotopyGroup.pathLoopSpaceMulEquiv k).bijective.of_comp_iff']
  convert bijective_sphereSuspensionHom (n := n) (m := k) (by omega) using 1
  exact funext fun a ↦ (sphereSuspensionHom_eq n k a).symm

/-- *The iterated suspension* as a based map $`S^m \to \Omega^c S^p`, $`p = m + c`: it is bijective
on $`\pi_{k+1}` for $`k + 2 < 2m`. -/
theorem exists_iteratedSuspension (c : ℕ) : ∀ (m p : ℕ), 2 ≤ m → m + c = p →
    ∃ (g : C(Sphere m, Ω^ (Fin c) (Sphere p) (Sphere.pt p)))
      (hg : g (Sphere.pt m) = GenLoop.const), ∀ k, k + 2 < 2 * m →
        Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) g hg) := by
  induction c with
  | zero =>
    rintro m _ hm rfl
    let e := (_root_.genLoopHomeoOfIsEmpty (Fin 0) (Sphere.pt m)).symm
    have he : e (Sphere.pt m) = GenLoop.const := GenLoop.ext _ _ fun _ ↦ rfl
    exact ⟨e.toContinuousMap, he, fun k _ ↦
      (HomotopyGroup.homeomorphEquivOfEq (N := Fin (k + 1)) e he).bijective⟩
  | succ c ih =>
    intro m p hm hp
    have : NeZero m := ⟨by omega⟩
    obtain ⟨g, hg, hb⟩ := ih (m + 1) p (by omega) (by omega)
    let e := loopIteratedHomeomorph (Sphere p) (Sphere.pt p) c
    refine ⟨e.toContinuousMap.comp ((g.loopMap hg).comp (suspensionLoop m)), ?_, fun k hk ↦ ?_⟩
    · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, suspensionLoop_pt,
        ContinuousMap.loopMap_refl]
      exact loopIteratedHomeomorph_refl _ _ c
    · have h1 := bijective_map_suspensionLoop hm hk
      have h2 := bijective_map_loopMap g hg k (hb (k + 1) (by omega))
      have h3 := (HomotopyGroup.homeomorphEquivOfEq (N := Fin (k + 1)) e
        (loopIteratedHomeomorph_refl _ _ c)).bijective
      convert h3.comp (h2.comp h1) using 1
      rw [HomotopyGroup.map_comp_map]
      exact (HomotopyGroup.map_comp_map _ _ _ _).symm

/-- *A map that is onto on* $`\pi_m` *and has a comparison map from* $`S^m` *splits on homotopy
groups*, wherever the comparison map is bijective.

Proof: the class of $`g` in $`\pi_m(L)` is $`J_*[\rho]`. So $`g` is homotopic to $`J \circ r`,
relative to the base point, for the map $`r : S^m \to Z` of `ρ`, and $`r_* \circ g_*^{-1}` is a
section. -/
theorem exists_section_of_surjective {Z : Type u} {L : Type v} [TopologicalSpace Z]
    [TopologicalSpace L] {z : Z} {l : L} {m : ℕ} [NeZero m] (g : C(Sphere m, L))
    (hg : g (Sphere.pt m) = l) (J : C(Z, L)) (hJ : J z = l)
    (hs : Function.Surjective (HomotopyGroup.map (N := Fin m) J hJ))
    {K : Type*} [DecidableEq K] [Nonempty K]
    (hb : Function.Bijective (HomotopyGroup.map (N := K) g hg)) :
    ∃ τ : HomotopyGroup K L l →* HomotopyGroup K Z z, ∀ a, HomotopyGroup.map J hJ (τ a) = a := by
  obtain ⟨a, ha⟩ := hs ⟦GenLoop.map g hg (sphereGenLoop m)⟧
  obtain ⟨ρ, rfl⟩ := Quotient.exists_rep a
  have h1 : GenLoop.Homotopic (GenLoop.map J hJ ρ) (GenLoop.map g hg (sphereGenLoop m)) :=
    Quotient.exact ha
  rw [GenLoop.homotopic_iff_toSphere, GenLoop.toSphere_map, GenLoop.toSphere_map] at h1
  have h2 : GenLoop.toSphere (sphereGenLoop m) = ContinuousMap.id _ := by
    ext1 s
    obtain ⟨y, rfl⟩ := cubeToSphere_surjective m s
    rw [GenLoop.toSphere_cubeToSphere, sphereGenLoop_apply, ContinuousMap.id_apply]
  rw [h2, ContinuousMap.comp_id] at h1
  have hr : GenLoop.toSphere ρ (Sphere.pt m) = z := GenLoop.toSphere_sphereNorthPole ρ
  let e := MulEquiv.ofBijective (HomotopyGroup.mapHom (N := K) g hg) hb
  refine ⟨(HomotopyGroup.mapHom (GenLoop.toSphere ρ) hr).comp e.symm.toMonoidHom, fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := e.surjective a
  change HomotopyGroup.map J hJ (HomotopyGroup.map _ hr (e.symm (e b))) = HomotopyGroup.map g hg b
  rw [e.symm_apply_apply]
  refine (congrFun (HomotopyGroup.map_comp_map _ _ _ _) b).trans ?_
  exact congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := K)
    (by rw [ContinuousMap.comp_apply, hr, hJ]) (mem_singleton _) h1) b

end AtlasOfSpheres.Freudenthal

end
