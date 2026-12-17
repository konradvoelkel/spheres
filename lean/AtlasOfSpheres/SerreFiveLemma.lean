import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

/-!
# A finite five lemma for maps of Serre fibrations

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. The proofs
are those of TauCeti's `SerreFibration/WeakHomotopyEquivalence.lean`
(`isWeakHomotopyEquivalence_of_commSq`), with the degrees counted.

For a commutative square `f ≫ p' = p ≫ g` of Serre fibrations in which the map `g` of bases is a
weak homotopy equivalence (in the application: the identity), if for every `b` the map of fibres
`p⁻¹(b) → p'⁻¹(g b)` is `m`-connected, then `f` is `m`-connected
(`AtlasOfSpheres.isNConnected_of_commSq`).

The degrees: `π_k(f)` is onto for `k ≤ m` and one-to-one for `k < m`. In the five lemma, onto on
`π_k` of the total space uses *onto* on `π_k` of the fibre and *one-to-one* on `π_{k-1}`; one-to-one
on `π_k` uses one-to-one on `π_k` of the fibre and onto on `π_{k}` of the fibre, nothing higher.
-/

open CategoryTheory Function Set
open scoped Topology Topology.Homotopy

universe u

namespace AtlasOfSpheres

open TauCeti TauCeti.TopCat

variable {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}

section Comparison

variable (sq : CommSq f p p' g) {b : B} (e : p.fiber b) {N : Type*} {x' : E'}

private theorem map_map_fiberι (hx : f e.val = x') (w : HomotopyGroup N (p.fiber b) e) :
    HomotopyGroup.map f.hom hx
        (HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) w) =
      HomotopyGroup.map (p'.fiberι (g b)).hom
        ((TopCat.Hom.fiberι_apply p' (g b) _).trans ((sq.fiberMap_apply_coe b e).trans hx))
        (HomotopyGroup.map (sq.fiberMap b).hom rfl w) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (sq.fiberMap_comp_fiberι b)).symm _ _ w

include sq in
private theorem map_proj_map (hx : f e.val = x') (hx' : p' x' = g b)
    (x : HomotopyGroup N E e.val) :
    HomotopyGroup.map p'.hom hx' (HomotopyGroup.map f.hom hx x) =
      HomotopyGroup.map g.hom rfl (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) x)
          := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom sq.w) _ _ x

variable {sq}

private theorem card_option (N : Type*) [Finite N] : Nat.card (Option N) = Nat.card N + 1 := by
  have := Fintype.ofFinite N
  simp [Nat.card_eq_fintype_card]

/-- Onto on `π_{k}` of the total space, `k = |N| + 1 ≤ m`. -/
private theorem surjective_map_option {m : ℕ} (hp : serreFibrations p) (hp' : serreFibrations p')
    [Finite N] (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : (sq.fiberMap b).hom.IsNConnected m) (hN : Nat.card N + 1 ≤ m) (hx : f e.val = x') :
    Surjective (HomotopyGroup.map (N := Option N) f.hom hx) := by
  classical
  obtain rfl : (sq.fiberMap b e).val = x' := (sq.fiberMap_apply_coe b e).trans hx
  have hx' := Set.mem_singleton_iff.1 (sq.fiberMap b e).property
  have hinj : Injective (HomotopyGroup.map (N := N) (sq.fiberMap b).hom
      (rfl : sq.fiberMap b e = sq.fiberMap b e)) := hfib.map_injective N (by omega) e
  have hsurj : Surjective (HomotopyGroup.map (N := Option N) (sq.fiberMap b).hom
      (rfl : sq.fiberMap b e = sq.fiberMap b e)) :=
    hfib.map_surjective (Option N) (by rw [card_option]; exact hN) e
  intro x
  obtain ⟨y, hy⟩ := (hg.map_bijective (Option N) b).2 (HomotopyGroup.map p'.hom hx' x)
  have hy0 : fibrationBoundary hp e y = ⟦GenLoop.const⟧ := by
    apply hinj
    rw [← fibrationBoundary_map sq hp hp', hy, HomotopyGroup.map_mk, GenLoop.map_const]
    exact (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp').1 ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).2 hy0
  have hw : HomotopyGroup.map p'.hom hx' (x * (HomotopyGroup.map f.hom hx z)⁻¹) = 1 := by
    rw [HomotopyGroup.map_mul, HomotopyGroup.map_inv, map_proj_map sq e hx hx', hz, hy,
      mul_inv_cancel]
  obtain ⟨w, hw⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp').2
    (hw.trans HomotopyGroup.mk_const_eq_one.symm)
  obtain ⟨v, rfl⟩ := hsurj w
  refine ⟨HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) v * z, ?_⟩
  rw [HomotopyGroup.map_mul, map_map_fiberι sq e hx, hw, inv_mul_cancel_right]

/-- One-to-one on `π_{k}` of the total space, `k = |N| + 1 < m`. -/
private theorem injective_map_option {m : ℕ} (hp : serreFibrations p) (hp' : serreFibrations p')
    [Finite N] (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : (sq.fiberMap b).hom.IsNConnected m) (hN : Nat.card N + 1 < m) (hx : f e.val = x') :
    Injective (HomotopyGroup.map (N := Option N) f.hom hx) := by
  classical
  obtain rfl : (sq.fiberMap b e).val = x' := (sq.fiberMap_apply_coe b e).trans hx
  have hinj : Injective (HomotopyGroup.map (N := Option N) (sq.fiberMap b).hom
      (rfl : sq.fiberMap b e = sq.fiberMap b e)) :=
    hfib.map_injective (Option N) (by rw [card_option]; exact hN) e
  have hsurj : Surjective (HomotopyGroup.map (N := Option N) (sq.fiberMap b).hom
      (rfl : sq.fiberMap b e = sq.fiberMap b e)) :=
    hfib.map_surjective (Option N) (by rw [card_option]; omega) e
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := Option N) f.hom hx)).2
    fun x hx1 ↦ ?_
  rw [HomotopyGroup.mapHom_apply] at hx1
  have hpx : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) x = 1 := by
    apply (hg.map_bijective (Option N) b).1
    rw [← map_proj_map sq e hx (Set.mem_singleton_iff.1 (sq.fiberMap b e).property), hx1,
      HomotopyGroup.map_one, HomotopyGroup.map_one]
  obtain ⟨w, rfl⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp).2
    (hpx.trans HomotopyGroup.mk_const_eq_one.symm)
  obtain ⟨y', hy'⟩ : HomotopyGroup.map (sq.fiberMap b).hom rfl w ∈
      range (fibrationBoundary hp' (sq.fiberMap b e)) := by
    rw [mem_range_fibrationBoundary_iff hp', HomotopyGroup.mk_const_eq_one, ← hx1,
      map_map_fiberι sq e hx]
  obtain ⟨y, rfl⟩ := (hg.map_bijective (Option (Option N)) b).2 y'
  rw [fibrationBoundary_map sq hp hp'] at hy'
  rw [← hinj hy', ← HomotopyGroup.mk_const_eq_one]
  exact (mem_range_fibrationBoundary_iff hp).1 ⟨y, rfl⟩

/-- Injectivity on path components, within a fibre (needs `0 < m`). -/
private theorem joined_of_joined_map_of_fiber {m : ℕ} (hm : 0 < m) (hp : serreFibrations p)
    (hp' : serreFibrations p') (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : (sq.fiberMap b).hom.IsNConnected m) (y : p.fiber b)
    (h : Joined (f e.val) (f y.val)) : Joined e.val y.val := by
  obtain ⟨y', hy'⟩ := (joined_iff_mem_range_fibrationBoundary hp' (e := sq.fiberMap b e)
    (sq.fiberMap b y)).1 <| by rwa [sq.fiberMap_apply_coe, sq.fiberMap_apply_coe]
  obtain ⟨γ, rfl⟩ := (hg.map_bijective (Option (Fin 0)) b).2 y'
  rw [fibrationBoundary_map sq hp hp'] at hy'
  refine (joined_iff_mem_range_fibrationBoundary hp (e := e) y).2
    ⟨γ, (hfib.map_injective (Fin 0) (by simpa using hm) e) (hy'.trans ?_)⟩
  rw [HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
    rw [GenLoop.map_apply, genLoopHomeoOfIsEmpty_symm_apply, genLoopHomeoOfIsEmpty_symm_apply])

end Comparison

section Components

variable {sq : CommSq f p p' g}

private theorem exists_joined_of_commSq {m : ℕ} (hp' : serreFibrations p')
    (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsNConnected m) (x' : E') :
    ∃ x, Joined (f x) x' := by
  obtain ⟨b, hb⟩ := hg.exists_joined (p' x')
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp' hb.somePath.symm
  have hΓ1 : p' (Γ 1) = g b := (congrFun hΓ 1).trans hb.somePath.symm.target
  obtain ⟨y, hy⟩ := (hfib b).exists_joined ⟨Γ 1, hΓ1⟩
  have hyE : Joined (f y.val) (Γ 1) := by
    simpa only [sq.fiberMap_apply_coe] using hy.map continuous_subtypeVal
  exact ⟨y.val, hyE.trans (Joined.symm ⟨⟨Γ, hΓ0, rfl⟩⟩)⟩

private theorem joined_of_joined_map {m : ℕ} (hm : 0 < m) (hp : serreFibrations p)
    (hp' : serreFibrations p') (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsNConnected m) {a₁ a₂ : E}
    (h : Joined (f a₁) (f a₂)) : Joined a₁ a₂ := by
  have hpa : Joined (p a₂) (p a₁) := by
    rw [← hg.joined_iff]
    have hw (a : E) : g (p a) = p' (f a) := (ConcreteCategory.congr_hom sq.w a).symm
    rw [hw, hw]
    exact h.symm.map p'.hom.continuous
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp hpa.somePath
  have hΓ1 : p (Γ 1) = p a₁ := (congrFun hΓ 1).trans hpa.somePath.target
  have h₂ : Joined a₂ (Γ 1) := ⟨⟨Γ, hΓ0, rfl⟩⟩
  exact (joined_of_joined_map_of_fiber (sq := sq) ⟨a₁, rfl⟩ hm hp hp' hg (hfib (p a₁))
    ⟨Γ 1, hΓ1⟩ (h.trans (h₂.map f.hom.continuous))).trans h₂.symm

end Components

/-- **A finite five lemma for Serre fibrations.** For a commutative square `f ≫ p' = p ≫ g` of
Serre fibrations with `g` a weak homotopy equivalence of the bases, if the map of fibres
`p⁻¹(b) → p'⁻¹(g b)` is `m`-connected for every `b : B`, then `f` is `m`-connected. -/
theorem isNConnected_of_commSq {m : ℕ} (hp : serreFibrations p) (hp' : serreFibrations p')
    (sq : CommSq f p p' g) (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsNConnected m) : f.hom.IsNConnected m := by
  refine ⟨exists_joined_of_commSq hp' hg hfib, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
  · cases k with
    | zero =>
      exact HomotopyGroup.map_injective_of_isEmpty_of_joined f.hom rfl
        fun _ _ ↦ joined_of_joined_map hk hp hp' hg hfib
    | succ n =>
      rw [HomotopyGroup.map_eq_congrEquiv_symm_comp (M := Fin (n + 1)) (N := Option (Fin n))
        f.hom (rfl : f.hom x = f.hom x) (finSuccEquiv n)]
      refine (Equiv.injective _).comp
        ((injective_map_option ⟨x, rfl⟩ hp hp' hg (hfib (p x)) ?_ rfl).comp (Equiv.injective _))
      simpa using hk
  · cases k with
    | zero =>
      exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined f.hom rfl
        (exists_joined_of_commSq hp' hg hfib)
    | succ n =>
      rw [HomotopyGroup.map_eq_congrEquiv_symm_comp (M := Fin (n + 1)) (N := Option (Fin n))
        f.hom (rfl : f.hom x = f.hom x) (finSuccEquiv n)]
      refine (Equiv.surjective _).comp
        ((surjective_map_option ⟨x, rfl⟩ hp hp' hg (hfib (p x)) ?_ rfl).comp (Equiv.surjective _))
      simpa using hk

end AtlasOfSpheres
