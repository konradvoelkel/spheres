module

public import AtlasOfSpheres.Theory.Foundations.FibreHomology
public import AtlasOfSpheres.TauCeti
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
public import TauCeti.Topology.Homotopy.MappingPath.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.SerreFibration.MappingPath

/-!
# Connected maps and homology: the step from `m`-connected to `(m + 1)`-connected

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

A map to a simply connected space that is `m`-connected, injective on `Hₘ` and onto on `Hₘ₊₁` is
`(m + 1)`-connected (`isNConnected_succ`): the fibres of its mapping-path fibration have no homology
below degree `m` (`isZero_homology_of_subsingleton`), so none in degree `m` either
(`FibreHomology.isZero_fibre`), and Hurewicz's theorem (TauCeti) kills `πₘ` of the fibres.

* `isNConnected_iff_endpoint`: a map is `n`-connected exactly when its mapping-path fibration is;
* `isZero_homology_of_subsingleton`: a path-connected space with trivial `πₖ` for `k < n` has no
  homology in the degrees `1, …, n - 1`;
* `isNConnected_succ`: the step, for any map to a simply connected space.

These are the general part of the proof of Freudenthal's theorem (`Theory/Classical/Freudenthal.lean`),
kept in its namespace `AtlasOfSpheres.Freudenthal`; `Theory/Foundations/FibreLifting.lean` uses them too.

## Generality

Any map between topological spaces in `Type`, the target simply connected for the step.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Metric AlgebraicTopology TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy ContinuousMap

namespace AtlasOfSpheres.Freudenthal

open FibreHomology (H isZero_fibre)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map is `n`-connected exactly when the endpoint fibration of its mapping-path space is: the
inclusion into the mapping-path space is a weak homotopy equivalence. -/
theorem isNConnected_iff_endpoint (f : C(X, Y)) (n : ℕ) :
    f.IsNConnected n ↔ (MappingPathSpace.endpoint f).IsNConnected n := by
  conv_lhs => rw [← MappingPathSpace.endpoint_comp_incl f]
  exact (MappingPathSpace.isWeakHomotopyEquivalence_incl f).isNConnected_comp_iff'

/-- A path-connected space with trivial `πₖ` for `k < n` has no homology in the degrees
`1, …, n - 1`. -/
theorem isZero_homology_of_subsingleton [Nonempty X] {n : ℕ}
    (hX : ∀ (x : X) k, k < n → Subsingleton (π_ k X x)) {q : ℕ} (h0 : q ≠ 0) (hq : q < n) :
    IsZero ((H ℤ q).obj (TopCat.of X)) := by
  let c : C(X, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  have hsub (k : ℕ) (y : PUnit.{1}) : Subsingleton (π_ k PUnit.{1} y) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦
      congrArg _ (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩
  have hc : c.IsNConnected n := by
    refine ⟨fun y ↦ ⟨Classical.arbitrary X, Joined.refl _⟩, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
    · have := hX x k hk
      exact Function.injective_of_subsingleton _
    · have := hsub k (c x)
      exact fun b ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
  have := hc.isIso_singularHomologyMap ℤ hq
  exact (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
    (TopCat.of PUnit.{1}) h0).of_iso (asIso ((H ℤ q).map (TopCat.ofHom c)))

/-- *The step in the proof of Freudenthal's theorem.* Let $`f \colon X \to Y` be a map to a simply
connected space and $`n = m + 2 \geq 2`. If $`f` is $`n`-connected (bijective on $`\pi_k` for
$`k < n` and onto on $`\pi_n`, at every base point), injective on $`H_n(-; \mathbb{Z})` and onto on
$`H_{n+1}(-; \mathbb{Z})`, then $`f` is $`(n + 1)`-connected.

Proof: replace $`f` by the fibration $`p` of its mapping path space; $`f` is $`n`-connected exactly
when the fibres $`F` of $`p` have $`\pi_k(F) = 0` for $`k < n` (TauCeti). Such a fibre has no
homology in the degrees $`1, \dots, n - 1` (`isZero_homology_of_subsingleton`), so $`H_n(F) = 0` by
`FibreHomology.isZero_fibre`, and $`\pi_n(F) = 0` by Hurewicz's theorem (TauCeti). -/
theorem isNConnected_succ [SimplyConnectedSpace Y] {f : C(X, Y)} {m : ℕ}
    (hf : f.IsNConnected (m + 2)) (h₁ : Mono ((H ℤ (m + 2)).map (TopCat.ofHom f)))
    (h₂ : Epi ((H ℤ (m + 3)).map (TopCat.ofHom f))) : f.IsNConnected (m + 3) := by
  let p : TopCat.of (MappingPathSpace f) ⟶ TopCat.of Y := TopCat.ofHom (MappingPathSpace.endpoint f)
  have hp : serreFibrations p :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  have hi := MappingPathSpace.isWeakHomotopyEquivalence_incl f
  have hcomp : (MappingPathSpace.endpoint f).comp (MappingPathSpace.incl f) = f :=
    MappingPathSpace.endpoint_comp_incl f
  have hiff (n : ℕ) : f.IsNConnected n ↔ p.hom.IsNConnected n := isNConnected_iff_endpoint f n
  have hF := (isNConnected_iff_of_mem_serreFibrations hp (m + 2)).1 ((hiff _).1 hf)
  refine (hiff _).2 ((isNConnected_iff_of_mem_serreFibrations hp (m + 3)).2 fun b ↦ ⟨(hF b).1, ?_⟩)
  have i (k : ℕ) : IsIso ((H ℤ k).map (TopCat.ofHom (MappingPathSpace.incl f))) :=
    hi.isIso_singularHomologyMap _ k
  have hmap (k : ℕ) : (H ℤ k).map p =
      inv ((H ℤ k).map (TopCat.ofHom (MappingPathSpace.incl f))) ≫
        (H ℤ k).map (TopCat.ofHom f) := by
    rw [IsIso.eq_inv_comp, ← Functor.map_comp]
    exact congrArg (fun g ↦ (H ℤ k).map (TopCat.ofHom g)) hcomp
  have hc (b : Y) : PathConnectedSpace (p ⁻¹' {b}) := by
    obtain ⟨⟨e⟩, h⟩ := hF b
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).2 (h e 0 (by omega))
  have hz := isZero_fibre (R := ℤ) (m := m + 2) hp hc (by omega)
    (fun b q h0 hq ↦ by
      have := (hF b).1
      exact isZero_homology_of_subsingleton (X := p.fiber b) (fun e k hk ↦ (hF b).2 e k hk) h0 hq)
    (by rw [hmap]; infer_instance) (by rw [hmap]; infer_instance) b
  intro e k hk
  rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
  · exact (hF b).2 e k hk
  · have := ModuleCat.subsingleton_of_isZero hz
    exact (HomotopyGroup.bijective_hurewicz (X := p.fiber b) (x := e)
      fun k hk ↦ (hF b).2 e k hk).injective.subsingleton

end AtlasOfSpheres.Freudenthal
