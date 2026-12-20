module

public import AtlasOfSpheres.Theory.Foundations.CubeExtension
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.Homotopy.Cube.Basic

/-!
# Maps that lift cubes relative to their boundary

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`CubeLifting n f`: every square from `∂Iⁿ ⊂ Iⁿ` to `f : E → B` has a diagonal, strictly. Such an `f`
is surjective on `π_n` at every base point (`CubeLifting.surjective_map`), and injective on `π_n` if
it lifts `(n+1)`-cubes (`CubeLifting.injective_map`); `n = 0` is included, where `π₀` is the set of
path components. Strict lifting composes (`CubeLifting.comp`), with no exact sequence and no base
points. -/

@[expose] public section

open Topology ContinuousMap Set
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

variable {E B C : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]

/-- `f : E → B` **lifts `n`-cubes relative to their boundary**. -/
def CubeLifting (n : ℕ) (f : C(E, B)) : Prop :=
  ∀ (β : C(Cube.boundary (Fin n), E)) (α : C(I^(Fin n), B)), (∀ y, f (β y) = α y) →
    ∃ γ : C(I^(Fin n), E), (∀ y : Cube.boundary (Fin n), γ y = β y) ∧ ∀ t, f (γ t) = α t

namespace CubeLifting

variable {n : ℕ} {f : C(E, B)}

/-- Cube lifting is stable under composition. -/
theorem comp {g : C(B, C)} (hg : CubeLifting n g) (hf : CubeLifting n f) :
    CubeLifting n (g.comp f) := fun β α h ↦ by
  obtain ⟨γ, hγ, hγ'⟩ := hg (f.comp β) α h
  obtain ⟨δ, hδ, hδ'⟩ := hf β γ fun y ↦ (hγ y).symm
  exact ⟨δ, hδ, fun t ↦ (congrArg g (hδ' t)).trans (hγ' t)⟩

/-- A map that lifts `n`-cubes is onto on `πₙ`. -/
theorem surjective_map (hf : CubeLifting n f) {e : E} {b : B} (he : f e = b) :
    Function.Surjective (HomotopyGroup.map (N := Fin n) f he) := by
  refine Quotient.ind fun p ↦ ?_
  obtain ⟨γ, hγ, hγ'⟩ := hf (.const _ e) p.val fun y ↦ he.trans (p.property y y.property).symm
  exact ⟨⟦⟨γ, fun y hy ↦ hγ ⟨y, hy⟩⟩⟧,
    congrArg _ (GenLoop.ext _ _ fun t ↦ (GenLoop.map_apply _ _ _ t).trans (hγ' t))⟩

/-- A map that lifts `(n + 1)`-cubes is injective on `πₙ`: a homotopy between the images of two
loops, read as an `(n + 1)`-cube, lifts to a homotopy between the loops. -/
theorem injective_map (hf : CubeLifting (n + 1) f) {e : E} {b : B} (he : f e = b) :
    Function.Injective (HomotopyGroup.map (N := Fin n) f he) := by
  refine Quotient.ind₂ fun p q h ↦ Quotient.sound ?_
  obtain ⟨K⟩ : GenLoop.Homotopic (GenLoop.map f he p) (GenLoop.map f he q) := Quotient.exact h
  let φ := TauCeti.cubeSplitHomeomorph n
  have hφ (y : Cube.boundary (Fin (n + 1))) :
      (φ y).1 = 0 ∨ (φ y).1 = 1 ∨ (φ y).2 ∈ Cube.boundary (Fin n) := by
    have := (TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff (y := (y : I^(Fin (n + 1))))).2
      y.property
    rwa [TauCeti.Cube.mem_prodBoundary_iff, or_assoc] at this
  let β : C(Cube.boundary (Fin (n + 1)), E) :=
    ⟨fun y ↦ if ((φ y).1 : ℝ) ≤ 1 / 2 then p (φ y).2 else q (φ y).2, by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
        fun y hy ↦ ?_
      rcases hφ y with h0 | h1 | h2
      · rw [h0] at hy; norm_num at hy
      · rw [h1] at hy; norm_num at hy
      · exact (p.property _ h2).trans (q.property _ h2).symm⟩
  obtain ⟨γ, hγ, hγ'⟩ := hf β (K.toContinuousMap.comp φ.toContinuousMap) fun y ↦ by
    change f (if ((φ y).1 : ℝ) ≤ 1 / 2 then p (φ y).2 else q (φ y).2) = K (φ y)
    rcases hφ y with h0 | h1 | h2
    · rw [h0, ite_eq_left (by norm_num)]
      exact (GenLoop.map_apply f he p _).symm.trans
        ((K.apply_zero (φ y).2).symm.trans (by rw [← h0]))
    · rw [h1, ite_eq_right (by norm_num)]
      exact (GenLoop.map_apply f he q _).symm.trans
        ((K.apply_one (φ y).2).symm.trans (by rw [← h1]))
    · refine Eq.trans ?_ (K.eq_fst (φ y).1 h2).symm
      refine Eq.trans ?_ (GenLoop.map_apply f he p _).symm
      split_ifs
      · rfl
      · exact congrArg f ((q.property _ h2).trans (p.property _ h2).symm)
  have key (s : I) (t : I^(Fin n)) (hs : s = 0 ∨ s = 1 ∨ t ∈ Cube.boundary (Fin n)) :
      γ (φ.symm (s, t)) = if (s : ℝ) ≤ 1 / 2 then p t else q t := by
    have hm : φ.symm (s, t) ∈ Cube.boundary (Fin (n + 1)) := by
      rw [← TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff]
      rw [TauCeti.Cube.mem_prodBoundary_iff, or_assoc]
      change (φ (φ.symm (s, t))).1 = 0 ∨ (φ (φ.symm (s, t))).1 = 1 ∨ (φ (φ.symm (s, t))).2 ∈ _
      rwa [φ.apply_symm_apply]
    refine (hγ ⟨_, hm⟩).trans ?_
    change (if ((φ (φ.symm (s, t))).1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [φ.apply_symm_apply]
  refine ⟨⟨⟨γ.comp φ.symm.toContinuousMap, fun t ↦ ?_, fun t ↦ ?_⟩, fun s t ht ↦ ?_⟩⟩
  · exact (key 0 t (.inl rfl)).trans (ite_eq_left (by norm_num))
  · exact (key 1 t (.inr (.inl rfl))).trans (ite_eq_right (by norm_num))
  · refine (key s t (.inr (.inr ht))).trans ?_
    split_ifs
    · rfl
    · exact (q.property t ht).trans (p.property t ht).symm

/-- A map that lifts `n`- and `(n + 1)`-cubes is bijective on `πₙ`. -/
theorem bijective_map (hf : CubeLifting n f) (hf' : CubeLifting (n + 1) f) {e : E} {b : B}
    (he : f e = b) : Function.Bijective (HomotopyGroup.map (N := Fin n) f he) :=
  ⟨hf'.injective_map he, hf.surjective_map he⟩

end CubeLifting

end AtlasOfSpheres
