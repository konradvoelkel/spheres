/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import TauCeti.Topology.Homotopy.MappingPath.Exact

/-!
# The fibre sequence `Ω Y → Fib f → X` of a map

For a map `f : X ⟶ Y` and a point `x` of `X`, the homotopy fibre `Fib f` of `f` over `f x`
(`MappingPathFiber`) projects to `X`, and the fibre of this projection over `x` is the loop space
of `Y` at `f x`. So `Ω(Y, f x) → Fib f → X` is a fibre sequence over `x`
(`TopCat.Hom.isFiberSequence_homotopyFiberProj`), and the long exact sequence of homotopy groups
and its consequences (`TauCeti.IsFiberSequence`) apply to it. For `X` a point this is the path
fibration of `Y`.

## Main definitions and results

* `TopCat.Hom.loopToHomotopyFiber`: the inclusion `Ω(Y, f x) → Fib f`, `γ ↦ (x, γ)`
  (`TopCat.Hom.loopToHomotopyFiber_val_fst`, `TopCat.Hom.loopToHomotopyFiber_val_snd_apply`).
* `TopCat.Hom.isFiberSequence_homotopyFiberProj`: the fibre sequence.

## Generality

Any map `f` of topological spaces in one universe and any point `x` of its source; nothing is
assumed about connectedness. The fibre sequence is TauCeti's identification of the fibre of
`Fib f → X` with the loop space, passed through `TauCeti.IsFiberSequence.of_homeomorph`. The atlas
does not use it yet; the first use would be the path fibration (`X` a point), which shifts the
homotopy groups of a loop space by one degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory unitInterval TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy

universe u

namespace TopCat.Hom

variable {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) (x : X)

/-- The inclusion of the loop space `Ω(Y, f x)` in the homotopy fibre of `f` over `f x`: a loop
`γ` goes to the point `x` with the path `γ` from `f x` to `f x`. -/
def loopToHomotopyFiber : C(Ω Y (f x), MappingPathFiber f.hom (f x)) :=
  ⟨fun γ ↦ ((homotopyFiberFiberHomeomorph f x).symm γ).val, by fun_prop⟩

/-- The loop `γ`, as a point of the fibre of the projection of the homotopy fibre, is its image
under `loopToHomotopyFiber`. -/
lemma loopToHomotopyFiber_apply (γ : Ω Y (f x)) :
    loopToHomotopyFiber f x γ = ((homotopyFiberFiberHomeomorph f x).symm γ).val :=
  rfl

/-- The point of `X` under the image of a loop is `x`. -/
lemma loopToHomotopyFiber_val_fst (γ : Ω Y (f x)) : (loopToHomotopyFiber f x γ).val.1 = x :=
  (homotopyFiberProj_apply f x _).symm.trans
    (Set.mem_singleton_iff.1 ((homotopyFiberFiberHomeomorph f x).symm γ).property)

/-- The path of `Y` under the image of a loop is the loop. -/
lemma loopToHomotopyFiber_val_snd_apply (γ : Ω Y (f x)) (t : I) :
    (loopToHomotopyFiber f x γ).val.2 t = γ t := by
  rw [loopToHomotopyFiber_apply, ← homotopyFiberFiberHomeomorph_apply,
    Homeomorph.apply_symm_apply]

/-- **The loop space, the homotopy fibre and the source of a map form a fibre sequence.** For
`f : X ⟶ Y` and `x : X`, the inclusion `Ω(Y, f x) → Fib f` and the projection `Fib f → X` form a
fibre sequence over `x`. -/
theorem isFiberSequence_homotopyFiberProj :
    TauCeti.IsFiberSequence (loopToHomotopyFiber f x) (homotopyFiberProj f x).hom x :=
  .of_homeomorph (serreFibrations_homotopyFiberProj f x) (homotopyFiberFiberHomeomorph f x)
    fun γ ↦ loopToHomotopyFiber_apply f x γ

end TopCat.Hom
