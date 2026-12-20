import AtlasOfSpheres.Theory.Simplicial.PointedLoops

/-!
# The loops in degree zero: `π_0(Map_*(S¹, K)) ≃ π_1(K)`, naturally in `K`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`PtSSet.loopPi` (`PointedPaths.lean`) is the map `π_{n+1}(Map_*(S¹, K)) ⟶ π_{n+2}(K)` in positive
degrees, where the connecting map of the path fibration is an isomorphism of groups. This file
adds the degree `0`, where `π_0` is only a pointed set and the connecting map
`SSet.KanComplex.HomotopySequence.δ p he 0 : π_1(B) → π_0(F)` only a map of sets.

## Main results

* `KanDegreeZero.subsingleton_π_zero_of_rlp`: a simplicial set whose map to a terminal object lifts
  against the monomorphisms is connected.
* `KanDegreeZero.δ_zero_injective`, `δ_zero_surjective`: for a Kan fibration `p : E ⟶ B` over a
  Kan complex whose total space has trivial `π_0` and `π_1`, the connecting map in degree `0` is
  bijective. Injectivity fills one horn `Λ[2, 2]` in `E` with the two lifts and reads off a loop in
  `E` whose image is the quotient of the two classes; surjectivity is exactness at `π_0(F)`.
* `PtSSet.loopPiZero`: the map `π_0(Map_*(C, K)) → π_1(K)` for a based map `q : Δ[1] ⟶ C` that is
  zero on `∂Δ[1]`; `PtSSet.loopPiZero_circle_bijective`: it is bijective for the circle, and
  `PtSSet.loopPiZeroEquiv` is the bijection `π_0(Map_*(S¹, K)) ≃ π_1(K)`.
* `PtSSet.loopPiZero_natural`: it is natural in the pointed Kan complex `K`.

## Generality

Any pointed Kan complex `K`; the circle is `Δ[1]/∂Δ[1]` (`PtSSet.circle`).
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti
open SSet SSet.KanComplex HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres
namespace KanDegreeZero

/-- A simplicial set whose map to a terminal object lifts against the monomorphisms is
connected: its `π_0` is a point. -/
theorem subsingleton_π_zero_of_rlp {X T : SSet.{u}} [KanComplex X] (hT : IsTerminal T) (q : X ⟶ T)
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) (x : X _⦋0⦌) :
    Subsingleton (π 0 X x) := by
  suffices h : ∀ a : π 0 X x, a = 1 from ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro a
  induction a with | mk p
  rw [π.mk_eq_one_iff]
  let f : Fin 2 → (Δ[0] ⟶ X) := ![p.map, const x]
  have hf : boundary.IsCompatible f := trivial
  have : HasLiftingProperty (boundary.{u} 1).ι q := hq _ (.infer_property _)
  have sq : CommSq hf.desc (boundary.{u} 1).ι q (hT.from _) := ⟨hT.hom_ext _ _⟩
  have hl (j : Fin 2) : stdSimplex.δ j ≫ sq.lift = f j := by
    rw [← boundary.ι_ι_assoc, sq.fac_left, boundary.IsCompatible.ι_desc]
  exact ⟨{ map := sq.lift
           δ_castSucc_map := by simpa [f] using hl 0
           δ_succ_map := by simpa [f] using hl 1
           δ_map_of_lt := fun j hj ↦ absurd hj (by simp)
           δ_map_of_gt := fun j hj ↦ absurd hj (by fin_cases j <;> simp) }⟩

section Delta

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [KanComplex B] {b : B _⦋0⦌} {e : E _⦋0⦌}
  (he : p.app _ e = b)

/-- For a Kan fibration whose total space has trivial `π_1`, the connecting map in degree `0` is
injective. Two lifts `τ, τ'` of loops `s, s'` of `B` that end at the same vertex of the fibre are
two faces of a horn `Λ[2, 2]` in `E`; its third face `σ` is a loop of `E`, and the image of the
filling simplex in `B` says `[p σ] · [s'] = [s]`. -/
theorem δ_zero_injective [Subsingleton (π 1 E e)] :
    Function.Injective (HomotopySequence.δ p he 0) := by
  have : KanComplex E := isFibrant_of_fibration p
  intro x y hxy
  induction x with | mk s
  induction y with | mk s'
  obtain ⟨t, ⟨h'⟩⟩ := HomotopySequence.exists_deltaStruct he s'
  rw [HomotopySequence.δ_mk_eq_of_deltaStruct h'] at hxy
  obtain ⟨h⟩ := (HomotopySequence.δ_mk_eq_mk_iff s t).1 hxy
  let f : ∀ (j : Fin 3) (_ : j ≠ 2), Δ[1] ⟶ E := fun j _ ↦ if j = 0 then h'.map else h.map
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
      revert hj hk hjk; fin_cases j <;> fin_cases k <;> decide
    change stdSimplex.δ 0 ≫ h'.map = stdSimplex.δ 0 ≫ h.map
    rw [h'.δ_zero_map, h.δ_zero_map]
  obtain ⟨ω, hω⟩ := hf.exists_lift_of_kanComplex
  have hω0 : stdSimplex.δ 0 ≫ ω = h'.map := hω 0 (by decide)
  have hω1 : stdSimplex.δ 1 ≫ ω = h.map := hω 1 (by decide)
  let σ : E.PtSimplex 1 e := PtSimplex.ofδ (stdSimplex.δ 2 ≫ ω) fun j ↦ by
    fin_cases j
    · change stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ ω = _
      have e0 : (stdSimplex.δ 0 ≫ stdSimplex.δ 2 : Δ[0] ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ 0 := stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)
      rw [← Category.assoc, e0, Category.assoc]
      exact (congrArg (stdSimplex.δ 1 ≫ ·) hω0).trans (h'.δ_succ_map 0)
    · change stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ ω = _
      have e1 : (stdSimplex.δ 1 ≫ stdSimplex.δ 2 : Δ[0] ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ 1 := stdSimplex.δ_comp_δ (i := 1) (j := 1) (by decide)
      rw [← Category.assoc, e1, Category.assoc]
      exact (congrArg (stdSimplex.δ 1 ≫ ·) hω1).trans (h.δ_succ_map 0)
  have hm : PtSimplex.MulStruct (σ.comp (.ofSimplex₀ p e b he) (by simp)) s' s (Fin.last 0) :=
    { map := ω ≫ p
      δ_castSucc_castSucc_map := by
        change stdSimplex.δ 0 ≫ ω ≫ p = _
        rw [← Category.assoc, hω0, h'.map_comp]
      δ_succ_castSucc_map := by
        change stdSimplex.δ 1 ≫ ω ≫ p = _
        rw [← Category.assoc, hω1, h.map_comp]
      δ_succ_succ_map := by
        change stdSimplex.δ 2 ≫ ω ≫ p = _
        rw [← Category.assoc]
        rfl
      δ_map_of_lt := fun j hj ↦ absurd hj (by simp)
      δ_map_of_gt := fun j hj ↦ absurd hj (by fin_cases j <;> simp) }
  have h1 : π.mk (σ.comp (.ofSimplex₀ p e b he) (by simp)) = 1 := by
    rw [← π.map_mk p he, Subsingleton.elim (π.mk σ) 1, π.map_one]
  have := hm.mul_eq
  rw [h1, one_mul] at this
  exact this.symm

/-- For a Kan fibration whose total space is connected, the connecting map in degree `0` is
surjective: exactness at `π_0` of the fibre. -/
theorem δ_zero_surjective [Subsingleton (π 0 E e)] :
    Function.Surjective (HomotopySequence.δ p he 0) := fun x ↦
  (HomotopySequence.map_fiber_ι_eq_one_iff x).1 (Subsingleton.elim _ _)

/-- The connecting map in degree `0` as a bijection, for a Kan fibration whose total space has
trivial `π_0` and `π_1`. -/
def δEquivZero [Subsingleton (π 0 E e)] [Subsingleton (π 1 E e)] :
    π 1 B b ≃ π 0 (fiber p b : SSet) (fiber.basePoint p he) :=
  Equiv.ofBijective _ ⟨δ_zero_injective p he, δ_zero_surjective p he⟩

end Delta

end KanDegreeZero

namespace PtSSet
open CircleAux KanDegreeZero

variable (K : PointedSSet.{u}) [SSet.KanComplex K.right]

instance (x : (paths K).right _⦋0⦌) : Subsingleton (π 0 (paths K).right x) :=
  subsingleton_π_zero_of_rlp SSet.stdSimplex.isTerminalObj₀ _ (rlp_paths K) x

/-- The connecting bijection `π_1(Map_*(∂Δ[1], K)) ≃ π_0(Ω K)` of the path fibration. -/
def δIsoZero :
    π 1 (ends K).right ((ends K).point (op ⦋0⦌)) ≃ π 0 (loopFiber K) (loopFiberPoint K) :=
  δEquivZero (pathMap K).right (pathMap_app_point K)

section Loops

variable {C : PointedSSet.{u}} (q : interval ⟶ C) (hq : boundaryIntervalι ≫ q = 0)

/-- The map `π_0(Map_*(C, K)) → π_1(K)` for a based map `q : Δ[1] ⟶ C` that is zero on `∂Δ[1]`:
restriction along `q` to the fibre of the path fibration, the inverse of the connecting bijection,
and the evaluation at the vertex `0`. The degree `0` of `PtSSet.loopPi`. -/
def loopPiZero :
    π 0 ((PointedSSet.ihom C).obj K).right (((PointedSSet.ihom C).obj K).point (op ⦋0⦌)) →
      π 1 K.right (K.point (op ⦋0⦌)) :=
  π.map (evZeroAt K).right (PointedSSet.app_point (evZeroAt K) _) ∘
    (δIsoZero K).symm ∘ π.map (loopToFiber K q hq) (loopToFiber_app_point K q hq)

end Loops

/-- **`π_0(Map_*(S¹, K)) → π_1(K)` is bijective** for a pointed Kan complex `K`. -/
theorem loopPiZero_circle_bijective :
    Function.Bijective (loopPiZero K circleQuotient boundaryIntervalι_circleQuotient) :=
  (π_map_bijective_of_inverse (evZeroAt K).right (toEnds.app K).right
      (congrArg (fun f ↦ (f.app K).right) evZero_toEnds)
      (congrArg (fun f ↦ (f.app K).right) toEnds_evZero)
      (PointedSSet.app_point (evZeroAt K) _)).comp
    ((δIsoZero K).symm.bijective.comp
      (π_map_bijective_of_inverse _ (fiberToLoop K) (loopToFiber_fiberToLoop K)
        (fiberToLoop_loopToFiber K) (loopToFiber_app_point K _ _)))

/-- The bijection `π_0(Map_*(S¹, K)) ≃ π_1(K)`. -/
def loopPiZeroEquiv :
    π 0 ((PointedSSet.ihom circle).obj K).right (((PointedSSet.ihom circle).obj K).point (op ⦋0⦌))
      ≃ π 1 K.right (K.point (op ⦋0⦌)) :=
  Equiv.ofBijective _ (loopPiZero_circle_bijective K)

section Natural

variable {K} {K' : PointedSSet.{u}} [SSet.KanComplex K'.right] (f : K ⟶ K')

/-- The inverse of the connecting bijection in degree `0` is natural. -/
lemma δIsoZero_symm_natural (y : π 0 (loopFiber K) (loopFiberPoint K)) :
    (δIsoZero K').symm (π.map (loopFiberMap f) (loopFiberMap_app_point f) y) =
      π.map ((PointedSSet.ihom boundaryInterval).map f).right
        (PointedSSet.app_point ((PointedSSet.ihom boundaryInterval).map f) _)
        ((δIsoZero K).symm y) := by
  apply (δIsoZero K').injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := (δIsoZero K).surjective y
  rw [Equiv.symm_apply_apply]
  exact SSet.KanComplex.δ_natural _ _ (pathMap_natural f) (pathMap_app_point K)
    (pathMap_app_point K')
    (PointedSSet.app_point ((PointedSSet.ihom interval).map f) _) _ 0 x

variable {C : PointedSSet.{u}} (q : interval ⟶ C) (hq : boundaryIntervalι ≫ q = 0)

/-- **The map `π_0(Map_*(C, K)) → π_1(K)` is natural in `K`.** -/
theorem loopPiZero_natural
    (a : π 0 ((PointedSSet.ihom C).obj K).right (((PointedSSet.ihom C).obj K).point (op ⦋0⦌))) :
    loopPiZero K' q hq (π.map ((PointedSSet.ihom C).map f).right
        (PointedSSet.app_point ((PointedSSet.ihom C).map f) _) a) =
      π.map f.right (PointedSSet.app_point f _) (loopPiZero K q hq a) := by
  change π.map (evZeroAt K').right _ ((δIsoZero K').symm (π.map (loopToFiber K' q hq) _ _)) =
    π.map f.right _ (π.map (evZeroAt K).right _ ((δIsoZero K).symm (π.map (loopToFiber K q hq) _ a)))
  rw [SSet.KanComplex.π_map_map_eq _ (loopToFiber K' q hq) (loopToFiber K q hq) (loopFiberMap f)
      (loopToFiber_natural f q hq).symm _ _ (loopToFiber_app_point K q hq)
      (loopFiberMap_app_point f) a,
    δIsoZero_symm_natural]
  exact SSet.KanComplex.π_map_map_eq _ _ _ _ (congrArg (fun m ↦ m.right) (evZero.naturality f))
    _ _ _ _ _

end Natural

end PtSSet
end AtlasOfSpheres
