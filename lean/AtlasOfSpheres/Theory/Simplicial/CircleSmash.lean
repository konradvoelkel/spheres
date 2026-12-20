import AtlasOfSpheres.Theory.Simplicial.PointedCircle
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Maps out of `(S¹ ∧ X) ∧ W`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A map out of `(S¹ ∧ X) ∧ W`, for `S¹ = Δ[1]/∂Δ[1]`, is a natural family `F(s, x, w)` for the
simplices `s` of the interval, `x` of `X` and `w` of `W`, with the base point as value if `s` lies
in the boundary or if `x` or `w` is the base point. The proof reads the simplices of the circle,
degree by degree, as the simplices of the interval modulo those of its boundary (a pushout), and
those of a smash product as classes of pairs.

## Main definitions

* `PtSSet.IntervalMod`: the simplices of `Δ[1]` modulo those of `∂Δ[1]`, and `PtSSet.circleToMod`,
  the identification of the simplices of the circle with them.
* `PtSSet.circleSmashLift`: the map out of `(S¹ ∧ X) ∧ W` of a natural family `F(s, x, w)`.

## Main results

* `PtSSet.circleSmashLift_apply`: the lift takes the value `F(s, x, w)` on the class of `(s, x, w)`.
* `PtSSet.circleSmash_ext`: two maps out of `(S¹ ∧ X) ∧ W` agree if they agree on these classes.

## Generality

Any pointed simplicial sets `X`, `W`, `Z` in any universe; `S¹` is TauCeti's simplicial circle.

## References

None read for this file: the statements are elementary consequences of the description of the
smash product in TauCeti (`PointedSSet.smashMk`).
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres

namespace PtSSet

/-- The simplices of the interval modulo those of its boundary. -/
def IntervalMod (n : SimplexCategoryᵒᵖ) : Type u :=
  Quot fun s t : (Δ[1] : SSet.{u}).obj n ↦
    s ∈ (SSet.boundary 1).obj n ∧ t ∈ (SSet.boundary 1).obj n

/-- The constant simplices lie in the boundary. -/
theorem const_mem_boundary (i : Fin 2) (n : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.const 1 i n ∈ (SSet.boundary.{u} 1).obj n := fun h ↦ by
  obtain ⟨a, ha⟩ := h (i + 1)
  have h' : i = i + 1 := ha
  revert h'
  fin_cases i <;> decide

/-- The circle, degree by degree, is a pushout. -/
theorem isPushout_circle (n : SimplexCategoryᵒᵖ) :
    IsPushout ((SSet.boundary.{u} 1).ι.app n)
      ((SSet.stdSimplex.isTerminalObj₀.from (SSet.boundary.{u} 1 : SSet.{u})).app n)
      (circleQuotient.{u}.right.app n) (circle.{u}.hom.app n) :=
  (IsPushout.of_hasPushout (SSet.boundary.{u} 1).ι
    (SSet.stdSimplex.isTerminalObj₀.from (SSet.boundary.{u} 1 : SSet.{u}))).map
      ((evaluation _ _).obj n)

/-- A simplex of the circle as a simplex of the interval modulo the boundary. -/
def circleToMod (n : SimplexCategoryᵒᵖ) : circle.{u}.right.obj n ⟶ IntervalMod.{u} n :=
  (isPushout_circle n).desc (↾fun s ↦ Quot.mk _ s)
    (↾fun _ ↦ Quot.mk _ (SSet.stdSimplex.const 1 0 n)) (by
      ext s
      refine Quot.sound ⟨s.property, const_mem_boundary 0 n⟩)

/-- A simplex of the interval goes to its class modulo the boundary. -/
theorem circleToMod_quotient (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n) :
    circleToMod n (circleQuotient.{u}.right.app n s) = Quot.mk _ s :=
  ConcreteCategory.congr_hom ((isPushout_circle n).inl_desc _ _ _) s

/-- Every simplex of the circle comes from the interval. -/
theorem circleQuotient_surjective (n : SimplexCategoryᵒᵖ) (c : circle.{u}.right.obj n) :
    ∃ s : (Δ[1] : SSet.{u}).obj n, circleQuotient.{u}.right.app n s = c := by
  rcases Types.eq_or_eq_of_isPushout (isPushout_circle n) c with ⟨s, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨s, rfl⟩
  · have h := ConcreteCategory.congr_hom (isPushout_circle n).w
      (⟨_, const_mem_boundary 0 n⟩ : (SSet.boundary.{u} 1).obj n)
    have hp (q q' : (Δ[0] : SSet.{u}).obj n) : q = q' :=
      SSet.stdSimplex.objEquiv.injective (by ext a : 3; exact Subsingleton.elim (α := Fin 1) _ _)
    exact ⟨SSet.stdSimplex.const 1 0 n,
      h.trans (congrArg (circle.{u}.hom.app n) (hp _ _))⟩

section Lift

variable {X W Z : PointedSSet.{u}}
  (F : ∀ n, (Δ[1] : SSet.{u}).obj n → X.right.obj n → W.right.obj n → Z.right.obj n)
  (hnat : ∀ {n m} (θ : n ⟶ m) s x w, Z.right.map θ (F n s x w) =
    F m ((Δ[1] : SSet.{u}).map θ s) (X.right.map θ x) (W.right.map θ w))
  (hs : ∀ n s x w, s ∈ (SSet.boundary 1).obj n → F n s x w = Z.point n)
  (hx : ∀ n s w, F n s (X.point n) w = Z.point n)
  (hw : ∀ n s x, F n s x (W.point n) = Z.point n)

/-- The values on the simplices of the circle. -/
def circleFun (n : SimplexCategoryᵒᵖ) (c : circle.{u}.right.obj n) (x : X.right.obj n)
    (w : W.right.obj n) : Z.right.obj n :=
  Quot.lift (fun s ↦ F n s x w) (fun s t h ↦ (hs n s x w h.1).trans (hs n t x w h.2).symm)
    (circleToMod n c)

/-- On the image of a simplex `s` of the interval, `circleFun` is `F s`. -/
theorem circleFun_quotient (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n)
    (x : X.right.obj n) (w : W.right.obj n) :
    circleFun F hs n (circleQuotient.{u}.right.app n s) x w = F n s x w := by
  rw [circleFun, circleToMod_quotient]

/-- The values on the simplices of the circle and of `X ∧ W`. -/
def circleSmashFun (n : SimplexCategoryᵒᵖ) (c : circle.{u}.right.obj n) (p : (X ⊗ W).right.obj n) :
    Z.right.obj n :=
  (Pointed.smash.lift (X := Pointed.of (X.point n)) (Y := Pointed.of (W.point n))
    (Z := Pointed.of (Z.point n)) (fun x w ↦ circleFun F hs n c x w)
    (fun w ↦ by
      obtain ⟨s, rfl⟩ := circleQuotient_surjective n c
      exact (circleFun_quotient F hs n s _ w).trans (hx n s w))
    (fun x ↦ by
      obtain ⟨s, rfl⟩ := circleQuotient_surjective n c
      exact (circleFun_quotient F hs n s x _).trans (hw n s x))).toFun p

/-- On the image of a simplex `s` of the interval and a smash of simplices, `circleSmashFun` is `F
s`. -/
theorem circleSmashFun_mk (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n)
    (x : X.right.obj n) (w : W.right.obj n) :
    circleSmashFun F hs hx hw n (circleQuotient.{u}.right.app n s) (PointedSSet.smashMk x w) =
      F n s x w :=
  circleFun_quotient F hs n s x w

/-- **Maps out of `(S¹ ∧ X) ∧ W`**: a natural family of maps `F(s, x, w)`, for simplices `s` of the
interval, `x` of `X` and `w` of `W`, with the base point as value if `s` lies in the boundary of the
interval or `x` or `w` is the base point. -/
def circleSmashLift : (circle.{u} ⊗ X) ⊗ W ⟶ Z :=
  (α_ _ _ _).hom ≫ PointedSSet.smashLift
    { app := fun n ↦ ↾fun p ↦ circleSmashFun F hs hx hw n p.1 p.2
      naturality := fun n m θ ↦ by
        ext ⟨c, p⟩
        obtain ⟨s, rfl⟩ := circleQuotient_surjective n c
        obtain ⟨⟨x, w⟩, rfl⟩ := PointedSSet.smashMk_surjective p
        have hq : circle.{u}.right.map θ (circleQuotient.{u}.right.app n s) =
            circleQuotient.{u}.right.app m ((Δ[1] : SSet.{u}).map θ s) :=
          (ConcreteCategory.congr_hom (circleQuotient.{u}.right.naturality θ) s).symm
        change circleSmashFun F hs hx hw m
            (circle.{u}.right.map θ (circleQuotient.{u}.right.app n s))
            (PointedSSet.smashMk (X.right.map θ x) (W.right.map θ w)) =
          Z.right.map θ (circleSmashFun F hs hx hw n (circleQuotient.{u}.right.app n s)
            (PointedSSet.smashMk x w))
        rw [hq, circleSmashFun_mk, circleSmashFun_mk]
        exact (hnat θ s x w).symm }
    (fun n p ↦ by
      obtain ⟨⟨x, w⟩, rfl⟩ := PointedSSet.smashMk_surjective p
      have h : circle.{u}.point n = circleQuotient.{u}.right.app n (interval.{u}.point n) :=
        (PointedSSet.app_point circleQuotient n).symm
      change circleSmashFun F hs hx hw n (circle.{u}.point n) (PointedSSet.smashMk x w) = _
      rw [h]
      refine (circleSmashFun_mk F hs hx hw n (interval.{u}.point n) x w).trans ?_
      exact hs n _ x w (const_mem_boundary 1 n))
    (fun n c ↦ by
      obtain ⟨s, rfl⟩ := circleQuotient_surjective n c
      exact (circleSmashFun_mk F hs hx hw n s _ _).trans (hx n s _))

/-- `circleSmashLift` on the image of simplices of the interval, of `X` and of `W` is `F`. -/
theorem circleSmashLift_apply (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n)
    (x : X.right.obj n) (w : W.right.obj n) :
    (circleSmashLift F hnat hs hx hw).right.app n
      (PointedSSet.smashMk (PointedSSet.smashMk (circleQuotient.{u}.right.app n s) x) w) =
      F n s x w :=
  circleSmashFun_mk F hs hx hw n s x w

/-- Two maps out of `(S¹ ∧ X) ∧ W` agree if they agree on the simplices of the interval. -/
theorem circleSmash_ext {f g : (circle.{u} ⊗ X) ⊗ W ⟶ Z}
    (h : ∀ n s x w, f.right.app n (PointedSSet.smashMk (PointedSSet.smashMk
        (circleQuotient.{u}.right.app n s) x) w) =
      g.right.app n (PointedSSet.smashMk (PointedSSet.smashMk
        (circleQuotient.{u}.right.app n s) x) w)) : f = g :=
  PointedSSet.tensor_ext fun n p w ↦ by
    obtain ⟨⟨c, x⟩, rfl⟩ := PointedSSet.smashMk_surjective p
    obtain ⟨s, rfl⟩ := circleQuotient_surjective n c
    exact h n s x w

end Lift

end PtSSet
end AtlasOfSpheres
