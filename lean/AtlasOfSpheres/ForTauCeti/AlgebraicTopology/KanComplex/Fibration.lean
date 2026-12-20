/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.KanComplex.GroupOne
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopySequence
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# The long exact sequence of a Kan fibration: naturality, and a contractible total space

Three additions to TauCeti's long exact sequence of a Kan fibration
(`SSet.KanComplex.HomotopySequence`), used for the loop spaces of the motivic suspension maps
(`PointedPaths.lean`):

* `subsingleton_π_succ_of_rlp`: a simplicial set whose map to a terminal object lifts
  against the monomorphisms has trivial homotopy groups in positive degrees (a boundary glued from
  a pointed simplex and constant simplices is filled).
* `δ_natural`: the connecting map `δ` is natural in the fibration
  (`π_map_map_eq`: the maps on homotopy groups of two equal composites agree;
  `π_map_retract`: a map with a retraction is undone).
* `δEquiv`: `δ : π (n + 2) B b ≃* π (n + 1) F e` when the total space has trivial homotopy
  groups in the degrees `n + 1` and `n + 2`.
* `exists_π_map_eq_of_isPullback`, `π_map_injective_of_isPullback`: for the base
  change `q : F ⟶ X` of a fibration `p : P ⟶ B` with trivial homotopy groups of `P` along
  `ρ : X ⟶ B`, the classes of `X` that die in `B` come from `F`, and `π_{n+1}(F) ⟶ π_{n+1}(X)` is
  injective when `ρ` is surjective on `π_{n+2}` (the homotopy fibre of `ρ`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra SSet SSet.KanComplex
  SSet.KanComplex.HomotopySequence SSet.modelCategoryQuillen

noncomputable section

namespace SSet.KanComplex

/-- The induced maps on homotopy groups of two equal composites agree. -/
lemma π_map_map_eq {X Y Y' Z : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} {y : Y _⦋0⦌} {y' : Y' _⦋0⦌}
    {z : Z _⦋0⦌} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (φ' : X ⟶ Y') (ψ' : Y' ⟶ Z) (e : φ ≫ ψ = φ' ≫ ψ')
    (hφ : φ.app _ x = y) (hψ : ψ.app _ y = z) (hφ' : φ'.app _ x = y') (hψ' : ψ'.app _ y' = z)
    (a : π n X x) : π.map ψ hψ (π.map φ hφ a) = π.map ψ' hψ' (π.map φ' hφ' a) := by
  rw [π.map_map, π.map_map]
  have h : ∀ (χ χ' : X ⟶ Z) (_ : χ = χ') (h1 : χ.app _ x = z) (h2 : χ'.app _ x = z),
      π.map χ h1 a = π.map χ' h2 a := by
    rintro _ _ rfl _ _
    rfl
  exact h _ _ e _ _

/-- A simplicial set whose map to a terminal object lifts against the monomorphisms has trivial
homotopy groups in positive degrees. -/
theorem subsingleton_π_succ_of_rlp {X T : SSet.{u}} [KanComplex X] (hT : IsTerminal T)
    (q : X ⟶ T) (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) (n : ℕ) (x : X _⦋0⦌) :
    Subsingleton (π (n + 1) X x) := by
  suffices h : ∀ a : π (n + 1) X x, a = 1 from ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro a
  induction a with | mk p
  rw [π.mk_eq_one_iff]
  let f : Fin (n + 3) → (Δ[n + 1] ⟶ X) := fun j ↦ if j = 0 then p.map else const x
  have hp (j : Fin (n + 2)) : stdSimplex.δ j ≫ p.map = const x := p.δ_map j
  have hf : boundary.IsCompatible f := by
    rw [boundary.isCompatible_iff]
    intro j k hjk
    have hk : k ≠ 0 := Fin.ne_zero_of_lt hjk
    by_cases hj : j = 0
    · simp only [f, hj, hk, ite_true, ite_false, hp, comp_const]
    · simp only [f, hj, hk, ite_false, comp_const]
  have : HasLiftingProperty (boundary.{u} (n + 2)).ι q := hq _ (.infer_property _)
  have sq : CommSq hf.desc (boundary.{u} (n + 2)).ι q (hT.from _) := ⟨hT.hom_ext _ _⟩
  have hl (j : Fin (n + 3)) : stdSimplex.δ j ≫ sq.lift = f j := by
    rw [← boundary.ι_ι_assoc, sq.fac_left, boundary.IsCompatible.ι_desc]
  exact ⟨{ map := sq.lift
           δ_castSucc_map := by simpa [f] using hl 0
           δ_succ_map := by simpa [f] using hl 1
           δ_map_of_lt := fun j hj ↦ absurd hj (by simp)
           δ_map_of_gt := fun j hj ↦ by
             have hj0 : j ≠ 0 := Fin.ne_zero_of_lt hj
             simpa [f, hj0] using hl j }⟩

/-- A map with a retraction is undone on homotopy groups. -/
lemma π_map_retract {X Y : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} {y : Y _⦋0⦌} (s : X ⟶ Y) (r : Y ⟶ X)
    (e : s ≫ r = 𝟙 X) (hs : s.app _ x = y) (hr : r.app _ y = x) (a : π n X x) :
    π.map r hr (π.map s hs a) = a := by
  rw [π.map_map]
  have h : ∀ (χ : X ⟶ X) (_ : χ = 𝟙 X) (h : χ.app _ x = x), π.map χ h a = a := by
    rintro _ rfl _
    exact π.map_id a
  exact h _ e _

section Naturality

variable {E B E' B' : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B'}
  (f : E ⟶ E') (g : B ⟶ B') (w : f ≫ p' = p ≫ g)
  {b : B _⦋0⦌} {e : E _⦋0⦌} (he : p.app _ e = b)
  {b' : B' _⦋0⦌} {e' : E' _⦋0⦌} (he' : p'.app _ e' = b') (hf : f.app _ e = e')
  (hg : g.app _ b = b')

/-- The map between the fibres of two maps that a commutative square induces. -/
def fiberMap (b : B _⦋0⦌) {b' : B' _⦋0⦌} (hg : g.app _ b = b') :
    (fiber p b : SSet) ⟶ (fiber p' b' : SSet) :=
  fiber.lift ((fiber p b).ι ≫ f) p' b' (by
    rw [Category.assoc, w, ← Category.assoc]
    have : (fiber p b).ι ≫ p = const b := by simp
    rw [this, const_comp, hg])

/-- `fiberMap` followed by the inclusion of the fibre is the inclusion followed by `f`. -/
@[reassoc (attr := simp)]
lemma fiberMap_ι : fiberMap f g w b hg ≫ (fiber p' b').ι = (fiber p b).ι ≫ f :=
  fiber.lift_ι _ _ _ _

include hf in
/-- `fiberMap` preserves the base points. -/
lemma fiberMap_app_basePoint :
    (fiberMap f g w b hg).app _ (fiber.basePoint p he) = fiber.basePoint p' he' :=
  Subtype.ext <| by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_ι f g w hg) (.op ⦋0⦌))
      (fiber.basePoint p he)
    have h₁ : (fiber p b).ι.app (.op ⦋0⦌) (fiber.basePoint p he) = e := fiber.ι_app_basePoint _ _
    have h₂ : (fiber.basePoint p' he').1 = e' := fiber.ι_app_basePoint _ _
    rw [h₂, ← hf]
    exact h.trans (congrArg (f.app (.op ⦋0⦌)) h₁)

variable [Fibration p] [Fibration p'] [KanComplex B] [KanComplex B']

/-- The connecting map of the long exact sequence is natural in the fibration. -/
theorem δ_natural (n : ℕ) (x : π (n + 1) B b) :
    π.map (fiberMap f g w b hg) (fiberMap_app_basePoint f g w he he' hf hg) (δ p he n x) =
      δ p' he' n (π.map g hg x) := by
  induction x with | mk s
  obtain ⟨t, ⟨h⟩⟩ := exists_deltaStruct he s
  rw [δ_mk_eq_of_deltaStruct h, π.map_mk, π.map_mk]
  refine (δ_mk_eq_of_deltaStruct ?_).symm
  exact
    { map := h.map ≫ f
      map_comp := by rw [Category.assoc, w, h.map_comp_assoc]; rfl
      δ_zero_map := by
        rw [h.δ_zero_map_assoc]
        change _ = (t.map ≫ fiberMap f g w b hg) ≫ _
        rw [Category.assoc, fiberMap_ι]
      δ_succ_map := fun j ↦ by rw [h.δ_succ_map_assoc, const_comp, hf] }

end Naturality

section Bijective

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [KanComplex B]
  {b : B _⦋0⦌} {e : E _⦋0⦌} (he : p.app _ e = b)

/-- The connecting map `π (n + 2) B b →* π (n + 1) F e` is bijective when the total space has
trivial homotopy groups in the degrees `n + 1` and `n + 2`. -/
theorem δHom_bijective (n : ℕ) [Subsingleton (π (n + 1) E e)] [Subsingleton (π (n + 2) E e)] :
    Function.Bijective (δHom p he n) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨y, rfl⟩ :=
      (δ_eq_one_iff x).1 ((δHom_apply x).symm.trans (hx.trans π.one_eq_group_one.symm))
    rw [Subsingleton.elim y 1, π.map_one, π.one_eq_group_one]
  · intro z
    obtain ⟨x, hx⟩ := (map_fiber_ι_eq_one_iff z).1 (by
      have := map_map_fiber_ι (p := p) (he := he) z
      exact Subsingleton.elim _ _)
    exact ⟨x, (δHom_apply x).trans hx⟩

/-- The connecting map, as an isomorphism of groups, when the total space has trivial homotopy
groups. -/
def δEquiv (n : ℕ) [Subsingleton (π (n + 1) E e)] [Subsingleton (π (n + 2) E e)] :
    π (n + 2) B b ≃* π (n + 1) (fiber p b : SSet) (fiber.basePoint p he) :=
  MulEquiv.ofBijective (δHom p he n) (δHom_bijective p he n)

end Bijective

/-- A map with a retraction is injective on homotopy groups. -/
lemma π_map_injective_of_retract {X Y : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} {y : Y _⦋0⦌} (s : X ⟶ Y)
    (r : Y ⟶ X) (e : s ≫ r = 𝟙 X) (hs : s.app _ x = y) :
    Function.Injective (π.map s hs : π n X x → π n Y y) :=
  Function.LeftInverse.injective (g := π.map r (by
    rw [← hs]; exact congrFun (congrArg (fun f ↦ (f.app (Opposite.op ⦋0⦌) : _ → _)) e) x))
    fun a ↦ π_map_retract s r e hs _ a

section Pullback

variable {F P X B : SSet.{u}} {t : F ⟶ P} {q : F ⟶ X} {p : P ⟶ B} {ρ : X ⟶ B}
  (sq : IsPullback t q p ρ) [Fibration p] [Fibration q] [KanComplex X] [KanComplex B]
  {f₀ : F _⦋0⦌} {p₀ : P _⦋0⦌} {x₀ : X _⦋0⦌} {b₀ : B _⦋0⦌}
  (ht : t.app _ f₀ = p₀) (hq : q.app _ f₀ = x₀) (hp : p.app _ p₀ = b₀) (hρ : ρ.app _ x₀ = b₀)

omit [Fibration p] [Fibration q] [KanComplex X] [KanComplex B] in
include sq in
/-- In a pullback square, the map between the fibres is injective on homotopy groups (it is an
isomorphism). -/
lemma π_map_fiberMap_injective (n : ℕ) :
    Function.Injective
      (π.map (fiberMap t ρ sq.w x₀ hρ) (fiberMap_app_basePoint t ρ sq.w hq hp ht hρ) :
      π n (fiber q x₀ : SSet.{u}) (fiber.basePoint q hq) → _) := by
  subst hρ
  have h : fiberMap t ρ sq.w x₀ rfl = (fiber.isoOfIsPullback sq x₀).hom := by
    rw [← cancel_mono (fiber p (ρ.app _ x₀)).ι, fiberMap_ι, fiber.isoOfIsPullback_hom_ι]
  exact π_map_injective_of_retract _ (fiber.isoOfIsPullback sq x₀).inv
    (h ▸ (fiber.isoOfIsPullback sq x₀).hom_inv_id) _

include sq ht hp in
/-- In a pullback square of a fibration `p`, a class of the base `X` of the pulled back fibration
that dies in the base of `p` comes from the total space. -/
theorem exists_π_map_eq_of_isPullback (n : ℕ) (x : π (n + 1) X x₀) (hx : π.map ρ hρ x = 1) :
    ∃ a : π (n + 1) F f₀, π.map q hq a = x := by
  refine (δ_eq_one_iff (he := hq) x).1 (π_map_fiberMap_injective sq ht hq hp hρ n ?_)
  rw [δ_natural t ρ sq.w hq hp ht hρ n x, hx, δ_one, π.map_one]

include sq ht hp in
/-- In a pullback square of a fibration `p` whose total space has trivial homotopy groups, the
pulled back fibration is injective on homotopy groups if the base map is surjective on them one
degree higher. -/
theorem π_map_injective_of_isPullback (n : ℕ) [Subsingleton (π (n + 1) P p₀)]
    [Subsingleton (π (n + 2) P p₀)]
    (hsurj : Function.Surjective (π.map ρ hρ : π (n + 2) X x₀ → π (n + 2) B b₀)) :
    Function.Injective (π.map q hq : π (n + 1) F f₀ → π (n + 1) X x₀) := by
  have : KanComplex F := isFibrant_of_fibration q
  suffices h : Function.Injective (π.mapHom q hq) from
    fun a b hab ↦ h (by rwa [π.mapHom_apply, π.mapHom_apply])
  refine (injective_iff_map_eq_one _).2 fun a ha ↦ ?_
  obtain ⟨y, rfl⟩ := (map_eq_one_iff (he := hq) a).1
    ((π.mapHom_apply q hq a).symm.trans (ha.trans π.one_eq_group_one.symm))
  obtain ⟨b, hb⟩ := (δHom_bijective p hp n).2
    (π.map (fiberMap t ρ sq.w x₀ hρ) (fiberMap_app_basePoint t ρ sq.w hq hp ht hρ) y)
  obtain ⟨x, rfl⟩ := hsurj b
  have hy : δ q hq (n + 1) x = y :=
    π_map_fiberMap_injective sq ht hq hp hρ (n + 1)
      ((δ_natural t ρ sq.w hq hp ht hρ (n + 1) x).trans ((δHom_apply _).symm.trans hb))
  rw [← hy]
  exact (map_fiber_ι_δ (p := q) (he := hq) x).trans π.one_eq_group_one

end Pullback
end SSet.KanComplex
