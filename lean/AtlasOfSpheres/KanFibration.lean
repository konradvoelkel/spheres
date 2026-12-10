import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopySequence
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# The long exact sequence of a Kan fibration: naturality, and a contractible total space

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

Three additions to TauCeti's long exact sequence of a Kan fibration
(`SSet.KanComplex.HomotopySequence`), used for the loop spaces of the motivic suspension maps
(`PointedPaths.lean`):

* `KanAux.subsingleton_π_succ_of_rlp`: a simplicial set whose map to a terminal object lifts
  against the monomorphisms has trivial homotopy groups in positive degrees (a boundary glued from
  a pointed simplex and constant simplices is filled).
* `KanAux.δ_natural`: the connecting map `δ` is natural in the fibration
  (`KanAux.π_map_map_eq`: the maps on homotopy groups of two equal composites agree;
  `KanAux.π_map_retract`: a map with a retraction is undone).
* `KanAux.δEquiv`: `δ : π (n + 2) B b ≃* π (n + 1) F e` when the total space has trivial homotopy
  groups in the degrees `n + 1` and `n + 2`.
-/

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra SSet SSet.KanComplex
  SSet.KanComplex.HomotopySequence SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

namespace KanAux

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

@[reassoc (attr := simp)]
lemma fiberMap_ι : fiberMap f g w b hg ≫ (fiber p' b').ι = (fiber p b).ι ≫ f :=
  fiber.lift_ι _ _ _ _

include hf in
lemma fiberMap_app_basePoint :
    (fiberMap f g w b hg).app _ (fiber.basePoint p he) = fiber.basePoint p' he' :=
  Subtype.ext hf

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
    obtain ⟨y, rfl⟩ := (δ_eq_one_iff x).1 hx
    rw [Subsingleton.elim y 1, π.map_one]
  · intro z
    obtain ⟨x, hx⟩ := (map_fiber_ι_eq_one_iff z).1 (by
      have := map_map_fiber_ι (p := p) (he := he) z
      exact Subsingleton.elim _ _)
    exact ⟨x, hx⟩

/-- The connecting map, as an isomorphism of groups, when the total space has trivial homotopy
groups. -/
def δEquiv (n : ℕ) [Subsingleton (π (n + 1) E e)] [Subsingleton (π (n + 2) E e)] :
    π (n + 2) B b ≃* π (n + 1) (fiber p b : SSet) (fiber.basePoint p he) :=
  MulEquiv.ofBijective (δHom p he n) (δHom_bijective p he n)

end Bijective

end KanAux
end AtlasOfSpheres
