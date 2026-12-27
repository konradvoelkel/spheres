import AtlasOfSpheres.Theory.Motivic.ConstantKan
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopy
import AtlasOfSpheres.Theory.Simplicial.CircleClassifying

/-!
# The homotopy groups of the constant sheaf of `Bℤ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`C(-, Bℤ)` is the simplicial presheaf of locally constant functions with values in the simplicial
abelian group `Bℤ` (`intB`), on the smooth schemes of finite type over a field. It is motivically
fibrant (`ConstantKan.lean`), and `S¹ ⟶ Bℤ` is anodyne (`CircleClassifying.lean`).

* `subsingleton_pi_constantSPsh_intB`: `π_n` of its values vanishes for `n ≥ 2`, at every base
  point. An `n`-simplex `[n] ⟶ ℤ` modulo constants whose faces are constant is constant, because two
  of its `n + 1 ≥ 3` vertices lie in a common face.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial SSet SSet.KanComplex

noncomputable section

namespace AtlasOfSpheres

/-! ## Simplices of `Bℤ` with constant faces -/

/-- `Bℤ` has a vertex. -/
instance : Nonempty (intBSSet.{u} _⦋0⦌) := ⟨intCover.app (op ⦋0⦌) (fun _ ↦ 0)⟩

/-- `Bℤ` has one vertex. -/
instance : Subsingleton (intBSSet.{u} _⦋0⦌) where
  allEq a b := by
    obtain ⟨s, rfl⟩ := surjective_intCover _ a
    obtain ⟨t, rfl⟩ := surjective_intCover _ b
    refine (intCover_eq_iff s t).2 fun i j ↦ ?_
    rw [show i = j from Subsingleton.elim (α := Fin 1) i j]

/-- A constant simplex of `Bℤ` is zero. -/
lemma yonedaEquiv_const_intB (y : intBSSet.{u} _⦋0⦌) (n : ℕ) :
    yonedaEquiv (const y : Δ[n] ⟶ intBSSet.{u}) = intCover.app (op ⦋n⦌) (fun _ ↦ 0) := by
  rw [Subsingleton.elim y (intCover.app (op ⦋0⦌) (fun _ ↦ 0))]
  rfl

/-- The faces of the class of `s : [n + 1] ⟶ ℤ`. -/
lemma yonedaEquiv_face_intB {n : ℕ} (s : (codiscrete IntU.{u}) _⦋n + 1⦌) (i : Fin (n + 2)) :
    yonedaEquiv (stdSimplex.δ i ≫ yonedaEquiv.symm (intCover.app _ s)) =
      intCover.app (op ⦋n⦌) (fun j ↦ s (i.succAbove j)) := by
  refine (stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

/-- The face `i` of the class of `s : [n + 1] ⟶ ℤ` is trivial exactly when `s` is constant on it. -/
lemma face_intCover {n : ℕ} (s : (codiscrete IntU.{u}) _⦋n + 1⦌) (i : Fin (n + 2))
    (y : intBSSet.{u} _⦋0⦌)
    (h : stdSimplex.δ i ≫ yonedaEquiv.symm (intCover.app _ s) = const y) (a b : Fin (n + 1)) :
    (s (i.succAbove a)).down = (s (i.succAbove b)).down := by
  have h₂ := (yonedaEquiv_face_intB s i).symm.trans
    ((congrArg yonedaEquiv h).trans (yonedaEquiv_const_intB y n))
  have := (intCover_eq_iff _ _).1 h₂ a b
  change (0 : ℤ) - (s (i.succAbove a)).down = 0 - (s (i.succAbove b)).down at this
  omega

/-- A simplex of `Bℤ` of dimension at least `2` with constant faces is constant. -/
lemma eq_const_of_faces {n : ℕ} (y : intBSSet.{u} _⦋0⦌) (t : Δ[n + 2] ⟶ intBSSet.{u})
    (h : ∀ i, stdSimplex.δ i ≫ t = const y) : t = const y := by
  obtain ⟨t, rfl⟩ := yonedaEquiv.symm.surjective t
  obtain ⟨s, rfl⟩ := surjective_intCover _ t
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_const_intB]
  refine (intCover_eq_iff _ _).2 fun a b ↦ ?_
  have key : ∀ a b : Fin (n + 3), ∃ i, a ≠ i ∧ b ≠ i := fun a b ↦ by
    obtain ⟨i, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b})
      (t := (Finset.univ : Finset (Fin (n + 3))))
      (by rw [Finset.card_univ, Fintype.card_fin]; exact Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact ⟨i, Ne.symm hi.2.1, Ne.symm hi.2.2⟩
  obtain ⟨i, hia, hib⟩ := key a b
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hia
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hib
  have := face_intCover s i y (h i) a' b'
  change (0 : ℤ) - (s (i.succAbove a')).down = 0 - (s (i.succAbove b')).down
  omega

/-! ## The locally constant functions -/

/-- *The higher homotopy groups of `C(V, Bℤ)` vanish.* -/
theorem subsingleton_pi_constantSPsh_intB {k : Type u} [Field k]
    (V : (SmFtSite (Spec (CommRingCat.of k)))ᵒᵖ)
    (y : ((constantSPsh k intBSSet.{u}).obj V) _⦋0⦌) (n : ℕ) :
    Subsingleton (π (n + 2) ((constantSPsh k intBSSet.{u}).obj V) y) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices h : ∀ a : π (n + 2) ((constantSPsh k intBSSet.{u}).obj V) y, a = 1 by rw [h a, h b]
  intro a
  induction a with | mk p
  have hp : p = .const := by
    ext : 1
    refine (constantSPsh.hom_ext fun v ↦ ?_ : p.map = const y)
    rw [const_comp]
    refine eq_const_of_faces _ _ fun i ↦ ?_
    rw [← Category.assoc, PtSimplex.δ_map, const_comp]
  rw [hp, π.one_def]

end AtlasOfSpheres

end
