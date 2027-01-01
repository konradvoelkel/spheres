import AtlasOfSpheres.Theory.Motivic.AlbertDatum
import AtlasOfSpheres.Theory.Motivic.AlbertMatrix

/-!
# Automorphisms of the split Albert algebra for the simple roots of F₄

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `gE₁`, `gF₁`, `gE₂`, `gF₂`: the automorphisms for the two long simple roots and their negatives,
  given by three linear maps of the octonions; the short ones are `gUpper`, `gLower` and their
  conjugates by the cyclic permutation (`AlbertTransitive.lean`).
* `rootAut a k`: the automorphism for the simple root element `k`. Its matrix is the
  root element of the datum `albertDatum` (`AlbertRootMatrix.lean`).

## Generality

Every commutative ring.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2.RootGroup

open TauCeti Matrix AtlasOfSpheres.Sparse AtlasOfSpheres.AlbertF4 AtlasOfSpheres.Chevalley

noncomputable section

section Long

variable {R : Type*} [CommRing R]

/-- A coordinate of the octonions, as a linear form. -/
def cf (j : Fin 8) : Octonion R →ₗ[R] R where
  toFun x := octCrd x j
  map_add' _ _ := by fin_cases j <;> rfl
  map_smul' _ _ := by fin_cases j <;> rfl

/-- The linear map that adds `c` times the coordinate `j` to the coordinate `i` and `c'` times the
coordinate `j'` to the coordinate `i'`. -/
def sh (i j i' j' : Fin 8) (c c' : R) : Octonion R →ₗ[R] Octonion R :=
  LinearMap.id + (c • cf j).smulRight (ofCrd (Pi.single i 1)) +
    (c' • cf j').smulRight (ofCrd (Pi.single i' 1))

lemma sh_apply (i j i' j' : Fin 8) (c c' : R) (x : Octonion R) : sh i j i' j' c c' x =
    x + (c * octCrd x j) • ofCrd (Pi.single i 1) +
      (c' * octCrd x j') • ofCrd (Pi.single i' 1) := rfl

/-- Evaluation of the coordinates. -/
macro "oct_simp" : tactic => `(tactic|
  simp [sh_apply, octCrd, ofCrd, Octonion.norm_def, dotProduct, Fin.sum_univ_three, cross_apply,
    vecHead, vecTail])

/-- An identity of octonions, by coordinates. -/
macro "oct_ring" : tactic => `(tactic| (
  refine oct_ext ?_ ?_ (fun k ↦ ?_) fun k ↦ ?_
  · oct_simp <;> ring
  · oct_simp <;> ring
  all_goals
    fin_cases k <;> oct_simp <;> ring))

/-- The long simple root element `1`. -/
def gE₁ (s : R) : F4 R :=
  gBlock (fun _ ↦ sh 3 2 5 6 s (-s)) (fun _ ↦ sh 3 2 5 6 (-s) s)
    (fun _ _ ↦ by oct_ring) (fun _ _ ↦ by oct_ring) (fun _ _ ↦ by oct_simp; ring)
    (fun _ _ _ ↦ by oct_ring)

/-- The long simple root element `1`, opposite. -/
def gF₁ (s : R) : F4 R :=
  gBlock (fun _ ↦ sh 2 3 6 5 s (-s)) (fun _ ↦ sh 2 3 6 5 (-s) s)
    (fun _ _ ↦ by oct_ring) (fun _ _ ↦ by oct_ring) (fun _ _ ↦ by oct_simp; ring)
    (fun _ _ _ ↦ by oct_ring)

private lemma triE₀ (s : R) (x y : Octonion R) : Octonion.conj (sh 0 5 2 1 (-s) (-s) x *
    sh 6 4 7 3 (-s) s y) = sh 1 5 2 0 s s (Octonion.conj (x * y)) := by oct_ring

private lemma triE₁ (s : R) (x y : Octonion R) : Octonion.conj (sh 6 4 7 3 (-s) s x *
    sh 1 5 2 0 s s y) = sh 0 5 2 1 (-s) (-s) (Octonion.conj (x * y)) := by oct_ring

private lemma triE₂ (s : R) (x y : Octonion R) : Octonion.conj (sh 1 5 2 0 s s x *
    sh 0 5 2 1 (-s) (-s) y) = sh 6 4 7 3 (-s) s (Octonion.conj (x * y)) := by oct_ring

/-- The long simple root element `2`. -/
def gE₂ (s : R) : F4 R :=
  gBlock ![sh 1 5 2 0 s s, sh 0 5 2 1 (-s) (-s), sh 6 4 7 3 (-s) s]
    ![sh 1 5 2 0 (-s) (-s), sh 0 5 2 1 s s, sh 6 4 7 3 s (-s)]
    (fun i _ ↦ by fin_cases i <;> oct_ring) (fun i _ ↦ by fin_cases i <;> oct_ring)
    (fun i _ ↦ by fin_cases i <;> oct_simp <;> ring) (fun i x y ↦ by
      fin_cases i
      · exact triE₀ s x y
      · exact triE₁ s x y
      · exact triE₂ s x y)

private lemma triF₀ (s : R) (x y : Octonion R) : Octonion.conj (sh 1 2 5 0 (-s) (-s) x *
    sh 3 7 4 6 s (-s) y) = sh 0 2 5 1 s s (Octonion.conj (x * y)) := by oct_ring

private lemma triF₁ (s : R) (x y : Octonion R) : Octonion.conj (sh 3 7 4 6 s (-s) x *
    sh 0 2 5 1 s s y) = sh 1 2 5 0 (-s) (-s) (Octonion.conj (x * y)) := by oct_ring

private lemma triF₂ (s : R) (x y : Octonion R) : Octonion.conj (sh 0 2 5 1 s s x *
    sh 1 2 5 0 (-s) (-s) y) = sh 3 7 4 6 s (-s) (Octonion.conj (x * y)) := by oct_ring

/-- The long simple root element `2`, opposite. -/
def gF₂ (s : R) : F4 R :=
  gBlock ![sh 0 2 5 1 s s, sh 1 2 5 0 (-s) (-s), sh 3 7 4 6 s (-s)]
    ![sh 0 2 5 1 (-s) (-s), sh 1 2 5 0 s s, sh 3 7 4 6 (-s) s]
    (fun i _ ↦ by fin_cases i <;> oct_ring) (fun i _ ↦ by fin_cases i <;> oct_ring)
    (fun i _ ↦ by fin_cases i <;> oct_simp <;> ring) (fun i x y ↦ by
      fin_cases i
      · exact triF₀ s x y
      · exact triF₁ s x y
      · exact triF₂ s x y)

end Long

section Roots

variable {A : Type*} [CommRing A]

/-- The automorphisms for the simple roots and their negatives. -/
def rootAut (a : A) : Fin 4 ⊕ Fin 4 → F4 A :=
  Sum.elim ![gE₁ a, gE₂ a, gUpper a, gRot * gRot * gUpper a * gRot]
    ![gF₁ a, gF₂ a, gLower a, gRot * gRot * gLower a * gRot]

omit [CommRing A] in
lemma crd_ext {v w : Fin 27 → A} (h : ∀ k, v (idx k) = w (idx k)) : v = w :=
  funext fun k ↦ by simpa using h (idx.symm k)

/-- Evaluation of a list of entries. -/
lemma root_mulVec (k : Fin 4 ⊕ Fin 4) (a : A) (v : Fin 27 → A) (i : Fin 27) :
    ((1 + a • (toMat (rL k)).map (Int.cast : ℤ → A) +
      a ^ 2 • (toMat (rL2 k)).map (Int.cast : ℤ → A) : Matrix (Fin 27) (Fin 27) A) *ᵥ v) i =
        v i + a * app (rL k) v i + a ^ 2 * app (rL2 k) v i := by
  rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, toMat_mulVec, toMat_mulVec, smul_eq_mul, smul_eq_mul]

end Roots

end

end AtlasOfSpheres.OP2.RootGroup
