import AtlasOfSpheres.Theory.Motivic.AlbertRootElements

/-!
# The matrices of the simple root automorphisms

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `Φ_rootAut`: the matrix of the automorphism `rootAut a k` of the split Albert algebra is the
  simple root element `k` of the Chevalley datum `albertDatum`.
* `points_le_range`: *every point of the Chevalley group of `albertDatum` is the matrix of an
  automorphism of the split Albert algebra.* By the density of the big cell (`universalPoint_mem`)
  this is a consequence of `Φ_rootAut`.

## Generality

Every commutative ring.

## References

None was read for this file.
-/

universe u

open TauCeti Matrix AtlasOfSpheres.Sparse AtlasOfSpheres.AlbertF4 AtlasOfSpheres.Chevalley

namespace AtlasOfSpheres.OP2.RootGroup

noncomputable section

variable {A : Type*} [CommRing A]

lemma crd_eq (x : AlbertAlgebra A) : crd A x = ![
    x.diag 0, x.diag 1, x.diag 2, (x.offDiag 0).a, (x.offDiag 0).b, (x.offDiag 0).v 0,
    (x.offDiag 0).v 1, (x.offDiag 0).v 2, (x.offDiag 0).w 0, (x.offDiag 0).w 1,
    (x.offDiag 0).w 2, (x.offDiag 1).a, (x.offDiag 1).b, (x.offDiag 1).v 0, (x.offDiag 1).v 1,
    (x.offDiag 1).v 2, (x.offDiag 1).w 0, (x.offDiag 1).w 1, (x.offDiag 1).w 2, (x.offDiag 2).a,
    (x.offDiag 2).b, (x.offDiag 2).v 0, (x.offDiag 2).v 1, (x.offDiag 2).v 2, (x.offDiag 2).w 0,
    (x.offDiag 2).w 1, (x.offDiag 2).w 2] := by
  funext k
  fin_cases k <;> rfl

private lemma rE₀ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inl 0)) (crd A x) i + a ^ 2 * app (rL2 (.inl 0)) (crd A x) i =
      crd A ((gE₁ a).1 x) i := by
  change _ = crd A (block (fun _ ↦ sh 3 2 5 6 a (-a)) x) i
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, eL, eL2, block, sh_apply, octCrd, ofCrd,
      vecHead, vecTail]

private lemma rE₁ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inl 1)) (crd A x) i + a ^ 2 * app (rL2 (.inl 1)) (crd A x) i =
      crd A ((gE₂ a).1 x) i := by
  change _ = crd A (block (![sh 1 5 2 0 a a, sh 0 5 2 1 (-a) (-a), sh 6 4 7 3 (-a) a]) x) i
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, eL, eL2, block, sh_apply, octCrd, ofCrd,
      vecHead, vecTail]

private lemma rE₂ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inl 2)) (crd A x) i + a ^ 2 * app (rL2 (.inl 2)) (crd A x) i =
      crd A ((gUpper a).1 x) i := by
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, eL, eL2, gUpper, F4.mk', upper]
  all_goals ring

private lemma rE₃ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inl 3)) (crd A x) i + a ^ 2 * app (rL2 (.inl 3)) (crd A x) i =
      crd A ((gRot * gRot * gUpper a * gRot).1 x) i := by
  change _ = crd A (rot (rot (upper a (rot x)))) i
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, eL, eL2, rot, upper]
  all_goals ring

private lemma rF₀ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inr 0)) (crd A x) i + a ^ 2 * app (rL2 (.inr 0)) (crd A x) i =
      crd A ((gF₁ a).1 x) i := by
  change _ = crd A (block (fun _ ↦ sh 2 3 6 5 a (-a)) x) i
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, fL, fL2, block, sh_apply, octCrd, ofCrd,
      vecHead, vecTail]

private lemma rF₁ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inr 1)) (crd A x) i + a ^ 2 * app (rL2 (.inr 1)) (crd A x) i =
      crd A ((gF₂ a).1 x) i := by
  change _ = crd A (block (![sh 0 2 5 1 a a, sh 1 2 5 0 (-a) (-a), sh 3 7 4 6 a (-a)]) x) i
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, fL, fL2, block, sh_apply, octCrd, ofCrd,
      vecHead, vecTail]

private lemma rF₂ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inr 2)) (crd A x) i + a ^ 2 * app (rL2 (.inr 2)) (crd A x) i =
      crd A ((gLower a).1 x) i := by
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, fL, fL2, gLower, F4.mk', lower]
  all_goals ring

private lemma rF₃ (a : A) (x : AlbertAlgebra A) (i : Fin 27) :
    crd A x i + a * app (rL (.inr 3)) (crd A x) i + a ^ 2 * app (rL2 (.inr 3)) (crd A x) i =
      crd A ((gRot * gRot * gLower a * gRot).1 x) i := by
  change _ = crd A (rot (rot (lower a (rot x)))) i
  rw [crd_eq, crd_eq]
  fin_cases i <;> simp [app, rL, rL2, fL, fL2, rot, lower]
  all_goals ring

/-- *The simple root elements are automorphisms.* -/
theorem Φ_rootAut (k : Fin 4 ⊕ Fin 4) (a : Multiplicative A) :
    Φ (rootAut a.toAdd k) = ((sr albertDatum A k a).1 : GL (Fin 27) A) := by
  refine Φ_eq fun x ↦ funext fun i ↦ ?_
  refine (congrArg (fun M : Matrix (Fin 27) (Fin 27) A ↦ (M *ᵥ crd A x) i)
    (coe_sr_albertDatum k a)).trans ((root_mulVec k a.toAdd _ i).trans ?_)
  rcases k with k | k <;> fin_cases k
  · exact rE₀ _ x i
  · exact rE₁ _ x i
  · exact rE₂ _ x i
  · exact rE₃ _ x i
  · exact rF₀ _ x i
  · exact rF₁ _ x i
  · exact rF₂ _ x i
  · exact rF₃ _ x i

/-- *The Chevalley group of `albertDatum` acts by automorphisms of the split Albert algebra.* -/
theorem points_le_range (A : Type u) [CommRing A] :
    (albertDatum.points A : Subgroup (GL (Fin 27) A)) ≤ (Φ (A := A)).range := by
  obtain ⟨g, hg⟩ := universalPoint_mem albertDatum albertDatum_weightLattice
    (fun A _ ↦ (Φ (A := A)).range) (fun _ _ _ _ _ hf _ h ↦ mem_range_of_map hf h)
    fun _ _ k a ↦ ⟨_, Φ_rootAut k a⟩
  intro M hM
  let φ := albertDatum.evalRingHom ⟨M, hM⟩
  refine ⟨F4.map φ g, (Φ_map φ g).trans ((congrArg (GeneralLinearGroup.map φ) hg).trans ?_)⟩
  exact (coe_pmap albertDatum φ _).symm.trans (congrArg Subtype.val (pmap_eval albertDatum ⟨M, hM⟩))

end

end AtlasOfSpheres.OP2.RootGroup
