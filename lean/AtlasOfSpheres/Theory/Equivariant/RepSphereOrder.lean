module

public import AtlasOfSpheres.Theory.Equivariant.SmashSuspension

/-!
# Representation spheres with ordered coordinates

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

An order `β : Fin q ⊕ Fin d ≃ Fin k` of the coordinates identifies `S^{d+qσ}` with the sphere `S^k`
(`repToSphere`), base point to base point (`repToSphere_pt`); under these identifications the smash
of representation spheres is the smash of the underlying spheres, its new coordinate last
(`repToSphere_smash`, with the order `stepIndex`). `PSph.toSphere_reindex`: reindexing and then
identifying is identifying by the composite order.

Split from `Theory/Realization/StableEval.lean` (S1 of `research/lean-superstructure.md`), so that the
equivariant files that use only these orders do not import the realizations.

## Generality

Any orders of the coordinates; the smash with a sphere of one coordinate (`a + b = 1`).
-/

@[expose] public section

open CategoryTheory TauCeti Topology
open scoped unitInterval

noncomputable section

namespace AtlasOfSpheres

open RepSphere

/-- Reindexing the coordinates of a sphere by `r` and then identifying it with the standard sphere
by `β` is identifying it by `r.trans β`. -/
lemma PSph.toSphere_reindex {J J' : Type} [Fintype J] [Fintype J'] {k : ℕ} (r : J ≃ J')
    (β : J' ≃ Fin k) (x : PSph J) :
    PSph.toSphere β (PSph.reindex r x) = PSph.toSphere (r.trans β) x := by
  apply Subtype.ext
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [PSph.toSphere_last, PSph.toSphere_last, PSph.reindex_apply]
    rfl
  · obtain ⟨j, rfl⟩ := (r.trans β).surjective i
    rw [PSph.toSphere_castSucc]
    refine (PSph.toSphere_castSucc β _ (r j)).trans ?_
    rw [PSph.reindex_apply, Option.map_some, Equiv.symm_apply_apply]

/-- An order of two groups of coordinates with a further one (`a + b = 1`) at the end. -/
def stepIndex {m n k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)] (e : Fin n ⊕ Fin m ≃ Fin k) :
    Fin (n + b) ⊕ Fin (m + a) ≃ Fin (k + 1) :=
  (smashIndex m n a b).symm.trans (PSph.sucIndex (Fin b ⊕ Fin a) e)

/-- `stepIndex` sends the coordinates of the first factor of the smash to the same coordinates in
`Fin (k + 1)`. -/
lemma stepIndex_inl {m n k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)] (e : Fin n ⊕ Fin m ≃ Fin k)
    (x : Fin n ⊕ Fin m) : stepIndex a b e (smashIndex m n a b (.inl x)) = (e x).castSucc :=
  (congrArg _ (Equiv.symm_apply_apply _ _)).trans (PSph.sucIndex_inl e x)

/-- `stepIndex` sends the coordinates of the new factor of the smash to the last index. -/
lemma stepIndex_inr {m n k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)] (e : Fin n ⊕ Fin m ≃ Fin k)
    (u : Fin b ⊕ Fin a) : stepIndex a b e (smashIndex m n a b (.inr u)) = Fin.last k :=
  (congrArg _ (Equiv.symm_apply_apply _ _)).trans (PSph.sucIndex_inr e u)

/-- The representation sphere with ordered coordinates. -/
def repToSphere {d q k : ℕ} (β : Fin q ⊕ Fin d ≃ Fin k) : RepSphere d q ≃ₜ Sphere k :=
  (RepSphere.toPSph d q).trans (PSph.toSphere β)

/-- The ordered-coordinate identification sends the base point to the base point. -/
lemma repToSphere_pt {d q k : ℕ} (β : Fin q ⊕ Fin d ≃ Fin k) :
    repToSphere β (RepSphere.pt d q) = Sphere.pt k :=
  (PSph.toSphere_eq_iff β _).2 RepSphere.toPSph_pt

/-- Under the ordered-coordinate identifications, the smash of representation spheres corresponds to
the smash of the underlying spheres. -/
lemma repToSphere_smash {d q k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)]
    (β : Fin q ⊕ Fin d ≃ Fin k) (x : RepSphere d q) (c : RepSphere a b) :
    repToSphere (stepIndex a b β) (RepSphere.smash d q a b (x, c)) =
      PSph.toSphere (PSph.sucIndex (Fin b ⊕ Fin a) β)
        (PSph.smash _ _ ((PSph.toSphere β).symm (repToSphere β x), RepSphere.toPSph a b c)) := by
  refine (congrArg (PSph.toSphere _) (RepSphere.toPSph_smash x c)).trans ?_
  rw [PSph.toSphere_reindex]
  have h : (smashIndex d q a b).trans (stepIndex a b β) = PSph.sucIndex (Fin b ⊕ Fin a) β :=
    Equiv.ext fun x ↦ congrArg (PSph.sucIndex (Fin b ⊕ Fin a) β) (Equiv.symm_apply_apply _ _)
  rw [h]
  exact congrArg (fun y ↦ PSph.toSphere _ (PSph.smash _ _ (y, _)))
    (Homeomorph.symm_apply_apply _ _).symm

end AtlasOfSpheres
