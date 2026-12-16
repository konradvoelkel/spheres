/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Algebra

/-!
# Localization of a surjective ring homomorphism at a prime

For a surjective ring homomorphism `f : A →+* A'` and a prime `Q` of `A'`, the induced map from the
localization of `A` at `f ⁻¹ Q` to the localization of `A'` at `Q` is surjective, and its kernel is
the extension of the kernel of `f` (`IsLocalization.AtPrime.exists_map_surjective`).
-/

public section

/-- Localizing a surjection `f : A → A'` at a prime of `A'` gives a surjection, with the kernel of
`f` extended. -/
theorem IsLocalization.AtPrime.exists_map_surjective {A A' B C : Type*} [CommRing A]
    [CommRing A'] [CommRing B] [CommRing C] (f : A →+* A') (hf : Function.Surjective f)
    (Q : Ideal A') [Q.IsPrime] [Algebra A B] [Algebra A' C] [IsLocalization.AtPrime B (Q.comap f)]
    [IsLocalization.AtPrime C Q] :
    ∃ g : B →+* C, (∀ a, g (algebraMap A B a) = algebraMap A' C (f a)) ∧ Function.Surjective g ∧
      RingHom.ker g = (RingHom.ker f).map (algebraMap A B) := by
  have hM : (Q.comap f).primeCompl.map f = Q.primeCompl := by
    ext b
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · obtain ⟨a, rfl⟩ := hf b
      exact ⟨a, hb, rfl⟩
  have : IsLocalization ((Q.comap f).primeCompl.map f) C := by
    rw [hM]
    infer_instance
  exact ⟨IsLocalization.map C f (Q.comap f).primeCompl.le_comap_map,
    fun a ↦ IsLocalization.map_eq _ a, IsLocalization.map_surjective_of_surjective _ _ _ hf,
    IsLocalization.ker_map C f rfl⟩
