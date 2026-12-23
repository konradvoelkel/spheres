import AtlasOfSpheres.Theory.Steenrod.MotivicExtPairs
import AtlasOfSpheres.Theory.Steenrod.MotivicResolutionData

/-!
# Ext over the ℂ-motivic Steenrod algebra in low degrees

`ExtC s t` is `Ext^{s,t}(𝔽₂[τ], 𝔽₂[τ])` over the ℂ-motivic Steenrod algebra, an `𝔽₂[τ]`-module.
`nonempty_extC_table` is the result for `t ≤ 16` and every `s`: `𝔽₂[τ]` at the places of
`extCPlaces`, `𝔽₂[τ]/τ` at those of `extCTorsionPlaces` (the powers `h₁ᵏ`, `4 ≤ k ≤ 8`, and
`h₁²c₀`), and zero elsewhere.

The certificate was found by a program; that it is right is checked by Lean's kernel
(`decide +kernel`, no compiled code). The Adams–Novikov and Adams spectral sequences are not
formalized, so this is only the `E₂` page.
-/

namespace AtlasOfSpheres

open MotivicSteenrod

/-- The certificate passes the check, by computation in the kernel. -/
theorem motivicCertificate_check : motivicCertificate.check = true := by decide +kernel

/-- The certificate is valid. -/
theorem motivicValid : motivicCertificate.Valid :=
  motivicCertificate.valid_of_check motivicCertificate_check

/-- The generators of the certificate cancel in pairs. -/
theorem motivicCertificate_pairCheck : motivicCertificate.pairCheck = true := by decide +kernel

/-- The places `(s, t)`, `t ≤ 16`, where `Extˢ,ᵗ` over ℂ is `𝔽₂[τ]`. -/
def extCPlaces : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (1, 2), (1, 4), (1, 8), (1, 16), (2, 2), (2, 4), (2, 5), (2, 8), (2, 9),
    (2, 10), (2, 16), (3, 3), (3, 6), (3, 10), (3, 11), (3, 12), (4, 4), (4, 11), (4, 13), (5, 5),
    (5, 14), (5, 16), (6, 6), (6, 16), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12),
    (13, 13), (14, 14), (15, 15), (16, 16)]

/-- The places `(s, t)`, `t ≤ 16`, where `Extˢ,ᵗ` over ℂ is `𝔽₂[τ]/τ`: those of `h₁ᵏ`,
`4 ≤ k ≤ 8`, and of `h₁²c₀` at `(5, 15)`. The names are the usual ones for these places; the
theorem is about the groups only. -/
def extCTorsionPlaces : List (ℕ × ℕ) :=
  [(4, 8), (5, 10), (5, 15), (6, 12), (7, 14), (8, 16)]

/-- **`Extˢ,ᵗ` over the ℂ-motivic Steenrod algebra for `t ≤ 16` and all `s`**: `𝔽₂[τ]` at the
places of `extCPlaces`, `𝔽₂[τ]/τ` at those of `extCTorsionPlaces`, and `0` elsewhere. -/
theorem nonempty_extC_table (s t : ℕ) (ht : t ≤ 16) : Nonempty (ExtC s t ≃ₗ[F2τ]
    (Fin (if (s, t) ∈ extCPlaces then 1 else 0) → F2τ) ×
      (Fin (if (s, t) ∈ extCTorsionPlaces then 1 else 0) →
        F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) := by
  have htop : t ≤ motivicCertificate.base.top := ht
  rcases s with _ | s
  · have h0 : ∀ t < 17, motivicCertificate.noUnitAt 0 t = true ∧
        Fintype.card (motivicCertificate.Gens 0 t) = (if (0, t) ∈ extCPlaces then 1 else 0) ∧
        (0, t) ∉ extCTorsionPlaces := by decide +kernel
    obtain ⟨h1, h2, h3⟩ := h0 t (by omega)
    rw [ite_eq_right h3]
    exact ⟨((ExtCertificateC.extZeroEquiv motivicValid htop h1).trans
      (LinearEquiv.funCongrLeft F2τ F2τ (Fintype.equivFinOfCardEq h2).symm)).trans
        LinearEquiv.prodUnique.symm⟩
  · obtain ⟨e⟩ := motivicValid.nonempty_ext_equiv motivicCertificate_pairCheck (s := s) htop
    have hcard : Fintype.card (motivicCertificate.FreeGens s t) =
          (if (s + 1, t) ∈ extCPlaces then 1 else 0) ∧
        Fintype.card (motivicCertificate.TorsionGens s t) =
          (if (s + 1, t) ∈ extCTorsionPlaces then 1 else 0) := by
      by_cases hs : s < 17
      · have : ∀ s < 17, ∀ t < 17, Fintype.card (motivicCertificate.FreeGens s t) =
              (if (s + 1, t) ∈ extCPlaces then 1 else 0) ∧
            Fintype.card (motivicCertificate.TorsionGens s t) =
              (if (s + 1, t) ∈ extCTorsionPlaces then 1 else 0) := by decide +kernel
        exact this s hs t (by omega)
      · have h1 : motivicCertificate.base.num (s + 1) = 0 :=
          motivicCertificate.base.num_eq_zero (by
            have : motivicCertificate.base.gens.length = 17 := by decide
            omega)
        have : IsEmpty (motivicCertificate.Gens (s + 1) t) :=
          ⟨fun i ↦ (Fin.cast h1 i.1).elim0⟩
        have h2 : ∀ p ∈ extCPlaces, p.1 < 17 := by decide
        have h3 : ∀ p ∈ extCTorsionPlaces, p.1 < 17 := by decide
        rw [Fintype.card_eq_zero, Fintype.card_eq_zero,
          ite_eq_right fun h ↦ hs (by have := h2 _ h; omega),
          ite_eq_right fun h ↦ hs (by have := h3 _ h; omega)]
        exact ⟨rfl, rfl⟩
    exact ⟨e.trans (LinearEquiv.prodCongr
      (LinearEquiv.funCongrLeft F2τ F2τ (Fintype.equivFinOfCardEq hcard.1).symm)
      (LinearEquiv.funCongrLeft F2τ _ (Fintype.equivFinOfCardEq hcard.2).symm))⟩

/-- `Extˢ,ᵗ` over ℂ is `𝔽₂[τ]/τ` at the places of `extCTorsionPlaces`. -/
theorem nonempty_extC_torsion (s t : ℕ) (h : (s, t) ∈ extCTorsionPlaces) :
    Nonempty (ExtC s t ≃ₗ[F2τ] (F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) := by
  have h1 : ∀ p ∈ extCTorsionPlaces, p.2 ≤ 16 ∧ p ∉ extCPlaces := by decide
  obtain ⟨e⟩ := nonempty_extC_table s t (h1 _ h).1
  rw [ite_eq_right (h1 _ h).2, ite_eq_left h] at e
  exact ⟨(e.trans LinearEquiv.uniqueProd).trans (LinearEquiv.funUnique (Fin 1) F2τ _)⟩

/-- **`Extˢ,ᵗ` over ℂ for `t ≤ 16` is free, except at the places of `extCTorsionPlaces`**. -/
theorem free_extC (s t : ℕ) (ht : t ≤ 16) (h : (s, t) ∉ extCTorsionPlaces) :
    Module.Free F2τ (ExtC s t) := by
  obtain ⟨e⟩ := nonempty_extC_table s t ht
  rw [ite_eq_right h] at e
  exact Module.Free.of_equiv (e.trans LinearEquiv.prodUnique).symm

/-- **`Ext⁴,⁸ ≅ 𝔽₂[τ]/τ`**: the class `h₁⁴`, killed by `τ`. -/
theorem nonempty_extC_four_eight :
    Nonempty (ExtC 4 8 ≃ₗ[F2τ] (F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) :=
  nonempty_extC_torsion 4 8 (by decide)

end AtlasOfSpheres
