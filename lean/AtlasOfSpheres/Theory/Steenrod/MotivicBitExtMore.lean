import AtlasOfSpheres.Theory.Steenrod.MotivicBitExt
import AtlasOfSpheres.Theory.Steenrod.MotivicModTau
import AtlasOfSpheres.Theory.Steenrod.MotivicTauOne

/-!
# Classical Ext and Ext modulo `τ` for `t ≤ 30`, from the output of `cmot`

The resolution of `MotivicBitExt.lean`, computed by the program `cmot` and checked by the kernel of
Lean, gives two more tables.

* At `τ = 1`: the dimension of the classical `Extˢ,ᵗ(𝔽₂, 𝔽₂)` (`finrank_extA_cmot`). It is the rank of
  the free part over ℂ.
* Modulo `τ`: `Extˢ,ᵗ(𝔽₂[τ], 𝔽₂[τ]/τ)` (`nonempty_extModτ_cmot`). A class that `τ` kills over ℂ in
  `Extˢ⁺¹,ᵗ` gives a further class in `Extˢ,ᵗ` here.

These are theorems about `Ext`, not about the program or a stable stem.
-/

namespace AtlasOfSpheres

open MotivicSteenrod

/-- The generators of `C₀`, counted. -/
theorem cmotCertificate_card_zero (t : ℕ) (ht : t ≤ 30) :
    Fintype.card (cmotCertificate.toCert.Gens 0 t) = extCPlaces30.count (0, t) := by
  have : ∀ t < 31, Fintype.card (cmotCertificate.toCert.Gens 0 t) = extCPlaces30.count (0, t) := by
    decide +kernel
  exact this t (by omega)

/-- **The classical `Extˢ,ᵗ(𝔽₂, 𝔽₂)` over the Steenrod algebra for `t ≤ 30` and all `s`**: its
dimension is the number of times `(s, t)` is in `extCPlaces30`. -/
theorem finrank_extA_cmot (s t : ℕ) (ht : t ≤ 30) :
    Module.finrank (ZMod 2) (SteenrodAlgebra.ExtA s t) = extCPlaces30.count (s, t) := by
  have htop : t ≤ cmotCertificate.toCert.base.top := ht
  rcases s with _ | s
  · exact (cmotValid.finrank_extA_zero cmotCertificate_pairCheck htop).trans
      (cmotCertificate_card_zero t ht)
  · exact (cmotValid.finrank_extA_succ cmotCertificate_pairCheck htop).trans
      (cmotCertificate_card s t ht).1

/-- The generators of `Cₛ` of degree `t`: the classes that are free over ℂ, those that `τ` kills, and
the partners of the ones in `Cₛ₊₁`. -/
theorem cmotCertificate_card_gens (s t : ℕ) (ht : t ≤ 30) :
    Fintype.card (cmotCertificate.toCert.Gens s t) = extCPlaces30.count (s, t) +
      extCTorsionPlaces30.count (s, t) + extCTorsionPlaces30.count (s + 1, t) := by
  by_cases hs : s < 31
  · have : ∀ s < 31, ∀ t < 31, Fintype.card (cmotCertificate.toCert.Gens s t) =
        extCPlaces30.count (s, t) + extCTorsionPlaces30.count (s, t) +
          extCTorsionPlaces30.count (s + 1, t) := by decide +kernel
    exact this s hs t (by omega)
  · have h1 : cmotCertificate.toCert.base.num s = 0 :=
      cmotCertificate.toCert.base.num_eq_zero (by
        have : cmotCertificate.toCert.base.gens.length = 31 := by decide +kernel
        omega)
    have : IsEmpty (cmotCertificate.toCert.Gens s t) := ⟨fun i ↦ (Fin.cast h1 i.1).elim0⟩
    have h2 : ∀ p ∈ extCPlaces30, p.1 < 31 := by decide +kernel
    have h3 : ∀ p ∈ extCTorsionPlaces30, p.1 < 31 := by decide +kernel
    rw [Fintype.card_eq_zero, List.count_eq_zero_of_not_mem fun h ↦ hs (h2 _ h),
      List.count_eq_zero_of_not_mem fun h ↦ hs (h3 _ h),
      List.count_eq_zero_of_not_mem fun h ↦ hs (by have := h3 _ h; omega)]

/-- **`Extˢ,ᵗ(𝔽₂[τ], 𝔽₂[τ]/τ)` over the ℂ-motivic Steenrod algebra for `t ≤ 30` and all `s`**: a copy
of `𝔽₂` (as `𝔽₂[τ]/τ`) for each entry `(s, t)` of `extCPlaces30` and of `extCTorsionPlaces30`, and
one more for each entry `(s + 1, t)` of `extCTorsionPlaces30`. -/
theorem nonempty_extModτ_cmot (s t : ℕ) (ht : t ≤ 30) : Nonempty (ExtModτ s t ≃ₗ[F2τ]
    (Fin (extCPlaces30.count (s, t) + extCTorsionPlaces30.count (s, t) +
      extCTorsionPlaces30.count (s + 1, t)) → F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) := by
  obtain ⟨e⟩ := cmotValid.nonempty_extModτ_equiv cmotCertificate_pairCheck s (t := t) ht
  exact ⟨e.trans (LinearEquiv.funCongrLeft F2τ _
    (Fintype.equivFinOfCardEq (cmotCertificate_card_gens s t ht)).symm)⟩

/-- For `t ≤ 20` the classical table is the one of `SteenrodExt.lean`, found by another program. -/
theorem extCPlaces30_le_20 (s t : ℕ) (ht : t ≤ 20) :
    extCPlaces30.count (s, t) = if s = t then 1 else extPlaces.count (s, t) :=
  (finrank_extA_cmot s t (by omega)).symm.trans (finrank_extA s t ht)

end AtlasOfSpheres
