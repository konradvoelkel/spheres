import AtlasOfSpheres.Theory.Steenrod.MotivicBitData
import AtlasOfSpheres.Theory.Steenrod.MotivicBitResolution
import AtlasOfSpheres.Theory.Steenrod.MotivicExt

/-!
# Ext over the ℂ-motivic Steenrod algebra for `t ≤ 30`, from the output of `cmot`

The generators, weights and differentials in `cmotCertificate` are those of the program `cmot`, read
from one of its save files; the contraction was added by a script. The kernel of Lean checks them
(`cmotCertificate_check`: `decide +kernel`, no compiled code), and `nonempty_extC_table_cmot` is
the result for `t ≤ 30` and every `s`.

This is a theorem about `Ext`, not about the program: it says that this output of `cmot` is right in
these degrees, and nothing about the output in higher degrees. The spectral sequences are not
formalized, so it is only the `E₂` page.
-/

namespace AtlasOfSpheres

open MotivicSteenrod

/-- The part of the check that belongs to one `Cₛ`. One proof for each `s` halves the memory. -/
theorem cmotCertificate_checkAt : ∀ s < 33, ((List.range 31).all fun t ↦
    cmotCertificate.checkAt s t) = true := by
  intro s hs
  interval_cases s <;> decide +kernel

/-- The certificate passes the fast check, by computation in the kernel. -/
theorem cmotCertificate_check : cmotCertificate.check = true := by
  have h1 : (Nat.blt cmotCertificate.top 31 && Nat.beq (cmotCertificate.gen 0).length 1 &&
      Nat.beq (cmotCertificate.gn 0 0).1 0 && Nat.beq (cmotCertificate.gn 0 0).2.1 0 &&
      cmotCertificate.checkMonos && cmotCertificate.checkTerms) = true := by decide +kernel
  have h2 : cmotCertificate.gens.length + 2 = 33 := by decide +kernel
  rw [BitCertificate.check, h1, h2, Bool.true_and, List.all_eq_true]
  exact fun s hs ↦ cmotCertificate_checkAt s (List.mem_range.1 hs)

/-- The output of `cmot` up to degree 30 describes a resolution. -/
theorem cmotValid : cmotCertificate.toCert.Valid :=
  BitCertificate.valid_of_check cmotCertificate_check

/-- The generators cancel in pairs. -/
theorem cmotCertificate_pairCheck : cmotCertificate.toCert.pairCheck = true := by decide +kernel

/-- The places `(s, t)`, `t ≤ 30`, of the free part of `Extˢ,ᵗ` over ℂ, each as often as its rank. -/
def extCPlaces30 : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (1, 2), (1, 4), (1, 8), (1, 16), (2, 2), (2, 4), (2, 5), (2, 8), (2, 9), (2,
    10), (2, 16), (2, 17), (2, 18), (2, 20), (3, 3), (3, 6), (3, 10), (3, 11), (3, 12), (3, 17),
    (3, 18), (3, 20), (3, 21), (3, 22), (3, 24), (4, 4), (4, 11), (4, 13), (4, 18), (4, 19), (4,
    21), (4, 22), (4, 22), (4, 24), (4, 26), (4, 27), (5, 5), (5, 14), (5, 16), (5, 19), (5, 20),
    (5, 20), (5, 22), (5, 23), (5, 25), (5, 26), (5, 28), (5, 29), (6, 6), (6, 16), (6, 17), (6,
    20), (6, 21), (6, 22), (6, 23), (6, 26), (6, 29), (7, 7), (7, 18), (7, 22), (7, 23), (7, 24),
    (7, 30), (8, 8), (8, 23), (8, 25), (8, 30), (9, 9), (9, 26), (9, 28), (10, 10), (10, 28), (10,
    29), (11, 11), (11, 30), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18),
    (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28,
    28), (29, 29), (30, 30)]

/-- The places `(s, t)`, `t ≤ 30`, of the summands `𝔽₂[τ]/τ` of `Extˢ,ᵗ` over ℂ. -/
def extCTorsionPlaces30 : List (ℕ × ℕ) :=
  [(4, 8), (5, 10), (5, 15), (6, 12), (6, 17), (6, 25), (7, 14), (7, 19), (7, 27), (7, 29), (8,
    16), (8, 20), (8, 21), (8, 26), (8, 29), (9, 18), (9, 22), (9, 23), (9, 27), (9, 28), (10,
    20), (10, 24), (10, 25), (10, 29), (10, 30), (11, 22), (11, 26), (11, 27), (12, 24), (12, 28),
    (12, 29), (13, 26), (13, 30), (14, 28), (15, 30)]

/-- The generators of `Cₛ₊₁` in no pair, and those whose `τ`-multiple is a coboundary, counted. -/
theorem cmotCertificate_card (s t : ℕ) (ht : t ≤ 30) :
    Fintype.card (cmotCertificate.toCert.FreeGens s t) = extCPlaces30.count (s + 1, t) ∧
      Fintype.card (cmotCertificate.toCert.TorsionGens s t) =
        extCTorsionPlaces30.count (s + 1, t) := by
  by_cases hs : s < 31
  · have : ∀ s < 31, ∀ t < 31, Fintype.card (cmotCertificate.toCert.FreeGens s t) =
          extCPlaces30.count (s + 1, t) ∧
        Fintype.card (cmotCertificate.toCert.TorsionGens s t) =
          extCTorsionPlaces30.count (s + 1, t) := by decide +kernel
    exact this s hs t (by omega)
  · have h1 : cmotCertificate.toCert.base.num (s + 1) = 0 :=
      cmotCertificate.toCert.base.num_eq_zero (by
        have : cmotCertificate.toCert.base.gens.length = 31 := by decide +kernel
        omega)
    have : IsEmpty (cmotCertificate.toCert.Gens (s + 1) t) :=
      ⟨fun i ↦ (Fin.cast h1 i.1).elim0⟩
    have h2 : ∀ p ∈ extCPlaces30, p.1 < 31 := by decide +kernel
    have h3 : ∀ p ∈ extCTorsionPlaces30, p.1 < 31 := by decide +kernel
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero,
      List.count_eq_zero_of_not_mem fun h ↦ hs (by have := h2 _ h; omega),
      List.count_eq_zero_of_not_mem fun h ↦ hs (by have := h3 _ h; omega)]
    exact ⟨rfl, rfl⟩

/-- **`Extˢ,ᵗ` over the ℂ-motivic Steenrod algebra for `t ≤ 30` and all `s`**: a copy of `𝔽₂[τ]` for
each entry `(s, t)` of `extCPlaces30`, a copy of `𝔽₂[τ]/τ` for each one of `extCTorsionPlaces30`. -/
theorem nonempty_extC_table_cmot (s t : ℕ) (ht : t ≤ 30) : Nonempty (ExtC s t ≃ₗ[F2τ]
    (Fin (extCPlaces30.count (s, t)) → F2τ) ×
      (Fin (extCTorsionPlaces30.count (s, t)) → F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) := by
  have htop : t ≤ cmotCertificate.toCert.base.top := ht
  rcases s with _ | s
  · have h0 : ∀ t < 31, cmotCertificate.toCert.noUnitAt 0 t = true ∧
        Fintype.card (cmotCertificate.toCert.Gens 0 t) = extCPlaces30.count (0, t) ∧
        extCTorsionPlaces30.count (0, t) = 0 := by decide +kernel
    obtain ⟨h1, h2, h3⟩ := h0 t (by omega)
    rw [h3]
    exact ⟨((ExtCertificateC.extZeroEquiv cmotValid htop h1).trans
      (LinearEquiv.funCongrLeft F2τ F2τ (Fintype.equivFinOfCardEq h2).symm)).trans
        LinearEquiv.prodUnique.symm⟩
  · obtain ⟨e⟩ := cmotValid.nonempty_ext_equiv cmotCertificate_pairCheck (s := s) htop
    have hcard := cmotCertificate_card s t ht
    exact ⟨e.trans (LinearEquiv.prodCongr
      (LinearEquiv.funCongrLeft F2τ F2τ (Fintype.equivFinOfCardEq hcard.1).symm)
      (LinearEquiv.funCongrLeft F2τ _ (Fintype.equivFinOfCardEq hcard.2).symm))⟩

/-- For `t ≤ 16` the table from `cmot` is the one of `MotivicExt.lean`, found by another program. -/
theorem extCPlaces30_le_16 : extCPlaces30.filter (fun p ↦ p.2 ≤ 16) = extCPlaces ∧
    extCTorsionPlaces30.filter (fun p ↦ p.2 ≤ 16) = extCTorsionPlaces := by decide

end AtlasOfSpheres
