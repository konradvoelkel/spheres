import AtlasOfSpheres.Theory.Classical.SecondStem
import AtlasOfSpheres.Theory.Classical.CoverProducts

/-!
# The second stem is $`\mathbb{Z}/2`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

`CoverProducts.not_subsingleton_spherePi_three_five` proves $`\pi_5(S^3) \neq 0`; `SecondStem`
reduces the second stem to that. Together:

## Main results

* `spherePi_three_five`: $`\pi_5(S^3) \cong \mathbb{Z}/2`.
* `spherePi_add_two`: $`\pi_{n+2}(S^n) \cong \mathbb{Z}/2` for $`n \geq 3`, with the two indices
  free, in the form the statements of the atlas have.
* `stableStem_two`: $`\pi^s_2 \cong \mathbb{Z}/2`.

## References

The value is the one the atlas cites from Toda's tables; no source was read for this file. The
proof is the one sketched in `CoverProducts`.
-/

namespace AtlasOfSpheres.SecondStem

/-- *$`\pi_5(S^3) \cong \mathbb{Z}/2`.* -/
theorem spherePi_three_five : Nonempty (Additive (SpherePi 3 5) ≃+ ZMod 2) :=
  nonempty_spherePi_three_five_addEquiv_zmod_two_iff.2
    CoverProducts.not_subsingleton_spherePi_three_five

/-- *$`\pi_i(S^n) \cong \mathbb{Z}/2` for $`n \geq 3` and $`i = n + 2`.* -/
theorem spherePi_add_two {n i : ℕ} [NeZero i] (hn : 3 ≤ n) (hi : i = n + 2) :
    Nonempty (Additive (SpherePi n i) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := nonempty_spherePi_add_two_addEquiv' hn hi
  obtain ⟨f⟩ := spherePi_three_five
  exact ⟨e.trans f⟩

/-- *$`\pi^s_2 \cong \mathbb{Z}/2`.* -/
theorem stableStem_two : Nonempty (StableStem 2 ≃+ ZMod 2) := by
  obtain ⟨e⟩ := nonempty_stableStem_two_addEquiv
  obtain ⟨f⟩ := spherePi_three_five
  exact ⟨e.trans f⟩

end AtlasOfSpheres.SecondStem
