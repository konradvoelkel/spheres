import AtlasOfSpheres.Theory.Classical.FirstStem
import AtlasOfSpheres.Theory.Classical.FreudenthalEven
import AtlasOfSpheres.Theory.Classical.HopfSplitting
import AtlasOfSpheres.ForMathlib.GroupTheory.Subgroup.Simple

/-!
# The second stem, reduced to $\pi_5(S^3)$

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

The groups $\pi_{n+2}(S^n)$ for $n \geq 3$ and the stable stem $\pi^s_2$ are all isomorphic to
$\pi_5(S^3)$, and $\pi_5(S^3)$ is $\mathbb{Z}/2$ or $0$. This file does not decide which: that
$\pi_5(S^3) \neq 0$ (equivalently $\eta_3 \circ \eta_4 \neq 0$) is not proved in this repository.

* $\pi_5(S^3)$ is a quotient of $\pi_4(S^2) \cong \mathbb{Z}/2$: the suspension
  $E \colon \pi_4(S^2) \to \pi_5(S^3)$ is onto, because $2$ is even
  (`Freudenthal.surjective_sphereSuspensionHom_of_even`).
* $\pi_6(S^4) \cong \pi_5(S^3)$: the quaternionic Hopf fibration splits
  $\pi_6(S^4) \cong \pi_5(S^3) \times \pi_6(S^7)$ (`HopfSplitting.nonempty_splitting_four'`), and
  $\pi_6(S^7) = 0$.
* From $S^4$ on the suspension is bijective (`Freudenthal.bijective_sphereSuspensionHom`).

## Main results

* `nonempty_addEquiv_zmod_two_iff`: $\pi_5(S^3) \cong \mathbb{Z}/2$ if and only if
  $\pi_5(S^3) \neq 0$.
* `nonempty_addEquiv_three_five`: $\pi_{n+2}(S^n) \cong \pi_5(S^3)$ for $n \geq 3$.
* `nonempty_stableStem_two_addEquiv`: $\pi^s_2 \cong \pi_5(S^3)$.

## Generality

The statements are about these groups only. The pattern (a quotient of a group of prime order
is that group or trivial) is `AddMonoidHom.bijective_of_surjective_of_isSimpleAddGroup`.

## References

The reduction is the standard one (Freudenthal's theorem and the Hopf fibration); no source was
read for this file.
-/

noncomputable section

open TauCeti

namespace AtlasOfSpheres.SecondStem

open Freudenthal FirstStem HopfSplitting

/-- The suspension $E \colon \pi_4(S^2) \to \pi_5(S^3)$ is onto: the case $n = 2$ of
`Freudenthal.surjective_sphereSuspensionHom_of_even`. -/
theorem surjective_sphereSuspensionHom_two_three :
    Function.Surjective (sphereSuspensionHom 2 3) :=
  surjective_sphereSuspensionHom_of_even 0 (by decide)

/-- **$\pi_5(S^3) \cong \mathbb{Z}/2$ if and only if $\pi_5(S^3) \neq 0$.**

Proof: $\pi_4(S^2) \cong \mathbb{Z}/2$ (`FirstStem.spherePi_two_four`) maps onto $\pi_5(S^3)$
(`surjective_sphereSuspensionHom_two_three`), and a homomorphism from a group of prime order onto a
nontrivial group is bijective
(`AddMonoidHom.bijective_of_surjective_of_isSimpleAddGroup`). -/
theorem nonempty_addEquiv_zmod_two_iff :
    Nonempty (Additive (SpherePi 3 5) ≃+ ZMod 2) ↔ ¬ Subsingleton (SpherePi 3 5) := by
  refine ⟨fun ⟨e⟩ h ↦ ?_, fun h ↦ ?_⟩
  · have : Subsingleton (Additive (SpherePi 3 5)) := h
    exact absurd (e.symm.injective.subsingleton.elim (0 : ZMod 2) 1) (by decide)
  · obtain ⟨e⟩ := spherePi_two_four
    have : Nontrivial (Additive (SpherePi 3 5)) := not_subsingleton_iff_nontrivial.1 fun h' ↦
      h (Additive.ofMul.subsingleton_congr.2 h')
    let f : ZMod 2 →+ Additive (SpherePi 3 5) :=
      (sphereSuspensionHom 2 3).toAdditive.comp e.symm.toAddMonoidHom
    exact ⟨(AddEquiv.ofBijective f (f.bijective_of_surjective_of_isSimpleAddGroup
      (surjective_sphereSuspensionHom_two_three.comp e.symm.surjective))).symm⟩

/-- **$\pi_6(S^4) \cong \pi_5(S^3)$**: the quaternionic Hopf fibration gives
$\pi_6(S^4) \cong \pi_5(S^3) \times \pi_6(S^7)$ (`HopfSplitting.nonempty_splitting_four'`), and
$\pi_6(S^7) = 0$. -/
theorem nonempty_addEquiv_four_six :
    Nonempty (Additive (SpherePi 4 6) ≃+ Additive (SpherePi 3 5)) := by
  obtain ⟨e⟩ := nonempty_splitting_four' (i := 6) (j := 5) rfl
  have : Subsingleton (Additive (SpherePi 7 6)) :=
    subsingleton_spherePi (n := 7) (k := 6) (by omega) _
  have : Unique (Additive (SpherePi 7 6)) := uniqueOfSubsingleton 0
  exact ⟨e.trans AddEquiv.prodUnique⟩

/-- **$\pi_{n+2}(S^n) \cong \pi_5(S^3)$ for $n \geq 3$**, written with $n = m + 3$.

Proof: by induction on $m$. For $m = 1$ this is `nonempty_addEquiv_four_six`. From there on the
suspension $\pi_{m+6}(S^{m+4}) \to \pi_{m+7}(S^{m+5})$ is bijective by Freudenthal's theorem
(`Freudenthal.bijective_sphereSuspensionHom`), because $m + 6 < 2(m + 4) - 1$. -/
theorem nonempty_addEquiv_three_five :
    ∀ m : ℕ, Nonempty (Additive (SpherePi (m + 3) (m + 5)) ≃+ Additive (SpherePi 3 5))
  | 0 => ⟨AddEquiv.refl _⟩
  | 1 => nonempty_addEquiv_four_six
  | m + 2 => by
    obtain ⟨e⟩ := nonempty_addEquiv_three_five (m + 1)
    exact ⟨(MulEquiv.ofBijective (sphereSuspensionHom (m + 4) (m + 5))
      (bijective_sphereSuspensionHom (by omega) (by omega))).toAdditive.symm.trans e⟩

/-- $\pi_i(S^n) \cong \pi_5(S^3)$ for $n \geq 3$ and $i = n + 2$: `nonempty_addEquiv_three_five`
with the two indices free, in the form the statements of the atlas have. -/
theorem nonempty_addEquiv_three_five' {n i : ℕ} [NeZero i] (hn : 3 ≤ n) (hi : i = n + 2) :
    Nonempty (Additive (SpherePi n i) ≃+ Additive (SpherePi 3 5)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain rfl : i = m + 5 := by omega
  exact nonempty_addEquiv_three_five m

/-- **$\pi^s_2 \cong \pi_5(S^3)$**: $\pi_6(S^4)$ is in the stable range
(`Freudenthal.bijective_stableStemι`), and $\pi_6(S^4) \cong \pi_5(S^3)$
(`nonempty_addEquiv_four_six`). -/
theorem nonempty_stableStem_two_addEquiv :
    Nonempty (StableStem 2 ≃+ Additive (SpherePi 3 5)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_four_six
  let φ : Additive (SpherePi 4 6) ≃+ StableStem (2 : ℕ) :=
    AddEquiv.ofBijective (stableStemι 2 2) (bijective_stableStemι le_rfl)
  exact ⟨φ.symm.trans e⟩

end AtlasOfSpheres.SecondStem
