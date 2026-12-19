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
`CoverOfSphere.not_subsingleton_spherePi_three_five_of_isZero` reduces it to
$H_6(S^3\langle 3 \rangle; \mathbb{F}_2) = 0$ for the $3$-connected cover of $S^3$.

* $\pi_5(S^3)$ is a quotient of $\pi_4(S^2) \cong \mathbb{Z}/2$: the suspension
  $E \colon \pi_4(S^2) \to \pi_5(S^3)$ is onto, because $2$ is even
  (`Freudenthal.surjective_sphereSuspensionHom_of_even`).
* $\pi_6(S^4) \cong \pi_5(S^3)$: the quaternionic Hopf fibration splits
  $\pi_6(S^4) \cong \pi_5(S^3) \times \pi_6(S^7)$ (`HopfSplitting.nonempty_splitting_four'`), and
  $\pi_6(S^7) = 0$.
* From $S^4$ on the suspension is bijective (`Freudenthal.bijective_sphereSuspensionHom`).

## Main results

* `nonempty_spherePi_three_five_addEquiv_zmod_two_iff`: $\pi_5(S^3) \cong \mathbb{Z}/2$ if and
  only if $\pi_5(S^3) \neq 0$.
* `nonempty_spherePi_add_two_addEquiv`: $\pi_{n+2}(S^n) \cong \pi_5(S^3)$ for $n \geq 3$.
* `nonempty_stableStem_two_addEquiv`: $\pi^s_2 \cong \pi_5(S^3)$.
* `singularCohomologyMap_eq_zero_of_span_sphericalProducts`: on a topological monoid with
  $\pi_3 = 0$ whose $H_4(-; \mathbb{F}_2)$ is spanned by products with spherical classes, every
  map from $\mathbb{CP}^1$ is zero on $H^2(-; \mathbb{F}_2)$. This is the step of the proof of
  $\pi_5(S^3) \neq 0$ that is done; what is missing is named there.

## Generality

The statements about spheres are about these groups only. The pattern (a quotient of a group of
prime order is that group or trivial) is `AddMonoidHom.bijective_of_surjective_of_isSimpleAddGroup`.
The test with the projective plane holds for every topological monoid.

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
theorem nonempty_spherePi_three_five_addEquiv_zmod_two_iff :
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

/-- **$\pi_6(S^4) \cong \pi_5(S^3)$.**

Proof: the quaternionic Hopf fibration gives
$\pi_6(S^4) \cong \pi_5(S^3) \times \pi_6(S^7)$ (`HopfSplitting.nonempty_splitting_four'`), and
$\pi_6(S^7) = 0$ (`Freudenthal.subsingleton_spherePi`). -/
theorem nonempty_spherePi_four_six_addEquiv :
    Nonempty (Additive (SpherePi 4 6) ≃+ Additive (SpherePi 3 5)) := by
  obtain ⟨e⟩ := nonempty_splitting_four' (i := 6) (j := 5) rfl
  have : Subsingleton (Additive (SpherePi 7 6)) :=
    subsingleton_spherePi (n := 7) (k := 6) (by omega) _
  have : Unique (Additive (SpherePi 7 6)) := uniqueOfSubsingleton 0
  exact ⟨e.trans AddEquiv.prodUnique⟩

/-- **$\pi_{n+2}(S^n) \cong \pi_5(S^3)$ for $n \geq 3$**, written with $n = m + 3$.

Proof: by induction on $m$. For $m = 0$ there is nothing to show, and $m = 1$ is
`nonempty_spherePi_four_six_addEquiv`. For $m \geq 2$ the suspension
$\pi_{m+4}(S^{m+2}) \to \pi_{m+5}(S^{m+3})$ is bijective by Freudenthal's theorem
(`Freudenthal.bijective_sphereSuspensionHom`), because $m + 4 < 2(m + 2) - 1$. -/
theorem nonempty_spherePi_add_two_addEquiv :
    ∀ m : ℕ, Nonempty (Additive (SpherePi (m + 3) (m + 5)) ≃+ Additive (SpherePi 3 5))
  | 0 => ⟨AddEquiv.refl _⟩
  | 1 => nonempty_spherePi_four_six_addEquiv
  | m + 2 => by
    obtain ⟨e⟩ := nonempty_spherePi_add_two_addEquiv (m + 1)
    exact ⟨(MulEquiv.ofBijective (sphereSuspensionHom (m + 4) (m + 5))
      (bijective_sphereSuspensionHom (by omega) (by omega))).toAdditive.symm.trans e⟩

/-- $\pi_i(S^n) \cong \pi_5(S^3)$ for $n \geq 3$ and $i = n + 2$:
`nonempty_spherePi_add_two_addEquiv` with the two indices free, in the form the statements of the
atlas have. -/
lemma nonempty_spherePi_add_two_addEquiv' {n i : ℕ} [NeZero i] (hn : 3 ≤ n) (hi : i = n + 2) :
    Nonempty (Additive (SpherePi n i) ≃+ Additive (SpherePi 3 5)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain rfl : i = m + 5 := by omega
  exact nonempty_spherePi_add_two_addEquiv m

/-- **$\pi^s_2 \cong \pi_5(S^3)$.**

Proof: $\pi_6(S^4) \to \pi^s_2$ is bijective, since $\pi_6(S^4)$ is in the stable range
(`Freudenthal.bijective_stableStemι`), and $\pi_6(S^4) \cong \pi_5(S^3)$
(`nonempty_spherePi_four_six_addEquiv`). -/
theorem nonempty_stableStem_two_addEquiv :
    Nonempty (StableStem 2 ≃+ Additive (SpherePi 3 5)) := by
  obtain ⟨e⟩ := nonempty_spherePi_four_six_addEquiv
  let φ : Additive (SpherePi 4 6) ≃+ StableStem (2 : ℕ) :=
    AddEquiv.ofBijective (stableStemι 2 2) (bijective_stableStemι le_rfl)
  exact ⟨φ.symm.trans e⟩

/-! ### The test with the projective plane, for a topological monoid -/

section Monoid

open CategoryTheory MonoidalCategory AlgebraicTopology LoopCup ProjectivePlane

/-- **The test with $\mathbb{CP}^2$.** Let $G$ be a topological monoid with $\pi_3(G) = 0$ at
every base point, whose homology $H_4(G; \mathbb{F}_2)$ is spanned by the Pontryagin products of
classes of degree two with spherical classes (`LoopCup.sphericalProducts`). Then every map
$\mathbb{CP}^1 \to G$ is zero on $H^2(-; \mathbb{F}_2)$.

Proof: every class of degree two on $G$ has square zero modulo two
(`LoopCup.singularCup_self_eq_zero_of_span_sphericalProducts`), and a class of square zero
restricts to zero along every map from $\mathbb{CP}^1$ when $\pi_3$ vanishes, because the map
extends over $\mathbb{CP}^2$ (`ProjectivePlane.map_eq_zero_of_singularCup_self_eq_zero`).

For the Moore loops on $S^3$ this is the argument of `FirstStem.not_subsingleton_pi_four`. For the
loops on a $2$-connected space $X$ with $H_5(X; \mathbb{F}_2) = 0$ the hypothesis on $H_4$ holds
(`SphericalProducts.span_sphericalProducts_mooreLoopSpace_eq_top`: the kernel of the homology
suspension consists of such products), and with it $\pi_4(X) \neq 0$ when
$H_3(X; \mathbb{F}_2) \neq 0$ (`FirstUnstable.not_subsingleton_homotopyGroup_four`). -/
theorem singularCohomologyMap_eq_zero_of_span_sphericalProducts {G : Type} [TopologicalSpace G]
    [Monoid G] [ContinuousMul G] (hπ : ∀ x : G, Subsingleton (HomotopyGroup (Fin 3) G x))
    (hspan : Submodule.span (ZMod 2) (sphericalProducts (ZMod 2) (G := G) 1) = ⊤)
    (x : Coh (ZMod 2) (TopCat.of G) 2) (f : C(ComplexProjectiveSpace 1, G)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 x = 0 :=
  map_eq_zero_of_singularCup_self_eq_zero (ZMod 2) hπ x
    (singularCup_self_eq_zero_of_span_sphericalProducts (ZMod 2) (by decide) hspan x) f

end Monoid

end AtlasOfSpheres.SecondStem
