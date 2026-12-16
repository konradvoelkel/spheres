import AtlasOfSpheres.UnramifiedSheaf
import AtlasOfSpheres.MilnorWittResidue

/-!
# `KMW`: unramified Milnor–Witt K-theory, on the smooth schemes with flat morphisms

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas's sheaf `𝐊^{MW}_n` (Konrad, 2026-12-11: the pattern of `KM`): `KMW k n` is Morel's
unramified sheaf of Milnor–Witt K-theory on the smooth `k`-schemes with the flat morphisms, for
every integer `n`: the sheaf of `UnramifiedSheaf.lean` for the theory `milnorWittTheory n`, the
groups `K^{MW}_n(F)` of `MilnorWitt.lean` with the classes of residue zero of
`MilnorWittResidue.lean`. Its sections over `Spec k` are `K^{MW}_n(k)` (`KMW.sectionsEquiv`), and
these are what the atlas's values over a field denote.

The sheaf on the smooth schemes with all morphisms (Morel's Theorem 1.11 and his §2.2) is
`KMWSm k n` of `SmKTheory.lean`, for a perfect field `k`. The atlas's statements about sheaves on all
morphisms use it. On the flat morphisms it is `KMW k n` (`restrictFlatKMWSmIso`).

What the definition does not show by itself, and what is not proved here: that `K^{MW}_n(k)` for
`n ≤ 0` is the Grothendieck–Witt group for `n = 0` and the Witt group for `n < 0` (Morel's
Lemma 2.10), and that `K^{MW}_n / η = K^M_n` (his Remark 2.2).
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Milnor–Witt K-theory as a theory of unramified classes -/

/-- A bijective ring homomorphism induces an injection on Milnor–Witt K-theory. -/
theorem MilnorWittK.map_injective_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) : Function.Injective (MilnorWittK.map φ) := by
  let e := RingEquiv.ofBijective φ hφ
  refine Function.LeftInverse.injective (g := MilnorWittK.map e.symm.toRingHom) fun x ↦ ?_
  rw [MilnorWittK.map_map, show e.symm.toRingHom.comp φ = RingHom.id R from
    e.symm_toRingHom_comp_toRingHom, MilnorWittK.map_id]
  rfl

/-- **Milnor–Witt K-theory in degree `n` as a theory of unramified classes**: the groups
`K^{MW}_n(F)` with the classes of residue zero. -/
def milnorWittTheory (n : ℤ) : UnramifiedTheory.{u} where
  obj F := AddCommGrpCat.of (MilnorWittK.degree F n)
  map φ := MilnorWittK.degreeMap φ n
  map_id _ := MilnorWittK.degreeMap_id n
  map_comp g f := MilnorWittK.degreeMap_comp g f n
  unramified v := milnorWittUnramified v n
  map_mem_of_ord_eq_zero φ v h x := degreeMap_mem_milnorWittUnramified v φ h x
  map_mem := by
    intro F E _ _ _ v w _ t ht α hα
    exact degreeMap_algebraMap_mem_milnorWittUnramified v w t ht hα
  descent := by
    intro F E _ _ _ v w _ t ht hw hbij α hα
    exact mem_milnorWittUnramified_of_degreeMap_algebraMap_mem v w t ht hw
      (MilnorWittK.map_injective_of_bijective _ hbij) hα

variable (k : Type u) [Field k]

/-- **Unramified Milnor–Witt K-theory** `𝐊^{MW}_n` of a field `k`, for every integer `n`: Morel's
unramified sheaf on the smooth `k`-schemes with the flat morphisms. A real definition. -/
def KMW (n : ℤ) : FlatAbSheaf k :=
  (milnorWittTheory n).sheaf k

/-- **The sections of `KMW` over `Spec k` are the Milnor–Witt K-group** `K^{MW}_n(k)`. -/
def KMW.sectionsEquiv (n : ℤ) : (KMW k n).sections ≃+ MilnorWittK.degree k n :=
  show ((milnorWittTheory n).sheaf k).sections ≃+ (milnorWittTheory n).obj k from
    (milnorWittTheory n).sectionsEquiv k

end AtlasOfSpheres
