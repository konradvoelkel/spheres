import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittSheaf
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittForms

/-!
# `GW` and `WittSheaf`: the unramified Grothendieck–Witt and Witt sheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas's sheaves `𝐆𝐖` and `𝐖` over a field `k`, on the smooth `k`-schemes with the flat
morphisms: `GW k := KMW k 0` and `WittSheaf k := KMW k (-1)`, the unramified sheaves of
Milnor–Witt K-theory in degrees `0` and `-1`. This is how Morel has them (*`𝔸¹`-algebraic topology
over a field*, §2.1, Lemma 2.10: `K^{MW}_0(F) = GW(F)` and `K^{MW}_n(F) = W(F)` for `n < 0`), and
how the atlas's vocabulary reads `𝐊^{MW}_0` and `𝐊^{MW}_n`, `n < 0`.

For a field in which `2` is invertible the sections over `Spec k` are TauCeti's rings of quadratic
forms: `GW.sectionsEquiv k : (GW k).sections ≃+ WittGrothendieckRing k` and
`WittSheaf.sectionsEquiv k : (WittSheaf k).sections ≃+ WittRing k` (`MilnorWittForms.lean`).

What the names contain beyond what is proved: in characteristic 2, that `K^{MW}_0(k)` and
`K^{MW}_{-1}(k)` are the Grothendieck–Witt and Witt rings of symmetric bilinear forms (Morel's
Lemma 2.10; neither library has these rings); in every characteristic, that the classes
unramified at a valuation are those with zero second residue in the Witt ring of the residue
field (the second residue is not in TauCeti). The sheaves on the smooth schemes with all morphisms,
over a perfect field, are `GWSm` and `WittSheafSm` of `SmKTheory.lean`.
-/

universe u

open TauCeti

noncomputable section

namespace AtlasOfSpheres

variable (k : Type u) [Field k]

/-- **The Grothendieck–Witt sheaf** `𝐆𝐖` of a field `k`, on the smooth `k`-schemes with the flat
morphisms: unramified Milnor–Witt K-theory in degree `0`. A real definition. -/
def GW : FlatAbSheaf k :=
  KMW k 0

/-- **The Witt sheaf** `𝐖` of a field `k`, on the smooth `k`-schemes with the flat morphisms:
unramified Milnor–Witt K-theory in degree `-1`. A real definition. -/
def WittSheaf : FlatAbSheaf k :=
  KMW k (-1)

/-- **The sections of `GW` over `Spec k` are the Grothendieck–Witt ring** of `k`, if `2` is
invertible in `k`. -/
def GW.sectionsEquiv [Invertible (2 : k)] : (GW k).sections ≃+ WittGrothendieckRing k :=
  (KMW.sectionsEquiv k 0).trans (MilnorWittK.gwEquivDegreeZero k).symm

/-- **The sections of `WittSheaf` over `Spec k` are the Witt ring** of `k`, if `2` is invertible
in `k`. -/
def WittSheaf.sectionsEquiv [Invertible (2 : k)] : (WittSheaf k).sections ≃+ WittRing k :=
  (KMW.sectionsEquiv k (-1)).trans (MilnorWittK.wittEquivDegreeNeg k (-1) (by norm_num)).symm

end AtlasOfSpheres

end
