import AtlasOfSpheres.Theory.Morel.MorelSheafSmKTheory
import AtlasOfSpheres.Theory.Morel.MorelTransversalModel
import AtlasOfSpheres.Theory.MilnorWitt.WittSheaves

/-!
# Milnor–Witt and Milnor K-theory on all morphisms of smooth schemes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's unramified sheaves `K^{MW}_n` and `K^M_n` on the smooth `k`-schemes with **all** morphisms,
over every perfect field `k` (*`𝔸¹`-algebraic topology over a field*, manuscript: Theorem 1.46 with
Lemma 1.12; §2.2): `KMWSm k n` and `KMSm k n`. They are `KMWSm'` and `KMSm'`
(`MorelSheafSmKTheory.lean`) with the axiom (B5), proved in `MorelTransversalModel.lean`. On the
flat morphisms they are `KMW k n` and `KM k n` (`restrictFlatKMWSmIso`, `restrictFlatKMSmIso`).

`GWSm k` and `WittSheafSm k` are `KMWSm k 0` and `KMWSm k (-1)`, the sheaves `GW` and `WittSheaf`
of `WittSheaves.lean` extended to all morphisms.
-/

universe u

namespace AtlasOfSpheres

variable (k : Type u) [Field k] [PerfectField k] (n : ℤ)

/-- **`K^{MW}_n` on the smooth `k`-schemes with all morphisms**, `k` perfect. -/
noncomputable def KMWSm : AbSheaf k :=
  KMWSm' k n (milnorWittResidueTheory_B5 k)

/-- On the flat morphisms `KMWSm` is `KMW`. -/
noncomputable def restrictFlatKMWSmIso :
    (AbSheaf.restrictFlat k).obj (KMWSm k n) ≅ KMW k n :=
  restrictFlatKMWSm'Iso k n _

/-- **`K^M_n` on the smooth `k`-schemes with all morphisms**, `k` perfect. -/
noncomputable def KMSm : AbSheaf k :=
  KMSm' k n (milnorResidueTheory_B5 k)

/-- On the flat morphisms `KMSm` is `KM`. -/
noncomputable def restrictFlatKMSmIso : (AbSheaf.restrictFlat k).obj (KMSm k n) ≅ KM k n :=
  restrictFlatKMSm'Iso k n _

/-! ### The Grothendieck–Witt sheaf and the Witt sheaf -/

/-- **`𝐆𝐖` on the smooth `k`-schemes with all morphisms**, `k` perfect: `K^{MW}_0`, as `GW` is on
the flat morphisms. -/
noncomputable def GWSm : AbSheaf k :=
  KMWSm k 0

/-- On the flat morphisms `GWSm` is `GW`. -/
noncomputable def restrictFlatGWSmIso : (AbSheaf.restrictFlat k).obj (GWSm k) ≅ GW k :=
  restrictFlatKMWSmIso k 0

/-- **`𝐖` on the smooth `k`-schemes with all morphisms**, `k` perfect: `K^{MW}_{-1}`, as
`WittSheaf` is on the flat morphisms. -/
noncomputable def WittSheafSm : AbSheaf k :=
  KMWSm k (-1)

/-- On the flat morphisms `WittSheafSm` is `WittSheaf`. -/
noncomputable def restrictFlatWittSheafSmIso :
    (AbSheaf.restrictFlat k).obj (WittSheafSm k) ≅ WittSheaf k :=
  restrictFlatKMWSmIso k (-1)

end AtlasOfSpheres
