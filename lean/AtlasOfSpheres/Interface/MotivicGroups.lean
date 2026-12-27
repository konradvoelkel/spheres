import AtlasOfSpheres.Interface.Motivic
import AtlasOfSpheres.Theory.Motivic.MotivicExceptional
import AtlasOfSpheres.Theory.Motivic.MotivicGroups
import AtlasOfSpheres.Theory.Motivic.MotivicSpin
import AtlasOfSpheres.Theory.Motivic.MotivicStableGroups
import AtlasOfSpheres.Theory.Motivic.MotivicSuspensionSet
import AtlasOfSpheres.Theory.KTheory.KTheorySheaf

/-!
# The notions of the atlases of the split groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. The motivic
spaces in which the statements of the atlases `motivic_sl`, `motivic_sp`, `motivic_spin` and
`motivic_exceptional` are written (SPEC §13.54, §13.56). Their homotopy sheaves are those of every
motivic space, `UnstablePiSet`, `UnstablePiGrp` and `UnstablePi` (`Interface/Motivic.lean`).

* `MotSL k n`, `MotSp k n`: the space of `SLₙ`, and of the symplectic group of matrices of size `n`.
* `MotSLStable k`, `MotSpStable k`: the spaces of the stable groups `SL = ⋃ SLₙ` and `Sp = ⋃ Sp₂ₙ`
  (`Theory/Motivic/MotivicStableGroups.lean`), with the maps `stabMotSL` and `stabMotSp` into them.
* `MotSpin k n`: the space of the split `Spinₙ` (`Theory/Motivic/MotivicSpin.lean`).
* `MotG2 k`: the space of the split `G₂`.
* `MotF4 k`, `MotE6 k`, `MotE7 k`, `MotE8 k`: the spaces of the other split simply connected
  exceptional groups (`Theory/Motivic/MotivicExceptional.lean`), and `MotExceptional k n` for the
  one of rank `n`, `G₂` included.
* `KQSheaf k n`: Quillen K-theory `𝐊^Q_n`, the stable values of `SLₙ`.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

/-- The pointed motivic space of `SLₙ` over `k`. -/
abbrev MotSL (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (slFunctor (Fin n))

/-- The pointed motivic space over `k` of the symplectic group of matrices of size `n`, for `n` even
(for `n` odd it is the one of size `n - 1`; the atlas has no such row). -/
abbrev MotSp (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (spFunctor (Fin (n / 2)))

/-- The pointed motivic space over `k` of the split group `Spinₙ`. -/
abbrev MotSpin (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (spinFunctor n)

/-- The pointed motivic space over `k` of the split group `G₂`, the automorphisms of the split
octonions. -/
abbrev MotG2 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) g2Functor

/-- The pointed motivic space over `k` of the split group `F₄`. -/
abbrev MotF4 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) f4Functor

/-- The pointed motivic space over `k` of the split simply connected group `E₆`. -/
abbrev MotE6 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) e6Functor

/-- The pointed motivic space over `k` of the split simply connected group `E₇`. -/
abbrev MotE7 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) e7Functor

/-- The pointed motivic space over `k` of the split group `E₈`. -/
abbrev MotE8 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) e8Functor

/-- The pointed motivic space over `k` of the split simply connected exceptional group of rank `n`,
for `n` one of `2, 4, 6, 7, 8`; for the other `n` a point without meaning. For statements in which
the rank is a variable. -/
abbrev MotExceptional (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (exceptionalFunctor n)

/-- The Nisnevich sheaf `𝐊^Q_n` of Quillen K-theory over `k`, for all integers `n`: `quillenKSheaf`
(`Theory/KTheory/KTheorySheaf.lean`) for `n ≥ 1`, `ℤ` for `n = 0` and `0` for `n < 0`. The last two
are definitions; on smooth schemes over a field they are the sheaves of `K₀` and of negative
K-theory, which is not formalized. -/
def KQSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  if n < 0 then ZeroSheaf k else if n = 0 then ZSheaf k
  else quillenKSheaf (Spec (.of k)) n.toNat

/-- The pointed motivic space over `k` of the stable group `SL`, the union of the `SLₙ`. -/
abbrev MotSLStable (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) slStableFunctor

/-- The pointed motivic space over `k` of the stable group `Sp`, the union of the `Sp₂ₙ`. -/
abbrev MotSpStable (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) spStableFunctor

/-- The map `π_{a,b}(X)(k) → π_{a,b}(Y)(k)` of a map of pointed motivic spaces, on the sections over
`Spec k` of the sheaves of sets, for every `a ≥ b`: `motivicPiSetMap`
(`Theory/Motivic/MotivicSuspensionSet.lean`). -/
def motivicMapSet (k : Type u) [CommRing k] {X Y : MotSpace k} (f : X ⟶ Y) (a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k X a b h).sections → (UnstablePiSet k Y a b h).sections :=
  (motivicPiSetMap f (a - b) b).hom.app (Opposite.op (smBase (Spec (.of k))))

/-- `π_{a,b}(SLₙ)(k) → π_{a,b}(SL)(k)`, induced by the inclusion, for every `a ≥ b`: a function on
the sections of the sheaves of sets. The map of the atlas map `stab_msl`. -/
def stabMotSL (k : Type u) [CommRing k] (n a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k (MotSL k n) a b h).sections →
      (UnstablePiSet k (MotSLStable k) a b h).sections :=
  motivicMapSet k (slToStable _ n) a b h

/-- `π_{a,b}(Sp_n)(k) → π_{a,b}(Sp)(k)`, induced by the inclusion, for matrices of even size `n` and
every `a ≥ b`: a function on the sections of the sheaves of sets. The map of the atlas map
`stab_msp`. -/
def stabMotSp (k : Type u) [CommRing k] (n a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k (MotSp k n) a b h).sections →
      (UnstablePiSet k (MotSpStable k) a b h).sections :=
  motivicMapSet k (spToStable _ (n / 2)) a b h

end AtlasOfSpheres
