import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.ZMod.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.Bernoulli
import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.EquivariantStable
import AtlasOfSpheres.EquivariantFixedPoints
import AtlasOfSpheres.EquivariantRange
import AtlasOfSpheres.Freudenthal
import AtlasOfSpheres.GmSheaf
import AtlasOfSpheres.MotivicSpace
import AtlasOfSpheres.MotivicHomotopy
import AtlasOfSpheres.MotivicHomotopySet
import AtlasOfSpheres.MotivicStable
import AtlasOfSpheres.MotivicStabilization
import AtlasOfSpheres.MilnorKM
import AtlasOfSpheres.MilnorWittSheaf
import AtlasOfSpheres.GWtilde
import AtlasOfSpheres.WittSheaves
import AtlasOfSpheres.SmKTheory
import AtlasOfSpheres.GrothendieckWittHigher
import AtlasOfSpheres.AsokFaselSheaves
import AtlasOfSpheres.BousfieldKan
import AtlasOfSpheres.RealizationMaps
import AtlasOfSpheres.StableRealization
import AtlasOfSpheres.StableC2Realization
import AtlasOfSpheres.EtaMotivic
import AtlasOfSpheres.HermitianKSpectrum

/-!
# The notions of the Atlas of Spheres

The notions in which the statements of `data/atlas.yaml` are written (SPEC §5). All of them are real
definitions on mathlib and TauCeti, in the files their docs name; since 2026-12-16 none is a
placeholder.

A placeholder would be an `axiom` here whose doc starts with "Placeholder" and which only gives a
statement a type. The tools still know the notion: a statement that depends on one is at best
"proved modulo placeholders", and `scripts/sync_lean_stubs.py --status-from-lean` never reports it
as proved.

The classical atlases need no placeholder. Their groups are real definitions, in
`AtlasOfSpheres/TauCeti.lean`: mathlib's homotopy groups of the unit sphere (`SpherePi`), TauCeti's
stable stems (`StableStem`, a colimit along TauCeti's suspension homomorphisms) and the
stabilization between them (`stabClassical`), so their statements can be proved outright, and
those that TauCeti already proves are (SPEC §5.4). The groups that values denote (SPEC §15.5) are
real definitions too: `ℤ`, `ZMod n`, products, `Unit`, `ModN` (`A ⊗ ℤ/n` as `A/nA`),
`IsExtension`, and for the étale atlas the `ℓ`-adic integers `ℤ_[ℓ]` and
`TensorProduct ℤ A ℤ_[ℓ]` (the completion `A^∧_ℓ` of a finitely generated `A`). A classical value
completed at `p` is a statement about `TensorProduct ℤ G ℤ_[p]`, a rationalized one about
`TensorProduct ℤ G ℚ` (the groups of spheres are finitely generated, so `G ⊗ ℤ_[p]` is the
`p`-completion).

Some of these notions have counterparts in Google DeepMind's PaperLib (`formal-papers`, commit
`91adefe`, on Lean and mathlib `v4.36.0`, this project's pin until 2026-12-07), recorded as the
`efforts` `paperlib_*` in `data/atlas.yaml` and compared in
`research/archive/lean-paperlib-comparison.md`. The atlas does not depend on PaperLib (Konrad,
2026-12-06): it cites it, and may mirror a definition here once that definition has been read for
fidelity, because PaperLib is machine-generated. -/

namespace AtlasOfSpheres

universe u

/-- `(r)` is a prime ideal of `ℤ` when `r` is a prime number. -/
instance intSpanPrime (r : ℕ) [Fact r.Prime] : (Ideal.span {(r : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : r.Prime).ne_zero)).2
    (Nat.prime_iff_prime_int.mp Fact.out)

/-! The primes at which classical values are completed (`localization: {kind: completion, at: p}`):
their statements tensor the cell with `ℤ_[p]`, which needs `Fact p.Prime`. mathlib has the instances
for 2 and 3; `scripts/atlas/lean_terms.py` (`FACT_PRIMES`) lists the primes with an instance. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The integers localized at the prime `r`, `ℤ_(r)`: the ring of the base `Spec_Z_p`. A real
definition. -/
abbrev IntLocalization (r : ℕ) [Fact r.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(r : ℤ)})

/-! Pointed motivic spaces over `Spec k` (`MotSpace k`, for a commutative ring `k`: a field for most
bases, `ℤ` for `Spec_Z`, `IntLocalization r` for `Spec_Z_p`) and the motivic spheres
`MotSphere k p q = S^{p-q}_s ∧ 𝔾ₘ^{∧q}` are real definitions since 2026-12-10, in
`AtlasOfSpheres/MotivicSpace.lean`: pointed simplicial presheaves on smooth `k`-schemes of finite
type (an essentially small site, `SmFtSite.lean`), the spheres pulled back from `Spec ℤ`. -/

/-! Nisnevich sheaves of abelian groups on smooth `k`-schemes (`AbSheaf k`), their isomorphisms,
sections over `Spec k`, direct sums, `F ⊗ ℤ/n`, constant sheaves, short exact sequences, and the
sheaves `ℤ`, `𝔾ₘ` and `0` are real definitions since 2026-12-10, in
`AtlasOfSpheres/SmoothNisnevich.lean`: sheaves on mathlib's category of smooth `k`-schemes with
TauCeti's Nisnevich topology, an abelian category by sheafification through the affine smooth
`k`-schemes. -/

/-! The homotopy sheaf `π_{a,b}(X)` (Morel: the Nisnevich sheaf of `[S^{a,b} ∧ U₊, X]`) is a sheaf
of pointed sets for `a = b`, of groups for `a ≥ b + 1` and of abelian groups for `a ≥ b + 2`, so it
has three names, one per level; the degree condition is an argument that `omega` proves from the
statement's hypotheses, and a statement at the wrong level does not elaborate. The set level forgets
the base point.

The group level and the abelian level are real definitions since 2026-12-10
(`AtlasOfSpheres/MotivicHomotopy.lean`): the simplicial homotopy groups of the values of the
fibrant replacement, `𝔾ₘ`-loops as kernels of the restriction along the unit section, sheafified.
That file says what this rests on and what is not formalized (the model structure of the
literature). The abelian level is the sheaf of the abelianizations; that the groups are commutative
already is proved in `AtlasOfSpheres/EtaMotivic.lean` (`isCommPresheaf_motivicPiPresheaf`). The set
level is a real definition since 2026-12-11 (`AtlasOfSpheres/MotivicHomotopySet.lean`): for `π₀`
the kernel formula is wrong, so it takes the derived `𝔾ₘ`-loops of the space (homotopy fibres) and
then the homotopy classes. For `a ≥ b + 1` it is the underlying sheaf of sets of the group level
(`unstablePiGrp_toSet_iso`, proved); the comparison with the abelian level is not formalized. -/

/-- The homotopy sheaf `π_{a,b}(X)` for `a ≥ b`, as a sheaf of sets: `motivicPiSet`, the sheaf of
`V ↦ π_{a-b}((Ω_{𝔾ₘ}^b R X)(V))`; for `a = b` the connected components of the `b`-fold derived
`𝔾ₘ`-loops of the fibrant replacement. A real definition. -/
noncomputable def UnstablePiSet (k : Type u) [CommRing k] (X : MotSpace k) (a b : ℕ)
    (_h : b ≤ a := by omega) : SetSheaf k :=
  motivicPiSet X (a - b) b

/-- The homotopy sheaf `π_{a,b}(X)` for `a ≥ b + 1`, a sheaf of groups: `motivicPiGrp`, with
simplicial degree `a - b` and weight `b`. A real definition. -/
noncomputable def UnstablePiGrp (k : Type u) [CommRing k] (X : MotSpace k) (a b : ℕ)
    (_h : b + 1 ≤ a := by omega) : GrpSheaf k :=
  motivicPiGrp X (a - b - 1) b

/-- The underlying sheaf of sets of a sheaf of groups. -/
noncomputable def GrpSheaf.toSet {k : Type u} [CommRing k] (F : GrpSheaf k) : SetSheaf k :=
  grpSheafToSet F

/-- **The set level is the underlying sheaf of sets of the group level**, for `a ≥ b + 1`
(`motivicPiGrpToSetIso`). -/
theorem unstablePiGrp_toSet_iso (k : Type u) [CommRing k] (X : MotSpace k) (a b : ℕ)
    (h : b + 1 ≤ a) : SetSheaf.Iso (UnstablePiGrp k X a b).toSet (UnstablePiSet k X a b) :=
  ⟨motivicPiGrpToSetIso X (a - b - 1) b ≪≫
    CategoryTheory.eqToIso
      (congrArg (fun n ↦ motivicPiSet X n b) (by omega : a - b - 1 + 1 = a - b))⟩

/-- The homotopy sheaf `π_{a,b}(X)` for `a ≥ b + 2`, a sheaf of abelian groups: `motivicPiAb`, the
sheaf of the abelianizations of the groups of `UnstablePiGrp` (commutative already on the
presheaves, `isCommPresheaf_motivicPiPresheaf`). A real definition. -/
noncomputable def UnstablePi (k : Type u) [CommRing k] (X : MotSpace k) (a b : ℕ)
    (_h : b + 2 ≤ a := by omega) : AbSheaf k :=
  motivicPiAb X (a - b - 1) b

/-! Unramified Milnor–Witt and Milnor K-theory are real definitions. Over a field, `KMW k n` and
`KM k n` (`AtlasOfSpheres/MilnorWittSheaf.lean`, `MilnorKM.lean`) are Morel's unramified sheaves on
the smooth `k`-schemes with the flat morphisms, with sections `K^{MW}_n(k)` and `K^M_n(k)` over
`Spec k`. Over a perfect field, `KMWSm k n` and `KMSm k n` (`AtlasOfSpheres/SmKTheory.lean`) are
their extensions to all morphisms of smooth schemes. -/

/-! The Grothendieck–Witt sheaf `𝐆𝐖` and the Witt sheaf `𝐖` over a field are real definitions since
2026-12-11 (`AtlasOfSpheres/WittSheaves.lean`): `GW k` and `WittSheaf k`, unramified Milnor–Witt
K-theory in degrees `0` and `-1` on the smooth `k`-schemes with the flat morphisms. With `2`
invertible their sections over `Spec k` are TauCeti's `WittGrothendieckRing k` and `WittRing k`
(`GW.sectionsEquiv`, `WittSheaf.sectionsEquiv`). The atlas's values over a field use them. Their
extensions to all morphisms over a perfect field are `GWSm k` and `WittSheafSm k`
(`AtlasOfSpheres/SmKTheory.lean`). Morel's construction needs a field; over another base the atlas
uses `GWSmOverRing` and `WittSheafSmOverRing`. -/

/-- The Grothendieck–Witt sheaf `𝐆𝐖` on the smooth schemes over a ring `k` in which `2` is
invertible, with all morphisms: the Nisnevich sheaf associated to the Grothendieck–Witt groups
`GW^{[0]}_0(X)` of symmetric bounded complexes of vector bundles (`gw0ShiftedSheaf`,
`AtlasOfSpheres/GrothendieckWittSheaf.lean`). Over a perfect field of characteristic not `2` it
should be `GWSm k`; that is the Prop `GW00EqGWSm`, not proved. If `2` is not invertible, this is not
the sheaf of the literature. A real definition since 2026-12-15. -/
noncomputable def GWSmOverRing (k : Type u) [CommRing k] : AbSheaf k :=
  gw0ShiftedSheaf (AlgebraicGeometry.Spec (CommRingCat.of k)) 0

/-- The Witt sheaf `𝐖` on the smooth schemes over a ring `k` in which `2` is invertible, with all
morphisms: the Nisnevich sheaf associated to the Witt groups `W^{[0]}(X)` of symmetric bounded
complexes of vector bundles (`wShiftedSheaf`). If `2` is not invertible, this is not the sheaf of
the literature. A real definition since 2026-12-15. -/
noncomputable def WittSheafSmOverRing (k : Type u) [CommRing k] : AbSheaf k :=
  wShiftedSheaf (AlgebraicGeometry.Spec (CommRingCat.of k)) 0

/-- The motivic sphere spectrum's homotopy sheaf `π_{s,w}(𝟙)` over `Spec k`, for all integers
`s`, `w`: the colimit of the sheaves `π_{s+2n,w+n}(S^{2n,n})` along the `ℙ¹`-suspension
(`motivicStablePi`, `AtlasOfSpheres/MotivicStable.lean`, which says what this rests on and what is
not formalized). It is the homotopy sheaf `π_{s,w}` of the sphere spectrum `MotSpectrumOn.sphere`,
by definition (`motivicStablePi_eq_stablePi_sphere`, `AtlasOfSpheres/MotivicSpectrum.lean`), and of
the sphere in `SH(S)`, defined there as the localization of the spectra at the
`π_{*,*}`-isomorphisms (`MotSpectrumOn.SH.stablePi_sphere`). The maps of the sequence are the map of
`π_{a,b}` that `R E ⟶ Ω^{2,1} R E'` induces, followed by the isomorphism
`π_{a,b}(Ω^{2,1} Z) ≅ π_{a+2,b+1}(Z)` (`MotSpaceFtOn.motivicSuspension_eq_comp_loopsP1PiIso`). A
real definition since 2026-12-10. -/
noncomputable def StablePi (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k :=
  motivicStablePi (AlgebraicGeometry.Spec (CommRingCat.of k)) s w

/-- **The stabilization** `π_{a,b}(S^{p,q})(k) → π_{a-p,b-q}(𝟙)(k)` on the sections over `Spec k`,
the atlas map `stab_motivic`, for `a ≥ b + 2` (the abelian level) and `q ≤ p`:
`motivicStabilization` (`AtlasOfSpheres/MotivicStabilization.lean`) suspends by `S¹` and by `𝔾ₘ` to
a sphere `S^{2M,M}` and includes its term into the colimit `StablePi`. A real definition since
2026-12-11; that file says what is not formalized (independence of the term and of the order of the
suspensions). -/
noncomputable def motivicStab (k : Type u) [CommRing k] (p q a b : ℕ) (s w : ℤ) (_hq : q ≤ p)
    (_hb : b + 2 ≤ a) (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) :
    (UnstablePi k (MotSphere k p q) a b).sections →+ (StablePi k s w).sections :=
  motivicStabilizationSections (AlgebraicGeometry.Spec (CommRingCat.of k)) (p - q) q (a - b - 1) b
    s w (by omega) hw

/-- `π_m(𝟙_k[η⁻¹])`, the `m`-th homotopy sheaf of the η-periodic motivic sphere, for every integer
`m`: with `η` inverted, `π_{s,w}` depends only on the Milnor–Witt stem `m = s - w` (SPEC §13.16).
`etaPeriodicPi` (`AtlasOfSpheres/EtaMotivic.lean`): the colimit of sheaves `π_{a,b}(S^{2M,M})` with
`a - b - M = m` along the `ℙ¹`-suspension followed by `η`, where `η` is
`x ↦ μ^* x - p₁^* x - p₂^* x` on the `𝔾ₘ`-loops (`μ` the multiplication, `p₁`, `p₂` the projections
of `𝔾ₘ × 𝔾ₘ`). Proved: `η` is a homomorphism, is natural and commutes with the suspension. Not
formalized: that this is the multiplication by the Hopf map, and that the colimit is the homotopy
sheaf of the spectrum `𝟙[η⁻¹]` of `SH(k)`; that file has the list. A real definition since
2026-12-15. -/
noncomputable def EtaPeriodicPi (k : Type u) [CommRing k] (m : ℤ) : AbSheaf k :=
  etaPeriodicPi (AlgebraicGeometry.Spec (CommRingCat.of k)) m

/-- The sheafified Karoubi–Grothendieck–Witt groups `𝐆𝐖^j_n`, for all integers `j`, `n`: `gwSheaf`
(`AtlasOfSpheres/GrothendieckWittHigher.lean`), after Schlichting (arXiv:1209.0848v3). For `n ≥ 2`
the homotopy groups of the Grothendieck–Witt space, for `n = 1` the group `π_2` of the next space of
his spectrum, for `n < 0` by definition the Witt groups `W^{[j-n]}`; that file says which
comparisons are not formalized. A real definition since 2026-12-15. -/
noncomputable def GWSheaf (k : Type u) [CommRing k] (j n : ℤ) : AbSheaf k :=
  gwSheaf (AlgebraicGeometry.Spec (CommRingCat.of k)) j n

/-- Symplectic K-theory `𝐊^{Sp}_n`, defined as `𝐆𝐖^2_n`. For `n ≥ 0` and `2` invertible this is the
Nisnevich sheaf of symplectic K-theory (arXiv:2507.21029v1, Proposition 2.1, which cites
Schlichting's Corollary A.2); that comparison is not formalized. A real definition since
2026-12-15. -/
noncomputable def KSpSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  GWSheaf k 2 n

/-- Asok–Fasel's sheaf `𝐓'_n` for even `n ≥ 4`: the cokernel of
`π_{n-1}(Sp_n) ⟶ π_{n-1}(Sp_n/Sp_{n-2})` (arXiv:1204.0770, §3, before Lemma 3.1), `asokFaselTprime`
(`AtlasOfSpheres/AsokFaselSheaves.lean`). For other `n` the value has no meaning. A real definition
since 2026-12-15. -/
noncomputable def TprimeSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  asokFaselTprime (AlgebraicGeometry.Spec (CommRingCat.of k)) ((n - 2) / 2).toNat

/-- The index: `𝐓'_4` is the cokernel of `π_3(Sp_4) ⟶ π_3(Sp_4/Sp_2)`. -/
theorem TprimeSheaf_four (k : Type u) [CommRing k] :
    TprimeSheaf k 4 = asokFaselTprime (AlgebraicGeometry.Spec (CommRingCat.of k)) 1 := rfl

/-- Asok–Fasel's sheaf `𝐅_n` for odd `n ≥ 3`: the cokernel of
`π_{n-1}(SL_n/Sp_{n-1}) ⟶ π_{n-1}(SL_n/SL_{n-1})` (arXiv:1209.5631v4, proof of Theorem 4.3.1),
`asokFaselF` (`AtlasOfSpheres/AsokFaselSheaves.lean`). For other `n` the value has no meaning. A
real definition since 2026-12-15. -/
noncomputable def FSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  asokFaselF (AlgebraicGeometry.Spec (CommRingCat.of k)) ((n - 1) / 2).toNat

/-- The index: `𝐅_5` is the cokernel of `π_4(SL_5/Sp_4) ⟶ π_4(SL_5/SL_4)`. -/
theorem FSheaf_five (k : Type u) [CommRing k] :
    FSheaf k 5 = asokFaselF (AlgebraicGeometry.Spec (CommRingCat.of k)) 2 := rfl

/-- The homotopy sheaves `π_{s,w} f₀𝐊𝐐` of the effective cover of hermitian K-theory: `stablePi s w`
of `MotSpectrumOn.effectiveCover` (`AtlasOfSpheres/EffectiveCover.lean`) of the spectrum `KQ`
(`AtlasOfSpheres/HermitianKSpectrum.lean`) over `Spec k`. The headers of the two files say what is
not formalized about the comparison with the literature. A real definition since 2026-12-16. -/
noncomputable def PiF0KQ (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k :=
  ((MotSpectrumOn.effectiveCover (AlgebraicGeometry.Spec (CommRingCat.of k))).obj
    (KQ (AlgebraicGeometry.Spec (CommRingCat.of k)))).stablePi s w

/-- `-1` is a sum of four squares in `k` (the level of `k` is at most 4), and `k` has finite
cohomological dimension: TauCeti's `cohomologicalDimension` of the absolute Galois group of `k`,
the supremum over all primes `p` of the `p`-cohomological dimension, is not infinite.

The hypotheses of Ormsby–Röndigs, arXiv 1906.11670v2, Main Theorem and Corollary 4.9, besides the
characteristic, which the atlas's statements take separately. The level is their footnote 2 (p. 2).
The paper writes `cd k` and does not define it; reading it as the dimension over all primes of the
absolute Galois group is ours. `AtlasOfSpheres/FieldHypotheses.lean` says for which fields this
holds. A real definition. -/
def FiniteCdLevelFour (k : Type u) [Field k] : Prop :=
  (∃ a b c d : k, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) ∧
    TauCeti.cohomologicalDimension.{0} (Field.absoluteGaloisGroup k) ≠ ⊤

/-- `k` contains a quadratically closed subfield: a subfield in which every element is a square.

The hypothesis of Asok–Wickelgren–Williams, arXiv 1507.05152v2, Theorem 5.2.5 and Corollary 5.2.7.
The paper does not define "quadratically closed"; this is the usual definition, and fixing it is
ours. The property that the proof of their Proposition 5.2.3 uses is `W(K) = ℤ/2`. The paper
assumes characteristic 0 separately, as do the atlas's statements (`[CharZero k]`).
`AtlasOfSpheres/FieldHypotheses.lean` says for which fields it holds. A real definition. -/
def ContainsQuadClosedSubfield (k : Type u) [Field k] : Prop :=
  ∃ K : Subfield k, ∀ x : K, IsSquare x

/-! `GWtilde k`, the group that the statements about `[ℙ¹, ℙ¹]_{𝔸¹,*}` name, is a real definition
since 2026-12-14 (`AtlasOfSpheres/GWtilde.lean`): the fibre product `GW(k) ×_{kˣ/kˣ²} kˣ` over
the discriminant, for a field `k`. -/

/-! ## Classical, `C₂`-equivariant and étale -/

/-! `Sphere`, `SpherePi`, `StableStem` and the stabilization `stabClassical` are real definitions,
in `AtlasOfSpheres/TauCeti.lean` (mathlib and TauCeti). -/

/-! The unstable groups `C2Pi p q a b = π^{C₂}_{a,b}(S^{p,q})` and the fixed-point map
`c2FixedPoints` are real definitions, in `AtlasOfSpheres/Equivariant.lean` (mathlib and TauCeti); so
is the stable stem `C2StablePi s w = π^{C₂}_{s,w}`, the colimit under the `ρ`-suspension, in
`AtlasOfSpheres/EquivariantStable.lean`, and its fixed-point map `c2StableFixedPoints` to the
classical stable stems, in `AtlasOfSpheres/EquivariantFixedPoints.lean`. -/

/-- The homotopy group `πᵢ((Sⁿ)^∧_ℓ)` of the étale atlas, written additively: of the completion of
Bousfield and Kan (LNM 304, Ch. I, 4.2, p. 21) of the classical sphere `Sⁿ` for the ring `ℤ/ℓ`,
`CompletedSpherePi` (`AtlasOfSpheres/BousfieldKan.lean`). A group for `i ≥ 1`, commutative for
`i ≥ 2`. A real definition since 2026-12-15. That it is the homotopy group of the étale homotopy
type of a sphere over a separably closed field is not formalized. -/
abbrev EtalePi (ℓ n i : ℕ) : Type := Additive (CompletedSpherePi ℓ n i)

/-- The map of the atlas map `completion`, `πᵢ(Sⁿ) ⟶ πᵢ((Sⁿ)^∧_ℓ)`, induced by the natural map of
`Sⁿ` to its completion (`completionHom`, `AtlasOfSpheres/BousfieldKan.lean`). A real definition
since 2026-12-15. -/
noncomputable def etaleCompletion (ℓ n i : ℕ) [NeZero i] :
    Additive (SpherePi n i) →+ EtalePi ℓ n i :=
  (completionHom ℓ n i).toAdditive

/-- **Complex realization** `π_{a,b}(S^{p,q})(ℂ) → πₐ(Sᵖ)`, the atlas map `complex_unstable`, for
`a ≥ b + 2` (the abelian level) and `q ≤ p`: `complexUnstable`
(`AtlasOfSpheres/RealizationMaps.lean`), the map induced on complex points. A real definition since
2026-12-15; that file says what is not formalized. -/
noncomputable def motivicComplex (p q a b : ℕ) (hq : q ≤ p) (hb : b + 2 ≤ a) [NeZero a] :
    (UnstablePi ℂ (MotSphere ℂ p q) a b).sections →+ Additive (SpherePi p a) :=
  complexUnstable p q a b hq hb

/-- **Real realization** `π_{a,b}(S^{p,q})(ℝ) → πᵢ(Sᵐ)` for `m = p - q` and `i = a - b`, the atlas
map `real_unstable`, for `a ≥ b + 2` (the abelian level): `realUnstable`
(`AtlasOfSpheres/RealizationMaps.lean`), the map induced on complex points with complex conjugation,
restricted to the fixed points, which are the real points. A real definition since 2026-12-15. -/
noncomputable def motivicReal (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i) (hb : b + 2 ≤ a)
    [NeZero i] : (UnstablePi ℝ (MotSphere ℝ p q) a b).sections →+ Additive (SpherePi m i) :=
  realUnstable p q a b m i hm hi hb

/-- `motivicReal` on the sheaves of groups, for `a ≥ b + 1` and `p ≥ q + 1`. -/
noncomputable def motivicRealGrp (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i)
    (hb : b + 1 ≤ a) (hq : q + 1 ≤ p) [NeZero i] :
    (UnstablePiGrp ℝ (MotSphere ℝ p q) a b).sections →+ Additive (SpherePi m i) :=
  realUnstableGrp p q a b m i hm hi hb hq

/-- **Stable complex realization** `π_{s,w}(𝟙)(ℂ) → π_s`, the atlas map `complex_stable`:
`complexStable` (`AtlasOfSpheres/StableRealization.lean`), on each term of the colimit the map
induced on complex points, which commutes with the suspensions. A real definition since 2026-12-15;
that file says what is not formalized. -/
noncomputable def motivicComplexStable (s w : ℤ) : (StablePi ℂ s w).sections →+ StableStem s :=
  complexStable s w

/-- **Stable `C₂`-equivariant realization** `π_{s,w}(𝟙)(ℝ) → π^{C₂}_{s,w}`, the atlas map
`c2_stable_realization`: `c2StableRealization` (`AtlasOfSpheres/StableC2Realization.lean`), on each
term of the colimit the map induced on complex points with complex conjugation, which commutes with
the suspensions. A real definition since 2026-12-15. -/
noncomputable def motivicC2Stable (s w : ℤ) : (StablePi ℝ s w).sections →+ C2StablePi s w :=
  c2StableRealization s w

/-! ## Groups that values denote -/

/-- `A ⊗ ℤ/n`, as `A/nA`. -/
abbrev ModN (A : Type*) [AddCommGroup A] (n : ℕ) : Type _ :=
  A ⧸ (zsmulAddGroupHom (α := A) (n : ℤ)).range

/-- `A . B`: `G` is an extension `0 → A → G → B → 0`. -/
def IsExtension (A G B : Type*) [AddCommGroup A] [AddCommGroup G] [AddCommGroup B] : Prop :=
  ∃ (f : A →+ G) (g : G →+ B), Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker

/-- `A . B` for a group that is only known to be a group (e.g. a low homotopy group). -/
def IsExtension' (A G B : Type*) [AddCommGroup A] [AddGroup G] [AddCommGroup B] : Prop :=
  ∃ (f : A →+ G) (g : G →+ B), Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker

/-! ## Functions that values use

The functions of the data's expression language (SPEC §2.4, `scripts/atlas/expr.py`) that a
statement needs. -/

/-- Adams' `m(2s)` for the stem `k = 4s - 1`: the denominator of `B_{2s}/4s`, with mathlib's
Bernoulli numbers (Adams, J(X) IV, §2; `adams_m` in `scripts/atlas/expr.py`). It is the order of the
image of `J` in `π^s_k`: 24, 240, 504, 480 for `k = 3, 7, 11, 15`. The atlas uses it only for
`k = 4s - 1` with `s ≥ 1`; for other `k` the value means nothing. -/
def adamsM (k : ℤ) : ℕ :=
  let s := ((k + 1) / 4).toNat
  (bernoulli (2 * s) / (4 * s : ℚ)).den

end AtlasOfSpheres
