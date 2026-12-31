import AtlasOfSpheres.Interface.Classical
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import AtlasOfSpheres.Theory.Foundations.PadicFields
import AtlasOfSpheres.Theory.Motivic.GmSheaf
import AtlasOfSpheres.Theory.Motivic.StronglyA1Invariant
import AtlasOfSpheres.Theory.Motivic.LocalizedSheaves
import AtlasOfSpheres.Theory.Motivic.LocallyTorsion
import AtlasOfSpheres.Theory.Motivic.SheafProducts
import AtlasOfSpheres.Theory.Stable.Motivic.MotivicCompletion
import AtlasOfSpheres.Theory.Motivic.MotivicSpace
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopy
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet
import AtlasOfSpheres.Theory.Motivic.MotivicStable
import AtlasOfSpheres.Theory.Motivic.MotivicStabilization
import AtlasOfSpheres.Theory.Motivic.MotivicStabilizationSet
import AtlasOfSpheres.Theory.MilnorWitt.MotivicGmValues
import AtlasOfSpheres.Theory.Motivic.CircleContraction
import AtlasOfSpheres.Theory.Motivic.GmSmashContraction
import AtlasOfSpheres.Theory.Motivic.GmSmashWeights
import AtlasOfSpheres.Theory.MilnorWitt.MilnorKM
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittSheaf
import AtlasOfSpheres.Theory.MilnorWitt.GWtilde
import AtlasOfSpheres.Theory.MilnorWitt.WittSheaves
import AtlasOfSpheres.Theory.Morel.FundamentalIdealSections
import AtlasOfSpheres.Theory.Morel.SmKTheory
import AtlasOfSpheres.Theory.Morel.SmKTheoryMaps
import AtlasOfSpheres.Theory.KTheory.GrothendieckWittHigher
import AtlasOfSpheres.Theory.KTheory.AsokFaselSheaves
import AtlasOfSpheres.Theory.Motivic.EtaMotivic
import AtlasOfSpheres.Theory.KTheory.AlgebraicKSpectrum
import AtlasOfSpheres.Theory.KTheory.HermitianKSpectrum
import AtlasOfSpheres.Theory.Stable.Motivic.VeryEffectiveCover

/-!
# The notions of the motivic atlases

The notions in which the statements of the unstable and the stable motivic atlas and of the
`η`-periodic atlas are written: the homotopy sheaves of a motivic space, the stable homotopy
sheaves, the sheaves that values name (Milnor and Milnor–Witt K-theory, Grothendieck–Witt and Witt
sheaves, the sheaves of Asok and Fasel), and the hypotheses on a base field. All are real
definitions; the comments below say where each lives and what it rests on.
-/

namespace AtlasOfSpheres

universe u

/-! Pointed motivic spaces over `Spec k` (`MotSpace k`, for a commutative ring `k`: a field for most
bases, `ℤ` for `Spec_Z`, `IntLocalization r` for `Spec_Z_p`) and the motivic spheres
`MotSphere k p q = S^{p-q}_s ∧ 𝔾ₘ^{∧q}` are real definitions since 2026-12-10, in
`AtlasOfSpheres/Theory/Motivic/MotivicSpace.lean`: pointed simplicial presheaves on smooth
`k`-schemes of finite type (an essentially small site, `SmFtSite.lean`), the spheres pulled back
from `Spec ℤ`. -/

/-! Nisnevich sheaves of abelian groups on smooth `k`-schemes (`AbSheaf k`), their isomorphisms,
sections over `Spec k`, direct sums, `F ⊗ ℤ/n`, constant sheaves, short exact sequences, and the
sheaves `ℤ`, `𝔾ₘ` and `0` are real definitions since 2026-12-10, in
`AtlasOfSpheres/Theory/Motivic/SmoothNisnevich.lean`: sheaves on mathlib's category of smooth
`k`-schemes with TauCeti's Nisnevich topology, an abelian category by sheafification through the
affine smooth `k`-schemes. -/

/-! The homotopy sheaf `π_{a,b}(X)` (Morel: the Nisnevich sheaf of `[S^{a,b} ∧ U₊, X]`) is a sheaf
of pointed sets for `a = b`, of groups for `a ≥ b + 1` and of abelian groups for `a ≥ b + 2`, so it
has three names, one per level; the degree condition is an argument that `omega` proves from the
statement's hypotheses, and a statement at the wrong level does not elaborate. The set level forgets
the base point.

The group level and the abelian level are real definitions since 2026-12-10
(`AtlasOfSpheres/Theory/Motivic/MotivicHomotopy.lean`): the simplicial homotopy groups of the values
of the fibrant replacement, `𝔾ₘ`-loops as kernels of the restriction along the unit section,
sheafified. That file says what this rests on and what is not formalized (the model structure of the
literature). The abelian level is the sheaf of the abelianizations; that the groups are commutative
already is proved in `AtlasOfSpheres/Theory/Motivic/EtaMotivic.lean`
(`isCommPresheaf_motivicPiPresheaf`). The set level is a real definition since 2026-12-11
(`AtlasOfSpheres/Theory/Motivic/MotivicHomotopySet.lean`): for `π₀` the kernel formula is wrong, so
it takes the derived `𝔾ₘ`-loops of the space (homotopy fibres) and then the homotopy classes. For
`a ≥ b + 1` it is the underlying sheaf of sets of the group level (`unstablePiGrp_toSet_iso`,
proved); the comparison with the abelian level is not formalized. -/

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

/-- *The set level is the underlying sheaf of sets of the group level*, for `a ≥ b + 1`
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

/-- *A free strongly $`\mathbb{A}^1`-invariant sheaf of groups on $`\mathbb{G}_m`*, the atlas's
symbol $`\mathbf{F}^{\mathbb{A}^1}(1)`: a strongly $`\mathbb{A}^1`-invariant Nisnevich sheaf of
groups `obj` on the smooth `k`-schemes with a map `unit` from the sheaf of units, pointed by the
unit $`1`, through which every pointed map from $`\mathbb{G}_m` to a strongly
$`\mathbb{A}^1`-invariant sheaf of groups factors by exactly one homomorphism
(`FreeStronglyA1Invariant`, `AtlasOfSpheres/Theory/Motivic/StronglyA1Invariant.lean`).

Morel's $`\mathbf{F}^{\mathbb{A}^1}(1)` is $`\pi_1^{\mathbb{A}^1}(\Sigma\mathbb{G}_m)`, which has
this property by his Lemma 6.23 (manuscript, p. 219); the structure is the property, not his sheaf.
Any two terms have isomorphic sheaves of groups (`FreeStronglyA1Invariant.exists_iso`). That a term
exists is not proved: a statement of the atlas says "there is one whose sheaf of groups is …" and
so has the existence as a part of what is to be proved. Such a statement gives an isomorphism of
sheaves of groups and no more: it does not name Morel's map $`\theta : \mathbb{G}_m \to
\pi_1^{\mathbb{A}^1}(\Sigma\mathbb{G}_m)` or say that it is the universal one, and as long as
`IsStronglyA1Invariant` is not shown to pass to isomorphic sheaves of groups, it does not give in
Lean that the homotopy sheaf itself is strongly $`\mathbb{A}^1`-invariant. The base point is `0`
because the sheaf of units is written additively. A real definition since 2026-12-18. -/
abbrev FA1Gm (k : Type u) [CommRing k] : Type (u + 1) :=
  FreeStronglyA1Invariant (S := AlgebraicGeometry.Spec (CommRingCat.of k)) (GmSheaf k).toSet
    (0 : (GmSheaf k).sections)

/-! Unramified Milnor–Witt and Milnor K-theory are real definitions. Over a field, `KMW k n` and
`KM k n` (`AtlasOfSpheres/Theory/MilnorWitt/MilnorWittSheaf.lean`, `MilnorKM.lean`) are Morel's
unramified sheaves on the smooth `k`-schemes with the flat morphisms, with sections `K^{MW}_n(k)`
and `K^M_n(k)` over `Spec k`. Over a perfect field, `KMWSm k n` and `KMSm k n`
(`AtlasOfSpheres/Theory/Morel/SmKTheory.lean`) are their extensions to all morphisms of smooth
schemes. -/

/-! The Grothendieck–Witt sheaf `𝐆𝐖` and the Witt sheaf `𝐖` over a field are real definitions since
2026-12-11 (`AtlasOfSpheres/Theory/MilnorWitt/WittSheaves.lean`): `GW k` and `WittSheaf k`,
unramified Milnor–Witt K-theory in degrees `0` and `-1` on the smooth `k`-schemes with the flat
morphisms. With `2` invertible their sections over `Spec k` are TauCeti's `WittGrothendieckRing k`
and `WittRing k` (`GW.sectionsEquiv`, `WittSheaf.sectionsEquiv`). The atlas's values over a field
use them. Their extensions to all morphisms over a perfect field are `GWSm k` and `WittSheafSm k`
(`AtlasOfSpheres/Theory/Morel/SmKTheory.lean`). Morel's construction needs a field; over another
base the atlas uses `GWSmOverRing` and `WittSheafSmOverRing`. -/

/-- The Grothendieck–Witt sheaf `𝐆𝐖` on the smooth schemes over a ring `k` in which `2` is
invertible, with all morphisms: the Nisnevich sheaf associated to the Grothendieck–Witt groups
`GW^{[0]}_0(X)` of symmetric bounded complexes of vector bundles (`gw0ShiftedSheaf`,
`AtlasOfSpheres/Theory/KTheory/GrothendieckWittSheaf.lean`). Over a perfect field of characteristic
not `2` it should be `GWSm k`; that is the Prop `GW00EqGWSm`, not proved. If `2` is not invertible,
this is not the sheaf of the literature. A real definition since 2026-12-15. -/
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
(`motivicStablePi`, `AtlasOfSpheres/Theory/Motivic/MotivicStable.lean`, which says what this rests
on and what is not formalized). It is the homotopy sheaf `π_{s,w}` of the sphere spectrum
`MotSpectrumOn.sphere`, by definition (`motivicStablePi_eq_stablePi_sphere`,
`AtlasOfSpheres/Theory/Stable/Motivic/MotivicSpectrum.lean`), and of the sphere in `SH(S)`, defined
there as the localization of the spectra at the `π_{*,*}`-isomorphisms
(`MotSpectrumOn.SH.stablePi_sphere`). The maps of the sequence are the map of `π_{a,b}` that
`R E ⟶ Ω^{2,1} R E'` induces, followed by the isomorphism `π_{a,b}(Ω^{2,1} Z) ≅ π_{a+2,b+1}(Z)`
(`MotSpaceFtOn.motivicSuspension_eq_comp_loopsP1PiIso`). A real definition since 2026-12-10. -/
noncomputable def StablePi (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k :=
  motivicStablePi (AlgebraicGeometry.Spec (CommRingCat.of k)) s w

/-- *The stabilization* `π_{a,b}(S^{p,q})(k) → π_{a-p,b-q}(𝟙)(k)` on the sections over `Spec k`,
the atlas map `stab_motivic`, for `a ≥ b + 2` (the abelian level) and `q ≤ p`:
`motivicStabilization` (`AtlasOfSpheres/Theory/Motivic/MotivicStabilization.lean`) suspends by `S¹`
and by `𝔾ₘ` to a sphere `S^{2M,M}` and includes its term into the colimit `StablePi`. A real
definition since 2026-12-11; that file says what is not formalized (independence of the term and of
the order of the suspensions). -/
noncomputable def motivicStab (k : Type u) [CommRing k] (p q a b : ℕ) (s w : ℤ) (_hq : q ≤ p)
    (_hb : b + 2 ≤ a) (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) :
    (UnstablePi k (MotSphere k p q) a b).sections →+ (StablePi k s w).sections :=
  motivicStabilizationSections (AlgebraicGeometry.Spec (CommRingCat.of k)) (p - q) q (a - b - 1) b
    s w (by omega) hw

/-- *The stabilization out of the sheaf of sets* `π_{a,b}(S^{p,q})(k) → π_{a-p,b-q}(𝟙)(k)` on the
sections over `Spec k`, the atlas map `stab_motivic` for every `a ≥ b` (`q ≤ p`), a function:
`motivicStabilizationSet` (`AtlasOfSpheres/Theory/Motivic/MotivicStabilizationSet.lean`). For
`a = b` it suspends once by `S¹` on the sets (through the exchange of the loops with the derived
`𝔾ₘ`-loops and `π_0(Ω K) ≃ π_1(K)`); then, and for `a ≥ b + 1`, it is `motivicStabilization` on the
underlying sets of the abelianizations. A real definition since 2026-12-20. -/
noncomputable def motivicStabSet (k : Type u) [CommRing k] (p q a b : ℕ) (s w : ℤ) (_hq : q ≤ p)
    (_hb : b ≤ a) (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) :
    (UnstablePiSet k (MotSphere k p q) a b).sections → (StablePi k s w).sections :=
  motivicStabilizationSetSections (AlgebraicGeometry.Spec (CommRingCat.of k)) (p - q) q (a - b) b
    s w (by omega) hw

/-- `π_m(𝟙_k[η⁻¹])`, the `m`-th homotopy sheaf of the η-periodic motivic sphere, for every integer
`m`: with `η` inverted, `π_{s,w}` depends only on the Milnor–Witt stem `m = s - w` (SPEC §2.7).
`etaPeriodicPi` (`AtlasOfSpheres/Theory/Motivic/EtaMotivic.lean`): the colimit of sheaves
`π_{a,b}(S^{2M,M})` with `a - b - M = m` along the `ℙ¹`-suspension followed by `η`, where `η` is
`x ↦ μ^* x - p₁^* x - p₂^* x` on the `𝔾ₘ`-loops (`μ` the multiplication, `p₁`, `p₂` the projections
of `𝔾ₘ × 𝔾ₘ`). Proved: `η` is a homomorphism, is natural and commutes with the suspension. Not
formalized: that this is the multiplication by the Hopf map, and that the colimit is the homotopy
sheaf of the spectrum `𝟙[η⁻¹]` of `SH(k)`; that file has the list. A real definition since
2026-12-15. -/
noncomputable def EtaPeriodicPi (k : Type u) [CommRing k] (m : ℤ) : AbSheaf k :=
  etaPeriodicPi (AlgebraicGeometry.Spec (CommRingCat.of k)) m

/-- *Multiplication by `η` on a completed sphere*, `π_{s,w}(𝟙^∧) → π_{s+1,w+1}(𝟙^∧)` on the sections
over `Spec k`: the natural transformation `SH.stablePiEta`
(`AtlasOfSpheres/Theory/Stable/Motivic/StableEta.lean`) at the completion `C` (`SphereCompletionAt`,
`AtlasOfSpheres/Theory/Stable/Motivic/MotivicCompletion.lean`). A real definition since 2026-12-20.
-/
noncomputable def completedEta (k : Type u) [CommRing k]
    {P : CategoryTheory.ObjectProperty
      (MotSpectrumOn.SH (AlgebraicGeometry.Spec (CommRingCat.of k)))}
    (C : SphereCompletionAt k P) (s w : ℤ) :
    (CompletedStablePi k C s w).sections →+ (CompletedStablePi k C (s + 1) (w + 1)).sections :=
  (((MotSpectrumOn.SH.stablePiEta s w).app C.obj).hom.app (Opposite.op (smBase _))).hom

/-- The sheafified Karoubi–Grothendieck–Witt groups `𝐆𝐖^j_n`, for all integers `j`, `n`: `gwSheaf`
(`AtlasOfSpheres/Theory/KTheory/GrothendieckWittHigher.lean`), after Schlichting
(arXiv:1209.0848v3). For `n ≥ 2` the homotopy groups of the Grothendieck–Witt space, for `n = 1` the
group `π_2` of the next space of his spectrum, for `n < 0` by definition the Witt groups
`W^{[j-n]}`; that file says which comparisons are not formalized. A real definition since
2026-12-15. -/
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
(`AtlasOfSpheres/Theory/KTheory/AsokFaselSheaves.lean`). For other `n` the value has no meaning. A
real definition since 2026-12-15. -/
noncomputable def TprimeSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  asokFaselTprime (AlgebraicGeometry.Spec (CommRingCat.of k)) ((n - 2) / 2).toNat

/-- The index: `𝐓'_4` is the cokernel of `π_3(Sp_4) ⟶ π_3(Sp_4/Sp_2)`. -/
theorem TprimeSheaf_four (k : Type u) [CommRing k] :
    TprimeSheaf k 4 = asokFaselTprime (AlgebraicGeometry.Spec (CommRingCat.of k)) 1 := rfl

/-- Asok–Fasel's sheaf `𝐅_n` for odd `n ≥ 3`: the cokernel of
`π_{n-1}(SL_n/Sp_{n-1}) ⟶ π_{n-1}(SL_n/SL_{n-1})` (arXiv:1209.5631v4, proof of Theorem 4.3.1),
`asokFaselF` (`AtlasOfSpheres/Theory/KTheory/AsokFaselSheaves.lean`). For other `n` the value has no
meaning. A real definition since 2026-12-15. -/
noncomputable def FSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  asokFaselF (AlgebraicGeometry.Spec (CommRingCat.of k)) ((n - 1) / 2).toNat

/-- The index: `𝐅_5` is the cokernel of `π_4(SL_5/Sp_4) ⟶ π_4(SL_5/SL_4)`. -/
theorem FSheaf_five (k : Type u) [CommRing k] :
    FSheaf k 5 = asokFaselF (AlgebraicGeometry.Spec (CommRingCat.of k)) 2 := rfl

/-- The homotopy sheaves `π_{s,w} f₀𝐊𝐐` of the effective cover of hermitian K-theory: `stablePi s w`
of `MotSpectrumOn.effectiveCover` (`AtlasOfSpheres/Theory/Stable/Motivic/EffectiveCover.lean`) of
the spectrum `KQ` (`AtlasOfSpheres/Theory/KTheory/HermitianKSpectrum.lean`) over `Spec k`. The
headers of the two files say what is not formalized about the comparison with the literature. A real
definition since 2026-12-16. -/
noncomputable def PiF0KQ (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k :=
  ((MotSpectrumOn.effectiveCover (AlgebraicGeometry.Spec (CommRingCat.of k))).obj
    (KQ (AlgebraicGeometry.Spec (CommRingCat.of k)))).stablePi s w

/-- The homotopy sheaves `π_{s,w} 𝐤𝐪` of very effective hermitian K-theory: `stablePi s w` of the
very effective cover (`MotSpectrumOn.veryEffectiveCover`,
`AtlasOfSpheres/Theory/Stable/Motivic/VeryEffectiveCover.lean`) of the spectrum `KQ`
(`AtlasOfSpheres/Theory/KTheory/HermitianKSpectrum.lean`) over `Spec k`. As `KQ`, it is meant for
`2` invertible in `k`. The headers of the two files say what is not formalized about the comparison
with the literature. A real definition since 2026-12-17. -/
noncomputable def PiKQ (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k :=
  ((MotSpectrumOn.veryEffectiveCover (AlgebraicGeometry.Spec (CommRingCat.of k))).obj
    (KQ (AlgebraicGeometry.Spec (CommRingCat.of k)))).stablePi s w

/-- *Very effective algebraic K-theory* `𝐤𝐠𝐥` over `Spec k`: the very effective cover
(`MotSpectrumOn.veryEffectiveCover`) of the spectrum `KGL`
(`AtlasOfSpheres/Theory/KTheory/AlgebraicKSpectrum.lean`). The headers of the two files say what is
not formalized about the comparison with the literature. -/
noncomputable def kglSpectrum (k : Type u) [CommRing k] :
    MotSpectrumOn (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
  (MotSpectrumOn.veryEffectiveCover (AlgebraicGeometry.Spec (CommRingCat.of k))).obj
    (KGL (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- *Very effective hermitian K-theory* `𝐤𝐪` over `Spec k`, the spectrum behind `PiKQ`. -/
noncomputable def kqSpectrum (k : Type u) [CommRing k] :
    MotSpectrumOn (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
  (MotSpectrumOn.veryEffectiveCover (AlgebraicGeometry.Spec (CommRingCat.of k))).obj
    (KQ (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- The homotopy sheaves `π_{s,w} 𝐤𝐠𝐥`. -/
noncomputable def PiKGL (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k :=
  (kglSpectrum k).stablePi s w

/-- *An `ℓ`-completion of a motivic spectrum `E`* over `Spec k`: an `ℓ`-complete object of `SH(k)`
with a map from `E` that is initial among the maps to such objects. That one exists is not proved
here; a statement about it is stated for every one. -/
abbrev SpectrumCompletion (k : Type u) [CommRing k]
    (E : MotSpectrumOn (AlgebraicGeometry.Spec (CommRingCat.of k))) (ℓ : ℕ) :=
  ((MotSpectrumOn.stableFrame (AlgebraicGeometry.Spec (CommRingCat.of k))).IsLocalAway
    ℓ).rightOrthogonal'.Reflection
    ((MotSpectrumOn.stableFrame (AlgebraicGeometry.Spec (CommRingCat.of k))).toStable.obj E)

/-- The homotopy sheaf `π_{s,w}` of a completion of a spectrum. -/
noncomputable def SpectrumCompletion.pi {k : Type u} [CommRing k]
    {E : MotSpectrumOn (AlgebraicGeometry.Spec (CommRingCat.of k))} {ℓ : ℕ}
    (C : SpectrumCompletion k E ℓ) (s w : ℤ) : AbSheaf k :=
  ((MotSpectrumOn.stableFrame (AlgebraicGeometry.Spec (CommRingCat.of k))).stablePiLocalized
    s w).obj C.obj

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

/-- `k` is low-dimensional: `cd k ≤ 2`, where `cd k` is TauCeti's `cohomologicalDimension` of the
absolute Galois group of `k`, the supremum over all primes `p` of the `p`-cohomological dimension
(the vanishing of `Hⁱ(G, M)` for `i > n` and `p`-primary torsion `M`, as in Serre, _Galois
cohomology_, I §3.1).

The hypothesis of Ormsby–Østvær, arXiv 1310.2970v2, Definition 1.1 (p. 3): "A field `k` is
low-dimensional if `cd k ≤ 2`", with Serre's book (I §3, II §2) as the reference for `cd`. The
characteristic is a separate hypothesis of the atlas's statements. The paper's results at one prime
`ℓ` need only `cd_ℓ k ≤ 2`; the atlas records them for `cd k ≤ 2`, which is stronger.
`AtlasOfSpheres/FieldHypotheses.lean` says for which fields it holds. A real definition. -/
def IsLowDimensional (k : Type u) [Field k] : Prop :=
  TauCeti.cohomologicalDimension.{0} (Field.absoluteGaloisGroup k) ≤ 2

/-- `k` contains a quadratically closed subfield: a subfield in which every element is a square.

The hypothesis of Asok–Wickelgren–Williams, arXiv 1507.05152v2, Theorem 5.2.5 and Corollary 5.2.7.
The paper does not define "quadratically closed"; this is the usual definition, and fixing it is
ours. The property that the proof of their Proposition 5.2.3 uses is `W(K) = ℤ/2`. The paper
assumes characteristic 0 separately, as do the atlas's statements (`[CharZero k]`).
`AtlasOfSpheres/FieldHypotheses.lean` says for which fields it holds. A real definition. -/
def ContainsQuadClosedSubfield (k : Type u) [Field k] : Prop :=
  ∃ K : Subfield k, ∀ x : K, IsSquare x

/-- `k` contains an algebraically closed subfield. In characteristic `0` this says that `k` contains
an algebraic closure of `ℚ`, the hypothesis of the atlas's own values of `SL_n` in weight `n + 2`
(`proofs/motivic-groups-next-weight.md`). A real definition. -/
def ContainsAlgClosedSubfield (k : Type u) [Field k] : Prop :=
  ∃ K : Subfield k, IsAlgClosed K

/-! `GWtilde k`, the group that the statements about `[ℙ¹, ℙ¹]_{𝔸¹,*}` name, is a real definition
since 2026-12-14 (`AtlasOfSpheres/Theory/MilnorWitt/GWtilde.lean`): the fibre product
`GW(k) ×_{kˣ/kˣ²} kˣ` over the discriminant, for a field `k`. -/

/-- A bound of an open value: the sheaf `G` contains `A`, by some injective map. -/
def AbSheaf.Contains {k : Type u} [CommRing k] (G A : AbSheaf k) : Prop :=
  ∃ f : A ⟶ G, CategoryTheory.Mono f

/-- A bound of an open value: the sheaf `G` surjects onto `B`, by some epimorphism of sheaves
(onto locally in the Nisnevich topology). -/
def AbSheaf.SurjectsOnto {k : Type u} [CommRing k] (G B : AbSheaf k) : Prop :=
  ∃ f : G ⟶ B, CategoryTheory.Epi f

/-! The same bound on a sheaf of groups is `GrpSheaf.SurjectsOnto`, and the products of sheaves of
sets and of groups are `SetSheaf.prod` and `GrpSheaf.prod`
(`AtlasOfSpheres/Theory/Motivic/SheafProducts.lean`). -/

end AtlasOfSpheres
