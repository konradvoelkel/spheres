# The definitions behind the Lean statements

Which definition stands for each notion, in which file, what is proved about it, and what is **not proved**. What a statement of the atlas means is in [`SPEC.md`](../SPEC.md) §8.1; a bare § is a section of the SPEC. Paths are relative to `lean/AtlasOfSpheres/`; a file without a folder is in the folder last named.

## 1. Classical and étale groups

- **Groups and stems** (`TauCeti.lean`). `SpherePi n i` is mathlib's homotopy group $\pi_i$ of the unit sphere $S^n$ (`Sphere n`), based at TauCeti's north pole, so
  that TauCeti's suspension applies. `StableStem k` is TauCeti's stable stem for $k\geq0$ and the same kind of colimit for $k<0$; that it is $0$ there is a
  theorem (`stableStem_subsingleton_of_neg`), not a convention.
- **Stabilization**: `stabClassical n i k` is the inclusion into the colimit, for $n=1$ or $i=1$ after one suspension, and $0$ where it is not that
  map ($k\neq i-n$, or $n=0$).
- **Proved**: the vanishing below the diagonal, $\pi_n(S^n)$, the circle, $\pi_3(S^2)$, Freudenthal's theorem (TauCeti's; `Theory/Classical/Freudenthal.lean`, one step
  further for even spheres in `FreudenthalEven.lean`), the splittings of $\pi_i(S^4)$ and $\pi_i(S^8)$ (`HopfSplitting.lean`) and the first
  two stems (`FirstStem.lean`, `SecondStemValue.lean`).
- **$\theta_6$** (`classical_stable_pi_126_theta6`, by `lean.statement`): the statement is
  `∃ x : StableStem 126, ¬ StableStem.AdamsFiltrationAtLeast 2 3 x`, some element does not have mod 2 Adams filtration at least 3
  (`Theory/Classical/AdamsFiltration.lean`, by factorization through maps that are zero on mod $p$ homology). That this is the survival of $h_6^2$ is an
  argument in words in that file, not checked by Lean; the framed manifolds and the Kervaire invariant are not in the statement.
- **Étale**: `EtalePi ℓ n i` (`Interface/Classical.lean`) is $\pi_i$ of the realization of the Bousfield–Kan completion of $\operatorname{Sing}S^n$ at
  $\mathbb{Z}/\ell$ (LNM 304, Ch. I, 2.1, 3.3, 4.1, 4.2; `Theory/Simplicial/BousfieldKan.lean`), and `etaleCompletion` the map to it.
  **Not proved**: that the completion is a Kan complex; the cosimplicial identities of the resolution (the total space is defined by cofaces and
  codegeneracies and does not use them); that its groups are $\pi_i\otimes\mathbb{Z}_\ell$ (the map rule `bousfield_kan_completion` states it); any link to the étale
  homotopy type of schemes.

- **Classical spectra** (`Theory/Stable/Classical/ClassicalSpectrum.lean`): sequential spectra of based spaces for TauCeti's reduced suspension, their homotopy groups for every integer, and `ClassicalSpectrum.SH`, the localization **Proved** for this category, for $\operatorname{SH}(S)$ and for the $C_2$-equivariant one at once: it is the homotopy category of the localization of spectra as a quasicategory, in TauCeti's sense (`ForTauCeti/CategoryTheory/SequentialSpectrumQuasicategory.lean`). Not proved: that this quasicategory is stable.
  at the maps that are isomorphisms on all of them. **Proved**: the homotopy groups of the sphere spectrum are the stable stems (`stemToSphere_bijective`).
- **ko and ku** (`ConnectiveK.lean`): the $n$-th space is the space of star homomorphisms from $C(S^n,\mathbb{R})$ to the $n\times n$ matrices over $\mathbb{R}$ or $\mathbb{C}$, that is, of $n$ dimensions split into orthogonal lines with labels in $S^n$ (after Segal). The unit
  maps and complexification are explicit. **Not proved**: that these are the connective covers of $KO$ and $KU$; any homotopy group.
- **The $K(1)$-local sphere** (`KOneLocal.lean`): `KOneLocalSphere p` is the type of the reflections of the sphere, in `ClassicalSpectrum.SH`, to the objects that receive only the zero map from every $KU/p$-acyclic object. An object is acyclic if it has only the zero map to
  $KU/p\vee\Sigma KU/p$, a spectrum made of unitary groups, their loops, an explicit Bott map and a Moore space. A statement is about every such reflection. **Proved**: homotopy groups and unit map do not depend on the reflection. **Not proved**: that one exists
  (Bousfield); Bott periodicity; that acyclic for cohomology and for homology in $KU/p$ is the same.

## 2. $C_2$-equivariant groups

All files are in `Theory/Equivariant/`. $C_2$ is `ℤˣ`; the representation sphere $S^{m+n\sigma}$ is `RepSphere m n`, a unit sphere with $-1$ acting on $n$ coordinates.

- **Unstable** (`Equivariant.lean`): `C2Pi p q a b` $=\pi_{a-b}(\operatorname{Map}_*(S^{b\sigma},S^{(p-q)+q\sigma})^{C_2})=\pi^{C_2}_{a,b}(S^{p,q})$, mathlib's homotopy
  group of the subspace of based equivariant maps (`BasedEquivariantMaps`, `EquivariantHomotopyGroup`, for any group). It is a group for $a-b\geq1$ and only a
  pointed set for $a=b$. **Proved**: it is the set of based $C_2$-homotopy classes $[S^{a,b},S^{p,q}]^{C_2}_*$ (`c2PiEquivClasses`,
  `EquivariantHomotopy.lean`), with the pinch sum as group law (`c2PiEquivClasses_symm_mul`); the smash products of representation spheres are
  representation spheres (`RepSphere.smashHomeomorph`, `RepSphereSmash.lean`).
- **Maps**: the fixed points `c2FixedPoints`; the underlying map `c2Underlying`, whose sign is fixed by the chosen identification of
  $I^a/\partial I^a$ with $S^{a,b}$ and which no map rule uses; the trivial and the sign suspension `c2Suspension`, `c2SignSuspension` (`EquivariantSuspension.lean`).
- **Stable** (`EquivariantStable.lean`): `C2StablePi s w` $=\operatorname{colim}_n\pi^{C_2}_{A+2n,B+n}(S^{P+2n,Q+n})$ along the suspension by the regular
  representation, for all integers $s=A-P$, $w=B-Q$, with $A-B\geq2$, so that every term is abelian. The indexing is Dugger–Isaksen's (their §2.2), the one of the
  `c2_stable` tables. The start (`c2StableStart`) lies at a multiple of $\rho$, the sphere at which the motivic sequence starts, so that realization sends terms to terms.
  `c2Stab` is the stabilization, a function because its source may be only a pointed set; the order of the suspension coordinates in it is a convention, which
  bijectivity and surjectivity do not see.
- **Fixed points of the stems** (`EquivariantFixedPoints.lean`): `c2StableFixedPoints s w : C2StablePi s w →+ StableStem (s - w)`. **Proved**, because the definition
  needs it: the sign suspension does not change the fixed points (`c2FixedPoints_c2SignSuspension`), and the trivial suspension goes to the suspension
  (`c2FixedPoints_c2Suspension`).
- **Proved** besides: the equivariant suspension theorem (`EquivariantFreudenthal.lean`), vanishing rules and first values (`EquivariantRange.lean` and the files
  `STATUS.md` names).
- **Not proved**: that the colimit does not depend on its start; that `c2Stab` does not depend on the term it goes through and is a homomorphism for $a>b$; that `c2StableFixedPoints` commutes with `c2Stab` and `c2FixedPoints`, and that it
  is the map of the geometric fixed points of spectra; the splittings (`fixed_points_split`, `fixed_points_onto_2w`, `fixed_points_split_2w` are stated only); an underlying
  map on the stable stems.
- **A second model**: `Theory/Stable/C2/` has $C_2$-spaces as presheaves on the orbit category, spectra, `C2Spectrum.SH` and the completed stems
  `C2CompletedStablePi`. That it agrees with `C2Pi` and `C2StablePi` is a remark there, not a theorem; that the completions exist is not proved. No statement uses it.

## 3. Groups acting on spheres, exceptional and split groups

- **Compact classical groups** (`Theory/Groups/`): `SUPi`, `SOPi`, `CompactSpPi` are mathlib's homotopy groups of matrix groups (`ClassicalGroups.lean`);
  `SUStablePi`, `SOStablePi`, `SpStablePi` the colimits along the block embeddings (`ClassicalStableGroups.lean`). **Not proved**: that these are the homotopy groups of the union.
  The evaluations on spheres are `evalSO`, `evalSU`, `evalSp` (`ClassicalGroupsEval.lean`).
- **J**: `jHom` (`JHomomorphism.lean`), whose sign may depend on the choices made. The stable $J$ exists in Lean too (`stableJ`, `JStableHom.lean`), but the generator does
  not use it yet; the rules on the image of $J$ rest on Adams' theorem, a named hypothesis (`AdamsImageOfJ`, `JStable.lean`), neither proved nor assumed.
- **Exceptional groups** (`ExceptionalGroups.lean`): `G2`, `F4`, `E6`, `E7`, `E8` are automorphism groups after Yokota (arXiv 0902.0431v1), `G2Pi` to `E8Pi` their homotopy
  groups. **Proved**: they are topological groups, the Jacobi identity of $\mathfrak{e}_8$ (`e8Bracket_jacobi`, `ExceptionalJacobi.lean`), the stabilizer $\operatorname{SU}(3)$ in $G_2$ and
  low homotopy groups of $G_2$ and $F_4$ (`G2LowHomotopy.lean`, `G2PiFive.lean`, `F4LowHomotopy.lean`). **Not proved**: that they are the compact, simply connected Lie groups of these types. Some facts behind the definitions are only checked numerically (`lean/numerics/yokota_check.py`).
- **With an involution** (`Theory/Equivariant/`): `C2SUPi`, `C2SpPi` (`EquivariantGroups.lean`), `C2SpinPi` (`EquivariantSpin.lean`) and `C2ExcPi n` for the exceptional group of rank $n$
  (`EquivariantExceptional.lean`). On $\operatorname{Spin}(n)$ the involution comes from the change of sign of every second coordinate of $\mathbb{R}^n$; on $G_2$ to $E_8$ it is the conjugation by the antilinear map of the
  complex octonions whose fixed points are the split octonions. **Proved**: this map respects the products and forms that define the groups. **Not proved**: that these $C_2$-spaces are the complex points of the
  split groups up to equivariant homotopy, and what the fixed groups of $\operatorname{Spin}(n)$ and of $G_2$ to $E_8$ are; the dimensions of the last five are checked numerically, for $E_8$ from the number for $E_7$ and a trace computed by hand (`lean/numerics/split_involutions.py`).
  The maps out of $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$ are in `EquivariantGroupsMaps.lean`. The stable groups are colimits (`EquivariantGroupsStable.lean`): `C2SUStablePi`, `C2SpStablePi`, `C2SpinStablePi` of sets, for all $a\geq b$, with
  the maps `stabC2SU`, `stabC2Sp`, `stabC2Spin` into them, and `C2SpinStableGroup` of groups, for $a>b$. The exceptional isomorphisms onto $\operatorname{Spin}(3)$, $\operatorname{Spin}(5)$ and $\operatorname{Spin}(6)$ are not constructed: a statement says that an
  isomorphism of topological groups with involution (`C2GroupIso`) exists.
- **The stable row alone**: an item whose region says `n >= 1000` is about $n=\infty$ (§2.11). It is stated on the stable group, without a variable $n$.
- **Split groups** (`Interface/MotivicGroups.lean`): `MotSL`, `MotSp` (indexed by the size $n$ of the matrices, $n$ even), `MotSpin`, `MotG2`, `MotF4`, `MotE6`, `MotE7`, `MotE8` are the pointed motivic spaces of a functor from rings
  to groups (`grpSpace`). **Not proved**: that the functors are represented by smooth affine group schemes, and that `splitSpin` (`Theory/Motivic/MotivicSpin.lean`) is the simply connected Chevalley
  group. The stable groups $\operatorname{SL}$, $\operatorname{Sp}$ and $\operatorname{Spin}$ are the unions of the $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$ (`MotivicStableGroups.lean`) and $\operatorname{Spin}_{2n+1}$ (`MotivicSpinStable.lean`). $F_4$, $E_6$, $E_7$, $E_8$ are the points of TauCeti's simply connected Chevalley group schemes
  over $\mathbb{Z}$ (`Theory/Motivic/MotivicExceptional.lean`); `MotExceptional k n` is the group of rank $n$, for statements in which the rank is a variable, and then the statement says that $n$ is one of $2,4,6,7,8$.
  **Not proved**: that these schemes are smooth, and that their type $G_2$ is `MotG2`.
- **Maps out of the split groups** (`Interface/MotivicGroups.lean`), on the sections over the base field: `stabMotSL`, `stabMotSp`, `stabMotSpin` into the stable groups; `motSLInSpin`, `motSpInSpin`, `motG2InSpin` into
  $\operatorname{Spin}_3$ to $\operatorname{Spin}_7$; `evalMotSL`, `evalMotSp` (the first column, onto $\mathbb{A}^n\smallsetminus0$) and `spinEval` (onto the quadric $q=1$). $\mathbb{A}^n\smallsetminus0$ and the quadric are not our model of $S^{p,q}$: a statement says that
  an identification (`PiZigzag`, two maps that are isomorphisms on all homotopy sheaves) exists, and what the evaluation does after it. **Proved**: $\operatorname{SL}_2\cong\operatorname{Spin}_3$, $\operatorname{Sp}_4\cong\operatorname{Spin}_5$, $\operatorname{SL}_4\cong\operatorname{Spin}_6$ over every ring.
- **`KQSheaf k n`**, the stable values of $\operatorname{SL}_n$: for $n\geq1$ the sheaf of Quillen K-theory of based free modules (`quillenKSheaf`, `Theory/KTheory/KTheorySheaf.lean`), $\mathbb{Z}$ for
  $n=0$ and $0$ for $n<0$ by definition. That these are the sheaves of $K_0$ and of negative K-theory is not proved.
- **`KIndSheaf k n`**, $\mathbf{K}^{\mathrm{ind}}_n$, the cokernel of $\mathbf{K}^M_n\to\mathbf{K}^Q_n$: for $n\geq1$ the sheaf of $K_n$ modulo the subgroup generated by the products $\{a_1,\dots,a_n\}$ of units
  (`kIndSheaf`, `Theory/KTheory/UnitSymbols.lean`), and $0$ for $n\leq0$. A cokernel depends only on the image, so the definition needs the symbols but not the map from Milnor K-theory. The product with a unit $a$ comes from the
  automorphism $a$ of the identity functor, which gives a homotopy from the identity of $BQ$ to itself (`SelfHomotopy.lean`). **Proved**: the symbols are natural in the ring, the product with $a$ is additive on $K_n$, $n\geq1$, and $0$ for $a=1$.
  **Not proved**: that the product is the one of the ring $K_*$, up to sign; that it is additive on $K_0$ and multiplicative in $a$, and the Steinberg relation, so that Milnor K-theory maps onto the subgroup;
  and that Morel's sheaf $\mathbf{K}^M_n$ has the same image, for which its stalks have to be generated by symbols (Kerz, also for finite residue fields).
- **`HSheaf k s w`**, **`HModSheaf k ℓ s w`** and **`MotivicCohomologyGroup k s w`** (`Interface/MotivicCohomology.lean`): the sheaves $\mathbf{H}^{s,w}$ of motivic cohomology with coefficients $\mathbb{Z}$ and $\mathbb{Z}/\ell$, and the group
  $H^{s,w}(k)$, by **Grayson's complexes** (`Theory/Motivic/GraysonComplex.lean`): $\mathbb{Z}(w)$ in degree $w-p$ is the group of the finitely generated projective $R[\Delta^p]$-modules with $w$ commuting automorphisms, with the direct sum
  as sum, modulo those with some automorphism $1$; $\mathbb{Z}/\ell$ by the cone of $\ell$. The sources mean Suslin–Voevodsky's complexes of finite correspondences. **Not proved, and not assumed in Lean**: Suslin's theorem (2003, Theorem 6.1) that the two are
  quasi-isomorphic as complexes of Nisnevich sheaves on the smooth separated schemes of finite type, over any field and in every weight, through which every statement with these sheaves means its entry; $\mathbf{H}^{0,0}=\mathbb{Z}$, $\mathbf{H}^{1,1}=\mathbb{G}_m$, $\mathbf{H}^{w,w}=\mathbf{K}^M_w$. **Proved**: $\mathbf{H}^{s,w}=0$ for $s>w$, and the
  homotopy that makes $a\mapsto[R;a]$ additive. Why not the sources' definition: `research/motivic-cohomology-sheaves.md`.

## 4. Nisnevich sheaves and motivic spaces

All files are in `Theory/Motivic/`.

- **Sheaves** (`SmoothNisnevich.lean`): `AbSheaf k` is the category of sheaves of abelian groups on mathlib's category of smooth schemes over $\operatorname{Spec}k$, for a commutative ring $k$
  (so $\mathbb{Z}$ and $\mathbb{Z}_{(p)}$ are covered), with TauCeti's Nisnevich topology; `AbSheafOn S` is the same over any scheme. On it: `AbSheaf.Iso`, `AbSheaf.sections` (over $\operatorname{Spec}k$),
  `AbSheaf.sum`, `AbSheaf.modN` (the cokernel of $n$), `AbSheaf.const`, `AbSheaf.IsExtension`, `ZSheaf`, `ZeroSheaf`. `GmSheaf k` is TauCeti's sheaf of units (`GmSheaf.lean`).
- **Spaces** (`MotivicSpace.lean`): `MotSpace k` are the pointed simplicial presheaves on the smooth separated $k$-schemes of finite type (`SmFtSite.lean`, proved essentially small, which the small object argument needs).
  Morel–Voevodsky use simplicial sheaves; that this gives the same homotopy theory is the literature's. The schemes are separated because realization needs Hausdorff spaces of complex
  points.
- **Spheres**: `MotSphere k p q` $=(S^1)^{\wedge(p-q)}\wedge\mathbb{G}_m^{\wedge q}$, pulled back from $\operatorname{Spec}\mathbb{Z}$ by construction. The circle is $\Delta[1]/\partial\Delta[1]$ in the universe of the base
 , so that the structure maps of the sphere spectrum are associativity isomorphisms.
- **Fibrant replacement** (`MotivicFibrant.lean`): `SPsh.fibrantReplacement`, by the small object argument on a set `motivicJ` of maps. Its injective objects are meant to be the motivically
  fibrant presheaves (Hirschhorn 3.4.1, 4.2.1, 4.2.4, applied to the localized projective structure of Dugger–Hollander–Isaksen and Blander). `motivicJ` is not claimed to generate the trivial cofibrations. It holds, besides the
  generating maps, their translates by powers of $\mathbb{G}_m$: then $Y(\mathbb{G}_m\times-)$ is fibrant when $Y$ is, by an adjunction alone (`SPsh.IsMotivicFibrant.gmShift`). The frame is shared with the
  $C_2$-spaces (`Theory/Presheaf/SPshFrame.lean`, decision 37 of `research/lean-plan.md`).
- **Proved**: a fibrant presheaf is objectwise a Kan complex (`SPsh.IsMotivicFibrant.kanComplex`); fibrant loop objects exist (`MotivicLoops.lean`).
- **Not proved**: the model structure, and that this is its fibrant replacement; that the translates, and the generating maps over all of the site instead of representatives, give the same injective objects;
  that schemes of finite type and all smooth schemes have the same sheaves, or separated and non-separated ones the same homotopy sheaves.

## 5. Unstable motivic homotopy sheaves

$\pi_{a,b}(X)$ has the structure its degree $a-b$ gives it, so it has three names (`Interface/Motivic.lean`):

| Name | Degrees | Kind | Definition |
|---|---|---|---|
| `UnstablePi` | $a\geq b+2$ | `AbSheaf` | the sheaf of the abelianizations of the groups below; the groups are commutative already (proved, `isCommPresheaf_motivicPiPresheaf`, `EtaMotivic.lean`) |
| `UnstablePiGrp` | $a\geq b+1$ | `GrpSheaf` | $\pi_{a-b}$ of the values of the fibrant replacement, $\mathbb{G}_m$-loops $b$ times as kernels of the restriction along the unit section, sheafified (`Theory/Motivic/MotivicHomotopy.lean`) |
| `UnstablePiSet` | $a\geq b$ | `SetSheaf` | $\pi_{a-b}$ of the derived $\mathbb{G}_m$-loops (homotopy fibres), sheafified (`MotivicHomotopySet.lean`); the base point is forgotten |

The kernel formula is wrong for $\pi_0$ (away from the base component the map on $\pi_1$ need not be surjective), hence the other construction for sets. For $a\geq b+1$ the two agree
(`unstablePiGrp_toSet_iso`, proved). Each name takes its degree condition as an argument that `omega` proves from the hypotheses, so a statement at the wrong level does not elaborate.

- **Proved**: the presheaves of groups of a point are trivial and its abelian sheaf is zero (`MotivicPoint.lean`; not $a=b$, nor the sheaves of groups and sets); the homotopy sheaves of $\mathbb{G}_m$
  (`Theory/MilnorWitt/MotivicGmValues.lean`).
- **Not proved**: that this is Morel's sheaf of $[S^{a-b}\wedge\mathbb{G}_m^{\wedge b}\wedge V_+,X]$. That rests on the fibrant replacement being the one of the literature (noetherian base of finite Krull
  dimension), on the split cofibre sequence $V_+\to(\mathbb{G}_m\times V)_+\to\mathbb{G}_m\wedge V_+$ behind the kernel formula, and on the comparison of the sites. Nor is the abelian level compared with the set level.
- **Stabilization**: `motivicStab` ($a\geq b+2$, a homomorphism) and `motivicStabSet` ($a\geq b$, a function), on the sections over $\operatorname{Spec}k$ (`MotivicStabilization.lean`,
  `MotivicStabilizationSet.lean`). They suspend first by $S^1$, then by $\mathbb{G}_m$, to a sphere $S^{2M,M}$. **Not proved**: that the result does not depend on $M$ or on the order of the suspensions; that in degree $0$ it agrees with the
  suspension of the groups one degree up. There is no homomorphism out of the level $a=b+1$ as such.
- **`FA1Gm k`**, the symbol $\mathbf{F}^{\mathbb{A}^1}(1)$, is a structure and not a sheaf: a strongly $\mathbb{A}^1$-invariant sheaf of groups (Morel's Definition 7) with a pointed map from $\mathbb{G}_m$ through which every such map factors
  uniquely (`StronglyA1Invariant.lean`). See §8.3 for what a statement with it says. **`FA1GmSmash k n`** is the same on the sheaf of sets $\mathbb{G}_m^{\wedge n}$ (`GmSmashFree.lean`); it stands for Du's $\mathbf{P}_n$.

## 6. Stable motivic homotopy, η, completions and covers

- **Stable sheaf**: `StablePi k s w` is the colimit of $\pi_{s+2n,w+n}(S^{2n,n})$ along the $\mathbb{P}^1$-suspension, from a start where every term is abelian (`Theory/Motivic/MotivicStable.lean`). **Proved**: the suspension map is the
  one that $RE\to\Omega^{2,1}RE'$ induces, followed by $\pi_{a,b}(\Omega^{2,1}Z)\cong\pi_{a+2,b+1}(Z)$ (`MotSpaceFtOn.motivicSuspension_eq_comp_loopsP1PiIso`), and does not depend on the chosen extension
  (`MotivicLiftUnique.lean`). Reading it as the suspension of the literature rests on what `lean/DEFINITIONS.md` §5 rests on.
- **$\operatorname{SH}(S)$** (`Theory/Stable/Motivic/MotivicSpectrum.lean`): `MotSpectrumOn.SH` is the localization of the $S^1\wedge\mathbb{G}_m$-spectra at the maps that induce isomorphisms of all $\pi_{s,w}$. **Proved**: `StablePi`
  is the homotopy sheaf of its sphere (`SH.stablePi_sphere`), and exactly the $\pi_{*,*}$-isomorphisms become isomorphisms (`isIso_toSH_map_iff`). **Not proved**: that this is the $\operatorname{SH}(S)$ of the literature, which rests on the
  stable equivalences of $\mathbb{P}^1$-spectra being the $\pi_{*,*}$-isomorphisms (Jardine, *Motivic symmetric spectra*; not checked at a locator); small hom-sets; the triangulated and monoidal structure;
  $\pi_{s,w}(E)=[\Sigma^{s,w}\mathbb{1},E]$; that the colimit does not depend on its start.
- **η**: `EtaPeriodicPi k m` is the colimit along the suspension followed by $\eta$, where $\eta$ is $x\mapsto\mu^*x-p_1^*x-p_2^*x$ on $\mathbb{G}_m$-loops, $\mu$ and $p_i$ the multiplication and the projections of $\mathbb{G}_m\times\mathbb{G}_m$ (`Theory/Motivic/EtaMotivic.lean`; the route is ours).
  **Proved**: $\eta$ is a natural homomorphism and commutes with the suspension, so it acts on the homotopy sheaves of $\operatorname{SH}(S)$ (`SH.stablePiEta`, `StableEta.lean`); the colimit is that of $\pi_{m+j,j}(\mathbb{1})$ along $\eta$ (`isIso_etaPeriodicPiToEtaColimPi`,
  `EtaPeriodicComparison.lean`). **Not proved**: that this $\eta$ is the multiplication by the Hopf map (up to a sign), and that the colimit is the homotopy sheaf of $\mathbb{1}[\eta^{-1}]$.
- **Completed spheres** (`MotivicCompletion.lean`): `SphereCompletion k ℓ` is an object of $\operatorname{SH}(k)$ with a map from the sphere that has the universal property of the localization at $\mathbb{1}/\ell$;
  `SphereCompletionAtPrimeEta k ℓ` the same at $\ell$ and $\eta$; `CompletedStablePi` its homotopy sheaf. **Proved**: two completions are isomorphic. **Not proved**: that one exists, or that it is the completion of the literature.
  A statement takes every completion as given; without the existence it could be empty.
- **Covers**: `MotSpectrumOn.effectiveCover` (`EffectiveCover.lean`) and `MotSpectrumOn.veryEffectiveCover` (`VeryEffectiveCover.lean`). **Proved** are the lifting properties the construction gives. That they are Voevodsky's effective
  cover and Spitzweck–Østvær's very effective one is argued in the files and not formalized.

## 7. Milnor and Milnor–Witt K-theory

`KM` is Morel's unramified sheaf and not the sheaf of symbols. The reason (`research/lean-k-theory-sheaves.md`): over $\mathbb{F}_2$ the symbol $\{1+t,1+t\}$ is non-zero in $K^M_2(\mathbb{F}_2[t,(1+t)^{-1}])$ but vanishes in
$K^M_2(\mathbb{F}_2(t))$ (proved, `Theory/MilnorWitt/MilnorSymbols.lean`; that it stays non-zero in the sheaf is not formalized).

- **On flat morphisms** (`Theory/MilnorWitt/`): for a field $k$ and an integer $n$, `KM k n` (`MilnorKM.lean`, $0$ for $n<0$) and `KMW k n` (`MilnorWittSheaf.lean`) are the sheaves of unramified classes at the generic points, on the smooth schemes with the
  flat morphisms (`FlatAbSheaf`; Morel's Proposition 1.8, `UnramifiedSheaf.lean`). **Proved**: their sections over $\operatorname{Spec}k$ are $K^M_n(k)$ and $K^{MW}_n(k)$ (`KM.sectionsEquiv`, `KMW.sectionsEquiv`).
- **On all morphisms**, over a perfect field (Morel's Theorem 1.11): `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm` (`Theory/Morel/SmKTheory.lean`). **Proved**: Morel's axioms, with (B5) by a route of our own
  (`MorelTransversalModel.lean`), and that the restriction to the flat morphisms is the sheaf above (`restrictFlatKMSmIso`, `restrictFlatKMWSmIso`). **Not proved**: the uniqueness in Morel's Lemma 1.12.
- **$K^{MW}$ of a ring** (`MilnorWitt.lean`): `MilnorWittK R` by Morel's Definition 2.1, `MilnorWittK.degree R n` its part of degree $n$; the ring is their direct sum (`MilnorWittK.isInternal_degree`, `MilnorWittGrading.lean`, proved). Our residue `milnorWittResidue` and Morel's `morelResidue`
  differ by the sign involution and have the same kernel.
- **$\mathbf{GW}$ and $\mathbf{W}$** (`WittSheaves.lean`): `GW k` and `WittSheaf k` are `KMW` in degrees $0$ and $-1$. **Proved** for $2$ invertible: the sections are TauCeti's Grothendieck–Witt and Witt rings (`GW.sectionsEquiv`, `WittSheaf.sectionsEquiv`). **Not proved**: the same in characteristic 2,
  and that the unramified classes are those with zero second residue in the Witt ring. Over a ring that is not a field, `GWSmOverRing` and `WittSheafSmOverRing` are the sheaves of symmetric complexes of `lean/DEFINITIONS.md` §8, meant for $2$ invertible; that the first is `GWSm` over a perfect field of characteristic $\neq2$
  is the `Prop` `GW00EqGWSm` (`Theory/KTheory/GrothendieckWittSheaf.lean`), neither proved nor assumed.
- **$\mathbf{W}$ in characteristic 2**: `BilinearWittSheaf k` (`Interface/EtaPeriodic.lean`, `SymmetricBilinearWitt.lean`), the Nisnevich sheaf associated to $U\mapsto W(\Gamma(U))$, where $W(R)$ is the group of the invertible symmetric matrices over $R$ up to change of basis, with $[A\oplus B]=[A]+[B]$, modulo the metabolic
  forms. It needs neither a perfect field nor $2$ invertible. **Proved**: $W$ is a functor, $[A]+[-A]=0$, and the rank modulo $2$ is defined on it, so $W(R)\neq0$. **Not proved**: that the sheaf is `WittSheafSm` or `WittSheafSmOverRing` where those are meant, that its sections over a field $F$ are $W(F)$,
  and that over an imperfect field of characteristic 2 it is the unramified Witt sheaf of the source (Röndigs, arXiv 2610.03069v2, Proposition 4.7).
- **`GWtilde k`** (`GWtilde.lean`) is $\operatorname{GW}(k)\times_{k^\times/k^{\times2}}k^\times$, with its exact sequence proved. That it is $[\mathbb{P}^1,\mathbb{P}^1]$ is what the statements say.
- **`kmwToKM`** (`MilnorWittComparison.lean`) is the map $\mathbf{K}^{MW}_n\to\mathbf{K}^M_n$. **Not proved**: that it is an epimorphism of sheaves with kernel $\eta\mathbf{K}^{MW}_{n+1}$.
- **Objects of their own beside `KM`**, in no statement: the sheaf of symbols `KMSymbols`; the symbols up to pointwise vanishing `KMPointwise` (`MilnorPointwise.lean`); improved K-theory after Gabber and Kerz `KMImproved` (`MilnorImproved.lean`). The map
  `kmSymbolsToKM` (`MilnorComparison.lean`) is an isomorphism exactly when `SymbolsLocallyBijective` holds (proved, `isIso_kmSymbolsToKM_iff`). That condition is the Gersten theorem (Kerz 2009, over infinite fields); it and `ImprovedIsUnramified` (Kerz 2010, Proposition 10 (8) with (4)) are neither
  proved nor assumed.

## 8. Quillen and hermitian K-theory

All files are in `Theory/KTheory/`. There is no axiom for the Q-construction or for hermitian K-theory (definitions, not axioms).

- **Quillen K-theory**: `QuillenK E n` $=\pi_{n+1}(BQ(E))$ (`QuillenK.lean`), `KRing R n` for rings (`KRing.lean`). **Not proved**: that $K_0$ is the Grothendieck group (`QuillenK.ZeroIsGrothendieckGroup`, a `Prop`).
- **`GWSheaf k j n`** (`gwSheaf`, `GrothendieckWittHigher.lean`), after Schlichting (arXiv 1209.0848v3): for $n\geq2$ the homotopy groups of the Grothendieck–Witt space; for $n=1$ the group $\pi_2$ of the next space of his spectrum, because that is a commutative
  group by construction; for $n=0$ the Grothendieck–Witt group; for $n<0$ the Witt group $W^{[j-n]}$, by definition. **Proved**: the duality on bounded complexes of vector bundles
  preserves quasi-isomorphisms (`DualQuasiIso.lean`). **Not proved**: that $n=1$ is $\pi_1$ of the space (`GW1Comparison`, a `Prop` in `GrothendieckWittOne.lean`; his Theorem 5.5 with Proposition 5.6, $2$ invertible), and that the negative groups are the Witt groups (his Proposition 6.3). Where $2$ is not invertible
  this is not the sheaf of the literature.
- **`KSpSheaf k n`** is $\mathbf{GW}^2_n$ by definition; that it is symplectic K-theory (arXiv 2507.21029v1, Proposition 2.1) is not proved.
- **Asok and Fasel's sheaves** (`AsokFaselSheaves.lean`): `TprimeSheaf` ($\mathbf{T}'_n$, even $n\geq4$) is the cokernel of $\pi_{n-1}(\operatorname{Sp}_n)\to\pi_{n-1}(\operatorname{Sp}_n/\operatorname{Sp}_{n-2})$ (arXiv 1204.0770, §7), `FSheaf` ($\mathbf{F}_n$, odd $n\geq3$) that of
  $\pi_{n-1}(\operatorname{SL}_n/\operatorname{Sp}_{n-1})\to\pi_{n-1}(\operatorname{SL}_n/\operatorname{SL}_{n-1})$ (arXiv 1209.5631v4, proof of Theorem 4.3.1). So neither needs a map from $\mathbf{GW}$ to Milnor K-theory. For other $n$ they have no meaning. Their description by K-sheaves is not proved.
  `AsokFaselS` ($\mathbf{S}_n$, even $n\geq4$) and `AsokFaselT` ($\mathbf{T}_n$, odd $n\geq3$) are the cokernel of $\pi_{n-1}(\operatorname{SL}_n)\to\pi_{n-1}(\operatorname{SL}_n/\operatorname{SL}_{n-1})$ (`FirstUnstableSheaves.lean`). The source (arXiv 1204.4538v3) defines $\mathbf{S}_n$ by a map
  $\mathbf{K}^{\mathrm{Q}}_n\to\KM_n$ and $\mathbf{T}_n$ as a fibre product; **not proved**: that these are the same sheaves (its Lemmas 3.5 and 3.13 and Theorem 3.14). `SpinOddCokernel` ($\mathbf{D}_m$) and `SpinEvenCokernel` ($\mathbf{D}'_m$) are the same cokernels for $\operatorname{Spin}_{2m-1}\subset\operatorname{Spin}_{2m+1}$ and
  $\operatorname{Spin}_{2m}\subset\operatorname{Spin}_{2m+2}$.
- **Contraction** (`Contraction.lean`): `AbSheaf.contracted F j` is $F_{-j}$, with $F_{-1}(U)=\ker(F(\mathbb{G}_m\times U)\to F(U))$, sheafified. **Not proved**: that this presheaf is a sheaf already, that contraction is exact on strictly $\mathbb{A}^1$-invariant sheaves (on all sheaves it is only left exact), and that for a pointed $\mathbb{A}^1$-connected space and $i\geq1$ the sheaf $\pi_{i+j,j}$ is the $j$-fold contraction of $\pi_i$ (Morel).
- **The unit cokernel** (`IsUnitCokernelFour`): the unit map $\KMW_4\to\GWsh^4_4$ is not constructed. The statement says that the cell is the cokernel of some homomorphism whose contraction is an isomorphism; every such homomorphism is the unit map times a unit of $\GW(k)$, so the cokernel is the same (not proved).
- **$\mathbf{KQ}$** (`HermitianKSpectrum.lean`): `KQ S` is a motivic spectrum from bounded complexes of based free modules on algebraic simplices; based, because a presheaf needs strict functoriality. **Proved**: the presheaves and the structure maps (the product with the Bott
  element). **Not proved**: that it is the $\mathbf{KQ}$ of the literature where $2$ is invertible. Four steps are missing: free and perfect complexes agree Nisnevich locally; the algebraic simplices are an $\mathbb{A}^1$-equivalence; the collapsed space is contractible; the form is the Bott
  element of $\mathbb{P}^1$. `PiF0KQ` and `PiKQ` are the homotopy sheaves of its effective and its very effective cover (`lean/DEFINITIONS.md` §6).

## 9. Realizations

The maps are in `Interface/Maps.lean`, the constructions in `Theory/Realization/`. Each is defined on the sections over the base field.

| Map | Source | Target |
|---|---|---|
| `motivicComplex` | $\pi_{a,b}(S^{p,q})(\mathbb{C})$, $a\geq b+2$ | $\pi_a(S^p)$ |
| `motivicComplexGrp` | the same, $a\geq b+1$ | $\pi_a(S^p)$ |
| `motivicComplexSet` | the same, $a\geq b$, a function | $\pi_a(S^p)$ |
| `motivicComplexSL`, `motivicComplexSp`, `motivicComplexSpin`, `motivicComplexG2` and their `…Grp` | $\pi_{a,b}$ of $\operatorname{SL}_n$, $\operatorname{Sp}_n$, $\operatorname{Spin}_n$, $G_2$ over $\mathbb{C}$, $a\geq b+2$ and $a\geq b+1$ | $\pi_a$ of $\operatorname{SU}(n)$, $\operatorname{Sp}(n/2)$, $\operatorname{SO}(n)$, $G_2$ |
| `motivicReal`, `motivicRealGrp` | over $\mathbb{R}$, $a\geq b+2$ and $a\geq b+1$ | $\pi_{a-b}(S^{p-q})$ |
| `motivicComplexStable` | $\pi_{s,w}(\mathbb{1})(\mathbb{C})$ | $\pi^s_s$ |
| `motivicC2Stable` | $\pi_{s,w}(\mathbb{1})(\mathbb{R})$ | $\pi^{C_2}_{s,w}$ |

- **Construction**: the presheaf of equivariant maps from the complex points to a pointed space is motivically fibrant (proved, `MappingPresheaf.lean`), and the sphere maps to the one of its realization. The real map is the
  $C_2$-equivariant one followed by the fixed points. On the stems the maps come from the terms of the colimit.
- **Split groups**: a section of $G$ has a value in $G(\mathbb{C})$ at each complex point, which goes to the compact group by the unitary factor of the polar decomposition (`GroupTarget`, `GroupRealization.lean`). For $\operatorname{Spin}_n$ and $G_2$ this is the
  factor of a complex orthogonal matrix, which is real (`OrthogonalRetraction.lean`); for $G_2$ it is again an automorphism of the octonions (`isOctonionMul_polar`). The coordinates are a choice: for $\operatorname{Spin}_n$ some in which the form is the sum of the squares, for $G_2$ some in which the division octonions are the real vectors. The target for $\operatorname{Spin}_n$ is $\pi_a(\operatorname{SO}(n))$, so a rule needs $a\geq2$.
- **Proved**: over a field the sections of the sheaf are those of the presheaf (`BaseSections.lean`); the suspensions by $S^1$ and $\mathbb{G}_m$ go to the topological ones, for $C_2$ to the trivial and the sign suspension
  (`c2Val_circle`, `c2Val_sign`), which the stable maps need.
- **Not proved**: that the maps are induced by a realization functor on the unstable or stable homotopy categories, with the signs that the order of the loop coordinates brings; their naturality; that they commute with the stabilizations; that `motivicComplexSet` is `motivicComplex` on the underlying sets; how another choice of coordinates changes the maps of $\operatorname{Spin}_n$ and $G_2$; that $\operatorname{Sp}_{2n}(\mathbb{C})$ and $G_2(\mathbb{C})$ have the homotopy type of their compact groups, and $\operatorname{Spin}_n(\mathbb{C})$ that of the covering of $\operatorname{SO}(n)$; that the maps of $\operatorname{SL}_2$ and $S^{3,2}$ agree. No
  statement about them is proved. A first step to a functor $\operatorname{SH}(\mathbb{R})\to\operatorname{SH}(C_2)$ is in `BettiRealization.lean`, on presheaves only (decision 38 (a) of `research/lean-plan.md`).

- **After completion** (`SpectrumRealization.lean`, `TwoCircleHomotopy.lean`, `CompletedRealization.lean`): a rule that holds "after completion at $p$" is about a map $\pi_{s,w}(\mathbb{S}^\wedge)\to\pi(T)$ with $T$ a completion of the classical or the $C_2$-equivariant sphere. A completion of the topological sphere is a spectrum of spaces with a map from the sphere that gives its homotopy groups after $\otimes\,\mathbb{Z}_p$. The map of the rule is read through the right adjoint of realization: the motivic spectrum $G(T)$, whose spaces are the mapping spaces into the levels of $T$, and every $g$ that some map $u\colon\mathbb{S}^\wedge\to G(T)$ under the sphere induces. The statement says that there is such a $g$ and that each one has the property, for all completions on both sides. The $\pi_{s,w}$ of the $C_2$ sphere so built is the stem `C2StablePi s w` (proved). At $(2,\eta)$ the motivic sphere is completed at $2$ and $\eta$, and the $C_2$ sphere at $2$: $\eta$ is nilpotent on the underlying spectrum and acts by $\pm2$ on the geometric fixed points, so a $C_2$-spectrum on which $\eta$ is invertible has $2$ invertible, and a $2$-complete one is $\eta$-complete (our argument). **Not proved**: that $G$ is right adjoint to a realization functor; that a $u$, or a completion of either sphere, exists; that $g$ is `complexStable` or `c2StableRealization` on the classes from the uncompleted sphere.

## 10. Hypotheses on the base field

In `Interface/Motivic.lean`; for which fields they hold is in `FieldHypotheses.lean`.

- `FiniteCdLevelFour`: $-1$ is a sum of four squares and the cohomological dimension is finite. The paper (arXiv 1906.11670v2) writes $\operatorname{cd}k$ without defining it; the dimension of the absolute Galois group over all primes is our reading.
- `IsLowDimensional`: $\operatorname{cd}k\leq2$, the supremum over all primes (Ormsby–Østvær, arXiv 1310.2970v2, Definition 1.1). At one prime $\ell$ the paper needs only $\operatorname{cd}_\ell k\leq2$; the atlas asks for more.
- `ContainsQuadClosedSubfield`: a subfield in which every element is a square. The paper (arXiv 1507.05152v2, Theorem 5.2.5) does not define "quadratically closed"; fixing it is ours.

## 11. Ext over the Steenrod algebra

`Theory/Steenrod/`, for the pages under `/ext/`; no statement of the atlas uses it. **Proved**, for $t\leq30$ and all $s$: the dimensions of $\operatorname{Ext}$ over the classical Steenrod algebra (`finrank_extA_cmot`), over $\mathbb{C}$ (`nonempty_extC_table_cmot`) and
modulo $\tau$ (`nonempty_extModτ_cmot`; `MotivicBitExt.lean`, `MotivicBitExtMore.lean`). The resolution is output of the program `cmot`, which the kernel checks. These are theorems about Ext: nothing follows from them in Lean about the program, the Adams spectral sequence or the stems.
