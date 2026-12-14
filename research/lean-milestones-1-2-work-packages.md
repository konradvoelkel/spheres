# Lean: milestones 1 and 2 as work packages

> **Status (2026-12-14): a plan, nothing of it is built.** It refines milestones 1 and 2 of
> `lean-placeholder-milestones.md` (the plan; read its status header first) into packages that an agent
> with a fresh context can take one at a time. Decided by Konrad: definitions, not axioms; the sheaves on all
> morphisms are Morel's. Not decided: the order of the milestones, and when building starts. Where this file
> says "mine", the argument is Claude's and not from a source; check it before building on it.

Sources and what was read are in the plan, §5, §7, §8, §9. Milestone 2 was rewritten the same day after
Colliot-Thélène–Hoobler–Kahn's §3 was read (plan §9): packages 2.1 to 2.4 are shorter than first planned.
"Morel" is the manuscript of *𝔸¹-algebraic topology
over a field* (`748029293918976f`); its §1.1, §1.3 and §2.2 were reread for this file (statements and the
structure of the proofs; no proof was checked line by line). Lean signatures below are sketches and were not
compiled.

## 0. Rules for an agent taking a package

1. Read this section, the package, and the files the package names. Do not read the whole plan.
2. Lean lives in `lean/AtlasOfSpheres/`. Build one file with `cd lean && lake build AtlasOfSpheres.<Module>`;
   the first build after `lake exe cache get` is fast, a full `lake build` has about 14,000 jobs. Never dump a
   build log unfiltered.
3. No `axiom`, no `sorry`, no `native_decide`. `#print axioms` of every new theorem must show only
   `propext`, `Classical.choice`, `Quot.sound`. A statement you cannot prove becomes a `def … : Prop` that is
   neither proved nor assumed, and you say so in the report.
4. Never weaken a statement, add a hypothesis or change a definition of this file silently. If the package's
   statement is wrong or unprovable as written, stop and report the exact goal and why.
5. Build on mathlib and TauCeti (`lean/.lake/packages/`), which you only read. The formalized Stacks project
   (`AxiomMath/Stacks`) is for ideas: never import or copy it; assume its code is of low quality. Aim at
   mathlib's level: general statements, small lemmas, docstrings that cite the source with its locator.
6. New files: the standard header of the neighbouring files, lines of at most 100 characters, the module
   added to `lean/AtlasOfSpheres.lean`.
7. A source is cited only at a locator you have read; say in the docstring what is the source's and what is
   ours. An argument of your own is called that. A misprint found on the way is reported, not fixed silently.
8. Checks before a commit: the build of the files touched, `uv run python scripts/sync_lean_stubs.py --check`,
   `uv run python scripts/status_numbers.py` when a placeholder or a count changed, `uv run pytest -q`.
   Commit only your files; never stash, reset, switch branches, push or deploy.
9. Report: what is proved, what is a `Prop` only, what was not done, what you read.

## 1. The route, and where Gabber's lemma enters

Morel builds a sheaf on all morphisms in two layers.

**Layer A (§1.1): from a datum on fields to a sheaf.** An unramified $\mathcal{F}_k$-datum is (D1) a functor
$S$ on the fields of finite type over $k$, (D2) subsets $S(\mathcal{O}_v)\subset S(F)$ for discrete
valuations, (D3) specialization maps $s_v\colon S(\mathcal{O}_v)\to S(\kappa(v))$, with axioms (A1) to (A4).
Lemma 1.12 extends the sheaf on smooth morphisms (ours: on flat ones, `UnramifiedTheory.sheaf`) to all
morphisms: restriction along a smooth divisor by $s_v$ (needs (A4)(i)), along a closed immersion by a flag
of smooth divisors (Lemma 1.13: independent of the flag, by (A4)(ii) and $SL_d=E_d$ over a local ring), along
any $f$ by its graph. No presentation lemma in this layer.

**Layer B (§1.3): (A4) from residues.** For a $\mathbb{Z}$-graded $M_*$ with (D4) (the action of
$\langle u\rangle$, the product with $[u]$, residues $\partial_v^\pi$) and axioms (B0) to (B3), (HA), (B4),
(B5), Theorem 1.46 proves (A1) to (A4). In its proof:

| Step | Uses the presentation lemma |
|---|---|
| Lemmas 1.36, 1.37, 1.38; diagram (1.3); Lemma 1.39; Corollaries 1.40, 1.41 | no |
| Lemma 1.43: for $X$ local of dimension 2, the map (1.7) is onto | **yes** (reduces to $(\mathbb{A}^1_U)_z$) |
| Lemma 1.45: $H^2_z$ by a smooth divisor; invariance under étale maps | no (uses 1.43, (B5)) |
| Lemma 1.47: the sign $\langle-1\rangle$ between two divisors | no; étale coordinates at $z$ |
| Theorem 1.46, (A4)(i) and (ii) | no (uses 1.43 to 1.47); Remark 1.17 for infinite $\kappa(z)$ |

**For Milnor–Witt K-theory (§2.2):** (B0) to (B2) "clear", (B3) is Lemma 2.19, (HA)(i) is Theorem 2.24,
(B4) is Theorem 2.27 (with Lemma 2.28), (B5) is Lemma 2.29 with Theorem 2.30 and Lemma 2.31. **(B5) uses
the presentation lemma twice** (Lemma 2.29; the hypothesis of Lemma 2.31). Milnor K-theory then follows as
the quotient by $\eta$ (Lemma 2.32, Example 2.33); Lemma 2.35 gives kernels and images.

So milestone 1 is everything without the lemma, milestone 2 the lemma and what needs it. Against §2 of the
plan this moves (B4) for Milnor–Witt K-theory into milestone 1 and (B5) for both theories into milestone 2;
the placeholders removed per milestone are unchanged. Strong $\mathbb{A}^1$-invariance (Theorem 1.27, (A5),
(A6), Corollary 1.42) is **not** needed for the definitions and is in no package.

**What the applications need of the lemma (mine).** All three uses are for $X=\operatorname{Spec}A$ local of
dimension 2 and need only this statement about rings:

> (G) Let $A$ be the local ring of a smooth $k$-scheme at a point $z$, of dimension 2, and
> $I\subset A$ a nonzero proper ideal. Then there are a discrete valuation ring $R$, essentially smooth over
> $k$, a prime $q$ of $R[T]$ and a local homomorphism $B:=R[T]_q\to A$ that is essentially étale, an
> isomorphism on residue fields, and such that $B\to A/I$ is surjective.

From (G): every height-one prime $\mathfrak p\supseteq I$ of $A$ is $\mathfrak{p}_0A$ for
$\mathfrak{p}_0=\mathfrak{p}\cap B$, with the same residue field and ramification index 1, and it is the
only prime of $A$ over $\mathfrak p_0$ (an étale local algebra over $B/\mathfrak p_0$ with a quotient
isomorphic to $B/\mathfrak p_0$ is $B/\mathfrak p_0$). That is all Lemmas 1.43, 2.29 and 2.31 use. (G)
follows from Colliot-Thélène–Hoobler–Kahn's Theorem 3.1.1 by localizing at $z$ (plan §9): $R$ is the local
ring of $\mathbb{A}^{d-1}$ at $\psi(z)$, which has dimension 1 because $Z$ is finite over
$\mathbb{A}^{d-1}$. Morel's local "$Y$ finite over $S$" is not needed, and whether his Lemma 15 holds as
printed is not settled.

## 2. What exists (read these before writing anything)

| File in `lean/AtlasOfSpheres/` | What it has |
|---|---|
| `UnramifiedSheaf.lean` | `UnramifiedTheory` ((D1), (D2), the flat part of (A1), (A2)); `sections`, `sheaf : FlatAbSheaf k`, `sectionsEquiv` |
| `MilnorUnramified.lean`, `MilnorSheaf.lean`, `MilnorKM.lean` | unramified Milnor K-theory; `KM k n : FlatAbSheaf k`; the site `SmFlat`, `smFlatNisnevichTopology` |
| `MilnorSpecialization.lean` | `specializationAt`, `valueAt`, `restrictionToGenericPoints`: the first step of Lemma 1.12, for Milnor K-theory only |
| `MilnorWitt.lean`, `MilnorWittGrading.lean` | `MilnorWittK R`, `sym`, `eta`, `form`, `eps`, `degree R n`; the grading |
| `MilnorWittResidue.lean` | `qInt` ($n_\epsilon$), `milnorWittResidue`, `milnorWittSpecialization` (Theorem 2.15), Lemma 2.19 (`milnorWittResidue_map_algebraMap`), `milnorWittUnramified` |
| `MilnorWittSheaf.lean`, `WittSheaves.lean` | `milnorWittTheory n`, `KMW k n`, `GW k`, `WittSheaf k` (all `FlatAbSheaf k`) |
| `MilnorWittToMilnor.lean`, `MilnorWittComparison.lean` | `toMilnor` (kernel generated by $\eta$), `toMilnor_milnorWittResidue`, `kmwToKM` |
| `SmoothNisnevich.lean`, `MilnorComparison.lean` | `SmSite S`, `smNisnevichTopology`, `AbSheaf k`; `AbSheaf.restrictFlat : AbSheaf k ⥤ FlatAbSheaf k` |
| `Core.lean` | the placeholders (`axiom`s); the generated statements in `Unstable/`, `MotivicStable/`, `EtaPeriodic/` use them |

TauCeti (`lean/.lake/packages/TauCeti/TauCeti/`), checked to exist:

- `RingTheory/MilnorK/`: `Residue.lean` (`milnorResidue`, `milnorSpecialization`), `Ramification.lean`,
  `TotalResidue.lean` (`totalResidue`, `ker_totalResidue`, finiteness of the support), `RatFunc.lean`
  (`ratFuncResidue`, `leadingCoeffSpecialization`, `map_ratFunc_C_injective`),
  `PolynomialFiltration/GradedPiece.lean` (`polynomialFiltrationGradedEquiv`).
- `AlgebraicGeometry/AffineSpace/NoetherNormalization.lean`: `exists_linear_normalization` (infinite field:
  a linear projection of a closed subscheme of affine space that is finite and surjective).
- `AlgebraicGeometry/Morphisms/Smooth/EtaleCoordinates.lean`: `Smooth.exists_etale_affineSpace`.
- `AlgebraicGeometry/Morphisms/Smooth/Regular.lean`: `isRegularLocalRing_stalk_of_smooth`;
  `RingTheory/RegularLocalRing/` (quotients, regular systems of parameters).
- `AlgebraicGeometry/Sites/Nisnevich/`: `ElementaryDistinguishedSquare`,
  `isNisnevichCovering_iff_henselization`.
- `RingTheory/Flat/LocalCriterion.lean`; `RepresentationTheory/Homological/ContCohomology/`
  `CohomologicalDimension/Basic.lean` (`cohomologicalDimension`), `FieldTheory/Galois/AbsoluteGaloisGroup/`;
  `LinearAlgebra/QuadraticForm/Witt/Ring.lean` (`WittGrothendieckRing`, `WittRing`, characteristic not 2).

Not found in either library: Brown-style generation of $SL_d$ of a local ring by elementary matrices,
Milnor's exact sequence for $F(T)$ as one statement, anything of §1.3.

## 3. Milestone 1: fields, and Morel's theorem up to the presentation lemma

Removes `ContainsQuadClosedSubfield`, `FiniteCdLevelFour`, `GWtilde`. Ends with the sheaves on all
morphisms as functions of two hypotheses, `Prop`s: (B5) and the surjectivity of Lemma 1.43.

Order: 1.1 to 1.3 are independent of everything. 1.4 → 1.5 → 1.6. 1.7 → 1.8, 1.9 → 1.10 → 1.11.
1.6 and 1.11 meet in 1.12. Sizes: S about a day of an agent, M two or three, L a week; they are estimates.

### 1.1 `ContainsQuadClosedSubfield` (S)

- **Statement.** `def ContainsQuadClosedSubfield (k) [Field k] : Prop := ∃ K : Subfield k, ∀ x : K, IsSquare x`
  in `Core.lean`, replacing the axiom. Used by `aww_z24_line` (Asok–Wickelgren–Williams, Corollary 5.2.7).
- **Read first:** how that source defines "quadratically closed" (every element a square; confirm).
- **Also prove** (new file `FieldHypotheses.lean`): it holds for an algebraically closed field and for
  `ℂ`; it fails for `ℝ` and `ℚ`.
- **Done when** the audit no longer lists the axiom, and the status numbers are regenerated.

### 1.2 `FiniteCdLevelFour` (S to M)

- **Read first:** Ormsby–Röndigs 2020, the hypothesis of Corollary 4.9 and Theorem 4.8: which cohomological
  dimension (of the absolute Galois group, at 2 or at all primes), and "sum of four squares" exactly.
- **Statement.** `−1` is a sum of four squares (mathlib: `IsSumSq`, or four explicit squares) and the
  cohomological dimension of `AbsoluteGaloisGroup k` (TauCeti's `cohomologicalDimension`, or `…At 2`) is
  finite. Used by `or_eta_periodic_witt`.
- **Also prove:** it holds for `ℂ` and for an algebraically closed field; it fails for `ℝ`.
- **Trap:** TauCeti's notion is for profinite groups with their topology; use its absolute Galois group, do
  not build one.

### 1.3 `GWtilde` (M)

- **Read first:** Morel ms, Theorems 6.35, 6.36 and Remark 6.37 (cited by the atlas entry
  `pi_2_1_of_s_2_1_sections`); Cazanave 2012, Theorem 3.7, Corollary 3.11, Theorem 3.24.
- **Statement.** The fibre product $GW(k)\times_{k^\times/k^{\times2}}k^\times$ with its group structure, on
  `MilnorWittK.degree k 0` (the decided `GW`, every characteristic). Needs the rank and the discriminant
  $K^{MW}_0(k)\to k^\times/k^{\times2}$, $\langle u\rangle\mapsto u$; `MilnorWittForms.lean` (Morel's
  Lemmas 2.9 and 2.10) has the presentation of $K^{MW}_0$ to define it from.
- **Open, report before building:** the axiom has `[CommRing k]` and the type `Type`; whether the fibre
  product is over $k^\times/k^{\times2}$ or over $\mathbb{Z}\oplus k^\times/k^{\times2}$ (the atlas note
  names the second) and whether the two agree; which group law the entry means.

### 1.4 The graded datum: (D4) and (B0) to (B3) (M)

- **New file** `MorelDatum.lean`. A structure `ResidueTheory` (name free): for every field `F` (in one
  universe, as in `UnramifiedTheory`) a $\mathbb{Z}$-graded abelian group `M F n`, functorial; the action
  of `Fˣ` by $\langle u\rangle$ trivial on squares; `bracket : Fˣ → M F (n-1) →+ M F n`; for a valuation
  `v : Valuation F ℤᵐ⁰` and `t` with `v.ord t = 1` a residue `M F n →+ M (κ v) (n-1)`, surjective; the
  axioms (B0), (B2), (B3) as fields of the structure. (B1), the finiteness of the support on a smooth
  domain, as a `Prop`-valued field in the form TauCeti's `finite_setOf_milnorResidue_ne_zero` has.
- **Prove** Lemma 1.36 (each degree is an `UnramifiedTheory`) and Lemma 1.37 ($s^\pi_v$ on
  $M(\mathcal{O}_v)$ does not depend on $\pi$).
- **Instances:** Milnor–Witt K-theory from `MilnorWittResidue.lean` (all of (B0) to (B3) should be there;
  (B3) is `milnorWittResidue_map_algebraMap`), Milnor K-theory from TauCeti (`Residue.lean`,
  `Ramification.lean`) with $\langle u\rangle=1$.
- **Trap:** Morel's residue is surjective and "graded of degree −1" for all `n : ℤ`; ours for
  $K^{MW}$ is one ring map on the whole algebra. Keep that as the instance's source, not as the structure.

### 1.5 (HA) for Milnor K-theory: Milnor's exact sequence (M)

- **Statement.** For a field $F$ and every $n$:
  $0\to K^M_n(F)\to K^M_n(F(T))\to\bigoplus_P K^M_{n-1}(F[T]/P)\to0$ is exact, $P$ over the monic
  irreducible polynomials; and (HA)(ii), $\partial_{(T)}(\{T\}\alpha)=\alpha$.
- **Build on** TauCeti's `RatFunc.lean` and `PolynomialFiltration/`: injectivity is
  `map_ratFunc_C_injective`; the graded pieces of the filtration by degree are
  `polynomialFiltrationGradedEquiv`; what is missing is the assembly by induction on the degree.
- **Idea to imitate, not copy:** Stacks, `Chow/MilnorNorm/MilnorExactSequence.lean`
  (`ker_milnorKTotalResidue`, `milnorKTotalResidue_surjective`).
- **Belongs in TauCeti's style**: state it for `MilnorK`, no atlas notions.

### 1.6 (HA) and (B4) for Milnor–Witt K-theory (L, the largest package; split in two agents)

- **Read first, in full:** Morel ms, Theorem 2.24 with Lemma 2.25 (the sequence for $F(T)$, by the
  filtration $L_d$), then Theorem 2.27 with Lemma 2.28 ((B4), by induction on the degree of $P$).
- **1.6a** Theorem 2.24: the split short exact sequence of $K^{MW}_*(F)$-modules. In negative degrees it
  is a statement about Witt groups (Remark 2.26).
- **1.6b** Theorem 2.27: for $v$ on $F$, $P\in\mathcal{O}_v[T]$ primitive irreducible and $Q$ monic
  irreducible over $\kappa(v)$, the map $\partial^{\pi,P}_Q$ of diagram (2.5) is zero when
  $Q\notin D_P$, and $-\langle-\overline{P'/Q'}\rangle\,\partial^Q_Q$-like when the local ring of $D_P$ at
  $Q$ is a discrete valuation ring with uniformizer $\pi$. **Copy the formula from the manuscript, p. 77
  onwards; the line above is a reminder, not the statement.**
- **For Milnor K-theory:** deduce both from `toMilnor` (`toMilnor_milnorWittResidue`), as Morel does
  (Lemma 2.32 with $R_*=(\eta)$), unless 1.5 already gives (HA).
- **Done when** both theories are instances of a structure `ResidueTheory.HA_B4` (or two `Prop`s proved).

### 1.7 Dimension-two local rings: the complex (M)

- **New file** `MorelLocalComplex.lean`. For a regular local ring $A$ of dimension 2 that is an essentially
  smooth $k$-algebra (mathlib: `Algebra.EssFiniteType`, `Algebra.FormallySmooth`; TauCeti's regular local
  rings), with fraction field $F$: the height-one primes, their valuations, $H^1_y:=M(F)/M(\mathcal O_y)$,
  $M(A):=\bigcap_y M(\mathcal{O}_y)$, the sum of residues, $H^2_z$ as its cokernel, the sequence (1.5), the
  map (1.7) for a height-one prime $y_0=(\pi_0)$ with $A/\pi_0$ regular.
- **Phrase everything with rings** (mine): Morel's "local smooth $k$-scheme of dimension 2" is
  $\operatorname{Spec}A$; nothing in §1.3 needs a scheme. $A$ is a unique factorization domain, so
  height-one primes are principal.
- **State as `Prop`s** on a `ResidueTheory`: `Lemma143 M` (the map (1.7) is onto for every such $A$,
  $y_0$) and `B5 M` (Morel's (B5): the kernel of (1.7) is $M_{*-1}(\mathcal{O}_{y_0,z})$).

### 1.8 Lemmas 1.38 to 1.41, and 1.43 for $(\mathbb{A}^1_U)_z$ (M)

- From (HA) and (B4): Lemma 1.38 ((A1)(ii), (A3)), the diagram (1.3), Lemma 1.39, Corollary 1.40 (the
  complex of the localization of $\mathbb{A}^1_{\mathcal{O}_v}$ at a closed point of the special fibre),
  Corollary 1.41 ((A2')), and the first paragraph of the proof of Lemma 1.43: `Lemma143` holds when
  $A=(R[T])_q$ for a discrete valuation ring $R$.
- **Read first:** ms pp. 49 to 55.

### 1.9 The datum with specializations: (D3), (A3), (A4) (S)

- **Extend** `UnramifiedTheory` to a structure `UnramifiedDatum` (Definition 1.9): `specialization` on the
  unramified classes, (A3)(i), (A3)(ii), and (A4)(i), (A4)(ii) in the ring form of 1.7. Lemma 1.37 of
  package 1.4 gives (D3) for a `ResidueTheory`.
- **Prove** that sections over a smooth scheme specialize: generalize `specializationAt`, `valueAt` of
  `MilnorSpecialization.lean` from Milnor K-theory to any `UnramifiedDatum` (the proofs there use only
  what the structure has; check, and move them).

### 1.10 Lemma 1.13: independence of the flag (M)

- **Statement.** For a regular local ring $A$ of dimension $d$ (essentially smooth) and two regular
  systems of parameters, the two compositions $S(A)\to S(\kappa)$ of specializations agree.
- **Route (Morel, pp. 26 to 28):** $d=2$ is (A4)(ii); transpositions of neighbours by the case $d=2$;
  two systems differ by a matrix in $GL_d(A)$; units do not change the flag, so $SL_d(A)$;
  $SL_d(A)=E_d(A)$ for a local ring; an elementary operation $x_1\mapsto x_1+ax_2$ does not change the flag.
- **Sub-lemma for mathlib:** $SL_d$ of a local ring is generated by transvections (mathlib has
  `Matrix.TransvectionStruct` and the statement over fields). State and prove it on its own.

### 1.11 Lemma 1.12: the sheaf on all morphisms (L; split in two agents)

- **1.11a** Restriction along a closed immersion of smooth $k$-schemes: locally a flag of smooth divisors
  exists (EGA IV 17.12.2; check TauCeti's `Smooth` and `RegularLocalRing/Quotient.lean` for it, else it is
  a sub-package), the local maps agree on overlaps by 1.10, glue.
- **1.11b** $s(f):=s(\Gamma_f)\circ s(\mathrm{pr}_X)$ for any $f\colon Y\to X$; compatibility of $s(i)$
  with smooth base change; functoriality (ms p. 28 to 29); the presheaf on `SmSite (Spec k)`; it is a
  Nisnevich sheaf because the sheaf condition involves étale maps only, where it is the flat sheaf.
- **Result.** `UnramifiedDatum.sheafSm (T) : AbSheaf k` with
  `AbSheaf.restrictFlat (T.sheafSm) ≅ T.sheaf k`.
- **Trap:** Morel's $\mathrm{Sm}_k$ is smooth separated of finite type; our `SmSite` may be larger. Report
  what hypotheses the construction needed; do not shrink `SmSite`.

### 1.12 Theorem 1.46 modulo two hypotheses (M)

- **Statement.** For a `ResidueTheory` with (HA), (B4): `Lemma143 M → B5 M → ` (A4) holds, so every degree
  is an `UnramifiedDatum`. Route: Lemma 1.45 (both parts), Lemma 1.47, then the proof of Theorem 1.46 (ms
  pp. 56 to 59). Lemma 1.47 needs étale coordinates at $z$: a Nisnevich neighbourhood of $z$ étale over
  $(\mathbb{A}^2_{\kappa(z)})_0$ carrying $(\pi_0,\pi_1)$ to the coordinates.
- **The transversality step** ("choose $y_2$ transversal to $y_0$ and $y_1$") is where Morel assumes
  $\kappa(z)$ infinite and cites Remark 1.17. Keep `Infinite (ResidueField A)` as a hypothesis here; its
  removal is package 2.6.
- **End of milestone 1:** `KMWSm' k n`, `KMSm' k n : AbSheaf k` as functions of the two hypotheses (and of
  the infinite residue fields), with their restriction to the flat site. The axioms `KMSm` etc. stay.

## 4. Milestone 2: the presentation lemma; the sheaves on all morphisms

Removes `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm`.

Order: 2.1 and 2.3 are independent of everything; 2.2 uses 2.1's statement; 2.4 needs 2.1 to 2.3.
2.5 needs 2.4 and 1.7, 1.8. 2.6 is a reading task that should be done **first**. 2.7 needs all.

### 2.1 Finiteness for all linear projections outside a closed set (S to M)

- **Statement (Colliot-Thélène–Hoobler–Kahn, Lemma 3.3.1; read).** $k$ infinite, $Z\subset\mathbb{A}^N_k$
  closed of dimension $\le d-1$. There is a non-zero polynomial $a$ in the entries of a
  $(d-1)\times N$ matrix such that every matrix $C$ over $k$ with $a(C)\ne0$ gives a linear map
  $\psi_C\colon\mathbb{A}^N\to\mathbb{A}^{d-1}$ with $\psi_C|_Z$ finite.
- **Route (the source's, half a page):** over the function field of the space of matrices each coordinate
  $x_i$ satisfies an algebraic relation with the generic linear forms; a shear makes it integral; $a$ is the
  product of the leading coefficients.
- **Build on** TauCeti, `RingTheory/NoetherNormalization.lean` (`finite_aeval_shear`,
  `exists_linear_normalization`): it gives one matrix, and only when $\dim Z=d-1$. Check first whether its
  proof already yields "all matrices outside a hypersurface"; if so this package is a corollary there.
- **Why the open set:** package 2.2 needs the same $\psi$ to satisfy a second condition.

### 2.2 Étale coordinates at a closed point with prescribed values (M)

- **Statement (ours).** $k$ infinite, $X=\operatorname{Spec}A\subset\mathbb{A}^N_k$ smooth of dimension
  $d$, $s\in X$ a closed point with $\kappa(s)/k$ separable, $T\subset X$ a finite set of closed points not
  containing $s$, and a non-zero polynomial $a$ as in 2.1. Then there are a matrix $C$ with $a(C)\ne0$ and
  $\upsilon\in A$ such that $\varphi=(\psi_C,\upsilon)\colon X\to\mathbb{A}^d_k$ is étale at $s$, induces an
  isomorphism $\kappa(\varphi(s))\cong\kappa(s)$, and $\varphi(y)\ne\varphi(s)$ for $y\in T$.
- **Route:** the differentials of the coordinates span $\Omega_{A/k}\otimes\kappa(s)$, of dimension $d$;
  "the $d-1$ forms $d\psi_C$ are independent at $s$" is the non-vanishing of a polynomial over $\kappa(s)$
  in $C$, so it and $a$ have a common non-zero over the infinite $k$. Then $\upsilon$ by the Chinese
  remainder theorem in $A$: modulo $\mathfrak{m}_s^2$ a primitive element of $\kappa(s)/\kappa(\psi(s))$
  plus an element of $\mathfrak{m}_s$ whose differential completes $d\psi_C$ (separability makes
  $\mathfrak{m}_s/\mathfrak{m}_s^2\to\Omega\otimes\kappa(s)$ injective); modulo $\mathfrak{m}_y$, $y\in T$, a
  constant of $k$ whose image differs.
- **Needs:** étale at a point from independent differentials between smooth schemes of the same dimension.
  Look in mathlib (`RingTheory/Unramified/LocalStructure.lean`, `RingTheory/Smooth/`) and TauCeti
  (`Morphisms/Smooth/EtaleCoordinates.lean`) for the pointwise criterion before proving one.
- **Trap:** the order of choices. $T$ is the rest of the fibre $\psi_C^{-1}(\psi_C(s))\cap Z$, so it depends
  on $C$: choose $C$ first, then $T$, then $\upsilon$. State the lemma in two parts accordingly.

### 2.3 A section of an étale local algebra (S)

- **Statement:** a local ring $B'$ that is a localization of an étale algebra over a local domain $B_0$ and
  has a quotient isomorphic to $B_0$ (as a $B_0$-algebra) equals $B_0$. Used after (G) for "the only prime
  above $\mathfrak{p}_0$".
- **Route:** the kernel of an étale algebra onto its base is generated by an idempotent; a local ring has
  only the trivial ones.

### 2.4 The local presentation statement (G) (M)

- **Statement:** (G) of §1 for $k$ infinite and perfect, for every point $z$ and every dimension of $A$
  (the applications use dimension 2). Also the open form: the conclusion holds on a neighbourhood of
  $\varphi(s)$.
- **Route (Colliot-Thélène–Hoobler–Kahn, Lemmas 3.2.1 and 3.5.1, at one point):** choose a closed point
  $s\in\overline{\{z\}}$ and an affine smooth $X\ni s$ in $\mathbb{A}^N$ with $Z\subset X$ closed inducing
  $I$ at $z$. By 2.1 and 2.2, $\psi|_Z$ is finite, so $\varphi|_Z$ is finite and
  $M:=(\varphi_*\mathcal{O}_Z)_q$ is a finite module over $\mathcal{O}_q$, $q=\varphi(s)$. Modulo
  $\mathfrak{m}_q$ it is the fibre of $Z$ over $q$, which is supported at $s$ and is a quotient of
  $\mathcal{O}_{X,s}/\mathfrak{m}_q=\kappa(s)=\kappa(q)$. Nakayama: $\mathcal{O}_q\to M$ is onto, and onto
  on a neighbourhood $W$ of $q$, so $Z\cap\varphi^{-1}(W)\to W$ is a closed immersion. The point $z$ lies in
  $\varphi^{-1}(W)$ and in the étale locus because both are open and contain $s$; localize at $z$.
- **Then** $R=\mathcal{O}_{\mathbb{A}^{d-1},\psi(z)}$ has dimension $\dim A-1$ since $\kappa(z)$ is finite
  over $\kappa(\psi(z))$; with 2.3, the corollary on the primes over $I$ (§1, after (G)).
- **Not needed for this route:** the dimensions of incidence varieties, Chevalley's theorem and the descent
  from the algebraic closure (the source's Lemmas 3.4.1 to 3.4.3), fibrations into curves, Zariski's main
  theorem, Česnavičius's Lemma 6.3. If the route fails, the source's own proof (plan §9) is the fallback;
  it needs those.

### 2.5 Lemma 1.43, and (B5) for Milnor–Witt K-theory (L)

- **Lemma 1.43** from (G) and package 1.8: an element supported on $y_1,\dots,y_r$ comes from
  $M(K(T))$ by the commutative square of ms p. 55.
- **(B5):** read ms pp. 81 to 83 in full first (Lemma 2.29, Theorem 2.30, Lemma 2.31, and the text
  between, which was only skimmed for this plan). Lemma 2.31 is the computational heart: a symbol in
  $K^{MW}_n(F)$ whose factors are supported on $Y$ is, modulo unramified classes, the image of a symbol of
  $K^{MW}_n(E(T))$.
- **Milnor K-theory:** by `toMilnor`, as in 1.6; or directly, where the classical argument is shorter.
  Lemma 2.35 (kernels and images inherit the axioms) is only needed if a third theory is wanted.

### 2.6 Finite fields: a reading task with a decision (S; do first)

- **Question.** The statements are over every perfect field, finite ones included, and 2.1 to 2.4 need an
  infinite field. Morel removes finite residue fields by Remark 1.17: if $S(F)\to S(F(T))$ is injective, the
  axioms may be checked after base change to $k(T)$. Check line by line: (a) which axioms the remark covers
  ((A4) is an equality and an inclusion of subsets); (b) that 2.2 and 2.4 hold for the points that occur
  over the **imperfect** field $k(T)$: they are base changes of points over $k$, whose residue fields
  $\kappa(z)(T)$ are separable over $k(T)$ (mine; check), while the source's Theorem 3.1.1 asks only for an
  infinite field; (c) that our `UnramifiedTheory` and `ResidueTheory` make sense over $k(T)$ without change.
- **If it holds:** 1.12 loses `Infinite (ResidueField A)` by a base-change lemma, and 2.4 is stated with
  "$\kappa(s)/k$ separable" instead of "$k$ perfect". **If not:** Hogadi–Kulkarni's theorem (arXiv
  1612.09393, Theorem 1.1) becomes a package of its own, larger than 2.1 to 2.4 together; report to Konrad
  before starting it.

### 2.7 The definitions, and the statements (M)

- `KMWSm k n := (milnorWittDatum k n).sheafSm` for a field `k`, `KMSm` likewise, `GWSm := KMWSm 0`,
  `WittSheafSm := KMWSm (-1)` (the pattern decided on 2026-12-11), with
  `restrictFlat (KMWSm k n) ≅ KMW k n` and the same for the other three.
- **The axioms have `[CommRing k]`**, because two statements are over `IntLocalization r`
  ($\mathbb{Z}_{(r)}$): `motivic_stable_pi_0_0_spec_z_p` and `rondigs_z_p_witt_line`, both about sections
  over the base only. Morel's construction is over a field. Plan §2, milestone 2, step 4: these two are
  rendered with the unramified sheaf on flat morphisms over a Dedekind base. That needs
  `UnramifiedTheory.sheaf` over a Dedekind base and a change of the generator
  (`scripts/sync_lean_stubs.py`); **the choice of what the atlas statement means over $\mathbb{Z}_{(r)}$ is
  Konrad's**, so present the rendering before changing the generator.
- **Done when** the four axioms are gone from `Core.lean`, the audit shows the 11 statements free of them,
  `STATUS.md` numbers are regenerated, and `CHANGELOG.md` has the entry.

## 5. What is not known yet

- The proofs of Theorem 2.24 (ms p. 73), Theorem 2.27 (p. 77) and of pp. 81 to 83 were not read line by
  line; their sizes (1.6, 2.5) are the least certain.
- The route of 2.2 and 2.4 is ours, assembled from Colliot-Thélène–Hoobler–Kahn's proof (read) and not
  checked in Lean. Gabber's paper of 1994 is not in the library and is not needed.
- Whether TauCeti has the local flag of smooth divisors of a closed immersion (1.11a) and enough of
  "essentially smooth" for 1.7 was not checked beyond the file names in §2.
- (G) and its consequences are an argument of this file, not checked in Lean and not from a source.
