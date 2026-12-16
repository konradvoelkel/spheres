# Lean: milestones 1 and 2 as work packages

> **Status: built (2026-12-14 and 2026-12-15); archived 2026-12-16.** It refines milestones 1 and 2 of
> `lean-placeholder-milestones.md` (the plan; read its status header first) into packages that an agent
> with a fresh context can take one at a time. Decided by Konrad: definitions, not axioms; the sheaves on all
> morphisms are Morel's. **Milestone 1 (§3) was built on 2026-12-14**, and milestone 2 (§4) on the same day, except the two statements over ℤ_(r). Where this file
> says "mine", the argument is Claude's and not from a source; check it before building on it.
> Since 2026-12-16 Milnor K-theory is an instance of the general theory: `MilnorSections`,
> `MilnorNisnevich`, `MilnorSheaf` and `MilnorSpecialization` are gone; what they had is in `CodimOnePoints`, `SmFlatSite`, `UnramifiedSheaf` and
> `MorelSpecializationSections`, and `KM k n` is `(milnorTheory n).sheaf k`, the same sheaf.

Sources and what was read are in the plan, §5, §7, §8, §9. Milestone 2 was rewritten the same day after
Colliot-Thélène–Hoobler–Kahn's §3 was read (plan §9): packages 2.1 to 2.4 are shorter than first planned.
"Morel" is the manuscript of *𝔸¹-algebraic topology over a field* (`748029293918976f`); its §1.1, §1.3 and
§2.2 were reread for this file. The file was then checked by reading, without writing Lean (§5 says what
was checked and what was not). Lean signatures below are sketches and were not compiled.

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
7. Morel's manuscript: the text extract (`morel_ms.txt` in the literature cache) is for finding places only;
   it drops $\epsilon$, overlines and indices. Read every formula on the page image. A source is cited only
   at a locator you have read; say in the docstring what is the source's and what is
   ours. An argument of your own is called that. A misprint found on the way is reported, not fixed silently.
8. Checks before a commit: the build of the files touched, `uv run python scripts/sync_lean_stubs.py --check`,
   `uv run python scripts/status_numbers.py` when a placeholder or a count changed, `uv run pytest -q`.
   Commit only your files; never stash, reset, switch branches, push or deploy.
9. Report: what is proved, what is a `Prop` only, what was not done, what you read.

### 0.1 The prompt for an agent

One text for every package; fill in the number. The paths it names in words (the literature cache, the
clone of the Stacks formalization) are in the local notes of the machine. The model is chosen when the
agent is started, not by the prompt. Start with a small independent package (1.1) before 1.6b, 1.11 or 2.5.

```text
Your task is package <NUMBER> of research/archive/lean-milestones-1-2-work-packages.md in this repository (the
"Atlas of Spheres"). Do that one package and nothing else.

Background. The atlas records homotopy groups of spheres with their sources, and each entry has a Lean
statement in lean/AtlasOfSpheres/ (Lean 4 on mathlib and TauCeti). Some statements still rest on
placeholders: axioms in lean/AtlasOfSpheres/Core.lean that stand for objects nobody has defined yet. The
plan replaces them by real definitions, cut into packages. The site shows a statement as "proved in Lean"
only when it is free of axioms and sorry, so a silently weakened statement or a hidden assumption would make
the atlas claim something false. A precise report of where you got stuck is a good result; a statement bent
until it compiles is not.

Read first, in this order:
1. §0 of the work-package file (nine rules; they bind you).
2. Your package, and the packages it says it needs (their statements only).
3. The rows of §2 that your package names, then the Lean files and library files themselves. The names in
   §2 were listed by a reader and not all re-checked: open the file before you rely on a name.
Do not read the rest of the plan unless your package points there.

What you should know before you start:
- The Lean signatures in the file are sketches and were never compiled. The mathematical statement is what
  counts; the Lean form is yours to get right.
- Where the file says "ours" or "mine", the route is an argument of the plan's author, checked by reading
  but not in Lean. If a step of such a route fails, stop and report the exact goal and why. Do not repair
  it by adding a hypothesis or changing a definition.
- Sources are in the literature cache, folder refs/: morel_ms.pdf and morel_ms.txt (Morel's manuscript; the
  text file drops every epsilon, overline and index, so use it to find a place and read the formula on the
  PDF page; PDF page = printed page), cthk_bloch_ogus_gabber.txt (Colliot-Thélène–Hoobler–Kahn). Cite a
  source only at a locator you have read yourself.
- The formalized Stacks project is cloned on the larger disk (caches/axiom-stacks/src). Read it for ideas
  only: never import, copy or build it, and assume its code is of low quality. Ours aims at mathlib's level.
- lean/.lake/packages/ (mathlib, TauCeti) is read-only.

Working rules for this checkout:
- Other agents work in the same checkout. Commit each step as soon as its checks pass, only the files you
  changed, on the current branch. Never stash, reset, switch branches, push or deploy.
- Build single modules: cd lean && lake build AtlasOfSpheres.<Module>. A full lake build has about 14,000
  jobs; run it once at the end, in the background. Build and check logs are gigabytes: filter them (tail,
  grep for "error"), never write them out whole. Do not run ./check.sh.
- Before a commit: the build of the modules touched; #print axioms of every new theorem shows only propext,
  Classical.choice, Quot.sound; uv run python scripts/sync_lean_stubs.py --check; uv run pytest -q. If a
  placeholder or a count changed: uv run python scripts/status_numbers.py, and STATUS.md in the same commit.
- Documents: a finished item leaves TODO.md; an important change gets a dated line in CHANGELOG.md. Do not
  edit the plan files except to correct a statement you found wrong, and say so in the report.
- A misprint in a source is reported, not fixed silently and not entered into the atlas data.

Done means: the package's "Statement" (or its "Done when") holds in Lean without axiom, sorry or
native_decide, the checks above pass, and the work is committed. If you cannot get there, a smaller true
result plus the open part stated as a `def … : Prop` (neither proved nor assumed) is acceptable, as long as
the report says exactly which is which.

Report, in this order: the commit hashes; what is proved (Lean names); what is only a Prop; what is not
done and the exact goal where it stopped; what you read (source, version, locator); any statement of the
plan you found wrong or had to change; misprints seen. Say separately what you verified by a build and what
you only believe.
```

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
| Lemmas 1.36, 1.37, 1.38; diagram (1.3); Lemma 1.39; Corollary 1.40 | no |
| Corollary 1.41, axiom (A2') | **yes** (open form); not needed for (A4), in no package |
| Lemma 1.43: for $X$ local of dimension 2, the map (1.7) is onto | **yes** (reduces to $(\mathbb{A}^1_U)_z$) |
| Lemma 1.45: $H^2_z$ by a smooth divisor; invariance under étale maps | no (uses 1.43, (B5)) |
| Lemma 1.47: the sign $\langle-1\rangle$ between two divisors | no; étale coordinates at $z$ |
| Theorem 1.46, (A4)(i) and (ii) | no (uses 1.43 to 1.47); Remark 1.17 for infinite $\kappa(z)$ |
| Theorem 2.27, (B4) for Milnor–Witt K-theory | no; Remark 1.17 for infinite $\kappa(v)$, at the level of fields |

**For Milnor–Witt K-theory (§2.2):** (B0) to (B2) "clear", (B3) is Lemma 2.19, (HA)(i) is Theorem 2.24,
(B4) is Theorem 2.27 (with Lemma 2.28), (B5) is Lemma 2.29 with Theorem 2.30 and Lemma 2.31. **(B5) uses
the presentation lemma twice** (Lemma 2.29; the hypothesis of Lemma 2.31). Milnor K-theory then follows as
the quotient by $\eta$ (Lemma 2.32, Example 2.33); Lemma 2.35 gives kernels and images.

**Since 2026-12-14:** milestone 1 is built, and §4 proposes a route to (B5) without the lemma.

So milestone 1 is everything without the lemma, milestone 2 the lemma and what needs it. Against §2 of the
plan this moves (B4) for Milnor–Witt K-theory into milestone 1 and (B5) for both theories into milestone 2;
the placeholders removed per milestone are unchanged. Strong $\mathbb{A}^1$-invariance (Theorem 1.27, (A5),
(A6), Corollary 1.42) is **not** needed for the definitions and is in no package.

**What the applications need of the lemma (mine).** All uses in the packages are for
$X=\operatorname{Spec}A$ local of dimension 2 and need only this statement about rings:

> (G) Let $k_0$ be an infinite field, $A$ the local ring of a smooth $k_0$-scheme at a point $z$ that has a
> closed specialization with residue field separable over $k_0$, $n=\dim A\ge1$, and $I\subset A$ a nonzero
> proper ideal. Then there are a regular local ring $R$ of dimension $n-1$, essentially smooth over $k_0$
> (a discrete valuation ring for $n=2$), a prime $\mathfrak q$ of $R[T]$ over $\mathfrak m_R$, and a local
> homomorphism $B:=R[T]_{\mathfrak q}\to A$ that is essentially étale, an isomorphism on residue fields,
> and such that $B\to A/I$ is surjective.

From (G), by package 2.3: $I=(I\cap B)A$; and every height-one prime $\mathfrak p\supseteq I$ of $A$ is
$\mathfrak{p}_0A$ for $\mathfrak{p}_0=\mathfrak{p}\cap B$, of height one, with the same residue field and
ramification index 1, and it is the only prime of $A$ over $\mathfrak p_0$. That is all Lemmas 1.43, 2.29
and 2.31 use (their pages were read against this, package 2.5).

(G) for a radical $I$ follows from Colliot-Thélène–Hoobler–Kahn's Theorem 3.1.1 as printed, by localizing
at $z$ (plan §9; the theorem says "closed subvariety"). For a general $I$ it follows from the proof, or
from our route in package 2.4, which a second reader checked step by step against the source on 2026-12-14
and found sound; it is still not checked in Lean. The perfect base field of the atlas statements is not
enough as a hypothesis: package 2.6 applies (G) over $k(T)$. Morel's local "$Y$ finite over $S$" is not
needed, and whether his Lemma 15 holds as printed is not settled.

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

TauCeti (`lean/.lake/packages/TauCeti/TauCeti/`, below `T/`) and mathlib (`M/`). A reader agent listed
these with their signatures on 2026-12-14; the names were not all re-checked by me, so open the file first.

| Need | What exists | What is missing |
|---|---|---|
| residues of Milnor K-theory | `T/RingTheory/MilnorK/Residue.lean`, `Ramification.lean`, `TotalResidue.lean` (`totalResidue`, `ker_totalResidue`), `RatFunc.lean` (`ratFuncResidue`, `map_ratFunc_C_injective`), `PolynomialFiltration/` (`polynomialFiltration_zero`, `_succ`, `iSup_polynomialFiltration`, `polynomialFiltrationGradedEquiv`) | the sequence for $F(T)$ as one statement (package 1.5) |
| $SL_d$ of a local ring is elementary | `T/RingTheory/StableRange.lean` (`hasStableRangeLE_one_of_isLocalRing`), `T/LinearAlgebra/Matrix/GeneralLinearGroup/Stability/SpecialLinear.lean` (`elementarySubgroup_eq_ker_det_of_hasStableRangeLE_one`) | only the translation to the form 1.10 uses |
| regular local rings | mathlib's `IsRegularLocalRing`; `T/RingTheory/RegularLocalRing/`: `Basic.lean` (`isDiscreteValuationRing_iff_ringKrullDim_eq_one`), `UniqueFactorization.lean` (an instance), `Quotient.lean` (`exists_regularSystem_of_quotient`, `exists_eq_span_singleton_of_height_eq_one`), `DimensionTwo.lean`, `MiracleFlatness.lean` (`flat_of_isCohenMacaulay`) | — |
| essentially smooth | no single notion; `[Algebra.EssFiniteType R S] [Algebra.FormallySmooth R S]`; `T/RingTheory/Smooth/Regular.lean` (`IsRegularLocalRing.of_formallySmooth`), `T/RingTheory/RegularLocalRing/Smooth.lean` | — |
| a closed immersion of smooth schemes is cut out by part of a regular system | the ring form above; `T/AlgebraicGeometry/Morphisms/RegularImmersion.lean` | the statement for schemes, and "the successive quotients are smooth" |
| étale at a point from differentials | `T/RingTheory/Kaehler/FormallyEtale.lean` (`etale_aeval_of_basis`), `Kaehler/Localization.lean` (`exists_sub_one_mem_and_basis_localizationAway`: from a basis at a point to a neighbourhood), `T/RingTheory/Etale/Locus.lean` (`isEtaleAt_iff_flat_and_isUnramifiedAt`), `M/RingTheory/Unramified/Locus.lean` | the criterion at a point as one statement (package 2.2) |
| a section of an unramified map | `T/RingTheory/Unramified/Section/Idempotent.lean` (`exists_isIdempotentElem_ker_eq_span`, for essentially finite type); `T/AlgebraicGeometry/Morphisms/Unramified/Basic.lean` (`isOpenImmersion_of_comp_eq_id`) | — (package 2.3 is short) |
| the graph of a morphism | `T/AlgebraicGeometry/BaseChangeSection.lean` (`graphSection`), `Morphisms/Separated.lean` (`isClosedImmersion_of_comp_eq_id`) | "the graph is a closed immersion" as a named statement |
| linear Noether normalization | `T/RingTheory/NoetherNormalization.lean`: `finite_aeval_shear` holds for every direction with a non-vanishing leading form; `exists_linear_normalization` gives one matrix | "all matrices outside a hypersurface" (package 2.1) |
| étale coordinates, Nisnevich | `T/AlgebraicGeometry/Morphisms/Smooth/EtaleCoordinates.lean` (`Smooth.exists_etale_affineSpace`), `Sites/Nisnevich/` (`ElementaryDistinguishedSquare`, `isNisnevichCovering_iff_henselization`) | — |
| cohomological dimension of a field | `T/RepresentationTheory/Homological/ContCohomology/CohomologicalDimension/Basic.lean` (`cohomologicalDimension`, the supremum of `cohomologicalDimensionAt p`), `T/FieldTheory/Galois/AbsoluteGaloisGroup/Basic.lean` (`AbsoluteGaloisGroup K`, trivial for separably closed `K`) | no value for $\mathbb{C}$ or $\mathbb{R}$; no "level", only mathlib's `IsSumSq` |
| forms | `T/LinearAlgebra/QuadraticForm/Witt/Ring.lean` (`WittGrothendieckRing`, `WittRing`, characteristic not 2) | — |

Our sites: `SmSite S` has **all** smooth $S$-schemes (locally of finite presentation; not necessarily
separated or quasi-compact) with all morphisms; `SmFlat S` (in `MilnorSections.lean`) the same objects with
flat morphisms. Morel's $\mathrm{Sm}_k$ is separated of finite type.

## 3. Milestone 1: fields, and Morel's theorem up to the presentation lemma

Removes `ContainsQuadClosedSubfield`, `FiniteCdLevelFour`, `GWtilde`. Ends with the sheaves on all
morphisms as functions of two hypotheses, `Prop`s: (B5) and the surjectivity of Lemma 1.43.

Order: 1.1 to 1.3 are independent of everything. 1.4 → 1.5 → 1.6. 1.7 → 1.8, 1.9 → 1.10 → 1.11.
1.6 and 1.11 meet in 1.12. Sizes: S about a day of an agent, M two or three, L a week; they are estimates.

### 1.1 `ContainsQuadClosedSubfield` (S)

- **Statement.** `def ContainsQuadClosedSubfield (k) [Field k] : Prop := ∃ K : Subfield k, ∀ x : K, IsSquare x`
  in `Core.lean`, replacing the axiom. Used by `aww_z24_line` (Asok–Wickelgren–Williams, arXiv 1507.05152v2,
  Corollary 5.2.7).
- **What the source says (looked up for this plan):** "characteristic 0 containing a quadratically closed
  subfield" in Theorem 5.2.5 and Corollary 5.2.7; the paper does not define "quadratically closed". The one
  property its proof uses is $W(K)=\mathbb{Z}/2$, which "every element is a square" gives. So the definition
  above is the usual one and is ours to fix; say so in the docstring.
- **Also prove** (new file `FieldHypotheses.lean`): it holds for an algebraically closed field and for
  `ℂ`; it fails for `ℝ` and `ℚ`.
- **Done when** the audit no longer lists the axiom, and the status numbers are regenerated.

### 1.2 `FiniteCdLevelFour` (S to M)

- **What the source says (looked up):** Ormsby–Röndigs, arXiv 1906.11670v2, Main Theorem and Corollary 4.9:
  characteristic not 2, "finite cohomological dimension" written `cd k`, and $-1$ a sum of four squares in
  $k$ (footnote 2: the level $s(k)\le4$; the proof uses it as $\rho^3=0$). **`cd k` is not defined in the
  paper**; it is taken over from the convergence theorems it cites, and `cd₂ k` is a separate notation there.
- **Statement.** $-1$ is a sum of four squares, and the cohomological dimension of the absolute Galois group
  of `k` (TauCeti's `cohomologicalDimension`, the supremum over all primes) is finite. That is the literal
  reading of `cd k`; record in the docstring that the source does not define it.
- **Also prove:** it holds for a separably closed field (TauCeti: the absolute Galois group is trivial; the
  dimension of the trivial group is to supply) and so for `ℂ`; it fails for `ℝ` already because $-1$ is not
  a sum of squares.
- **Trap:** there are two absolute Galois groups, mathlib's (of the algebraic closure) and TauCeti's
  `AbsoluteGaloisGroup` (of the separable closure, with a comparison); TauCeti's theorems use both. Pick
  the one its cohomological-dimension file uses.
- **For the atlas, not for Lean:** the entry has `CharZero`, the source characteristic not 2; and the
  introduction of the paper gives the range with $2n$ where Corollary 4.9 has $n$ (reported by a reader
  agent, not checked by me). Both go to the atlas's own checks, see §5.

### 1.3 `GWtilde` (M)

- **What the source says (looked up):** Morel ms §6.3. Theorem 6.36: a short exact sequence of abelian
  groups $0\to k^\times/(\pm1)\to[\mathbb{P}^1,\mathbb{P}^1]\to GW(k)\to0$. Remark 6.37, attributed to Lannes
  and **stated without proof**: as a ring it is the fibre product of $GW(k)$ and $\mathbb{Z}\oplus k^\times$
  over $\mathbb{Z}\oplus k^\times/k^{\times2}$, the map from $GW(k)$ being "the rank plus the determinant".
  Cazanave's paper (arXiv 0912.2227v2) was not read for this plan. (Corrected 2026-12-14 when 1.3 was built: it
  is in the literature cache and was read for the atlas on 2026-12-04, `docs/VERIFICATION.md`; its Theorem 3.23,
  quoting Morel, states the fibre product as a group, so the statement does not rest on Remark 6.37 alone.)
- **Statement.** The fibre product $GW(k)\times_{k^\times/k^{\times2}}k^\times$ (the $\mathbb{Z}$ is the
  rank on both sides) with its additive group, on `MilnorWittK.degree k 0` (the decided `GW`, every
  characteristic). Needs the discriminant $K^{MW}_0(k)\to k^\times/k^{\times2}$,
  $\langle u\rangle\mapsto u$; `MilnorWittForms.lean` (Morel's Lemmas 2.9 and 2.10) has the presentation of
  $K^{MW}_0$ to define it from. Check: the kernel of the projection to $GW(k)$ is $k^{\times2}$, which is
  $k^\times/(\pm1)$, as in Theorem 6.36.
- **What the definition does to the statement:** `pi_2_1_of_s_2_1_sections` then says that the homotopy
  group is this fibre product, which is Remark 6.37. That is a statement, not a hidden theorem in a
  definition; its source is an unproved remark until Cazanave is read.
- **Before building:** get and read Cazanave, Theorems 3.7 and 3.24. The axiom has `[CommRing k]` and the
  type `Type`; the definition is for a field.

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
- **Built 2026-12-14** (`MorelDatum.lean`, `MorelDatumInstances.lean`), with three corrections.
  (B2) as printed (p. 47), $\partial([u]\alpha)=[\bar u]\partial\alpha$, lacks the factor
  $-\langle-1\rangle$ of Proposition 2.17 (2); the structure has that factor, without which (HA) (ii)
  would contradict it. Morel's residue is `morelResidue`, the sign involution of `milnorWittResidue`:
  **1.5, 1.6 and everything with (HA) must use `ResidueTheory.residue`**, not `milnorWittResidue` or
  TauCeti's `milnorResidue` directly. And an `UnramifiedTheory` needs that constant classes are
  unramified, which is deduced from (B3) (no new axiom).

### 1.5 (HA) for Milnor K-theory: Milnor's exact sequence (M)

- **Statement.** For a field $F$ and every $n$:
  $0\to K^M_n(F)\to K^M_n(F(T))\to\bigoplus_P K^M_{n-1}(F[T]/P)\to0$ is exact, $P$ over the monic
  irreducible polynomials; and (HA)(ii), $\partial_{(T)}(\{T\}\alpha)=\alpha$.
- **There already** (§2): injectivity on the left, the filtration $L_d$ with $L_0$ the image of $K^M_n(F)$,
  exhaustiveness, the graded pieces, the sections $h_\pi$ with $\partial_\pi h_\pi=\mathrm{id}$ and
  $\partial_{\pi'}h_\pi=0$, the vanishing of $\partial_\pi$ on $L_d$ for $\deg\pi>d$.
- **To do:** (a) the map into the direct sum over monic irreducibles with targets $F[T]/\pi$ (TauCeti's
  `totalResidue` is indexed by a family of valuations and lands in residue fields of valuation rings; the
  finiteness of the support and the identification are to supply); (b) exactness in the middle by induction
  on $d$; (c) surjectivity from the sections; (d) the composite is zero; (e) the bookkeeping of degrees
  ($K_{n+1}$ against $K_n$).
- **Idea to imitate, not copy:** Stacks, `Chow/MilnorNorm/MilnorExactSequence.lean`.
- **Belongs in TauCeti's style**: state it for `MilnorK`, no atlas notions.

### 1.6 (HA) and (B4) for Milnor–Witt K-theory (L, the largest package; pieces A to L below)

The two proofs (ms pp. 73 to 76 and 77 to 80) were read by a reader agent for this plan, with the page
images; I checked its account against the pages I had read, not every step. Both proofs are about fields,
discrete valuation rings and symbols only: no schemes, no presentation lemma, no transfers, no hypothesis
on the characteristic. Negative degrees are not separate (generators $\eta^m[a_1]\cdots[a_{n+m}]$).

**1.6a, Theorem 2.24 (ms p. 73):** for a field $F$ the sequence
$0\to K^{MW}_n(F)\to K^{MW}_n(F(T))\to\bigoplus_PK^{MW}_{n-1}(F[T]/P)\to0$ of $K^{MW}_*(F)$-modules is split
exact, $P$ monic irreducible, the map $\sum_P\partial^P_{(P)}$. It ports Milnor's argument with the
filtration $L_d$ (generated by $\eta$ and $[P]$, $\deg P\le d$); TauCeti has that argument for $K^M$.

| Piece | Content | Needs |
|---|---|---|
| A | residues on $F(T)$: zero on symbols of units, $\partial^P(\eta^m[P][G_1]\cdots)$, the retraction $\partial^T_{(T)}([T]\cdot)$ | — |
| B | the filtration $L_d$ and its generators | — |
| C | Lemma 2.25 (1), and that the first entry may be taken monic irreducible (used silently) | B |
| D | Lemma 2.25 (2): $[P][G_1\cdots G_i]=[P][G]$ modulo $L_{d-1}$, $G$ the remainder | B |
| E | the map $K^{MW}_*(F[T]/P)\to L_d/L_{d-1}$, by checking the four relations on operators | B, D |
| F | assembly by induction on $d$; Morel says "as in" Milnor's paper, so the assembly is to be written | A, C, E |

**1.6b, Theorem 2.27 (ms p. 77), axiom (B4) (p. 50):** $v$ a discrete valuation on $F$ with uniformizer
$\pi$, $P\in\mathcal{O}_v[T]$ primitive irreducible, $Q\in\kappa(v)[T]$ monic irreducible;
$\partial^{\pi,P}_Q$ is defined by the two rows of diagram (2.5). (i) If $Q\nmid\overline P$ then
$\partial^{\pi,P}_Q=0$. (ii) If $Q$ divides $\overline P$ exactly once, $\overline P=QR$, then
$\partial^{\pi,P}_Q=-\langle-\overline R\rangle\,\partial^\pi_Q$, where $\partial^\pi_Q$ is the residue of
the discrete valuation ring $(\mathcal{O}_v[T]/P)_Q$ with uniformizer $\pi$. **Formalize this form.** The
printed form has $\overline{P'}/Q'$ for $\overline R$, which needs $Q'\ne0$.

| Piece | Content | Needs |
|---|---|---|
| G | the definition of $\partial^{\pi,P}_Q$ from the two rows; fix the convention monic against primitive | 1.6a's statement |
| H | the commutative algebra of $(\mathcal{O}_v[T]/P)_Q$ | — |
| I | Lemma 2.28, case $Q\nmid\overline P$ (uses an $\alpha\in\mathcal{O}_v$ with $G_1(\alpha)$ a unit: infinite $\kappa(v)$) | A, D |
| J | Lemma 2.28, case $Q\mid\overline P$ | H |
| K | reduction to infinite $\kappa(v)$: $F\to F(S)$ with the Gauss valuation, both rows natural (Lemma 2.19, $e=1$), injectivity from 1.6a | G |
| L | the induction on $\deg P$ and the two cases; "$d=1$ is also easy" is unwritten | G, I, J, K |

- **Sizes:** 1.6b is about one and a half to two times 1.6a (the reader agent's estimate).
- **Traps.** The text extract of the manuscript drops every $\epsilon$ and every overline: **read formulas
  from the page images** (`morel_ms.pdf`, PDF page = printed page). Theorem 2.24 uses monic $P$, Theorem
  2.27 primitive $P$ as uniformizer; they differ by $\langle$leading coefficient$\rangle$, and Lemma 2.25 (2)
  is applied to a primitive $P$. Lemma 2.28's case 2 needs representatives of degree $<d$, which is clear
  only when the leading coefficient of $P$ is a unit.
- **Misprints noticed on these pages** (indices, "in $F[T]$" for $\mathcal{O}_v[T]$, the restatement of
  (ii) without the unit) are listed in §5 for the atlas's Dissent list; do not fix the mathematics silently.
- **For Milnor K-theory:** deduce (HA) and (B4) from `toMilnor` (`toMilnor_milnorWittResidue`), as Morel
  does (Lemma 2.32 with $R_*=(\eta)$), unless 1.5 already gives (HA).
- **Done when** both theories satisfy `HA` and `B4`, two `Prop`s on a `ResidueTheory`.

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
- **Built 2026-12-14** (`MorelLocalComplex.lean`), with two corrections. In (B5) the uniformizer $\pi$ has to
  be a generator of the prime of $y_0$ **in $A$**: the printed "in $\mathcal{O}_{X,y_0}$" (p. 55) allows
  $\pi'=u\pi$, which multiplies the residue by $\langle\bar u\rangle$ with $\bar u$ possibly not a unit of
  $\mathcal{O}_{y_0,z}$. And `ResidueTheory.Lemma143 k`, `ResidueTheory.B5 k` ask only for the $A$ whose residue
  field is separable over $k$ (all, for perfect $k$): (G) gives no more, and 1.12 and 2.6 need no more.
  `Lemma143At`, `B5At` are the statements for one ring, without that condition.

### 1.8 Lemmas 1.38 to 1.40, and 1.43 for $(\mathbb{A}^1_U)_z$ (M)

- From (HA) and (B4): Lemma 1.38 ((A1)(ii), (A3)), the diagram (1.3), Lemma 1.39, Corollary 1.40 (the
  complex of the localization of $\mathbb{A}^1_{\mathcal{O}_v}$ at a closed point of the special fibre),
  and the first paragraph of the proof of Lemma 1.43: `Lemma143` holds when $A=(R[T])_q$ for a discrete
  valuation ring $R$. Not Corollary 1.41: it uses the presentation lemma and (A4) does not need it
  ((A2') is about the points of codimension 2, and a local scheme of dimension 2 has one).
- **State it for every closed point** of the special fibre $\mathbb{A}^1_{\kappa(v)}$, also with residue
  field inseparable over $\kappa(v)$: package 2.4 produces such points when $z$ is not closed.
- **Read first:** ms pp. 49 to 55.
- **Decided 2026-12-14: only $y_0$ unramified over $R$.** Morel's proof of Lemma 1.43 (p. 54) quotes (B4)(ii),
  which needs $\pi$ to stay a uniformizer of $(\mathcal{O}_v[T]/P)_Q$. A smooth $y_0$ may be ramified over $R$
  ($P=T^2-\pi$, $Q=T$): then $Q^2\mid\overline P$. So the surjectivity of (1.7) for $A=(R[T])_{\mathfrak q}$ is
  proved for every smooth height-one $y_0$ at whose divisor $A/\mathfrak{p}_0$ the uniformizer of $R$ generates
  the maximal ideal (and for the special fibre itself). No axiom is added to `ResidueTheory`, and `Lemma143At`,
  `Lemma143` are unchanged; package 2.4 chooses its projection so that the condition holds.
- **Built 2026-12-14** (`MorelAffineLine.lean`, `MorelAffineLocal.lean`, `MorelSpecializationAxiom.lean`):
  `ResidueTheory.affineLine_surjective_residueSumAway`, `affineLine_H2Equiv` (Corollary 1.40),
  `exists_forall_residue_eq_of_meets` (Lemma 1.39). Lemma 1.38: (A3)(ii) for every theory with (HA); (A3)(i)
  for every theory at ramification index 1, and at every index for Milnor–Witt and Milnor K-theory. For a
  general theory and index $>1$ it is not derived from the axioms (the manuscript's proof does not treat it).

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
- **Already in TauCeti:** $SL_d$ of a local ring is generated by elementary matrices (§2), for the
  subgroup `elementarySubgroup` of `GL`. Only a translation to the operations on a system of parameters is
  left.

### 1.11 Lemma 1.12: the sheaf on all morphisms (L; split in two agents)

- **1.11a** Restriction along a closed immersion of smooth $k$-schemes: locally a flag of smooth divisors
  exists (EGA IV 17.12.2). TauCeti has the ring form (`exists_regularSystem_of_quotient`: the kernel of a
  surjection of regular local rings is generated by part of a regular system of parameters, so every
  partial quotient is regular); the statement for schemes, on a neighbourhood, is a sub-package. The local
  maps agree on overlaps by 1.10; glue.
- **1.11b** $s(f):=s(\Gamma_f)\circ s(\mathrm{pr}_X)$ for any $f\colon Y\to X$; compatibility of $s(i)$
  with smooth base change; functoriality (ms p. 28 to 29); the presheaf on `SmSite (Spec k)`; it is a
  Nisnevich sheaf because the sheaf condition involves étale maps only, where it is the flat sheaf.
- **Result.** `UnramifiedDatum.sheafSm (T) : AbSheaf k` with
  `AbSheaf.restrictFlat (T.sheafSm) ≅ T.sheaf k`.
- **Trap:** Morel's $\mathrm{Sm}_k$ is separated of finite type; our `SmSite` has all smooth schemes.
  The graph of $f\colon Y\to X$ is a closed immersion only for separated $X$; in general it is one locally
  on $X$, and the sections are a sheaf, so define $s(f)$ locally and glue. Do not shrink `SmSite`.

### 1.12 Theorem 1.46 modulo two hypotheses (M to L)

- **Statement.** For a `ResidueTheory` with (HA), (B4), a base field $k_0$ and every regular local
  $k_0$-algebra $A$ of dimension 2, essentially smooth, with **infinite residue field that is separable
  over $k_0$**: `Lemma143 M → B5 M → ` (A4) for $A$. State it for an arbitrary base field $k_0$, not for a
  perfect one: package 2.6 applies it over $k(T)$.
- **Route:** Lemma 1.45 (both parts), Lemma 1.47, then the proof of Theorem 1.46 (ms pp. 56 to 59).
- **Sub-lemma for Lemma 1.47 (a package of its own if it grows):** for such $A$ with a regular system of
  parameters $(\pi_0,\pi_1)$ there are a local étale $A$-algebra $A'$ with the same residue field
  $\kappa$, containing a copy of $\kappa$ over $k_0$, such that $\kappa[T_0,T_1]_{(T_0,T_1)}\to A'$,
  $T_i\mapsto\pi_i$, is essentially étale. Route (mine): lift a separating transcendence basis of
  $\kappa/k_0$ to $A$, adjoin a root of the separable minimal polynomial of a primitive element in an étale
  neighbourhood. This is where separability of $\kappa/k_0$ is used.
- **The transversality step** ("choose $y_2$ transversal to $y_0$ and $y_1$") is where the infinite
  residue field is used: a third parameter $\pi_0+c\pi_1$ with $c$ outside finitely many residues.
- **End of milestone 1:** `KMWSm' k n`, `KMSm' k n : AbSheaf k` for a perfect field `k`, as functions of
  the hypotheses `Lemma143`, `B5` and of (A4) for finite residue fields (package 2.6), with their
  restriction to the flat site. The axioms `KMSm` etc. stay.
- **Built 2026-12-14** (`MorelTheorem146.lean`, `MorelSheafSmKTheory.lean`), and **stronger than stated**: (B5)
  alone gives (A4), at every residue field. Lemma 1.43 (surjectivity) and the infinite residue field are not
  used: `H²_z` and Lemma 1.45 do not appear, and the transversality step needs no infinite field (two divisors that
  are not transversal have the same tangent line; any other line is transversal to both). The sub-lemma is used
  for constants in `A'` only (no `κ[T₀,T₁]`). `KMWSm'`, `KMSm'` take `B5` only; `KMWSmOfA4`, `KMSmOfA4` take (A4)
  over `k`, which is what 2.7 needs. For 2.5: (B5) is what is
  left, Lemma 1.43 only as far as the proof of (B5) uses it. For 2.6: over a finite field `k`, (G) applies to no
  local ring (it needs an infinite base), so (A4) there comes from `A(T)` over `k(T)` for **every** `A`, not from
  (B5) over `k`.

## 4. Milestone 2: (B5), and the sheaves on all morphisms

Revised 2026-12-14, after milestone 1 was built. Removes `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm`.

**Built 2026-12-14; the route below held, simpler than written.** 2.A needs neither `affineLine_H2Equiv` nor a ring
`S` with fraction field `L`: a map of `A` into `O⟦X⟧` with `O` a complete discrete valuation ring is enough
(`TransversalModel`), and (B4) with the reciprocity sum on the line over `Frac O` does the rest. (⊇) needs purity and
the lifting of units, proved in `MorelSymbols.lean`. 2.B needs no Cohen structure theorem: the coordinates
`κ[T₁,T₂]_(T) → A'` are essentially étale, so `A'` lifts to `κ⟦t⟧⟦X⟧` with `T₂ ↦ t + X^N`
(`MorelTransversalModel.lean`). The two statements over ℤ_(r) still wait.

**What milestone 1 left.** `ResidueTheory.a4_of_B5` gives (A4) over every field from (B5) alone, and
`KMWSm' k n`, `KMSm' k n` (`MorelSheafSmKTheory.lean`) are the sheaves on all smooth schemes over a perfect
field as functions of `B5 k`. So one mathematical statement is open: **(B5) for Milnor–Witt and Milnor
K-theory**. Lemma 1.43 is not needed. All statements over a field that use the four placeholders assume
`PerfectField k` or `CharZero k`, so the perfect field costs nothing.

**The new route (mine; argued on paper, not checked in Lean).** Morel proves (B5) with Gabber's lemma because
his theories live on finitely generated fields. Ours live on all fields, so the completion can be used, and
Weierstrass preparation replaces the presentation lemma. Let $A$ be as in (B5), $x\in A$ with $A/x$ regular.

- **⊇:** a class of $\operatorname{Frac}(A/x)$ unramified at the closed point is a polynomial in $\eta$ and
  symbols of units of $A/x$; lift the units to $A$ and multiply by $[x]$.
- **⊆:** let $\alpha\in K^{MW}_n(\operatorname{Frac}A)$ be ramified at most at $(x)$. Its entries are
  $a_i=u_ix^{k_i}\prod p_j^{e_{ij}}$ with $u_i\in A^\times$ and finitely many primes $p_j\ne(x)$. Map $A$ to
  $\hat A=\kappa[[x,y]]$ (first `nonempty_coefficientExtension`, then complete) and take $t=y-x^N$ dividing
  no $p_j$. Over $R=\kappa[[t]]$, Weierstrass preparation in $x$ writes each factor of $p_j$ as a unit times
  a distinguished polynomial $W_l$. Put $W=x\prod W_l$ and $B=R[x]_{(t,x)}$. Then $B/W\cong\hat A/W$, so
  $a_i=b_iw_i$ with $b_i$ made of units of $B$, $x$ and the $W_l$, and $w_i\in\hat A^\times$,
  $w_i\equiv1\bmod W$. Let $\beta$ be $\alpha$ with every $a_i$ replaced by $b_i$. At $x$ and at each $W_l$
  the residues of $\alpha$ and $\beta$ in $\operatorname{Frac}\hat A$ agree; at $W_l$ they vanish (the prime
  lies over some $p_j$, not over the maximal ideal, and unramified classes stay unramified in an extension of
  discrete valuations of any index); $\beta$ has no other residue, none at $t$ either. So $\beta$ is ramified
  only at the point $T=x$ of the generic fibre of $\mathbb{A}^1_R$, and `affineLine_H2Equiv` with (B4)(ii)
  says that $\partial_x\beta\in K(\kappa((t)))$ is unramified at $t$. Hence so is $\partial_x\alpha$, and it
  is unramified at the closed point of $A/x$.

No infinite, separable or perfect residue field and no presentation lemma is used beyond what
`nonempty_coefficientExtension` asks (residue field separably generated, which `B5 k` has).

**Review.** One agent was asked to break the argument. It did not confirm it: it objected that $\beta$ might
have residues at other primes of $B$ (it cannot: the entries are units there) and that the comparison along
$\operatorname{Frac}A\to\operatorname{Frac}\hat A$ is not set up (the sentence on $W_l$ above answers this
on paper). It elaborated nothing in Lean. **So package 2.A is the test**; if it fails, the packages under
"Fallback" below are the route.

Order: 2.A, then 2.B, then 2.C.

### 2.A (B5) from its ring data (M): the test of the route

- **Statement:** (⊆) and (⊇) for `milnorWittResidueTheory`, with the ring facts as explicit hypotheses: a
  field $L$ (later $\operatorname{Frac}\hat A$), an injective local map $\phi:A\to S$ into a regular local ring
  $S$ with fraction field $L$ such that $S/\phi(x)$ is a discrete valuation ring $\kappa[[t]]$ with the same
  residue field as $A/x$ and ramification index 1, the map $R[T]_{(t,T)}\to S$ with $R=\kappa[[t]]$, and the
  surjectivity of $B\to S/W$ for the products $W$ above. Also for `milnorResidueTheory` (by `toMilnor`).
- **Uses:** `affineLine_H2Equiv`, `ResidueTheory.B4`, `residue_map`, purity of a discrete valuation ring
  (find it in `MilnorWittResidue.lean`).
- **If a step fails,** report the goal; do not add a hypothesis that 2.B cannot prove for $\hat A$.

### 2.B The completion and Weierstrass preparation (M)

- **Statement:** for $A$, $x$ as in (B5), the data of 2.A exist; hence `B5 k` for both theories, every field $k$.
- **Needs:** $\hat C\cong\kappa[[x,y]]$ for the coefficient extension $C$ (mathlib's adic completion; whether a
  Cohen structure theorem in this case is there has not been checked); Weierstrass preparation
  (mathlib, `RingTheory/PowerSeries/WeierstrassPreparation`); the choice of $t$ among the pairwise
  non-associated $y-x^N$.

### 2.C The definitions, and the statements (M)

- `KMWSm`, `KMSm` for `[Field k] [PerfectField k]` := `KMWSmOfA4`, `KMSmOfA4` with `a4_of_B5`;
  `GWSm := KMWSm 0`, `WittSheafSm := KMWSm (-1)` (decided 2026-12-11).
- Change `scripts/sync_lean_stubs.py` accordingly and remove the four axioms from `Core.lean`.
- **Waits for Konrad:** two statements are over $\mathbb{Z}_{(r)}$ (`motivic_stable_pi_0_0_spec_z_p`,
  `rondigs_z_p_witt_line`), and the construction is over a field. The plan's proposal is the unramified sheaf
  on flat morphisms over a Dedekind base; present the rendering before changing the generator.
- **Done when** the four axioms are gone, the audit shows the statements that rested only on them free of
  placeholders, `STATUS.md` numbers are regenerated and `CHANGELOG.md` has the entry.

## Fallback for (B5): Gabber's presentation lemma (only if 2.A or 2.B fails)

These are the packages of the first version of milestone 2. Since (A4) now needs only (B5): from 2.5 only
(B5) is wanted, not Lemma 1.43; 2.6 is needed only over a finite base field, and there for every local ring;
2.7 is replaced by 2.C.

Order: 2.1, 2.2 and 2.3 are independent of everything; 2.4 needs 2.1 to 2.3.
2.5 needs 2.4 and 1.7, 1.8. 2.6 needs 1.12's statement.

### 2.1 Finiteness for all linear projections outside a closed set (S to M)

- **Statement (Colliot-Thélène–Hoobler–Kahn, Lemma 3.3.1; read).** $k$ infinite, $Z\subset\mathbb{A}^N_k$
  closed of dimension $\le d-1$. There is a non-zero polynomial $a$ in the entries of a
  $(d-1)\times N$ matrix such that every matrix $C$ over $k$ with $a(C)\ne0$ gives a linear map
  $\psi_C\colon\mathbb{A}^N\to\mathbb{A}^{d-1}$ with $\psi_C|_Z$ finite.
- **Route (the source's, half a page):** over the function field of the space of matrices each coordinate
  $x_i$ satisfies an algebraic relation with the generic linear forms; a shear makes it integral; $a$ is the
  product of the leading coefficients.
- **Build on** TauCeti, `RingTheory/NoetherNormalization.lean`: `exists_linear_normalization` gives one
  matrix only (checked), but its step `finite_aeval_shear` holds for every direction whose leading form does
  not vanish, which is the open condition; the induction has to be redone keeping the conditions.
- **Why the open set:** package 2.2 (i) needs the same $\psi$ to satisfy a second condition.
- **Checked by a second reader:** the source's proof is correct also for $Z$ not reduced or reducible and
  for $d=1$.

### 2.2 Étale coordinates at a closed point with prescribed values (M)

Notation for 2.2 and 2.4: $X=\operatorname{Spec}\mathcal{O}(X)$ closed in $\mathbb{A}^N_{k_0}$, smooth and
integral of dimension $d$; $s\in X$ a closed point with $\kappa(s)/k_0$ separable; $w=\varphi(s)$.

- **Part (i), the choice of $\psi$** ($k_0$ infinite). For every non-zero polynomial $a$ in the entries of a
  $(d-1)\times N$ matrix there is a matrix $C$ over $k_0$ with $a(C)\ne0$ such that the differentials of the
  $d-1$ linear forms $\psi_C$ are linearly independent in $\Omega_{X/k_0}\otimes\kappa(s)$.
  Route: independence is the non-vanishing of one of the $(d-1)$-minors, polynomials in $C$ with
  coefficients in $\kappa(s)$, not in $k_0$; one of them is not identically zero because the coordinate
  differentials span. Its product with $a$ is a non-zero polynomial over $\kappa(s)\supseteq k_0$, and a
  non-zero polynomial over an extension of an infinite field has a non-zero with coordinates in that field.
  Also asked (decision in 1.8): for a given smooth divisor $Y_0\subset X$ through $s$, the differentials of
  $\psi_C$ stay independent in $\Omega_{Y_0/k_0}\otimes\kappa(s)$, so that $\psi_C|_{Y_0}$ is étale at $s$: one
  more minor that is not identically zero.
- **Part (ii), the choice of $\upsilon$** (any $k_0$). For every such $C$ and every finite set $E$ of
  closed points of $X$ not containing $s$ there is $\upsilon\in\mathcal{O}(X)$ such that
  $\varphi=(\psi_C,\upsilon)\colon X\to\mathbb{A}^d_{k_0}$ is étale at $s$,
  $\kappa(\varphi(s))\to\kappa(s)$ is an isomorphism, and $\varphi(y)\ne\varphi(s)$ for $y\in E$.
  Route: the Chinese remainder theorem in $\mathcal{O}(X)$. Modulo $\mathfrak{m}_s^2$ take $e+m$: $e$ lifts
  a primitive element of $\kappa(s)/\kappa(\psi_C(s))$, and $m\in\mathfrak{m}_s$ is chosen **after** $e$ so
  that $d(e+m)$ lies outside the span of $d\psi_C$ at $s$. That is possible because
  $\mathfrak{m}_s/\mathfrak{m}_s^2\to\Omega_{X/k_0}\otimes\kappa(s)$ is bijective, and this is where
  $\kappa(s)/k_0$ separable is used (for inseparable $\kappa(s)$ it fails: $x^p-a$ has zero differential),
  as it is for the primitive element. Modulo $\mathfrak{m}_y$, $y\in E$: a constant $c\in k_0$; any $c$ if
  $\kappa(s)\ne\kappa(\psi_C(s))$, and $c\ne\upsilon(s)$ otherwise.
- **Why two parts:** 2.4 applies (ii) to $E=(\psi_C^{-1}(\psi_C(s))\cap Z)\smallsetminus\{s\}$, which
  depends on $C$. A single statement "given $E$ there are $C$ and $\upsilon$" is useless there.
- **Needs:** étale at a point from differentials that are a basis at the point. Not in the libraries as one
  statement; the pieces are there (§2): a basis at a point spreads to a neighbourhood
  (`exists_sub_one_mem_and_basis_localizationAway`), and a basis of differentials gives an étale map
  (`etale_aeval_of_basis`). No separability is needed for this criterion itself.

### 2.3 A section of an unramified local algebra (S)

- **Statement:** let $B_0$ be a local ring, $C$ an unramified $B_0$-algebra essentially of finite type,
  $B'$ a localization of $C$ that is local with $B_0\to B'$ local, and $\sigma\colon B'\to B_0$ a
  surjective $B_0$-algebra map. Then $\sigma$ is an isomorphism. "$B_0$ a domain" is not needed; "as a
  $B_0$-algebra" is.
- **Used after (G) twice:** with $B_0=B/(I\cap B)$ and $B'=A/(I\cap B)A$ for $I=(I\cap B)A$; with
  $B_0=B/\mathfrak{p}_0$ for $\mathfrak{p}=\mathfrak{p}_0A$ and the uniqueness of the prime.
- **Route:** the kernel is finitely generated and equal to its square, and lies in the maximal ideal of
  $B'$: Nakayama. Or by TauCeti's `exists_isIdempotentElem_ker_eq_span` (§2) and "a local ring has only the
  trivial idempotents".

### 2.4 The local presentation statement (G) (M)

- **Statement:** (G) of §1, and its consequences listed there. State it for $A$ the localization at a prime
  of a smooth $k_0$-algebra of finite type; the passage from 1.7's hypotheses
  (`EssFiniteType`, `FormallySmooth`, local) to this form is a small item of this package.
- **Setting up (not in the source for a single point; ours):** $X$ an affine open neighbourhood of a closed
  point $s\in\overline{\{z\}}$ with $\kappa(s)/k_0$ separable, connected, hence integral, of dimension
  $d=\dim A+\operatorname{trdeg}\kappa(z)/k_0$, closed in some $\mathbb{A}^N$. $Z=V(J)$ with
  $J=\ker(\mathcal{O}(X)\to A/I)$: then $JA=I$, $J\ne0$ so $\dim Z\le d-1$ (this uses $X$ integral), and
  $z\in Z$ because $I$ is proper, so $s\in Z$. Nothing else about $Z$ is used; it need not be reduced.
- **Route (Colliot-Thélène–Hoobler–Kahn, Lemmas 3.3.1 and 3.5.1, at the one point $s$):** take $a$ from
  2.1 for $Z$, $C$ from 2.2 (i), $E$ the rest of the fibre of $\psi_C|_Z$ through $s$ (finite, since
  $\psi_C|_Z$ is finite), $\upsilon$ from 2.2 (ii). Then $\varphi|_Z$ is finite, and
  $M:=(\varphi_*\mathcal{O}_Z)_w$ is a finite module over $\mathcal{O}_w:=\mathcal{O}_{\mathbb{A}^d,w}$.
  The fibre of $\varphi|_Z$ over $w$ is $\{s\}$, so $M/\mathfrak{m}_wM$ is a quotient of
  $\mathcal{O}_{X,s}/\mathfrak{m}_w\mathcal{O}_{X,s}=\kappa(s)=\kappa(w)$ ($\varphi$ is unramified at $s$).
  Nakayama on the cokernel: $\mathcal{O}_w\to M$ is onto, and onto over a basic open $W\ni w$, so
  $Z\cap\varphi^{-1}(W)\to W$ is a closed immersion.
- **From $s$ to $z$:** $z$ is a generization of $s$, so it lies in $\varphi^{-1}(W)$ and in the étale
  locus. Then $B=\mathcal{O}_{\mathbb{A}^d,\varphi(z)}=R[T]_{\mathfrak q}$ with
  $R=\mathcal{O}_{\mathbb{A}^{d-1},\psi(z)}$, $B\to A/I$ is onto, and $\kappa(\varphi(z))=\kappa(z)$.
- **The divisor $y_0$ of Lemma 1.43** (decision in 1.8): include it in $I$, choose $s$ where $\overline{y_0}$ is
  smooth and $C$ by 2.2 (i) also for $\overline{y_0}$; then $R\to A/\mathfrak{p}_0$ is essentially étale, so the
  uniformizer of $R$ generates the maximal ideal of $B/(\mathfrak{p}_0\cap B)\cong A/\mathfrak{p}_0$.
- **The dimension of $R$:** $\dim A=\dim B$ (essentially étale, local) and
  $\dim B=\dim R+\dim B/\mathfrak{m}_RB$ (flat, local); $B/\mathfrak{m}_RB$ is a localization of
  $\kappa(R)[T]$ at a maximal ideal, because $\kappa(z)$ is finite over $\kappa(R)$ ($z\in Z$, and $Z$ is
  finite over $\mathbb{A}^{d-1}$). So $\dim R=\dim A-1$ and $\mathfrak q$ is a closed point of the special
  fibre, as package 1.8 wants. Do not argue with transcendence degrees.
- **Trap:** for $z$ not closed, $\kappa(R)$ is imperfect in characteristic $p$ and $\kappa(z)/\kappa(R)$ may
  be inseparable; package 1.8 must be stated for every closed point of $\mathbb{A}^1_{\kappa(R)}$.
- **Not needed for this route:** the dimensions of incidence varieties, Chevalley's theorem and the descent
  from the algebraic closure (the source's Lemmas 3.4.1 to 3.4.3), fibrations into curves, Zariski's main
  theorem, Česnavičius's Lemma 6.3. If the route fails, the source's own proof (plan §9) is the fallback;
  it needs those. An "open form" of (G) (étale along $Z$ near $s$) is not needed by any package.

### 2.5 Lemma 1.43, and (B5) for Milnor–Witt K-theory (L)

- **Lemma 1.43** from (G) and package 1.8: an element supported on $y_1,\dots,y_r$ comes from
  $M(K(T))$ by the commutative square of ms p. 55.
- **(B5):** ms pp. 81 to 83 (Lemma 2.29, Theorem 2.30, Lemma 2.31; read for this plan, and (G) is enough
  for each use: in 2.29 with $I$ the ideal of $y_0$, in 2.30 and 2.31 with $I$ the ideal of
  $Y\cup y_0$, where "$A/(\prod\pi_j)=B/(\prod\pi_j)$" is the surjectivity in (G)). Lemma 2.31 is the
  computational heart: a symbol in
  $K^{MW}_n(F)$ whose factors are supported on $Y$ is, modulo unramified classes, the image of a symbol of
  $K^{MW}_n(E(T))$.
- **Milnor K-theory:** by `toMilnor`, as in 1.6; or directly, where the classical argument is shorter.
  Lemma 2.35 (kernels and images inherit the axioms) is only needed if a third theory is wanted.

### 2.6 Finite fields: Remark 1.17 as a lemma (M)

Read for this plan: Remark 1.17 and its three uses ((A4) in Theorem 1.46, twice in the proof of
Theorem 2.27). Morel's argument is four lines; what follows is our reading of what it needs.

- **Statement.** Let $k$ be a perfect field, $A$ a regular local essentially smooth $k$-algebra of
  dimension 2 and $A(T):=A[T]_{\mathfrak{m}A[T]}$. If (A4) holds for $A(T)$ over the base field $k(T)$,
  then (A4) holds for $A$ over $k$. So (A4) for infinite, separable residue fields (1.12 with 2.4, 2.5)
  gives (A4) for every $A$ over a perfect $k$.
- **What it uses:** $A(T)$ is regular local of dimension 2, essentially smooth over $k(T)$, with residue
  field $\kappa(T)$, infinite and separable over $k(T)$. Its height-one primes are the $\mathfrak{p}A(T)$
  and primes meeting $A$ in $0$, whose valuations are trivial on $\operatorname{Frac}A$ (classes from
  $\operatorname{Frac}A$ are unramified there, `map_mem_of_ord_eq_zero`). Specialization commutes with
  $F\to F(T)$ ((A3)(i), ramification index 1). $M(F)\to M(F(T))$ is injective, and a class of $M(F)$ that
  becomes unramified for the Gauss extension of a valuation was unramified: both from (HA) and (B3).
- **Why the theory needs no change:** `UnramifiedTheory` and `ResidueTheory` are functors on all fields of
  a universe and do not know the base field; only "essentially smooth over" does.
- **Consequence for 2.2, 2.4, 2.5:** they are stated over an infinite base field $k_0$ with
  "$\kappa(s)/k_0$ separable", not over a perfect one, because $k(T)$ is imperfect in characteristic $p$.
  In 2.4 the closed point $s\in\overline{\{z\}}$ must then be chosen with separable residue field: such
  points are dense when $\kappa(z)/k_0$ is separable.
- **Inside Theorem 2.27** the remark is used at the level of fields (replace $F$, $v$ by $F(T)$ and the
  Gauss extension); that is part of package 1.6b.
- **Not covered:** nothing here uses Hogadi–Kulkarni's theorem. If this package fails, that theorem becomes
  a package of its own; report to Konrad before starting it.

## 5. What is not known yet, and what was checked

Checked on 2026-12-14 by reading, with four reader agents whose main claims I compared with the pages I had
read myself (no Lean was written):

- the route of 2.1 to 2.4 against Colliot-Thélène–Hoobler–Kahn §3, step by step: sound; the statement of (G)
  was corrected ($R$ is a discrete valuation ring only for $\dim A=2$), 2.2 was split in two and its
  construction of $\upsilon$ corrected;
- where the lemma and Remark 1.17 enter Morel's proofs (§1): Corollary 1.41 uses the lemma, Theorem 2.27
  uses the remark;
- the proofs of Theorems 2.24 and 2.27 with the page images (1.6), and pp. 81 to 83 against (G) (2.5);
- the libraries (§2) and the sources of the three field hypotheses (1.1 to 1.3).

Not known:

- **Sizes.** S, M, L are estimates of someone who has not built the package. The least certain are 1.6b,
  1.11 and 2.5. No package was sized against a count of lines.
- **Package 2.6** is our reading of a four-line remark. Its statement about $A(T)$ was not compared with a
  second source and not reviewed by a second reader.
- **Lemma 1.47's sub-lemma** (1.12) has a route of ours and was not reviewed.
- **(G) and its consequences** are an argument of this file, reviewed but not checked in Lean.
- **Lemma 1.12** (1.11) was read for its statement and structure only; the gluing for schemes that are not
  separated is ours.
- **The new route to (B5)** (§4) is an argument of this file, not checked in Lean, and its one review did not
  confirm it.
- **(A3)(i) at ramification index above 1** is proved for the two K-theories, not for an arbitrary theory.
- **`GWtilde`** (1.3): built 2026-12-14; see the correction there.
- **The two statements over $\mathbb{Z}_{(r)}$** (2.C) wait for Konrad's decision on their meaning.

For the atlas, not for Lean (to check on the page images, then enter as Dissent errata or in the checks):

- Colliot-Thélène–Hoobler–Kahn, proof of Lemma 3.5.1: "is an isomorphism" should be "is surjective" (the
  left side is not finite over $k[U_1,\dots,U_{d-1}]/\mathfrak a$); seen in the text extract. Lemma 3.4.1:
  two index slips reported by a reader agent.
- Morel ms pp. 74 to 80: slips of indices, "in $F[T]$" for $\mathcal{O}_v[T]$, the restatement of
  Theorem 2.27 (ii) without the unit, $P$ "monic" where irreducible is meant (reported by a reader agent).
- Morel ms, found while building milestone 1 (all to check on the page images again before entering):
  (B2) as printed (p. 47) lacks the factor $-\langle-1\rangle$ of Proposition 2.17 (2); p. 54, the proof of
  Lemma 1.43 quotes (B4)(ii), which does not cover a smooth $y_0$ ramified over $R$; (B5) (p. 55) takes the
  uniformizer in $\mathcal{O}_{X,y_0}$, and for a unit of it that is not a unit at $z$ the statement looks
  false for Milnor–Witt K-theory (read on paper); p. 59, Lemma 1.47, $y_1$ corresponds to $\pi_1$, not $\pi_0$.
- Ormsby–Röndigs: the range with $2n$ in the introduction against $n$ in Corollary 4.9; `CharZero` in our
  entry against characteristic not 2 in the source (reported by a reader agent).
