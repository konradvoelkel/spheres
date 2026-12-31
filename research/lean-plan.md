# The Lean library: direction, decisions, open work, traps

For somebody who programs in Lean and wants to continue the library in `lean/`. How to build it, prove a statement and raise the pin is in
[`lean/README.md`](../lean/README.md); how files are written, in [`lean/STYLE.md`](../lean/STYLE.md); what each definition says and what about it is
not proved, in `SPEC.md` §8.1; the current counts, in `STATUS.md`. Small open points of single files are in §3.8.

It replaces nine older notes (`lean-track-plan.md`, `lean-next-steps.md`, `lean-superstructure.md`, `lean-refactoring.md`, `tauceti-plan.md`,
`interim-plan.md`, `lane-handovers.md`, `lean-wanted-lemmas.md`, `cloud-work-packages.md`) and `tauceti-prs/`; git has them, for example
`git show 506d09df:research/lean-track-plan.md`. §2 keeps their numbers of decisions, which the changelog and the code cite.

A route marked **ours** is an argument checked by reading, not in Lean and not refereed. Sizes: **S** one or two files, **M** several files, **L** a theory
of its own.

## 1. Where the library stands and where it goes

**Goal** (Konrad, 2026-12-18): a human can follow a plain-text argument generated from beautiful Lean code; in the end the whole atlas is checked in Lean.

**State.** The generator writes a statement for every atlas item that can be stated, always on real definitions, never on an axiom of ours. Proved
are first of all: Freudenthal's theorem for spheres, the stems 0, 1 and 2, the low homotopy groups of the classical groups, of $G_2$ and of $F_4$, the vanishing
ranges, the fixed-point ranges and the small weights over $C_2$, the first homotopy sheaves of $\mathbb{G}_m$, and Ext over the Steenrod algebra for $t\le 30$.
The definitions of motivic and $C_2$-equivariant homotopy theory are frames built here (fibrant simplicial presheaves, sequential spectra).

**Direction** (Konrad, 2026-12-21): statements first. TauCeti builds its general homotopy theory now, with ∞-categories, and motivic homotopy theory
will be a localization inside it. A proof on our own frames would have to be rewritten when that lands. Until then:

1. write **statements**, including the hard theorems that our definitions silently rest on (§3.2);
2. prepare the **rebase**: each frame gets an interface of characterizing lemmas, so that TauCeti's object can take its place by a local change (§3.3);
3. **prove** only on ground that TauCeti will not replace: classical homotopy theory on TauCeti's spaces, the groups, algebra, Ext.

The roadmaps to watch, all pull requests of `TauCetiProject/TauCetiRoadmap`:

| Our construction | What will supply it |
|---|---|
| simplicial presheaves on a site, Nisnevich and $\mathbb{A}^1$-local spaces, $\pi_{a,b}$ | #7211 `UnstableMotivicHomotopyTheory`, on #5273 and #2270 (∞-categories) |
| `MotSpectrum`, `SH(S)`, `StablePi`, `η` | #6633 `MotivicHomotopyAndCobordismDictionary`, #7173 (stable ∞-categories) |
| $C_2$-spaces and $C_2$-spectra, `SH(C₂)`, fixed points | an equivariant roadmap planned by Fabio Neugebauer |
| the stable frame, completions | #7173, `GeneralizedCohomology` |
| Freudenthal, suspensions, stable stems | `HomotopySpheres` 3A, `GeneralizedCohomology` G2.5 |
| Bousfield localization, model structures | `ModelCategoryTheory` (merged 2026-12-11), #7260 |
| Grothendieck–Witt and Witt rings, $K^{MW}$ | our draft `research/roadmaps/MilnorWittKTheory/`, `QuadraticFormInvariantsPartII` |

**Paused until then**, not abandoned: the Betti realization as a functor on the stable homotopy categories; the values $\pi_{b,b}$ of the smash powers of
$\mathbb{G}_m$; stability (§3.6); model structures and base change for motivic spaces.
**The pause ends** when #5273 and #7211 are merged and two questions are answered: who owns `GW` of symmetric bilinear forms, and where Morel's unstable theory
goes. Then the statements move onto TauCeti's definitions, with §3.2 as the checklist.

**Out of reach of small work**, whatever the frame: the stems from 3 on and most values beyond them; Adams' theorem on the image of $J$ (`j_stable_injective`,
`j_stable_surjective`; without the $e$-invariant only degree 1 is accessible); Bott periodicity (`su_stable_z`, `so_stable_*`, `sp_stable_*`), which neither mathlib
nor TauCeti has; the values with $K^{MW}$, which need Morel's connectivity and Hurewicz theorems (`morel_vanishing`, `motivic_stable_vanishing`).

## 2. Decisions in force

By Konrad unless a line says otherwise. Two lists of the old plan both used the numbers 8 to 12; here **D** marks the decisions of 2026-12-18 and **C** the
choices made by whoever wrote the code, each reversible. A bare number in code or documents means the third table, except "decision 11", which is D11.

| No. | Decision | Reason |
|---|---|---|
| D1 | `cd k ≤ 2` is `TauCeti.cohomologicalDimension (Field.absoluteGaloisGroup k) ≤ 2`, the supremum over all primes | the definition of the source (Ormsby–Østvær, arXiv:1310.2970v2, Definition 1.1) and Serre's |
| D3 | A cell without even a bound counts as open, not as missing a statement | there is nothing to state |
| D4 | The completed motivic sphere is given by its universal property, and a completed statement speaks of every completion | no cofibres or homotopy limits needed. The price: **existence is not proved**; without it the statements are empty. That it is the completion of the literature rests on two arguments (ours): ℓ invertible on the homotopy sheaves of $Z$ means $Z/\ell=0$, and the class of such $Z$ is closed under suspensions. A value ℤ is read as $\mathbb{Z}_\ell$ |
| D5 | An item over a field with the characteristic inverted is stated on groups, $\pi(k)\otimes\mathbb{Z}[1/e]$ | the sources do so; that the sections of the localized sheaf agree over a field is not proved in Lean. One function of the generator, `tensored` |
| D6 | The notation of `aww_rational_hopf`, `aww_rational_hopf_real`, `W_half_pi_s`, `W_tors` was changed in the data so that the generator can read it | the content is the same |
| D7 | The base $\mathbb{F}_q$ carries `ringChar k ≠ 2` | its label says $q$ odd |
| D8 | $G_2=\operatorname{Aut}(\mathbb{O})$, $F_4=\operatorname{Aut}(H_3(\mathbb{O}))$ | the usual definitions; that they are the compact simply connected groups is classical, not in Lean |
| D9 | $E_6$, $E_7$, $E_8$ in Yokota's forms (arXiv:0902.0431v1: §3.1 with Theorems 3.1.1 and 3.9.2; §4.2 with Theorem 4.9.2; Theorem 5.1.1 and §5.5 with Theorem 5.5.5). The numerical test `lean/numerics/yokota_check.py` stays out of `check.sh` | another model of $E_8$ would hide Serre's theorem. Lemma 4.1.1 and the Jacobi identity are proved in Lean; for $E_8$ the dimension 133 of $\mathfrak{e}_7^{\mathbb{C}}$, that $\tau\tilde\lambda$ is an automorphism, and the positivity and invariance of the form are checked only numerically. The form uses the constant ⅓ of $\tfrac13\operatorname{tr}(\tau\lambda\Phi_1\tau\lambda\Phi_2)$, from his Theorem 4.5.2; a wrong constant would give a smaller group |
| D10 | Yokota's misprint (§7) is not entered in the data | Yokota is not a reference of the atlas |
| D11 | One orientation of the realization maps, the stable one | two conventions differed by a sign. The unstable maps changed by $(-1)^{i(i+1)/2}$, $i=a-b$, computed by hand, not in Lean; the convention is in `Realization.piGrpToFix` |
| D12 | Discrete valuation rings in Morel's files, and one definition of $GW_n$ for all $n\ge1$, come last (confirmed 2026-12-21) | they prove nothing new; do them when the theories go upstream, or a statement where 2 is not invertible needs them |

Choices made with the code on 2026-12-18:

| No. | Choice | To undo, or what is open |
|---|---|---|
| C4 | Our own exporter for the page of an argument, not LeanArchitect; look at Verso Blueprint again when it has a licence. The page type "Proof" is not on the public site yet | LeanArchitect ignores docstrings and has to be imported |
| C8 | A quotient $A/n$ inside a value completed at $p$ is read as it stands ($K^M_2/8$) | `_killed` in `scripts/atlas/lean_terms.py` |
| C9 | Two completed items carry the bound on `cd` for all primes, where the source needs one prime | the statements are weaker than the theorem, not wrong |
| C10 | $q$ for a $p$-adic field is the number of elements of the residue field of its valuation ring (Konrad, 2026-12-21) | `residueOrder` in `Theory/Foundations/PadicFields.lean` |
| C11 | CI checks a pull request with `LANE=1` | `.github/workflows/ci.yml` |
| C13 | `theorem` is a step on the page of an argument, `lemma` is folded | one constant in `scripts/argument_page.py` |
| C14 | New docstrings use LaTeX, and "Proof: …" as a second paragraph | |
| C15 | The debt report is a test for an area once it owes nothing | `CLEAN` in `scripts/lean_debt.py` |
| C16 | `SerreFiveLemma.lean` stays as a corollary of TauCeti's `isNConnected_of_commSq` | no Lean file needs it |
| C17 | The boundary map of a fibre sequence is defined for every identification of the cube coordinates (`boundaryOf c`) | that two of them differ by $(-1)^n$ is **not proved**; needed once a statement names the image of a generator |
| C18 | The interface is `TauCeti.IsFiberSequence` | one rename, before it is offered |
| C20 | The evaluation maps of the classical groups are the first column $A\mapsto Ae_0$ | its fibre is the block $\operatorname{diag}(1,B)$ along which the atlas stabilizes |
| C21 | `StarNormSqClass K` ($\bar a a=\lVert a\rVert^2$) is a class of ours | decide before offering it |
| C22 | A motivic group with fixed primes inverted is its tensor product with $\mathbb{Z}[1/N]$, as before for the characteristic (Konrad, 2026-12-27) | `TENSOR_KINDS` in `scripts/atlas/lean_terms.py` |
| C23 | $\mathbf{I}^n$ is the image of $\eta^{n+1}\colon\mathbf{K}^{MW}_n\to\mathbf{W}$, and $\mu_n$ as a sheaf the $n$-torsion of $\mathbb{G}_m$ (Konrad, 2026-12-27) | $\mathbf{I}^1\cong\mathbf{K}^{MW}_1/h$ is proved in Lean where 2 is invertible; characteristic 2 and $n\geq2$ are not (§3.2) |

Numbers used without a letter:

| No. | Decision | Reason, or what is open |
|---|---|---|
| 22 | "Complete at ℓ and η": at most one map from every object on which ℓ, or η, acts invertibly (choice) | that this is the localization at $\mathbb{1}/(\ell,\eta)$, and that our η is the Hopf map, is not formalized |
| 23 | The orthogonal of a class of objects, stated without zero morphisms, is `ObjectProperty.rightOrthogonal'`, after mathlib's `rightOrthogonal`; "complete" is used for completions only | `ℤ` is in the orthogonal and not ℓ-complete. Mathlib's own notion replaces ours once `SH(S)` has zero morphisms |
| 24 | $\mathbf{kq}$ where 2 is not invertible has no statement by a definition of ours. Since 2026-12-21: a symbol whose definition would hide a theorem may be stated with that theorem as an explicit hypothesis | the source uses homotopy symmetric forms (Calmès–Harpaz–Nardin), ours is Schlichting's spectrum |
| 26 | $\pi_1(\mathbb{P}^1)$ is stated as "there is a free strongly $\mathbb{A}^1$-invariant sheaf of groups on $\mathbb{G}_m$ with this sheaf of groups" (choice) | kept for now, with Čech classes. Stronger would be "θ is universal", or TauCeti's `NonabelianH1` instead of the classes |
| 27 | `pi_1_0_of_s_2_1` cites Lemma 6.23 and Definition 7 of the introduction of Morel's manuscript too | they define the free strongly $\mathbb{A}^1$-invariant sheaf of groups that the Lean statement speaks of |
| 28 | The degree of the characteristic map is stated with a generator at each base point | the sign between the base points is not proved |
| 31 | The statements on the characteristic map are over ℝ only | over ℂ and ℍ the cone loop is null-homotopic, so they would say nothing |
| 32 (a) | "Completed at $p$" on an unstable sheaf of abelian groups: $F\otimes\mathbb{Z}_p\cong V\otimes\mathbb{Z}_p$, only for a finite $p$-group $V$ (2026-12-19) | $\otimes\,\mathbb{Z}_p$ is the completion only for finitely generated groups; here it still gives the $p$-primary part. A completion of sheaves may replace it, with this reading as a lemma |
| 33, 34 (b) | `SH(C₂)` is built first; $C_2$-spaces are presheaves of pointed simplicial sets on the orbit category (2026-12-19) | as on the motivic side |
| 35 (b) | A rule whose range contains cells of different kinds is cut in the data, one rule per range (2026-12-19) | the generator does not split ranges |
| 36 | "Rationally 0" on a sheaf of groups: every section is locally of finite order; a cell of pointed sets stays without a statement (2026-12-19) | needs no localization; a real rationalization of sheaves comes later, with this as a lemma |
| 37 (b) | One frame of presheaves (`Theory/Presheaf/`) with the motivic and the $C_2$-spaces as instances (taken with the code, 2026-12-19; Konrad can overturn it) | in the spirit of 34 |
| 38 (a) | A Betti realization functor $SH(\mathbb{R})\to SH(C_2)$, then the map of completed spheres by the universal property (2026-12-20) | on groups, "π of the completion is $\pi\otimes\mathbb{Z}_p$" may not say what the sources say near weight 0 (Gheorghe–Isaksen warn). The statements are built by the right adjoint (2026-12-29, `lean/DEFINITIONS.md` §9); the functor is paused |

Decisions without a number:

- **Nothing leaves the repository** (mathlib, TauCeti, Zulip) without Konrad's word, each time.
- **Folders** (2026-12-20): one folder per subject under `Theory/`, which import each other without a cycle. `Simplicial/` imports no other; `Morel/` imports
  `MilnorWitt/`, never the reverse; `Motivic/` imports none of `Realization/`, `KTheory/`, `MilnorWitt/`; `Classical/` neither `Equivariant/` nor `Groups/`;
  `Equivariant/` not `Realization/`; `Foundations/` not `Classical/`; `Presheaf/` not `Motivic/`.
- **Namespaces** (2026-12-20): `AtlasOfSpheres` is the root of the atlas. A general declaration moves to a library namespace when it becomes general; the old name
  stays for a while as a deprecated alias.
- **Modules** (2026-12-21): all files become Lean modules, from the bottom up. **Statements and proofs stay in one file** (2026-12-21): a module already keeps
  proofs out of what it exports.
- **PaperLib** (2026-12-10; `google-deepmind/formal-papers`): read it, do not copy it; its names would clash when TauCeti or mathlib take the same material. Write
  a lemma only when the proof of an atlas item needs it. Its `HopfDegreeObstruction.lean` rests on an axiom.
- **Verso docstrings** (2026-12-21): yes. The rules are in `lean/STYLE.md` §3; what is left is in §3.7.
- **Stability** (§3.6) is not started here; wait for TauCeti (2026-12-21).

## 3. Open work

In this order, unless TauCeti changes it.

### 3.1 Items without a statement

The packages in their order, with the items, the missing definitions and what stays without a statement: [`lean-missing-statements.md`](lean-missing-statements.md).
`build/lean.json` (written by `scripts/build_browser_data.py`) lists the items with the reason under `skipped`.

Details that the packages rely on: `research/motivic-groups.md` §6 (groups with an involution, the stable split $\operatorname{Spin}$, the first unstable sheaves);
the stable $J$ is built with the sign $+1$ (`JStableHom.lean`), its place in the generated statements waits for TauCeti's stable $SO$ (`HomotopySpheres` 4A.1), and the proofs
rest on Adams' theorem (`JStable.lean`).

What can make a statement false or weaker: completion is not a tensor product in general; complete the sphere, not its homotopy sheaves; where the data
say "not known to be onto", the statement must not say more. The source of `pi1_s1_gm_open` has an epimorphism onto $K^{MW}_i$ that the entry does not
record.

### 3.2 The theorems behind the definitions

Give each a named `Prop` in one place, with its source and locator, and use it as a hypothesis where a statement needs it: that our $\pi_{a,b}$ is Morel's
(`R X` is a motivic fibrant replacement); that the stable equivalences of $\mathbb{P}^1$-spectra are the $\pi_{*,*}$-isomorphisms (Jardine, *Motivic symmetric
spectra*, locator not checked), and the same for $C_2$; that `η` is the Hopf map; Elmendorf's comparison for $C_2$-spaces; that the realization maps come from a
functor; that completions exist; `GW` in characteristic 2; `GW00EqGWSm` and `GW1Comparison` (they exist as Props). §3.8 has the details under "behind …".

**The definitions of C23 are the ones the literature means** (task from Konrad, 2026-12-27). $\mathbf{I}^n$ is `FundamentalIdealPow` (`Theory/Morel/SmKTheoryMaps.lean`), the image of
$\eta^{n+1}$. Proved: its sections over $\operatorname{Spec}k$ are the powers $I(k)^n$ (`FundamentalIdealPow.range_sections`); and $\mathbf{K}^{MW}_1/h\cong\mathbf{I}^1$ over every perfect field in
which 2 is invertible (`kmwModHypIsoFundamentalIdeal` in `Theory/Morel/FundamentalIdealOne.lean`; for fields `degreeOneModHypEquiv` in `Theory/MilnorWitt/MilnorWittFundamentalIdeal.lean`).
Open, $\mathbf{K}^{MW}_n/h\cong\mathbf{I}^n$ in the other cases:
- **$n\geq2$** rests on the Milnor conjecture (through Arason–Elman 2001, Theorem 3.1), so it is out of reach: in Lean only with the injectivity of $K^W_n(F)\to I^n(F)$ as a named hypothesis.
- **Characteristic 2**: Morel's manuscript says only that Kato's theorem extends the result; no proof is written out. Our definition allows every perfect field.

Sources for fields: Morel, *Sur les puissances de l'idéal fondamental de l'anneau de Witt* (Comment. Math. Helv. 79, 2004), Theorem 2.4 (p. 692) with Remark 5.2 (p. 701); his manuscript,
Corollary 2.47 for $n=1$ and Remark 2.12 (p. 66) for the form $[u]\mapsto\langle u\rangle-1$. The two locators in the manuscript and Remark 5.2 were read by two sessions, the rest by one (2026-12-27).
The Lean proofs do not follow these sources line by line.

### 3.3 Less to rebase

- **An interface per frame.** Measure which proofs see through the definitions, state the characterizing lemmas, move the proofs onto them. Start with
  $\pi_{a,b}$, then `SH(S)` and `SH(C₂)`.
- **The stable frame, second part**, in this order: (1) a map of homotopy data from a compatible family of unstable maps, with the maps of sequences (`shiftBy`,
  `colimMap ≫ colimit.pre` as in `StableEta.lean`), of `stablePi`, and its lift by `Localization.liftNatTrans`; `piCast` belongs there; (2) `η` on it, and
  `EtaPeriodicComparison.lean` with it; (3) the twisted loops of both sides (`gmShift`, `gmRestrict`, `loopsP1`; `freeShift`, `sigmaLoops`) as one
  `SPshFrame.shiftLoops`; (4) `stablePi.isIso_ι` for every `HomotopyData`, and the start index `max(-w, w-s+2)`, now written three times, once.
- **Deprecated aliases** to delete once unused: all of `MotivicSpectrumHomotopy.lean` and `C2SpectrumHomotopy.lean`, and those in `MotivicSpectrum`,
  `MotivicCompletion`, `C2HomotopyData`, `C2Completion`.
- One name for each cast along an equality of degrees (`HomotopyGroup.castEquiv`), and the nine library duplicates listed in `lean-upstream.md`.

### 3.4 Classical homotopy theory (does not wait for TauCeti)

**The Gysin sequence.** Built (`SerreGysin.lean`, `SerreGysinHomology.lean`): for a Serre fibration $p$ into a CW complex, `1 ≤ d`, `H_n(K; H_q F) = 0` for
$q\notin\{0,d\}$, `range p ⊆ K` and $m\ge d+1$, the sequence
$H_{m+1}(K;H_0F)\to H_{m-d}(K;H_dF)\to H_m(E)\to H_m(K;H_0F)\to H_{m-d-1}(K;H_dF)$ is exact. Missing:

1. the classical form $H_{m-d}(B)\to H_m(E)\to H_m(B)\to H_{m-d-1}(B)$ for a sphere bundle: over a simply connected base the local systems are trivial;
   use $H_*(S^d)$ and TauCeti's `twistedHomology` (300 to 500 lines, in `Theory/Foundations/`);
2. low degrees: $H_m(E)\cong H_m(K;H_0F)$ for $m<d$, onto at $m=d$ (40 to 80 lines);
3. any base, by `arbitraryBaseSerreSpectralSequence…TwistedHomology` and `serreSpectralObjectPullbackAbutmentIso` (80 to 150 lines). Bundles over CW complexes
   do not need it.

**Blakers–Massey, and Freudenthal for $n$-connected spaces.** No atlas statement depends on them, and TauCeti plans them. The route is Rezk's
([*Proof of the Blakers–Massey theorem*](https://rezk.web.illinois.edu/freudenthal-and-blakers-massey.pdf), 19 January 2015, 9 pages, read in full) with one change
(ours, not checked in Lean): his fibrewise truncation and descent (1.11–1.16) are replaced by Hatcher, Proposition 4K.1 (pp. 476–478), which only subdivides a cube.
For that the maps of fibres must be isomorphisms up to a degree **and onto in the next**; they are, by his Lemmas 1.10 and 3.5, or by a section (the right
square of (2.2)). For Freudenthal put $G=\Omega\Sigma X$ and compare the rows $X\leftarrow X\vee X\to X$ and $G\leftarrow G\times X\to G$: both homotopy pushouts are
contractible, both squares cartesian in a range, so $\sigma:X\to G$ is highly connected. Also read: Hatcher, Theorem 4.23 and Corollary 4.24 (pp. 360–361); May, *A
Concise Course*, chapter 11 §3 (pp. 86–89), who only sketches the dimension count. Not read: arXiv:1605.03227, arXiv:1703.09050.

Rezk's "$n$-connected map" is `IsNConnected f (n+1)` in TauCeti; Freudenthal for $S^n$ uses degree $2n$, Blakers–Massey, in his $m$, $n$, degree $m+n+2$. The packages:

- **F1**, built: `IsCartesianUpTo` and its gluing over two open sets, `IsCartesianUpTo.of_isOpen_cover`. The hypothesis is on the squares from the part over
  $U\cap V$ to the parts over $U$ and $V$; a condition on the three parts one at a time is not enough (counterexample in the header).
- **F2**: `IsCartesianUpTo h (m+1)` if and only if the maps of homotopy fibres are `IsNConnected m`. Built: a square cartesian up to $m+1$ over contractible homotopy
  fibres of $f$ makes $f'$ $m$-connected (`IsCartesianUpTo.isNConnected`). **The converse** is open; the plan is ours, 600 to 900 lines, nothing written.
  Let $P$ be the mapping path space of $f$ and $W=\{(w',\Gamma)\mid\Gamma:I\to P,\ \mathrm{endpoint}\circ\Gamma$ constant $=b(\mathrm{endpoint}\,w'),\ \Gamma_0=\mathrm{map}\,w'\}$, over
  $Q=Y'\times_Y P$ by $(w',\Gamma)\mapsto(\mathrm{endpoint}\,w',\Gamma_1)$. Its fibre over $(y',w)$ is the homotopy fibre of the map of fibres, so it is
  $(m-1)$-connected (`isNConnected_iff_of_mem_serreFibrations`, `MappingPathSpace.isWeakHomotopyEquivalence_incl`).
  (a) $W\to Q$ is a Serre fibration: a lift over a square with `openBox` data, from `exists_lift_pathsIn`.
  (b) Sections extend from $\partial I^i$ to $I^i$ for $i\le m$: contract the cube, lift the homotopy on $\partial\times I$, fill the end in the fibre by
  `exists_extension_cubeBoundary`, lift over the pair $(I^i\times I,\ \partial\times I\cup I^i\times 1)$.
  (c) Assemble: $\Psi_0$ from `exists_lift_pathsIn` (with `W := univ`), $v\,z=(\varphi'z,\Psi_0(1,z))$, $\hat w\,z=(\psi'z,\mathrm{const})$; (b) gives $\Psi'$ and paths $\Gamma_z$ in the
  fibres from $\mathrm{map}(\Psi'z)$ to $\Psi_0(1,z)$; one more `openBox` lift over $I_s\times I_t\times I^i$, over $K_s(t)=\varphi((1-s)\min(2t,1)+st,\,z)$, sides fixed, starting at $s=0$ with
  $\Psi_0(2t,\cdot)$ followed by $\Gamma$, is $\Psi$ at $s=1$.
  Also open: the fibres of a fibration that is a homotopy equivalence are weakly contractible; pasting and invariance.
- **F3**: $S^n\vee S^n\to S^n\times S^n$ is $(2n-1)$-connected: one $2n$-cell is attached (S).
- **F4**: the homotopy pushout of $G\leftarrow G\times X\to G$ is contractible: pull the path fibration back along the two open cones of $\Sigma X$. Rezk gives this
  in one sentence (M). **F5**: the right square of (2.2) does not commute strictly for ordinary loops; use Moore loops or the open-cover form of F4.
- **F7**: connectivity of joins (Rezk 1.9, 1.10) by CW approximation, then Freudenthal for $n$-connected spaces. `isNConnected_succ` in `Freudenthal.lean` holds for
  every map to a simply connected space and may shorten it.
- **F8**: Blakers–Massey: reduce to a contractible pushout (his §3.2), diagram (3.3), Lemmas 3.4, 3.5, 3.7, then 4K.1 again (L).

**Wanted lemmas** found in neither library: Blakers–Massey; Freudenthal for general spaces; the Hopf invariant 2 of $[\iota_2,\iota_2]$; a permutation of cube coordinates
acts on $\pi_n$ by its sign (C17). The Whitehead product is in PaperLib (`WhiteheadProduct.lean`, known from a catalogue only), as is the degree of self-maps of
spheres (`Sphere/Degree.lean`, `HopfClassification.lean`, read; commit `91adefe6`). Excision is in progress in `joelriou/excision`.

**Ext over $A(1)$ and $A(2)$** (M): statements for the tables classically and over ℂ ($t\le40$ and $t\le100$) in the form of those over $A$; measure the cost
of the build before stating 1,864 and 5,100 classes.

### 3.5 Over $C_2$

- **The forgetful map in other weights.** Done: stems 1 and 2 in the weights 0 to 5, except `s2_w0`, by composition with the even Hopf map of weight 4 (`EquivariantHopfShift.lean`), and `s1_wm1` (`EquivariantNegOne.lean`).
  Open: `s2_w0` and `s3_w1`, which say the same up to $\pi_2$. They need that $\eta^2$ is not an underlying class in weight $-1$; composition with the even Hopf map reduces this to
  $\eta^3\neq0$ in $\pi_3$, which is not in the library. Also open: $\eta$ in the weights $-3$ and below.
- **The stable underlying map** $\pi^{C_2}_{s,w}\to\pi^s_s$, in this order: (1) the sign suspension for $b=0$: `repCube 0` is the south pole; show `smash 0 0 0 1 (southPole, c) = c`
  coordinatewise (`dep = 2`, `den = 4`), so `signCubeSmash 0 = repCube 1`; (2) the two permutations act by $\pm1$: `permSphere (signPerm p q)` has degree
  $(-1)^{p-q}$, but acts by a sign only stably, since $(-\iota)\circ\alpha=-\alpha+[\iota,\iota]\circ H(\alpha)$; `congrEquiv (trivRot a b)` is $(-1)^b$ for $n\ge2$;
  (3) `sphereSuspensionHom` commutes with a reindexing that fixes the last coordinate, hence the ρ-suspension; (4) signs $\varepsilon_n$ that make a cocone. Then: `C2StablePi` does not
  depend on its start, and `c2Stab` is a homomorphism.
- `fixed_points_split_2w` (a section on the line $s=2w$, $0\le w\le30$) does not follow from the square $f\wedge f$, which is not additive there; no route is written.
- **Spheres as one-point compactifications** (L, optional): `LSph V` as the one model, its smash product by $x\wedge y=(x,y)$; about 1,500 lines would become 300 to
  400. Open: fixed points, $S^0$, and `ComplexRealization.lean`.

### 3.6 Motivic homotopy and stability (paused)

- **V6**, `simplicial_sphere_degree`: $\pi_{s,0}(S^{s,0})=\mathbb{Z}$. The other items on simplicial spheres are proved (`SphereContraction.lean`, `CircleContraction.lean`): the fibrant
  replacement $R$ of $S^s$ maps to the locally constant functions $C(-,K)$ into a Kan complex $K\simeq S^s$, injectively on homotopy groups, and over a connected scheme this is a
  weak equivalence $R(V)\to K$. Open: from there to the sheaf $\pi_s(K)$ (S–M), and that $\pi_s(K)=\mathbb{Z}$, which needs $\pi_n(K)\cong\pi_n(\mathrm{Sing}|K|)$ (below); for $s=1$
  one can take $K=B\mathbb{Z}$.
- **$\pi_n(K)\cong\pi_n|K|$ for a Kan complex $K$** (the route; nothing proved). The statement, for $\eta:K\to\mathrm{Sing}|K|$ the unit (typechecked with `sorry` at TauCeti `7e5df54`):
  `Function.Bijective (KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app K) rfl)`, for every vertex. It is the same as `anodyneExtensions (sSetTopAdj.unit.app K)`
  (`anodyneExtensions_iff_isWeakHomotopyEquivalence`; $\eta$ is mono and $\mathrm{Sing}|K|$ Kan).
  **There already** (TauCeti; names and module headers read, proofs not): $\pi_{n+1}(\mathrm{Sing}X)\cong\pi_{n+1}X$ (`TopCat.toSSetPiEquivHomotopyGroup`), so the statement gives
  $\pi_{n+1}K\cong\pi_{n+1}|K|$ at once; $\pi_0$ (`bijective_mapπ₀_unit`); the long exact sequence of a Kan fibration (`KanComplex/HomotopySequence`); $p$ is a Serre fibration if and only if
  $\mathrm{Sing}\,p$ is a Kan fibration (`SerreFibration.lean`); $|X\times Y|\to|X|\times|Y|$ bijective, a homeomorphism if one is locally compact (`Realization/Prod`); Whitehead for Kan complexes;
  anodyne maps and combinatorial weak equivalences realize to homotopy equivalences. **Not found** in mathlib or TauCeti (by search): the statement, minimal fibrations, $|p|$ for a Kan fibration $p$.
  **Route (recommended): Quillen's theorem, $|p|$ is a Serre fibration, then loops.** Sizes are guesses.
  1. $|p|$ is a Serre fibration if $p$ has the right lifting property against all monomorphisms (S, 60 to 100 lines). $p$ is a retract over $B$ of the projection
     $B\times E\to B$; a map from a cube into $|B|\times|E|$ lands in finite subcomplexes, where `prodComparison` has a continuous inverse.
  2. A Kan fibration has a minimal subfibration that is a deformation retract over the base, with $p=q\circ r$, $r$ as in 1 (missing, M–L, 500 to 700 lines).
  3. A minimal fibration over $\Delta^n$ is a product (missing, M, about 300).
  4. $|q|$ is a Serre fibration for minimal $q$: local triviality over the CW complex $|B|$ (missing, the hardest, 300 to 600).
  5. The fibre: $|p^{-1}x|$ is the fibre of $|p|$ (missing, S, about 80: a point has one representative in the interior of a nondegenerate simplex).
  6. Induction on $n$ over all Kan complexes: the path fibration $PK\to K$ with fibre $\Omega K$ (`Fun(Δ[1], K)`), $PK$ contractible; compare its sequence with that of
     $\mathrm{Sing}|PK|\to\mathrm{Sing}|K|$, a Kan fibration by 4, whose fibre is $\mathrm{Sing}$ of the fibre; five lemma, with care for the pointed sets in degree 0 (S–M, 200 to 300).

  About 1,500 to 2,100 lines in all. The mathematics of 2 to 4 is the textbook one (Gabriel–Zisman; Goerss–Jardine, chapter I), **recalled, not read**: read it first.
  **First lemma: step 1.** It is independent of the rest, and 2 to 5 give a theorem TauCeti may want by itself; look there before starting.
  **Alternatives.** (a) Simplicial approximation: deform every $(\Delta^n,\partial)\to(|K|,K)$ into $K$, with $K\to\mathrm{Ex}^\infty K$. In `openai/math` (local copy of selected files,
  statements only) there is $\mathrm{Ex}^\infty$ (`SimplicialSet/KanQuillen.lean`, `weakEquiv_unit`), approximation into nerves of finite posets, and a reduction of the unit for all
  simplicial sets to such posets through excision-like gluing; the theorem itself was not found. Several times longer. (b) Only what V6 needs: $s=1$ with $K=B\mathbb{Z}$. No shortcut
  was found for $s\ge2$: taking $K=\mathrm{Sing}\,S^s$ needs the unit of the simplicial sphere, the same theorem.
- **M5–M9**, packages for missing statements. M5, the completed sphere, exists by its universal property (D4); a construction as $\operatorname{holim}\mathbb{1}/\ell^n$ needs
  cofibres. What M6 (completed values), M7 (completed map rules) and M9 (`Hmot`) left is in §3.1; M8 (stabilization on sheaves of sets) is done. In `lean-track-plan.md` M5 and
  M6 meant the two points of D12.
- **The Betti realization**: points, fixed points and products are built (`BettiPoints.lean`, `BettiRealization.lean`). Left: the pointed functor with smash
  products (M), the functor on spectra (M + M), that it preserves π-isomorphisms (L or more), and the comparison of the $C_2$ 2-completion with the
  (2, η)-completion, where Gheorghe–Isaksen warn.
- **Stability**: fibre sequences of spectra are cofibre sequences. Both completions need it. It rests on Freudenthal for $n$-connected Kan complexes and on
  Blakers–Massey, or on a homotopy from the cyclic permutation of $(S^\rho)^{\wedge3}$ to the identity. Routes: (a) spaces first, then transport along `Sing`,
  which needs $\pi_n(K)\cong\pi_n(\mathrm{Sing}|K|)$, not in TauCeti; (b) Kan complexes directly. Stating it only for singular complexes does not fit, the levels are fibrant simplicial
  presheaves. For spaces one needs $\tilde H_q(\Omega\Sigma X)\cong\tilde H_q(X)$ for $q\le2n$, from the Serre spectral sequence or the James construction. First step
  either way: a simplicial `IsFiberSequence`.

### 3.7 The code itself

- **Modules.** Next: `Foundations/FibreLifting`, then in `Classical/` `SuspensionKernel`, `SphericalProducts`, `FreudenthalEven`, `HopfSplitting`, `SecondStem`, `FirstUnstable`,
  `Cover*`, `SecondStemValue`, and in `Groups/` `JStable`, `JStableHom`, `BottMap`, `G2*`, `RealificationSix`, `CharacteristicMapSix`, `DegreeFive`. The generated files come last. It
  pays: a changed proof in `FibreHomology` rebuilds in one minute what took nine.
- **Verso.** Our docstrings are in Verso, without roles on code spans, as in mathlib. A file offered to TauCeti needs a role on every code span (`docs/verso-docstrings.md`
  there); add them when it is offered. References stay plain text: mathlib's `cite` role needs a `docs/references.bib`, which we do not have.
- **Long declarations**: `IsPartialLift.exists_union`, `exists_lift_of_contracting` (`CartesianUpTo`), `exists_of_mem_gridBox` (`CubeSubdivision`), and some in `HopfBundle`,
  `CoverProducts`, `CoverHomology`, `EtaleCoordinates`, `Valid.exact` in `Steenrod/`. In `Morel/` two splits are clear: `flag_swap_zero_one` (the regular local ring
  $A/(x_0,x_1)$ and its residue map) and `pullback_eq_map_restrictAlong` (the local ring of the graph at `ker`, flat and formally smooth). `Morel` can join `CLEAN` after the
  `linter.overlappingInstances` warnings (`[IsDomain A]` beside `[IsRegularLocalRing A]`).
- **Repetitions**: `MotivicSteenrod`/`SteenrodAlgebra` and `MotivicResolution`/`SteenrodResolution` over one base ring (changes the types of statements); the block embeddings
  (`fromBlocksOne α 1 m = cornerBlockSucc` up to reindexing); users of TauCeti's raw exact sequence (`EquivariantFixedBoundary`, `Freudenthal`, `CartesianFibres`,
  `ClassicalGroupsValues`) onto `IsFiberSequence`.
- **Better notions**, each compiled once as a test unless marked: the grading of $K^{MW}$ from its universal property, and $GW(F)\cong K^{MW}_0(F)$ as rings; duality with
  `dual` and `cone` reducible for instances; symmetric forms as a functor $X\mapsto\{\varphi:X\to DX$ symmetric$\}$ (only read); one smooth site, the schemes of finite type being
  dense; discrete valuation rings (D12, a guess; compare Feld's Milnor–Witt cycle modules first).
- **References**: many files in `Foundations/`, `Classical/`, `Steenrod/` and `ForTauCeti/` have no References section; it needs reading at a locator. The docstring of
  `MotivicSpectrum` should say that the definition is meant for noetherian bases of finite dimension (ours).

### 3.8 Open points of single files

Moved here from `TODO.md` on 2026-12-26. What a definition rests on and what about it is not proved is in `SPEC.md` §8.1.

- Unstable C₂ (`Equivariant.lean`, `RepSphereSmash.lean`, `EquivariantSmash.lean`, `EquivariantHomotopy.lean`,
  `EquivariantSuspension.lean`, `EquivariantStable.lean`, `EquivariantFixedPoints.lean`, `lean/DEFINITIONS.md` §2): that `C2StablePi` does not depend on the start of its sequence, and
  that `c2Stab` is a homomorphism for `a > b` and does not depend on the term it goes through; the underlying map of the stable stems:
  both suspensions are compared with TauCeti's up to coordinate permutations (`EquivariantUnderlying.lean`), what is open is
  the sign suspension for `b = 0` (`S^{0σ} = S⁰`, smashing with the south pole), that the two permutations act by `±1`
  on the stable stems, and with that a cocone of the underlying maps on the `ρ`-suspensions, up to signs. For the fixed-point map `c2StableFixedPoints`: that it commutes with `c2Stab` and the unstable
  `c2FixedPoints` (the same two identities, through `c2SuspensionIter` and `c2SignSuspensionIter`), and the proof of
  `fixed_points_split_2w`.
- Refactoring towards mathlib (§3.3, §3.7). Konrad decides when a file of
  `research/lean-upstream.md` goes upstream. Small things left:
  - `essentiallySmall_homologicalComplex` (`GrothendieckWittSheaf.lean`), `isDistinguishedAt_of_dvd`, `prime_coe`: TauCeti has
    them, in modules that are not built in our copy of its package. The first switch is compiled, one import for about 50 lines.
  - `DualSteenrod` (`Theory/Steenrod/`): TauCeti has the same bialgebra as `MilnorHopfAlgebra (ZMod 2) 2`, with an antipode; replace ours
    (`research/lean-upstream.md`, "Since the pin of 2026-12-24").
  - Two names for one theory: `milnorWittTheory n` and `milnorWittResidueTheory.unramifiedTheory n`.
  - Casts along equal degrees exist several times: `SpherePi.castHom`, `castHom₂`, `SpherePi.cast` and `spherePiCast`; `C2Pi.cast` and
    `C2Pi.castHom`; `sphereCast` and `sphereCongr`. One multiplicative homomorphism each would do (definitions change).
  - `stablePiSequence` next to the sphere spectrum's `piSequence` (equal by `rfl`).
- Motivic sheaves (`SmoothNisnevich.lean`, `lean/DEFINITIONS.md` §4): that `Sm/k` of finite type gives the same sheaves.
- Behind $\mathbf{KQ}$ (`HermitianKSpectrum.lean`): the four steps of its header that identify it with the spectrum of
  the literature. The first to try: the space of the contractible complexes is contractible.
- Behind the effective cover (`EffectiveCover.lean`): that $E\to E^{lf}$ is a $\pi_{*,*}$-isomorphism, and that
  $f_0E\to E^{lf}$ is one on $\pi_{s,w}$ for $w\ge0$.
- Behind `EtaPeriodicPi` (`EtaMotivic.lean`, `lean/DEFINITIONS.md` §6): that `η` is the Hopf map (the map `η` on
  `StablePi` and the agreement of the two colimits are proved, `EtaPeriodicComparison.lean`).
- "rationally 0" done properly (Konrad, 2026-12-19): for now a sheaf of groups is "rationally 0" when every section is locally of
  finite order (decision 36 of `research/lean-plan.md`), and the cells of sheaves of pointed sets have no statement. Later a real
  rationalization of sheaves of nilpotent groups and of pointed sets (mathlib has no localization of nilpotent groups), with the present
  reading as a lemma about it.
- On hermitian K-theory: the comparisons `GW00EqGWSm` and `GW1Comparison` are Props, neither proved nor assumed; the comparison in negative degrees is later (`research/lean-k-theory-sheaves.md` §3).
- Motivic homotopy theory (`MotivicHomotopy.lean`, `MotivicHomotopySet.lean`, `MotivicPoint.lean`, SPEC
  §8.1): `π_{a,b}` is a definition at all three levels (`a ≥ b` sets, `a ≥ b + 1` groups, `a ≥ b + 2` abelian), and
  the set level is the underlying sheaf of sets of the group level.
  Open, in the order of what a statement needs first:
  the comparison of the abelian level with the other two (the presheaves of groups are commutative for `a ≥ b + 2`,
  `isCommPresheaf_motivicPiPresheaf`; the abelian level is still the sheaf of the abelianizations);
  functoriality of the three sheaf levels of `π_{a,b}` in `X` (the presheaves of groups are functorial,
  `MotivicNaturality.lean`; the presheaves of sets are not yet), and base change of spaces along `S' ⟶ S` (the
  spheres are pulled back from `Spec ℤ` by construction, not by a lemma);
  the base point of the set level (a sheaf of pointed sets);
  for the point (`MotivicPoint.lean`: the presheaves for `a ≥ b + 1` are trivial and the abelian sheaf is zero): the
  degrees `a = b` (that homotopic maps agree on `π₀`, and the end of the long exact sequence of the homotopy fibre),
  and that its sheaves of groups and of sets are trivial as sheaves.
  What the definition rests on and is not formalized: the weak equivalences and the model structure (Nisnevich-local,
  then `𝔸¹`-local; that `R X` is a fibrant replacement and `[S^s ∧ V₊, X] = π_s(R X(V))`), the homotopy category
  (mathlib's localization; the ∞-category by TauCeti's localization of quasicategories; the stable one is defined,
  see the next item), that the homotopy fibre of
  `Z(𝔾_m × −) ⟶ Z` is the derived `𝔾_m`-loops (behind the kernel formula; the splitting of its long exact sequence is
  proved, `MotivicLoopsPi.lean`), that the maps over all of the site have the same injective objects as the
  small set of representatives, and that the sheaves on `SmFtSite` (finite type) and on all of `Sm/k` agree (cover
  density).
- Behind the realizations (`RealizationMaps.lean`, `StableRealization.lean`, `StableC2Realization.lean`, `lean/DEFINITIONS.md` §9): that they are the maps of a realization functor on the homotopy categories,
  with the signs; their naturality; that the stable ones commute with the stabilizations (the complex one up to a sign).
- Behind the `ℓ`-completed spheres (`BousfieldKan.lean`): that the completion is a Kan complex, and the
  cosimplicial identities of the resolution (the definition does not use them).
  For the real `stab_motivic` (`MotivicStabilization.lean`): that the simplicial and the `𝔾_m`-suspension commute,
  so that the stabilization does not depend on the sphere `S^{2M,M}` it goes through; a map out of the group level
  `a = b + 1`.
- Behind the definition of the stable motivic homotopy sheaf `StablePi` (`lean/DEFINITIONS.md` §6;
  `MotivicStable.lean`, the colimit of `π_{s+2n, w+n}(S^{2n,n})` along the suspension maps). Not formalized: that
  the colimit does not depend on the start; for `SH(S)` (`MotivicSpectrum.lean`, the localization of the spectra at
  the `π_{*,*}`-isomorphisms): small hom-sets, its structure (triangulated, monoidal, `Σ^{s,w}`) and
  `π_{s,w}(E) = [Σ^{s,w} 𝟙, E]` in it. To read, not yet checked against a locator: that the stable equivalences of
  `ℙ¹`-spectra are the `π_{*,*}`-isomorphisms (Jardine, *Motivic symmetric spectra*), which the definition rests on.
  Not needed for the definition, open as a comparison: the generating maps over all of the site have the same
  injective objects as those over the representatives (isomorphic squares give isomorphic generators), and the left
  Kan extension of a generating map along `𝔾_m × −` is the generating map over `𝔾_m × U`; together they say that the
  `J` closed under `𝔾_m × −` has the same injective objects as the generating maps.
- The stable J-homomorphism: it is defined in Lean (`stableJHom`, `Theory/Groups/JStableHom.lean`), but the generator does not know it.
  Connect it, and the rules `j_so_injective` and `j_so_surjective` get statements (their proofs are Adams' theorems).
- Open problems with two stated alternatives (stems 70, 71, 82–87) as Lean statements.
- Ext in Lean beyond t ≤ 30 (over ℂ, classical, modulo τ): the fast check (`MotivicBitCheck.lean`) stops at 30 because it encodes ξ₁ to ξ₄ only. Next: a fifth variable, rows by weight and
  only modulo τ, one proof per degree; from t = 34 on `pairCheck` must allow units with a higher power of τ. The plan and the measurements are in `research/verified-programs.md` §7.
- PaperLib reused without depending on it (efforts `paperlib_*`):
  mirror its `adamsDenom` to kernel-check the values of `adamsM` (`Core.lean`) for $s=4,\dots,22$ (mathlib only,
  Apache-2.0 attribution).
  Each definition is read for fidelity before it is mirrored (PaperLib is
  machine-generated).
- Upstream (Konrad, 2026-12-10): offer `Equivariant.lean`, `RepSphereSmash.lean`,
  `EquivariantSmash.lean`, `EquivariantHomotopy.lean`, `EquivariantSuspension.lean` and `EquivariantStable.lean` to TauCeti, later to mathlib; first their conventions (file layout, naming, `module`, docs) and whether the based
  equivariant mapping space belongs in `Topology/Homotopy/Equivariant`.
- TauCeti (SPEC §8.8): move the nightly tag when TauCeti's
  HomotopySpheres roadmap lands the stems 1–6 (9.1–9.4) or the seventh stem (9A.1), and prove the matching cells. Freudenthal (3A.4) is there (TauCeti#75415, in our pin; by the James construction, for the same `sphereSuspensionHom` and `stableStem`): take theirs and drop our proof in `Freudenthal.lean`, keeping what the atlas adds (`bijective_stabClassical`, the connectivity of `σ` where it is used).
- The formalized Stacks project: not a dependency; re-check when
  it publishes tags and an olean cache, or shares a mathlib commit with a TauCeti tag.
- Mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.

## 4. Working rules

`STYLE.md` has the rules for a file. Besides them:

- **Done** means: the module builds; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no new `axiom`; the generated statement is proved
  **unchanged**; the page of its argument was read from top to bottom and can be followed.
- **No hypothesis is added and no definition changed to get a proof through.** If a route marked "ours" fails, stop and write down the exact goal.
- **Say at once when a definition contains a hard theorem** (Konrad, 2026-12-11).
- A new equivariant file is written for a group $G$ and a representation $V$ wherever its proof does not use $C_2$.
- One person at a time edits the generator (`scripts/sync_lean_stubs.py`, `scripts/atlas/`). A new notion comes as a Lean definition first, then as a term of the generator.
- One branch, one checkout, one `lean/.lake`.

## 5. Traps

**The machine.** Each checkout needs its own `lean/.lake` of 17 to 18 GB (2026-12-27); check `df -h` first. Packages cannot be shared by hard links: Lake writes absolute
paths into them. `git clone --local` of the packages works only if the copies are marked as partial clones too (`extensions.partialClone`,
`remote.origin.promisor`, `remote.origin.partialclonefilter`) and stand at the new revisions before `lake update`. A full build log can reach several GB: filter it,
never keep it whole.

**"incompatible header"** means an `.olean` of an older toolchain. `lake build <module>` for that module repairs it. A fresh checkout can also miss TauCeti modules;
build them one by one the same way.

**Raising the pin** (steps in `lean/README.md`). A pin raise costs a build of TauCeti from source: 20 to 31 minutes on Konrad's machine when it is free, 60 to 80 in CI. What broke so far:

| Raise | What broke | The fix |
|---|---|---|
| 2026-12-18, to `main-2026-12-17` (Lean v4.37.0), ten files | `Ideal.comap` takes a ring homomorphism; `Finsupp.single_apply` compares in the other order; renamed lemmas | follow mathlib. TauCeti had Milnor's exact sequence for $F(T)$ by then, so ours went |
| 2026-12-21, to `main-2026-12-20` (Lean v4.38.0-rc1), 21 files | `Nat.iterate` is in core and unfolds outside, `f^[n+1] a = f (f^[n] a)`; the loops here add a loop inside | iterates of our own, `gmLoopsIter` and `EqSpace.loopsIter`, with `_succ`, `_succ'`, `_eq_iterate` (the second by `Nat.rec`: an opened notation breaks the pattern arms) |
| | `GroupAction/OrbitTrivialization` moved to `GroupAction/Orbit/Trivialization`; the suspension of spheres goes through `cubeSphereReducedSuspensionHomeomorph` | the import; `Freudenthal.lean` |
| | one `#print axioms` per statement took 45 minutes in all | `lean/AxiomAudit.lean`, one walk with one cache, 34 s |
| | the CI build of TauCeti hit the limit of 60 minutes and so never saved its cache | the limit is 120 minutes |
| 2026-12-25, to `main-2026-12-24` (Lean v4.38.0-rc2), one file | an import missing in `ReflectionMap.lean`; `cubeLeftHalf_update` exists in TauCeti | import added, ours dropped |
| 2026-12-26, to `main-2026-12-25` (mathlib and Lean unchanged), no file | nothing; `continuous_comp_curry` exists in TauCeti, more general | ours dropped |
| 2026-12-27, to `main-2026-12-26` (mathlib and Lean unchanged), two files | `Ideal.exists_mem_notMem_maximalIdeal_sq_of_quotient` asks for a finitely generated ideal and no longer for a Noetherian ring; `FiniteLocallyFreeSheaf.projective_stalk` is now `free_stalk` | the argument; projective because free |
| 2026-12-31, to `main-2026-12-30` (mathlib and Lean unchanged), five files | `TopPair.isIso_homologyMap_cubicalChainComplexMap_of_isIso` is now an equivalence, `…_iff`; `GrothendieckAddGroup.lift_apply_of` is now `lift_of`; in `VectorBundleExact.lean` a `simp` no longer unfolds a composition | the new names; the term written out |

After a raise, look for what TauCeti now has (`research/lean-upstream.md` records the searches) and drop ours. Names can collide with another meaning:
our `Action.OrbitCategory` and TauCeti's `CategoryTheory.Shift.OrbitCategory`.

**Modules.** A module cannot import a file that is not one. In a module, imported definitions that are not marked `@[expose]` cannot be unfolded: every file under
`ForTauCeti/` is a module, so a proof by `rfl` that works in a plain file of `Theory/` can fail there. Use the definition's lemmas; if TauCeti states only a universal
property, build the `IsColimit` from it, as `TauCeti.lean` does for the stable stem. Do not use `import all`. Our modules open with `@[expose] public section`.

**Elaboration.** In the Gysin files, term-mode uses of `isZero_serreGysin_page_two_X` and `serreGysin_exact` time out: use `have` steps and give `d`. Bind the convergence with
`let` before `twoRowsApartTo/FromAbutment`. `HomologicalComplex.XIsoOfEq _` picks the wrong page: name the complex.

## 6. TauCeti

**How it takes work.** New mathematics enters only as an item of a roadmap, and TauCeti's own AI workers write the code against its `main`. A finished file of
ours is a source to cite, not a contribution. Aliases, `set_option` and stacked pull requests are not accepted. `lean-upstream.md` has the rules as read, and our prepared files.

**The strategy** (Konrad, 2026-12-21):

1. **Roadmaps are the route.** Ours is Milnor–Witt K-theory, `research/roadmaps/MilnorWittKTheory/`: complete as a draft, not filed. Characteristic 2 is included, `GW` is that of
   symmetric bilinear forms, its presentation is a theorem, and it is compared with Robin Carlier's `KMilnorWitt`. Before filing: a human reviewer (Robin Carlier is
   the one to ask), and the answer who owns bilinear `GW`.
2. **Motivic:** contribute to #7211 (Kim Morrison) and #6633 (Chris Birkbeck) instead of writing our own. Neither has $K^{MW}$ or Morel's unstable theory; later a roadmap for
   the latter on top of both.
3. **Equivariant:** offer our $C_2$ material (orbit category, representation spheres, computations as checks) to Fabio Neugebauer.
4. **Model categories, Bousfield localization, simplicial presheaves:** nothing from us; Robin Carlier's series has them.
5. **Our frames stay as they are.** No new general foundation here beyond what a statement needs; statements move onto TauCeti's definitions as those land.
6. **Conventions:** follow TauCeti where a roadmap fixes one: `AlgebraicTopology` 8.2 for the comparison of Kan and cubical homotopy groups (the opposite group; retire or
   reword `SingularSetReverse`), and residues with the uniformizer last.

**Where it stands.** Konrad posted the atlas in the Tau Ceti channel on Zulip, topic "Atlas of Spheres up/downstream" (2026-12-21). Robin Carlier answered: let the motivic
work wait for the higher-categorical roadmaps; they welcome the treatment of characteristic 2. Konrad's reply to them is open. Nothing is opened at TauCeti before the
replies are in. Who plans to work on something says so by an issue in `TauCetiRoadmap` with the label `intention`.

**Look before each step.** TauCeti merges about 600 pull requests a day, so a search for duplicates is stale within days:

```bash
uv run python scripts/tauceti_survey.py --since YYYY-MM-DD
```

That script sees GitHub only. TauCeti also merges from its own Forgejo server (1,942 of 5,047 commits in four days, marked `Source-PR: forgejo:…`; the number in such a
commit's title is not a GitHub number, so cite the commit). What landed between our pin and the newest nightly, with the imported modules that changed and the new names that we have too:

```bash
uv run python scripts/tauceti_pin.py
```

**Parked:** two small prepared changes, `congrEquiv` is functorial, and naturality of the connecting map δ for any map of fibres $\varphi$ with
$\varphi\circ\iota'=\iota\circ f$ (it waits for TauCeti#59112). Text and patches: `git show 506d09df:research/tauceti-prs/T2.md`, `T3.md`, made against TauCeti `fb8329992a7`. Only as items of roadmaps:
Freudenthal (`HomotopySpheres` 3A.4), block connectivity, `HomotopySpheres` 4B.8, `AlgebraicTopology` 8.5 and 4.10.

## 7. Suspected misprints and conventions that bite

- **Yokota**, arXiv:0902.0431v1, §5.3, Definition of $(R_1,R_2)_8$, p. 159: it ends with $-4t_1s_2-s_1t_2$ and must end with $-4t_1s_2-4s_1t_2$, as his
  Theorem 5.3.2 ($60t_1s_2+60s_1t_2$) and the proof of Proposition 5.5.1 have it. Only then is the form invariant (numerical test). Lean uses the corrected form.
- **Morel's manuscript** writes Serre's decomposition as $s+\partial\cdot\xi$. With his Theorem 2.15 and Proposition 2.17 (2) this forces $[a]\xi=\varepsilon\xi[a]$ and
  $\Theta=s+\xi\partial$. Worth a second reader. His chapter numbers are one below those of the book, and our locators are the manuscript's.
- **Residues:** TauCeti's `Valuation.milnorResidue` puts the uniformizer last, Morel first: a factor $(-1)^{n-1}$ on $K_n$. `oneFoldPfisterClass a` $=\langle1,-a\rangle$ is Morel's
  $\langle\langle a\rangle\rangle$.
- **Twists:** Déglise twists by $(\mathfrak{m}/\mathfrak{m}^2)^\vee$, Morel by $\mathfrak{m}/\mathfrak{m}^2$.
- **Milnor–Husemoller:** chapter I has no Grothendieck–Witt ring; Lemma IV.1.1 (pp. 84–85) presents $W$, not $GW$.
