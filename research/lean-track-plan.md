# The Lean track: the plan from here, and the ten milestones behind it

> **Two plans in one file.** *The plan from here* (2026-12-18, in work packages for several sessions) is ordered by Konrad wave by wave: waves 0 and 1 are done; wave 2 runs since 2026-12-18 (his instruction for the track: do not wait for a decision, go on with another part), and its first ten packages were merged into the trunk on the same day, at his word, before anything goes on. *The ten milestones*
> (2026-12-17) were worked on without waiting for approval; their report and their routes follow. A route marked **ours** is an argument checked by
> reading, not in Lean. Decisions that are Konrad's are at the end; nothing here waits for them silently.
> The older plan with the history of each package is [`lean-next-steps.md`](lean-next-steps.md).

## Revised on 2026-12-20: consolidate, then decide what to fund

Konrad, 2026-12-20: come to an intermediate stopping point; merge, push and deploy; revise the plans; then work in several lanes on making the
Lean code fit for mathlib (closer to the conceptual proof a human prefers, readable names, documentation); then one lane on the global structure
(plans only); then merge, push, deploy and tag a new version. The stopping point is reached: the three rounds of wave 3 are merged and live
(`f4ec2e8`), every lane is paused. This section is the revised plan; the sections below stay as the record.

### R1. Where it stands

157 proved, 3,455 statements, 28 items without a statement. Waves 0–2 are done as far as they go without Konrad; wave 3 had three rounds,
each lane to a sub-milestone. What each lane left, with its size:

| Lane | Last done | Next | Then |
|---|---|---|---|
| C | C3.2b: the two-row exact sequence in homology over a CW base, `m ≥ d + 1` | low degrees `m ≤ d` (S) | C3.3, the classical Gysin sequence (M), its cells; an arbitrary base (S–M, not needed for sphere bundles) |
| G | Q_q a fibrant local discrete space | the values `π_{b,b}(Q_q)` for `b ≥ q + 1` (M–L, four pieces) | V4.3 on the frame (L, in lane K's files) |
| K | R3, part one: `Re` preserves binary products and the point | rest of R3: pointed realization, smash products (M) | R4 M, R5 M, R6 XL (a question: left Quillen, `π`-isomorphisms), R7 L (a question: the `C₂` 2-completion against the `(2, η)`-completion), R8 S |
| L | C2C.1: homotopic maps of `C₂`-spectra are equal in `SH(C₂)` | C2C.2, Whitehead for fibrant `C₂`-spaces (S–M) | to C2C.4 (5–7 sessions: maps into `Ω`-spectra), to C2C.7 (12–18 sessions: completions exist); K5 (motivic) stopped |
| U | E3b: smash products of representation spheres for any group | a clean-up of the `C₂` files that E3b subsumes (about 300 lines, S) | E3c (L, optional) |

### R2. The one bottleneck: stability

Both completions, in `SH(C₂)` (lane L, C2C) and in `SH(k)` (K5), need that fibre sequences of spectra are cofibre sequences, and with them K2's
realization rules after completion and all of G2 (wave 2's last 17 items). Lane L found that this needs Freudenthal's theorem or Blakers–Massey
for simplicial sets (or a homotopy from the cyclic permutation of `S^ρ ∧ S^ρ ∧ S^ρ` to the identity); none is in mathlib, TauCeti or here. The
library has Freudenthal for spheres by compressing cubes (`Theory/Classical/Freudenthal.lean`); F7 (Freudenthal for `n`-connected spaces) and F8
(Blakers–Massey) of `lean-next-steps.md` §5 were planned and never needed until now. So the next large package, if Konrad funds it, is one theorem
shared by both sides: **Freudenthal for `n`-connected Kan complexes**, either directly or transported from spaces along TauCeti's realization. Its size
is not known yet; a design note comes first. Without it wave 2 cannot be finished, and K2's ten rules and G2 stay stated, not proved.

What else is left of wave 2 rests on hard theorems or foundations not started: the two rules of `J` (Adams' theorem), `Spin(9) → F₄` (L5,
parked), the item completed at 3 (Asok–Fasel's exact sequence), and items on `Hmot` and `KadamsQ`.

### R3. Next: a quality round (Q), then a plan for the superstructure (S)

Measured on 2026-12-20 (hand-written files only): 350 files, 100,136 lines, 8,048 declarations, 73% with a docstring, 60
declarations longer than about 55 lines, 6 `erw` in 3 files, 28 `set_option` (27 of them `backward.isDefEq.respectTransparency.types false in`,
which TauCeti would not take). By area:

| Area | Files | Lines | Docstrings | Long |
|---|---|---|---|---|
| `Theory/Morel` | 23 | 11,296 | 72% | 26 |
| `Theory/Equivariant` | 40 | 13,548 | 62% | 9 |
| `Theory/Motivic` | 52 | 12,120 | 84% | 2 |
| `Theory/Groups` | 26 | 9,149 | 82% | 1 |
| `Theory/MilnorWitt` | 23 | 8,544 | 57% | 3 |
| `Theory/KTheory` | 29 | 6,939 | 59% | 0 |
| `Theory/Realization` | 22 | 5,914 | 59% | 4 |
| `Theory/Classical` | 17 | 5,649 | 97% | 3 |
| `Theory/Stable` | 20 | 4,972 | 90% | 0 |
| `Theory/Steenrod` | 16 | 4,600 | 43% | 2 |
| `Theory/Foundations` | 13 | 3,491 | 86% | 6 |
| `Theory/Presheaf` | 6 | 1,962 | 94% | 0 |
| `ForTauCeti/` | 33 | 8,228 | 92% | 3 |
| `ForMathlib/` | 20 | 2,563 | 80% | 1 |

**Q, one round in five lanes**, each on the areas it owns for this round: C `Foundations`, `Classical`, `Steenrod`, `ForTauCeti/`; G `Motivic`,
`MilnorWitt`, `KTheory`; L `Groups`, `Morel`; K `Stable`, `Realization`, `Presheaf`; U `Equivariant`, `ForMathlib/`, `Interface/`, `lean/STYLE.md`.
The aims are those of §3 and `lean/STYLE.md`: proofs that follow the conceptual argument (a general lemma where the proof is general, the
written proof's steps as named lemmas), names by mathlib's conventions, a docstring on every declaration that says the mathematics, module
docstrings with main results, generality and references; no `erw`, no non-terminal `simp`; each `set_option ... respectTransparency` removed
where the underlying cause can be fixed. **No atlas statement changes**, and the generated files are not touched. A declaration used outside the
lane's own areas keeps its name; a rename it wants goes to a list for the integrator. Each lane takes the worst files first, stops at a good point
within the round, and reports the numbers before and after, and what it would do next.

**S, after Q is merged: one lane (U) writes the plan for the superstructure**, as a note in `research/`, building on `lean-refactoring.md`
(§3.4, §4.2–4.4, §4.7, §4.8 not built): the folders and namespaces by subject, `module` and `public import`, the `Core.lean` bottleneck, the
constructions that exist several times (stabilizations, block embeddings, long exact sequences, completions, the stable frame and its two instances),
what mathlib and TauCeti now have, and an order of packages with sizes. Plans only; nothing is moved in this step.

**Q and S done 2026-12-20**: all five lanes finished their quality rounds (docstrings 73% → 94% over the library, Steenrod 43% → 100%,
Equivariant 62% → 99%, Realization 59% → 100%; long declarations 60 → 48; `respectTransparency` options 27 → 5, most had one cause; no statement
changed; each lane's report and its next steps are `wave-3-lane-*-quality.md`, `quality-round-lane-g.md` and `wave-2-lane-k.md` in the notes folder); the plan for the superstructure is
[`lean-superstructure.md`](lean-superstructure.md) (its first step S0/S1, the folders, runs after `v0.8.0`).

Merged, pushed and released as `v0.8.0` on 2026-12-20. What to fund after that (stability, R2; the lanes' next steps, R1) is Konrad's choice.

### R4. Konrad's decisions on the superstructure (2026-12-20), and S1

Konrad decided on [`lean-superstructure.md`](lean-superstructure.md) §9 on 2026-12-20:
1. **S1 first, alone**, while all five lanes are paused; no lane resumes until S1 is merged.
2. **S0**, the `module` spike on `Theory/Equivariant/`, beside S1, in lane U: phase 1 (reading: the rebuild rule of the pinned Lake, the
   definitions that would need `@[expose]`) at once, the conversion and the measurements on the tree after S1.
3. **Namespaces: option (3)** of §2.2. `AtlasOfSpheres` stays the root of the atlas; general declarations go into library namespaces as they
   become general, the old names as deprecated aliases.
4. **S3**, the stable frame once for `SH(S)` and `SH(C₂)`, comes next after S1, before lane L resumes C2C and before any stability work (R2),
   so that stability is written once.

Decision 2 (convert the rest to modules) is **decided: yes** (Konrad, 2026-12-21, with the preparation of `tauceti-plan.md` §2): from the bottom up, starting with `Foundations/FibreHomology`. Open: decision 3 (statements and proofs apart; lane U recommends no) and R2 (funding stability).

**S1, done by the integrator on the trunk (2026-12-20).** No declaration changed its name or statement.
- **New folder `Theory/Simplicial/`** (owner: lane C, as S6 of the superstructure plan has it): `PointedZero`, `PointedCircle`,
  `PointedPaths`, `PointedLoops`, `PointedLoopsZero`, `DiscreteSSet`, `MappingObject`, `MappingPath` (from `Motivic/`), `SingularPath`,
  `CircleSmash` (from `Realization/`), `BousfieldKan` (from `Stable/`), and the general half of `PointedLoopsExchange` (`ClosedSwap`); the half
  on the frame is `Presheaf/SPshLoopsExchange.lean`. It imports no other folder of `Theory/`.
- **`Stable/Motivic/`** (eight files) and **`Stable/C2/`** (nine); `BettiPoints`, `BettiRealization` to `Realization/`.
- **`Morel/` imports `MilnorWitt/`, never the other way**: the five Milnor–Witt files that use Morel's axioms moved to `Morel/`
  (`SmKTheory`, `MilnorWittExactSequence`, `MilnorWittFiltration`, `MilnorExactSequenceHA`, `MilnorWittB4`).
- **`Motivic/` imports none of `Realization/`, `KTheory/`, `MilnorWitt/`**: `GmPoints` to `Realization/`, `HomotopyFibrePi` to `KTheory/`,
  `MotivicGmValues` to `MilnorWitt/` (each had one user there; not in §2.1, but each removed a cycle of folders).
- **`Presheaf/` no longer imports `Motivic/`** (its imports went to the pointed files, now in `Simplicial/`).
- **`Foundations/` no longer imports `Classical/`**: the general section of `Freudenthal.lean` is `Foundations/ConnectedMapHomology.lean`
  (same namespace `AtlasOfSpheres.Freudenthal`).
- **`Classical/` no longer imports `Equivariant/`**: `flipFirst` and its two lemmas are `Foundations/FlipFirst.lean`. Not `ForMathlib/` as
  §2.1 proposed: there it would need a library namespace, which is a rename; it goes there with decision 3 of R4.
- **`Equivariant/` no longer imports `Realization/`** (lane U's reading during S0): `SmashSuspension` (it imports only equivariant files)
  moved to `Equivariant/`; the orders of coordinates of `StableEval` (its lines 21–78, all that `EquivariantArc` and `EquivariantUnderlying`
  use) are `Equivariant/RepSphereOrder.lean`, and the rest of `StableEval` moved to `Realization/`.
- **Not moved, and why.** `SingularPointed`, `SingularSmash`, `SingularLoops` stay in `Realization/`: they import equivariant files
  (`EquivariantMapping`, `EquivariantHomotopy`). The cylinder of `SPsh S` (`MotivicFibrant.lean`) and
  `MotivicCotensor` stay in `Motivic/`: they are stated for the motivic site, and moving them is the general form of S3/S4, not a move. The
  optional subfolders of `Groups/` were not made.
- **`Classical/` no longer imports `Groups/`**: `quaternionMat`, `octonionMat` and their orthogonality, all that `HopfSplitting` took from
  `ClassicalGroupsValues`, are `Foundations/DivisionAlgebraMatrices.lean`. **The folders of `Theory/` now import each other without a
  cycle** (checked by a script on the import graph).

**Next (2026-12-20):**
- **S0 phase 2**, lane U, on the trunk after S1: convert `Theory/Equivariant/` and the files it imports from outside (about 12, among them
  `AtlasOfSpheres/TauCeti.lean`) to modules; measure `@[expose]`, the rebuilds inside the spike (a changed proof in `Equivariant.lean`),
  the build time; the generated files stay non-modules (they rebuild, as lane U's reading of Lake shows); a recommendation for decisions
  2 and 3.
- **S3 part one**, lane K: the common layer of `SH(S)` and `SH(C₂)` once, in `ForMathlib/` (superstructure plan §4.2, rows 1–3 and 9: `SH`,
  `toSH`, `stablePi`, the sphere, the cylinder and `toSH_map_eq`, the completion), both atlases its instances, library namespaces
  (decision 3 of R4), old names as deprecated aliases where used. Stop there; part two (maps of homotopy data, `η` on them) is the next
  sub-milestone, after Konrad has seen part one.
- **S3 part one done and merged (2026-12-20, lane K, `1134b21`)**: `StableFrame` in `ForMathlib/CategoryTheory/SequentialSpectrumFrame.lean`,
  the completion in `SequentialSpectrumCompletion.lean`, the half for simplicial presheaves on a site in `Presheaf/SPshStableFrame.lean`;
  `MotSpectrumOn.stableFrame` and `C2Spectrum.stableFrame` are its instances, the old names deprecated aliases that nothing uses. Lines
  +369 today (row 1 was already general; the aliases stay), about −250 in the instance files once the aliases go. `piCast` is motivic only
  and goes with part two. Lane K's hand-over: what part two needs (maps of homotopy data, `η` on them, `piCast`).
- **S0 done and merged (2026-12-20, lane U, `6c650e2`, `e914649`)**: 35 of the 54 files of the spike are modules (27 in `Equivariant/`, 8
  upstream, `TauCeti.lean` among them) with `@[expose] public section`, so no definition needed its own `@[expose]` (with a plain
  `public section`, 13 files needed about 60 tags and two still failed). Measured: a changed proof in `Equivariant.lean` rebuilds 13 files
  instead of 36 (25 s instead of 54 s); none of the 23 modules below it rebuilt; a cold build is not faster. The generated tables still
  rebuild (non-modules), as lane U's reading of Lake predicted. 17 files needed proof edits (+104/−50), all proofs that saw through a
  TauCeti definition by `rfl`, now by its lemmas; one `import all` of TauCeti's `StableStem` stays as a stopgap (`EquivariantRange`).
  **The blocker** for the other 19 files: `Foundations/FibreHomology`, whose proofs unfold TauCeti's relative homology, which TauCeti does
  not expose (about one lane session to rewrite). **Lane U recommends**: decision 2 yes, folder by folder from the bottom up, starting
  with `FibreHomology`; decision 3 no (a module already keeps proofs out of what it exports, so a split would only help non-modules, which
  rebuild anyway); the generated files become modules once everything they import is (71 files, 23,787 lines in their closure, and a
  change of the generator's header). Its note: `wave-3-lane-u-s0.md` (§P), in the integrator's notes folder.
- **U1 done and merged (2026-12-21, lane U, `20651bf`–`6beb4d2`)**: `Foundations/FibreHomology` and the 18 files above it are modules,
  and no file uses `import all` any more (`TauCeti.lean` builds the colimit property of TauCeti's stable stem from its stated universal
  property). A changed proof in `FibreHomology` rebuilds 70 files in 0:59 instead of 86 in 9:19. 289 of 398 files are not yet modules.
  **The next cut** is the 21 non-module `Theory` files that import these two: `Foundations/FibreLifting`, nine in `Classical`
  (`SuspensionKernel`, `SphericalProducts`, `FreudenthalEven`, `HopfSplitting`, `SecondStem`, `FirstUnstable`, `Cover*`,
  `SecondStemValue`) and the `Groups` files `JStable`, `JStableHom`, `BottMap`, `G2*`, `RealificationSix`, `CharacteristicMapSix`,
  `DegreeFive`; after them only `Interface/` and the generated files would rebuild.
- **Left by lane L's quality round in `Morel/` (2026-12-20, not done)**: the two clearest splits of long declarations,
  `flag_swap_zero_one` (the regular local ring `A ⧸ (x₀, x₁)` and its residue map as a lemma) and `pullback_eq_map_restrictAlong`
  (the local ring of the graph at `ker`, flat and formally smooth, as a lemma); the 48 `linter.overlappingInstances` warnings
  (`[IsDomain A]` beside `[IsRegularLocalRing A]`, in four files), after which `Morel` could join `CLEAN` in `scripts/lean_debt.py`;
  and in `MorelSheafSm` the term-mode `congrArg` that may become a plain `rw` now that `smoothMorphisms` is merged (not tried).
- **The lanes were archived on 2026-12-21** (Konrad: the work will be structured differently). Their hand-over notes stay in the
  integrator's notes folder (`wave-*`, `p1-pin-lane-g.md`, `s3-lane-k.md`, `u1-roadmap-c-lane-k.md`); what they leave open is here,
  in `tauceti-plan.md` §§5–7 and `research/tauceti-prs/`.

## The plan from here (detailed 2026-12-18; wave 0 is done and released as `v0.7.0`, wave 1 is done and on the trunk, the first packages of wave 2 are merged)

Konrad asked on 2026-12-18 for a plan in work packages that are mostly independent, so that several sessions can work at once; for the
architecture that has to come first; for proofs at the level of generality at which the different homotopy theories can share them, close to
the quality of mathlib; and named the end goal: **a human can follow a plain-text argument that is generated from beautiful Lean code.** This
section is that plan. His twelve decisions of the same day are recorded at the end of this file.

Sizes: S is one or two files, M several files (some hundred lines of Lean), L a theory of its own (a thousand lines or more, and a route that
may fail).

### 1. Where the track stands

<!-- numbers:lean-by-atlas:begin -->
| Atlas | Statements | Proved |
|---|---|---|
| classical unstable | 2,390 | 54 |
| classical stable | 251 | 5 |
| `SO(n)` | 436 | 22 |
| `SU(n)` | 157 | 6 |
| `Sp(n)` | 55 | 3 |
| exceptional groups | 526 | 19 |
| `C₂` stable | 301 | 30 |
| `C₂` unstable | 6 | 6 |
| motivic stable | 268 | 0 |
| motivic unstable | 60 | 4 |
| `η`-periodic | 9 | 0 |
| split `SL_n` | 13 | 0 |
| split `Sp_n` | 7 | 0 |
| split `Spin_n` | 18 | 0 |
| split exceptional groups | 2 | 0 |
| `C₂`: `SU(n)` | 5 | 2 |
| `C₂`: `Spin(n)` | 0 | 0 |
| `C₂`: `Sp(n)` | 2 | 2 |
| `C₂`: exceptional groups | 0 | 0 |
| étale | 1 | 0 |
| maps between the atlases | 47 | 20 |
| **all** | **4,554** | **173** |
<!-- numbers:lean-by-atlas:end -->

<!--n:lean.missing-->104<!--/n--> items have no statement, and <!--n:lean.open-->641<!--/n--> values are open, with nothing to state (the table and these numbers are written by
`scripts/status_numbers.py`). What the ten milestones showed stays true: the cheap layer is used up (since the first stem every proof cost a file
or more for one to four statements), and about 2,900 of the <!--n:lean.unproved-->4,381<!--/n--> unproved statements are out of reach of any plan of this size (table cells from
the third stem on, the classical groups above degree 6, the exceptional groups, the motivic values on Morel's theorems). For them
`citation_checked` stays the top for the foreseeable future.

### 2. What the code looks like (measured 2026-12-18)

237 hand-written Lean files with 70,552 lines, and 35,086 generated lines. All hand-written files lie flat in one folder. By subject:

| Area | Files | Lines |
|---|---|---|
| Motivic: Milnor and Milnor–Witt K-theory, Morel's residues, Grothendieck–Witt, vector bundles | 75 | 27,042 |
| Motivic: sites, spaces, loops, spectra | 55 | 13,544 |
| Equivariant (`C₂`) | 31 | 10,019 |
| Groups: classical, coverings, Bott map, exceptional | 11 | 4,021 |
| Realization (motivic to classical and to `C₂`) | 14 | 3,663 |
| Classical spheres: Freudenthal, Hopf, first stem | 12 | 3,425 |
| Prepared for mathlib and TauCeti (`ForMathlib/`, `ForTauCeti/`) | 17 | 3,016 |
| Steenrod algebra and Ext | 11 | 2,882 |
| Foundations: cubes, compression, fibrations | 8 | 2,281 |
| The interface to the generated statements (`Core.lean` and two more) | 3 | 659 |

What the measurement says about quality and about working in parallel:

- **Documentation.** 3,475 of 5,513 declarations (63%) have a docstring; three files have no module docstring. The module docstrings of the better
  files already read like the argument (`FirstStem.lean`: four sentences, each naming the theorem that carries it).
- **Length of proofs.** 3,561 theorems, median seven lines; 68 are longer than 50 lines, one longer than 100. 17 uses of `erw` in 11 files. No raised
  heartbeat limit.
- **The proofs inside generated files are thin.** Of the 130, 103 are one line (they cite a theorem of a hand-written file), the longest has 11. So two
  sessions that prove different statements touch different lines of the generated files, and git merges them.
- **`Core.lean` is the bottleneck.** It imports 68 files, every generated file imports it, and it defines the terms of all atlases at once. Any new file
  that a statement needs is imported there, so every package edits it, and a change of the classical part rebuilds the motivic tables.
- **The same construction several times.** Four stabilizations, each with its own colimit and its own "in the stable range the colimit is the term"
  (classical groups, `C₂`, motivic `S¹` and `ℙ¹`, next to TauCeti's stable stems); three block embeddings `soBlock`, `suBlock`, `spBlock` with three
  connectivity theorems; long exact sequences of fibrations used through a different lemma in each of 12 files; casts along equalities of indices under
  four names in 18 files (120 uses); the completion only on the motivic side.
- **Bookkeeping by hand** (until A3, 2026-12-18; now `lean/README.md`, "Working in parallel"). The count of proofs was written in the prose of `README.md`, `STATUS.md` and `lean-next-steps.md`, the proved keys in hand-written
  sets of `tests/test_lean_report.py`, one line a day in `web/content/lean-history.json`. Two sessions that each added a proof collided there, not in Lean.
- **Build.** `lean/.lake` is 17 GB in each worktree (mathlib 7.0, the part of TauCeti we import 5.6, ours 1.4, sources). Free: 97 GB on the system disk,
  332 GB on the larger disk, both ext4 (no copy-on-write). One session at a time may edit the generator; a full check is ten minutes.

#### TauCeti since the pin (read 2026-12-18)

The pin is the tag `main-2026-12-06`; the newest is `main-2026-12-17` (12,567 files added, 243 of them in
algebraic topology; read from the file lists of the two tags and the headers of the files named here).

- **The whole second page of the Serre spectral sequence over any base:** `E²_{n,q} ≅ H_n(B; H_q(F))` for every row and column, the fibre homology as
  a local system (`AlgebraicTopology/Singular/Fibration/ArbitraryBase/SecondPage.lean`, through Brown's model in
  `DGLocalSystem/Path/BrownModel/SpectralSequence/ArbitraryBase.lean`). The pinned version has the bottom row and the column 0 only. This is what T4
  waited for: with two rows the spectral sequence is a Gysin sequence (C3). It is also the entrance to the homology of `K(ℤ/2, n)` (C1).
- Smaller: path-connected H-spaces are abelian spaces (`Topology/Homotopy/HomotopyGroup/HSpace.lean`), pointed homotopies of James' reduced
  product, the cohomology ring of `ℂPⁿ` in its own folder, cross products, reduced generalized homology theories, stable quasicategories.
- Not there: Steenrod squares, an EHP sequence, Bott periodicity of the groups, anything motivic beyond a base change of the Nisnevich site; the new
  octonion files are about the split octonions.
- What raising the pin costs: Lean `v4.37.0-rc1 → v4.37.0`, mathlib eleven days on; of our 166 direct imports from TauCeti one file moved
  (`Cellular/ComplexProjective/Cohomology.lean` became a folder) and 47 changed; the part of TauCeti we import is rebuilt once, locally and in CI.
  Decided: it is raised (A1).

The pinned version already has more than this track has used: Serre's theorems modulo a class, Eilenberg–Mac Lane spaces through the path fibration,
Thom and Gysin for vector bundles, symmetric spectra, a Bousfield localization of categories.

### 3. The rules for every package

**Generality: a lemma is stated where its proof lives.** Before a proof is written, the package writes down the statement it will prove and asks
three questions. Does the proof use the particular number (`n = 5`), group (`C₂`), field (`ℝ` instead of `ℝ`, `ℂ`, `ℍ`), or homotopy theory? If not, the
lemma is stated without it. Is there a second instance in the atlas, or is the general statement the one of the textbook? Then the general one is
proved and the atlas statement is a corollary of one or two lines. If neither holds, the special statement stays: no generality on speculation. Each
module docstring gets a paragraph "Generality" that says which hypotheses are used where, which instances the atlas uses, and what the next instance
would be.

**The level of mathlib.** Names and layout by mathlib's conventions; every declaration has a docstring and every file a module docstring with main
definitions, main results and references (the source with the locator that was read); no `erw`, no non-terminal `simp`, no raised heartbeats; a proof
longer than about 50 lines is split into named lemmas; mathlib's style linters and `#lint` pass on new files. A general lemma goes to `ForMathlib/` or
`ForTauCeti/` under the path it would have there, a theory to its folder; nothing leaves the repository without Konrad.

**The text is the proof.** The docstring of a theorem is its statement as a sentence of mathematics, with LaTeX. The docstring of a lemma on the way
is the sentence that would stand at that step in a written proof. A proof is cut into lemmas where a written proof would begin a new sentence. This is
the same rule as the one about length, and it is what makes the generated argument (§4) readable.

**Done** means, for every package: `lake build` of its modules; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no
new `axiom`; the rules above; the generated argument of each newly proved atlas statement was read from top to bottom and can be followed; a hand-over
note in the shared notes folder (what is merged, what the package exports, which generator edits it asks for, what is Konrad's to decide). A package does
not edit the bookkeeping files, the generator, or another lane's folder.

### 4. The argument, generated from the Lean code

**The goal.** For every proved statement of the atlas a page "Proof" that a mathematician can read: the statement, then the steps in order, each a
sentence with its formula, each linked to the Lean declaration that carries it, and at the leaves the theorems of mathlib and TauCeti that are cited.
The text cannot drift from the proof, because it is made from the declarations the proof uses.

**The design.** A Lean program (an extension of `lean/AtlasAudit.lean`, which already walks the environment for `#print axioms`) takes a proved atlas
theorem, follows the constants of its proof term through our declarations, and stops at mathlib and TauCeti. It writes, for each of our declarations on
the way: name, kind, docstring, the pretty-printed statement, file and line, and what it uses; for each leaf outside: name and docstring. The site build
makes the page from that: the steps in the order of dependency, definitions introduced where they are first used, the leaves as "by … (mathlib)" or
"(TauCeti)". The grain is the lemma, not the tactic: what happens inside one lemma is not narrated.

**What exists elsewhere** (searched 2026-12-18; read: abstracts and summaries only, to be looked at properly in the pilot):

- *leanblueprint* (Massot): the prose is written by hand in LaTeX next to the code and linked to declarations by name; the dependency graph is written
  by hand. Used by the large formalization projects. The text can drift from the code.
- *LeanArchitect* (Zhu, Monticone, Avigad, Welleck, arXiv:2601.22554, ITP 2026): an attribute `@[blueprint]` on a Lean declaration holds the statement and
  the proof in natural language; dependencies and the state of the proof are read from the Lean environment. This is the design above. Whether the library
  builds on our toolchain (TauCeti fixes the version of Lean) is the first question of the pilot.
- *Verso Blueprint* (Lean FRO): blueprints written in Lean's own document language; on the FRO's roadmap for September 2026 to February 2027, so it may
  become the standard.
- Translating each tactic by a template and summarizing along the proof tree (Hattori, Matsuzaki, Fujiwara, arXiv:2509.09726), and language models that
  write the prose: both produce text that nobody has checked against the proof. Not planned. A language model at build time would also cost money on each build.

Recommended: the prose stays in docstrings, written by the session that writes the proof and read by a reviewer; the structure comes from Lean. If
LeanArchitect fits the toolchain, its attribute carries the proof sketch; if not, our own exporter (about 200 lines of Lean) reads the docstrings. Both
give the same page.

**What it asks of the code:** exactly the rules of §3, and a check: every declaration that a proved atlas statement uses has a docstring, and none
is longer than the limit. The check starts as a report (today it would fail in many places) and becomes a test area by area.

### 5. Architecture first

Two steps for one session, because they touch every file; then four packages that can already run side by side.

**Step 1, alone, in this order:**

| # | Package | What | Size |
|---|---|---|---|
| A1 | Raise the pin (**done 2026-12-18**) | TauCeti `main-2026-12-06 → main-2026-12-17` (decision 2), a commit of its own. Ten files needed a change; TauCeti now has Milnor's exact sequence for `F(T)`, so our file that proved it keeps only what TauCeti lacks. Full check green | S to M |
| A2 | Folders and interfaces (**done 2026-12-18**) | The 216 theory files are in `AtlasOfSpheres/Theory/<Area>/` (`Foundations` 10, `Classical` 8, `Equivariant` 33, `Groups` 11, `Realization` 20, `Stable` 6, `Motivic` 37, `MilnorWitt` 23, `Morel` 23, `KTheory` 29, `Steenrod` 16); `Core.lean` is split into `Interface/` (`Values`, `Classical`, `Groups`, `Equivariant`, `Motivic`, `Maps`), and a generated file imports only the interface of its atlas (the generator knows which, a test checks it). No statement changed. A folder has one owner; `Interface/Values.lean` and `Core.lean` belong to lane G | M |

**Step 2, four sessions side by side** (the first run of the parallel procedure of §6):

| # | Package | What | Size | Lane |
|---|---|---|---|---|
| A3 | Bookkeeping that merges, and the first statements | The counts in the prose are written by `status_numbers.py`; the hand-written sets of proved keys become one sorted file that git merges by union, and the test compares it with the audit; `CHANGELOG.md` and the history graph are written by the integrator only. Then: the term for `cd k ≤ 2` (decision 1; nine items stated), the five open values counted out (decision 3), the one bound the generator cannot read. **49 → 34 without a statement.** **Done 2026-12-18**, with 49 → 35 and 5 open values counted apart: nine items are stated (seven by the term alone, two more by reading `K^M_2/8` inside a completed value); the bound is not stated (it needs a definition of the order of the residue field, see the decisions) | M | G |
| A4 | The argument | `lean/STYLE.md` (the rules of §3 with examples from our files); the exporter and the page of §4; the report of missing docstrings and long proofs on the paths of the 130 proved statements; the pilot: the page of the first stem, `π_{n+1}(Sⁿ) ≅ ℤ/2`, shown to Konrad before the page type goes on the site. **Done 2026-12-18** with our own exporter (`lean/ArgumentExport.lean`, `scripts/argument_page.py`, `scripts/lean_debt.py`); the pilot page is not in the repository | M | U |
| A5 | Fibre sequences, once | One interface for the long exact sequence of a Serre fibration: the maps, exactness in every degree down to `π₀`, naturality, and the consequences everybody re-derives (an isomorphism when two groups of the fibre vanish, the boundary onto, the image as a kernel). TauCeti's theorems on sphere bundles, coverings, the Hopf maps and path fibrations become instances; the 12 files that use their own lemma move to it. With it: one way to cast along an equality of indices instead of four. **Done 2026-12-18** for the interface (`TauCeti.IsFiberSequence`), the instances and the cast (`HomotopyGroup.castEquiv`); moved are the users in `Theory/Classical` and `Theory/Foundations`, not yet those in `Theory/Groups` (L1) and `Theory/Equivariant` (E2), nor the three older casts (the hand-over note of the lane lists each place with its replacement) | M | C |
| A6 | One orientation of the realization maps | The stable one everywhere (decision 11): the sign `(−1)^{(n+1)(n+2)/2}` of `SphereSuspension.lean` disappears, the 19 proved map statements are checked again. **Done 2026-12-18**: none of the 19 depends on the realization maps, so nothing had to be proved again; the comparison of the stable with the unstable map beyond the first term waits for K3 | M | K |

### 6. How the parallel work is organized

- **Lanes.** A lane is one session in its own worktree and on its own branch, and owns folders. Inside a lane the packages are done one after the
  other; between lanes nothing is shared but the trunk. What a lane needs from another lane is named in the tables below ("needs"); everything else is
  independent.
- **The trunk** is a local branch. The integrator (lane G) merges a lane's package into it when the package reports done: rebase, full check
  (`LEAN=1 ./check.sh`), a review by a fresh reader against `lean/STYLE.md` and the generality rule, then merge, regenerate the numbers and the history line,
  write the changelog entry (the numbers, the list of proved statements and the graph are one command since A3: `uv run python scripts/lean_bookkeeping.py --what LABEL`; a lane checks with `LANE=1`; `lean/README.md`, "Working in parallel"). The lanes rebase on the trunk after each merge. `main` gets the trunk in batches, each push and deploy on Konrad's word.
- **The generator has one editor**, lane G. A lane that needs a new term or symbol delivers the Lean definition and a note with the term; lane G
  writes the generator, the statement and the tests. So "state the item" is always two packages in two lanes, with a narrow hand-over.
- **Disk.** A worktree needs its own `lean/.lake`, 17 GB. Sharing the packages folder by hard links does not work (tested with A1, 2026-12-18: Lake
  takes the linked packages as built, but it rewrites the setup file of a module in place, with the absolute paths of the worktree that builds). The
  system disk has 83 GB free after the new pin, so the worktrees of the lanes put `lean/.lake` on the larger disk (332 GB free; six lanes need about
  100 GB), through a link.
- **Decisions.** A lane that meets a decision of Konrad's writes it into "Decisions for Konrad" (through its hand-over note; the integrator edits the
  file), takes the reversible option, and goes on.

### 7. The lanes and their packages

In each table the packages are in the lane's order. "Opens" counts atlas statements proved (P) or items stated (S).

#### Lane G: generator, statements, integration (owns `scripts/`, the generated statements, the bookkeeping files, the site)

| # | Package | Needs | Opens | Size |
|---|---|---|---|---|
| A3 | as above | A2 | 10 S, 5 counted out | M |
| G1 | The six maps: the covering `SU(4) → SO(6)`; `J` on the stable groups for its two rules; `Spin(9) → F₄`; the stabilization and the complex realization out of a sheaf of sets | L2, L1 (`J`), M4; `Spin(9) → F₄` waits for L5. **`J`, 2026-12-19**: both rules follow from two named hypotheses, Whitehead's stable `J` (`StableJ`, one or two packages) and Adams' theorem (`AdamsImageOfJ`, out of reach for now) (`JStable.lean`). **`StableJ` constructed 2026-12-19** (`JSuspension.lean`, `JSuspensionHomotopy.lean`, `JStableHom.lean`; sign +1): the two rules of `J` rest on `AdamsImageOfJ` alone | up to 6 S | S each |
| G2 | The items completed at `(2, η)` and the 14 map rules that hold after completion | K1, K2 | up to 17 S | S each |
| G3 | The symbols `FA1` and `pi_kq`, and four more: an unstable item completed at 3, a symbol inside a localization, two rationalizations | M1, M2 | 7 S | S each |
| G4 | The page type "Proof" on the site, after the pilot | A4, Konrad | | M |

Not stated by any package here: `Hmot` and `KadamsQ` (4 items; motivic cohomology and Adams operations, each a theory), and of the 14 map rules the one
about `G₂ → Spin(7)` (it waits for L5).

#### Lane U: quality, the argument, upstream (owns `lean/STYLE.md`, the exporter, `lean-upstream.md`)

| # | Package | Needs | Size |
|---|---|---|---|
| A4 | as above | A2 | M |
| U1 | The review of each package before its merge: a fresh reader, the diff, `STYLE.md`, the generated argument | running | S each |
| U2 | The debt on the proof paths, area by area, as a list for each lane (docstrings, the 68 long proofs, the 17 `erw`); the lane fixes its own files as its first package; then the report becomes a test for that area | A4 | S per area |
| U3 | `lean-upstream.md`: each general file of the track with what it would need for mathlib or TauCeti; nothing is sent. A file in `ForMathlib/` or `ForTauCeti/` belongs to the lane whose theory it serves; this lane reads them all | after the lanes' first packages | M |

#### Lane C: classical spheres and foundations (owns `Theory/Foundations`, `Theory/Classical`, `Theory/Steenrod`, `Interface/Classical.lean`)

| # | Package | Generality | Needs | Opens | Size |
|---|---|---|---|---|---|
| A5 | Fibre sequences, once | any Serre fibration; naturality | A2 | | M |
| C1 | **The spike for the second stem**: the three routes written out against the raised pin, each with its missing lemmas as Lean statements, an estimate, and what else the tool opens. `H₅(K(ℤ/2, 3))` by path fibrations and the second page of the spectral sequence (now in TauCeti); the EHP sequence from TauCeti's James–Hopf map; `Sq²` with `Sq²Sq² = Sq³Sq¹`. **Done 2026-12-18** (the comparison is `wave-2-lane-c.md` in the notes folder of the sessions, the missing statements `wave-2-lane-c-c1.lean` beside it; decision 7 below): route (a) is recommended and taken, in another form than written here. `H₅(K(ℤ/2, 3))` is not needed and could not be had (TauCeti's spectral sequence has no products); instead the exact sequence `H_c ⊗ H_c → H_{2c}(ΩX) → H_{2c+1}(X) → 0` of a `c`-connected space from the Wang maps of cells, cup squares on Pontryagin products, and the homology of the 3-connected cover of `S³`. Estimates of the lane: (a) 2,500 to 4,000 lines, (b) 3,500 to 5,500, (c) 5,000 to 7,000. A referee read the route (`wave-2-review-lane-c.md`): every step of (a) holds and every missing statement is true as written; (a) is 3,000 to 4,500 lines with the transports from a CW model that the note did not size; (b) is dearer than the note says, because the metastable range of the EHP sequence does not reach the step it needs (`π₄(S²) → π₅(S³)`) and the fibre of the James–Hopf map is needed modulo odd torsion | the criterion is reuse: the EHP sequence is the tool of the unstable tables, the squares the tool of the stable ones | A1 | a recommendation | S |
| C2 | The second stem, by the route of C1: `η₃η₄ ≠ 0` (`π₅(S³)` is a quotient of `ℤ/2` already). **In work** (2026-12-18): the stem, `π₆(S⁴)` and `π^s_2` are reduced to `π₅(S³) ≠ 0` (`Theory/Classical/SecondStem.lean`), and cup squares vanish modulo two on Pontryagin products with spherical classes, for every topological monoid (`LoopCup.lean`). Missing, each stated: the kernel of the suspension (a2), Hurewicz for the loops (a4), the homology of the cover (a3), the assembly; three to five sessions. **2026-12-19**: (a2) for every `(m+1)`-connected space, (a2') in degree four (`SphericalProducts.lean`), Hurewicz for the loops and (a1): a 2-connected `X` with `H₃(X; 𝔽₂) ≠ 0` and `H₅(X; 𝔽₂) = 0` has `π₄(X) ≠ 0` (`FirstUnstable.lean`). The assembly too (`CoverOfSphere.lean`): `π₅(S³) ≠ 0` follows from `H₆(Y; 𝔽₂) = 0` for the 3-connected cover `Y` of `S³` (`isZero_homology_six_nConnectedCover_sphere`). Left: that statement, (a3), 800 to 1,500 lines in three pieces. Piece 1 done 2026-12-19 (`CoverModel.lean`): a CW model of the cover, homotopy equivalent to TauCeti's, so the open statement is `H₆(model; 𝔽₂) = 0` (`isZero_homology_six_model`); pieces 2 and 3 are 500 to 900 lines. Four degree-5 cells of the groups wait on it too (`DegreeFive.lean`). **Done 2026-12-20** (`CoverHomology.lean`, `CoverProducts.lean`, `SecondStemValue.lean`): `π₅(S³) ≠ 0` with no hypothesis, the second stem and the four degree-5 cells, 15 cells | the tool in general, the stem as its corollary | C1, A5 | 15 P | L |
| C3 | The Gysin sequence of a fibration whose fibre has the homology of a sphere, from a spectral sequence with two rows; with it Serre's rational theorem (T4) | any coefficient ring; lane L can use it for the groups | A1, A5 | 3 families P C3.1 done 2026-12-20 (`TwoRowsApart.lean`); C3.2 next. | L |
| C4 | Freudenthal's theorem for an `(n−1)`-connected space instead of a sphere | the statement of the textbooks; no atlas statement needs it | A5 | for upstream only | M to L |

#### Lane L: the groups (owns `Theory/Groups`, `Interface/Groups.lean`)

| # | Package | Generality | Needs | Opens | Size |
|---|---|---|---|---|---|
| L0 | The classical groups over `ℝ`, `ℂ`, `ℍ` at once: one block embedding, one map "last column", one fibration over the sphere, one connectivity theorem, one stable group; `SO`, `SU`, `Sp` are its three instances. **Done 2026-12-18**: the fibration by the *first* column (its fibre is the block `diag(1, B)`), for a normed division `ℝ`-algebra `K` with `ā a = ‖a‖²` (`StarNormSqClass`); the fibrations of `U(n+1)` and `SU(n+1)` are fibre sequences of A5, by the orbit map of a continuous action with a local section (`TauCeti.isFiberSequence_orbitMap`, which is the start of L3); no statement changed | `ClassicalGroupsEval.lean` is already written over a division algebra `K` with coordinates; the rest follows it. First question: does the raised TauCeti have the three connectivity theorems as one? | A1, A2 | replaces three copies | M |
| L1 | The characteristic map: in the sequence of `SO(n) → SO(n+1) → Sⁿ` the boundary of the generator is the class of `x ↦ r_x r_b`, and its image on `S^{n−1}` has degree `1 + (−1)ⁿ`. **Done 2026-12-18** (2 P): for every `n` and every degree the boundary of the cone loop is the class of the characteristic map (`boundaryOf_refl_coneGenLoop`; written over `ℝ`, `ℂ`, `ℍ`, but the review found that over `ℂ` and `ℍ` the cone loop and the map are null-homotopic, so the statement has content over `ℝ` only, and the characteristic maps `S^{2n} → U(n)`, `S^{4n+2} → Sp(n)` are not these: decision 31); over `ℝ` its first column `x ↦ r_x(e₀)` has degree `1 + (−1)ᵐ`, stated with two generators (the sign between two base points is not proved); from the two, `π₅(SO(n)) = 0` for `n ≥ 7`. Not proved: that the cone loop of a generator is a generator (about 60 lines, stated in the lane's note), so the kernel of `π_{n−1}(SO(n)) → π_{n−1}(SO(n+1))` is not yet tied to the stable group in every degree; the case of the circle. `BottMap.lean` and `RealificationSix.lean` are on the fibre sequences of A5 | every `n`; the route found for `π₅(SO(7))` is the case `n = 6` | L0, A5 | `π₅(SO(7))`, `π₅(SO(9))`: 2 P; for every `n` it ties `π_{n−1}(SO(n))` to the stable group | M |
| L2 | Coverings of groups: a surjective open homomorphism of topological groups with discrete kernel is a covering (to look up in mathlib first); `Sp(1) → SO(3)`, `Sp(2) → SO(5)` restated through it, `SU(4) → SO(6)` new, on the real form of `Λ²ℂ⁴`. **Done 2026-12-18** on the Lean side: mathlib has the theorem for a quotient map; new is the form for a compact group and a finite kernel (`MonoidHom.isCoveringMap_of_finite_ker`); `SU(4) → SO(6)` is a homomorphism onto with kernel inside `±1`, a covering, bijective on `πᵢ` for `i ≥ 2` (`Theory/Groups/SpinSix.lean`, `spinCoverSU_bijective`). The generated statement of `spin_cover_su_iso` is not written yet (G1, the session of lane G); its proof is then one line | topological groups | L0 | `spin_cover_su_iso`: 1 S (with G1), 1 P, both after the generator | M |
| L3 | Orbit maps: a compact group acting transitively on a sphere with a local section gives a fibration with the stabilizer as fibre. Then `G₂` on `S⁶ ⊂ Im 𝕆` with stabilizer `SU(3)` | any compact group and stabilizer; the classical groups are instances | L0, A5 | `π₁` to `π₄` of `G₂`: 6 P, the first of the exceptional atlas; checks the definition of `G₂` (decision 8) | M to L (the stabilizer is the work) | **2026-12-19**: the splitting by a global section (`SO(4)`, `SO(8)` its instances), and the fibre sequence `Stab → G₂ → S⁶` without hypotheses (`G2Sphere.lean`: transitivity and a local section from explicit automorphisms of the octonions). The stabilizer is `SU(3)` (`G2Stabilizer.lean`), and `π₁` to `π₄` of `G₂` follow (`G2LowHomotopy.lean`, six cells proved). And `π₅(G₂) = 0` (`G2PiFive.lean`: `G₂ → SO(7)` maps `SU(3) → G₂ → S⁶` to `SO(6) → SO(7) → S⁶`, so the boundary onto `π₅(SU(3))` is onto; two cells more).
| L4 | Yokota's Lemma 4.1.1 and the Jacobi identity of `𝔢₈` in Lean (decision 9) | pure algebra; **independent of everything, any free session can take it** | | the definitions of `E₇`, `E₈` no longer rest on a numerical test. **Lemma 4.1.1 done 2026-12-19** (in general, by weights and the associativity of the trace form; `E₇` no longer rests on the test); **the Jacobi identity of `𝔢₈` done 2026-12-19** (`ExceptionalAdjoint.lean`, `ExceptionalJacobi.lean`): `E₈` no longer rests on the test either; L4 is complete | M to L |
| L5 | `Spin(9)` in `F₄` (the stabilizer of a point of the octonionic plane), `G₂` in `Spin(7)` | | L3 | 2 S | L, parked |
| L6 | Bott periodicity of `U` | | a theory nobody has in Lean | 2 rules, 10 cells | parked until TauCeti moves there |

#### Lane E: equivariant (owns `Theory/Equivariant`, `Interface/Equivariant.lean`)

| # | Package | Generality | Needs | Opens | Size |
|---|---|---|---|---|---|
| E1 | The extension by `π_{p+1}(Sᵖ)` splits. **Done 2026-12-18** for `π^{C₂}_{1,4} ≅ ℤ/2 × ℤ/2` (1 P): the Hopf construction on `S^{4σ}` is invariant under `−1` and lifts the fibre inclusion; the splitting is a theorem for every space with trivial action under three hypotheses, stated in weight 4 only. The review found by hand that the same formula lifts the fibre inclusion for every even weight and that the step "of order two" works in the weights 4, 8, 12, …; the docstrings that say "only on `S^{4σ}`" are to be corrected, the generalization is not written. `π^{C₂}_{2,4}` is `ℤ/2 ×` a kernel and waits for the second stem (C2) | stated for all `(p, q, a, b)` in the range where the proof works, not for the two cells | A2 | `π^{C₂}_{1,4}`, `π^{C₂}_{2,4}`: 2 P | M |
| E2 | The row `b` in general, from the degree of `−1` on `S^{(b−1)σ}`. **Done 2026-12-18** for stem 0: `π^{C₂}_{0,w}` is `ℤ` for even `w ≥ 2` and `ℤ/2` for odd `w ≥ 3`, for every weight (`EquivariantSignDegree.lean`); no atlas key (the cells of stem 0 end at weight 3, and the two rational families need the stable stems to be finite for negative weight). Stem 1 in every weight is not covered: the boundary map is no longer onto there | | E1 | a row of the `C₂` table | M |
| E3 | Representation spheres `S^V` for an orthogonal representation `V` of a finite group, with fixed points and underlying space; `RepSphere m n` becomes the instance `V = m + nσ` of `C₂` | the based equivariant maps are already written for a group `G`; the spheres and everything after them are not. This is the mathlib-level form, and a refactoring of 31 files | E1, E2 | for reuse and upstream; no new statement Design note 2026-12-20: E3a S (about 9 files), E3b M, E3c L (optional); E3a next. | L |

Rule from now on, before E3: a new equivariant file is written for `G` and `V` wherever its proof does not use `C₂`.

#### Lane K: stable homotopy, completions, realization (owns `Theory/Stable`, `Theory/Realization`, `Interface/Maps.lean`)

| # | Package | Generality | Needs | Opens | Size |
|---|---|---|---|---|---|
| A6 | One orientation | | A2 | | M |
| K1 | Completion as a localization: in any category, for a property of objects ("`ℓ` acts invertibly"), the objects that receive at most one map from each of them, and the initial map to such an object; uniqueness. On mathlib's local objects and TauCeti's Bousfield localization. `MotivicCompletion.lean` becomes the instance for `ℓ`; `η` and `(2, η)` are new instances. **Done 2026-12-18**: `ObjectProperty.IsReflection`, `complete`, `IsCompletion` in `ForMathlib/CategoryTheory/Localization/Completion.lean`, on mathlib's `ObjectProperty.isLocal`; `η` on the homotopy sheaves of every motivic spectrum (`Theory/Stable/Motivic/StableEta.lean`, it did not exist); the completed spheres at `ℓ`, `η` and `(ℓ, η)` are one structure `SphereCompletionAt k P`, and no generated statement changed. Existence is K5 as before. The generator's terms for the one item at `(2, η)` are described in the lane's note and not written yet (G2) | one notion for the motivic completions at `ℓ` and at `η`, and for the completion at `p` on the classical and the `C₂` side | A2 | 1 S (with G2), and two more with K2 | S to M |
| K2 | The completion at `p` on the classical and `C₂` side, and the realization of a completed sphere | the same notion; for finitely generated groups the value is `⊗ ℤ_p`, which is a theorem (Bousfield–Kan) and will be a question for Konrad if a statement wants to use it as a definition | K1, A6 | 14 S and the two of K1 (with G2) | M to L |
| K3 | One stabilization: a sequence that is constant from some index on has that term as its colimit; the four stabilizations use it. **Done 2026-12-18**, smaller than planned: mathlib and TauCeti hold the statement in two halves; new are the colimit statement in the form the users need and the injective and surjective versions (`ForTauCeti/CategoryTheory/Limits/Constructions/EventuallyConstant.lean`), and the motivic `ℙ¹` case (`MotSpectrumOn.stablePi.isIso_ι`). Three copies exist (groups, `C₂`, classical stems); each has a replacement of one line that compiles (`wave-2-lane-k-examples.lean`), to be applied by lanes L, E, C. The motivic `S¹` case had nothing to replace | `ℕ ⥤ C`; classical groups, `C₂`, motivic `S¹` and `ℙ¹` | A2 | replaces three copies | S to M |
| K4 | Spectra of an endofunctor (`lean-refactoring.md` §4.5): classical, `C₂` (suspension by the regular representation) and motivic (`ℙ¹`) spectra as instances of `ForMathlib.CategoryTheory.SequentialSpectrum`, their homotopy groups as the colimit of K3 | this is where the homotopy theories share the most | K3 | the stable statements of three atlases on one definition. **2026-12-19**: the common layer with `SH(S)` its first instance; `C₂`-spaces with their fibrant replacement; one frame of fibrant simplicial presheaves for the motivic and the `C₂` spaces (decision 37, `Theory/Presheaf/`). The pointed layer too (`SPshPointed.lean`); mapping spaces, homotopy fibres and loops in the frame (`SPshMaps.lean`), `Ω^σ` on `C₂`-spaces, fibrant (`C2Loops.lean`). Open: the adjoint `X ⟶ Ω Ω^σ Y`, the suspension map, then `SH(C₂)` | M to L |
| K5 | A completion of the sphere exists in our `SH(k)` (decision 4) | from a small-object argument (`lean-refactoring.md` §4.6) | K1, K4 | the 65 statements about it are not empty K5.1 done 2026-12-20 (`HomToLocal.lean`); by the design note XL to XXL, ten sessions or more; K5.2, then K5 stops with existence open. | L |

#### Lane M: motivic (owns `Theory/Motivic`, `Theory/MilnorWitt`, `Theory/Morel`, `Theory/KTheory`, `Interface/Motivic.lean`)

| # | Package | Generality | Needs | Opens | Size |
|---|---|---|---|---|---|
| M1 | `FA1`, the free strongly `𝔸¹`-invariant sheaf of groups on a sheaf of sets, by its universal property; `pi_kq` where 2 is not invertible. **Done 2026-12-18** for `FA1` (1 S, `pi_1_0_of_s_2_1`): Morel's strongly `𝔸¹`-invariant sheaves of groups as he defines them, with a first Čech cohomology at an object of a site on mathlib's cocycles (`ForMathlib/…/H1Site.lean`), and the free one as a structure with the universal property; the statement is an existence statement. **`pi_kq` is not stated** (2 items): the source builds `KQ` on homotopy symmetric forms (Calmès–Harpaz–Nardin), and our spectrum is not known to agree with it where 2 is not invertible; a definition would hide a theorem. It needs a package of its own (homotopy symmetric forms and their Grothendieck–Witt space, L; decision 24) | | A2 | 1 S of 3 (with G3) | M |
| M2 | The rationalization of sheaves of sets and of groups; the unstable item completed at 3 (with K1); the symbol inside a localization | | A2, K1 | 4 S (with G3) | M |
| M3 | V4 and V5: a design page first, then `𝔾ₘ^{∧q}` and the simplicial circle | the `𝔸¹`-invariance of a sheafified quotient, `H¹_Nis(U, ℤ) = 0` | A2 | 4 families P, the first motivic values beyond `𝔾ₘ`. **2026-12-19**: the design page (`wave-2-lane-m.md`); `S^{q,q} ≅ 𝔾ₘ^{∧q}` and its vertices (`GmSmash.lean`); the local model `Q_q` as a pointed presheaf (`OneLocus.lean`, `GmSmashModel.lean`). `Q_q` is a Nisnevich sheaf (`GmSmashSheaf.lean`). Open: `Q_q` locally `𝔾ₘ^{∧q}`, its `𝔸¹`-invariance, the comparison theorem on the frame, the values; then V5 Step 1 done 2026-12-20 (`GmSmashCompare.lean`); by the design note: local isomorphism S–M, 𝔸¹-invariance M, values M, V4.3 L. | L |
| M4 | The stabilization and the complex realization out of a sheaf of sets. **M4a done 2026-12-18**: the sheaves of sets `π_{n+w,w}` are functors of the space, and the `𝔾ₘ`-suspension is defined on them in every degree and is the one of the groups in positive degree (`Theory/Motivic/MotivicSuspensionSet.lean`). **M4b** (L): the simplicial suspension in degree 0, that is `π₀(ΩK) ≃ π₁(K)` naturally and the exchange of the loops with the homotopy fibre of `Z(𝔾ₘ × −) → Z`; then the stabilization on sets. **M4b done 2026-12-20** (`PointedLoopsZero.lean`, `PointedLoopsExchange.lean`, `MotivicSuspensionSetZero.lean`, `MotivicStabilizationSet.lean`): the stabilization `π_{n+b,b}(S^{d+q,q}) ⟶ π^s` on sheaves of sets for every `n ≥ 0`. **M4c done 2026-12-20 by lane G** (`Theory/Realization/ComplexRealizationSet.lean`, `complexUnstableSet`, every `a ≥ b`; not formalized: its agreement with `complexUnstable` for `a ≥ b + 2`, and the degree-0 piece against the realization of the suspension). **M4c** (M, lane K, after the first piece of M4b): the realization in degree 0. Or the two rules are cut at the level of groups (decision 25) | | A6 | 2 S (with G1), after M4b and M4c or decision 25 | M4a M, M4b L, M4c M |
| M5 | Discrete valuation rings instead of valuations in Morel's files (`lean-refactoring.md` §4.8, decision 12) | closer to mathlib; touches the largest area of the code (27,000 lines) and proves nothing new | | for upstream | L |
| M6 | One definition of `GW_n` for `n ≥ 1` (`lean-refactoring.md` §7.3, decision 12) | needs the H-space structure of the Grothendieck–Witt space | | removes a warning where 2 is not invertible | L |

### 8. What depends on what

```
A1 pin ─→ A2 folders, interfaces ─┬─→ A3 (G) ──────────────→ G1, G2, G3  ←─ definitions from L, K, M
                                  ├─→ A4 (U) ─→ U1 reviews, U2 debt lists ─→ G4 proof pages
                                  ├─→ A5 (C) ─→ C1 ─→ C2 ;  C3 ;  C4
                                  ├─→ A6 (K) ─→ K1 ─→ K2 ;  K3 ─→ K4 ─→ K5
                                  ├─→ L0 ─→ L2 ;  L0 + A5 ─→ L1, L3 ;  L4 (free)
                                  ├─→ E1 ─→ E2 ─→ E3
                                  └─→ M1 ;  M3 ;  M2 (after K1) ;  M4 (after A6)
```

Between lanes there are five hand-overs: A5 to L1 and L3; A6 to M4; K1 to M2; C3 offered to L; and the definitions that lane G turns into statements.
Everything else is independent.

### 9. Waves

- **Wave 0** (one session): A1, A2. A full check, a report. **Done 2026-12-18**, on `main` and released as `v0.7.0`.
- **Wave 1** (five sessions, ordered by Konrad on 2026-12-18; the trunk is the integrator's branch): A3 (G), A4 (U), A5 (C), A6 (K), and L0 (L), which needs nothing of the others. E1 (E) and
  M1 (M) can start at the same time if the budget allows; otherwise they open wave 2. Ends with the pilot page of the first stem in front of Konrad, and 34 items without a statement.
  **Done 2026-12-18**: the five branches are merged into the trunk (35 items without a statement, the bound is the one more); A5, A6 and L0 were each
  read by a fresh reader against `lean/STYLE.md`, and the lanes corrected what was found (no statement was wrong; the reports are `wave-1-review-lane-*.md`
  in the notes folder of the sessions, and what was left is in the section "After the review" of each lane's note). E1 and M1 open wave 2.
- **Wave 2** (started 2026-12-18 with the five sessions of wave 1: C1 then C2 in the session of lane C; L1 then L2 in that of lane L; K1 then K3 in that
  of lane K; E1 then E2 in the session of lane U, which works as lane E; M1 and M4 with their statements in the session of lane G, which works as lane M
  too; the rules are `wave-2-rules.md` in the notes folder of the sessions): C1 then C2; L1, L2, L3 (L4 in a session of its own, when one is free); E2; K1, K3, then K2; M1, M2; G1 to G3 as the definitions arrive; U1 on
  each merge, U2.
  **Merged 2026-12-18, at Konrad's word, before anything goes on**: C1 and the first two steps of C2; L1, L2; K1, K3; E1, E2; M1, M4a. 133 proved (130), 3,447 statements (3,446),
  34 items without one (35). Each lane was read by a fresh reader (`wave-2-review-lane-*.md` in the notes folder): no Lean statement was found wrong, the corrections are docstrings and go to the lanes. The full check of the trunk is green. What the packages left is in their rows above and in
  "From wave 2" under the decisions. The sessions go on since the merge, each with its review first: lane L with `exists_zpow_coneGenLoop` and L3;
  the session of lane G with the generated statement of `spin_cover_su_iso` and M2 (the terms at `(2, η)` wait for lane K's renames); lane K with K2;
  lane C with C2 from the kernel of the suspension on; the session of lane U with the lift of E1 in the weights `4j` and U2 for the equivariant area.
  The three replacements of K3 are with lanes L, E, C.
  **Narrowed the same day** (Konrad: the sessions run on Opus 5.5 from here and stop soon, to spare the budget): each lane does the corrections of its
  review and the small asks (the replacements of K3, lane E's interface lemma, lane L's duplicate), lane G also the statement and proof of
  `spin_cover_su_iso`, lane K also the renames and the bridge to mathlib; then a report and a pause. L3, K2, M2, C2 from (a2) on, the lift of E1 in
  the weights `4j` and U2 wait for the next wave.
  **Merged again the same day, at Konrad's word** (no push): the corrections of the five reviews, the three replacements of K3 (lanes L, E, C now
  apply lane K's colimit lemmas), lane E's interface lemma (`IsFiberSequence.injective_map_incl_of_surjective_map_proj`, lane C), lane L's
  duplicate removed (`homotopyGroupMap_unitSphereMap_eq_inv` a corollary of TauCeti's statement), lane K's renames (`SphereCompletionAtPrimeEta`,
  `SH.IsCompleteAtPrimeEta`, …) and its bridge to mathlib (`isReflection_iff_exists_corepresentableBy`), and `spin_cover_su_iso` stated and proved
  (lane G on lane L's covering): 134 proved, 3,448 statements, 33 items without one. What each lane would take up next is at the end of its note
  (`wave-2-lane-*.md`): `exists_zpow_coneGenLoop` worked out on paper (80 to 120 lines), C2's step (a2) planned in four steps, the lift of E1 for
  every odd `k` checked by hand, a draft for M2 (`wave-2-lane-m-m2-draft.patch`, untested), and K2 found larger than its row says: it needs a
  category of `C₂`-spectra first (K4, or lane E), because the sources compare completed spectra, not completed groups.
  **Went on 2026-12-19, at Konrad's word, each lane to the next pause point** (Opus 5.5): lane L `exists_zpow_coneGenLoop` and the splitting
  `G ≃ₜ X × H` of L3; lane C step (a2) of C2 (the one-cell form if the general one stalls); lane E the lift of E1 for every odd `k`; lane G M2 in the
  narrow reading of decision 32; lane K the comparison of `SH.stablePiEta` with `etaPeriodicPi` and a design note for K4 (K2 waits for decision 33).
  **Merged 2026-12-19, at Konrad's word** (no push): lane L the boundary of a generator for every `m ≥ 3` (L1 is complete) and the splitting
  `G ≃ₜ X × H` (SO(4), SO(8) as instances not done, 40 to 60 lines); lane C (a2) for one cell (about 600 of 900 to 1,400 lines; several cells,
  the fibre conditions, the CW model, (a2') remain, 700 to 1,300 lines); lane E the lift and the splitting for every odd `k`; lane G two new
  statements (M2 in the narrow reading); lane K the map from `etaPeriodicPi` to the colimit along `η` (not yet an isomorphism) and the design
  of K4. 134 proved, 3,450 statements, 32 without one. The next step of each lane is at the end of its note (`wave-2-lane-*.md`).
  **Resumed the same day, at Konrad's word** (questions go to the integrating session, no sessions of their own): lane L `SO(4)`, `SO(8)` as
  instances of the splitting, then `G₂` on `S⁶` as an orbit map; lane C (a2) for several cells and the fibre conditions; lane E the weight-`4j`
  splitting on the torsion hypothesis alone, then U2 for the equivariant area; lane G the terms at `(2, η)`; lane K the isomorphism of the
  `η`-periodic comparison by cofinality.
  **Merged the same day, at Konrad's word**: lane K the agreement of the two `η`-periodic homotopy sheaves (proved); lane C (a2) for any number
  of cells (about 750 lines done, 480 to 910 left); lane L `SO(4)`, `SO(8)` as instances and `G₂` on `S⁶` (the fibre sequence under two named
  hypotheses; the basic triples, 400 to 600 lines, would remove them); lane E stem 1 in the weights `4j` up to one named hypothesis, and U2 for the
  equivariant area; lane G one statement at `(2, η)`. 134 proved, 3,451 statements, 31 without one. Konrad decided 34 and 36 (below).
  **Resumed again the same day, at Konrad's word**: lane L the basic triples of the octonions (the `G₂` fibre sequence without hypotheses); lane C
  the CW model of (a2) and its transfer; the session of lane U takes L4 (Yokota's Lemma 4.1.1, the Jacobi identity of `𝔢₈`); lane G decision 36 in
  Lean (the definition, the cell `a = b + 1`, the comparison with `F ⊗ ℚ = 0`); lane K the start of K4 on decision 34 (the common layer of spectra,
  `SH(S)` its first instance, `C₂`-spaces on the orbit category and `SH(C₂)` the second).
  **Merged, pushed and deployed the same day, at Konrad's word**: the `G₂` fibre sequence without hypotheses; (a2) for every `(m+1)`-connected
  space (route (a) has 1,750 to 2,850 lines left: (a2'), (a4), (a1), (a3), the assembly); Yokota's Lemma 4.1.1; decision 36 in Lean, with
  `F ⊗ ℚ = 0` exactly for the locally torsion sheaves (proved); the start of K4 (the common layer of spectra, `SH(S)` its first instance,
  `C₂`-spaces and `C₂`-spectra; `SH(C₂)` waits for the `C₂` homotopy groups and their suspension map). 134 proved, 3,452 statements.
  **Went on after the deploy, at Konrad's word in the lanes' sessions** (not merged yet): lane L the stabilizer of a point of `S⁶` in `G₂` is
  `SU(3)`, so `SU(3) → G₂ → S⁶`; lane U the Jacobi identity of `𝔢₈` (L4 complete); lane C (a2') in degree four; lane K the fibrant replacement
  of `C₂`-spaces and `π` of its fixed points, then the route question (decision 37).
  **Resumed again the same day, at Konrad's word**: lane L `π₁` to `π₄` of `G₂` from `SU(3) → G₂ → S⁶`; lane C (a4), then (a1); lane U the
  map `J` on the stable groups for its two rules (G1); lane K route (b) of decision 37, the frame of lane M's presheaves for any small category,
  with the motivic and the `C₂` spaces as instances; lane G, off those files this round, the design page of M3 and `𝔾ₘ^{∧q}`.
  **Merged, pushed and deployed the same day, at Konrad's word** (lanes L, C, U, K; lane G had not started): `π₁` to `π₄` of `G₂` (six cells);
  the Jacobi identity of `𝔢₈` (L4 complete); (a4) and (a1) of C2 (left: (a3) and the assembly, 1,000 to 1,800 lines); the two rules of `J` from
  two named hypotheses; decision 37 carried out. 140 proved, 3,452 statements.
  **Resumed the same day, at Konrad's word**: lane L `π₅(G₂) = 0` (the boundary `π₆(S⁶) → π₅(SU(3))`); lane C the first part of (a3), the
  3-connected cover of `S³`; lane U Whitehead's stable `J` (`StableJ`); lane K the pointed layer of the frame; lane G steps 1 and 2 of V4 (the local
  model of `𝔾ₘ^{∧q}` and its `𝔸¹`-invariance), then step 3 after lane K's pointed layer; the simplicial circle of V5 later, to a classical lane.
  **Merged, pushed and deployed the same day, at Konrad's word**, with the fix of the site build (the marks "proved in Lean" from
  `lean/proved.txt`): `π₅(G₂) = 0` (two cells); `π₅(S³) ≠ 0` reduced to `H₆` of the 3-connected cover of `S³`; step 1 of `StableJ`; the pointed
  layer of the frame; the local model `Q_q`. Lane U goes on with steps 2 to 4 of `StableJ` (Konrad: "lane U go on with 2 to 4").
  **Resumed the same day, at Konrad's word, lanes L, C, K, G** (lane U is on steps 2 to 4 of `StableJ`, step 2 done): lane L the next cells of
  the groups' atlases within reach, `π₆(G₂) ≅ ℤ/3` first if `π₆(SU(3))` is; lane C piece 1 of (a3), the cover `Y` as the pullback of the path
  fibration of a `K(ℤ, 3)` and its link to TauCeti's cover; lane K item (2), `Ω^σ Z` as a fibrant homotopy fibre; lane G the second half of V4
  step 1 (`Q_q` a Nisnevich sheaf, locally `𝔾ₘ^{∧q}`).
  **Merged, pushed and deployed the same day, at Konrad's word**: no new cell (142). `StableJ` constructed (lane U, all four steps); the CW model
  of the cover of `S³` (lane C; `π₅(S³) ≠ 0` is 500 to 900 lines away); four degree-5 cells of the groups reduced to `π₅(S³) ≠ 0` (lane L: every
  other open cell of the groups needs `π₆(S³)` or more, or Bott periodicity); `Ω^σ` on `C₂`-spaces (lane K); `Q_q` a sheaf (lane G).
  **Konrad, 2026-12-19: "32 (a), 35 (b), and finish wave 2".** The lanes go on, round after round, until wave 2 is done; the integrator merges
  them into the trunk at each pause (push and deploy at Konrad's word). This round: lane C pieces 2 and 3 of (a3), then `π₅(S³) ≠ 0` and the cells
  it closes; lane K the rest of `SH(C₂)`, then K2; lane L L5 (`Spin(9)` in `F₄`, `G₂` in `Spin(7)`), for the rule of G1; lane G decision 35 (b)
  in the data and the generator, and the item completed at 3 on decision 32 (a), then M4b; lane U U2 for the other areas.
  Lane L found L5 far larger than its row (`Spin(9) → F₄`: several thousand lines; `G₂ → Spin(7)` injective at 2: Spin(7) and its bundle, 800 to
  1,500 lines, then `π₆(G₂)`, out of reach); the integrator parked it again, keeping `G2Spin7.lean` (`G₂ → SO(7)`, the map `g2_in_spin7`). The
  two rules of G1 on these maps stay open. Lane L fixes the debt of its own files instead (U2).
  **Wave 2 finished on 2026-12-20**, as far as it can go without Konrad: C2 done (`π₅(S³) ≠ 0`, 15 cells, 157 proved); M4 done (M4b, M4c),
  so the Freudenthal rule and the quadrics' realization rule are stated on their whole ranges (decision 25 moot); K4 done and the first
  step of K2 (`SH(C₂)`, `C2Completion.lean`); M2/G3 as far as they close (decisions 32 (a), 35 (b); the item completed at 3 needs
  Asok–Fasel's exact sequence, the others `Hmot`, `KadamsQ` or a reading on pointed sets); U2: Classical, Groups, Motivic, Presheaf clean
  and tested (Foundations: lane C's four cube files are left). Left of wave 2: K2's ten realization rules (decision 38) and G2 after it;
  G1's `Spin(9) → F₄` (L5, parked); the two rules of `J` rest on Adams' theorem.
  **Wave 3, resumed 2026-12-20** (Konrad: decision 38 (a), "let the other lanes resume until the next pause point"), each lane to its first
  good sub-milestone, with a design note first: lane K the Betti realization `SH(ℝ) ⥤ SH(C₂)` (decision 38 (a)); lane C the debt of its four
  foundation files (Foundations into `CLEAN`), then C3; lane G M3 (V4); lane L K5 (a completion of the sphere exists in `SH(k)`); lane U U3
  (`lean-upstream.md` for waves 2 and 3, lane U's file this round), then E3 as a design note only.
  Done in that round: C3.1 (a spectral sequence with two rows d apart), Foundations clean, M3 step 1 (𝔾ₘ^{∧q} → Q_q), R1 of the
  Betti realization, K5.1, U3, the E3 design note (E3a S, E3b M, E3c L). **Second round of wave 3, 2026-12-20** (Konrad: "Go on"),
  each lane to its first good sub-milestone and then paused: lane C C3.2 (the Serre spectral sequence in the cohomological shape); lane G
  M3's local isomorphism and 𝔸¹-invariance; lane K R2, then pause; lane L K5.2 (homotopic maps are equal in `SH`), then K5 stops with
  existence open; lane U E3a.
  Done in the second round: C3.2a (the Serre spectral sequence over a CW complex converges strongly; `serreGysin_exact`; C3.2b next,
  150–300 lines); M3 steps 2 and 3 (𝔾ₘ^{∧q} → Q_q a Nisnevich-local isomorphism, Q_q 𝔸¹-invariant in every characteristic; next Q_q as a
  local discrete space S, its values M, V4.3 L); R2 (`bettiRe ⊣ bettiSing`; R3 next); K5.2 (homotopic maps of motivic spectra are equal in
  `SH(S)`; K5 stopped, the rest 13–20 sessions, mostly K5.4; completions in `SH(C₂)` first would cost 5–8); E3a (`RepSph` for any group;
  E3b next). All five lanes paused.
  **Third round of wave 3, 2026-12-20** (Konrad: "Go on, then merge, push and deploy"), each lane to its first good sub-milestone:
  lane C C3.2b; lane G Q_q as a local discrete space (then its values, if the round allows); lane K R3; lane L the completions in
  `SH(C₂)` (a design note, then its first step; K5 stays stopped); lane U E3b.
  Done in the third round: C3.2b (the two-row exact sequence in homology, H_m(E) and twisted homology of a CW base, m ≥ d + 1; left:
  low degrees S, an arbitrary base S–M, C3.3); Q_q a fibrant local discrete space (its values next, M–L in four pieces); R3 part one
  (`Re` preserves binary products and the point; left of R3 the pointed realization and smash products, M); C2C.1 (homotopic maps of
  `C₂`-spectra are equal in `SH(C₂)`; the estimate for completions in `SH(C₂)` corrected to 12–18 sessions, as stability needs
  Freudenthal or Blakers–Massey for simplicial sets; a middle stop after C2C.4, 5–7 sessions; note `wave-3-lane-l-c2-completion.md`);
  E3b (the smash product of representation spheres for any group; the C₂ files compared, not rewritten). All five lanes paused.
- **Wave 3**: C3; K4; M3; E3; G4; U3. Then K5, C4, M5, M6, L5 as far as they are wanted.

What the waves 1 and 2 would give if every package closes: 130 → 156 proved and a row of the `C₂` table (three families more with C3); 49 → 7 without a
statement (`Hmot`, `KadamsQ`, the two rules with `Spin(9) → F₄` and `G₂ → Spin(7)`, the bound over a `p`-adic field), more if the map rules after completion do not all close, and the five
open values counted as open; every proved statement with a page of its argument; the three families of groups and the completions each on one definition
(the four stabilizations with K3 and K4).

### 10. Not planned

- The half of T7 on `p`-local vanishing: no cell of the atlas is such a statement.
- The image of `J`, the values with `K^MW`, the stems from 3 on: as under "Not reachable" below.
- A language model that writes the prose of the proofs (§4).

## Report on the ten milestones (2026-12-18)

Every proof below builds with `lake build` and depends only on `propext`, `Classical.choice`, `Quot.sound`.

**Proved** (61 → 130 statements):

- T1: `hopf_edge_suspension_iso` and `hopf_splitting_s4_s8` (`HopfBundle.lean`, `HopfSplitting.lean`).
- T2: `serre_stem_1`, `πₙ₊₁(Sⁿ) ≅ ℤ/2` for `n ≥ 3`, with the cells of the first stem in the sphere tables, `π₄(S²)`, `π^s_1`, and `π₄` of `SO(3)`, `SO(4)`, `Sp(2)`
  (`LoopCup.lean`, `ProjectivePlane.lean`, `FirstStem.lean`).
- T3: `freudenthal_even_sphere_2n_surjective` (`FibreLifting.lean`, `FreudenthalEven.lean`).
- 22 cells of the stable `C₂` tables in the stems `−1` and `−2`: they are `π^s_{s−w}` by the fixed-point map, which was proved bijective for `s < 0` before.
- T5: `c2_freudenthal_iso` and `c2_freudenthal_edge`, the equivariant suspension theorem for `C₂` and the representation spheres (`CubeCompression.lean`,
  `EquivariantCompression.lean`, `SphereLoopMap.lean`, `EquivariantLoops.lean`, `EquivariantConjMaps.lean`, `EquivariantFreudenthal.lean`). Not by the five lemma of
  the plan but by compressing cubes one free cell at a time; the route is under T5 below.
- Three cells of the stable `C₂` table in the stem `0` (`EquivariantStableZero.lean`): `π^{C₂}_{0,0} ≅ ℤ ⊕ π^s_0`, `π^{C₂}_{0,1} = 0`, `π^{C₂}_{0,2} ≅ ℤ`. The
  stabilization is additive, so a group in the stable range is the stable stem; the unstable values were proved before (the equivariant degree, the two rows
  with a trivial target), the middle one sits at the edge of the range, where the stabilization is onto.
  With the first, the family `heller_ormsby_rational_c2_zero` (`π^{C₂}_{0,0} ⊗ ℚ ≅ ℚ ⊕ ℚ`).
- The covering `Sp(2) → SO(5)` (`SpinFive.lean`): conjugation on the Hermitian quaternion matrices of trace zero; kernel `±1`, onto because pairs of
  reflections generate `SO(5)` (TauCeti) and a unit vector acts as minus a reflection. So `πᵢ(SO(5)) ≅ πᵢ(Sp(2))` for `i ≥ 2`, and three cells:
  `π₄(SO(5)) ≅ ℤ/2`, `π₃(SO(7)) ≅ π₃(SO(9)) ≅ ℤ` (`π₃(SO(n)) ≅ ℤ` for `n ≥ 5`).
- T6, the first part (`BottMap.lean`): `π₄(SU(3)) = 0` and `π₅(SU(3)) ≅ ℤ`, so `π₄(SU(n)) = 0` and `π₅(SU(n)) ≅ ℤ` for `n ≥ 3`, four cells of `SU(3)` and
  `SU(4)`. The Bott map
  `(v, t) ↦ R_v(2πt) R_b(2πt)⁻¹` is a homeomorphism `ΣS² ≃ SU(2)` and extends from the equator `S³ ⊂ S⁵` to `ΣS⁵ → SU(3)`; the route is under
  "T6, as built" below. Then `π₄(SO(n)) = 0` for `n ≥ 6` (`RealificationSix.lean`), two cells of `SO(7)` and `SO(9)`: the realification
  `SU(3) → SO(6)` and the covering `Sp(2) → SO(5)` agree on `Sp(1)`. The same square in degree 5 gives the cell `π₅(SO(6)) ≅ ℤ`.
- Two cells in weight 3 (`EquivariantFixedBoundary.lean`, `EquivariantLoopFixed.lean`, `EquivariantStableThree.lean`): `π^{C₂}_{0,3} ≅ ℤ/2` and
  `π^{C₂}_{1,3} ≅ ℤ/2`. The route is under "The cells of weight 3, as built" below.

**Stated, not proved** (3,026 → 3,437 statements; 49 items of the atlas have none, 217 before):

- T10, M4: 22 statements of motivic items with the characteristic inverted or rationalized (`LocalizedSheaves.lean`).
- T10, M5 and M6: 65 statements of 22 stable motivic items completed at 2 (`MotivicCompletion.lean`): five entries, the 46 cells of Dugger–Isaksen's three
  tables, eleven families of non-zero classes, the vanishing in negative stems over `ℂ` and the two base rules from `ℂ`. The completed sphere is not
  constructed: a statement holds for every object of `SH(k)` under the sphere with the universal property of the completion (below, Decisions).
- 321 statements of the exceptional atlas, every cell of it: `G₂`, `F₄`, `E₆`, `E₇` and `E₈` are defined (`ExceptionalGroups.lean`); the maps are not.
  Three of them (`π₁` of `E₆`, `E₇`, `E₈` at 2) need `π₁` of a topological group to be commutative, which is proved (`TopologicalGroupPi.lean`).
  The definitions of `E₇` and `E₈` contain transcribed formulas; `lean/numerics/yokota_check.py` checks them numerically (below, Decisions).

**Open** (what of it is planned is in the plan above):

- T4 (Serre's rational theorem) waits for a Gysin sequence over a base that is not a sphere (below); with it T7.
- T6: `π₄(SU(3)) = 0`, `π₅(SU(3)) ≅ ℤ`, `π₄(SO(6)) = 0` and `π₅(SO(6)) ≅ ℤ` are proved (above). Not proved: the cells that need the second stem (below). T8, T9: not started.
- More cells of the stable `C₂` tables, the next ones (looked at on 2026-12-22, by hand, nothing coded):
  - `π^{C₂}_{1,2} = 0` (`araki_iriye_low_stems.s1_w2`) first. It is on the edge of the equivariant suspension theorem, so
    `π^{C₂}_{p+1,2}(S^{p,0}) ≅ π_{p+1}(Sᵖ) = ℤ/2` maps onto it. The generator is the image of the fibre inclusion of `η`; the
    equivariant Hopf map `S^{1+2σ} → S^{1+σ}` has underlying map `η`, so by naturality this is the Hopf map composed with a class of
    `π^{C₂}_{0,1} = 0` (proved). Missing: the equivariant Hopf map, its underlying class, that naturality.
  - Then `π^{C₂}_{2,3} = 0` (`s2_w3`) in the same way with `η²`.
  - `π^{C₂}_{2,4} ≅ (ℤ/2)²` (`s2_w4`): `c2StablePi_two_four` gives `ℤ/2 × K`, and `π_{p+2}(Sᵖ) ≅ ℤ/2` is proved since. Left: `π_{p+2}(Sᵖ)`
    injects. The sufficient condition named in `EquivariantStemOne.lean` (surjectivity one weight lower) fails: that group is
    `[ΣᵖRP², Sᵖ] ≅ ℤ/4`, the image `ℤ/2`. It needs that the top cell of `RP³` splits off stably.
- The rule `spin_cover_sp_iso` is stated and proved (2026-12-18, `SpinCover.lean`): `spinCoverSp n m i h` is the map of `πᵢ` of the covering `Sp(n) → SO(m)`,
  where `h` says that `(n, m)` is `(1, 3)` or `(2, 5)`; the generator writes the target index of a map that exists for single groups as the line through
  its points (`2n + 1`), and the statement's condition `n = 1 ∨ n = 2` gives `h`. `spin_cover_su_iso` (`SU(4) → SO(6)`) needs that covering, which is not built.
- `π₄(SO(n)) = 0` for `n ≥ 6` is proved (2026-12-18, `RealificationSix.lean`): the realification `SU(3) → SO(6)` restricts on `SU(2)` to the image of
  `diag(1, a)` under `Sp(2) → SO(5)` (right multiplication by `ā` on `ℍ = ℂ ⊕ ℂ j`), and `Sp(1) → Sp(2) → SO(5) → SO(6)` is onto on `π₄`. `π₅(SO(6)) ≅ ℤ`
  follows in the same way (the square makes `π₅(SO(5)) → π₅(SO(6))` zero). Left in degree 5: `π₅(SO(3))`, `π₅(SO(4))`, `π₅(SO(5))` need `π₅(S³)` (the
  second stem, not proved); `π₅(SO(7)) = π₅(SO(9)) = 0` needs that the boundary `π₆(S⁶) → π₅(SO(6))` is onto. A route for that without unwinding the
  boundary map: `T(x) = r_x r_{e₀} : S⁵ → SO(6)` (two reflections) extends over a hemisphere of `S⁶` in `SO(7)`, so its class dies in `SO(7)`, and
  `T(x) e₀ = 2⟨x, e₀⟩x − e₀` doubles the angle from `e₀`; what is missing is that this map is the square on `π₅(S⁵)` (degree 2). Worked out, not coded: with the base point `b` on the equator (`b ⊥ e₀`) and a
  generalized loop of `S⁵` at `b` that is symmetric under `t ↦ 1 − t` and the reflection in `e₀`, the composite is the concatenation of two loops that are
  each bijective off the boundary (generators, by TauCeti's `isIso_hurewicz_of_forall_ne`), and the second is the first up to the reflection and the
  reversal; that a reflection acts by `−1` is in TauCeti on homology (`reducedSingularHomologyFunctor_map_reflection_unitSphereMap`), not on `π₅`. The rule
  `spin_cover_su_iso` needs the covering `SU(4) → SO(6)` (not built).
- No cell of the tables is a `p`-local vanishing below the first `p`-torsion (stem `< 2p − 3`): the `p`-primary tables start at stem 20. So that half of
  T7 would prove no cell.
- T10: 43 motivic items have no statement; most wait for a definition (the completion at `η`, the realizations on completions, `H_mot`, the Adams
  eigenspaces) or for a decision.
  The zeroth line over `ℤ_(p)` is stated on `MilnorWittK.degree`, the presentation over the ring (Röndigs, Definition 2.1, read in the cached text of arXiv v2).
  The uniform torsion bound `aery_uniform_torsion_bound` is stated as `∃ N > 0, ∀ k perfect, N • 𝟙 = 0` on the sheaf with the characteristic inverted,
  for each stem and weight: the field is quantified after the number.

**Decisions waiting for Konrad** (at the end): the cohomological dimension in `cd k ≤ 2` (blocks seven items); to confirm, the statements with the characteristic inverted on
the groups of sections, the two data edits of notation, `ringChar k ≠ 2` over `F_q`, and the definitions of `G₂`, `F₄`, `E₆`, `E₇` and `E₈` (the last two
contain transcribed formulas whose identities are checked numerically, not in Lean); from before, the orientation of the realization maps.

## State at the start (`279739a`)

2,429 of the generated statements are unproved, nearly all of them values in tables. 61 are proved. `c2_equivariant_degree` (`q ≥ 2`) is
**already proved** on `main` by the shorter route through the reflection `ρ` (`EquivariantDegreeRow.lean`), so it is no milestone here.

**What changed the order.** The pinned TauCeti has much more than the older notes assume: Hurewicz modulo a Serre class and
rationally, `n`-connected covers and induction along the Whitehead tower, the homology of `ΩSⁿ` with multiplication by its generator,
James' reduced product and the James–Hopf map, the Serre spectral sequence, cup products of products of spheres, and a Hopf invariant. With our
`FibreHomology.isZero_fibre`, which holds over every ring, that is enough for classical statements that the notes had parked. One of them,
the first stem, settles about twenty cells in four atlases. So the classical part comes first.

## The milestones

Sizes: S is one or two files, M several, L a theory of its own.

| # | Goal | Statements | Files | Size | Needs |
|---|---|---|---|---|---|
| T1 ✓ | Spheres with a multiplication: the suspension `πᵢ(Sⁿ) → πᵢ₊₁(Sⁿ⁺¹)` is injective for `n = 1, 3, 7`, and splits off | `hopf_edge_suspension_iso`, `hopf_splitting_s4_s8` | new: `HopfBundle.lean`, `HopfSplitting.lean`; `Maps.lean`, `ClassicalUnstable/Rules.lean` | M | – |
| T2 ✓ | The first stem: `πₙ₊₁(Sⁿ) ≅ ℤ/2` | `serre_stem_1`; the cells of stem 1 of the sphere tables, `π₄(S²)`, `toda_stable_stems.k1`, and what follows from `S³` for `SO(3)`, `SO(4)`, `Sp(2)` | new: `LoopCup.lean`, `ProjectivePlane.lean`, `FirstStem.lean` | M to L | – |
| T3 ✓ | One step past the edge for even spheres | `freudenthal_even_sphere_2n_surjective` | new: `FibreLifting.lean`, `FreudenthalEven.lean` | M | the cup product of T2 |
| T4 (waits, see below) | Serre's theorem: the rational homotopy of spheres | `serre_rational_unstable_zero`, `serre_rational_unstable_q`, `serre_rational_stable_zero` | new: `RationalEilenbergMacLane.lean`, `SerreRational.lean` | L | T2 |
| T5 | The equivariant Freudenthal theorem (E5) | `c2_freudenthal_iso`, `c2_freudenthal_edge` | new: `EquivariantFreudenthal.lean` | L | – |
| T6 | Values that follow from the low stems and the fibrations between the groups | cells of degree `≤ 5` of `SU`, `SO`, `Sp` | `ClassicalGroupsValues.lean` and the generated tables | M | T2 |
| T7 | The second stem, and `p`-local vanishing below the first `p`-torsion | `serre_stem_2`; the cells `⊗ ℤ_p ≅ 0` of low stem | new | L | T2, T3, T4 |
| T8 | F2 converse, then Freudenthal for `n`-connected spaces and Blakers–Massey (F7, F8) | none | `CartesianUpTo.lean` and new files | L | – |
| T9 | V4, V5: the smash powers of `𝔾ₘ` and the simplicial circle | `gm_smash_discrete_vanishing`, `gm_smash_higher_contractions`, `simplicial_circle_contracted`, `simplicial_circle_higher_vanishing` | a design page, then `Motivic*.lean` | L | – |
| T10 (M4 ✓) | The 83 items without a statement (M4–M9 of `lean-next-steps.md` §3), the localized sheaves (M4) first: 67 are left | new statements, no proofs | the generator, `SmoothNisnevich.lean`, new files | L | – |

Order: T1, T2, T3, T4; then T5; T6 whenever a value it needs is proved. T7–T10 as far as the budget goes, T10 (M4) before T8, because T8 proves no
statement of the atlas.

### The routes

**T1 (ours).** If `Sⁿ` is an H-space, James' construction `J(Sⁿ)` maps back to `Sⁿ` (multiply the letters), or, without James, the Hopf
construction `S²ⁿ⁺¹ → Sⁿ⁺¹` is a fibration with fibre `Sⁿ` whose inclusion is null-homotopic. Its boundary map is then a left inverse of the suspension up to an
automorphism. So the suspension is injective in every degree, and `π_i(Sⁿ⁺¹) ≅ π_{i-1}(Sⁿ) × π_i(S²ⁿ⁺¹)`. At the edge `i = 2n − 1` it is also onto (Freudenthal), and one
more suspension is already stable.

**T2 (ours).** `π₄(S³)` is generated by the suspension `Eη` (Freudenthal at the edge). Complex conjugation on `S³ ⊂ ℂ²` has degree `+1` and covers a reflection of
`S²`, so `Eη = −Eη`. It is not zero: if `S² → ΩS³` were trivial on `η`, it would extend over `ℂP² = S² ∪_η D⁴`, where the generator `x` of
`H²( ; 𝔽₂)` has `x² ≠ 0`. But in `ΩS³` this square is zero, because the product map `S² × S² → ΩS³` is onto on `H₄` and pulls `x` back to `a + b`, with `(a + b)² = 2ab = 0`.

**T3 (ours; built over `ℤ`, where the square is twice a class that does not vanish on the generator).** The same square over `ℚ`, for `Sⁿ → ΩSⁿ⁺¹` with `n` even, is `2ab ≠ 0`, hence generates `H²ⁿ(ΩSⁿ⁺¹; ℚ)`. A map `S²ⁿ → ΩSⁿ⁺¹` pulls it back to a square of
a class in `Hⁿ(S²ⁿ) = 0`. So the Hurewicz map of `ΩSⁿ⁺¹` vanishes in degree `2n`, and by the relative Hurewicz theorem every class of `π₂ₙ(ΩSⁿ⁺¹)` comes from `Sⁿ`.

**T4 (ours).** For odd `n` by induction: if `Sⁿ → K(ℤ, n)` is an isomorphism on rational homology, then the fibration `K(ℤ, n) → * → K(ℤ, n+1)` gives `K(ℤ, n+1)` the Betti
numbers of `ΩSⁿ⁺²`; the map `ΩSⁿ⁺² → K(ℤ, n+1)` is not zero in the degrees `j(n+1)`, because `(Sⁿ⁺¹)^j → K(ℤ, n+1)` pulls the `j`-th power of the generator back to `j!` times the
top class; so it is an isomorphism, its fibre is rationally acyclic (`isZero_fibre` over `ℚ`), and the rational Hurewicz theorem gives `π_i(Sⁿ⁺²) ⊗ ℚ = 0`. For even `n` the
unit tangent bundle `Sⁿ⁻¹ → V → Sⁿ` has the rational homology of `S²ⁿ⁻¹`.

**T4 waits for a Gysin sequence (2026-12-18).** The route above needs the rational homology of `K(ℤ, 2m)`, and that needs the fibration
`K(ℤ, 2m−1) → * → K(ℤ, 2m)`, whose base is not a sphere. What the pinned TauCeti has: the Wang sequence of a Serre fibration over a sphere
(`Singular/Fibration/Sphere/`), the Gysin sequence of the sphere bundle of a vector bundle (`Topology/VectorBundle/Thom/Gysin.lean`), the comparison
theorem "fibre and base give the total space", also modulo a Serre class (`Singular/Fibration/Comparison.lean`), and of the Serre spectral sequence
over a CW complex the convergence and the row `q = 0` of the second page only (`Singular/Fibration/BaseRow.lean`). None of them gives the homology of the
base of a fibration whose fibre is a rational homology sphere and whose total space is contractible. Every route I tried comes back to this: the
Wang sequence of `K(ℤ, n−1) → Sⁿ⟨n⟩ → Sⁿ` compared with the path fibration of `Sⁿ` shows only that `H_*(ΩSⁿ; ℚ) → H_*(K(ℤ, n−1); ℚ)` is injective as far as the cup
powers of the generator reach; that it is onto is the same question again. Only `n = 3` is within reach without it, with `K(ℤ, 2) = ℂP^∞` and
the powers `x^k = k!·γ_k` in `H^*(ΩS³)`, the square of T3 for every `k`. What would unblock T4: the row `q = d` of the second page of the Serre
spectral sequence for a fibre with the rational homology of `S^d` over a simply connected base, or a Thom isomorphism for such a fibration
(either is a TauCeti-sized project, L). The three statements of T4 and the `p`-local vanishing of T7 wait for it; `serre_stem_2` needs in addition
`H₅(K(ℤ/2, 3); ℤ)`.

**T10, M4 (built 2026-12-18).** `LocalizedSheaves.lean`: `AbSheaf.tensor F A`, the sheaf associated to `U ↦ F(U) ⊗ A`, and `AbSheaf.torsion F n`. The generator
tensors the cell and the value of a motivic item with the characteristic inverted (`ℤ[1/e]`, `e` the exponential characteristic) or rationalized (`ℚ`): groups
on the level of sections, sheaves on the level of sheaves (SPEC §5.7). 22 statements for 16 items and six cells of a table; what stays without one and why is in
`lean-next-steps.md` §3.

**T5.** `lean-next-steps.md` §4, E5: the five lemma along the sequences that remove one free cell, from the underlying spheres and the fixed points.

**T5, as built (2026-12-18).** The plan below (exact sequences and the five lemma) was not followed; the proof compresses cubes instead, which treats `π₀`, the
base points and the group structures uniformly.

1. `CubeCompression n φ` (`CubeCompression.lean`): every `n`-cube in the target of `φ` whose boundary is lifted is homotopic, relative to the boundary, to the image
   of a cube with that boundary. An `m`-connected map compresses `n`-cubes for `n ≤ m` (TauCeti's disk compression in the mapping cylinder); a map that compresses
   `n`- and `(n+1)`-cubes is bijective on `π_n` at every base point.
2. One free cell (`EquivariantCompression.lean`): for a based map `e : X → Y` of `C₂`-spaces, if `e` compresses `(n + b + 1)`-cubes and the induced map on
   `Map_*(S^{bσ}, −)^{C₂}` compresses `n`-cubes, the induced map on `Map_*(S^{(b+1)σ}, −)^{C₂}` compresses `n`-cubes: compress on the equator, lift the homotopy
   along the restriction (a fibration, `EquivariantFibration.lean`), compress the remaining cube on the upper hemisphere, double it equivariantly.
3. The suspensions as such maps (`EquivariantLoops.lean`, `EquivariantConjMaps.lean`, `EquivariantFreudenthal.lean`): the trivial one is induced by
   `S^{p,q} → ΩS^{p+1,q}` (loops with the action on the values; maps into loops are loops of maps), the sign one by `S^{p,q} → Ω^σ S^{p+1,q+1}` (based maps out of
   `S^σ` with the conjugation action; maps into them are maps out of the smash product).
4. Connectivity: on the underlying spheres both are the map of Freudenthal's theorem, `(2p − 1)`-connected (`SphereLoopMap.lean`, from
   `underlying_suspension_core`); on the fixed points the case `b = 0` of the theorem itself is used, which was known: the trivial suspension is the suspension of
   `S^{p−q}` there, and the sign suspension does not change the fixed points while the fixed-point map of `S^{p+1,q+1}` is bijective below `p`.

TauCeti's boundary map of a fibration is natural (`fibrationBoundary_map`), contrary to what the note below says; it was not needed.

**The cells of weight 3, as built (2026-12-18).** For a target with trivial action, `π^{C₂}_{a,b}(S^{p,0})` is the cohomotopy of `S^{a-b} ∧ S^{bσ}/C₂`, a
suspension of `RP^{b-1}`. The formalization does not form the quotient. It uses three facts:

1. `Map_*(S^σ, Y)^{C₂}` is the homotopy fibre of `Y^{C₂} → Y` for any `C₂`-space `Y`: a based `C₂`-map on `S^σ` is a path from the base point to a fixed
   point. The fibration of `EquivariantFibration.lean` for `b = 0` is this path fibration, and its boundary map is the inclusion of the fixed points,
   read as a cube of loops with one coordinate reversed (`signBoundary_zero_mk`, by an explicit boundary lift `(s, t, u) ↦ α(s·u, t)`).
2. `Map_*(S^{3σ}, X)^{C₂} = Map_*(S^σ, Ω^σ Ω^σ X)^{C₂}` (the adjunction of `EquivariantConjMaps.lean`, twice), and the fixed points of `Ω^σ W` are
   `Map_*(S^σ, W)^{C₂}`, whose inclusion into `Ω^σ W` is the underlying map.
3. For `W = Ω^σ X` with trivial action on `X`: the fixed points of `W` are contractible, so `π_*(Map_*(S^σ, W)^{C₂}) = π_*(Ω W)`; the underlying map
   composed with this is `x ↦ x·(τx)⁻¹` (proved before, `underlying_signFiberMap`), and `τ` reverses the loops of `Ω^σ X`, so it is `x ↦ x²`.

So the boundary map is the doubling on `π_*(X)`, and the exact sequence reads
`π_{n+3}(X) →2→ π_{n+3}(X) → π_n(Map_*(S^{3σ}, X)^{C₂}) → π_{n+2}(X) →2→ π_{n+2}(X)`. The two cases without an extension problem are formalized
(`EquivariantLoopFixed.lean`). The same three facts give the row `b` once the action of `τ` on `π_*(Ω^{(b-1)σ} X)` is known (the degree `(-1)^{b-1}` of
`-1` on `S^{(b-1)σ}`; formalized for every `b` on 2026-12-18, `EquivariantSignDegree.lean`, where the hypothesis `hsurj` of
`signFiberMapHom_eq_one_iff_of_tau` takes the place of contractible fixed points), which gives stem 0 in every weight; from stem 1 on the fixed points are no longer contractible and the hypothesis fails.

**T6, as built (2026-12-18): `π₄(SU(3)) = 0`.** For a unit vector `v` of `ℂⁿ` let `R_v(θ) = 1 + (e^{iθ} − 1) v v*`. The map
`β(v, t) = R_v(2πt) R_b(2πt)⁻¹` from `S^{2n−1} × I` to `SU(n)` is `1` on `S^{2n−1} × ∂I ∪ {b} × I`, so it is a map `ΣS^{2n−1} → SU(n)`, and it depends
only on the line of `v`. (1) For `n = 2`, written on the lines (`x ∈ S²`, the projector `P_x = (1 + x·σ)/2`), it is a bijection `ΣS² → SU(2)`: the second
column of `β(x, t)` is `((u−1)(x₁ + i x₀)/2, 1 + (u−1)(1−x₂)/2)` with `u = e^{2πit}`, its lower entry `d` gives `u(1 − d̄) = d − 1`, hence `u` and then `x`;
conversely a matrix of `SU(2)` is determined by its second column `(c, d)`, and for `d ≠ 1` the numbers `u = (d−1)/(1−d̄)`, `x₂ = 1 − |1−d|²/(1−Re d)`,
`x₁ + i x₀ = −c(1−d̄)/(1−Re d)` solve the equations. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism; no degree is
computed. (2) `diag(1, β₂(w, t)) = β₃((0, w), t)`, by `diag(1, R_w) = R_{(0,w)}`. (3) Every element of `π₄(SU(2))` is `β₂ ∘ Σ(h) ∘ Σ(a)` with `h` the
Hopf map and `a ∈ π₃(S³)`: `β₂` is a homeomorphism, the suspension `π₃(S²) → π₄(ΣS²)` is onto (Freudenthal at the edge) and `h` is bijective on `π₃`. Its
image in `SU(3)` is `β₃ ∘ Σ(incl) ∘ Σ(a)`, and `incl ∘ a ∈ π₃(S⁵) = 0`; the suspension homomorphism is natural (TauCeti). (4) `π₄(SU(2)) → π₄(SU(3))` is
onto (the block embedding is 4-connected). The exact sequence of `SU(2) → SU(3) → S⁵` is not used; in its terms, `∂ : π₅(S⁵) → π₄(S³)` hits `η`.

**`π₅(SU(3)) ≅ ℤ` (2026-12-18).** Step (3) holds one degree up: `π₄(S²) → π₅(ΣS²)` is onto because `S²` is an even sphere (T3), `h` is bijective on `π₄`,
and `π₄(S⁵) = 0`; so `π₅(SU(2)) → π₅(SU(3))` is zero, without knowing `π₅(S³)`. The exact sequence of the fibration (TauCeti, read in `SU(2)` through the
homeomorphism of the fibre) then gives `π₅(SU(3)) ≅ ker(∂ : π₅(S⁵) → π₄(SU(2)))`. Every element of `π₄(SU(2))` has order two (`2 E(a) = 0`, proved for
T2), so the kernel contains the squares, and a subgroup of `ℤ` that contains `2ℤ` is `ℤ`. Which of `ℤ` and `2ℤ` it is, is not needed (it is `2ℤ`, by
`π₄(SU(3)) = 0`). The argument stops at degree 5: `π₅(S⁵) ≠ 0`.

**T5, the plan before (2026-12-18, read; superseded by the above).** `c2Stab` suspends `k` times trivially and `l` times by the sign and maps to the colimit
over the `ρ`-suspensions. So the statement needs both suspensions bijective in the range, and the range closed under them.

- *The part `a ≤ p − 1` is proved* (`c2Stab_bijective_of_lt`, `EquivariantStableRange.lean`): for `a < p` and `a − b ≤ 2(p − q) − 2` the fixed-point map is bijective
  (`c2FixedPoints_bijective`), the fixed points of a trivial suspension are the suspension of the fixed points and those of a sign suspension are the fixed points, and the
  classical Freudenthal theorem does the rest; so both suspensions are bijective there, and with step 4 the stabilization. It is a lemma, not a statement of the atlas: the
  statement asks for `a ≤ 2p − 2`.
- *The part `p ≤ a ≤ 2p − 2`* needs the cells of `S^{bσ}`, by induction on `b` along the fibration `M_{b+1}(X) → M_b(X)` with fibre `Ω^{b+1}X` (`EquivariantFibration.lean`):
  1. both suspensions as maps of these fibrations (they commute with the restriction to the equator; on the fibres they are the classical suspension up to the
     coordinate permutations of `EquivariantUnderlying.lean`), and with that the commuting ladder of the two exact sequences, boundary maps included (M to L:
     TauCeti's sequence is not stated as natural);
  2. the start `b = 0` of the sign suspension: `X^{C₂} → M_1(Σ^σ X)` is a section of the restriction `M_1(Σ^σ X) → (Σ^σ X)^{C₂} = X^{C₂}`, whose fibre is `ΩS^{p+1}`; so it is
     bijective on `π_n` for `n ≤ p − 1`, which is where the third condition `a − b ≤ p − 2` comes from (M);
  3. the five lemma on the ladder for `n ≥ 1` (TauCeti's `TopCat.isNConnected_of_commSq` since the pin `main-2026-12-17`; `SerreFiveLemma.lean` is its corollary), and by hand at `n = 0`, where `[S^{bσ}, X]^{C₂}` is a pointed set and exactness at the
     fibre is an orbit statement (M);
  4. from the two suspensions to `c2Stab` and the colimit: **built** (`EquivariantStableRange.lean`). The range is closed under both suspensions, and one `ρ`-suspension
     leads from the edge into it; so `c2_freudenthal_iso` and `c2_freudenthal_edge` follow from "both suspensions are bijective in the range, and onto up to its edge"
     (`c2_freudenthal_iso_of_suspensions`, `c2_freudenthal_edge_of_suspensions`, with these as hypotheses).

  Steps 1 to 3 together are L, more than a thousand lines; not started.

## Not reachable, and why

- `j_stable_injective`, `j_stable_surjective` are Adams' theorem on the image of `J` (degrees 0 and 1 mod 8, and the stems 3, 7, 11 of order 24, 240, 504). No choice of sign
  makes them small; without the `e`-invariant only `i = 1` is within reach (after T2). The compatibility of `jHom` with the block embeddings is a separate
  comparison and needs the orientation of `lean-refactoring.md` §7.2.
- Bott periodicity (`su_stable_z`, `so_stable_*`, `sp_stable_*`): not in mathlib or TauCeti.
- The values with `K^MW`: Morel's connectivity and Hurewicz theorems.

## Decisions for Konrad

### Open with the plan from here

Points 1 and 2 are decided (Konrad, 2026-12-18): wave 0 was started and is done; wave 1 runs with five sessions side by side, each in its own
worktree and on its own branch (G, U, C, K, L; E and M from wave 2), after `v0.7.0`. Open:

3. **The page "Proof" on the public site**: a new page type, linked from every proved item (package G4). The pilot exists: the page of the first
   stem (`uv run python scripts/argument_page.py serre_stem_1`). Its outline at the top can be followed as a proof; below it the statements show the
   encoding (`Nonempty (Additive (SpherePi 3 4) ≃+ ZMod 2)`), 31 steps are plumbing of a CW tower, and the steps stand in the order of the files, so
   the argument proper begins at step 99 of 129. Only 43 of the 130 proved statements have a sentence on every step today. Recommended: not on the
   site yet; first U2 (the debt on the proof paths, area by area) and the changes of code the pilot asks for (notation for "is isomorphic to" on the
   homotopy groups of spheres, `theorem` against `lemma`, the general lemmas to `ForMathlib/`), then G4 for the statements whose page has a sentence
   on every step.
4. **Our own exporter, not LeanArchitect** (taken by A4, reversible). LeanArchitect keeps its text in an attribute and never reads the docstring, makes
   the library import it, and must have a tag for every Lean version TauCeti moves to; Verso Blueprint reads docstrings and can live in a package
   of its own, but has no licence file and calls its formats unstable (the Lean FRO hardens it until February 2027). Ours is one file on Lean's own
   API. Recommended: keep ours; look at Verso Blueprint again when it has a licence and a release for our Lean version.
5. **Decision 12, the two redesigns** (`lean-refactoring.md` §7.3, §7.5): they are M6 and M5 of the plan. Recommended: both last; M5 when Morel's files
   are prepared for upstream, M6 only if a statement where 2 is not invertible needs it.
6. **Representation spheres for any finite group** (E3): a refactoring of the equivariant area with no new statement. Recommended: the rule for new files
   now, E3 in wave 3.
7. **The route to the second stem.** The comparison of C1 is there (2026-12-18, `wave-2-lane-c.md` in the notes folder of the sessions; the row C1 above
   has its summary). Every route ends in one missing statement, `π₅(S³) ≠ 0`. (a) Serre's method as the first unstable step of the homology
   suspension, on TauCeti's Wang maps of cells, covers and Hurewicz theorem: 2,500 to 4,000 lines, and it gives `π_{c+2}` of a `c`-connected space
   from homology and the first odd torsion. (b) The EHP sequence from James' theorem: 3,500 to 5,500 lines, the tool of the unstable tables, but
   beyond the first range it needs the 2-localization of spaces that no library has; the referee of the route found that already the step to
   `π₅(S³)` lies outside the range, so (b) costs more than this. (c) Steenrod squares with one Adem relation: 5,000 to 7,000
   lines, the tool of the stable tables. Lane C recommends (a) and works on it; what it built so far (the reduction of the stem to `π₅(S³)`, cup
   squares on Pontryagin products) holds on every route. Yours: which general tool the track should own next. Recommended: (a) now; (c) when the
   Adams spectral sequence gets its topological side. Two questions of the referee go with it: the kernel of the suspension for one cell first
   (the cheaper way to the stem) or at once for any number of cells and every `c` (the general tool; taken by the plan's rule on generality); and
   the cover of `S³` as TauCeti's `nConnectedCover` or directly as a pullback of the path fibration of `K(ℤ, 3)`.

### From wave 1 (2026-12-18): taken in the form that can be undone

Each lane took the reversible option and said how to undo it; the hand-over notes of the lanes have the detail. None of these changes a value or a
`verification.level` of the atlas.

| # | What was taken | By | To undo, or what is yours |
|---|---|---|---|
| 8 | A quotient `A/n` of a symbol inside a value completed at `p` is read as it stands (`K^M_2/8` in a 2-complete value is `ModN (K^M_2(k)) 8`), because the group is the same before and after completion. Two of the nine new statements rest on it | A3 | remove `_killed` in `scripts/atlas/lean_terms.py` and regenerate; the two items lose their statements |
| 9 | Those two completed items carry `IsLowDimensional k` (all primes), as the data record it (`requires: [cd_le_2]`); the paper needs the bound at one prime only. The statements are weaker than the theorem, not wrong | A3 | a requirement `cd_2_le_2` would be a change of the data |
| 10 | **The one bound** (`ormsby_padic_hz_quotient`, `ℤ/2^{ν₂(q^{m+1}−1)}`) is not stated: it needs a Lean definition of `q`, the order of the residue field of a `p`-adic field, which is a definition that rests on a theorem (the ring of integers is local). Then powers and `q` in the expression language, and the bound rewritten in the data | A3 | yours: the definition of `q` (or lane M's proposal for it), and the data edit of notation |
| 11 | CI checks a pull request with `LANE=1` (the tests do not ask a pull request for the graph and the counts in prose). The workflow could not be run before a push, so this is untested | A3 | three `env` lines in `.github/workflows/ci.yml` |
| 12 | After an automated data commit to `main` the counts of statements in the two research notes go stale until `status_numbers.py` runs, as the block of `STATUS.md` already did | A3 | if it is a nuisance once the leads bot is live: let the bot's program write the counts |
| 13 | `theorem` and `lemma` decide what the page of an argument shows: a `theorem` is a step, a `lemma` or `instance` is folded. mathlib treats the two words as the same | A4 | one constant in `scripts/argument_page.py` and a paragraph of `lean/STYLE.md` |
| 14 | LaTeX in new docstrings (plan §3; mathlib does it); the older docstrings in Unicode are left and both are rendered. A second paragraph "Proof: …" in the docstring of a theorem that combines steps: prose that only a reader checks, but the page prints below it what the proof term uses | A4 | converting the old docstrings is taste and about a day |
| 15 | When does the debt report become a test? Proposed, not done: `Classical` first, after the 14 lemmas of `HopfBundle.lean` have their sentences | A4 | yours, or with U2 |
| 16 | `SerreFiveLemma.lean` stays as a corollary of 46 lines of TauCeti's theorem under its old name; no Lean file uses it | A5 | delete the file, its import and its line in `lean/README.md` |
| 17 | The boundary map of a fibre sequence is defined for every identification of the cube coordinates (`boundaryOf c`); TauCeti lifts coordinate 0, the suspension needs the last one. That the two differ by the sign `(−1)ⁿ` is **not proved**; no atlas statement depends on it. It will matter for a statement that names the image of a generator under the boundary (L1) | A5 | a lemma for TauCeti first: a permutation of cube coordinates acts on `π_n` by its sign |
| 18 | The interface is called `TauCeti.IsFiberSequence`, a `Prop`-valued structure in TauCeti's namespace | A5 | one rename, before anything is offered |
| 19 | **The unstable realization maps changed by a sign**: `complex_unstable` and `real_unstable` on `π_{a,b}` are `(−1)^{i(i+1)/2}` times the maps before, `i = a − b`. This is decision 11 carried out. The sign is a computation by hand, not in Lean, and the docstrings say so. The atlas records for these maps only injective, surjective, bijective, so no value changes; the cited sources give the functor on homotopy categories, and no coordinate convention was looked for at a locator | A6 | the convention sits in one definition (`Realization.piGrpToFix`) |
| 20 | The evaluation maps of the classical groups are the **first** column `A ↦ A e₀`, not the last: the fibre of the first column is the block `diag(1, B)` that the atlas stabilizes along. The atlas says only "`A ↦ Ae` for a unit vector `e`", so no datum changes | L0 | two definitions (`unitaryEvalMap`, `realCoords`) |
| 21 | `StarNormSqClass K` (`ā a = ‖a‖²`) is a new class, with instances for every `RCLike` field and for `ℍ`; name and shape are the lane's. The reader of the review found no such class in mathlib (`CStarRing` gives only the norm) | L0 | replace by an explicit hypothesis; to decide before anything is offered upstream |

### From wave 2 (2026-12-18): taken in the form that can be undone, and what is yours

As for wave 1: each lane took the reversible option; the detail is in `wave-2-lane-*.md` and `wave-2-review-lane-*.md` in the notes folder of the
sessions. None of these changes a value or a `verification.level` of the atlas. Points 23 and 26 are definitions to settle before anything is
built on them, point 31 is a choice of scope, and points 24, 25 and 27 are decisions about data or about a
definition that would hide a theorem, and wait for you.

| # | What was taken, or what is asked | By | To undo, or what is yours |
|---|---|---|---|
| 22 | **"Complete at `ℓ` and `η`"** is defined as: receives at most one map from every object on which `ℓ` acts invertibly and from every object on which `η` acts invertibly (`SH.isCompleteAtPrimeEta_iff`: the same as `ℓ`-complete and `η`-complete). That this is the localization at `𝟙/(ℓ, η)` of the literature is a remark, not formalized (no smash product, no cofibre on our `SH(S)`). "`η` acts invertibly" is a statement about the homotopy sheaves, as "`ℓ` acts invertibly" was, and rests on the unstable `η` of `EtaMotivic.lean`, whose identification with the Hopf map is not formalized either | K1 | accept as the definition, or wait with the item at `(2, η)` until `SH(S)` is triangulated in Lean |
| 23 | **The general notion is the orthogonal, and a completion only in a stable setting** (review): `ObjectProperty.complete P` says "at most one map from every `P`-object". In abelian groups `ℤ` has this property for `ℓ` and is not `ℓ`-complete; unstably the same fails. So K2 (completion at `p` on the classical and `C₂` side) cannot take `complete` as it is: it would use `IsReflection` with the local objects of the homology equivalences. And `IsReflection` states by other words what mathlib has as a corepresentability (`OrthogonalReflection.corepresentableBy`). The notion exists at all because our `SH(S)` has no zero morphisms in Lean | K1 | yours: keep the new name aimed at mathlib, or give `SH(S)` zero morphisms and use mathlib's `rightOrthogonal`; the name `complete` for an orthogonal. The docstrings are corrected either way |
| 24 | **`𝐤𝐪` where 2 is not invertible is not stated** (`rondigs_spec_z_first_stem`, `rondigs_char2_first_stem`): the source takes `KQ` from Calmès–Harpaz–Nardin (homotopy symmetric forms); ours is Schlichting's, on classical symmetric forms. That the two agree over `ℤ` or in characteristic 2 is a theorem nobody here has read, so a definition `PiKQ` there would hide it | M1 | (a) leave unstated (taken); (b) a package "homotopy symmetric forms and their Grothendieck–Witt space", L, after which `KQ` is the spectrum of the literature over every base; (c) state both with our `KQ` and a warning: not recommended, the statements would not be the cited theorems |
| 25 | **The two map rules that reach `π_{b,b}`** have no statement, because one function down to degree 0 needs the simplicial suspension on sheaves of sets (M4b, L). A change of the data states them today: `abh_p1_freudenthal_iso` with `a − b ≥ 2` added to its range (the cells cut off are `0 → 0` by connectivity, by hand); `abh_quadrics_complex_realization_onto` with `a ≥ b + 1` and a realization on the sheaves of groups (ten lines in lane K's folder, tested), which drops only `π_{1,1}(𝔾ₘ)(ℂ) → π₁(S¹)`. Tested on a copy of the data; nothing in `data/` changed. **Since M4b (2026-12-20)** the generator can state `abh_p1_freudenthal_iso` on its whole range, down to `π_{b,b}`, with the stabilization on sets, as the data has it: no change of the data, the route this plan had for G1; the integrator gave it to lane G. **M4c done 2026-12-20** (`ComplexRealizationSet.lean`): `abh_quadrics_complex_realization_onto` is stated too, and decision 25 is moot: no data is cut | M4 | yours (data): cut both as described (recommended by the lane), or wait for M4b and M4c |
| 26 | **The statement of `π₁(ℙ¹)` is an existence statement**: "there is a free strongly `𝔸¹`-invariant sheaf of groups on `𝔾ₘ` whose sheaf of groups is `π_{1,0}(S^{2,1})`". Existence of a free one is not assumed anywhere (it is Morel's theorem that `π₁^{𝔸¹}` is strongly `𝔸¹`-invariant); two free ones are isomorphic (proved). `H¹_Nis` in Morel's definition is taken as Čech cocycles on covering sieves up to refinement; for a sheaf of groups this is the `H¹` of torsors by a classical theorem that is not formalized. The review found that TauCeti has torsors under a sheaf of groups and their classes (`NonabelianH1`, with pullback along a morphism and functoriality in the sheaf), so torsor classes are available as the definition without a new package. The isomorphism in the statement is abstract: Morel's map `θ : 𝔾ₘ → π₁(Σ𝔾ₘ)` is not named, and the central extension by `K^MW_2` of the same item is in no Lean statement | M1 | yours, before anything is proved on it: Čech cocycles (taken) or TauCeti's torsor classes in the definition; the abstract form or "`θ` is universal" (needs `θ` in Lean). One function of the generator (`_free_a1`) for "for every free one" |
| 27 | **Locators of `pi_1_0_of_s_2_1`**: the item cites Theorem 6.29(2), (6.4) and Remark 6.31 of Morel's manuscript (the central extension); the sentence the Lean statement formalizes is Lemma 6.23 with the paragraph after it and Definition 7 of the introduction, read by the lane in the text layer | M1 | yours (data): add these locators to the item; the verification level does not change |
| 28 | The degree of the characteristic map is stated with two generators, one at each base point, not as an integer: the sign between the two base points is not proved. The two proofs do not need it (for even `m` the image is the squares for either sign, for odd `m` the degree is 0). Decision 17 (the sign of the boundary map) is untouched by L1 for the same reason: the statements are about `boundaryOf (Equiv.refl _)` | L1 | one lemma in homology, stated in the lane's note |
| 29 | E2 proves the row in the model `Map_*(S^σ, Ω^σ Ω^{cσ} X)^{C₂}`; its fibre sequence is not compared with the one of the restriction to the equator (the three spaces are identified, and the final statements do not depend on it). The splitting of E1 is stated for `S^{4σ}` and `C₂`, where the lift exists; `sphereEval`, the flip lemma and the splitting are for any space with trivial action | E1, E2 | – |
| 30 | K3 did not prove the statement a second time: mathlib and TauCeti hold it in two halves. The three copies in other lanes' folders are replaced since the second merge of wave 2 | K3 | done; nothing for you |
| 31 | **The characteristic map over `ℂ` and `ℍ` is empty** (review, by hand): L1 states the boundary of the cone loop over a division algebra `K`, but for `dim K ≥ 2` the cone loop lies in a proper subsphere of `S(K^{n+1})` and `x ↦ r_x r_w` is null-homotopic in `U(n)`, so both sides are trivial. The two atlas proofs are over `ℝ` and stand | L1 | yours: keep the statements over `K` with a sentence that they say nothing off `ℝ` (the docstrings get it either way), or restrict them to `ℝ` and plan the complex and quaternionic characteristic maps as a package of their own |
| 32 | **"Completed at `p`" on an unstable sheaf of abelian groups** (M2, found before the stop, not built): the draft states such an item as `F ⊗ ℤ_p ≅ V ⊗ ℤ_p`, and only when the value `V` is a finite `p`-group. `F ⊗ ℤ_p` is the completion only for finitely generated `F`, and the sheaves are not; for these items the statement still says the right thing (the `p`-primary part, because `ℤ_(p) → ℤ_p` is faithfully flat). Lane K's `complete` is not used: it is a completion only in a stable setting | M2 | decided 2026-12-19, see below |
| 33 | **K2 needs a category of `C₂`-spectra first**: the 14 map rules after completion compare completed spectra (Heller–Ormsby, Stahn, Gheorghe–Isaksen), and there is no category of `C₂`-spectra in the library, only colimits of groups. The rule `g2_in_spin7` is about groups localized at 2 and needs none | K2 | yours: build `C₂`-spectra on the `ρ`-suspension first (K4, recommended), or state the rules on groups with `⊗ ℤ_p` (needs Bousfield–Kan for finitely generated groups as a theorem) |
| 34 | **The category of `C₂`-spaces under K4** (lane K's design note, `wave-2-lane-k.md`): one layer of spectra over `SequentialSpectrum T`, with `SH(S)` and `SH(C₂)` as its two instances; for `C₂`-spaces (a) topological spaces with an action (reuses lane E's files), (b) presheaves of pointed simplicial sets on the orbit category (mirrors the motivic side), (c) groups only | K4 | decided 2026-12-19, see below |
| 35 | **The generator splits a rule's range by itself** (M2): `afh_rational_vanishing_above_weight` is stated for `a ≥ b + 2` and left without a statement for `a ≤ b + 1`, under two keys, as cells of a table are | M2 | decided 2026-12-19, see below |
| 36 | **"Rationally 0" on a sheaf of groups and on a sheaf of pointed sets** (the cells `a = b + 1` and `a = b` of `afh_rational_vanishing_above_weight`): for groups lane M proposes "every section is locally of finite order", which needs no localization and agrees with `F ⊗ ℚ = 0` for abelian sheaves and with `G_ℚ = 1` for nilpotent ones; for pointed sets there is no reading, and "the cell is a point" would say more than the data. Both cells stay without a statement meanwhile (`wave-2-lane-m.md`, "Wave 3, second package", item 3) | M2 | decided 2026-12-19, see below |
| 37 | **One frame of presheaves for the motivic and the `C₂` spaces?** (lane K, `wave-2-lane-k.md`, "What is left, and the route question"): `SH(C₂)` needs loops along `S^σ`, a cotensor theorem, lifts and naturality, about lane M's `MotivicLoops` … `MotivicNaturality` without `𝔾ₘ` and Nisnevich, 800 to 1,500 lines. (a) copies for `C₂` in `Theory/Stable`; (b) lane M's presheaf machinery for any small category with a chosen set of generators, the motivic and the `C₂` spaces as instances (the loop objects stay separate) | K4 | taken by the integrator on 2026-12-19 as (b), in the spirit of decision 34 ("one definition, two instances"); lane K carries it out, lane G stays off the frame's files meanwhile. Konrad can overturn it. **Done 2026-12-19** (`Theory/Presheaf/SPshFrame.lean`, `SPshCotensor.lean`; no statement changed) |
| 38 | **K2's ten realization rules after completion** (lane K, `wave-2-lane-k.md`, "K2, first step"): `dugger_isaksen_iso/inj` at 2, `bgi_iso/inj` at `(2, η)`, `heller_ormsby_p_complete_iso/inj_{3,5,7}` compare completed stems along Betti realization. Both completions exist as notions (`MotivicCompletion.lean`, `C2Completion.lean`), but there is no map between them. (a) A Betti realization functor `SH(ℝ) ⥤ SH(C₂)` (left Kan extension of the points functor, `ℙ¹` to `S^ρ`, preserving `π_{*,*}`-isomorphisms), several sessions (L to XL); the universal property then gives the map. (b) The rules on groups, with π of the completion defined as π ⊗ ℤ_p (Bousfield–Kan as a definition); over `ℝ` the 2-completion is the `(2, η)`-completion, and Gheorghe–Isaksen warn the completed groups are not the completions of the integral groups, so (b) may not say what the sources say near weight 0. (c) Neither for now: the ten rules stay without a statement, (a) as a later work package. Lane K and the integrator recommend (c). Of K2's other rules: four need `τ` and a product on `SH(ℂ)` (no monoidal structure yet); `gheorghe_isaksen_eta_local` is statable now (lane G's generator); `g2_spin7_injective_at_2` waits on L5 | decided 2026-12-20, see below |

Left for wave 2 by the reviews, each in the lane's note: the users of exact sequences in `Theory/Groups` (`BottMap.lean`, `RealificationSix.lean`, on TauCeti's
`Fin (1 + n)`; L1) and in `Theory/Equivariant` (E2) move to `IsFiberSequence`; `SpherePi.castHom` and the three other transports of degrees become
`HomotopyGroup.castEquiv`; `GenLoop.reverse` for any index type; the hypotheses `Subsingleton` of the interface as instance arguments and `@[expose]` in the
files prepared for TauCeti; one definition for the three evaluation maps `evalSO`, `evalSU`, `evalSp`; the debt report of `Groups`, to be made again.

### Decided on 2026-12-18 (all as recommended)

| # | Question | Decision | Where it is carried out |
|---|---|---|---|
| 1 | Which cohomological dimension is `cd k ≤ 2`? | `TauCeti.cohomologicalDimension (Field.absoluteGaloisGroup k) ≤ 2` | A3 |
| 2 | Raise the pin of TauCeti to `main-2026-12-17`? | yes, in a commit of its own, before the parallel work | A1 |
| 3 | The five open values without a statement | counted as open, not as missing | A3 |
| 4 | The completed motivic sphere by its universal property | keep; existence later, as a package | K5 |
| 5 | Items with the characteristic inverted, stated on the groups | keep | |
| 6 | The two data edits of notation | keep | |
| 7 | `ringChar k ≠ 2` on the base `F_q` | keep | |
| 8 | `G₂ = Aut(𝕆)`, `F₄ = Aut(H₃(𝕆))` | keep | L3 checks `G₂` |
| 9 | `E₆`, `E₇`, `E₈` in Yokota's forms | keep; the numerical test stays out of `check.sh`; the lemma and the Jacobi identity in Lean | L4 |
| 10 | Yokota's misprint | nothing is entered | |
| 11 | One orientation of the realization maps | the stable one, before the parallel packages | A6 |
| 12 | `GW_1` and the redesign with discrete valuation rings | open until the detailed plan; now point 5 above | M5, M6 |

### Decided on 2026-12-19

| # | Question | Decision | Where it is carried out |
|---|---|---|---|
| 34 | The category of `C₂`-spaces under K4 | (b), as lane K recommends: presheaves of pointed simplicial sets on the orbit category, built as the motivic spaces are | K4 |
| 36 | "Rationally 0" on a sheaf of groups | for now "every section is locally of finite order"; the cell of pointed sets stays without a statement. Konrad: later done properly, by a rationalization of sheaves (an open item in `TODO.md`) | M2 |
| 32 | "Completed at `p`" on an unstable sheaf of abelian groups | (a), the narrow rule of the draft: `F ⊗ ℤ_p ≅ V ⊗ ℤ_p` (`ℤ_[p]` in Lean), only for a finite `p`-group `V`, so the `p`-primary parts agree (with `ℤ_(p)` it would say the same, by faithful flatness); a completion of sheaves may later replace it, with this reading as a lemma | M2, G3 |
| 35 | The generator splits a rule's range by itself | (b): the rule is cut in the data, one rule per range (as decision 25 proposed), and the generator's code for it goes | M2 |
| 38 | K2's ten realization rules after completion | (a): a Betti realization functor `SH(ℝ) ⥤ SH(C₂)`, then the map of completed spheres by the universal property; lane K, several sessions, with pauses at each sub-milestone | K2 |

### The background of the decided points, as they were put

- **Raise the pin of TauCeti from `main-2026-12-06` to `main-2026-12-17`?** What it brings and what it costs is under "TauCeti since the pin" above. Recommended: yes, in a
  commit of its own, before any other work starts on the next plan, so that every work package builds on the same versions.

- **Which cohomological dimension is `cd k ≤ 2`?** Seven items over "low-dimensional fields" (Ormsby–Østvær) require `cd_le_2`, which has no Lean rendering; they
  stay without a statement. Options: `TauCeti.cohomologicalDimension (Field.absoluteGaloisGroup k) ≤ 2` (the supremum over all primes, as in `FiniteCdLevelFour`), or
  the 2-cohomological dimension only. Read on 2026-12-18 in the cached text of arXiv:1310.2970v2, Definition 1.1: "A field `k` is called
  `ℓ`-low-dimensional if `cd_ℓ k ≤ 2` and `ℓ ≠ p`. A field `k` is low-dimensional if `cd k ≤ 2`", with Serre's *Galois cohomology* (I §3, II §2) as the
  reference for `cd`, and the remark that `cd_p k ≤ 1` in characteristic `p`, so that low-dimensional means `ℓ`-low-dimensional for all `ℓ ≠ p`.
  TauCeti's `cohomologicalDimension G` is the supremum over the primes `p` of `cd_p G`, defined by the vanishing of `Hⁱ(G, M)` for `i > n` and
  `p`-primary torsion `M`: Serre's definition. Recommended: the first option.
  Blocked: `oo_low_dim_first_stem_vanishing`, `oo_low_dim_second_stem_vanishing`, five entries `motivic_stable_pi_*_low_dim*`, and the two completed
  entries `motivic_stable_pi_1_0_low_dim_2_complete` and `_3_complete`.
- **A section-level item with the characteristic inverted is stated on the groups**, `π(k) ⊗ ℤ[1/e] ≅ V ⊗ ℤ[1/e]`, not on the sections of the localized sheaf
  `(π ⊗ ℤ[1/e])(k)`. Over a field the two agree (a Nisnevich covering of the spectrum of a field splits), which is not proved in Lean. I took the groups, as the
  sources state them and as M1 did for the classical atlases. The other option changes one function of the generator (`tensored`).
- **Two data edits of notation**, no change of content: the bounds of `aww_rational_hopf` and `aww_rational_hopf_real` are written `\KMW_{@{2*q-j}}\otimes\mathbb{Q}`
  (they were `\KMW_{2q-j}…`, which the reader of bounds cannot parse), and the symbols `W_half_pi_s` and `W_tors` got a `lean:` rendering. Say if either should be undone.
- **The base `F_q` now carries `ringChar k ≠ 2` in Lean** (its label says `q` odd; no statement over it existed before M4).

- **The completed motivic sphere is stated by its universal property, without a construction** (`MotivicCompletion.lean`, my choice; the older plan wanted
  `holim 𝟙/ℓⁿ`, which needs cofibres and homotopy limits of our spectra). `E` is `ℓ`-complete if every object `Z` of `SH(k)` with `ℓ` invertible on all
  `π_{s,w}(Z)` has at most one map to `E`; `c : 𝟙 → E` is a completion if `E` is complete and `c` is initial among the maps to complete objects. Two
  completions are isomorphic (proved), so `π_{s,w}(𝟙^∧_ℓ)` is well defined. A statement reads "for every completion `S_k` of the sphere,
  `π_{s,w}(S_k)(k) ≅ V`". What you should know: (1) **existence is not proved**; if no completion existed in our `SH(k)`, the 65 statements would be empty.
  In the literature it exists (Bousfield localization at `𝟙/ℓ`). (2) That this is the completion of the literature rests on two arguments of mine, not in
  Lean: `ℓ` invertible on the homotopy sheaves means `Z/ℓ = 0`, and the class of such `Z` is closed under all suspensions, so "at most one map" is
  `[Z, E]_{*,*} = 0`. (3) A value `ℤ` of a completed item is read as `ℤ_ℓ` (as the data write it, `Z_2`), and `ℤ/n` only for `n` a power of `ℓ`.
  Options: keep; keep and add existence as a hypothesis-free theorem later (L: cofibres, a homotopy limit, the Milnor sequence); or remove the 65
  statements until the sphere is constructed. Recommended: keep.
- **`G₂` and `F₄` are defined as groups of automorphisms** (`ExceptionalGroups.lean`): of the real octonions (as `TODO.md` asked), and of the compact Albert algebra
  `H₃(𝕆)`, the usual definition of `F₄` (my choice). That these are the compact, simply connected groups of that type is classical and not in Lean; no statement
  is proved from the definitions. 116 statements stand on them. Options: keep; or take another model of `F₄` (the isometries of the octonionic projective plane);
  or remove the commit. Recommended: keep.
- **`E₆` is defined in Yokota's form** (`ExceptionalGroups.lean`, my choice; nobody asked for it): the `ℂ`-linear automorphisms of the complex Albert algebra
  `H₃(𝕆) ⊗ ℂ` (`TauCeti.CompactAlbertAlgebra ℂ`) that preserve the determinant and the Hermitian form `⟨X, Y⟩ = T(τX ∘ Y)`. Read in Yokota, *Exceptional Lie
  groups* (arXiv:0902.0431v1, text layer of the PDF): §3.1, Definition, is this definition word for word; §2.13 has `⟨X, Y⟩ = (τX, Y)`, §2.1 the determinant and
  `(X, Y) = tr(X ∘ Y)`; Theorem 3.1.1 says compact, Theorem 3.9.2 simply connected of type `E₆`. None of that is in Lean. Checked in Lean: the Hermitian form is a
  sum of squares of absolute values; the cube roots of unity are in the group and `−1` is not (so it is not the adjoint form). 63 statements stand on it.
  Options: keep, or remove the commit. Recommended: keep.
- **`E₇` is defined in Yokota's form too** (same file, my choice): the `ℂ`-linear automorphisms `α` of Freudenthal's space `𝔓 = 𝔍 ⊕ 𝔍 ⊕ ℂ ⊕ ℂ` with
  `α (P × Q) α⁻¹ = αP × αQ` that preserve the Hermitian form (§4.2, Definition; Theorem 4.9.2: simply connected of type `E₇`). Here the definition contains
  formulas I transcribed: `X × Y` (§2.1), `A ∨ B` (Lemma 3.4.1), `Φ(φ, A, B, ν)` and `P × Q` (§4.1), with `ᵗ(X ∨ W) = W ∨ X`. What checks the transcription: in Lean,
  `P × Q = Q × P`, `1 ∨ 1 = 0`, and his Lemma 4.1.1 (2) on the elements with scalar matrices; outside Lean, a numerical test of Lemma 4.1.1 (2) and (3) and of the
  transpose on random elements of the whole space (`lean/numerics/yokota_check.py`, complex octonions in numpy, relative errors of `1e-15`; numpy is no dependency
  of the project, the script is run with `uv run --with numpy`, and `check.sh` does not run it).
  A wrong coefficient that survives all of that is unlikely, but nothing proves the lemma in general. (**Since 2026-12-19 it is proved in general**, with the
  transpose and the invariance of the skew form, `Theory/Groups/ExceptionalFreudenthal.lean`; the numerical test is now only needed for `E₈`.) 65 statements stand on it. Options: keep; keep and let
  `check.sh` run the numerical test (numpy as a development dependency); or remove the commit. Recommended: keep.
- **`E₈` is defined in Yokota's form** (same file, my choice): the `ℂ`-linear automorphisms of the Lie algebra `𝔢₈^ℂ = 𝔢₇^ℂ ⊕ 𝔓 ⊕ 𝔓 ⊕ ℂ³` (bracket of his
  Theorem 5.1.1) that preserve the Hermitian form of §5.5 (Theorem 5.5.5: simply connected). 77 statements stand on it. Three things to know:
  1. `𝔢₇^ℂ` is the smallest space of endomorphisms of `𝔓` that contains the `P × Q` and is closed under the commutator. Classically that is `𝔢₇^ℂ`
     (his Lemma 4.4.3 and Proposition 4.3.2); in Lean the closure is part of the definition, so that the bracket needs no proof.
  2. The Hermitian form on `𝔢₇^ℂ` is `⅓ tr(τλ Φ₁ τλ Φ₂)`; this uses his Theorem 4.5.2 (`(Φ₁, Φ₂)₇ = −⅓ tr(Φ₁Φ₂)`) and `(τλ)⁻¹ = −τλ`. A wrong constant
     here would give a smaller group. The numerical test pins it: `(·, ·)₈` with this constant is invariant under the bracket.
  3. Lean proves only that the bracket is alternating, `(τλ)² = −1`, and that no scalar but `1` is in the group. The Jacobi identity, the dimension 133,
     that `τλ̃` is an automorphism and that the form is positive and invariant under the compact real form are checked numerically only (same script).
  The other route, a compact real form of mathlib's Serre construction `LieAlgebra.e₈`, hides Serre's theorem (finite dimension is not known in Lean).
  Options: keep; or remove the commit until the Jacobi identity is proved in Lean. Recommended: keep, the statements are marked unproved anyway.
- **A misprint in Yokota** (for the errata, if you want it there): the Definition of `(R₁, R₂)₈` in §5.3 (p. 159 of arXiv v1) ends with `− 4t₁s₂ − s₁t₂`;
  it must be `− 4t₁s₂ − 4s₁t₂`, as his Theorem 5.3.2 (`60 t₁s₂ + 60 s₁t₂`) and the proof of Proposition 5.5.1 (`4 (τs₁)s₂ + 4 (τt₁)t₂`) have it; only then is the
  form invariant (numerical test). The Lean definition uses the corrected form. Yokota is not a reference of the atlas data, so nothing is entered.

- **One orientation of the realization maps** (`lean-refactoring.md` §7.2). Options: leave the two orientations, or take the stable one everywhere. Recommended: the stable one,
  in a commit of its own. Blocked by it: only the comparison of `jHom` with the block embeddings and a sign-free comparison of the stable with the unstable realization.
