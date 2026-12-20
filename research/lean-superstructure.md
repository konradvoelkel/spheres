# The superstructure of the Lean library: a plan

> **Status (2026-12-20): decided in part; S1 built.** Konrad's decisions on §9 and what S1 did and left are in `lean-track-plan.md`
> (§"Revised on 2026-12-20", R4). The rest of this note is the plan as it was proposed.
> It is package S of `lean-track-plan.md` (§"Revised on 2026-12-20", R3): when written, plans only, no
> Lean file moved or changed. It builds on `lean-refactoring.md` (its §3.4, §4.2–4.4, §4.7 and §4.8 are still not built) and on
> `lean-upstream.md`. The decisions it needs are in §9; the order of packages is §8.

**What was read.** The trunk at `f585dc6`, after the quality round Q of lane U:
- the 350 hand-written files of `lean/AtlasOfSpheres/` with about 100,000 lines;
- their import graph, measured by a script;
- the module docstrings of every theory file;
- the files of the families in §4, at the lines named there;
- the pinned TauCeti (`main-2026-12-17`) and mathlib (`b19a33d`), searched by text for everything §5 and §6 name.

**How sure each point is**, as in `lean-refactoring.md`:
- **measured**: counted by a script;
- **read**: the declarations were compared; nothing was compiled;
- **guess**: a design idea, not tried.

Nothing here was compiled. Sizes as in the track plan:
- S: one or two files;
- M: several files, some hundred lines;
- L: a theory of its own, or a change that touches many files.

## 1. Where it stands

**Folders** (measured). Package A2 (2026-12-18) put the theory files into twelve folders by subject: `Theory/Classical` 17 files, `Equivariant` 40,
`Foundations` 13, `Groups` 26, `KTheory` 29, `MilnorWitt` 23, `Morel` 23, `Motivic` 52, `Presheaf` 6, `Realization` 22, `Stable` 20, `Steenrod` 16. Beside
them are `ForMathlib/` (20 files) and `ForTauCeti/` (33), and `Interface/`, which holds the notions of each atlas. The generated statements live in
twelve folders of their own.

**Namespaces** (measured). Every theory file opens `namespace AtlasOfSpheres`; sub-namespaces exist only for structures (`RepSphere`, `ResidueTheory`,
`SPshFrame`, `MotSpaceFtOn`, …). `ForMathlib/` and `ForTauCeti/` use the namespaces of their target library (`CategoryTheory`, `HomotopyGroup`, `SSet`,
`TauCeti`). The generated files open `namespace AtlasOfSpheres.<Atlas>` and cite theorems by their short names, so they rely on the root namespace.

**`module`** (measured). 54 of 390 files are modules: all of `ForMathlib/` and `ForTauCeti/`, and one theory file (`KTheory/VectorBundleQuasiIso`,
without `public import`). The rest use plain `import`, which `allowNonModules = true` in `lean/lakefile.toml` permits. TauCeti and mathlib are
modules throughout. TauCeti's header is:
1. the copyright;
2. `module`;
3. the `public import` lines, mixed with private `import` lines;
4. the module docstring;
5. `public section`, often followed by `noncomputable section`;
6. `@[expose]` on the definitions whose bodies other files unfold (2,355 files of TauCeti have one).

**`Core.lean` is no longer the bottleneck it was** (measured). Since A2 it only imports the six interface files. Each generated folder imports the
interface of its own atlas alone: the `C₂` tables never rebuild because of a motivic change. The bottleneck has moved into `Interface/`.
- An interface file imports, besides the notions, every theory file whose theorems the generated proofs cite. The counts are `Groups` 19 imports,
  `Motivic` 24, `Equivariant` 14, `Classical` 8.
- So every new proof edits an interface file and rebuilds all statements of its atlas. For the classical atlas that is 18,284 generated lines in
  `ClassicalUnstable/Tables.lean` alone, and `Interface/Equivariant` and `Interface/Groups` import `Interface/Classical`.
- Inside the theory, the files on which most depends are general ones:
  - `ForMathlib/CategoryTheory/Sites/OverForget` (156 files downstream);
  - `Motivic/SmoothNisnevich` (155);
  - `TauCeti.lean` (131);
  - `Motivic/PointedZero` (128), `Motivic/PointedCircle` (127);
  - `ForTauCeti/.../KanComplex/PathHomotopy` (123);
  - the first files of the equivariant theory (`RepresentationSphere` 112, `Equivariant` 110).

**Imports against the order of the subjects** (measured; 31 import lines). The subjects have a natural order:

`Foundations` → `Classical`, `Groups` → `Equivariant` → `Presheaf` → `Motivic` → `Stable` → `Realization`

with `MilnorWitt` and `Morel` beside `Motivic`. Imports that go the other way:

| From | Imports | Why |
|---|---|---|
| `Foundations/FibreLifting` | `Classical/Freudenthal` | for `isZero_homology_of_subsingleton` (`Freudenthal.lean:51`), a statement about any space; `isNConnected_succ` beside it (`:77`) is about any map to a simply connected space |
| `Classical/FirstStem` | `Equivariant/EquivariantSignRow` | for `flipFirst`, the reflection of `ℝⁿ⁺¹` in coordinates |
| `Classical/HopfSplitting` | `Groups/ClassicalGroupsValues` | for the values of the classical groups (to check which) |
| `Equivariant/{EqLoopsEval, EquivariantDescent, EquivariantMapping, StableEval}` | six `Realization/` files | loops on cubes, the double mapping cylinder, singular paths, the suspension of spheres: general topology and simplicial sets that sit in `Realization/` |
| `Groups/JStableHom` | `Realization/StableRealization` | (to check which lemma) |
| `Presheaf/SPshPointed`, `SPshHomotopy` | `Motivic/PointedPaths`, `PointedZero` | the simplicial layer of the frame sits in `Motivic/` |
| `Motivic/GmPoints`, `HomotopyFibrePi`, `MotivicGmValues` | `Realization/`, `KTheory/`, `MilnorWitt/` | points of `𝔾ₘ`, the homotopy fibre of simplicial categories, the comparison with `KM` |
| `KTheory/HermitianKSpectrum`, `Stable/BettiPoints` | `Realization/CircleSmash`, `PointsRealization` | the same simplicial layer |
| `MilnorWitt/{MilnorWittB4, MilnorWittExactSequence, MilnorWittFiltration, SmKTheory}` and twelve imports back from `Morel/` | `Morel/` | the instances of Morel's axioms for `K^{MW}` and `K^M` sit on the side of the ring |

Behind most of these lines lies a layer of the library that has no folder: **simplicial homotopy theory** (pointed simplicial sets, their circle and
spheres in every universe, the path fibration and loops of a Kan complex, discrete simplicial sets, mapping objects) and **the singular functor**
(singular loops, paths, smash, and smashing with the circle as TauCeti's suspension). It is spread over `Motivic/` (nine files) and `Realization/`
(six files).

## 2. Folders and namespaces by subject

### 2.1 The folders (proposed)

| Folder | What moves in | From |
|---|---|---|
| `Theory/Simplicial/` (new) | `PointedZero`, `PointedCircle`, `PointedPaths`, `PointedLoops`, `PointedLoopsZero`, the general half of `PointedLoopsExchange`, `DiscreteSSet`, `MappingObject`, `MappingPath`; from `Realization/`: `SingularLoops`, `SingularPath`, `SingularPointed`, `SingularSmash`, `SmashSuspension`, `CircleSmash` | `Motivic/`, `Realization/` |
| `Theory/Presheaf/` | the cylinder and mapping cylinder of simplicial presheaves (`cyl`, `mapCyl` and their lemmas, `MotivicFibrant.lean:108–150`, `MotivicFibrantCriterion.lean:146–200`), `MotivicCotensor` (an instance of the frame), the exchange of loops of the frame | `Motivic/` |
| `Theory/Foundations/` | `isZero_homology_of_subsingleton`, `isNConnected_succ` and what they use (`Freudenthal.lean:51–120`) | `Classical/` |
| `Theory/Realization/` | `StableEval`, `EqLoopsEval`, `EquivariantDescent` and the realization part of `EquivariantMapping`, if they serve the `C₂` realization (to check by the session that moves); `BettiPoints`, `BettiRealization` | `Equivariant/`, `Stable/` |
| `Theory/Stable/` | unchanged, with two subfolders: `Stable/Motivic/` (spectra, `η`, covers, completion) and `Stable/C2/` (the seven `C2*` files). `BousfieldKan` goes to `Simplicial/`: nothing in it is stable, and `Interface/Classical` imports it | `Stable/` |
| `Theory/Morel/` | the four `MilnorWitt/` files that import `Morel/` (instances of Morel's axioms), or the axiom files they import move down to `MilnorWitt/`. Which way is the session's decision after reading both; the rule is that the two folders import in one direction only | `MilnorWitt/` |
| `Theory/Groups/` | optional subfolders `Groups/Exceptional/` (seven files), `Groups/J/` (five) | `Groups/` |
| `ForMathlib/` | `flipFirst` and its two lemmas (`EquivariantSignRow.lean`), so that the first stem no longer imports equivariant files | `Equivariant/` |

**Size: M, one session alone, like A2** (guess: about 40 moved files and 31 import lines). Every lane's folders are touched, so it runs when no
lane is open. No declaration changes name or statement. The generated files import only `Interface/`, which changes only in its import lines, so the
generated statements are not touched. Two scripts read paths:
- `scripts/lean_debt.py` sorts by the folder under `Theory/`, so a new folder is a new area;
- `tests/test_lean_readme.py` checks that every hand-written file has its row in `lean/README.md`, so the rows move with the files.

### 2.2 Namespaces (a decision, §9.1)

mathlib and TauCeti would take a file only in the namespace of its subject (`lean-refactoring.md` §6). For the theory files there are three options:

1. **Keep `AtlasOfSpheres` as the root** for the theory, and give the library's namespaces only to what moves to `ForMathlib/` or `ForTauCeti/`, as
   until now. Nothing breaks, and the generated proofs keep citing short names.
2. **Sub-namespaces by subject inside the root**: `AtlasOfSpheres.Equivariant`, `AtlasOfSpheres.Motivic`, and so on.
   - The generator would add `open AtlasOfSpheres.<Subject>` to each generated file (lane G); otherwise every cited name would need an alias.
   - Large: about 6,000 declarations move, and every downstream file needs an `open`.
3. **Library namespaces for general declarations, as they become general.** A theorem about any Kan complex is `SSet.KanComplex.…`, a theorem about
   any `HomotopyData` is `SequentialSpectrum.HomotopyData.…`, and atlas-shaped statements stay in `AtlasOfSpheres`.

**Recommended: (3), applied package by package**, as part of the general forms of §4. Each general form is born in its library namespace and in
`ForMathlib/` or `ForTauCeti/`, and the old names stay as deprecated aliases while proofs outside the package still use them. Option (2) costs the most
and gives a reviewer upstream nothing, because a file goes upstream in the library's namespace anyway.

Two names in the root that the style guide already marks as bad stay on the list of renames for the integrator: `AtlasOfSpheres.e0` and the short
`PSph`/`LSph` (`STYLE.md` §2).

### 2.3 `module` and `public import` (a spike first, §8 S0)

**What it would take.** Each theory file gets:
- `module`;
- `public import` for the imports whose names appear in its statements, and private `import` for the rest;
- `public section`;
- `@[expose]` on the definitions that other files unfold by `rfl`, `unfold` or `simp [foo]`.

The memory of this project records the trap: a proof that unfolds a non-exposed definition of TauCeti fails in a module. The same holds between our
own files once they are modules.

**Why it may be worth it.** In a module the bodies of theorems are private. If Lake then rebuilds a downstream file only when the public part of a
module changes, a new proof in a theory file would no longer rebuild the generated tables of its atlas. That would remove most of the cost of §1.

**Not known** (the rebuild rule of Lake under the module system was not read): whether the pinned Lake skips such rebuilds; how many `@[expose]` our
files need (the equivariant files unfold `RepSphere`, `RepSph`, `LSph` by `rfl` on purpose, see E3a); the cost in build time.

**Recommended: the spike S0**:
1. Turn `Theory/Equivariant/` (40 files, one owner) into modules.
2. Measure three things: how many `@[expose]` it needs; whether a changed proof body in `Equivariant.lean` still rebuilds `C2Stable/Tables.lean`;
   the build time before and after.
3. Decide from that whether to convert the rest.

Without the spike, converting the theory is L and may buy nothing.

## 3. The interface bottleneck, and how the generated files could import less

Three options, which do not exclude each other:

| | What | Cost | Who |
|---|---|---|---|
| (a) | `module` on the theory files (§2.3): a proof edited in a theory file stops rebuilding the generated files, if Lake works as hoped | S0, then L | the spike in one lane, then each lane its folders |
| (b) | **Split each interface into notions and citations.** `Interface/<Atlas>.lean` imports only the definitions the statements use (for the `C₂` atlas: `Equivariant`, `EquivariantStable`, `EquivariantFixedPoints`). `Interface/<Atlas>Proofs.lean` imports the theorem files. The generated folder splits into `Statements.lean` (the `Prop`s as definitions, importing the notions) and `Proofs.lean` (one `theorem key : stmt_key` per statement, importing the citations) | M in the generator and its tests; the proof blocks move once, by script | lane G, with the integrator |
| (c) | **Proof files per family**: the generated `Tables.lean` of an atlas split by family, each part importing what its proofs cite. The generator would read the needed imports from a comment in the human-owned proof block | M in the generator; the blocks stay where they are | lane G |

**Recommended: (a) as a spike, then (b) if the spike does not settle it.** (b) is the clean form. A statement of the atlas then does not depend on
how it is proved, and the audit can check that `theorem key` has the type `stmt_key`. The 18,284 lines of classical statements would be elaborated
again only when a notion changes. (c) keeps the present file layout but lets the import lists of the generated files grow by hand.

## 4. The constructions that exist several times

For each family: the instances (read; the file and the line of the main declaration), the general form, where it would live, and the size.

### 4.1 Stabilizations

| Instance | Colimit | "In the stable range the term is the colimit" |
|---|---|---|
| classical stems, `k ≥ 0` (TauCeti `stableStem`) | `ofSequence` along `sphereSuspensionHom`, in `AddCommGrpCat` | `Freudenthal.bijective_stableStemι` (`Freudenthal.lean:321`), through `bijective_ι_ofSequence`; the surjective one by hand |
| classical stems, `k < 0` (`TauCeti.lean:60–120`) | `negStableStemSequence` | `stableStem_subsingleton_of_neg` (`:207`), by hand with `Concrete.colimit_exists_rep` |
| stable classical groups (`ClassicalStableGroups.lean:69–145`) | `stagePiSequence`, in `GrpCat` | through the lemma file |
| `C₂` stems (`EquivariantStable.lean:60–174`) | `c2StableSequence` | through the lemma file in `EquivariantStableRange` (`:171`, `:311`); by hand in `EquivariantRange` (`:176`, `:271`) and in the map to the classical stems (`EquivariantFixedPoints.lean:908`) |
| motivic `ℙ¹`-stems of the sphere (`MotivicStable.lean:81–148`) | `stablePiSequence` in presheaves, then sheafified | none proved (the `motivicStab` statements of `Maps.lean` are not proved); `MotivicSpectrum.lean:163` shows it is the frame's `stablePi` by `rfl` |
| the frame (`SequentialSpectrumHomotopy.lean:130`) | `HomotopyData.stablePi` | `MotSpectrumOn.stablePi.isIso_ι` (`MotivicSpectrum.lean:144`), for the motivic instance only |
| colimits along `η` (`EtaMotivic.lean:409`, `EtaPeriodicComparison.lean:317`) | `ofSequence` | none |

**The general form** (read). Each is `colimit (Functor.ofSequence step ⋙ L)` with a start index from which the steps are isomorphisms (or injective,
or surjective). `ForTauCeti/CategoryTheory/Limits/Constructions/EventuallyConstant.lean` already proves what follows from that. Two things are
missing:
- a structure **"a sequence with a stable range"**: the terms, the steps, the start function, and the proof that the steps are isomorphisms from
  there on. The stable-range theorems would then be fields, not re-derivations.
- **the start index once.** `max(-w, w-s+2)` is written three times: `stablePiStart` (`MotivicStable.lean:116`), `piStart`
  (`C2HomotopyData.lean:297`), and inside `c2StableStart` (`EquivariantStable.lean:93`).

**To do:**
- the structure, beside the lemma file (S);
- the negative stems, `EquivariantRange` and the map of `EquivariantFixedPoints` moved onto it (S each);
- the frame's `stablePi.isIso_ι` stated in `SequentialSpectrumHomotopy.lean` for every `HomotopyData`, so that `SH(C₂)` gets it too (S).

### 4.2 The stable frame and its two instances

The frame (`ForMathlib/CategoryTheory/SequentialSpectrum*.lean`, 853 lines) is used by both `SH(S)` and `SH(C₂)` (decision 37). But a second layer
on top of it is written twice, nearly line for line (read):

| Piece | `SH(S)` | `SH(C₂)` |
|---|---|---|
| `SH`, `toSH`, `IsLocalization`, `SH.stablePi`, `SH.sphere`, `isIso_toSH_map_iff` | `MotivicSpectrum.lean:169–240` | `C2HomotopyData.lean:319–357` |
| the cylinder: strength, `cylinderInterval`, `cylinderInterval_π_map`, `cylinderOf`, `Homotopy`, `ptHomotopy`, `toSH_map_eq` | `MotivicSpectrumHomotopy.lean:91–144` | `C2SpectrumHomotopy.lean:86–129` |
| pointed homotopy of fibrant replacements | `MotivicSpectrumHomotopy.lean:65, 80` | `C2SpectrumHomotopy.lean:60, 72` |
| twisted loops (the homotopy fibre of a restriction along a shift) | `gmShift`, `gmRestrict`, `gmHomotopyFiber`, `loopsP1` (`MotivicLoops.lean:129–180`) | `freeShift`, `toFreeShift`, `sigmaLoops` (`C2Loops.lean:68–92`) |
| the adjoint of the suspension | `gmAdjoint`, `loopsP1Adjoint`, `suspensionLift` (`MotivicSuspension.lean:117–167`) | `sigmaAdjoint`, `rhoAdjoint`, `suspensionLift` (`C2Suspension.lean:176–190`) |
| homotopy groups and the suspension map, natural | `motivicPiPresheaf`, `motivicSuspension`, `motivicSuspension_natural` | `piBigraded`, `piSusp`, `piSusp_natural` (`C2HomotopyData.lean:266–275`) |
| the pointed fibrant replacement | its own (`MotivicSuspension.lean:58–71`, `MotivicNaturality.lean:243`) | the frame's `pointedFibrantReplacementFunctor` (`C2Fibrant.lean:173`) |
| the sphere spectrum | by hand (`MotivicSpectrum.lean:156`) | `SequentialSpectrum.suspension` (`C2Spectrum.lean:147`) |
| completion: `IsLocalAway`, its invariance under isomorphisms, `IsComplete`, `IsCompletion`, the completed sphere and its groups | `MotivicCompletion.lean:119–204` | `C2Completion.lean:78–131` (the same proof, `rw` where the other has `simp`) |
| `η` from a compatible family of unstable maps | `StableEta.lean` (299 lines) | none yet |

**The general form** (read for the first, sixth and ninth rows; guess for the rest): a **stable frame** is
- `HomotopyData` with a left strength of the suspension and an interval;
- from these, once: the localization `SH` with its functor and sphere, the cylinder and `toSH_map_eq`, `stablePi.isIso_ι`, the completion
  (`IsLocalAway` on any preadditive target, the completed sphere as `complete.Reflection sphere`);
- and **a map of homotopy data from a compatible family of unstable maps**: the shifted map of sequences, the map of `stablePi`, its lift to `SH`.
  `StableEta` would be its first instance (`lean-upstream.md` names this as open before `SequentialSpectrumHomotopy` is offered).

On the side of the spaces, the twisted loops and the adjoint of the suspension are one construction of `SPshFrame` along a shift functor
(`SPshFrame.shiftLoops`, guess). The motivic pointed fibrant replacement would become the frame's, which `lean-refactoring.md` §3.5 asked for.

**Size:**
- the `SH` layer, the cylinder and the completion: M, about 400 lines fewer (guess);
- the map of homotopy data and `η` on it: M;
- twisted loops and adjoints: M;
- the pointed fibrant replacement of the motivic side: M, and it touches the motivic suspension and naturality.

Lanes K (`Stable`, `Presheaf`) and U (`ForMathlib`). It must be ordered with lane L's C2C packages, which write new files in `Stable/C2/`.

### 4.3 Cylinders

Read:
- **pointed**: `cylinder`, `PtHomotopy` and `cylinderContraction` (`SPshHomotopy.lean:223–504`, `SPshCylinder.lean`) are general over any site;
- **unpointed, with the mapping cylinder**: `cyl` and `mapCyl` live on `SPsh S` (`MotivicFibrant.lean:108–144`, `MotivicFibrantCriterion.lean:146–198`),
  although nothing in them is motivic;
- **pointed intervals**: three of them, `PtSSet.interval` (`PointedCircle.lean:36`, based at `δ 0`), `pointedInterval` (`EffectiveCover.lean:170`,
  based at `δ 1`) and `cyl₀`;
- **topological**: `CylinderModel`, `EqCylinderModel` (`EquivariantMapping.lean:148, 239`) and `DoubleCyl` (`NisnevichHomotopy.lean:57`, used by
  `EquivariantDescent`).

**To do:**
- the mapping cylinder into the frame (S, with §2.1);
- one pointed interval with its two base points as lemmas (S);
- `DoubleCyl` to `Foundations/` (S).

### 4.4 Block embeddings

Read. The general layer exists: `ForTauCeti/.../UnitaryGroup/FirstColumn.lean` and `SpecialUnitaryGroup/FirstColumn.lean` state the fibre sequence of
the first column for every `StarNormSqClass K`. `suBlock`, `soBlock` and `spBlock` are one-line instances (`ClassicalGroups.lean:136–148`). Left:
- **a second, parallel family**: the fibre sequences of `fromBlocksOne` on `Fin (1 + n)` (`ForTauCeti/Topology/Grassmannian/SphereBundle/FiberSequence.lean:57–151`), which no theory file uses;
- `ClassicalGroupsValues.lean:91–220` with its own sphere of columns and splitting;
- `isNConnected_{su,so,sp}Block` (`:154–162`), three proofs that differ only in a `finrank` rewrite.

**To do:**
- the bridge `fromBlocksOne α 1 m = cornerBlockSucc` after reindexing, the wish of `lean-upstream.md`; then the Grassmannian file becomes an instance or
  goes (S);
- `ClassicalGroupsValues` onto the first column (S–M);
- one connectivity lemma for the three blocks (S);
- the lemmas for fixed `n` (`cornerBlockSucc_mulVec` for `Fin 5` beside the general `cornerBlockSucc_one_mulVec`, `RealificationSix.lean:236`,
  `JSuspensionHomotopy.lean:301`) onto the general ones (S).

Lane L (`Groups`) and lane C (`ForTauCeti`).

### 4.5 Long exact sequences

Measured. `IsFiberSequence` (package A5) is used by 27 files. Four files still use TauCeti's raw exactness API without it (`EquivariantFixedBoundary`,
`Freudenthal`, `CartesianFibres`, `ClassicalGroupsValues`), and seven mix both (`HopfSplitting` has eleven uses of `fibrationBoundary`).

**On the simplicial side there is no bundle.** `ForTauCeti/.../KanComplex/Fibration.lean` wraps TauCeti's connecting map (`δ_natural`, `δEquiv`), and
`PointedLoopsZero`, `PointedPaths`, `PointedLoops`, `SingularLoops` and `SuspensionKernel` use it directly.

**To do:**
- the four raw users and the mixed ones moved onto `IsFiberSequence` (S each; the lanes of their folders);
- **a simplicial fibre sequence**, `SSet.KanComplex.IsFiberSequence`, with the same interface: exactness down to `π₀`, naturality, the consequences of
  trivial groups. Its first users are the five files above; it is what stability (§7) will need (M, lane C or the lane of `Simplicial/`).

### 4.6 Casts along equalities of indices

Measured. There are five helpers for `π_m ≃ π_n` along `m = n`:
- `castEquiv` and `castMulEquiv` (`ForTauCeti/.../HomotopyGroup/Cast.lean`, the general one);
- `SpherePi.castHom` and `castHom₂` (`TauCeti.lean:89–94`);
- `SpherePi.cast` and `sphereCast` (`EquivariantFixedPoints.lean:364–369`, 60 uses in 7 files);
- `spherePiCast` (`RealizationMaps.lean:171`);
- `piCast` by `eqToHom` (`StableEta.lean:80`; 25 uses in `EtaPeriodicComparison`).

**To do:**
- all spheres onto `castMulEquiv`, keeping the old names as aliases (S, lanes U and C);
- a `HomotopyData.piCast` in the frame for the motivic two (S, lane K, with §4.2).

The 101 uses of `congrEquiv` are mostly reindexings by `finSumFinEquiv` or `trivRot`, not casts; they stay.

### 4.7 Sphere models and smash products

Read. There are eleven models of spheres:
1. `Sphere n` (`TauCeti.lean:46`), the unit sphere in `EuclideanSpace ℝ (Fin (n+1))`, with raw unit spheres in the first-column files, `ColSphere` and
   `ImOctonionSphere` beside it;
2. `RepSphere`;
3. `RepSph ρ`;
4. `OnePointSphere ρ`;
5. `LSph V`;
6. `PSph J`;
7. the simplicial circle and spheres, with an unpointed `circleSSet` beside them;
8. the motivic spheres;
9. `C2Space.signSphere`;
10. three sphere spectra;
11. six collapses of a cube onto a sphere beside TauCeti's `cubeToSphere`: `cubeRep`, `repCube`, `hemisphere`, `signCubeSmash`, `idSphereCube`,
    `circleCube`.

The smash maps `PSph.smash`, `RepSphere.smash` and `sphereSmash` are, since E3b and Q, read off from `LSph.smash` or should be. Four suspensions on
loops (`suspensionLoop`, `mooreSuspension`, `suspCube`/`suspLoop`, `suspLine`) sit beside TauCeti's `GenLoop.suspension` for any pointed space.

**The general form** is `lean-refactoring.md` §3.4, half done by E3b:
- `LSph V` (the unit sphere of `V × ℝ`) is the model for every orthogonal representation;
- `Sphere n`, `PSph J` and `RepSphere m n` are instances of it by `rfl` or by one homeomorphism;
- the smash product is `LSph.smash`, with associativity for every group (`RepSphereAssoc` from `LSph.smash_map`, next step 5 of
  `wave-3-lane-u-quality.md`);
- the collapses of the cube become one collapse into `LSph`, with TauCeti's `cubeToSphere` as its instance.

**Size:**
- E3c, the rest of §3.4: L, about 1,500 lines down to 300–400 (the estimate of `lean-refactoring.md`), lane U;
- the four loop suspensions onto TauCeti's: S–M, lanes C and L.

## 5. What the pinned mathlib and TauCeti have that we duplicate

Read in `main-2026-12-17` and `b19a33d`. The nine smaller duplicates found on 2026-12-20 are listed in `lean-upstream.md`, "Library lemmas we
duplicate". All nine are still in the code (measured: each name still occurs once). They are one S package across lanes, each file in its lane.

| Ours | In the pin | Verdict |
|---|---|---|
| `homotopyGroupCommGroupOfHSpace` (`Groups/TopologicalGroupPi.lean`) | `IsAbelianSpace.of_hSpace` and `FundamentalGroup.commute_of_isAbelianSpace` (`Topology/Homotopy/HomotopyGroup/HSpace.lean`), for path-connected spaces | partial overlap: ours needs no path-connectedness, TauCeti's gives the trivial action of `π₁`. Keep ours, prove the path-connected case from TauCeti's, or offer ours as the general one |
| `ForTauCeti/.../MappingPath/FiberSequence.lean` | `MappingPathFiber`, `homotopyFiberProj` with its exact sequence (`Topology/Homotopy/MappingPath/`) | a thin wrapper into `IsFiberSequence`; stays as an instance |
| `Motivic/PointedCircle.lean` | `PointedSSet.circle` in universe 0 only | a generalization; the comparison in universe 0 is not formalized. It goes once mathlib's `SSet.S1` is polymorphic (`lean-upstream.md`) |
| `ForTauCeti/.../KanComplex/{Commutative, GroupOne, PathHomotopy, Fibration}.lean` | `π`, its group, `HomotopySequence.δ`, the criterion for trivial fibrations | complementary: commutativity, the unit, homotopy invariance and naturality of `δ` are not in TauCeti |
| `ForTauCeti/.../SpectralSequence/TwoRowsApart.lean`, `ShiftFiltration.lean` | `TwoRows.lean` (adjacent rows), the second page of Serre over any base | a generalization and a complement |
| `ForTauCeti/.../EventuallyConstant.lean` | mathlib's `IsEventuallyConstantFrom` | built on it; no duplicate |
| `ForMathlib/.../Localization/Completion.lean` | mathlib's `isLocal`, `OrthogonalReflection`, `CorepresentableBy` | the bridge exists (`lean-upstream.md`); `IsReflection` duplicates by statement and stays only as the convenient form |
| `ForTauCeti/.../HomotopyGroup/LoopSpace.lean` | `HomotopyGroup.congrEquiv` | adds functoriality; `congrMulEquiv_finCongr_self` (`JStableHom.lean`) should use it |

**Not in the pin, and needed** (read, by text search): Freudenthal for any space or simplicial set, Blakers–Massey, homotopy excision, EHP. There is
also:
- no comparison `π_n(K) ≅ π_n(|K|)` for a Kan complex `K`, and no proof that `K → Sing|K|` is a weak equivalence;
- no model structure on `SSet` or `TopCat`;
- no triangulated structure on the homotopy category of a stable quasicategory.

What is there and may help §7:
- the James reduced product, with `jamesMap : J Y → Ωᴹ(ΣY)` injective (not shown to be a weak equivalence);
- `HomotopyGroup.suspension` for any pointed space;
- `ContinuousMap.IsNConnected` with its calculus;
- relative CW approximation, Whitehead's theorem for CW spaces;
- the long exact sequence of a Kan fibration;
- `mem_serreFibrations_iff_fibration_toSSet_map`;
- for stable quasicategories, that fibre and cofibre squares agree (`isFiberSquare_iff_isCofiberSquare`, `Quasicategory/Stable/Fiber.lean`).

## 6. Not built from `lean-refactoring.md`, and where it goes now

| § | What | Now |
|---|---|---|
| 3.4 | spheres as one-point compactifications | half done (E3a, E3b, Q); the rest is E3c, §4.7 |
| 4.2 | the grading of `K^{MW}` from its universal property; `GW(F) ≅ K^{MW}_0(F)` as rings | unchanged, M + S, lane G |
| 4.3 | duality without `erw` in `ComplexDuality`, `BottForm`; the duality of a functor category | unchanged, M, lane G |
| 4.4 | symmetric forms as a functor, `FormCategory` with its axioms | unchanged, M–L, lane G; after 4.3 |
| 4.7 | one smooth site (finite type as a dense subsite) | S for the equivalence; L for moving every statement there, which touches the generated statements (lane G). Not before the namespaces and §3 |
| 4.8 | discrete valuation rings as the index of a theory | as decision 5 of `lean-refactoring.md` §7: only when the theories go upstream |

## 7. R2, stability, as a foundation package

**What is needed.** Lane L (`wave-3-lane-l-c2-completion.md`, C2C.5) and the motivic side (K5) need the same thing: fibre sequences of `Ω`-spectra
are cofibre sequences in `SH`. Equivalently, the stable homotopy groups are exact on cofibre sequences. The standard proofs rest on:
- Freudenthal's theorem for `n`-connected pointed Kan complexes, that `X → ΩΣX` is about `2n`-connected; with it the suspension is an equivalence in
  the stable range, levelwise on fixed points;
- and either Blakers–Massey (homotopy excision) for the comparison `A → hofib(X → X/A)`, or, as lane L found, a simplicial homotopy from the cyclic
  permutation of `(S^ρ)^{∧3}` to the identity.

Which of the two a stable layer on `HomotopyData` really needs is the first thing the design note must settle. The package names Freudenthal because
both routes need it.

**What the library has** (read). Freudenthal for spheres by route (b) of `lean-next-steps.md` §5, in three files:
- `SimplyConnectedCW`;
- `FibreHomology`;
- `Freudenthal`, in which `isNConnected_succ` holds for every map into a simply connected space and needs only homology.

For spheres the homology of `ΩSⁿ⁺¹` comes from TauCeti. For an `n`-connected `X`, the same route needs `H̃_q(ΩΣX) ≅ H̃_q(X)` for `q ≤ 2n`. TauCeti has
the pieces for two ways to get it:
- from the Serre spectral sequence of the path fibration (its second page over any base);
- or from the James reduced product, if `jamesMap` is shown to be a weak equivalence (not in TauCeti).

**Three routes** (guess; the design note compares them with sizes):

| Route | Content | Risk |
|---|---|---|
| (a) spaces, then transport | Freudenthal for `n`-connected spaces by `isNConnected_succ` and the homology of `ΩΣX`; then to Kan complexes along `Sing` and realization | the transport needs `π_n(K) ≅ π_n(Sing|K|)` for Kan `K`, which TauCeti does not have. It is the unit of the Quillen equivalence, a theory of its own (L–XL) |
| (b) Kan complexes directly | Freudenthal for `n`-connected Kan complexes by minimal complexes or by cubes, as the cube compression of `Foundations/` does for spaces | no Lean precedent; the cube tools are topological |
| (c) only singular complexes | state the stable layer on Kan complexes of the form `Sing Y` | does not fit: the levels of the spectra are fibrant simplicial presheaves, whose values are not singular |

**Where it would live:**
- the theorem for spaces in `ForTauCeti/Topology/Homotopy/Freudenthal.lean`, in the namespace `ContinuousMap` (beside TauCeti's `IsNConnected`), with
  `Theory/Classical/Freudenthal.lean` as its instance for spheres;
- the simplicial theorem in `ForTauCeti/AlgebraicTopology/SimplicialSet/KanComplex/Freudenthal.lean`, on the simplicial fibre sequence of §4.5;
- stability on the frame in `ForMathlib/CategoryTheory/SequentialSpectrumStable.lean`, where both `SH(S)` and `SH(C₂)` get it at once.

**What it unlocks.** On the motivic and `C₂` side:
- C2C.5, and with C2C.6–7 the completed `C₂` sphere;
- K5, the completed motivic sphere;
- K2's ten realization rules after completion;
- G2, the last 17 items of wave 2.

On the classical side:
- Freudenthal for every `n`-connected space, the general form of the atlas's suspension statements, and the entry to EHP;
- Blakers–Massey, if built: homotopy excision, and `π_n` of wedges in the stable range.

**Size:**
- a design note first (S, one session), which settles the routes above and what stability needs;
- then, by today's guess, Freudenthal for spaces M–L, the simplicial form L, stability on the frame M;
- Blakers–Massey (F8 of `lean-next-steps.md`) L on its own.

This is Konrad's decision to fund (R2 says so). It does not depend on §2–§4, except that the simplicial fibre sequence (§4.5) and the folder
`Simplicial/` (§2.1) should exist first, so that it has a home.

## 8. The order of packages

The rules of the track plan hold: one owner per folder, the integrator merges, generated files and the generator belong to lane G. The order is
chosen so that what moves files runs alone and everything after it runs in lanes with disjoint folders.

**Step 0, alone (one session, no mathematics):**

| # | Package | Size | Needs |
|---|---|---|---|
| S0 | The `module` spike on `Theory/Equivariant/` (§2.3): `@[expose]` counted, rebuild behaviour and build time measured, a recommendation | S–M | – |
| S1 | Folders (§2.1): `Simplicial/`, the moves into `Presheaf/`, `Foundations/`, `Realization/`, `Stable/Motivic`, `Stable/C2`, the direction between `Morel/` and `MilnorWitt/`, `flipFirst`; `lean/README.md` rows, interface import lines | M | all lanes merged |

S0 can run beside the lanes, because it touches only lane U's folder; S1 cannot.

**Step 1, in lanes** (after S1; the lane in brackets owns the files):

| # | Package | Size | Lane |
|---|---|---|---|
| S2 | Sequences with a stable range (§4.1): the structure, the start index once, `stablePi.isIso_ι` for every `HomotopyData`, the three hand-made proofs moved onto it | S–M | U (`ForMathlib`, `ForTauCeti` file of the lemma, `Equivariant`), then K for the motivic part |
| S3 | The stable frame (§4.2): `SH` layer, cylinder, completion and `piCast` once; then maps of homotopy data and `η` on them | M + M | K, with U for `ForMathlib` |
| S4 | Twisted loops, suspension adjoints and the pointed fibrant replacement of the frame (§4.2, §4.3) | M | K (`Presheaf`), G for the motivic files |
| S5 | Block embeddings (§4.4) | S–M | L, C |
| S6 | Fibre sequences (§4.5): the raw users onto `IsFiberSequence`; the simplicial fibre sequence | S + M | C (`Simplicial`, `Foundations`, `ForTauCeti`), each lane its own users |
| S7 | Casts (§4.6) and the nine library duplicates (§5) | S | each lane in its folders |
| S8 | E3c, spheres as one-point compactifications (§4.7) | L | U |
| S9 | Generated files that import less (§3 (b) or (c)), if S0 does not settle it | M | G, with the integrator |
| S10 | The rest of `lean-refactoring.md` (§6 above): 4.2, 4.3, then 4.4 | M + M + M–L | G |

**Collisions.**
- S3 and S4 write in `Stable/` and `Presheaf/`, where lane L's C2C packages also write. S3 goes first, or C2C pauses: the integrator's choice.
- S2 and S8 are both lane U's and run one after the other.
- S5 and S6 share `ForTauCeti/` and are split by file: S5 the matrix files, S6 the fibre sequences.

Everything else is disjoint by folder.

**Step 2, if Konrad funds it:** R2 (§7), after S6. A design note (S), then the packages it names.

**Total** (guess):
- step 0: two to three sessions;
- step 1: twelve to eighteen sessions in four or five lanes, of which E3c and the stable frame are the largest;
- R2: separate, its size from the design note.

## 9. Decisions

For Konrad (through the integrator):
1. **Namespaces.** Recommended: (3) of §2.2, library namespaces for general declarations as they become general, `AtlasOfSpheres` stays the root of the
   atlas. The alternative (2), sub-namespaces by subject, is large and needs a generator change.
2. **`module` on the theory files.** Recommended: the spike S0 first; convert only if it shows that proofs stop rebuilding the generated files.
3. **Statements and proofs apart** (§3 (b)). It changes the form of the generated files: each statement becomes a definition, and its proof a theorem
   of that type. Recommended if S0 does not remove the rebuilds.
4. **R2.** Fund the design note for stability? It decides between the routes of §7 before any larger package is started.

For the integrator: the order of S3 against lane L's C2C; whether S1 runs before or after the tag `v0.8.0`. S1 moves many files, so a release before it
keeps the diff of the release readable.
