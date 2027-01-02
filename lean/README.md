# The Lean side of the Atlas of Spheres

A Lean 4 statement for every item of the atlas that can be stated, on definitions from mathlib and TauCeti or built on them here, and
the proofs that exist. No statement rests on an axiom of our own. A statement without a proof ends in `sorry`; that is the normal state of most of
them.

| Where | What |
|---|---|
| [`STATUS.md`](../STATUS.md) | how many statements there are, how many are proved |
| [`DEFINITIONS.md`](DEFINITIONS.md), [`SPEC.md`](../SPEC.md) §8 | what each definition says, and what about it is *not* proved; how a statement is read off the data (§8.3) |
| [`STYLE.md`](STYLE.md) | how the files are written; read it before you write one |
| [`research/lean-plan.md`](../research/lean-plan.md) | the direction, the decisions that hold, the open work, the traps |
| the catalogue at the end of this file | every file written by hand, with one line on what it contains |

## What is generated and what is not

`scripts/sync_lean_stubs.py` writes the statements from `data/atlas.yaml`: one folder per atlas, and `Maps.lean` for the maps between the atlases.
The folders are `ClassicalUnstable/`, `ClassicalStable/`, `Etale/`; `ClassicalSU/`, `ClassicalSO/`, `ClassicalSp/`, `Exceptional/`; `C2Unstable/`, `C2Stable/`,
`C2SU/`, `C2Sp/`; `Unstable/` (motivic), `MotivicStable/`, `EtaPeriodic/`; `MotivicSL/`, `MotivicSp/`, `MotivicSpin/`, `MotivicExceptional/`. It also writes the
list of their imports in `AtlasOfSpheres.lean`.

In these files a statement stands between `ATLAS-STUB-BEGIN` and `ATLAS-STUB-END`. The docstring and the statement above the line `ATLAS-PROOF` belong to the generator: do not edit
them. The proof below that line belongs to people and survives the next run. Everything else in `AtlasOfSpheres/` is written by hand.

## Build

Needed: [elan](https://github.com/leanprover/elan) (it installs the pinned Lean) and 17 to 18 GB for `lean/.lake`, in each checkout. In `lean/`:

```bash
lake exe cache get && lake build
```

mathlib comes from its cache. TauCeti is built from source the first time: 20 to 30 minutes on a fast machine, about an hour on GitHub. Later builds only
rebuild what changed. The output of a full build can reach several GB, so do not keep it whole.

## Prove one statement

1. **Choose.** Search a generated file for `sorry`, for example `AtlasOfSpheres/ClassicalUnstable/Families.lean`, or take a target from the page `/lean/` of the site.
   `research/lean-plan.md` §1 says what is out of reach and which areas wait for TauCeti.
2. **Look for what exists**: the catalogue below, then TauCeti and mathlib (`grep` in `.lake/packages/`).
3. **Prove it in `Theory/`**, in the folder of the subject, as general as the proof allows (`STYLE.md` §1). A new file gets a line in the catalogue
   (`tests/test_lean_readme.py`). A module can import only modules (see "Modules" below).
4. **Make it visible to the statement.** A generated file imports only the file of its atlas in `Interface/`, so import your file there.
5. **Replace the `sorry`** below `ATLAS-PROOF` by a line or two that applies your theorem. The statement stays as it is: no new hypothesis, no changed definition.
6. **Build** your file alone, then the generated one:

   ```bash
   lake build AtlasOfSpheres.ClassicalUnstable.Families
   ```

7. **Record it**, from the top of the repository. This adds the key to `lean/proved.txt`:

   ```bash
   uv run python scripts/lean_bookkeeping.py --lane
   ```

8. **Check.** With the Lean build this includes the audit: a listed statement must be proved on the three standard axioms, and a proved one must be listed.

   ```bash
   LANE=1 LEAN=1 ./check.sh
   ```

9. **Read the page of its argument**, which is made from the docstrings (`STYLE.md` §8), and commit the Lean files with `lean/proved.txt`. What
   happens to the counts and the graph is in "Working in parallel".

If the statement itself is wrong or says too little, the generator (`scripts/atlas/lean.py`, `lean_terms.py`) or the data has to change; then

```bash
uv run python scripts/sync_lean_stubs.py --generate
```

A statement whose proof is not `sorry` is left alone unless you add `--force-statement`. One person at a time edits the generator. A new notion comes first as a Lean definition,
then as a term of the generator, with the statement and the tests.

**The programs.** `AxiomAudit.lean`, run by `scripts/sync_lean_stubs.py --status-from-lean`, prints the axioms of every statement and companion as `#print axioms` would, in one
walk with one cache (`AtlasOfSpheres/AxiomWalk.lean`): under a minute, where one `#print axioms` per statement takes about 45 since Lean `v4.38.0-rc1`.
`ArgumentExport.lean`, run by `scripts/argument_page.py`, follows a proof through our declarations and writes what the page of its argument is made from. `scripts/lean_debt.py` lists what
the files on those paths still owe to the style; the areas in its `CLEAN` must owe nothing. `numerics/yokota_check.py` and `numerics/split_involutions.py` test formulas and involutions of the exceptional groups numerically; no check runs
it.

## Raising the pin

Three things are pinned together: TauCeti by a nightly tag `main-YYYY-MM-DD` in `lakefile.toml`; mathlib through TauCeti's manifest, never by itself; Lean in `lean-toolchain`, the version
TauCeti uses. `lake-manifest.json` holds the exact commits (`SPEC.md` §8.8). Nothing forces a raise. Do it for something TauCeti has now, by hand, in a commit
of its own, and plan a day. What broke in earlier raises is in `research/lean-plan.md` §5.

The steps are those of the raises of 2026-12-25 (a new Lean, a new mathlib) and 2026-12-26 (TauCeti alone). Both were done by Claude; no person has followed this text yet.

1. Start on a new branch from a clean tree with a green build. Best in a checkout of its own, so that the old build stays usable. Check the space: a second `.lake` takes 17 to 18 GB.

   ```bash
   df -h . && git switch -c raise-tauceti
   ```

2. Before anything is changed, ask what the newest tag means for us: whether Lean or mathlib move, which modules we import have changed, which names TauCeti has now that
   we have too. It needs the packages of the old pin in `lean/.lake` and writes a report to `build/tauceti-survey/`; `--new main-YYYY-MM-DD` asks about another tag.

   ```bash
   uv run python scripts/tauceti_pin.py
   ```

   All tags:

   ```bash
   git ls-remote --tags https://github.com/TauCetiProject/TauCeti 'main-*' | tail
   ```

3. Write the tag into `rev` in `lean/lakefile.toml`. Then, in `lean/`, update the manifest. Lake sets `lean-toolchain` itself if TauCeti's Lean is newer, and mathlib fetches its compiled files at the end.

   ```bash
   lake update TauCeti
   ```

   The two toolchains must now agree (no output). If they do not, copy TauCeti's file over ours and repeat the update.

   ```bash
   diff lean-toolchain .lake/packages/TauCeti/lean-toolchain
   ```

   Only `lakefile.toml`, `lake-manifest.json` and perhaps `lean-toolchain` have changed: `git status --short`.

4. Build. TauCeti is compiled from source, then our files: 31 minutes with 12 threads, more than an hour beside other work. `LEAN_NUM_THREADS=8 lake build` takes fewer cores and less memory.
   A build that was stopped goes on where it was. TauCeti's own program for fetching its build is **not** used: it runs remote code that is not pinned.

   ```bash
   lake build 2>&1 | grep -E "^(error|✖)|Build completed" | cut -c1-300
   ```

   It ends with "Build completed" or with the list of the files (✖) that failed. If mathlib is being compiled too, stop it, run `lake exe cache get` and build again.

5. Repair file by file with `lake build <module>`. "Incompatible header" is an `.olean` of the old toolchain; the same command repairs it. No generated statement may change. Look for
   declarations that TauCeti has now and drop ours; note the search in `research/lean-upstream.md`.
6. From the top of the repository, rewrite the licences (it reads the packages in `lean/.lake`), and check everything:

   ```bash
   uv run python scripts/third_party.py
   ```

   ```bash
   LEAN=1 ./check.sh
   ```

7. The number of statements and of proofs must be as before (the check compares the proofs with `lean/proved.txt`). Commit `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `THIRD_PARTY_NOTICES.md` and the repaired files; write the changelog
   entry; add what broke to `research/lean-plan.md` §5.
8. After the push, the Lean job of CI builds TauCeti once (60 to 80 minutes; its limit is 120) and keeps it. Its caches are keyed by the manifest and the toolchain, and
   the inputs of `scripts/lean_key.py` change, so nothing there has to be edited.
9. Every other checkout that builds Lean needs the new version too: after it has the commit, `lake exe cache get` and `lake build` in its `lean/`, about as long as in step 4.

**Back.** Before the commit, in `lean/`:

```bash
git restore lakefile.toml lean-toolchain lake-manifest.json AtlasOfSpheres && lake exe cache get && lake build
```

The restore also throws away your repairs. The old TauCeti is then built again. After the commit: `git revert` it, then the last two commands. To
avoid the second build, raise the pin in a checkout of its own and keep the old one until the new one is green.

## Keeping the counts and the graph up to date

### Working in parallel

Branches that prove statements at the same time must merge without conflicts. So a branch beside others (the programs call it a *lane*, `LANE=1`) records only its own proofs; everything
that counts them is written once, on the trunk, after the merge.

| What | Written | How |
|---|---|---|
| `lean/proved.txt`: the keys of the proved statements, one per line, sorted | on the branch | `scripts/lean_bookkeeping.py --lane`, or the line by hand. Git merges the file by union (`.gitattributes`) |
| `web/content/lean-history.json`: the graph on `/news/` and `/progress/` | on the trunk | `scripts/lean_bookkeeping.py` |
| the counts of statements and proofs in the prose of `README.md` and `STATUS.md` | on the trunk | the same command |
| `web/assets/og/`: the preview images, which show the marks "proved in Lean" | on the trunk | `node web/og.mjs` after a site build |
| `CHANGELOG.md` | on the trunk | by hand |

**On the branch:** steps 7 and 8 above. With `LANE=1` the check does not compare the graph, the counts in prose and the preview images; everything else it does. CI checks a pull request
this way. A branch that proves nothing new needs neither command.

**On the trunk**, after a merge:

```bash
uv run python scripts/lean_bookkeeping.py --what "the label of the new point"
```

It sorts `lean/proved.txt`, brings the last point of the graph up to the number of proofs (a new one for today, or today's changed) and rewrites the counts. A label has
at most 24 characters; a second one on the same day is added if both fit; without `--what` a new point has none. Then draw the preview images; the first command is needed only if
there is no built site:

```bash
PRECOMPRESS=0 site/build.sh
```

```bash
node web/og.mjs
```

Commit it all with the changelog entry and run `LEAN=1 ./check.sh`. Without `LANE=1` the check fails until this is done (`tests/test_lean_bookkeeping.py`,
`tests/test_lean_history.py`, `tests/test_status_numbers.py`); the pre-push hook and CI on `main` run it so.

- **A number in prose** stands between `<!--n:NAME-->` and `<!--/n-->`, a table between `<!-- numbers:NAME:begin -->` and `<!-- numbers:NAME:end -->`. Do not edit them by hand. `uv run python
  scripts/status_numbers.py --names` lists the names; without an option the program writes the values. The files are listed in its `PROSE`.
- **The block of `STATUS.md`** between `<!-- status-numbers:begin -->` and `<!-- status-numbers:end -->` belongs to whoever changes the data or the generator; every check compares it.
  `uv run python scripts/status_numbers.py --lane` writes the block alone.
- **The marks on the site**, its counts of proofs and the preview images come from `lean/proved.txt`, never from the untracked `build/lean-audit.json`. The audit only checks the list: the
  Lean build fails when they disagree, and the site build says so when it is given a stale audit.

## The files written by hand

In `AtlasOfSpheres/`. The titles are those of the files. `tests/test_lean_readme.py` fails when a file is missing here or stands under the wrong folder.

**Modules.** Part of the library consists of Lean `module`s with TauCeti's header (`module`, `public import`, `@[expose] public section`): all of `ForMathlib/` and `ForTauCeti/`;
`TauCeti.lean`; of `Theory/`: `Equivariant/` except `EquivariantGroups`, `EquivariantGroupsValues`, `EquivariantGroupsMaps`, `EquivariantGroupsStable`, `EquivariantSpin` and `EquivariantExceptional`; `Classical/{SphereReflection, ProjectivePlane, Freudenthal, LoopCup, FirstStem,
AdamsFiltration}`; `Foundations/{FlipFirst, CubeCompression, CubeExtension, CubeLifting, FibreHomology, SimplyConnectedCW, ConnectedMapHomology}`; `Simplicial/{MappingPath, SingularPath}`. That
is 55 files besides the 55 in `ForMathlib/` and `ForTauCeti/` (2026-12-26; `grep -rlx module AtlasOfSpheres`). The other files, the generated ones among them, are to follow from
the bottom up. A changed proof in a module does not rebuild the modules that import it. Two rules follow:

- **a module cannot import a file that is not a module**, so a new import in one of these files must be a module too;
- a proof in a module sees through a definition of TauCeti or mathlib only if it is marked `@[expose]`. Use the definition's lemmas, not `rfl` through it. Where
  TauCeti states a universal property but does not expose the construction, build the cocone and its `IsColimit` from the stated property, as `TauCeti.lean` does for the
  stable stem. No file uses `import all`.

### At the top and in `Interface/`: the notions of the statements

What the generated statements are written with. `Interface/` has one file per atlas, and a generated file imports only its own, so that work on one
atlas does not rebuild the statements of the others: `Values.lean` (the groups and functions that values denote), `Classical.lean` (with the étale
atlas), `Groups.lean`, `Equivariant.lean`, `EquivariantGroups.lean`, `Motivic.lean`, `EtaPeriodic.lean` (the Witt sheaf in characteristic 2), `MotivicCohomology.lean`, `MotivicFree.lean`, `MotivicGroups.lean`, `Spectra.lean` (ko, ku and the $K(1)$-local sphere), `Maps.lean`. `Core.lean` imports them all but `EquivariantGroups.lean`, `EtaPeriodic.lean`, `MotivicCohomology.lean`, `MotivicFree.lean` and `MotivicGroups.lean`; start there.

| File | What it is |
|---|---|
| `Core.lean` | The notions of the Atlas of Spheres |
| `TauCeti.lean` | The classical spheres of the atlas, on TauCeti |
| `Companions.lean` | Companions: the values of motivic statements, on TauCeti's definitions |
| `FieldHypotheses.lean` | Hypotheses on the base field |
| `AxiomWalk.lean` | A tool, not mathematics: the walk of `#print axioms` with one cache for many declarations, used by `AxiomAudit.lean` and `ArgumentExport.lean` |

The theories are in `Theory/`, one folder per area.

### `Theory/Foundations/`: Cubes and fibrations

Maps of cubes relative to their boundary (extension, lifting, compression, subdivision), squares that are cartesian up to a degree, lifting in fibres. Used by the classical and the equivariant files. `CartesianUpTo.lean`, `CartesianFibres.lean`, `SerreFiveLemma.lean` and `CubeSubdivision.lean` are not used by Freudenthal's theorem; they are meant for the theorem of Blakers and Massey (`research/lean-plan.md` §3.4).

| File | What it is |
|---|---|
| `PadicFields.lean` | The ring of integers of a finite extension of `ℚ_p` and the number of elements of its residue field |
| `PadicTensor.lean` | For a finite abelian group `G` the group `G ⊗ ℤ_p` has as many elements as the `p`-primary part of `G`: what the statements about orders mean |
| `CubeExtension.lean` | Extending maps from the boundary of a cube |
| `CubeLifting.lean` | Maps that lift cubes relative to their boundary |
| `CubeCompression.lean` | Maps that compress cubes relative to their boundary, up to homotopy: such a map is bijective or onto on `π_n` at every base point, and an `m`-connected map compresses `n`-cubes for `n ≤ m` |
| `SimplyConnectedCW.lean` | A CW approximation without cells of dimension 1, for a map that is onto on `π₁` |
| `ConnectedCW.lean` | A CW approximation without cells of dimension `1, …, c + 1`, for a map that is bijective on `πⱼ` for `j ≤ c` and onto on `π_{c+1}`; over a point, a CW model of a `(c+1)`-connected space whose `(c+1)`-skeleton is a point |
| `FibreHomology.lean` | The first homology group of the fibres of a Serre fibration over a simply connected base; the comparison of the skeletal filtrations of total space and base relative to any skeleton |
| `FibreLifting.lean` | A map `Sᵐ⁺³ → Y` which is zero on homology lifts along an `(m+2)`-connected map `X → Y`, for `Y` simply connected |
| `CartesianUpTo.lean` | Squares that are cartesian up to a degree, and gluing them over an open cover |
| `CartesianFibres.lean` | A square that is cartesian up to degree `m + 1` over contractible homotopy fibres of `f` makes `f'` `m`-connected (the gluing step of Rezk's proofs, in the form that Freudenthal's theorem and Blakers–Massey need); fillers of cube boundaries in contractible spaces |
| `SerreFiveLemma.lean` | A finite five lemma: a map of Serre fibrations over a weak equivalence of bases whose maps of fibres are `m`-connected is `m`-connected; since the pin `main-2026-12-17` a case of TauCeti's `isNConnected_of_commSq`, kept under its name |
| `CubeSubdivision.lean` | Subdividing a cube into small cubes, filled one after the other |
| `SerreGysin.lean` | The Serre spectral sequence over a CW complex converges strongly in every degree; read in the coordinates of the Gysin sequence, it gives for a Serre fibration whose `E²` lives in the rows `0` and `d` the exact sequence `E²_{m+1,0} → E²_{m-d,d} → H_m(E) → E²_{m,0} → E²_{m-d-1,d}` (identified with homology in `SerreGysinHomology.lean`) |
| `SerreGysinHomology.lean` | The same sequence in homology: for a Serre fibration over a CW complex with `H_n(K; H_q(F)) = 0` for `q ∉ {0, d}`, the exact sequence `H_{m+1}(K; H_0 F) → H_{m-d}(K; H_d F) → H_m(E) → H_m(K; H_0 F) → H_{m-d-1}(K; H_d F)` for `m ≥ d + 1` (local coefficients; trivialising them is C3.3) |
| `SerreEdge.lean` | For a Serre fibration with path-connected fibres over a CW complex: if `H_n(E) → H_n(B)` is zero, the position `(n, 0)` of the Serre spectral sequence vanishes on the late pages |
| `ConstantCoefficients.lean` | A local system on a simply connected space is constant; over a simply connected CW complex `H_n(B; H_q(F))` is ordinary homology with coefficients in the homology of one fibre |
| `SerreAcyclic.lean` | For a Serre fibration over a simply connected space whose fibres have the homology of `Sᵈ` over a field: if `p_* = 0` in positive degrees and `H_{n+d+1}(B)`, `H_n(B)` have the same finite dimension, then `H_m(E) = 0` for `m ≥ d + 1` |
| `RationalSphere.lean` | Spaces with the homology of `Sᵈ` over a field; all `K(ℤ, 1)` have it, and one `K(ℤ, d)` decides for all; a map with an acyclic homotopy fibre is a homology isomorphism |
| `RationalLine.lean` | Commutative groups of rational rank one, stated by elements: from the target to the source of a homomorphism with torsion kernel, and `A ⊗ ℚ ≅ ℚ` |
| `ConnectedMapHomology.lean` | The step from `m`-connected to `(m + 1)`-connected for a map to a simply connected space, by the homology of the fibres of its mapping-path fibration and Hurewicz's theorem (`Freudenthal.isNConnected_succ`) |
| `FlipFirst.lean` | The reflection of `ℝⁿ⁺¹` in its first coordinate, its coordinates and its determinant `-1` (`flipFirst`, `det_flipFirst`) |
| `DivisionAlgebraMatrices.lean` | Left multiplication by a quaternion and by an octonion as `4 × 4` and `8 × 8` matrices, orthogonal for a unit vector (`quaternionMat`, `octonionMat`) |

### `Theory/Classical/`: Classical spheres

Freudenthal's theorem, the Hopf fibrations and the splitting they give, the first stem.

| File | What it is |
|---|---|
| `Freudenthal.lean` | Freudenthal's suspension theorem, which TauCeti proves, for the stabilization of the atlas; the map `Sⁿ → ΩSⁿ⁺¹` is `(2n − 1)`-connected |
| `IteratedSuspension.lean` | The iterated suspension as a map `S^m → Ω^c S^{m+c}`, bijective on `π_k` for `1 ≤ k ≤ 2m - 2`; a map to a space with such a comparison map that is onto on `π_m` has a section on these homotopy groups |
| `AdamsFiltration.lean` | The mod $p$ Adams filtration of an element of a homotopy group or a stable stem, by factorization through maps that are zero on homology (`StableStem.AdamsFiltrationAtLeast`), for the statement that $\theta_6$ exists; $0$ has every filtration, the identity of a sphere does not. Why the statement says that $h_6^2$ survives is in the file, in words |
| `AdamsOrders.lean` | The first five values of `adamsM` (stems 3, 7, 11, 15 and 19), by the Bernoulli recurrence |
| `HopfBundle.lean` | The Hopf map of a normed multiplication on `V` (bilinear, `‖ab‖ = ‖a‖‖b‖`, not associative) is locally trivial, so a Serre fibration |
| `HopfSplitting.lean` | The suspension on `S³` and `S⁷` is injective in all degrees and splits off: `πᵢ(S⁴) ≅ πᵢ₋₁(S³) × πᵢ(S⁷)`, `πᵢ(S⁸) ≅ πᵢ₋₁(S⁷) × πᵢ(S¹⁵)`; the stabilization at the edge for `S¹`, `S³`, `S⁷` |
| `ProjectivePlane.lean` | The square of a nonzero class of `H²(CP²; k)` is not zero (Poincaré duality); maps from the projective line extend over the plane if `π₃` of the target vanishes |
| `LoopCup.lean` | Cup squares on a topological monoid evaluated on Pontryagin products with spherical classes: `⟨x ⌣ x, ρ_*([Sᵈ⁺¹] × z)⟩ = (1 + (-1)ᵈ⁺¹)⟨b ⌣ c, z⟩`; modulo two they vanish where such products span the homology, as on `ΩSⁿ⁺¹` |
| `FirstStem.lean` | `π₄(S³) ≅ ℤ/2`, `πₙ₊₁(Sⁿ) ≅ ℤ/2` for `n ≥ 3`, `πˢ₁ ≅ ℤ/2`; a reflection changes the sign of the suspension homomorphism |
| `SecondStem.lean` | The second stem reduced to one group: `πₙ₊₂(Sⁿ) ≅ π₅(S³)` for `n ≥ 3`, `πˢ₂ ≅ π₅(S³)`, and `π₅(S³) ≅ ℤ/2` if and only if `π₅(S³) ≠ 0`; that it is not zero is not proved |
| `SecondStemValue.lean` | The second stem is `ℤ/2`: `π₅(S³)`, `π_{n+2}(Sⁿ)` for `n ≥ 3` and `π^s_2`, from `π₅(S³) ≠ 0` (`CoverProducts`) and the reduction in `SecondStem.lean` |
| `SuspensionKernel.lean` | The kernel of the homology suspension `H_{q+m+1}(Ω_b X) ⟶ H_{q+m+2}(X, b)`: in the span of the Pontryagin products `z · y_j` with the boundary loops of cubes `f_j : I^{m+2} → X`, given two facts about the triple `(P_b X, P_b X\|_A, Ω_b X)`; both facts proved for a CW complex with `(m+1)`-skeleton `b` and any number of `(m+2)`-cells (such a complex is `(m+1)`-connected, so the fibres of `P_b X → X` are path-connected without homology in degrees `1, …, m`: homotopy equivalent to `Ω_b X`, and Hurewicz), and for every `(m+1)`-connected space, with the images of the cells of a CW approximation (`ConnectedCW.lean`) as the cubes, along the weak homotopy equivalence (Serre's exact sequence `⨁ H_{m+1}(Ω) → H_{2m+2}(Ω) → H_{2m+3}(X)` at the middle); step (a2) of the second stem |
| `SphericalProducts.lean` | For `X` `2`-connected with `H₅(X; 𝔽₂) = 0`, the Pontryagin products of classes of degree two with spherical classes span `H₄(Ω_b X; 𝔽₂)` (the hypothesis of the test with `ℂP²` in `SecondStem.lean`), from the kernel of the homology suspension and the Hurewicz theorem modulo two |
| `FirstUnstable.lean` | The first unstable step modulo two: a `2`-connected `X` with `H₃(X; 𝔽₂) ≠ 0` and `H₅(X; 𝔽₂) = 0` has `π₄(X) ≠ 0`, by the test with `ℂP²` on the loops; on the way a map `ℂP¹ → Ω_b X` that is not zero on `H²(-; 𝔽₂)` (Hurewicz for `X` and for the loops) |
| `CoverOfSphere.lean` | `π₅(S³) ≠ 0` provided `H₆(S³⟨3⟩; 𝔽₂) = 0` for the `3`-connected cover `S³⟨3⟩`: the first unstable step for its loops, with `H₃` of the loops from the Hurewicz theorem and `H₅` of the loops from the kernel of the homology suspension; the hypothesis on `H₆` is not proved |
| `CoverModel.lean` | A model of the `3`-connected cover of `S³` for the computation of its homology: TauCeti's `K(ℤ, 3)` containing `S³` is a CW complex whose `2`-skeleton is the pole and whose `4`-skeleton is `S³`; the Moore paths from the pole ending in `S³` are homotopy equivalent to TauCeti's cover, so `π₅(S³) ≠ 0` follows from `H₆` of these paths with `𝔽₂` vanishing |
| `CoverHomology.lean` | The homology of the Moore paths from the point into the first cells of a CW complex (the exact sequence of the pair with the loops, the cells, the Wang maps), and `H₆` of the model of the cover of `S³` with `𝔽₂` from two facts about the loops on `K(ℤ, 3)`: `π₅(S³) ≠ 0` from these two facts |
| `CoverProducts.lean` | The products in the loops `L` on `K(ℤ, 3)` modulo two: the map `S² → L` (suspension, then the loop map of `S³ → K`) extends to a `6`-connected map `CP³ → L`; so `H₃(L; 𝔽₂) = 0`, `H₆(L; 𝔽₂)` has one nonzero class, and a class `x ∈ H²` with `x ⌣ x ≠ 0` shows, by the product formula on `S² × L`, that a product with the boundary loop of the `3`-cell is not zero: `π₅(S³) ≠ 0` |
| `FreudenthalEven.lean` | `π₂ₙ(Sⁿ) → π₂ₙ₊₁(Sⁿ⁺¹)` and `π₂ₙ(Sⁿ) → πˢₙ` are onto for `n` even, from the cup square on `ΩSⁿ⁺¹` over `ℤ` |
| `LoopPowers.lean` | For `n` even: the powers of the class of degree `n` on `ΩSⁿ⁺¹` detect its homology over a field of characteristic zero, since `ρ^*(xʲ) = 1 × xʲ + j (s × xʲ⁻¹)` |
| `RationalOddSpheres.lean` | Serre: for `n ≥ 3` odd and `k > n` the group `πₖ(Sⁿ)` is torsion, and every `K(ℤ, n)` has the rational homology of `Sⁿ` |
| `RationalSpheres.lean` | Serre: `πᵢ(Sⁿ)`, `i ≥ 2`, is torsion unless `i = n`, or `n` is even and `i = 2n - 1`, where `πᵢ(Sⁿ) ⊗ ℚ ≅ ℚ`; the stable stems of positive degree are torsion |
| `StableStemTorsion.lean` | Every element of a stable stem of positive degree has finite order, from `RationalSpheres.lean` |
| `SphereReflection.lean` | A linear isometry of determinant `-1` fixing the base point acts on `π_n(Sⁿ)` by inversion: the case `det = -1` of `ForTauCeti/AlgebraicTopology/Sphere/ReflectionMap.lean`; needed by E4b |

### `Theory/Equivariant/`: $C_2$-equivariant homotopy

| File | What it is |
|---|---|
| `Equivariant.lean` | Unstable `C₂`-equivariant homotopy groups of representation spheres |
| `EquivariantArc.lean` | The two collapses of the cube to the sign sphere are equivariantly homotopic |
| `EquivariantFibration.lean` | The fibration of equivariant maps on `S^{(b+1)σ}` over those on `S^{bσ}` |
| `SphereLoopMap.lean` | The loop map `x ↦ (s ↦ x ∧ κ(s))` of a representation sphere `S^{d+qσ}` into the loops of its suspension by `S¹` or `S^σ` is `(2k − 1)`-connected, `k = d + q`: on `π_{m+1}` it is TauCeti's suspension, and Freudenthal's theorem applies |
| `EquivariantLoops.lean` | The loops of a `C₂`-space at a fixed point as a `C₂`-space, and the exchange: based `C₂`-maps `S^{bσ} → ΩX'` are the loops of the based `C₂`-maps `S^{bσ} → X'` |
| `EquivariantConjMaps.lean` | The based maps `Z → X'` of `C₂`-spaces with the conjugation action (`Ω^σ X'` for `Z = S^σ`), the adjoint `X → Map_*(Z, X')` of a smash map, and the adjunction: based `C₂`-maps `S^{bσ} → Map_*(Z, X')` are based `C₂`-maps `S^{bσ} ∧ Z → X'`; without the action `Map_*(S^σ, X')` is the loop space, and `Map_*(S^{cσ}, X)` is `Ω^c X` (`conjSphereHomeomorph`, with the evaluation `sphereEval` of a loop on `S^{cσ}`) |
| `EquivariantFreudenthal.lean` | **The equivariant suspension theorem for `C₂` and the representation spheres**: the trivial and the sign suspension of `π^{C₂}_{a,b}(S^{p,q})` are bijective for `a ≤ 2p − 2`, `a − b ≤ 2(p − q) − 2`, `a − b ≤ p − 2`, and onto one further; this proves the atlas statements `c2_freudenthal_iso` and `c2_freudenthal_edge` |
| `EquivariantStableZero.lean` | The stabilization `c2Stab` is additive; in the stable range `π^{C₂}_{a,b}(S^{p,q})` is the stable stem as a group; from two unstable values: `π^{C₂}_{0,0} ≅ ℤ ⊕ π^s_0` (rationally `ℚ ⊕ ℚ`), `π^{C₂}_{0,1} = 0` |
| `EquivariantFixedBoundary.lean` | For a `C₂`-space `Y` with a fixed base point, `Map_*(S^σ, Y)^{C₂}` is the homotopy fibre of `Y^{C₂} → Y`, and the boundary map of the fibration of `EquivariantFibration.lean` for `b = 0` is the inclusion of the fixed points, up to the reversal of a loop (`signBoundary_zero_mk`, an explicit boundary lift) |
| `EquivariantLoopFixed.lean` | The fixed points of `Ω^σ W` are the based `C₂`-maps `S^σ → W` (`conjSouthHomeomorph`), and the boundary map over them is the underlying map (`loopLoopEquiv_signBoundary`). For a trivial action on `X`: the generator of `C₂` acts on `π_M(Ω^{cσ} X)` by the `(-1)^c`-th power (`map_tauMap_conjSphere`), so for `c = 1` it reverses loops and the boundary map `π_{M+1}((Ω^σ Ω^σ X)^{C₂}) → π_M(Ω Ω^σ Ω^σ X)` is a square (`exists_signBoundary_eq_mul_self`: the free 3-cell of `S^{3σ}` is attached by degree 2); a case of the exact sequence without an extension problem (`bijective_signFiberMap_loopLoop`) |
| `EquivariantStableThree.lean` | `Map_*(S^{3σ}, X)^{C₂} ≅ Map_*(S^σ, Ω^σ Ω^σ X)^{C₂}` (`signMapsThreeHomeomorph`); for `p ≥ 4`: `π^{C₂}_{p+1,3}(S^{p,0}) ≅ ℤ/2`, hence the stable stem `π^{C₂}_{1,3} ≅ ℤ/2` (the atlas cell `araki_iriye_low_stems.s1_w3`); the homotopy groups of `S^{p,0}` and its loop spaces as those of `Sᵖ` (`trivSphereMulEquiv`, `trivLoopMulEquiv`) |
| `SignHopf.lean` | The maps `signHopf k : S^{(2k+2)σ} → S^{2k+1}` built from the products `w · z_l` of complex coordinates, constant on the orbits of `C₂` (`signHopf`; for `k = 1` and `t = 0` the Hopf map): on the equator it is the cube map of `S^{(2k+1)σ}` (`signHopf_equator`), and for odd `k` complex conjugation turns it into itself followed by the antipodal action of `S^{(2k+1)σ}` (`signHopf_rotList_pi`, the path `signHopfPath`); rotations of a representation sphere in a coordinate plane and in a list of planes (`RepSphere.rot`, `RepSphere.rotList`) |
| `EquivariantHopfLift.lean` | For a trivial action on `X`: the lift `γ ↦ γ ∘ signHopf k` of the fibre inclusion `Ω^{2k+1}X → Map_*(S^{(2k+1)σ}, X)^{C₂}` to maps on `S^{(2k+2)σ}` (`hopfLift`, `restrictEquator_hopfLift`); for odd `k` every class in its image on homotopy groups has order at most two (`hopfLiftHom_mul_self`); the evaluation of generalized loops on `S^{bσ}`, where the antipodal action is the flip of all coordinates (`sphereEval_neg_one_smul`) |
| `EquivariantStableFour.lean` | **The extension in weight 4 splits**: for a trivial action on `X`, `π_N(Map_*(S^{4σ}, X)^{C₂}) ≅ π_N(Map_*(S^{3σ}, X)^{C₂}) × π_N(Ω⁴X)` where the fibre inclusion one step lower is surjective with a kernel of squares (`nonempty_mulEquiv_signMaps_four`), and the same in the weights `4, 8, 12, …` (`nonempty_mulEquiv_signMaps_of_odd`); the sphere is in `EquivariantStemOne.lean` |
| `EquivariantSignDegree.lean` | **The degree of `-1` on `S^{cσ}` and stem `0` in every weight**: for a trivial action on `X`, `Map_*(S^{cσ}, X)` is `Ω^c X` (`conjSphereHomeomorph`) and the generator of `C₂` acts on its homotopy groups by the `(-1)^c`-th power (`map_tauMap_conjSphere`); so in the fibre sequence `Ω^{2+c} X → M_{2+c} → M_{1+c}` (in the model `Map_*(S^σ, Ω^σ Ω^{cσ} X)^{C₂}`) the kernel of the first map on `π_M` are the `((-1)^c - 1)`-th powers where `π_M(M_{1+c})` and `π_{M+1}(M_c)` vanish (`signFiberMapHom_conjSphere`; the general statement for any `W` in place of `Ω^{cσ} X` is `signFiberMapHom_eq_one_iff_of_tau` in `EquivariantLoopFixed.lean`). Hence `π^{C₂}_{p,b}(S^{p,0})` is `ℤ` for even `b ≥ 2` and `ℤ/2` for odd `b ≥ 3`, `p > b` (`c2Pi_zero_self_of_even`, `c2Pi_zero_self_of_odd`), and the stable stems `π^{C₂}_{0,w}` are `ℤ` for even `w ≥ 2`, `ℤ/2` for odd `w ≥ 3` (`c2StablePi_zero_of_even`, `c2StablePi_zero_of_odd`); rationally `ℚ` and `0` (`c2StablePi_zero_rat_of_even`, `c2StablePi_zero_rat_of_odd`). The atlas cells `araki_iriye_low_stems.s0_w2` and `.s0_w3` are the cases `w = 2, 3` (`c2StablePi_zero_two`, `c2StablePi_zero_three`); the two rational families of stem `0` include the negative weights, which are not proved |
| `EquivariantStemOne.lean` | **Stem `1` in the weights `4, 8, 12, …`**: for `p ≥ 5`, `π^{C₂}_{p+1,4}(S^{p,0}) ≅ ℤ/2 × ℤ/2`, hence the stable stem `π^{C₂}_{1,4} ≅ ℤ/2 × ℤ/2` (the atlas cell `araki_iriye_low_stems.s1_w4`), and `π^{C₂}_{2,4} ≅ ℤ/2 × K` with `K` the image of `π_{p+2}(Sᵖ)` (`c2StablePi_two_four`; not yet the atlas value). In the weights `4j`: for the sphere the hypotheses `hsurj` and `hker` of the splitting follow from the values of stem `0` (`surjective_signFiberMapHom_sphere_self`, `exists_mul_self_of_signFiberMapHom_sphere_self`), and `hsurj'` follows from the named hypothesis `C2StemOneIsTorsion (2k+1)`, that the stable stem `π^{C₂}_{1,2k+1}` is a torsion group (`surjective_signFiberMapHom_sphere_succ`); under it `π^{C₂}_{p+1,2k+2}(S^{p,0}) ≅ ℤ/2 × ℤ/2` for odd `k` and `p ≥ 2k + 3`, and the stable stem `π^{C₂}_{1,2k+2} ≅ ℤ/2 × ℤ/2` (`c2Pi_zero_succ_of_odd`, `c2StablePi_one_of_odd`). The hypothesis is proved for `w = 3` only (`c2StemOneIsTorsion_three`), so the weights `8, 12, …` close no atlas statement |
| `EquivariantRationalSteps.lean` | The exact sequences of `Map_*(S^{bσ}, X)^{C₂}` around stem `0`, up to torsion: where the generator of `C₂` acts on `π_*(Ω^{cσ} X)` by the inverse, the boundary of a class of the fibre is twice that class |
| `EquivariantRepSign.lean` | The generator of `C₂` acts on `π_p(S^{p,q})` by `(-1)^q`, and on `π_{p-c}(Ω^{cσ} S^{p,q})` by `(-1)^{c+q}` |
| `EquivariantRational.lean` | **The rational `C₂`-equivariant stable stems**: `π^{C₂}_{s,w} ⊗ ℚ` is `ℚ` for `s = w ≠ 0` and for `s = 0`, `w ≠ 0` even, and `π^{C₂}_{s,w}` is torsion for all other `(s, w) ≠ (0, 0)`; hence `π^{C₂}_{1,4j} ≅ (ℤ/2)²` |
| `EquivariantForget.lean` | The boundary map over the fixed points is their inclusion; the forgetful map `π^{C₂}_{s,0} → π_s` splits: `π^{C₂}_{s,0} ≅ π_s ⊕ π^{C₂}_{s+1,1}` for `s ≥ 0`, and **`π^{C₂}_{1,1} ≅ ℤ`** |
| `EquivariantHopf.lean` | The Hopf map `S³ → S²` as a `C₂`-map `S^{1+2σ} → S^{1+σ}` (complex conjugation) and `S^{1+2σ} → S^{2σ}`; from the classes it gives: **`π^{C₂}_{1,2} = 0`, `π^{C₂}_{2,2} ≅ ℤ`, `π^{C₂}_{2,3} = 0`, `π^{C₂}_{2,4} ≅ ℤ/2 ⊕ ℤ/2`** |
| `EquivariantFixedSection.lean` | For `b ≤ q` the fixed-point map `π^{C₂}_{a,b}(S^{p,q}) → π_{a-b}(S^{p-q})` has the section `f ↦ f ∧ (S^{bσ} ⊂ S^{qσ})`; in stem zero: **`π^{C₂}_{0,-k} ≅ ℤ ⊕ π_k` for even `k ≥ 1`, `ℤ/2 ⊕ π_k` for odd `k`** |
| `EquivariantSquare.lean` | `f ∧ f` with the exchange of the factors, a `C₂`-map `S^{n+nσ} → S^{m+mσ}` with fixed points `f`; hence **the geometric fixed points `π^{C₂}_{s,w} → π_{s-w}` are onto for `s ≥ 2w` and split for `s > 2w`** |
| `EquivariantEvenHopf.lean` | the Hopf map is even, so its suspension is a `C₂`-map `S^{4σ} → S³`; hence `η` and `η²` are underlying classes in weight 4, and **`π^{C₂}_{2,5} ≅ ℤ/2`** |
| `EquivariantHopfShift.lean` | composition with the even Hopf map, `π^{C₂}_{s,w} → π^{C₂}_{s+1,w+4}`, and the naturality of the transfer; **`π^{C₂}_{1,0} ≅ (ℤ/2)² ⊕ π₁`**, **`π^{C₂}_{2,1} ≅ ℤ/2 ⊕ π₁`** |
| `EquivariantNegOne.lean` | $\eta$ is not an underlying class in weight $-2$, because its product with the $\eta$ of weight 4 would be a torsion class in $\pi^{C_2}_{2,2} \cong \mathbb{Z}$; hence $\pi^{C_2}_{1,-1} \cong \mathbb{Z}/2 \oplus \pi_2$ |
| `EquivariantCompression.lean` | The equivariant Whitehead theorem for the spheres `S^{bσ}`, in a range: a based `C₂`-map that is `m₁`-connected on the fixed points and `m₂`-connected on the underlying spaces induces a map of `Map_*(S^{bσ}, −)^{C₂}` that is bijective on `π_n` for `n < m₁`, `n + b < m₂`, cell by cell |
| `EquivariantFixedPoints.lean` | The fixed-point map of the `C₂`-equivariant stable stems |
| `EquivariantGroups.lean` | `SU(n)` with complex conjugation and `Sp(n)` with conjugation by `i` as `C₂`-spaces, which matrices are fixed, and their homotopy groups `C2SUPi`, `C2SpPi` |
| `EquivariantGroupsStable.lean` | Stable groups with an involution: the homotopy sets, and for `a > b` groups, as colimits along the inclusions, with `SU` and `Sp` and the maps `stabC2SU`, `stabC2Sp` into them |
| `EquivariantSpin.lean` | `Spin(n)` with the involution of the split form, which changes the sign of every second coordinate, its homotopy groups `C2SpinPi`, the stable group, and isomorphisms of groups with involution (`C2GroupIso`) |
| `EquivariantExceptional.lean` | `G₂`, `F₄`, `E₆`, `E₇`, `E₈` with the involution of the split form, the conjugation by the antilinear map of the complex octonions that fixes the split octonions, and their homotopy groups `C2ExcPi n` |
| `EquivariantGroupsValues.lean` | The fixed groups are `SO(n)` and `U(n)`; the groups $\pi^{C_2}_{b,b}$ ($b \le 2$) and $\pi^{C_2}_{1+b,b}$ ($b \le 1$) of `SU(n)` and `Sp(n)`; $\pi_1(\operatorname{SO}(n)) \cong \mathbb{Z}/2$ and $\pi_1(\operatorname{U}(n)) \cong \mathbb{Z}$ |
| `EquivariantGroupsMaps.lean` | The maps out of $\pi^{C_2}_{a,b}$ of `SU(n)` and `Sp(n)`: the fixed points into $\pi_{a-b}(\operatorname{SO}(n))$ (`c2SUFixed`), bijective for $b = 0$ or $a \le 2$ and onto for $a \le 3$, and into $\pi_{a-b}(\operatorname{SU}(n))$ (`c2SpFixed`), bijective for $b = 0$ and $a \ge 2$; the first column into $\pi^{C_2}_{a,b}$ of a representation sphere (`c2EvalSU`, `c2EvalSp`), bijective for `SU(2)` and `Sp(1)` |
| `EquivariantHomotopy.lean` | Homotopy classes, the group law and the underlying map of `π^{C₂}_{a,b}(S^{p,q})` |
| `EquivariantMapping.lean` | Spaces of equivariant maps |
| `EquivariantRange.lean` | The range in which fixed points determine equivariant maps |
| `EquivariantTrivialTarget.lean` | A trivial action on the target: `Map_*(S^σ, X)^{C₂}` is contractible, `π_N(Ω² X) ≅ π_N(Map_*(S^{2σ}, X)^{C₂})`; the rows `C2Pi p 0 a 1` and `C2Pi p 0 a 2` |
| `EquivariantRestriction.lean` | Restricting equivariant maps to the equator |
| `EquivariantSmash.lean` | `π^{C₂}_{a,b}(S^{p,q})` is the set of based `C₂`-homotopy classes `[S^{a,b}, S^{p,q}]^{C₂}_*` |
| `EquivariantStable.lean` | The `C₂`-equivariant stable stems `π^{C₂}_{s,w}` |
| `EquivariantStableRange.lean` | The stabilization `c2Stab` is bijective on a set of indices closed under the trivial and the sign suspension if both suspensions are; proved for `a < p`, `a − b ≤ 2(p − q) − 2`, where the fixed points decide (`c2Stab_bijective_of_lt`); for the whole stable range the equivariant Freudenthal statements are reduced to the two suspensions |
| `EquivariantSuspension.lean` | Equivariant suspension of `π^{C₂}_{a,b}(S^{p,q})` |
| `EquivariantUnderlying.lean` | The underlying map and the two suspensions of `π^{C₂}_{a,b}(S^{p,q})`, up to the coordinate permutations |
| `RepCubeSign.lean` | The cube map of the sign sphere is equivariant |
| `RepSphereAssoc.lean` | Associativity of the smash products of representation spheres |
| `RepSphereSmash.lean` | `S^V ∧ S^W ≅ S^{V ⊕ W}` for representation spheres of `C₂`, in coordinates; `S^{m+nσ}` as `S^V` of the sign representation on `ℝ^n ⊕ ℝ^m` (`RepSphere.toOnePoint`), with `RepSphere.smash` the coordinate-free smash map of `RepresentationSphereSmash.lean` (`RepSphere.toLSph_smash`, from which injectivity and surjectivity are read off) |
| `RepresentationSphere.lean` | The sphere `RepSph ρ` of an orthogonal representation `ρ` of any group `G`: the action, the base point at a fixed unit vector and its antipode, the fixed points as the unit sphere of `W^G` (`RepSph.fixedPointsHomeomorph`), the underlying sphere `Sᵏ` for `dim W = k + 1` (`RepSph.underlyingHomeomorph`), equivariant isometries (`RepSph.congr`); `RepSphere m n` is definitionally `RepSph (signRep m n)` (`RepSphere.eq_repSph`, `RepSphere.toRepSph`) |
| `RepresentationSphereSmash.lean` | `S^V ∧ S^{V'} ≅ S^{V ⊕ V'}` for orthogonal representations of any group: the representation sphere `OnePointSphere ρ` (the sphere of `ρ ⊕ 1` on `V ⊕ ℝ`), the smash map without coordinates on the unit spheres of `V ⊕ ℝ` (`LSph.smash`: onto, collapsing exactly the wedge, injective off it, natural in linear isometries), smash maps of `G`-spaces (`IsSmash`), the `G`-map `OnePointSphere.smash` with `OnePointSphere.isSmash`, and for finite-dimensional `V`, `V'` the homeomorphism from the smash product (`OnePointSphere.smashHomeomorph`) |
| `SignHemisphere.lean` | The equator and the upper hemisphere of `S^{bσ}` |
| `EquivariantSignCircle.lean` | For `b = 1` the underlying class of the image of `signFiberMap`: `underlying_signFiberMap` says it is `[Γ] · (τ_*[Γ])⁻¹` in `π_{N ⊕ 1}(X)` (explicit formulas of the circle `S^σ` in TauCeti's cube map, the homotopy of the two halves); needed by E4b |
| `EquivariantSignRow.lean` | E4b for `q = 1`: the reflection `flipFirst` of determinant `-1`, the action of `-1 ∈ C₂` on `S^{(p-1)+σ}` read as `S^p`, the underlying class of the image of `signFiberMap` is the square of the loop's class, exactness of the fixed-point map there (`evalSouth_succ_eq_one_iff`, in every degree `b`, for E4b with `q ≥ 2`), and `π^{C₂}_{p,1}(S^{p,1}) ≅ ℤ × ℤ` (`c2_row_one`, used by `c2_sign_suspended_self_maps`) |
| `EquivariantDegreeRow.lean` | E4b for `q ≥ 2`: a relative homeomorphism `(Iⁿ, ∂) → (Sⁿ, *)` is TauCeti's collapse up to a self-homeomorphism (`exists_homeomorph_of_relHomeo`); the underlying class of the identity of `S^{p,q}` has infinite order (`c2UnderlyingHom_idLoop_orderOf`); the reflection `rhoHom` of the first sign coordinate keeps the fixed-point class and inverts the underlying class; `π^{C₂}_{p,q}(S^{p,q}) ≅ ℤ × ℤ` (`c2_degree_main`, used by `c2_equivariant_degree`) |
| `SmashSuspension.lean` | Smashing with a circle is TauCeti's suspension |
| `RepSphereOrder.lean` | Representation spheres with ordered coordinates: `S^{d+qσ} ≃ₜ Sᵏ` (`repToSphere`), and the smash of representation spheres as the smash of the underlying spheres |

### `Theory/Groups/`: The groups acting on spheres

The classical groups, their maps to the spheres and their stable groups, the coverings in low rank, the Bott map, the `J`-homomorphism, the exceptional groups.

| File | What it is |
|---|---|
| `ExceptionalGroups.lean` | `G₂`, `F₄`, `E₆`, `E₇` and `E₈` as topological groups: the automorphisms of the octonions and of the compact Albert algebra `H₃(𝕆)`, the automorphisms of the complex Albert algebra that preserve the determinant and the Hermitian form, those of Freudenthal's 56-dimensional space that preserve its cross product and its Hermitian form, and those of the Lie algebra `𝔢₈^ℂ` that preserve its Hermitian form; their homotopy groups. The formulas of `E₇` and `E₈` are checked numerically by `numerics/yokota_check.py` (`uv run --with numpy python lean/numerics/yokota_check.py`) |
| `ExceptionalFreudenthal.lean` | Yokota's Lemma 4.1.1 (2) and (3) for Freudenthal's cross product `P × Q` in general, the transpose of `X ∨ W`, and that the `P × Q` preserve the skew form `{·, ·}`: the identities behind the definition of `E₇` that were checked only numerically; from the symmetry of `(X × Y, Z)`, which is the associativity of the trace form |
| `ExceptionalAdjoint.lean` | The adjoint identity `(X × X) × (X × X) = det X · X` of the complex Albert algebra (from TauCeti's cubic equation) and its full polarization; the trace form is nondegenerate; `A ∨ B` is a derivation of the cubic form, so it lies in `𝔢₆^ℂ`, and the commutator of two `∨`: the Albert-algebra part of the Jacobi identity of `𝔢₈^ℂ` |
| `ExceptionalJacobi.lean` | The Jacobi identity of `𝔢₈^ℂ` (`e8Bracket_jacobi`): `P × Q` splits into an element of `𝔢₆^ℂ`, two parts given by elements of the Albert algebra and a scalar, each of which acts as a derivation of Freudenthal's cross product; so every element of `𝔢₇^ℂ` is a derivation that preserves the skew form, and the components of the identity follow from that and Lemma 4.1.1 (3) |
| `G2Sphere.lean` | `G₂` acts on `S⁶`, the unit sphere of the imaginary octonions: an automorphism of the octonions preserves the trace and the norm (`ForTauCeti/Algebra/CayleyDickson/Automorphism.lean`, over any field). The action is transitive and its orbit map has a local section, both from explicit automorphisms (`(a, b) ↦ (a, p b)` for unit quaternions `p`, and one rotation with rational coefficients), so `Stab → G₂ → S⁶` is a fibre sequence (`isFiberSequence_G2_imOctonionSphere`); the stabilizer is `SU(3)` in `G2Stabilizer.lean` |
| `G2Stabilizer.lean` | **The stabilizer of a point of `S⁶` in `G₂` is `SU(3)`**, as a topological group (`SU3.continuousMulEquivG2Stab`): in coordinates `𝕆 = ℂ × ℂ³` the product is `(w, z)(w', z') = (w w' − Σ z_m conj z'_m, w z' + conj(w') z + conj z × conj z')` (`mul_eq_octOfC`), a matrix of `SU(3)` acting on `z` is an automorphism, and an automorphism fixing `(0, 1)` acts on `ℂ³` by a unitary matrix of determinant `1`. Hence the fibre sequence `SU(3) → G₂ → S⁶` (`isFiberSequence_SU3_G2_imOctonionSphere`) |
| `G2LowHomotopy.lean` | `π₁(G₂) = π₂(G₂) = 0`, `π₃(G₂) ≅ ℤ`, `π₄(G₂) = 0`: the inclusion `SU(3) → G₂` is `5`-connected because `S⁶` is (`isNConnected_SU3_toG2`), so `πᵢ(G₂) ≅ πᵢ(SU(3))` for `i ≤ 4`; and the completions of `ℤ` and `0` at a prime |
| `G2PiFive.lean` | **`π₅(G₂) = 0`**: `G₂` acts on `Im 𝕆 ≅ ℝ⁷` by matrices of `SO(7)` (`G2.toSO7`; determinant `1` because `G₂` is path connected), so `SU(3) → G₂ → S⁶` maps to `SO(6) → SO(7) → S⁶`; the boundary of the lower row is onto since `π₅(SO(7)) = 0`, so by naturality `π₅(SU(3)) → π₅(SO(6))` is onto, hence bijective (both `ℤ`), and the boundary `π₆(S⁶) → π₅(SU(3))` is onto (`surjective_boundaryOf_SU3_G2`) |
| `G2Spin7.lean` | `G₂ → SO(7)` as an injective homomorphism (`G2.toSO7Hom`, `G2.toSO7_injective`) and the atlas map `g2_in_spin7` on `πᵢ` (`g2InSpin7 i`), defined without `Spin(7)`: the composite `G₂ ⊂ Spin(7) → SO(7)` is the action on `Im 𝕆`. The rule `g2_spin7_injective_at_2` is not proved (it needs the bundle `G₂ → Spin(7) → S⁷` and `π₆(G₂) ≅ ℤ/3`) |
| `AlbertAutomorphisms.lean` | `F₄` acting on the compact Albert algebra, and three kinds of explicit elements: the cyclic permutation, the triality element of a unit octonion (the three Moufang identities, `star_trialityMap_mul`) and the rotations of two coordinates; a linear map that preserves squares and the trace is in `F₄` (`F4.ofSq`) |
| `OctonionCubeRoot.lean` | A cube root of a unit octonion, continuous away from `±1` (`octCbrt_mul_mul`, `continuousOn_octCbrt`) |
| `CayleyPlane.lean` | The Cayley plane as the idempotents of trace `1`, its equations (`mem_cayleyPlane_iff`), and **`F₄` acts transitively on it** (`exists_smul_albE0`), with an explicit local section (`cayleySection`) |
| `CayleyPlaneConnectivity.lean` | **The Cayley plane is `7`-connected** (`subsingleton_pi_cayleyPlane`): a loop is moved off a point of the chart `𝕆²`, and the plane without a point contracts to a line, an `S⁸` |
| `OrbitStep.lean` | One step down a chain of stabilizers: if a subgroup acts transitively on an `n`-connected subset, with a local section, the stabilizer of a point has the same `πᵢ` for `1 ≤ i < n` |
| `F4LowHomotopy.lean` | **`π₁(F₄) = π₂(F₄) = 0`, `π₃(F₄) ≅ ℤ`, `π₄(F₄) = π₅(F₄) = 0`**: down the chain of the stabilizers in `F₄`, acting on `𝕆P²`, `S⁸`, `S⁷` and `S⁷`, to `G₂`, so `πᵢ(F₄) ≅ πᵢ(G₂)` for `i ≤ 5` (`nonempty_f4Pi_addEquiv_g2Pi`). The groups in between are not identified as `Spin(9)`, `Spin(8)`, `Spin(7)` |
| `DegreeFive.lean` | `π₅` of `SO(3)`, `SO(4)`, `SO(5)` and `Sp(2)` (`ℤ/2`, `(ℤ/2)²`, `ℤ/2`, `ℤ/2`) **given `π₅(S³) ≠ 0`**, the open piece of the second stem: through `soPi_three`, `soPi_four`, `spPi_low` and the double cover `Sp(2) → SO(5)`; each of the four atlas cells is one line once that piece is proved |
| `ClassicalGroups.lean` | `SU(n)`, `SO(n)`, `Sp(n)` as topological groups of matrices, and their homotopy groups; the block embeddings `B ↦ diag(1, B)` of the unitary and the special unitary groups over `K = ℝ, ℂ, ℍ` (`unitaryBlock`, `specialUnitaryBlock`) and their connectivity, `m + 2 ≤ d (n + 1)` with `d = dim_ℝ K`, from the first-column fibration proved once in `ForTauCeti/Topology/Algebra/Matrix/`; `soBlock`, `suBlock`, `spBlock` are the three instances |
| `ClassicalGroupsEval.lean` | The evaluation maps `A ↦ A e₀` (the first column) from them to the spheres, defined once over `K` (`unitaryEvalMap`, `specialUnitaryEvalMap`); `U(1) → S(K)` and `SU(2) → S(K²)` are bijective |
| `TopologicalGroupPi.lean` | The homotopy groups of an H-space at its unit are commutative, the fundamental group included (Eckmann–Hilton with the pointwise product of loops); as an instance for a topological group at `1` |
| `ClassicalGroupsValues.lean` | `SO(2)` is `S¹`, `SU(2)` and `Sp(1)` are `S³`; `SO(n) ≅ S^{n-1} × SO(n-1)` for `n = 4, 8`; `πᵢ(G(n)) ≅ πᵢ(G(n+1))` in the stable range, `π₃(SU(n))`, `π₂(SO(n))` |
| `ClassicalStableGroups.lean` | The stable groups `SU`, `SO`, `Sp` (row `n = ∞`) as colimits of `πᵢ(G(n))` along the block embeddings; one stabilization theorem for a tower whose maps are as connected as fibre inclusions of sphere bundles (`stablePi_ι_bijective_of_isNConnected`), the unitary and special unitary towers over `K` (`unitaryStab`, `specialUnitaryStab`), and `stabSU`, `stabSO`, `stabSp` as their instances |
| `BottMap.lean` | **`π₄(SU(3)) = 0`**: the Bott map `ΣS²ⁿ⁻¹ → SU(n)`, `(v, t) ↦ R_v(2πt) R_b(2πt)⁻¹` with `R_v(θ)` the rotation of the line of `v` (`bott`, `bottLift`); for `n = 2` it is a homeomorphism `ΣS² ≃ SU(2)` (`bottSHomeomorph`, the fibres and the surjectivity computed on `2 × 2` matrices, no degree), and the block embedding carries it to the Bott map of `SU(3)` on the equator `S³ ⊂ S⁵` (`suBlock_bott`); so the suspended Hopf map dies in `SU(3)` because `π₃(S⁵) = 0` (`subsingleton_suPi_three_four`), and `π₄(SU(n)) = 0` for `n ≥ 3` (`suPi_four`). One degree up, `π₅(SU(2)) → π₅(SU(3))` is zero (`map_suBlock_five`; the suspension `π₄(S²) → π₅(S³)` is onto and `π₄(S⁵) = 0`), so by the exact sequence of `SU(2) → SU(3) → S⁵` the group `π₅(SU(3))` is the kernel of `π₅(S⁵) → π₄(SU(2))`, a subgroup of `ℤ` that contains `2ℤ`: `π₅(SU(n)) ≅ ℤ` for `n ≥ 3` (`nonempty_suPi_three_five`, `suPi_five`) |
| `RealificationSix.lean` | **`π₄(SO(6)) = 0`**: the realification `SU(3) → SO(6)` (`RealSix.realSO`), and the square `Sp(1) → Sp(2) → SO(5) → SO(6)` = `Sp(1) → SU(2) → SU(3) → SO(6)` (`soBlock_rotSO_spBlock`): the covering of `SpinFive.lean` sends `diag(1, a)` to `q ↦ q ā` on `ℍ = ℂ ⊕ ℂ j`, a matrix of `SU(2)`. The first composite is onto on `π₄`, the second passes through `π₄(SU(3)) = 0` (`subsingleton_soPi_six_four`); `π₄(SO(n)) = 0` for `n ≥ 6` (`soPi_degree_four`). In degree 5 the same square makes `π₅(SO(5)) → π₅(SO(6))` zero (`map_soBlock_five`), and the exact sequence of `SO(5) → SO(6) → S⁵` gives `π₅(SO(6)) ≅ ℤ` (`nonempty_soPi_six_five`) |
| `CharacteristicMapSix.lean` | **`π₅(SO(n)) = 0` for `n ≥ 7`**: the characteristic map `T : S⁵ → SO(6)`, `x ↦ r_x r_w` (two reflections), of the bundle `SO(7) → S⁶`. Its classes are boundaries of `SO(6) → SO(7) → S⁶`, so they die in `SO(7)`; and it is onto `π₅(SO(6)) ≅ ℤ`, because the first column `SO(6) → S⁵` is injective on `π₅` with image in the squares, and the first column of `T` is `x ↦ r_x(e₀)`, of degree `±2` (`surjective_map_characteristicMap_six`). So `π₅(SO(7)) = 0` (`subsingleton_soPi_seven_five`) and, by stability, `π₅(SO(n)) = 0` for `n ≥ 7` (`soPi_degree_five`). The general statements are in `ForTauCeti/`: the boundary of the cone loop for every `n` (written over `ℝ`, `ℂ`, `ℍ`; over `ℂ` and `ℍ` both sides are trivial, so it has content over `ℝ` only), and over `ℝ` the degree `1 + (-1)ᵐ` up to sign, and the boundary of a generator is the characteristic map of a generator for every `m ≥ 3` (`exists_generators_boundary_eq_map_characteristicMap`) |
| `SpinCover.lean` | **The atlas map `spin_cover_sp`**: the coverings `Sp(1) → SO(3)` (TauCeti's conjugation by unit quaternions, on `1 × 1` matrices) and `Sp(2) → SO(5)` (`SpinFive.lean`) as one map `SpinCover.map n m h`, and the homomorphism `spinCoverSp n m i h` of `πᵢ`, bijective for `i ≥ 2` (`spinCoverSp_bijective`). Proves the map rule `spin_cover_sp_iso` |
| `SpinSix.lean` | **The map `SU(4) → SO(6)`** of the atlas map `spin_cover_su`: `SU(4)` acts on the antisymmetric `4 × 4` complex matrices, `Λ²ℂ⁴`, by `Z ↦ A Z Aᵀ`; the action preserves the Pfaffian (`det A = 1`) and `Z Z*` (`A` unitary), so the real form on which the Pfaffian is the square of the norm, a Euclidean `ℝ⁶` (`vecMat_conjLin`); the matrix of the action is a rotation (`rotSO : SU(4) →* SO(6)`, the determinant by the connectedness of `SU(4)`). The kernel is inside `±1` (`eq_one_or_neg_one_of_rot_eq_one`), every rotation is reached (`X Y* / (|x||y|)` is in `SU(4)` and acts as the product of two reflections, `rot_pairMat`), so it is a covering map (`isCoveringMap_rotSO`); `spinCoverSU n m i h` is the homomorphism of `πᵢ`, bijective for `i ≥ 2` (`spinCoverSU_bijective`), which is the map rule `spin_cover_su_iso` (its generated statement is not written yet) |
| `SpinFive.lean` | **The covering `Sp(2) → SO(5)`**: `Sp(2)` acts by conjugation on the Hermitian `2 × 2` quaternion matrices of trace zero, a Euclidean `ℝ⁵` (`rotSO`); the kernel is `±1`, every rotation is reached (unit vectors act as minus reflections, and pairs of reflections generate `SO(5)`), so it is a covering map (`isCoveringMap_rotSO`) and `πᵢ(SO(5)) ≅ πᵢ(Sp(2))` for `i ≥ 2` (`soPi_five`); `π₃(SO(n)) ≅ ℤ` for `n ≥ 5`, `π₄(SO(5)) ≅ ℤ/2` |
| `JHomomorphism.lean` | The J-homomorphism `πᵢ(SO(n)) → πᵢ₊ₙ(Sⁿ)` |
| `JStable.lean` | The two rules of `J` in the stable range (`j_stable_injective`, `j_stable_surjective`), reduced to two named hypotheses: the stable `J` (`StableJ`, G. W. Whitehead: `J` commutes with suspension up to sign) and Adams' theorem on its image (`AdamsImageOfJ`). Proved: in the stable range `J` on `SO(n)` is one-to-one, or onto, exactly when the stable `J` is |
| `JSuspension.lean` | Towards the stable `J`: the loop-space shift `πₘ₊₁(Ωⁿ X) ≅ πₘ₊₁₊ₙ(X)` of `jHom` on representatives and the suspension of spheres; `J` of a family of cube loops (`familyJ`); the suspension `E ∘ Jₙ` is `J` of the suspended family `A ↦ σ(A · qₙ, ·)` |
| `JSuspensionHomotopy.lean` | Towards the stable `J`: the suspension commutes with `J`, `E ∘ Jₙ = Jₙ₊₁ ∘ (A ↦ diag(1, A))`, with no sign (`sphereSuspensionHom_jHomSucc_eq`); on the way, `J` of homotopic families agree, `J` is natural in the group, conjugation is trivial on `πᵢ(SO(n))`, and the homotopy from the suspended family to the family one dimension up |
| `JStableHom.lean` | The stable `J` exists: the hypothesis `StableJ` of `JStable.lean` is constructed (`stableJ`, sign `+1`), so the two rules of `J` in the stable range rest on Adams' theorem alone (`injective_jHom_of_adamsImageOfJ`, `surjective_jHom_of_adamsImageOfJ`) |

### `Theory/Realization/`: Realizations

From motivic spaces to spaces and to `C₂`-spaces: complex points, singular complexes, the maps on homotopy groups and their compatibility with the suspensions.

| File | What it is |
|---|---|
| `ComplexPoints.lean` | Distinguished squares on complex and real points |
| `ComplexRealization.lean` | The loop of complex units and the circle |
| `MappingPresheaf.lean` | The mapping presheaf of a realization functor is motivically fibrant |
| `NisnevichHomotopy.lean` | The double mapping cylinder of a topological Nisnevich square |
| `PointsRealization.lean` | The points functor is a realization functor |
| `RealizationLoops.lean` | Loops in `𝔾ₘ` of the mapping presheaf of a realization functor |
| `RealizationMaps.lean` | Complex, real and `C₂`-equivariant realization on homotopy groups of motivic spheres |
| `ComplexRealizationSet.lean` | Complex realization `π_{a,b}(S^{p,q})(ℂ) → π_a(S^p)` out of the sheaf of sets, for every `a ≥ b`: in degree 0 through the derived `𝔾ₘ`-loops of `Map(T(-), S^p)` and `π_0` of a singular simplicial set as path components |
| `GroupRealization.lean` | Complex realization of the motivic space of a group-valued functor `G`: the map `π_{a,b}(G)(ℂ) → π_a(K)` for a continuous map `G(ℂ) → K` |
| `CompactRetraction.lean` | `SLₙ(ℂ) → SU(n)` and `Sp₂ₙ(ℂ) → Sp(n)`, the unitary factor of the polar decomposition |
| `OrthogonalRetraction.lean` | The unitary factor of a complex orthogonal matrix is real |
| `SpinRetraction.lean` | `Spinₙ(ℂ) → SO(n)`, through the complex orthogonal matrices |
| `G2Retraction.lean` | The complex points of the split `G₂` go to the compact `G₂`: the unitary factor of an automorphism of the split octonions is an automorphism of the division octonions |
| `RealizationPairing.lean` | Suspension pairings on the mapping presheaves of a realization functor |
| `RealizationPi.lean` | The motivic homotopy presheaves under a realization functor |
| `RealizationSuspension.lean` | The two motivic suspensions under a realization functor |
| `SingularLoops.lean` | The simplicial loop isomorphism of a singular simplicial set, on cubes |
| `SingularPointed.lean` | Based paths in the singular simplicial set of a pointed space |
| `SingularSmash.lean` | Maps from smash products and from the circle to singular simplicial sets |
| `SphereRealization.lean` | The map from the motivic spheres to the points of the spheres |
| `SphereSuspension.lean` | The suspensions of the motivic spheres under a realization functor |
| `SphereValue.lean` | The class of a motivic sphere on the points, as a class of a sphere: the one map behind the unstable and the stable realization maps, for an order of the coordinates of the cube and of the sphere; the two suspensions without a sign |
| `StableC2Realization.lean` | Stable `C₂`-equivariant realization |
| `StableRealization.lean` | Stable complex realization |
| `SpectrumRealization.lean` | The motivic spectrum of a spectrum of spaces: what Betti realization has as its right adjoint |
| `TwoCircleHomotopy.lean` | Homotopy groups of spectra suspended by two circles, the C₂ sphere and its stems |
| `CompletedRealization.lean` | Betti realization of the completed motivic sphere, over ℂ and over ℝ |
| `EqLoopsEval.lean` | Iterated loops as maps on cubes and on representation spheres |
| `EquivariantDescent.lean` | The double mapping cylinder with an involution |
| `BettiPoints.lean` | The first step of the Betti realization `SH(ℝ) ⥤ SH(C₂)` (decision 38 (a)): a smooth real scheme `U` goes to its complex points with conjugation, a topological `C₂`-space, and to `Fix(Sing U(ℂ))`, the system of fixed points of its singular complex on the orbit category (`ForMathlib/CategoryTheory/Action/FixedPoints.lean`); its values at `C₂/e` and `C₂/C₂`; products and the point of the site (the fibre product over the base), which the Betti points and the generator preserve. The left Kan extension is in `BettiRealization.lean` |
| `BettiRealization.lean` | The second step of the Betti realization (R2): the realization `SPsh(Sm/ℝ) ⥤ (C₂-orbits)ᵒᵖ ⥤ SSet`, the left Kan extension of `(U, [n]) ↦ Δ[n] ⊗ Fix(Sing U(ℂ))` along the Yoneda embedding of the small model of `Sm/ℝ × Δ`; its right adjoint `Y ↦ (U ↦ Map(A U, Y))`; it preserves colimits; `Re(K ⊗ y U) ≅ K ⊗ A U`, naturally in `K`. Also the simplicial set of maps `Map(X, Y)` (`simplicialMaps`) of simplicial presheaves on a small category, right adjoint to `K ↦ K ⊗ X`. R3, first part: the realization preserves binary products and the point (`Re(X × Y) ≅ Re X × Re Y`, `Re(*) ≅ *`), by testing on representables (`ForMathlib/CategoryTheory/Limits/PresheafProdComparison.lean`) and `Re(y W ⊠ K) ≅ K ⊗ A W`. Pointed spaces and the smash product, `𝔾ₘ ↦ S^σ`, spectra and the descent to `SH` are not here |
| `GmPoints.lean` | The points of `𝔾ₘ` over a field are its units |
| `StableEval.lean` | Iterated loops of representation spheres as maps on cubes, and suspensions |

### `Theory/Simplicial/`: Pointed simplicial sets, loops and mapping objects

Simplicial sets and pointed simplicial sets with nothing motivic, equivariant or stable in them:
the pointed circle, paths and loops, mapping objects in a category over simplicial sets, the singular simplicial set of a path space, and the
Bousfield–Kan completion. Every other folder may import this one; it imports none of them.

| File | What it is |
|---|---|
| `PointedZero.lean` | Pointed simplicial sets: zero maps and vertices |
| `PointedCircle.lean` | The simplicial circle and the simplicial spheres, in every universe |
| `PointedPaths.lean` | The path fibration of a pointed Kan complex, and `π_{n+1}(Map_*(S¹, K)) ⟶ π_{n+2}(K)` |
| `PointedLoops.lean` | Based maps from the circle are the loops: `π_{n+1}(Map_*(S¹, K)) ≃ π_{n+2}(K)` |
| `PointedLoopsZero.lean` | The same in degree zero, as pointed sets: `π_0(Map_*(S¹, K)) ≃ π_1(K)`, naturally in `K` |
| `PointedLoopsExchange.lean` | The exchange `[K, [L, X]] ⟶ [L, [K, X]]` of internal homs in a braided monoidal closed category, and with the boundary of the interval for pointed simplicial sets |
| `MappingPath.lean` | The mapping path fibration of a weak homotopy equivalence |
| `WeakEquivalencePi.lean` | Weak homotopy equivalences of Kan complexes are injective on homotopy groups |
| `WeakEquivalenceBijective.lean` | Weak homotopy equivalences of Kan complexes are bijective on homotopy groups, in every degree |
| `CodiscreteLine.lean` | The simplicial set of all maps `[n] → ℤ`, and the subcomplex of the line, both contractible |
| `CircleClassifying.lean` | The simplicial abelian group `Bℤ`, its cover, and the anodyne map `S¹ ⟶ Bℤ` |
| `MappingObject.lean` | Simplicial mapping objects in a closed category over simplicial sets |
| `DiscreteSSet.lean` | Discrete simplicial sets, and when a retraction onto one is a trivial fibration |
| `SingularPath.lean` | The singular simplicial set of a path space |
| `CircleSmash.lean` | Maps out of `(S¹ ∧ X) ∧ W` |
| `BousfieldKan.lean` | The Bousfield–Kan completion of a space, and the `ℓ`-completed spheres |

### `Theory/Presheaf/`: The frame of fibrant simplicial presheaves

What the motivic spaces and the $C_2$-spaces have in common (decision 37 of `research/lean-plan.md`): simplicial presheaves on a category
with small representatives, made fibrant by the small object argument for a small set of maps closed under a shift. `motivicFrame` and
`C2SPsh.frame` are its two instances.

| File | What it is |
|---|---|
| `SPshFrame.lean` | A frame for fibrant simplicial presheaves: generating maps with the horns at the representatives, `J` closed under the left adjoint of a shift, the fibrant replacement, fibrant presheaves objectwise Kan and their shifts fibrant |
| `SPshCotensor.lean` | Cotensors of fibrant simplicial presheaves by simplicial sets: the corner map of a cotensor by a monomorphism keeps the right lifting property against `J` |
| `SPshPointed.lean` | The pointed layer of the frame: base points, the fibrant replacement of a pointed space with `X ⟶ R X` and on maps, fibrant pointed spaces, extensions over the replacement |
| `SPshMaps.lean` | Pointed mapping spaces and homotopy fibres in the frame: `Map_*(K, -)`, the homotopy fibre of a map of pointed spaces, both fibrant for fibrant spaces by the cotensor theorem; simplicial loops |
| `SPshHomotopy.lean` | Pointed homotopies `Δ[1]₊ ∧ A ⟶ W` in the frame: based maps from `L` and homotopy fibres keep them; pointed-homotopic maps agree on homotopy groups; two extensions to the fibrant replacement that agree on `X` are pointed homotopic |
| `SPshCylinder.lean` | The cylinder `Δ[1]₊` contracts to an end (`max`), smashing keeps pointed homotopies, and a pointed homotopy on `X` extends to the fibrant replacement `R X`: the frame part of "homotopic maps of spectra are equal in the stable category", for the motivic and the `C₂` spectra |
| `SPshPlus.lean` | Representable presheaves with a disjoint base point: an edge of `W(U)` is a pointed homotopy of maps `(y U)₊ ⟶ W` (`ptHomotopyOfEdge`), and pointed homotopies pass through the adjunction of `K ∧ -` and `Map_*(K, -)` |
| `SPshStableFrame.lean` | The stable frame of pointed simplicial presheaves on any site, shared by `SH(S)` and `SH(C₂)`: `Δ[1]₊` as an interval (`SPshFrame.cylinderInterval`), the frame of homotopy data whose homotopy objects do not see pointed homotopies (`SPshFrame.stableFrame`), a homotopy of spectra as a pointed homotopy on every level, and pointed-homotopic maps have pointed-homotopic fibrant replacements; the general layer is `ForMathlib/CategoryTheory/SequentialSpectrumFrame.lean` |
| `SPshLoopsExchange.lean` | The exchange of the loops with a homotopy fibre for pointed spaces in the frame: `hofib (Map_*(K, f)) ⟶ Map_*(K, hofib f)` (`SPshFrame.loopsExchange`) |

### `Theory/Stable/Motivic/`: Motivic spectra and completions

Motivic spectra, `SH(S)` as the first instance of the common layer of `ForMathlib/CategoryTheory/SequentialSpectrum*.lean`, the completion of a
motivic spectrum by its universal property, `η`, the effective covers.

| File | What it is |
|---|---|
| `EffectiveCover.lean` | The effective cover `f₀ E` of a motivic spectrum |
| `VeryEffectiveCover.lean` | The very effective cover of a motivic spectrum, for `𝐤𝐪` |
| `MotivicSpectrum.lean` | Motivic spectra, their homotopy sheaves, the sphere spectrum, and `SH(S)`, as the first instance of the stable frame of `ForMathlib/CategoryTheory/SequentialSpectrumFrame.lean` (`MotSpectrumOn.stableFrame`, with `homotopyData`, the left strength of the `ℙ¹`-suspension and the cylinder `Δ[1]₊`); pointed-homotopic maps induce the same maps of the presheaves `π_{n+1+w,w}` (`motivicPiPresheafMap_eq_of_ptHomotopy`) |
| `MotivicSpectrumHomotopy.lean` | Deprecated names of the cylinder layer of `SH(S)` (`MotSpectrumOn.Homotopy`, `Homotopy.toSH_map_eq`, `cylinderOf`, …); homotopic maps of motivic spectra are equal in `SH(S)` by `SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq` for `MotSpectrumOn.stableFrame` |
| `MotivicCompletion.lean` | **The completed motivic sphere, by its universal property**: the general completion of a stable frame (`ForMathlib/CategoryTheory/SequentialSpectrumCompletion.lean`) for `MotSpectrumOn.stableFrame`, and the motivic properties of objects of `SH(S)`: `η` acts invertibly (`SH.IsEtaPeriodic`), or `ℓ` or `η` does (`SH.isCompleteAtPrimeEta_iff`: complete for both). `SphereCompletionAt k P`, with the cases `SphereCompletion k ℓ`, `SphereCompletionAtEta k`, `SphereCompletionAtPrimeEta k ℓ`, and the homotopy sheaf `CompletedStablePi k C s w`. No construction: that a completion exists is not proved |
| `StableEta.lean` | **`η` on the homotopy sheaves of a motivic spectrum**, `π_{s,w}(E) ⟶ π_{s+1,w+1}(E)`: on the terms of the colimit the suspension followed by the unstable `η` of `EtaMotivic.lean` (`MotSpectrumOn.stablePiEta`, `ι_stablePiEtaApp`), natural in the spectrum, and on `SH(S)` (`SH.stablePiEta`); `SH.IsEtaPeriodic`: `η` acts invertibly. That `η` is the multiplication by the Hopf map is not formalized |
| `EtaPeriodicComparison.lean` | **The two `η`-periodic homotopy sheaves of the sphere agree**: `SH.etaColimPi E s w`, the colimit `colim_j π_{s+j,w+j}(E)` along `η` for an object of `SH(S)`, and `etaPeriodicPiToEtaColimPi`, the map from `etaPeriodicPi` (the diagonal of unstable sheaves) to it, is an isomorphism (`isIso_etaPeriodicPiToEtaColimPi`), by cofinality of the diagonal in the double sequence of suspensions and unstable `η`s (`MotSpectrumOn.etaDouble`, for every spectrum; `colimitDiagUncurryIso`, for every filtered category) |
| `SpectrumColimits.lean` | Colimits of motivic spectra and free spectra |

### `Theory/Stable/Classical/`: Classical spectra

Spectra of based topological spaces, the third instance of the common layer; connective K-theory and the `K(1)`-local sphere.

| File | What it is |
|---|---|
| `ClassicalSpectrum.lean` | Sequential spectra of based spaces for TauCeti's reduced suspension, their homotopy groups `Pi E k` for every integer `k`, and the stable homotopy category `SH`; the homotopy groups of the sphere spectrum are the stable stems (`stemToSphere_bijective`) |
| `ConnectiveK.lean` | The connective K-theory spectra `ko` and `ku`, by star homomorphisms `C(Sⁿ, ℝ) → Mₙ` (Segal's labelled orthogonal lines); the maps from the stable stems `unitKo`, `unitKu`, and complexification. No homotopy group is computed |
| `KOneLocal.lean` | The Bott map `S² × U(N) → U(2N)`, the periodic spectrum `KU ∨ ΣKU`, coefficients modulo `p` by maps from a Moore space, and the localization of the sphere at `K(1)` by its universal property (`KOneLocalSphere`); its homotopy groups and the map from the stable stems do not depend on the choice (`KOneLocalSphere.piEquiv_unit`). That a localization exists is not proved |

### `Theory/Stable/C2/`: $C_2$-spaces and $C_2$-spectra

$C_2$-spaces as presheaves on the orbit category, $C_2$-spectra and `SH(C₂)`, the second instance of the common layer; the completion at `p`.

| File | What it is |
|---|---|
| `C2Spectrum.lean` | `C₂`-spaces as presheaves of pointed simplicial sets on the orbit category of `C₂` (decision 34; `ForMathlib/CategoryTheory/Action/OrbitCategory.lean`), the sign sphere `S^σ` as the unreduced suspension of the free orbit, the `ρ`-suspension, `C₂`-spectra and the sphere spectrum: the definitions for `SH(C₂)` as the second instance of the stable homotopy category of `ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`. The homotopy groups and `SH(C₂)` itself are in `C2HomotopyData.lean`; the relation to the topological `C₂`-spaces of `Theory/Equivariant/` is a remark, not a theorem |
| `C2Fibrant.lean` | The fibrant replacement of `C₂`-spaces, by the small object argument for the horn inclusions at the representables of the orbit category (`C2SPsh.J`), with Kan complexes as values; pointed (`C2Space.fibrantReplacement`, `X ⟶ R X` natural) |
| `C2Loops.lean` | The `σ`-loops `Ω^σ Z` of a `C₂`-space: the homotopy fibre of the restriction `Z ⟶ Z^{y(C₂/e)}` along `y(C₂/e) ⟶ *`, fibrant when `Z` is, with its projection, lifts and maps |
| `C2Suspension.lean` | The map `R X ⟶ Ω Ω^σ R Y` of a map `S^ρ ∧ X ⟶ Y`: the adjunction `(C₂/e)₊ ∧ - ⊣ (-)^{y(C₂/e)}` on maps, the adjoint `A ⟶ Ω^σ Z` of a map `A ∧ S^σ ⟶ Z`, and its extension to the fibrant replacement |
| `C2LoopsHomotopy.lean` | Pointed homotopies through `Ω^σ`: the counit `(C₂/e)₊ ∧ Z^{y(C₂/e)} ⟶ Z`, maps out of `E ∧ A^{y(C₂/e)}`, and a pointed homotopy of maps `A ⟶ W` gives one of `Ω^σ A ⟶ Ω^σ W` |
| `C2HomotopyData.lean` | The homotopy data of `C₂`-spectra and `SH(C₂)`, the second instance of the stable frame: `π_{m+1+w,w}` at `C₂/C₂` through sorted loops `(Ω Ω^σ)^k`, the suspension maps along `S^ρ ∧ X ⟶ Y` and their naturality (by pointed homotopies), pointed-homotopic maps agree on `π_{m+1+w,w}`, the frame `C2Spectrum.stableFrame` and with it `SH(C₂)`, its groups `π_{s,w}` and its sphere |
| `C2Completion.lean` | The completion at `p` in `SH(C₂)` by its universal property: the general completion of a stable frame for `C2Spectrum.stableFrame`, the completed sphere `𝟙^∧_p` (`C2SphereCompletion p`) and its groups (`C2CompletedStablePi`); existence and the realization of a completed sphere are not here |
| `C2SpectrumHomotopy.lean` | Deprecated names of the cylinder layer of `SH(C₂)` (`C2Spectrum.Homotopy`, `Homotopy.toSH_map_eq`, `cylinderOf`, …); homotopic maps of `C₂`-spectra are equal in `SH(C₂)` by `SequentialSpectrum.StableFrame.Homotopy.toStable_map_eq` for `C2Spectrum.stableFrame` |
| `C2Homotopy.lean` | `π^{C₂}_{n+1,0}(X)`: the homotopy groups of the fixed points of the fibrant replacement of a `C₂`-space, a functor to groups (`C2Space.piFixed`); the other bidegrees need the `σ`-loops, not yet here |

### `Theory/Motivic/`: Motivic spaces and homotopy sheaves

V4 in the rows on `𝔾ₘ^{∧q}` is a route of `research/lean-plan.md` §3.6.

| File | What it is |
|---|---|
| `BaseSections.lean` | The sections over the base of a Nisnevich sheafification |
| `EtaMotivic.lean` | Multiplication by `η`, and the homotopy sheaves of the `η`-periodic sphere |
| `GmLaurent.lean` | Invertible functions on `𝔾ₘ × V`, `𝔾ₘ × 𝔾ₘ × V` and `𝔸¹ × V`, by Laurent polynomials |
| `Contraction.lean` | The contraction `F₋₁(U) = ker (F(𝔾ₘ × U) → F(U))` of a Nisnevich sheaf of abelian groups, as a functor, and its iterates |
| `GraysonComplex.lean` | Finitely generated projective modules with `w` commuting automorphisms, as idempotent matrices; Grayson's groups and complexes, and the sheaves and groups of motivic cohomology with coefficients `ℤ` and `ℤ/ℓ`. That they are Suslin–Voevodsky's is a theorem of Suslin, not proved |
| `GmSmashFree.lean` | The pointed sheaf of sets `𝔾ₘ^{∧ n}` and the free strongly `𝔸¹`-invariant sheaf of groups on it, by the universal property; the nilpotence class and the abelianization of a sheaf of groups |
| `GmProduct.lean` | The functor `𝔾ₘ × -` on the site of smooth separated schemes of finite type |
| `GmSheaf.lean` | The sheaf `𝔾ₘ` on smooth schemes |
| `LaurentUnits.lean` | Units of Laurent polynomial rings over a reduced ring |
| `MotivicCotensor.lean` | Cotensors of motivically fibrant spaces by simplicial sets |
| `MotivicDiscrete.lean` | Discrete spaces that satisfy descent and `𝔸¹`-invariance are motivically fibrant |
| `MotivicDiscreteLoops.lean` | The homotopy groups of such a space: zero in positive degrees, the `𝔾ₘ`-loops of its points in degree `0` |
| `MotivicFibrant.lean` | The maps whose injective objects are the motivically fibrant spaces |
| `MotivicFibrantCriterion.lean` | A criterion for motivic fibrancy |
| `MotivicGm.lean` | `𝔾ₘ` is a local discrete space, so motivically fibrant |
| `GmSmash.lean` | The smash powers `𝔾ₘ^{∧q}`: discrete, the sphere `S^{q,q}`, vertices the classes of `q`-tuples of units (the base point when an entry is `1`); the first step of V4 |
| `OneLocus.lean` | The locus where a function is locally `1`: open, pulled back, multiplicative; clopen on a scheme smooth over a field (open irreducible components, TauCeti) |
| `GmSmashModel.lean` | The local model `Q_q` of `𝔾ₘ^{∧q}` (V4, step 1): tuples of units taken component by component, a presheaf of sets with base point, and the section of a tuple of units |
| `GmSmashSheaf.lean` | `Q_q` is a Nisnevich sheaf (V4, step 1): a point on the empty scheme, pullback squares from distinguished squares; clopens and units glue, open maps pull the locus back exactly |
| `GmSmashCompare.lean` | The comparison map `𝔾ₘ^{∧q} → Q_q` on vertices (V4, step 1): natural and pointed, a map of presheaves of sets; over a connected smooth scheme a bijection |
| `GmSmashLocalIso.lean` | `𝔾ₘ^{∧q}` and `Q_q` have the same Nisnevich sheaf (V4, step 1): the comparison map is locally injective and locally surjective on the affine smooth schemes, covers by finitely many clopen parts refined by affine opens |
| `GmSmashAffineLine.lean` | `Q_q` is `𝔸¹`-invariant (V4, step 2): idempotent polynomials over a reduced ring are constant, so clopen parts of `𝔸¹ × X` are pulled back from `X`, as units are |
| `GmSmashSpace.lean` | `Q_q` as a pointed space that is local and discrete (V4, step 3): motivically fibrant, its homotopy groups in positive simplicial degree vanish |
| `LocallyConstantSheaf.lean` | Locally constant functions on smooth schemes over a field: they glue, are `𝔸¹`-invariant and extend from `U ×_X V` to `V` (`H¹_Nis = 0`, V5, step 1); the constant sheaf as a discrete motivic space |
| `GmClopen.lean` | A locally constant function on `𝔾ₘ × V` is determined by its restriction to the unit section |
| `MotivicFlasque.lean` | A second criterion for motivic fibrancy: strict pullbacks along Kan fibrations for distinguished squares, and `𝔸¹`-invariance |
| `ConstantKan.lean` | The locally constant functions with values in a Kan complex are motivically fibrant, over a field; restriction along the unit section of `𝔾ₘ × V` is an isomorphism on them |
| `CircleModel.lean` | The sheaf `C(-, Bℤ)` has no homotopy groups above `π₁` |
| `MotivicTrivialFibration.lean` | The generating maps of the motivic model lift against objectwise trivial fibrations |
| `MotivicWeakComparison.lean` | Two maps out of a fibrant replacement `R` of `A` that agree on `A`: if one is an objectwise weak equivalence, so is the other |
| `A1EquivNontrivial.lean` | `bijective_of_isA1Equiv`: an A¹-equivalence between A¹-invariant sheaves of sets is bijective on points; so `𝔾ₘ` is not A¹-equivalent to the point, for example over `Spec ℤ` (`not_a1Contr_gm_int`), and `IsA1Equiv` is not true of every map |
| `A1PiEquivalence.lean` | A map of pointed spaces that is an A¹-equivalence induces isomorphisms of all motivic homotopy sheaves, of sets and of groups |
| `MotivicLeftProper.lean` | A¹-equivalences: the map to the fibrant replacement, objectwise weak equivalences, pushouts along monomorphisms, and the gluing lemma for pushouts |
| `MotivicExcision.lean` | Zariski excision: for two open subschemes that cover, the maps from the homotopy pushout and from the strict pushout to the scheme, and the map of cofibres, are A¹-equivalences |
| `MotivicFibrantCoproduct.lean` | A motivically fibrant presheaf takes finite disjoint unions to products, up to weak equivalence |
| `AffinePoints.lean` | Maps to basic opens, affine spaces and `𝔾ₘ × 𝔾ₘ`, written by coordinates |
| `MotivicMayerVietoris.lean` | The boundary, exactness at the corner and gluing of the Mayer–Vietoris sequence of a distinguished square, for the homotopy groups of the values of a presheaf that satisfies descent for it |
| `SteinbergRelation.lean` | The Steinberg relation for a presheaf of groups, from Mayer–Vietoris for two opens and invariance under `𝔸¹` |
| `MotivicSteinberg.lean` | **The Steinberg relation** for every pointed motivically fibrant space `Z` over a quasi-compact separated base: a class in `π_{n+1}(Z(𝔾ₘ × 𝔾ₘ))` that is trivial on both axes is trivial at `(a, b)` with `a + b = 1` (`MotSpaceFtOn.steinbergRelation`; [`research/steinberg-relation.md`](../research/steinberg-relation.md)) |
| `MotivicSteinbergNull.lean` | **The suspended Steinberg map is null**: `S¹ ∧ (𝔸¹ ∖ {0,1})₊ ⟶ S¹ ∧ 𝔾ₘ ∧ 𝔾ₘ`, `a ↦ a ∧ (1 − a)`, is pointed homotopic to the constant map in the fibrant replacement (`isNull_circle_steinbergMap`), and `[a][1 − a] = 0` in its `π₁` (`symbol_eq_one`), over every quasi-compact separated base |
| `ComponentsPresheaf.lean` | The product `V ↦ ∏_c R(V_c)` over the connected components, over a field |
| `SphereContraction.lean` | The contractions of the homotopy sheaves of the simplicial spheres vanish: a constant space is compared with the locally constant functions into a Kan complex |
| `CircleContraction.lean` | The simplicial circle has no motivic homotopy sheaves above `π₁` |
| `GmSmashContraction.lean` | The spheres `S^{q,q} = 𝔾ₘ^{∧q}` have no motivic homotopy sheaves in positive simplicial degree: a space is compared with a fibrant presheaf that agrees with it over connected schemes |
| `GmSmashFibration.lean` | The fibrant replacement of a space maps to a fibrant presheaf with discrete values by an objectwise trivial fibration, if the two agree over connected schemes |
| `GmSmashFaces.lean` | A section of the local model of `𝔾ₘ^{∧q}` over `𝔾ₘ^b × V` that is the base point on each unit section is the base point, for `b > q` |
| `GmSmashWeights.lean` | `π_{b,b}(S^{q,q})` is a point for `b > q` |
| `MotivicHomotopy.lean` | The motivic homotopy sheaves `π_{a,b}`, for `a ≥ b + 1` |
| `MotivicExceptional.lean` | The split simply connected `F₄`, `E₆`, `E₇`, `E₈` as functors on rings, from TauCeti's Chevalley group schemes over `ℤ`; the torus, and the centre and perfectness of the subgroup generated by the root subgroups, as checks; not proved: smoothness, and that this subgroup is everything over a field |
| `MotivicHomotopySet.lean` | The motivic homotopy sheaves `π_{a,b}` as sheaves of sets, for `a ≥ b` |
| `MotivicLiftUnique.lean` | The suspension map does not depend on the chosen extension |
| `MotivicGroups.lean` | The split group `G₂` as a functor on rings, and `Sp₂ = SL₂` as motivic spaces; the spaces of `SLₙ`, `Spₙ` and `G₂` for the statements are in `Interface/MotivicGroups.lean` |
| `MotivicLoops.lean` | Loop objects of motivically fibrant pointed spaces |
| `MotivicLoopsPi.lean` | The homotopy groups of `Ω^{2,1} Z` |
| `MotivicNaturality.lean` | The homotopy sheaves are functorial, and the suspension map is natural |
| `MotivicPoint.lean` | A first value: the homotopy sheaves of the point are trivial |
| `MotivicSpace.lean` | Motivic spaces and motivic spheres |
| `MotivicSpin.lean` | The split `Spinₙ` as a functor on rings, inside the units of the Clifford algebra of the split form; not proved: that it is the simply connected Chevalley group scheme |
| `MotivicSpinStable.lean` | The stable split `Spin`, the colimit of the `Spin₂ₘ₊₁`, and the inclusions of all `Spinₙ` on the pointed motivic spaces |
| `SplitClifford.lean` | Homomorphisms into the split `Spinₙ` from a representation of its Clifford algebra by matrices |
| `SpinCoincidences.lean` | **`SL₂ ≅ Spin₃` and `Sp₄ ≅ Spin₅`** as functors on rings, with no condition on the ring |
| `SpinCoincidenceSix.lean` | **`SL₄ ≅ Spin₆`** as functors on rings |
| `SplitG2Spin.lean` | The homomorphism from the split `G₂` to the split `Spin₇` through the octonions: injective, and on vectors it is the action of `G₂` |
| `MotivicEvaluation.lean` | The evaluations `SLₙ, Sp₂ₘ → 𝔸ⁿ ∖ 0` and `Spinₙ → {q = 1}` on the pointed motivic spaces, and identifications of pointed spaces up to isomorphism of all homotopy sheaves (`PiZigzag`) |
| `JoinSmash.lean` | The join of two pointed presheaves of sets collapses onto `S¹ ∧ (A ∧ B)` by an A¹-equivalence |
| `PuncturedPlane.lean` | `𝔸² ∖ 0` is `S^{3,2}`: a pointed space maps to both by A¹-equivalences, by Zariski excision and the join of two copies of `𝔾ₘ` |
| `MotivicStabilization.lean` | The stabilization `π_{a,b}(S^{p,q}) ⟶ π_{a-p,b-q}(𝟙)` of the motivic homotopy sheaves |
| `MotivicSuspensionSet.lean` | The motivic homotopy sheaves of sets on maps of pointed spaces, and their `𝔾ₘ`-suspension in every degree `n ≥ 0`; in positive degree it is the suspension of the groups |
| `MotivicSuspensionSetZero.lean` | The simplicial suspension on the motivic homotopy sheaves of sets in degree zero, `π_{0+w,w}(E) ⟶ π_{1+w,w}(E')`, through the exchange `Ω_{𝔾ₘ}^w Ω ⟶ Ω Ω_{𝔾ₘ}^w` and `π_0(Ω K) ≃ π_1(K)` |
| `MotivicStabilizationSet.lean` | The stabilization `π_{n+b,b}(S^{d+q,q}) ⟶ π_{s,w}(𝟙)` out of the sheaves of sets, for every `n ≥ 0` (degree 0 through the simplicial suspension on sets), into the underlying sheaf of sets |
| `MotivicStableGroups.lean` | The stable split groups `SL` and `Sp` as functors from rings to groups, the colimits along `A ↦ 1 ⊕ A`, and the inclusions of `SLₙ` and `Sp₂ₙ` on the pointed motivic spaces |
| `MotivicStable.lean` | The stable motivic homotopy sheaves of the sphere, `π_{s,w}(𝟙)` |
| `MotivicSuspension.lean` | The map `R E ⟶ Ω^{2,1} R E'` of a map `S¹ ∧ E ∧ 𝔾ₘ ⟶ E'` |
| `MotivicSuspensionMap.lean` | The suspension map `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` of a map `S¹ ∧ E ∧ 𝔾ₘ ⟶ E'` |
| `LocalizedSheaves.lean` | `F ⊗ A` for a sheaf `F` and a group `A` (`F[1/n]`, `F ⊗ ℚ`), and the `n`-torsion of `F` |
| `LocallyTorsion.lean` | Locally torsion sheaves of groups, every section locally of finite order: the present reading of "rationally 0" on a sheaf of groups (decision 36); on abelian sheaves it is `F ⊗ ℚ = 0` (proved) |
| `SheafProducts.lean` | Products of sheaves of sets and of groups, their sections; homomorphisms from a sheaf of groups onto an abelian sheaf |
| `SymplecticPlane.lean` | `OP²` in symplectic coordinates, over a commutative ring: bivectors of a module of rank six with trace, adjoint and Pfaffian; the plane as `A♯ = n ∧ w`, `An = Aw = 0`, `tr A = 1`; near `n = 0` a point with an eigenvalue of `A` is the same as a nondegenerate plane with two orthogonal vectors |
| `SymplecticPlaneAlbert.lean` | The symplectic coordinates on the split Albert algebra, and that they carry the equations of `SymplecticPlane.lean` to rank one and trace one, over every commutative ring |
| `SymplecticPlaneFibre.lean` | The part `n ≠ 0` of `OP²` in symplectic coordinates: transvections act on the plane, the fibre over `n` is the fibre over a basis vector `u` when `ω(n,u)` is a unit, and that one is `R¹⁰` |
| `SymplecticPlaneLine.lean` | The quaternionic line in the quaternionic plane: the map `κ`, which moves the slice through the line by isometries, is an open immersion onto the projections `e` with `1 - e₁₂` a unit, on points over every commutative ring |
| `LineHomotopy.lean` | Homotopies along `𝔸¹` between maps of presheaves of points: A¹-homotopic maps are A¹-equivalences together, and deformation retracts along `𝔸¹` are A¹-equivalences; no hypothesis |
| `LocalBijection.lean` | The property `NisnevichLocal S` (a Nisnevich-locally bijective map of presheaves of sets is an A¹-equivalence), proved in `NisnevichSieves.lean`, and the gluing theorem that follows from it for squares that are locally pushouts |
| `NisnevichCover.lean` | Sieves that are Nisnevich covers because of opens where a function is invertible and an étale algebra with a point over the residue field at the other points |
| `LocalOnBase.lean` | From `NisnevichLocal S`: a map of presheaves of points over a base is an A¹-equivalence if it is one over the parts of finitely many opens that cover the base |
| `PlanePoints.lean` | Presheaves of points of the plane in symplectic coordinates and of its chart at the locus `n = 0`; base change of the coordinates |
| `PlanePushout.lean` | The plane is, locally for the Nisnevich topology, the pushout of its locus `n ≠ 0` and the chart at `n = 0`; over every base scheme, no hypothesis |
| `PlaneBundle.lean` | The bundle over the quaternionic plane that contains the chart: a second locally cocartesian square, and the contractions to the zero section, from a general scaling principle for presheaves of points |
| `PlaneNonzero.lean` | From `NisnevichLocal S`: the locus `n ≠ 0` of the plane is A¹-equivalent to `𝔸⁶ ∖ 0`, by a contraction of the fibres that is natural in `n` |
| `PlaneGlued.lean` | From `NisnevichLocal S`: the plane is A¹-equivalent to the homotopy pushout of `𝔸⁶ ∖ 0` and the bundle over the quaternionic plane, along the locus `n ≠ 0`; excision for pushouts of presheaves of points |
| `PlanePole.lean` | The complement of the pole `n = 0`, `A ℓ = ℓ` of the plane is locally the pushout of the part `e ℓ ≠ ℓ` of the chart and the locus `n ≠ 0`; from `NisnevichLocal S` it is A¹-equivalent to the homotopy pushout of `𝔸⁶ ∖ 0` and the part `e ℓ ≠ ℓ` of the bundle |
| `HomotopySquare.lean` | Homotopic squares of presheaves of points are homotopy cocartesian together; an excision square moved by a homotopy |
| `SymplecticIsometry.lean` | Products of symplectic transvections on vectors and bivectors; the map `κ(e', g, x) = u_x h_g e'` with its explicit formula |
| `QuaternionicLineNbhd.lean` | The homotopy `κ_t` and the two locally cocartesian squares of the neighbourhood `1 - ω(g,x)` invertible, for pairs `(e, n)` with `n` arbitrary or nonzero |
| `QuaternionicLineFibre.lean` | The fibres over `ē` in standard position, by free coordinates, and the isometry of `K` that carries the first basis vector to `ē` |
| `QuaternionicLine.lean` | From `NisnevichLocal S`: the inclusion of the pairs `(e, n)` over the quaternionic line into those over the quaternionic plane without `e ℓ = ℓ` is an A¹-equivalence, for `n` arbitrary and for `n ≠ 0` |
| `QuaternionicJoin.lean` | From `NisnevichLocal S`: the pairs `(e, n)` over the quaternionic line with `n_K ≠ 0` are A¹-equivalent to the vectors `n`; scaling of `n_K`; the cover of `n ≠ 0` by `n_K ≠ 0` and `n_H ≠ 0` |
| `QuaternionicJoinSquare.lean` | From `NisnevichLocal S`: the square of the pairs `(e, n)` over the quaternionic line and the vectors `n ≠ 0`, with `n` in `H` and arbitrary, is homotopy cocartesian; formal lemmas on pushouts |
| `LinePoints.lean` | The octonionic line `linePart S` as a part of the plane, its equations, its chart, and the map `n` on its part `n ≠ 0` |
| `OctonionicLine.lean` | `isA1Equiv_lineToPole`: over every `S` with `NisnevichLocal S`, the inclusion of the octonionic line in the complement of the pole of the split octonionic plane is an A¹-equivalence |
| `HomotopyExcision.lean` | `HoCart f P`: `G` is the homotopy pushout of `F` and the part `P` along the preimage of `P`; from locally cocartesian squares, from equivalences, and by pasting |
| `PoleCell.lean` | Coordinates near the pole, and `hoCart_topCell`: over every `S` with `NisnevichLocal S`, the split octonionic plane is the homotopy pushout of an `𝔸⁸` and the complement of the pole along `𝔸⁸ ∖ 0` |
| `OctonionicPlaneCells.lean` | `octonionicPlane_cells`: both statements together, the cells of the split octonionic plane over every base scheme, without suspension and without hypothesis; not proved here: that the plane is a quotient of `F4` (see `OctonionicPlaneSheaf.lean` and `SpinNineGroup.lean`), and that the line and `𝔸⁸ ∖ 0` are motivic spheres (see `OctonionicPlaneSpheres.lean`) |
| `SmashEquivalence.lean` | `PtA1Iso`, zigzags of pointed A¹-equivalences; the smash product with `𝔾ₘ` or with a constant pointed simplicial set preserves them |
| `JoinCover.lean` | `ptA1Iso_join`: a pointed presheaf of sets covered by two parts that are equivalent to `A` and `B` and meet in `A × B` is `S¹ ∧ (A ∧ B)` |
| `PuncturedSpheres.lean` | `ptA1Iso_punctured`: `𝔸ⁿ ∖ 0` is `S^{2n-1,n}` for `n ≥ 1`, over every base scheme, by a zigzag of pointed A¹-equivalences |
| `SuspensionCover.lean` | `ptA1Iso_susp`: a pointed presheaf of sets covered by two contractible parts is the suspension of their intersection |
| `QuadricSphere.lean` | `ptA1Iso_quadric`: the split quadric `Q₂ₙ` is `S^{2n,n}` for `n ≥ 1`, over every base scheme, by a zigzag of pointed A¹-equivalences |
| `OctonionicPlaneSpheres.lean` | `octonionicPlane_spheres`: over every base scheme, the split octonionic plane is the homotopy cofibre of a map from `𝔸⁸ ∖ 0 ≃ S^{15,8}` to a space that is A¹-equivalent to `Q₈ ≃ S^{8,4}` (the Hopf map, by `OctonionicHopf.lean`) |
| `OctonionicHopf.lean` | `octonionicPlane_hopf`: over every base scheme, the split octonionic plane `op2Space S` is A¹-equivalent to the homotopy cofibre of the Hopf construction on the product of the split octonions, a map from `{N u + N v = 1} ≃ S^{15,8}` to `Q₈ ≃ S^{8,4}`; `hopf_homotopy`: an explicit homotopy, not pointed, to it from the attaching map of the cell, both seen as maps from `{N u + N v = 1}` to the complement of the pole; `octonionicPlane_hopf_scheme`: over `Spec k`, for every commutative ring `k`, the plane is the smooth affine scheme `OP2.plane k`. No orientations are compared |
| `HomotopyPushoutPath.lean` | `dbl`: the double mapping cylinder of two maps of presheaves of sets, a model of the homotopy pushout; `pathDbl`: the same with an affine line glued into the cylinder; `isA1Equiv_pathDesc`: a criterion for a map out of it, given by a path in `𝔸³`, to be an A¹-equivalence |
| `HopfConstruction.lean` | `hopfConstruction`: the Hopf construction `X * Y ⟶ Σ Z` of a map `X × Y ⟶ Z` of presheaves of sets; `PtA1ArrowIso`: two pointed maps agree up to pointed A¹-equivalences of source and target; `homotopyCofibre` and its invariance (`PtA1ArrowIso.cofibre`), also with the inclusion of the target (`PtA1ArrowIso.cofibreIncl`); `A1IsoUnder`: a zigzag of A¹-equivalences of spaces under a given one |
| `AffineFibres.lean` | `isA1Equiv_of_pairing`: the projection `{(b, y, z) : β(b) · y = g(b, z)} ⟶ B` is an A¹-equivalence if the coordinates of `β : B ⟶ 𝔸ⁿ⁺¹ ∖ 0` have no common zero |
| `OctonionUnitSphere.lean` | `ptA1Iso_unit`: the split octonions of norm one are `S^{7,4}`, over every base scheme; the formulas that compare the Hopf construction on their product with `hopf S` (`hopfQuadric_joinPt`) |
| `OctonionDoubling.lean` | `doubleEquiv`: the split octonions are the iterated Cayley–Dickson double of `R × R`, over every commutative ring, with involution and norm |
| `OctonionicHopfElement.lean` | `hopfConstruction_iso_hopf`: over every base scheme, the Hopf construction on the product of the split octonions of norm one, which Dugger and Isaksen use to define `σ`, is the map `hopf S`, up to pointed A¹-equivalences of source and target; `octonionicPlane_hopfConstruction`: the split octonionic plane is its homotopy cofibre. No statement about a class in `π_{7,4}`; no orientations are compared |
| `QuaternionicPlane.lean` | `hp2P S`: the quaternionic projective plane, as the presheaf of the planes in the symplectic space of rank six on which the form is perfect; `isA1Equiv_hp2`: over every base scheme it is the homotopy pushout of `𝔸⁴ ⟵ 𝔸⁴ ∖ 0 ⟶ hpPole S`, where `hpPole S` is A¹-equivalent to `Q₄` (`isA1Equiv_quadricToHPole`). That the plane is represented by a smooth scheme is not proved |
| `QuaternionicHopf.lean` | `quaternionicPlane_hopf`: over every base scheme, the quaternionic projective plane is A¹-equivalent to the homotopy cofibre of `(u, v) ↦ (u v, -det v)`, from `{det u + det v = 1} ≃ S^{7,4}` to `Q₄ ≃ S^{4,2}`. No orientations are compared |
| `QuaternionicHopfElement.lean` | `hopfConstruction_iso_hopf₄`: over every base scheme, that map is the Hopf construction on the product of `SL₂`, which Dugger and Isaksen use to define `ν`, up to pointed A¹-equivalences of source and target; `quaternionicPlane_hopfConstruction`: the plane is its homotopy cofibre; `quatEquiv`: the matrices of size two are the Cayley–Dickson double of `R × R`. No statement about a class in `π_{3,2}` |
| `OctonionicPlaneLine.lean` | `octonionicPlane_hopf_under`, `quaternionicPlane_hopf_under`: the plane is the homotopy cofibre of the Hopf map as a space under the line, by a zigzag of spaces under `Q₈` and `Q₄`; `octonionicPlane_hopfConstruction_line`, `quaternionicPlane_hopfConstruction_line`: the same for the Hopf construction, where the line corresponds to the suspension |
| `SplitAlbertAutomorphisms.lean` | `OP2.F4 R`: the linear bijections of the split Albert algebra that preserve the unit and the adjoint, for every commutative ring, also where 2 or 3 is not invertible; base change `F4.map`; the action on the points of the plane. `AlbertChevalley.lean` identifies it with the Chevalley group of type F₄ |
| `AlbertTransitive.lean` | explicit automorphisms, and `near`: every point of the plane over a commutative ring is conjugate to the base point Zariski-locally; `exists_apply_eq_baseE`: over a local ring the action is transitive |
| `OctonionicPlaneQuotient.lean` | `isA1Equiv_orbitMap`: over every base scheme, the orbit map from the cosets of the stabilizer of a point in `F4` to the split octonionic plane is an A¹-equivalence of pointed spaces; injective on all points, surjective Zariski-locally |
| `OctonionicPlaneSheaf.lean` | `isSheaf_op2Pts`, `existsUnique_orbitPts`: over every base scheme, the split octonionic plane is a Nisnevich sheaf, and it is the sheaf quotient of `F4` by the stabilizer of a point |
| `SpinNineVectors.lean` | The matrices polar to the base point of the plane, acting on pairs of octonions; the vectors of a Clifford algebra of rank nine among them, and the invariant bilinear form |
| `SpinNineGenerate.lean` | `eq_top_of_vectors`: the products of two vectors generate all linear endomorphisms of the pairs, over every commutative ring |
| `SpinNineStabilizer.lean` | `vecGroup R`, the isometries of the pairs that normalize the vectors, and the injective map to it from the stabilizer |
| `SpinNineExtend.lean` | `stabEquiv`: the stabilizer of the base point is isomorphic to `vecGroup R`, over every commutative ring |
| `SpinNineClifford.lean` | `spinVecEquiv`: TauCeti's spin group `normOneSpinGroup` of the split form of rank nine is isomorphic to `vecGroup R`; the even part of the Clifford algebra is the algebra of all linear endomorphisms of the pairs |
| `SpinNineGroup.lean` | `spinStabEquiv`, `spinSchemeEquiv`: the stabilizer of the base point of the split octonionic plane is `Spin₉`, naturally in the ring, for every commutative ring, as the points of TauCeti's group scheme over `ℤ`; `existsUnique_of_spin_invariant`: over every base scheme the plane is the Nisnevich sheaf quotient `F4 / Spin₉`. |
| `SpinNineAtlas.lean` | `splitSpin_eq`: the atlas's `splitSpin R n` is TauCeti's spin group of the same form; `spinFunctorIsoStab`, `spinSpaceIsoStab`: the atlas's `Spin₉`, as a functor and as a pointed motivic space over any base, is the stabilizer of the base point of the split octonionic plane. |
| `ChevalleyCompare.lean` | `bijective_of_root`: a homomorphism between the groups of two Chevalley data of the same type with full weight lattice that is the identity on the simple root subgroups is bijective over every commutative ring |
| `ChevalleySum.lean` | `dataEquiv`: the groups of two such data are isomorphic, naturally in the ring; by the sum of the two representations |
| `SparseMatrix.lean` | Sparse integral matrices as lists of entries, for identities checked by the kernel |
| `AlbertDatum.lean` | `albertDatum`: the Chevalley datum of type F₄ on the 27 coordinates of the split Albert algebra |
| `AlbertMatrix.lean` | The matrix of an automorphism of the split Albert algebra |
| `AlbertRootElements.lean` | `rootAut`: the simple root elements of type F₄ as automorphisms, over every commutative ring |
| `AlbertRootMatrix.lean` | Their matrices are the root elements of `albertDatum`; `points_le_range`: the points of its group are automorphisms |
| `AlbertWeyl.lean` | The long root elements as words in the simple ones |
| `AlbertReduce.lean` | The moves with root elements that fix the vectors already treated |
| `AlbertGenerate.lean` | Automorphisms that fix the diagonal idempotents; over a local ring the root elements act transitively on the plane and on a line of it |
| `AlbertLocal.lean` | `H_eq_top`: over a local ring every automorphism of the split Albert algebra is a point of the group of `albertDatum` |
| `AlbertChevalley.lean` | `chevalleyEquiv`, `f4FunctorIso`, `f4SpaceIso`: the automorphisms `OP2.F4` of the split Albert algebra are the atlas's `f4Functor`, TauCeti's Chevalley group of type F₄, naturally over every commutative ring, and as pointed motivic spaces over every base scheme. Not proved: that the fibres of this smooth group scheme are connected and semisimple |
| `EtaleExcision.lean` | Excision for distinguished squares whose étale map need not be an open immersion: a pushout along the square maps to `y X` by an A¹-equivalence |
| `SequentialUnion.lean` | A countable union of monomorphic A¹-equivalences is an A¹-equivalence, and factorizations by countable unions |
| `A1Closure.lean` | Coproducts of A¹-equivalences and their products with a simplicial set are A¹-equivalences |
| `Exhaustion.lean` | A map is an A¹-equivalence if it is one over the members of an exhaustion of its target |
| `Resolution.lean` | Resolutions of simplicial presheaves by cells `y U × Δ[n]` |
| `RepDescent.lean` | `isA1Equiv_of_rep`: a map of presheaves of sets is an A¹-equivalence if all its base changes to representable presheaves are |
| `SquareSieve.lean` | Sieves whose inclusion is universally an A¹-equivalence; they glue along distinguished squares; if all Nisnevich covering sieves are such, locally bijective maps are A¹-equivalences |
| `NisnevichPoint.lean` | The steps to show that an étale map with a single point over a generic point of a closed subset, of the same residue field, is an isomorphism over a neighbourhood in that subset; assembled in `NisnevichSieves.lean` |
| `NisnevichSieves.lean` | `nisnevichLocal`: over every base scheme, a Nisnevich-locally bijective map of presheaves of sets on the smooth schemes that are quasi-compact and separated over `Spec ℤ` is an A¹-equivalence |
| `SplitCayleyPlane.lean` | The points of `OP² = F₄/Spin₉` over a commutative ring, on TauCeti's split octonions and Albert algebra: rank one and trace one (the idempotents, where `2` is invertible), the charts, the line `Z` as the quadric `Q₈`, the closed `𝔸⁸` called `A` and its complement `U` |
| `SplitCayleyPlaneLines.lean` | Over every field every point of `U = OP² ∖ A` is joined to `Z` by affine lines in `U`, by explicit paths |
| `SplitCayleyPlaneSpaces.lean` | `OP²`, `Z`, `U`, `Q_{2n}` as pointed motivic spaces; isomorphism in the A¹-homotopy category, reduced mapping cones and their invariance under A¹-equivalences |
| `SplitCayleyPlaneSchemes.lean` | Smooth algebras and the opens cut out by functions as objects of the smooth site over `Spec k`, with their points |
| `SplitCayleyPlaneModel.lean` | The algebra of the equations of `OP²`; its three charts `𝔸¹⁶ ∖ {1 + q = 0}`; it is smooth |
| `SplitCayleyPlaneExcision.lean` | The two Zariski squares, on `OP²` and on `𝔸¹⁶`, with the same chart and corner |
| `SplitCayleyPlaneCofibre.lean` | *The cofibre of `OP² ∖ A ⟶ OP²` is that of `𝔸¹⁶ ∖ 𝔸⁸ ⟶ 𝔸¹⁶`*, without homotopy purity; reduced cones of monomorphisms are cofibres |
| `SmFtSite.lean` | The site of smooth separated schemes of finite type, essentially small |
| `SmoothNisnevich.lean` | Nisnevich sheaves of abelian groups on smooth schemes |
| `StronglyA1Invariant.lean` | Strongly `𝔸¹`-invariant sheaves of groups (Morel), and the free one on a pointed sheaf of sets by its universal property |

### `Theory/MilnorWitt/`: Milnor and Milnor–Witt K-theory, and their sheaves

| File | What it is |
|---|---|
| `GWtilde.lean` | `GWtilde`: the value of `[ℙ¹, ℙ¹]_{𝔸¹,*}` |
| `CodimOnePoints.lean` | Points of codimension at most one and their valuations |
| `MilnorComparison.lean` | The comparison from the sheaf of symbols to `KM` |
| `MilnorImproved.lean` | Improved Milnor K-theory (Gabber, Kerz) and its sheaf |
| `MilnorKM.lean` | `KM`: unramified Milnor K-theory, on the smooth schemes with flat morphisms |
| `MilnorPointwise.lean` | Milnor symbols up to pointwise vanishing |
| `MilnorSymbols.lean` | The sheaf of Milnor symbols on smooth schemes, and why it is not `𝐊^M_n` over `𝔽₂` |
| `MilnorUnramified.lean` | Milnor K-theory as a theory of unramified classes |
| `MilnorWitt.lean` | Milnor–Witt K-theory: the ring, its first identities, Serre's extension |
| `MilnorWittComparison.lean` | The map of unramified sheaves from Milnor–Witt to Milnor K-theory |
| `MilnorWittForms.lean` | Milnor–Witt K-theory in degrees `≤ 0`: the Grothendieck–Witt ring and the Witt ring |
| `MilnorWittFundamentalIdeal.lean` | `K^{MW}_1(F)/h ≅ I(F)` for fields in which 2 is invertible |
| `MilnorWittGrading.lean` | The grading of Milnor–Witt K-theory |
| `MilnorWittResidue.lean` | The residue of Milnor–Witt K-theory at a discrete valuation |
| `MilnorWittSheaf.lean` | `KMW`: unramified Milnor–Witt K-theory, on the smooth schemes with flat morphisms |
| `MilnorWittToMilnor.lean` | From Milnor–Witt K-theory to Milnor K-theory |
| `SmFlatSite.lean` | The smooth schemes with flat morphisms as a Nisnevich site |
| `UnramifiedSheaf.lean` | The unramified sheaf of a theory of unramified classes |
| `SymmetricBilinearWitt.lean` | The Witt group of symmetric bilinear forms over any commutative ring, by matrices, and its Nisnevich sheaf: $\mathbf{W}$ in characteristic 2 |
| `WittSheaves.lean` | `GW` and `WittSheaf`: the unramified Grothendieck–Witt and Witt sheaves |
| `MotivicGmValues.lean` | First values: the motivic homotopy sheaves of `𝔾ₘ` |

### `Theory/Morel/`: Morel's unramified sheaves on all morphisms

`Morel/` imports `MilnorWitt/`, never the other way: the five files on the Milnor–Witt side that
use Morel's axioms (`SmKTheory`, `MilnorWittExactSequence`, `MilnorWittFiltration`, `MilnorExactSequenceHA`, `MilnorWittB4`) are here.

| File | What it is |
|---|---|
| `MorelAffineLine.lean` | The affine line over a discrete valuation ring: Morel's diagram (1.3) and Lemma 1.39 |
| `MorelAffineLocal.lean` | The local ring of the affine line: Morel's Corollary 1.40 and Lemma 1.43 |
| `MorelB4.lean` | Morel's axiom (B4): the residue of the special fibre against the residue of a point |
| `MorelB4Generation.lean` | Generators of `(F[T]/P)ˣ` by polynomials of low degree (Morel, Lemma 2.28) |
| `MorelB4Reduction.lean` | Axiom (B4): reduction to infinite residue fields, and passage to quotients |
| `MorelCompletionB5.lean` | The axiom (B5) through a power series ring |
| `MorelDatum.lean` | Morel's graded data with residues |
| `MorelDatumInstances.lean` | Milnor–Witt and Milnor K-theory as data with residues |
| `MorelDivisor.lean` | Restriction of unramified classes to a smooth divisor, over a ring |
| `MorelExactSequence.lean` | Morel's axiom (HA): the exact sequence of `F(T)` |
| `MorelFlag.lean` | The restriction along a flag of smooth divisors does not depend on the flag |
| `MorelLocalComplex.lean` | Morel's complex of a local ring of dimension two |
| `MorelPullback.lean` | Pullback of unramified classes along a local homomorphism |
| `MorelRestriction.lean` | Restriction of unramified classes along a surjection of regular local rings |
| `MorelSheafSm.lean` | Morel's unramified sheaf on all morphisms of smooth schemes |
| `MorelSheafSmKTheory.lean` | Milnor–Witt and Milnor K-theory on all morphisms of smooth schemes, from (A4) or (B5) |
| `MorelSpecializationAxiom.lean` | Morel's Lemma 1.38: the axiom (A3) for data with residues |
| `MorelSpecializationDatum.lean` | Morel's unramified datum with specializations |
| `MorelSpecializationSections.lean` | Specialization of unramified sections in codimension one |
| `MorelSymbolTheories.lean` | The axiom (B5) for Milnor–Witt and Milnor K-theory |
| `MorelSymbols.lean` | Symbols: substitution and purity for Milnor–Witt and Milnor K-theory |
| `MorelTheorem146.lean` | Morel's Theorem 1.46: the axiom (A4) from residues, modulo (B5) |
| `MorelTransversalModel.lean` | The power series model of a divisor, and (B5) over every field |
| `MilnorExactSequenceHA.lean` | Morel's axiom (HA) for Milnor K-theory |
| `MilnorWittB4.lean` | Axiom (B4) for Milnor–Witt and Milnor K-theory (Morel, Theorem 2.27) |
| `MilnorWittExactSequence.lean` | The exact sequence of `K^{MW}_*(F(T))` (Morel, Theorem 2.24) |
| `MilnorWittFiltration.lean` | The filtration of `K^{MW}_*(F(T))` by the degrees of the entries |
| `SmKTheory.lean` | Milnor–Witt and Milnor K-theory on all morphisms of smooth schemes |
| `SmKTheoryMaps.lean` | Maps of these sheaves; the powers `𝐈ⁿ` of the fundamental ideal and `K^{MW}_n/6h`, `K^{MW}_n/12h` |
| `FundamentalIdealSections.lean` | The sections of `𝐈ⁿ` over the base field are the `n`-th power of the fundamental ideal of the Witt ring |
| `FundamentalIdealOne.lean` | `K^{MW}_1/h ≅ 𝐈¹` as sheaves, over perfect fields in which 2 is invertible |

### `Theory/KTheory/`: Vector bundles, Quillen's K-theory, Grothendieck–Witt theory and $\mathbf{KQ}$

| File | What it is |
|---|---|
| `AlgebraicSimplices.lean` | The algebraic simplices |
| `AsokFaselSheaves.lean` | Asok–Fasel's sheaves `𝐓'_{2n+2}` and `𝐅_{2n+1}` |
| `FirstUnstableSheaves.lean` | The cokernels of `π(G) → π(G/H)` for `SL_{n-1} ⊂ SL_n` (Asok–Fasel's `𝐒_n` for even `n`, `𝐓_n` for odd `n`) and for `Spin_n ⊂ Spin_{n+2}` |
| `BasedFreeModules.lean` | Free modules with a coded basis |
| `BottForm.lean` | The Bott form on the two-term complex of a function |
| `ComplexDuality.lean` | The shifted dualities of cochain complexes |
| `DualQuasiIso.lean` | The dual of a quasi-isomorphism of bounded complexes of vector bundles |
| `FreeBaseChange.lean` | Base change and the Bott form functor on free complexes |
| `FreeGWSpaces.lean` | Grothendieck–Witt spaces of free complexes, as functors |
| `FreePerfectComplexes.lean` | Bounded complexes of free modules, with duality |
| `GrothendieckWitt.lean` | The Grothendieck–Witt group and the Witt group, by generators and relations |
| `GrothendieckWittDeloop.lean` | The homotopy groups of `&#124;(wR• 𝓔)_h&#124;` |
| `GrothendieckWittFunctor.lean` | Functoriality of the Grothendieck–Witt and Witt groups |
| `GrothendieckWittHigher.lean` | `GW^{[j]}_n` of schemes for `n ≥ 2` |
| `GrothendieckWittOne.lean` | `GW^{[j]}_1` of schemes, and its Nisnevich sheaf |
| `GrothendieckWittPresheaf.lean` | The Grothendieck–Witt and Witt presheaves |
| `GrothendieckWittSheaf.lean` | Smallness of the Grothendieck–Witt groups, and their Nisnevich sheaves |
| `GrothendieckWittSpace.lean` | The Grothendieck–Witt space and the higher Grothendieck–Witt groups |
| `GrothendieckWittSpaceFunctor.lean` | Functoriality of the Grothendieck–Witt space along exact form functors |
| `AlgebraicKSpectrum.lean` | The algebraic K-theory spectrum `𝐊𝐆𝐋`, for `𝐤𝐠𝐥` |
| `HermitianKSpectrum.lean` | The hermitian K-theory spectrum `𝐊𝐐` |
| `HermitianR.lean` | The hermitian `R•`-construction |
| `KRing.lean` | Quillen's K-groups of a ring |
| `KTheorySheaf.lean` | The Nisnevich sheaves `𝐊^Q_n`, `n ≥ 1`, of Quillen K-theory on the smooth schemes over any base, from based free modules; the comparison with the K-theory of schemes is not proved |
| `SelfHomotopy.lean` | A homotopy from the identity of a space to itself, fixing the base point, gives an operation `π_{m+1} → π_{m+2}`: natural, compatible with paths of fixed points, a homomorphism for `m ≥ 1`, trivial for the constant homotopy |
| `UnitSymbols.lean` | The product `K_n(R) → K_{n+1}(R)` with a unit, the symbols `{a₁, …, a_n}`, natural in `R`, and the Nisnevich sheaf `𝐊^ind_n` of K-theory modulo the symbols; the Steinberg relation is neither used nor proved |
| `QuillenK.lean` | Quillen's K-groups of an exact category |
| `SimplicialCategoryPi.lean` | Homotopy groups of the realization of a simplicial category |
| `StrictFormFunctors.lean` | Equalities of form functors |
| `VectorBundleDuality.lean` | The duality of vector bundles, and the shifted dualities of their complexes |
| `VectorBundleExact.lean` | The exact category of vector bundles, and its K-groups |
| `VectorBundleQuasiIso.lean` | Quasi-isomorphisms of bounded complexes of vector bundles |
| `VectorBundleSheaf.lean` | Vector bundles are essentially small, and the Nisnevich sheaves of their K-groups |
| `WaldhausenS.lean` | Flags in an exact category, and Waldhausen's `wS•` |
| `HomotopyFibrePi.lean` | Homotopy groups of the homotopy fibre of a map of simplicial categories |

### `Theory/Steenrod/`: Ext over the Steenrod algebra

No statement of the atlas uses these files: a pilot for proving a computed table. The result is
`finrank_extA_cmot` in `MotivicBitExtMore.lean`.

| File | What it is |
|---|---|
| `DualSteenrod.lean` | The dual Steenrod algebra at 2, `𝔽₂[ξ₁, ξ₂, …]` with Milnor's coproduct, as a bialgebra |
| `DualSteenrodGrading.lean` | Its grading, which the coproduct respects |
| `DualSteenrodPrimitives.lean` | Its primitive elements are the sums of the `ξ₁^(2ⁱ)` |
| `DualSteenrodWeight.lean` | The weight of the ℂ-motivic dual algebra: the coproduct never lowers it (the power of `τ` is not negative) |
| `MotivicResolution.lean` | A certificate with weights that passes the check gives a resolution of `𝔽₂[τ]` over the ℂ-motivic Steenrod algebra up to its degree (the classical proof with the powers of `τ` carried along) |
| `MotivicResolutionCheck.lean` | The certificate with the weights of its generators and its check (the classical check plus: no term of a differential or of the contraction needs a negative power of `τ`) |
| `MotivicResolutionData.lean` | The weighted certificate up to degree 16, generated by `scripts/ext_certificate_motivic.py` (a test compares) |
| `MotivicExt.lean` | **`Ext` over the ℂ-motivic Steenrod algebra for `t ≤ 16` and all `s`** (`nonempty_extC_table`): `𝔽₂[τ]` at 36 places, `𝔽₂[τ]/τ` at six (`h₁⁴` to `h₁⁸`, `h₁²c₀`), zero elsewhere |
| `MotivicExtPairs.lean` | `Ext` read off a complex whose generators cancel in pairs with coefficient `τ`: a copy of `𝔽₂[τ]` for each generator in no pair, `𝔽₂[τ]/τ` for each target |
| `MotivicBitCheck.lean` | A faster check of a motivic certificate: matrices are packed into numbers, on which Lean's kernel computes natively (`t = 30` in about a minute, where the check with lists took half a minute for `t = 16`) |
| `MotivicBitLemmas.lean` | Numbers as sums over their bits; the shifts multiply by Milnor's coproduct (`cop_spec`) |
| `MotivicBitResolution.lean` | **The fast check is sound** (`BitCertificate.valid_of_check`): data that pass it are a resolution over the ℂ-motivic Steenrod algebra |
| `MotivicBitData.lean` | The resolution of the program `cmot` up to degree 30, with a contraction, generated by `scripts/ext_certificate_cmot.py` from a save file of `cmot`; not trusted |
| `MotivicBitExt.lean` | **`Ext` over the ℂ-motivic Steenrod algebra for `t ≤ 30` and all `s`, from the output of `cmot`** (`nonempty_extC_table_cmot`). A theorem about `Ext`: it confirms this output in these degrees, not the program |
| `MotivicBitExtMore.lean` | **Classical `Ext` (`finrank_extA_cmot`) and `Ext` modulo `τ` (`nonempty_extModτ_cmot`) for `t ≤ 30` and all `s`**, from the same output of `cmot` |
| `MotivicTauOne.lean` | A motivic certificate at `τ = 1` is a resolution over the classical Steenrod algebra; its pairs cancel, and the generators in no pair count the classical `Ext` |
| `MotivicModTau.lean` | The module `𝔽₂[τ]/τ` and `Ext` into it: one dimension for each generator of a certificate |
| `HomFree.lean` | Maps from a graded free module into a module in one degree are families, one element for each generator of that degree |
| `NovikovFiltration.lean` | Three facts behind the programs `algnov` and `oddnov`, at any prime: `Iᵏ = A ∩ pᵏ L` (`mem_pow_iff`), `R` digits determine the differentials of length `≤ R` (`sub_mem_of_congr`), `D'D = 0` iff `d'd = 0` (`lTensor_comp_eq_zero_iff`). `BP_*BP` is not defined |
| `MotivicSteenrod.lean` | The ℂ-motivic Steenrod algebra over `𝔽₂[τ]` as a graded algebra, with its augmentation module `𝔽₂[τ]` |
| `SteenrodAlgebra.lean` | The Steenrod algebra at 2 as the graded dual of the former, with its Milnor basis |
| `SteenrodExt.lean` | **The dimension of `Ext^{s,t}(𝔽₂, 𝔽₂)` over the Steenrod algebra for `t ≤ 20` and all `s`** |
| `SteenrodResolution.lean` | A certificate that passes the check gives a resolution up to its degree |
| `SteenrodResolutionCheck.lean` | The certificate (generators, differentials, contraction) and its check, a Boolean function run by the kernel |
| `SteenrodResolutionData.lean` | The certificate up to degree 20, generated by `scripts/ext_certificate.py` (a test compares) |
| `SteenrodResolutionTable.lean` | The table of coproducts in the check is correct and complete |
| `TruncatedResolution.lean` | A free complex that is exact up to degree `N` already gives `Ext` up to degree `N` |

### `Theory/Derivations/`: certificates for derived values

Values that no source states: the engine derives them from cited ones and writes down how, and Lean checks it
([`research/derivation-certificates.md`](../research/derivation-certificates.md)). The certificates themselves are in `AtlasOfSpheres/Derived/`, generated by `scripts/derivation_certificates.py`.

| File | What it is |
|---|---|
| `IsomorphismRule.lean` | The check of a certificate for a rule $\pi_i(S^m)\cong\pi_i(S^n)$, and its proof: if the cited claims hold, the derived ones hold (`IsoRule.holds_of_check`); certificates that it refuses |
| `SheafVanishing.lean` | The claim that a homotopy sheaf of a motivic sphere vanishes over every perfect field (`SheafClaim`); the lemmas about single cells are generated |
| `OneElement.lean` | The claims that a $C_2$-equivariant homotopy set of a sphere, of $\operatorname{SU}(n)$ or $\operatorname{Sp}(n)$ has one element; the lemmas about single cells are generated |
| `NonzeroValues.lean` | The claims that a group over $C_2$, or of $\operatorname{SO}(2)$, is a given group or the group of a classical sphere; the lemmas about single cells are generated |
| `ZeroGroups.lean` | The claims that a stable stem (over $C_2$ or classical) or a group of $\operatorname{SO}(n)$ is zero; the lemmas about single cells are generated |

### `Theory/Conditional/`: stems and cells from named hypotheses

No statement of the atlas uses these files, and none of them proves a stem: an exploration ([`research/conditional-stems.md`](../research/conditional-stems.md)).
The theorems have hypotheses (printed theorems, rows of tables, steps of ours) that are not proved in Lean.
`OP2Cells.lean` is the conditional form of [`proofs/motivic-op2-cells.md`](../proofs/motivic-op2-cells.md); its hypotheses are not tested by a model.

| File | What it is |
|---|---|
| `OP2Cells.lean` | **The motivic cells of `OP²`** from published theorems and four steps of the note: `OP²` is the cone of a map from `S^{15,8}` to `Q₈ ≃ S^{8,4}`, over a field of characteristic `0` |
| `FilteredGroups.lean` | A finite filtration of an abelian group: its order from the quotients, and when elements of order `p` exclude a hidden extension. The control: `ℤ/9` has the same quotients as `(ℤ/3)²` |
| `PageElements.lean` | Two ways to see that a differential is zero: its target injects into a page where it is, or its source goes to a class that is hit |
| `PageOrders.lean` | Orders of groups on the pages of a spectral sequence of abelian groups, indexed by stem and filtration (`card_next`: `|E_{r+1}|·|im d_r| = |ker d_r|`), and convergence to a group |
| `ThreePrimary.lean` | *Conditional:* the 3-primary parts of the stems 109 and 110 are `(ℤ/3)³` and `(ℤ/3)²`, if the hypotheses `PageInputs`, `ConvergesTo` and `Lifts109` or `Lift110` hold (`threePrimary_stableStem_109`, `threePrimary_stableStem_110`) |
| `ThreePrimaryModel.lean` | These hypotheses do not contradict each other (`exists_model`), and without `Lift110` they allow `ℤ/9` (`exists_model_zmod_nine`). The model is not the Adams–Novikov spectral sequence |
| `CofibreImage.lean` | When the image of a class in the cofibre of 2 excludes a hidden 2-extension: if it is not hit there (`not_two_dvd`); that it is not zero in `Ext` is not enough (`exists_two_dvd_of_algebraicImage`), the mistake of the first check of the stem 86 |
| `ImagesAndLayers.lean` | A lower bound for the order of an image from rows of a table and their reading (`Reading`: a row, and separately that its target is not hit), and groups with two layers: `|G| = p^(n+2k)`, `p²G = 0`, `|pG| = p^k` give `(ℤ/p)^n × (ℤ/p²)^k` |
| `Rows.lean` | A table of an Adams spectral sequence as a list of rows: filtration, and whether the class is permanent, hit by a `d_r` or supports one (`HasRows`); the orders on all pages and of the limit |
| `TwoPrimary110.lean` | *Conditional:* the 2-primary part of the stem 110 is `(ℤ/2)⁸ × (ℤ/4)²`, if the 73 rows of Lin, Wang and Xu, two multiplications by 2, ten rows for `S/2` and a detection in tmf hold (`twoPrimary_stableStem_110`) |
| `Stem110.lean` | *Conditional:* the statement of the atlas entry on the whole stem 110 from the hypotheses at 2 and at 3, and that no prime `p ≥ 5` occurs (`stableStem_110`) |
| `ModelPieces.lean` | Small spectral sequences to build models from: one group, one isomorphism `d_r`, sums |
| `RowsModel.lean` | Every table of rows has a model (`exists_hasRows`): Lean never notices a wrong row |
| `TwoPrimary110Model.lean` | The hypotheses of `TwoPrimary110.lean` do not contradict each other (`exists_model_twoPrimary_110`), and without the detection in tmf they allow an element of order 8 (`exists_model_order_eight`) |
| `CyclicTower.lean` | Groups `(ℤ/p)^r × ℤ/p^(h+1)` from the order, a bound for `|pG|` and one element of high order; towers of multiplications by 2, and which condition on the steps they need |
| `Reader.lean` | *Conditional:* from the complete rows of a stem to its 2-primary part, once for all stems (`StemTable.nonempty_addEquiv_of_isTower`, `StemTable.nonempty_addEquiv_of_nil`); the order alone if there are several towers |
| `FiltrationPieces.lean` | Products of filtered groups and `ℤ/2` in one filtration, to build models from |
| `ReaderModel.lean` | The hypotheses of `Reader.lean` do not contradict each other, for every table that can be arranged in chains (`StemTable.exists_model`) |
| `Detection.lean` | When a class on the page 2 detects an element of the limit, for TauCeti's converging spectral sequences; a map carries it over, and an element detected by a class that is not hit is not zero (`Detects.map_ne_zero`) |
| `MapOfStems.lean` | TauCeti's convergence gives `ConvergesTo`. *Conditional:* the rows of jump 0 for `S → S/2` are read by a theorem and not by a hypothesis (`MapRows.reading`), from a map of converging spectral sequences; the rule of the stem 86 for them (`not_two_dvd`) |
| `MapModel.lean` | These hypotheses do not contradict each other, for every table in chains that begin at the rows for `S → S/2` (`StemTable.exists_map_model`) |
| `TwoPrimary110Map.lean` | *Conditional:* the stem 110 on this basis (`twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`), with a model of the hypotheses at 2 |
| `CompleteStems.lean` | *Conditional, generated* by `scripts/conditional_stems.py`: 70 stems up to 89 with complete rows; the group in 65 of them, the order in 5. The groups are those of the atlas (a test compares) |
| `Transfer.lean` | Maps of spectral sequences on later pages: injectivity goes to the next page (`injective_succ`), and a differential is carried from the cofibre of τ to the classical sequence (`Carries.diff_ne_zero`). Tables with one open differential (`HasRowsExcept`) |
| `TwoPrimary109.lean` | *Conditional:* the open `d₅` of the stem 109 is not zero, from facts over `ℂ` (`OverC.diff_ne_zero`); the 2-primary part is `(ℤ/2)⁴ × ℤ/4` and the whole stem the statement of the atlas entry (`twoPrimary_stableStem_109`, `stableStem_109`) |
| `TwoPrimary109Model.lean` | The hypotheses at 2 do not contradict each other (`exists_model_stem109Two`), and the table alone allows `d₅ = 0` (`exists_hasRowsExcept_diff_eq_zero`) |
| `DoublingLemma.lean` | *Conditional:* a class `h₀a` with `d₂(a) = b` is not a permanent cycle, if the only class of `S/2` over `b` is not one (`DoublingStep.eq_zero`), from two steps of the Adams tower with their exactness. A table with such a line can be filled in without knowing the length of the differential (`HasRowsExcept.exists_hasRows`) |
| `TwoPrimary108.lean` | *Conditional:* the 2-primary part of the stem 108 is `(ℤ/2)³`, the 3-primary part `ℤ/3`, and the whole stem the statement of the atlas entry (`twoPrimary_stableStem_108`, `threePrimary_stableStem_108`, `stableStem_108`) |
| `TwoPrimary108Model.lean` | The hypotheses at 2 do not contradict each other (`exists_model_stem108Two`), and the table alone allows a permanent class in filtration 7 (`exists_rows108_permanent`) |
| `RankTable.lean` | A table of orders and differentials for a range of stems, at any prime: what is in no list is zero by degree or by `d ∘ d = 0` (`RankTable.Holds.card_range`), the orders on every page (`RankTable.Holds.card_page`), the group (`RankTable.Holds.nonempty_addEquiv`) |
| `RankTableCheck.lean` | The same conditions on a table as Boolean functions that the kernel computes fast, with proofs that they suffice |
| `ThreePrimaryTable.lean` | *Generated* by `scripts/conditional_three.py`: the table at 3 for the stems 108 to 159 |
| `ThreePrimaryRange.lean` | *Conditional:* the 3-primary parts of the stems 109 to 158, if the table and the inputs on extensions hold (`threePrimary_stem`); part of the table is our own deduction |
| `ThreePrimaryRangeModel.lean` | These hypotheses do not contradict each other (`exists_model_range`); without the inputs on extensions the stems 110 and 111 could be `ℤ/9` (`exists_model_range_zmod_nine`) |
| `ShiftMap.lean` | Maps from one stem to another that raise the filtration (products, the map to a top cell); an element of a given filtration makes a class a permanent cycle (`permanentCycles_eq_top`) |
| `KilledClasses.lean` | *Conditional:* one rule for extensions at any prime: a class that detects an element killed by `p`, from a map of spectra whose image `p` kills (a boundary map, or a product) |
| `ThreePrimaryExtensions.lean` | *Conditional:* the inputs on extensions of the 3-primary stems follow from that rule |
| `ThreePrimaryExtensionsModel.lean` | The hypotheses of that rule do not contradict each other (`exists_killedMap_110`, `exists_killedMaps_109`); a spectral sequence with the right orders converges in TauCeti's sense (`ofConvergesTo`) |
| `GroupInvariants.lean` | A finite abelian p-group is known from the orders of its multiples `pʲG` (`nonempty_addEquiv_of_card_multiples`) |
| `OneExtension.lean` | Stems with at most one extension: two groups are left (`nonempty_or_of_card_multiples_le`) |
| `CoordinateModel.lean` | Tools for models: groups with a basis in given filtrations, maps between them, and one spectral sequence with limits in two stems |
| `ChainModel.lean` | A model of a stem from its table and its chains of multiplications by 2 (`ChainFit`) |
| `TwoPrimary105.lean` | *Conditional:* the stem 105 is `(ℤ/2)⁶` (`stableStem_105`); the class `C₁` is permanent by an argument in the cofibre of σ |
| `TwoPrimary105Model.lean` | The hypotheses at 2 for the stem 105 do not contradict each other |
| `TwoPrimary106.lean` | *Conditional:* the 2-primary part of the stem 106 is `ℤ/4 × (ℤ/2)ᵏ` with `k = 2`, `3` or `4` |
| `TwoPrimary106Model.lean` | A model of these hypotheses for each `k` |
| `TwoPrimary86.lean` | *Conditional:* the 2-primary part of the stem 86 is `(ℤ/2)⁴ × (ℤ/8)²`, by counting |
| `TwoPrimary86Model.lean` | The hypotheses at 2 for the stem 86 do not contradict each other |
| `TwoPrimary93.lean` | *Conditional:* the 2-primary part of the stem 93 is `ℤ/16 × (ℤ/2)⁴`; a bracket relation without brackets |
| `TwoPrimary93Model.lean` | The hypotheses at 2 for the stem 93 do not contradict each other |
| `TwoPrimary94.lean` | *Conditional:* the 2-primary part of the stem 94 is `ℤ/4 × (ℤ/2)⁵`; `η²u` is divisible by 2 if `2u = 0` |
| `TwoPrimary94Model.lean` | The hypotheses at 2 for the stem 94 do not contradict each other |
| `TwoPrimary96.lean` | *Conditional:* the 2-primary part of the stem 96 is `ℤ/8 × (ℤ/4)² × (ℤ/2)³` |
| `TwoPrimary96Model.lean` | The hypotheses at 2 for the stem 96 do not contradict each other |
| `TwoPrimary102.lean` | *Conditional:* the 2-primary part of the stem 102 is `ℤ/4 × (ℤ/2)⁷` |
| `TwoPrimary102Model.lean` | The hypotheses at 2 for the stem 102 do not contradict each other |
| `WholeStems.lean` | *Conditional:* a stable stem from its 2-primary part and its odd part (`HasOddPart`, a hypothesis), and the whole stems 86, 93, 94, 96 and 102 |
| `TwoPrimaryOrders.lean` | *Conditional:* bounds for the orders of the 2-primary stems 91 to 127, from four counts for each stem, in four versions, and four pairs of neighbouring orders that determine each other, with models |
| `TwoPrimary124.lean` | *Conditional:* the 2-primary part of the stem 124 is one of five groups, and with one more hypothesis one of three, with a model of each |
| `TwoPrimary123.lean` | *Conditional:* the 2-primary part of the stem 123 is one of three groups, with a model of each |
| `TwoPrimary104.lean` | *Conditional:* the 2-primary part of the stem 104 is one of five groups, from the machine table alone, with a model of each |
| `TwoPrimary95.lean` | *Conditional:* the 2-primary part of the stem 95 is `K × ℤ/64` for one of four groups `K` of order `2¹⁰`, with a model |
| `TwoPrimary98.lean` | *Conditional:* the 2-primary part of the stem 98 is `(ℤ/2)⁶` or `(ℤ/2)⁴ × ℤ/4` |
| `TwoPrimary98Model.lean` | A model for each of the two groups |
| `TwoPrimary101.lean` | *Conditional:* the 2-primary part of the stem 101 is `(ℤ/2)⁷` or `(ℤ/2)⁵ × ℤ/4` |
| `TwoPrimary101Model.lean` | A model for each of the two groups |
| `TwoPrimary101Whole.lean` | *Conditional:* with a comparison of `S/2` with a complex of five cells, the 2-primary part is `(ℤ/2)⁷`, and the whole stem 101 |
| `TwoPrimary101WholeModel.lean` | These hypotheses do not contradict each other, and the other group does not satisfy them |
| `TopCell.lean` | *Conditional:* a second general reader, from the rows for the map of `S/2` to its top cell (`TopCellTable.nonempty_addEquiv_of_isTower`) |
| `TopCellModel.lean` | The hypotheses of `TopCell.lean` do not contradict each other (`TopCellTable.exists_model`) |
| `TopCellStems.lean` | *Conditional:* the stems 70, 82, 90, 91, 92 and 97 |
| `TopCellStemsLow.lean` | *Conditional:* the 2-primary parts of the stems 66, 68, 69, 72, 73, 77 and 80 |
| `JSummand.lean` | *Conditional:* a reader for stems in which the image of `J` is a direct summand, by the `e`-invariant (`JTable.nonempty_addEquiv`) |
| `JSummandModel.lean` | The hypotheses of `JSummand.lean` do not contradict each other (`JTable.exists_model`) |
| `JStems.lean` | *Conditional:* the 2-primary parts of the stems 47, 51, 63, 67, 79, 83, 87, and of 95 up to a group of order `2¹⁰` |
| `TwoPrimary23.lean` | *Conditional:* the stem 23, where a class outside the image of `J` lies in its lowest filtration; with a model |
| `TwoPrimary45.lean` | *Conditional:* the stem 45, decided by a printed hidden extension by 4; with a model |
| `TwoPrimary71.lean` | *Conditional:* the stem 71, with two towers outside the image of `J`; with a model |
| `TwoPrimaryTwoTowers.lean` | *Conditional:* two groups are left at 2 in the stems 74, 78 and 81; the 2-primary part of the stem 85 is `(ℤ/2)⁵ × (ℤ/4)²`, with a map to the cofibre of τ |
| `WholeStemsLow.lean` | *Conditional:* the odd parts added to the 65 stems of `CompleteStems.lean` whose group is found there |
| `WholeStemsTo85.lean` | *Conditional:* the whole stems 47, 63, 66, 67, 69, 72, 73, 77, 80 and 85 |
| `TwoPart.lean` | 2-primary parts of maps and products, and counting along an exact sequence |
| `UnstableStems.lean` | *Conditional:* six known unstable groups at 2, from `π₆(S³)` to `π₁₀(S⁶)`, by the EHP sequence; what Lean knows about spheres is used and proved (`known_spheres`) |
| `UnstableStemsModel.lean` | These hypotheses do not contradict each other |
| `UnstableCells.lean` | *Conditional:* a group from the last page of its spectral sequence: the order (`card_eq`), and the group if the first class of each chain `c, h0 c, …` is killed by the right power of 2 (`nonempty_addEquiv`); such classes come from the degrees, from maps or from a known group |
| `UnstableCertificate.lean` | *Conditional:* many cells at once: data with a certificate of which classes are killed by which power of 2, a program that checks it, and the proof that the program is right |
| `UnstableCellsData.lean` | *Conditional:* the 2-primary parts of 414 groups of spheres in the stems 33 to 50 (`sphere_groups`), 109 without an assumed extension; generated |
| `UnstableCellsOrders.lean` | *Conditional:* the orders of 552 such groups from the last page alone; generated |
| `UnstableCellsModel.lean` | The hypotheses on many cells do not contradict each other if a check passes (`exists_model`); the groups of the model have no hidden extensions |
| `UnstableCellsDataModel.lean` | That check for the data (`exists_model`); generated |

### Prepared for mathlib and TauCeti

`ForMathlib/` and `ForTauCeti/`: general results that import only their target library. The list, with what is known of counterparts there, is
[`research/lean-upstream.md`](../research/lean-upstream.md). Nothing has been offered yet.

## The groups in Lean

What the Lean definitions of the atlases of groups are. What about them is not proved: here and in `lean/DEFINITIONS.md` §3. A bare § is a section of `SPEC.md`.

### The groups acting on spheres (SPEC §2.10)

- **Lean** (`lean/AtlasOfSpheres/Theory/Groups/`): `ClassicalGroups.lean`, mathlib's matrix groups with the topology of matrices; `ClassicalGroupsEval.lean`, the evaluation maps; `ClassicalGroupsValues.lean`, first values: the splittings of
  $\operatorname{SO}(2)$, $\operatorname{SO}(4)$, $\operatorname{SO}(8)$, $\operatorname{SU}(2)=\operatorname{Sp}(1)=S^3$, $\pi_3(\operatorname{SU}(n))$ for $n\ge2$. `JHomomorphism.lean` defines J: a rotation acts on $S^n=\mathbb{R}^n\cup\{\infty\}$, hence on the collapse
  $q\colon I^n\to S^n$; the loop $A\mapsto(Aq)\cdot q^{-1}$ in $\Omega^nS^n$ is moved to the constant base point. The stable families need Bott periodicity, which neither mathlib nor TauCeti has.

### The stable groups: the row $n=\infty$ (SPEC §2.11)

- **Lean.** The stable groups are the colimits of $\pi_i(G(n))$ along the block embeddings (`ClassicalStableGroups.lean`, in the category of groups; that this is $\pi_i$ of the union is the usual compactness argument, not proved). The rules
  of `stabilization` are proved in Lean; those of `stable_j_homomorphism` have no statement. The Lean statements of Bott's items are about finite $n$.

### The exceptional groups (SPEC §2.12)

- **Lean** (`ExceptionalGroups.lean`). A cell is `Additive (G2Pi i)`, and likewise `F4Pi`, `E6Pi`, `E7Pi`, `E8Pi`; a cell completed at a prime is tensored with `ℤ_[p]` (§8.3: the groups of a compact Lie group are finitely generated).
  - $G_2$: the automorphisms of the real octonions. $F_4$: those of the compact Albert algebra $H_3(\mathbb{O})$. Each with the topology of the linear automorphisms of a finite-dimensional real vector space (on TauCeti's octonions and Albert algebra).
  - $E_6$: the $\mathbb{C}$-linear automorphisms of $H_3(\mathbb{O})\otimes\mathbb{C}$ that preserve the determinant (a cubic form) and the Hermitian form $\langle X,Y\rangle=T(\tau X\circ Y)$, $\tau$ the complex conjugation of the
    coefficients (Yokota, *Exceptional Lie groups*, arXiv:0902.0431, §3.1 and Theorem 3.9.2), with the topology of the units of the endomorphisms in their module topology.
  - $E_7$: the $\mathbb{C}$-linear automorphisms $\alpha$ of Freudenthal's space $\mathfrak{P}=\mathfrak{J}\oplus\mathfrak{J}\oplus\mathbb{C}\oplus\mathbb{C}$ with $\alpha(P\times Q)\alpha^{-1}=\alpha P\times\alpha Q$ that preserve its Hermitian
    form (Yokota §§4.1, 4.2 and Theorem 4.9.2; the formulas of $P\times Q$ are transcribed, and checked in Lean on the scalar matrices against his Lemma 4.1.1).
  - $E_8$: the $\mathbb{C}$-linear automorphisms of the Lie algebra $\mathfrak{e}_8^{\mathbb{C}}=\mathfrak{e}_7^{\mathbb{C}}\oplus\mathfrak{P}\oplus\mathfrak{P}\oplus\mathbb{C}^3$ that preserve its Hermitian form (Yokota, Theorem 5.1.1, §5.5 and
    Theorem 5.5.5), with $\mathfrak{e}_7^{\mathbb{C}}$ the Lie algebra of endomorphisms of $\mathfrak{P}$ generated by the $P\times Q$.
  - Not proved in Lean: that $E_6$, $E_7$, $E_8$ so defined are the compact, simply connected groups of their type (classical; checked for $E_6$: the Hermitian form is a sum of squares of absolute values, the cube roots of unity are in the group, $-1$ is
    not); the invariance and positivity of the Hermitian form for $E_8$ and that $\mathfrak{e}_7^{\mathbb{C}}$ has dimension 133 (checked numerically by `lean/numerics/yokota_check.py`). Proved are Yokota's Lemma 4.1.1
    (`ExceptionalFreudenthal.lean`) and the Jacobi identity of $\mathfrak{e}_8^{\mathbb{C}}$ (`ExceptionalJacobi.lean`).
  - $\pi_1$ of a topological group at $1$ is a commutative group (`TopologicalGroupPi.lean`, by the Eckmann–Hilton argument), so $\pi_1$ of $E_6$, $E_7$, $E_8$ at 2 is a tensor product like the other cells. The maps to and from these groups have no Lean statement.

### The split groups as motivic spaces (SPEC §2.13)

- **Lean.** `Interface/MotivicGroups.lean` names the spaces `MotSL`, `MotSp`, `MotSpin`, `MotG2`, `MotF4`, `MotE6`, `MotE7`, `MotE8` and the sheaf `KQSheaf` of Quillen K-theory; a value whose sheaf has a Lean form is stated on them. So are the maps between split groups; their realizations and some sheaves have no statement (`research/lean-missing-statements.md`).

### The split spin groups (SPEC §2.14)

- **Lean**: `MotSpin`, the even units $u$ of the Clifford algebra of the split form that preserve the vectors and have $u\bar u=1$, for every ring; that this is the simply connected group scheme is not proved there.

### The groups with an involution (SPEC §2.15)

- **Lean.** $\operatorname{SU}(n)$ with complex conjugation and $\operatorname{Sp}(n)$ with conjugation by $i$ are $C_2$-spaces (`C2SUPi`, `C2SpPi`), and their values are stated; so are those of $\operatorname{Spin}(n)$ (`C2SpinPi`), of the exceptional groups (`C2ExcPi`) and the maps. A cell with $a=b$ is only a pointed
  set there (`research/lean-weaker-statements.md`).
