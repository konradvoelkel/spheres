# The atlas as a benchmark for autoformalization

> **Proposal, 2026-12-07. Not decided, nothing built.** The idea is Max Völkel's, brought by Konrad. It offers the
> atlas also as a benchmark for language models that write Lean proofs. Max's three questions, in Konrad's words:
> 1. With how much wall time, tokens or money does a frontier model autoformalize how many cells of the atlases,
>    and which ones?
> 2. Which model finds the shortest Lean proofs per cell, on average, and so writes the most efficient code?
> 3. Who builds faster computer algebra tools on the way to autoformalization?
>
> §6 lists the decisions that are Konrad's. About has a short version under "A benchmark for autoformalization".

This note builds on `research/archive/lean-proof-campaign.md` (the ladder of difficulty), `research/archive/lean-stacks-comparison.md`
(what cannot be stated yet) and SPEC §5 (the Lean track) and §13.26 (the cells as data).

## 1. What exists today

The numbers are from `build/lean.json` and the bundle of main at `f4aea66`, 2026-12-07. STATUS.md has the same
numbers, generated.

- **8 atlases with 9,805 cells shown, 1,202 of them open.** The cells come from 81 entries, 99 families, 21 rules,
  41 source tables and 42 map rules, after expansion and transport along proved isomorphisms.
- **741 Lean statements**, one per item or table cell that can be stated (SPEC §5.2), and 170 items without one,
  each with its reason on `/lean/#skipped`.
  - Each statement is generated from the data. Its declaration name is the atlas id, for example
    `toda_unstable_table.n1_i1`, and the generator keeps a hash of it (`sha256:` in the marker line).
  - Its doc string names the item, the status, the source and the locator.
  - Its proof is `sorry` until someone writes one below `ATLAS-PROOF`; the generator never touches the proof.
- **458 statements need no placeholder.** They mention only definitions of mathlib and TauCeti: πᵢ(Sⁿ) as mathlib's
  homotopy group of the unit sphere, πₖˢ as TauCeti's stable stem. A proof of one of them is a proof in Lean.
  The other 283 are stated against the opaque placeholders of `Core.lean` (motivic, C₂, étale). A proof there is at
  best "proved modulo placeholders", and the audit never calls it proved.
- **30 are proved**, all classical unstable: the circle, πᵢ(Sⁿ) = 0 for i < n, πₙ(Sⁿ) ≅ ℤ, π₃(S²) ≅ ℤ and the Hopf
  isomorphism πᵢ(S²) ≅ πᵢ(S³) for i ≥ 3. They rest on mathlib and TauCeti, and the audit (`#print axioms`, SPEC
  §5.3) finds only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) under them. Four
  companions (SPEC §5.6) beside them prove motivic values on TauCeti's definitions. They are not atlas statements.
- **Pins**: Lean `v4.37.0-rc1`, TauCeti `main-2026-12-06`, mathlib `9a422c5` through TauCeti.
- **Machine-readable**:
  - `/data/cells.json` and one file per atlas: every cell, its values, its sources with locators;
  - `/lean/targets.json`: 18 formalization targets with their Lean statements and sources;
  - `atlas.json` with its schema.

  There is no file yet with *all* statements: `/lean/statements.json` is open in `TODO.md`.

## 2. Why it would make a good benchmark

- **Graded by difficulty, with the grades known.** The proof campaign's ladder (§2 there) sorts the 428 open
  placeholder-free statements by the mathematics they need:

  | Step | Needs | Statements |
  |---|---|---:|
  | 0 | what TauCeti has today | 30 (proved) |
  | 1 | the Freudenthal suspension theorem | 3 |
  | 2 | stems 1 and 2: Sq² or framed bordism | 22 |
  | 3 | stems 3–6: the e-invariant | 28 |
  | 4 | stem 7: ℤ/240 | 4 |
  | 5 | unstable cells outside the stable range: EHP, Toda brackets | 252 |
  | 6 | stems 8–90; from stem 20 on, machine computations of Ext and of differentials | 118 |

  One further statement needs the étale placeholder. Beyond step 6 come the 1,202 open cells, where nobody knows the
  answer.
- **A precise goal in every cell.** The statement is fixed before anyone tries it, and it is written in Lean, not
  in prose.
- **Checking is mechanical.** `lake build` and the axiom audit decide. A convincing text cannot fake a proof, and a
  `sorry`, a new axiom or `native_decide` shows up in the audit.
- **Provenance.** Every statement has a published source with a theorem number or table. So it has an informal proof
  to formalize, and a disagreement between Lean and the literature is a finding of its own (Dissent).
- **It does not go stale.** The literature campaign keeps adding cells and sources. A new TauCeti or mathlib pin can
  bring further steps within reach, and every cell proved moves the frontier. A cell that nobody has proved in Lean has no
  Lean proof in anybody's training data.
- **It is useful whatever the score.** Every proof a model finds is a proof the atlas wants, under the same rules as
  a person's (CONTRIBUTING.md). Lemmas on the way, such as Freudenthal or a stem, belong upstream in TauCeti.

Existing Lean benchmarks such as miniF2F, ProofNet and PutnamBench take their problems from competitions and
textbooks. This one is a single coherent research area: hard problems that rest on easier ones, values checked
against each other, and a frontier that is genuinely open.

## 3. What would be measured

1. **Cells proved per budget.** The set of statement ids proved, not just their number, against wall time, input and
   output tokens, and money at the provider's list price. Per step of the ladder, because a step-2 cell is worth more
   than one of step 0.
2. **Which cells.** The ids themselves, so that two runs can be compared cell by cell, and the union of all runs
   is the state of the art.
3. **Proof length per cell.** The obvious measure, the lines below `ATLAS-PROOF`, misleads. Today's proofs are one
   line, such as `exact spherePi_one_unit (by norm_num)`, because the work sits in lemmas of
   `AtlasOfSpheres/TauCeti.lean`. A fair measure is **all new Lean code of a run** (proof bodies and the run's own
   lemma files), in tokens after normalizing whitespace and removing comments, **divided by the number of cells
   proved**. `lean.json` already computes, per statement, the closure of the declarations a proof uses (`uses`). Two
   numbers go beside it, because short source can hide expensive search (`simp`, `decide`): the time to build the
   run's proofs, and the size of the kernel terms.
4. **Tools built on the way.** For example computer algebra: minimal resolutions and Ext over the Steenrod algebra,
   which stems from 20 on rest on. Such a tool counts when Lean checks its results: a verified algorithm, or a
   certificate that a checker in Lean verifies by kernel reduction. It is measured by the cells that rest on it,
   and by the time needed to check a fixed task, for example Ext up to a given stem.

## 4. Rules a benchmark needs

- **Frozen releases.** A benchmark release fixes one commit of the atlas, the statements with their hashes, and the
  pins of Lean, mathlib and TauCeti. A run names its release. The pins never move inside a release, so a lemma that
  lands upstream later cannot be imported, only re-proved.
- **What a run may change.** Only the regions below `ATLAS-PROOF`, and new files in one folder for the run's own
  lemmas. Statements, `Core.lean`, the adapter `TauCeti.lean` and the lakefile stay as released. The checker
  verifies this; `sync_lean_stubs.py --check` already catches a changed statement.
- **No new axioms.** A cell counts as proved only when the audit finds the three standard axioms and nothing else:
  no `sorryAx`, no placeholder, no `Lean.ofReduceBool` (that is, no `native_decide`). On top of that the checker
  re-checks the environment in a fresh kernel, as `lean4checker` does, against tricks that the audit alone would
  not see.
- **Changed statements.** Data change: sources get corrected, a value moves, the generator learns a new shape. A
  release keeps its statements as they were. A statement that changed after the release counts in the next release
  only. A released statement that turns out not to say what the source says is withdrawn from that release's scores;
  a model that proves such a statement, or its negation, has found an error of the atlas and is credited for that,
  not for a proof.
- **Contamination.** The statements are public, and should be. Proofs, once published, become training data.
  Remedies:
  - Score each release on the cells **unproved when the release was frozen**. The cells proved earlier stay in it
    as a baseline that every run must reproduce, but they do not score.
  - New cells from the literature campaign form a rolling set, dated by the commit that added them.
  - A held-out set of statements that is never published is possible, but it goes against the atlas, which wants
    every proof in the open. Not recommended.
- **Reporting.** A result is a file with a fixed schema:
  - the release, the model, the agent framework and its version, and the date;
  - the limits set and the resources used (wall time, tokens, money), self-reported with logs;
  - the proved ids, the length measures and the tools built;
  - the proofs themselves, as a patch or a git bundle.

  Anyone can then re-run the check. A result that the check does not reproduce is not listed.

## 5. What would have to be built

1. **`/lean/statements.json`** (already in `TODO.md`): every statement with id, declaration, file, statement text,
   hash, placeholders needed, the source with its locator, and the step of the ladder. The step needs a field in the
   data or a rule in `lean_report.py`, since today it lives only in the campaign note's table.
2. **Frozen releases.** A tag `bench-YYYY-MM` on a commit where `./check.sh` is green and the Lean build and audit ran;
   the statements file of that commit; a source archive of `lean/` with the pins. The 30 known proofs stay in it.
3. **A checker** (`scripts/bench_check.py`):
   - apply a submission to a clean copy of the release;
   - refuse changes outside the allowed regions;
   - build offline, in a container, with the pinned dependencies;
   - run the audit (`--status-from-lean`) and the kernel re-check;
   - measure (§3) and write the result file, against a schema.

   Tests with synthetic submissions: a good one, one with `sorry`, a new axiom, `native_decide`, a changed statement,
   a changed adapter definition. One failing fixture per refusal, as the validator has for its finding codes.
4. **A results page**, `/lean/bench/`, static, built from the result files in the repository: per release, per run,
   the proved cells on the grid, and the union of all runs.
5. **Going public first.** The Lean project is in the repository, which is private until M11
   (`research/archive/going-public.md`). Without the public repository there is nothing to run against.

Running models is not part of this. The atlas offers the target, the checker and the results page; labs, groups and
individuals run their own models and send the result file; proposed: Konrad pays for no run. A capped run of our own
(`research/archive/lean-proof-campaign.md` §3 C) would be a separate decision.

## 6. Open questions for Konrad

1. **Pursue it at all**, and keep the About paragraph, which says that nothing is built yet?
2. **What a point is**: a cell, an item, or a cell weighted by its step? Cells of one table often share one proof.
   The S¹ row is twelve cells with the same line, and once Freudenthal is proved, every stable-range cell is the same
   two lines. Proposal: report all three, rank by weighted cells.
3. **Who runs and who checks**: self-reported results that the checker reproduces (proposed), or only runs that the
   maintainer starts (cost)?
4. **What a run may use**: the internet, later mathlib or TauCeti code, other provers? Proposal: anything, but
   only the pinned dependencies may be imported, and what was used is declared.
5. **A second track with `native_decide`**, for large computations, trusting Lean's compiler, shown apart from "proved
   in Lean"?
6. **The 283 statements with placeholders**: left out until mathlib or TauCeti have the definitions (proposed), or a
   separate track "proved modulo placeholders"? Placeholders carry their structure as axioms, so such a track would
   need care against proofs that use those axioms in unintended ways.
7. **Growing the set first?** `research/archive/lean-stacks-comparison.md` §4: 42 classical localized statements and about 54
   bounds can be stated with mathlib alone. They would enlarge the benchmark before it starts.
8. **Name and credit.** "Atlas of Spheres benchmark", credited to Max Völkel on About and in this note. Should
   `CITATION.cff` name him for the benchmark once it exists?
