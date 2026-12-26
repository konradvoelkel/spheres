# The atlas as a benchmark for autoformalization

**A proposal, not decided; nothing is built.** The idea is Max Völkel's, brought by Konrad on 2026-12-07: the atlas could also be a benchmark for language models that write Lean proofs. About has a short version. Three questions:

1. With how much time, tokens or money does a model prove how many cells of the atlases, and which ones?
2. Which model finds the shortest Lean proofs per cell?
3. Who builds faster computer algebra tools on the way?

## 1. Why it would be a good one

- **A precise goal.** Every statement is generated from the data, has a stable name and a hash, and stands in Lean before anyone tries it. How many there are and how many are proved: `STATUS.md`.
- **Graded.** The mathematics gives an order: what the libraries have; Freudenthal's theorem; the stems 1 and 2; 3 to 6 (e-invariant); 7; the unstable groups (EHP, Toda brackets); the stems from 8 on, from 20 on with computed Ext and differentials; then cells whose answer nobody knows.
- **Mechanical checks.** `lake build` and the axiom audit decide.
- **Provenance.** Every statement has a source with a locator, so there is an informal proof to formalize, and a disagreement is a finding.
- **It does not go stale,** since the data grow, and every proof found is one the atlas wants anyway.

Known benchmarks (miniF2F, ProofNet, PutnamBench) collect separate problems from competitions and textbooks. This is one research area in which hard problems rest on easier ones.

## 2. What to measure

- **Cells proved per budget:** the set of ids, against time, tokens and money, for each step of the order above.
- **Length:** all new Lean code of a run, proofs and its own lemma files, in tokens without comments, divided by the cells proved. The lines of the proof alone mislead, because the work sits in lemmas. Beside it the build time and the size of the kernel terms, since short source can hide long search.
- **Tools:** a tool counts when Lean checks its results, by a verified algorithm or a certificate; it is measured by the cells that rest on it.

## 3. Rules

- **Frozen releases:** one commit, the statements with their hashes, the pins. The pins do not move inside a release.
- **A run changes only** the regions below `ATLAS-PROOF` and files in one folder of its own.
- **No new axioms:** the three standard ones and nothing else, so no `sorry` and no `native_decide`; the checker replays the proofs in a fresh kernel.
- **Changed statements** count in the next release only. A released statement that does not say what its source says is withdrawn; who finds that gets credit for an error of the atlas, not for a proof.
- **Contamination:** published proofs become training data. So a run scores only on what was unproved when the release was frozen; what was proved stays as a baseline that must be reproduced. A secret set of statements goes against the atlas, which wants every proof in the open.
- **Results** are a file with a fixed schema: release, model, framework, limits, resources used, ids, proofs. What the checker does not reproduce is not listed.

## 4. What would have to be built

1. `/lean/statements.json`: every statement with id, file, text, hash, source and step (`research/site-wishes.md`).
2. A tag `bench-YYYY-MM` on a commit with a green check and audit.
3. `scripts/bench_check.py`: apply a submission to a clean copy, refuse other changes, build offline in a container, audit, measure; one failing fixture for each refusal.
4. A static results page, `/lean/bench/`.

Running models is not part of it. Proposed: Konrad pays for no run.

## 5. Open questions for Konrad

1. Pursue it at all, and keep the paragraph on About?
2. What is a point: a cell, an item, or a cell weighted by its step? One proof often covers many cells. Proposed: report all three, rank by weighted cells.
3. Self-reported results that the checker reproduces (proposed), or only runs the maintainer starts?
4. What may a run use? Proposed: anything, if declared, but it imports only the pinned dependencies.
5. A second track with `native_decide`, shown apart from "proved in Lean"?
6. Name and credit: "Atlas of Spheres benchmark", credited to Max Völkel; also in `CITATION.cff`?
