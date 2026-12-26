# Notes

Two kinds of files: the arguments behind values and tables that this atlas computed itself, and open plans. A note is deleted when it is done; what is still needed moves to
[`SPEC.md`](../SPEC.md), [`docs/DECISIONS.md`](../docs/DECISIONS.md) or [`TODO.md`](../TODO.md) first. Deleted notes are in git. A new note gets a line here.

"Ours" in a note means: our own argument, which nobody has refereed.

## Behind our own values and tables

How each table was made, with commands: [`data/ext/README.md`](../data/ext/README.md).

| Note | What it holds |
|---|---|
| [`stem-bounds.md`](stem-bounds.md) | upper bounds for the 2-primary stable stems 91 to 176 |
| [`stems-beyond-90.md`](stems-beyond-90.md) | the plan of the computation beyond stem 90, and which factor of 2 is open in which stem |
| [`stems-procedure.md`](stems-procedure.md) | from Ext to the stems: which arguments are rules that a program can apply |
| [`tau-multiples.md`](tau-multiples.md) | differentials on τ-multiples; §9 has the proofs of the step to the sphere |
| [`tau-extensions.md`](tau-extensions.md) | hidden extensions across τ; the ledger of arguments with proof trees |
| [`hidden-extensions.md`](hidden-extensions.md) | hidden extensions that the cofibre of τ forces |
| [`odd-primes.md`](odd-primes.md) | the same computation at the primes 3 to 23 |
| [`verified-programs.md`](verified-programs.md) | what the claims of our three programs rest on, what Lean has checked; §7 proposes the next steps |

## Lean

| Note | What it holds |
|---|---|
| [`lean-plan.md`](lean-plan.md) | the plan: what is proved, what comes next and in which order, what is missing in the libraries |
| [`conditional-stems.md`](conditional-stems.md) | stable stems from named hypotheses that are not proved in Lean: what this gives, the stems 109 and 110; no stem is proved |
| [`conditional-stems-plan.md`](conditional-stems-plan.md) | packages for more of it; A to D are built, the rest is proposed |
| [`conditional-inputs.md`](conditional-inputs.md) | the hypotheses of these theorems as cards, with sources and the result of a reading by a fresh agent; written by a script from `conditional-inputs.yaml` |
| [`lean-upstream.md`](lean-upstream.md) | files prepared for mathlib and TauCeti, and how TauCeti takes work |
| [`lean-weaker-statements.md`](lean-weaker-statements.md) | statements that say less than their item; §3 is a proposal |
| [`lean-k-theory-sheaves.md`](lean-k-theory-sheaves.md) | why the K-theory sheaves are defined as they are |
| [`roadmaps/`](roadmaps/) | a draft roadmap for TauCeti on Milnor–Witt K-theory |

## Open plans

| Note | What it holds |
|---|---|
| [`ext-and-spectra-plan.md`](ext-and-spectra-plan.md) | Ext, named elements and other spectra: decisions, reasons, what is open |
| [`spectra-reading.md`](spectra-reading.md) | what was read for the atlases of spectra, with locators |
| [`several-spectra-plan.md`](several-spectra-plan.md) | a general engine for several spectra, for later |
| [`motivic-groups.md`](motivic-groups.md) | the split groups as motivic spaces: why these, why no value over $\operatorname{Spec}\mathbb{Z}$; open values |
| [`leads-pipeline.md`](leads-pipeline.md) | from new preprints to pull requests; the first stage runs on the server |
| [`history-lens.md`](history-lens.md) | the history essay: its point of view and what it leaves out |
| [`visualization-ideas.md`](visualization-ideas.md) | interactive pictures, undecided |
| [`llm-benchmark.md`](llm-benchmark.md) | the atlas as a benchmark for language models, a proposal |
| [`fast-ci.md`](fast-ci.md) | how the CI is cut into jobs and why; what was refused |
| [`literature/README.md`](literature/README.md) | runbook of the literature campaign; its data are local and not in git |
