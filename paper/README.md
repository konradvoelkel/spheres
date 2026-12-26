# The proofs behind the atlas

**Preliminary research draft, paused on 2026-12-25.** We do not find it useful for human readers yet. It stays here for our
own use, is linked from nowhere, and is to be resumed later. Meanwhile it does not follow the atlas.

To resume:

- merge the state of the atlas: `uv run python scripts/paper.py check` lists the facts that have no statement yet; `PAPER=1 uv run pytest tests/test_paper.py` runs the
  tests, which are skipped otherwise, so that a new fact of the atlas does not fail the check of the repository;
- decide what would make the text useful for human readers;
- prove in full the sketches of our own conclusions (`gap` in the graph): `c2s:split`, `c2s:pi-15-8`, `c2s:weight-12`, `com:toda-65`;
- rule H (`com:rule-h`): a source or a proof for the facts on the synthetic sphere of the ℂ-motivic Adams spectral sequence;
- then proofs instead of citations or sketches for the rational stems, the exponents, Bott periodicity and the $e$-invariant, and after that the motivic stable stems.

A paper with the proofs of the facts of the atlas in plain English, written to be formalized from: every statement
stands alone, names what it uses, and says how far it is proved here. English, LaTeX, one file per chapter.

```bash
uv run python scripts/paper.py check
```

```bash
uv run python scripts/paper.py build && cd paper && latexmk
```

## The files

| Path | What |
|---|---|
| `graph/NN-name.yaml` | The dependency graph, one file per chapter, in the order of the chapters. The only place where the state, the sources, the atlas ids and the Lean names of a statement are written. |
| `graph/notes.yaml` | The arguments of our research notes that the paper has to cover. |
| `chapters/name.tex` | The text: statements and proofs, in the order of the graph. |
| `references.yaml` | The few references that `data/atlas.yaml` does not have. |
| `main.tex`, `preamble.tex` | The frame and the macros. |
| `generated/` | Not in git: the statements taken from the atlas, the lines under the statements, the bibliography, the appendices. |

## A statement in the graph

- `label`, `kind` (definition, theorem, proposition, lemma, corollary, or input: a result quoted from outside), `title`.
- `state`: **complete** (every step is written here; it may quote other numbered statements, also ones that are only
  cited), **sketch** (the idea, with a reference), **cited** (statement and locator, no proof), **computed** (by our
  programs, refereed by nobody), **missing** (`gap` says what).
- `origin`: background, literature, or atlas (we concluded it; refereed by nobody).
- `atlas`: the ids it covers; each proved item of the atlas is covered exactly once. `notes`: claims of our notes.
- `sources`: reference and locator; those of the atlas items are added when the paper is built.
- `uses`: the statements that its text and its proof refer to by `\nref`. `scripts/paper.py sync` writes them from the
  text; `check` compares both ways. A statement that is only cited uses nothing: it has no proof here.
- `lean`: names of proved Lean statements (`lean/proved.txt`).
- `text: atlas`: the statement is generated from the atlas's own text.

`check` also asserts that a statement uses only earlier ones, so the graph has no cycle and the order of the chapters
is a linear extension of it. `counts` prints how much is proved, and how many complete proofs rest on nothing cited.
A forward pointer in prose is `\later`, and does not count as use.

## Decisions

Konrad, 2026-12-25: LaTeX in this repository; deep theorems are cited with their locator and a marked sketch; tables are
cited, not proved; the classical part first, then the groups and $C_2$, then the motivic part.

Defaults that we set ourselves:

- Background is what a named statement of a textbook says; each such statement is an `input` with its locator, so that
  a reader who formalizes knows exactly what has to come from a library.
- The tables that we concluded ourselves have no source to cite; their argument is given.
- What the atlas has as open, conjectured or announced is listed in an appendix, without any argument.
- The history of a result is not told; the sources name the originals.
- Where a proof here is our own wording of a known argument, the source of the statement is still the one of the atlas.

## The second reading (2026-12-25)

Six readers (language models, each with the text and the sources only, not with our notes) read the hand-written chapters as they stood at commit `8efffeb8`: 0 false statements, 6 gaps in proofs or sketches, 7 locators that were wrong or
incomplete, about 40 small remarks. The gaps and locators are corrected, and so are most of the small remarks. Not covered:

- the statements written after that commit, and the corrections, had a seventh reader (no false statement, one gap: the proof of `c2s:weight-12`, which is now marked as a sketch); the corrections after that reader had none;
- the statements that are generated from the atlas (they were checked for the atlas, not again for the paper), and the tables behind the proofs, which were taken from the atlas;
- the proofs in the sources; the sketches, except for plausibility; the programs behind the chapter on computations, and `com:rule-h`;
- `inp:keurentjes`, `inp:bott` (Table 4.1 of Mimura and Toda) and the two EHP sequences against James: not compared with their sources.
