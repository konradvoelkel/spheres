# The SPEC, reorganized for `v1.0.0`; addresses and paths

Konrad agrees with the new chapters and numbers. They also agree with the four changes of addresses and paths in the last section, together with the move. The chapters, numbers, addresses and paths are done; what is left is step 2, the new wording, and step 3. `SPEC.md` has 40,600 words now; the aim is a document of about 15,000 to 20,000 that can be read from front to back. Delete this note when the work is done.

## What makes it cluttered

1. **Order.** Section 13 is half of the text and stands in the order in which things were built.
2. **Four kinds of text in one.** Rules; how the code does it (file and function names, pixel widths); results (what is known of one stem or one element); plans and what is not there.
3. **Everything at one level.** A rule that every item must obey looks the same as the width of a column on a phone.
4. **Dense sentences.** Long bullets with several rules, exceptions in brackets, and error codes in between.

## What a sentence in the new SPEC must be

It states a rule that someone who changes data, code or a page has to keep, and that they could not see from the code. By this test:

| Text | Goes to |
|---|---|
| a rule | stays, said once |
| how one program or page does it | the head of that file, or `web/README.md` (new) |
| what a Lean definition is, and what is not proved about it | `lean/DEFINITIONS.md` (new) |
| a mathematical result, a choice of one generator, the test for one table | the item itself, `data/README.md`, or its note in `research/` |
| a plan, a gap | `TODO.md` |
| why | `docs/DECISIONS.md`, unless the rule is not understood without it: then half a sentence |

Each chapter begins with a short paragraph that says what it is about, then the rules, then a table of its error codes instead of codes within the sentences.

## The new chapters, and where each old section goes

| New chapter | From the old sections |
|---|---|
| **1. What the atlas is**: purpose, goal, the family of atlases, a glossary (status, verification, level, base, "concluded here") | 0, 13, 13.1, 12, 11 |
| **2. Mathematical conventions**: spheres, sheaves, coordinates, bases, the indices of the groups and spectra | 1, 1.1, 1.2, 1.3, 1.5; of 13.16, 13.18, 13.34, 13.36, 13.37, 13.40, 13.41, 13.54, 13.56, 13.57, 13.62 what defines the atlas or base |
| **3. The data**: the file, values as terms, entries, tables, families, rules, bounds, localizations, maps, sequences, elements, references, notes, problems, efforts | 2, 2.1, 2.2, 2.3, 2.3.1, 2.3.2, 2.6, 1.4, 15.2, 13.7, 13.10, 13.13, 13.17, 13.33, 13.39, 13.49, 13.59, 11a |
| **4. How a cell gets its value**: the order of candidates, rules, maps, transport, localization, base rules, contradictions | 2.4, 2.4.1, 2.4.2, 2.5, 13.2, 13.3, 13.5, 13.11, 13.12, 13.19, 13.20, 13.21, 13.29 |
| **5. Evidence**: what may be claimed; announced results, preprints, machine proofs, our own conclusions and computations, corrections | 2.2.1, 2.3.3, 13.14, 13.27, 13.42, 13.43, 13.46, 13.60 |
| **6. Ext and the stems**: the tables, the bounds they give, what may be concluded from them | 13.38, 13.45, 13.47, 13.52, 13.53, 13.58 |
| **7. Checks**: validator, contracts, tests, codes | 3, 3.1, 3.2, 3.3, 15, 15.1, 15.3, 15.4, 15.7 |
| **8. Lean**: what a statement means, how it is made from the data, proof status, toolchain | 5, 5.1, 5.2, 5.3, 5.4, 5.5, 5.6, 5.7, 15.5 |
| **9. The site**: principles, pages, explorer, how a value is shown, words, accessibility, privacy | 6, 6.1, 6.2, 6.3, 6.4, 13.4, 13.8, 13.9, 13.15, 13.22, 13.23, 13.24, 13.28, 13.30, 13.31, 13.32, 13.35, 13.44, 13.48, 13.50, 13.51, 13.55, 13.61 |
| **10. The published data**: files, format, citing | 4, 13.25, 13.26 |
| **11. Contributions and moderation** | 14, 14.1, 14.2, 14.3, 14.4, 14.5, 14.6 |
| **12. Repository, CI, build, deploy** | 7, 8, 6.5 |
| *moved to `lean/DEFINITIONS.md`* | 5.1.1, 5.1.2, 5.1.3, 5.1.4, 5.1.5, 5.1.6, 5.1.7, 5.1.8, 5.1.9, 5.1.10, 5.1.11 |
| *moved to `docs/DECISIONS.md`* (which ideas were borrowed from other databases) | 14.0 |
| *dropped* (done, or a plan that `TODO.md` has) | 10, 13.6, 15.6, 15.8 |

Numbers have at most two levels (`§4.3`).

## How to do it beside the other sessions

The SPEC is cited about 900 times as "SPEC §…" from other files, which a script can rewrite. Citations without the word SPEC are mostly of papers and other notes; the few that mean the SPEC have to be found by reading. In the week from 22 December, about 290 commits changed `SPEC.md`, so a long rewrite on a branch would never merge.

1. **Move, in one short step.** Sections go to their new places with their words unchanged, get their new numbers, and a script rewrites the citations. The other sessions pause their edits of `SPEC.md` for this step only, then run the same script on their branches.
2. **Rewrite, a chapter at a time.** Each chapter is shortened, reworded and merged on its own. What leaves the SPEC arrives at its new place in the same commit.
3. **Read it as a whole**, against the code, before the tag. Both scripts (`spec_move.py`, `proofs_move.py`) and this note go.

**Step 2, rewritten so far:** chapter 1.

**Step 1 is done** (`scripts/spec_move.py`). A branch that started before it: run `python3 scripts/spec_move.py` from this branch's version of the script on the old branch, commit, then merge. The script has the full list of old and new numbers.

## Addresses and paths, in the same step

**Done.** A branch that started before: after the merge, run `python3 scripts/proofs_move.py`, and write `atlas: classical_exceptional` for `atlas: exceptional` in new items.

`v1.0.0` fixes what others rely on: addresses, ids, the published files. Those have to be right before it. Folders that only we use can be moved at any time. So the question for each change is whether somebody outside would notice it later.

### Change now

1. **The compact groups**: `/su/`, `/so/`, `/sp/`, `/exceptional/` become `/classical-su/`, `/classical-so/`, `/classical-sp/`, `/classical-exceptional/`, beside `/motivic-…` and `/c2-…`. 192 of the 2,444 pages in the sitemap. The atlas id `exceptional` becomes `classical_exceptional`; then every path is the id with hyphens, without exceptions. The Lean files with these addresses are generated again.
2. **Names for numbers**: `/motivic-spectra/s/1/` becomes `/motivic-spectra/s/kq/`, `/c2-exceptional/s/2/` becomes `/c2-exceptional/s/g2/`. 12 pages. The names of the cells keep the numbers.
3. **All data files under `/data/`**: `/atlas.json`, `/atlas.schema.json`, `/lean-proved.json`, `/lean-audit.json` and `/lean/targets.json` join the others there, the last as `lean-targets.json`.
4. **The proofs of our own values** move from `research/` to a folder `proofs/`. `research/` says that a note is deleted when it is done; a proof that a value rests on must not be. `data/atlas.yaml` names such notes several hundred times.

Old addresses forward with a real redirect of the web server (a few lines in the server repository), because a program that reads `/atlas.json` cannot follow a forwarding page.

### Leave

- **`/e/`, `/f/`, `/t/`, `/r/`** for entry, family, table and rule. They say how an item is stored, which no reader needs, but nothing breaks, and an item that changes its kind can forward. Dropping them would move most pages of the site.
- **The atlases at the top level**, not below `/atlas/`: shorter addresses, nothing gained otherwise.
- **`/first-unknown-stable-stem/`, `/orders-of-stable-stems/`**: they answer what people type into a search engine.
- **`site/` and `web/`**: the names are too close, but the server calls the scripts in `site/`. Ours alone, so it can wait.
- **`data/atlas.yaml` as one file** of 88,500 lines: readers use `atlas.json`, so it can be split later without anyone noticing.

### Can be tidied at any time

The notes on single mathematicians (39 `…-ideas.md`, 34 `…-bibliography.md`) are more than half of `research/`; a folder of their own would make the rest visible.
