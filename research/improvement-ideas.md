# Ideas for improving the atlas

> **Study, 2026-12-23. Nothing here is decided or built.** Konrad asked for ideas on how to improve the project, looked at with fresh eyes. The live site
> was read as built from `936fd02c9a39` (v0.9.0+85), the repository at `f1b2d4cf`.

How to read the evidence: **observed** means seen on a page or in a file, **measured** means counted by a script on the published files or the repository,
**assumed** means neither. Sizes: S is up to a day, M a few days, L more. "Planned" names the place where an idea, or part of it, is already written down.

## 1. The five to do first

### 1.1 Say what a value rests on, on the page and in the data (S for the data, M for the pages)

- **Gain.** A sceptical reader sees at once whether a group rests on a printed proof, a published table, a machine computation or a conclusion of the atlas. A
  program sees it too.
- **Observed.** The page of stem 70 says "proved in the literature, citation checked by Claude" and names one source, Burklund–Isaksen–Xu, §1.2. The atlas's own
  entry (`classical_stable_pi_70_lwx`) quotes that place as "not proved in this manuscript". The proof is a machine computation in the dataset of Lin, Wang and Xu,
  which the entry cites and the stem's page does not name.
- **Observed.** Stem 91 says "the atlas's conclusion" and beside it "citation checked by Claude". The entry adds "with no second reader". A reader cannot tell from
  the badges that the check covers the inputs and not the conclusion.
- **Measured.** In `/data/cells.json` 523 cells show a value that is the atlas's conclusion (252 motivic unstable, 235 classical unstable, 36 others). All
  are exported without that mark, 517 of them as `proved` and `citation_checked`. The file has no field for it, none for "recent preprint, proofs not checked", and none for "proved in Lean",
  although `llms.txt` tells language models to read this file instead of the pages.
- **Depends on.** Nothing for the data: new fields are allowed without a new `format_version`. For the pages, a decision of Konrad on the words.
  Planned in part: the computational roadmap (`TODO.md`, "mark which items rest on a machine computation"), the mark of SPEC §13.46. New: the
  export, the stem pages' source line, and one vocabulary for all kinds of support.
- **It worked if** a script that reads only `cells.json` can list the 523 cells, and the page of stem 70 names the computation.

### 1.2 Make a stem's page answer "why" (S for the first step, M for the second)

- **Gain.** The student who asks why $\pi_{20}^s$ is $\mathbb{Z}/24$ gets an answer on the page they land on.
- **Observed.** The page of stem 20 gives the group, a source, three classes named $g$, $h_2e_0$, $h_0h_2e_0$, and 22 unstable groups. It names no generator of the
  group, says nothing about the 3-primary part, and does not mention the other theories. The page of stem 14 says "3 classes do not survive the differentials" and
  does not say which differentials.
- **Measured.** 87 of the stems 0 to 126 have at least one note in the atlas (stem 3 has eleven, among them "K3 and 24" and "the first $p$-torsion"). The
  drawer of the grid links them ("Why this number?"). None of the eleven stem pages checked links a note about its stem.
- **Measured.** Toda's generators for 17 stems up to 19 are already in the cells' notes ("generators (Toda p. 189): ν, α₁"), but not on the pages of stems 3 and 14.
  The atlas has no element table yet.
- **First step (S).** Link the notes, print the generators that are there, and add one line per other theory (over ℂ, over ℝ, $C_2$) with the cells of this stem.
- **Second step (M).** W2 of `elements-spectra-ext-plan.md` (elements of the stems 0 to 20). It is planned, and W3, which was put before it, is built. New
  here: do it next, and judge it by the stem page and not by the number of rows.
- **It worked if** the pages of stems 3, 14 and 20 each name generators, orders and the reason for the group, without opening another page.

### 1.3 Publish a measured error rate (M)

- **Gain.** An answer to the first objection of an expert: "Claude read it and Claude checked it."
- **Observed.** `/about/` says that 440 of 447 citation checks were made by Claude. Single tables were compared twice, and new conclusions often say "no second
  reader". Neither `docs/VERIFICATION.md` nor `/about/` gives an overall error rate.
- **What to do.** Draw 100 shown values at random, stratified by atlas. A second reader gets only the cell and the locator, not the atlas's value, and writes down what the source
  says. Compare by script. Publish the sample, the misses and the rate, and repeat it per release. This is a measurement, not a new level.
- **Depends on.** The papers at hand; cost in reading time. Two readers of the same make may share mistakes, so part of the sample should be read by a
  different model or compared with a table made elsewhere (see 2.12).
- **It worked if** `/about/` states a number with its sample size. For scale: no miss in 100 means that the rate is below about 3 % with 95 % confidence.

### 1.4 Find one group in ten seconds (S to M)

- **Gain.** The homotopy theorist who wants $\pi_{23}(S^9)$ types it.
- **Observed.** No search field on the 14 pages checked, among them the home page, both classical grids, `/open/`, `/lean/`, `/refs/` and
  `/notes/`. The way to one group is a grid of 2,625 cells or the page of a sphere. An address with a wrong cell name (`/classical-stable/#cell=20`; the right
  one is `#cell=_.20`) opens the grid and says nothing. "Search" does not occur as a plan in `SPEC.md` or `TODO.md`.
- **What to do.** One box in the header that understands `pi_23(S^9)`, `π₂₃(S⁹)`, `20-stem`, `pi_{3,2} S^{2,1}`, and falls back to titles of items, notes and works.
  Static, from an index made by the build. An unreadable cell address gets a message with this box.
- **It worked if** ten written forms of a group, collected from papers, each open the right place.

### 1.5 Let people cite it: fixed addresses and frozen releases, without waiting for a DOI (S to M)

- **Gain.** A paper can cite a value and the reader finds the same value in five years.
- **Observed.** The site contradicts itself. `README.md`: "please do not cite the preview". Every cell's drawer and `/about/`: a citation to copy.
  `/news/` and `/data/`: addresses may still change until v1.0.0. v1.0.0 is defined by a DOI, and that step is postponed indefinitely, so the preview has no end.
- **Observed.** A cell's address is a fragment (`#cell=9_23`), which a citation can carry but a server, a search engine or an archive never sees.
- **Measured.** Nine tags, no GitHub release; the data files of an old release can only be had by building it.
- **What to do.** (a) Redefine v1.0.0 as a promise: addresses and cell names stay, and a changed value leaves a dated trace. (b) Attach `atlas.json` and the cells files to a
  GitHub release per tag. (c) Take the promises of a DOI out of `/news/` and `/data/`, and the sentence out of `README.md`.
- **Depends on.** Konrad's decision on what v1.0.0 means (`DEVELOPMENT_PLAN.md`, M14). It does not need the postponed step.
- **It worked if** the four texts say the same, and a value cited from v1.0.0 can be downloaded after v1.1.0.

## 2. The rest

### Readers

1. **Report a mistake where it is seen (S).** Observed: the pages of spheres and stems, where search engines send people, have no "Add information", confirm or doubt; only the
   menu's "Contribute", which arrives without the cell. Put one link "Something wrong here?" on every row, prefilled.
2. **One locator per cell (S to M).** Observed: for $\pi_{23}(S^9)$ the drawer lists four places in Toda; which one applies stands in prose ("k = 11..19, n = 2..11").
   A field `covers` on a citation, with the ranges that are already written there, would show one. Extends the locator item of `TODO.md`, which lacks the data for it.
3. **Fill the technique labels or drop the filter (S).** Measured: 996 of 7,653 values of the classical unstable atlas carry a technique, 7 of 730 of the $C_2$-stable
   one, none of the 1,918 values of the group atlases. A filter by technique hides nearly everything and looks like a statement about mathematics. A label per
   table would cover most of it.

### The mathematics

4. **Show the chain for one unstable group (M).** For each group of Toda's range the exact sequence it comes from (EHP or a fibration) with the neighbouring cells filled in.
   `sequences` has seven exact sequences as data and the validator uses them; pages could draw them. $\pi_6(S^3)=\mathbb{Z}/12$ is the test case.
5. **Where a stable class is born (L).** Sphere of origin and Hopf invariant for each element, joining the stable and the unstable atlas. Today one note does it
   for the odd-primary image of J. After W2 and W9.
6. **What falls if a source falls (M).** Stems 70 and 71 had to change when a published differential turned out to be wrong. For each work: every cell that rests on it, also through
   rules and maps. `/refs/` lists the citing items, not the cells. The export already has the origin and the root of a value.
7. **The places where theories disagree in shape (M).** A table per stem of the group classically, over ℂ by weight, over ℝ and $C_2$-equivariantly, with what each map kills. The data are
   there: stem 3 has 10 cells in the motivic stable atlas and 16 in the $C_2$-stable one.

### Trust

8. **A page of the atlas's own mistakes (S).** `/dissent/` lists 79 misprints and disagreements in the literature. The atlas's corrections of itself are scattered in `CHANGELOG.md` (for
   example the Lean statement of $\theta_6$ that said too little). One dated list, linked from `/dissent/`.
9. **Count Lean by theorem too (S).** 157 of 3,656 statements are proved, and several of them share one argument: twelve are groups of $S^1$ in one table. Say "157
   statements from N theorems". The note on weaker statements is already proposed in `lean-weaker-statements.md`.
10. **BOLD: no value from our own programs without a certificate (L).** SPEC §13.46 allows such values with a mark. Go further: a computed value enters only with a file that a second, short program,
    written independently, can check in CI. The Ext certificates checked in Lean to $t\le20$ show the pattern. It would make the atlas the place where the step from
    computation to proof is visible. Risk: certificates for differentials may be too large; try one $d_2$ range first.

### Use by others

11. **Values a program can compute with (S).** Measured the hard way: comparing orders needed a parser for `(Z/2)^6 + Z/4`. Add `factors` and `order` where the group is finitely generated, and one flat CSV
    (group, base, value, status, support, source). `TODO.md` has CSV of a grid only as copy and print.
12. **Compare with tables elsewhere, by script, on a page (S).** Measured: the orders of the atlas agree with OEIS A048648 in 81 of its 83 stems. They differ in stems 70 and 71 (512 against
    the atlas's 256, and twice the atlas's order). OEIS has the order of the published table that Burklund, Isaksen and Xu call incorrect; the atlas has this as the erratum `iwx_2023_stems_70_71`.
    `/first-unknown-stable-stem/` cites the sequence without saying so. The page would show that the atlas adds something; a correction to OEIS is a
    second step and needs Konrad's word.
13. **A worked notebook (S).** Three questions answered from the files: which stems have 3-torsion, which cells changed since a release, where two sources disagree. Today `/data/` has
    one short example.

### What the atlas is

14. **BOLD: a finished core (L).** Mark out the stable stems 0 to 90 and Toda's range, and finish them: for every cell one locator, generators, a reason, a second reading, a comparison with a table made
    elsewhere. Everything else is "the wider atlas", with the standards of today. Now all twelve atlases carry the same badges at very different depth, and "complete" has no meaning
    a reader could check. The cost is that growth in width waits.
15. **BOLD: the stem as the main object (L).** Today the first choice is a theory and the second a cell. Turn it round: one page per stem that holds all theories, the $E_2$ page, the elements, the unstable
    groups and what is open; the grids become an index. 1.2 and 2.7 are its first steps and are worth having alone.

## 3. Stop, merge, delete

16. **Merge the étale atlas into the classical one (S to M).** Measured: 300 of its 332 values are the classical ones carried over by completion, the other 32 one family saying that $S^1$ has no higher
    groups. The classical console already has "complete at p". It can come back when Galois weights are modelled. This revisits a decision of 2026-12-04 (four new atlases); addresses need redirects.
17. **Stop asking for expert votes (S).** Observed: the public lists of confirmations and doubts are both empty, 17 days after the switch-on; one suggestion came in through the form, and it was useful. Keep the form, keep "doubt" as a prefilled
    report (2.1), drop "confirm", `/votes/` and their moderation. This touches Konrad's decisions of 2026-12-04 and 2026-12-06. Assumed: few readers yet, so the emptiness proves
    little; but a row of zeros beside every value weakens it.
18. **Fewer notes (M).** Measured: 23 open notes with 94,000 words, 11 archived ones with 38,000, `SPEC.md` with 42,000. Since 2026-12-14, 500 of 801 commits touched `research/` or a Markdown file other than the changelog.
    `lean-track-plan.md` alone has 21,500 words and holds two plans. Keep one plan per track (Lean, data, spectral sequences, site), archive the rest, delete `k1-local-page.md` (superseded).
19. **Move SPEC §5.1 out (S).** It has 9,300 words, more than a fifth of the specification, on what each Lean definition means. It belongs beside the Lean files, generated or at least split by area.
20. **Delete the section on check times from `/about/` (S).** Observed: it says about five minutes and 570 tests; `fast-ci.md` measured about two minutes and 1,190 tests. No reader needs it, and it goes stale by itself.

## 4. What works and should stay

- **Status and verification kept apart**, and values that only the atlas concludes named as such on their pages.
- **`/dissent/`.** Stems 70 and 71 show its worth: the atlas is right where another reference still has the old order, and it says why.
- **`/first-unknown-stable-stem/` and "In plain words".** One question, one answer, then the limits. The model for 1.2.
- **Maps that carry values**, with the checks between atlases. No single table can do this.
- **The data files**: open, no key, a schema, the release in the head. All files asked for came within a quarter of a second.
- **A static site without tracking**, and the raw data of nearly every page.
- **Checks in two minutes** (`fast-ci.md`). The size of `data/atlas.yaml` (2.2 MB) is not what slows changes: it loads in half a second since libyaml. Splitting it is not worth the trouble.

## 5. How this was looked at

Five tasks on the live site: a theorist who wants $\pi_{23}(S^9)$ with a citation (1.4, 2.2); a student at stem 20 (1.2); a visitor from a search engine; a program with `cells.json` (1.1, 2.11);
a reader who found a mistake on a sphere's page (2.1). No form was sent.

The visitor from a search engine: three queries in one search tool (stem 20, $\pi_{23}(S^9)$, the name of the atlas) did not return the site. That tool is one index, so this says
little about search engines in general; no idea above rests on it.

Not looked at: the phone, screen readers, the moderation pages, the correctness of any value except the orders in 2.12.
