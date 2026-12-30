# Decisions

What was chosen, and why. All of it was decided in 2026, before `v1.0.0`; git has the dates and what was replaced. A new decision goes where it belongs by subject, and takes the place of the one it replaces.

[`SPEC.md`](../SPEC.md) says which rules hold. This page says why, what was refused, and what is decided about the project but is no rule for data or code. The open tasks are in [`TODO.md`](../TODO.md).

Konrad Völkel, who is responsible for the atlas, decided what is here, except where a line ends in *(implementation)*: that was chosen while building, or proposed and then kept, without an explicit word from Konrad.

## 1. What the atlas is

### Name, scope, goal

- **The name** is "Atlas of Spheres", short "spheres". It is in English only *(implementation)*.
- **A family of atlases** (motivic, classical, equivariant, étale; unstable and stable), joined by maps, with two roadmaps: one for formalization and one for open problems.
- **Borrowed ideas.** No interactive, citeable database of homotopy groups of spheres was found before the start. From others come: the reference required for every submission (π-Base), dated problem statuses (erdosproblems.com), a review state shown per item (LMFDB).
- **The goal: computed here.** Everything in the atlas is to be computed here too, by programs of our own, to make sure that it is true, or at least to verify the data of others independently. In its final form the atlas does not depend on external data sources. This is a goal beyond `v1.0.0`, not a condition for it (SPEC §1.1).
- **The goal: checked by Lean.** First every statement of the atlas in Lean on formalized notions, in the end the whole atlas checked by Lean.
- **Order of work**: the site and the repository, the submissions, then as much data work as possible, then a release with a DOI, so that the project can pause after it.

### Which groups, and where they stand

- **The groups acting on spheres** stand under a heading of their own (SPEC §2.10).
- **The split groups as motivic spaces** are atlases of their own, with $\operatorname{Spin}_n$ and not $\operatorname{SO}_n$, which is not $\mathbb A^1$-connected (SPEC §2.13, §2.14).
- **The real forms** are a page, not an atlas: they bring no new homotopy.
- **Ext, named elements and other spectra** are layers beside the groups; the single decisions are in `research/ext-and-spectra-plan.md` §4.
- **$\mathbf{kq}$ and $\mathbf{kgl}$ over fields** are built, with open cells where a source is missing (SPEC §2.9).
- **A sphere with $p<q$** is an error, unless the entry has `regime: stable`: it does not exist as a space *(implementation)*. No cells on $S^{2,2}=\mathbb{G}_m^{\wedge2}$, as it is not connected in the $\mathbb A^1$ sense.
- **No level for sections over field extensions**: they say nothing the sheaf does not say *(implementation)*.

## 2. What may be claimed

### Sources

- **Read first.** A cited statement is read at its locator before an item becomes `citation_checked`.
- **No expert review.** The step after `citation_checked` is a Lean proof without `sorry` on mathlib and TauCeti ("proved in Lean").
- **A pull request may not raise a verification level**; `scripts/check_levels.py` refuses it in CI.
- **Tables** use the original sources too, or at least record the original attribution. Several sources per table or cell are fine: older ones give the attribution, newer ones are easier to get or explain better (SPEC §3.10).
- **What needs an expert** is recorded in the atlas as `unclear`, not kept as a question for Konrad.
- **No measured error rate** of the atlas.
- **A paper that says language models should not read it** is not read by Claude. The statement on AI promises this.

### Recent preprints and machine proofs

- **A recent preprint whose author answers for the proofs** keeps `status: proved`, with `proofs_unchecked` (SPEC §5.3).
- **Machine proofs that no person signs for**, such as `openai/math` and the unsigned Lean project on resolution of singularities: what has a Lean proof counts as true, as far as the Lean statement goes; what has none is treated like a very recent preprint. One rule for all, without waiting for an audit (SPEC §5.4, §5.3).

### Our own results

- **Marks.** Our own conclusions have a mark of their own, "concluded here"; a table from our programs is a "computation by the atlas" (SPEC §5.5, §5.6).
- **Our own computations** are worth more than a preprint (SPEC §5.6).
- **The split groups.** Our results on them, with their proofs in `proofs/`, go into the atlas as concluded here; no mathematician has read the proofs (SPEC §5.7).
- **$\pi_{74}(E_8)$ at the primes from 7 on** is entered as concluded here, though it rests only on two computations of ours.
- **The stable stems after 90.** What our computations give there (`proofs/stems-push.md`) is entered as concluded here: whole groups, short lists and ranges alike.
- **Corrections.** One that our own argument settles is marked as concluded by the atlas, not as open: in the end Lean shows what is true.
- **The page of new results** opens with a large caveat: not refereed, no claim of originality, only an indicator for researchers of what to look at more closely (SPEC §9.18).
- **New results are sorted in three classes** (SPEC §9.18): stated in a source; worked out from the literature, in a section of its own and not called new; computed or derived by the atlas, the only one called new. A doubtful case gets the weaker class. What a specialist reads off a chart is not a new result.
- **Long computations** may run, one at a time.
- **The groups over ℝ with $s-w\leq11$ are not new.** Belmont and Isaksen determine them by charts and tables, so our lists of them, and their images over $C_2$, stand under "What we do not count".
- **Long computations** run one at a time, each on Konrad's word.

## 3. How values are recorded and shown

- **Values are terms**, so that they can be compared and rendered in Lean (SPEC §3.7).
- **Localized values.** Values known only at 2 are entered and marked as completed. Where a cell has an integral and a localized value, both are shown. Rationalized values are shown in the ℚ view only; a 2-primary base is filled from the integral values.
- **An open value ranks after every candidate with a value**, so that a bound does not hide a group derived elsewhere (SPEC §4.1).
- **Bounds.** `nonzero: true` is for groups known to be nonzero without a named subgroup or quotient. An open value may state the order of the $p$-primary torsion (SPEC §3.5).
- **The upper bounds of the 3-primary stable stems** are shown as cells, to the end of the grid.
- **The page of a stable stem** names its $v_1$-periodic part (SPEC §2.8).

## 4. Lean

The decisions about single definitions, proofs and TauCeti are in [`research/lean-plan.md`](../research/lean-plan.md), with the numbers that code cites.

### What it builds on

- **mathlib and TauCeti.** Axiom's formalized Stacks project is no dependency; it may be read for statements and routes, never copied. PaperLib is named as an effort by others; a single definition may be rebuilt after reading.
- **TauCeti is pinned to a nightly tag**, because its toolchain tags lag far behind its homotopy theory. It is built from source, since its own fetcher runs remote code without a pin *(implementation; SPEC §8.8)*.

### Definitions

- **A placeholder becomes a definition, never an axiom.** On the motivic side, small definitions that say honestly what a notion is are better than placeholders; none is left.
- **`KM` is Morel's unramified sheaf**, not the sheaf of symbols; `GW` and `WittSheaf` are `KMW` in degrees 0 and −1 (`research/lean-k-theory-sheaves.md`).
- **The motivic spaces are on separated schemes**, so that complex points are Hausdorff.
- **Motivic cohomology** is defined by Grayson's complexes; that they are Suslin–Voevodsky's is a theorem of Suslin, which is named and not proved (`research/motivic-cohomology-sheaves.md`, `lean/DEFINITIONS.md` §3).
- **The Betti realization on spectra** is built now, so that the maps after completion can be stated; as the right adjoint and not as a functor on the stable homotopy categories *(the route: implementation; `lean/DEFINITIONS.md` §9)*.

### What the site says about Lean

- **Companions** prove motivic values on TauCeti's definitions; they never change the status of an item (SPEC §8.7).
- **Weaker statements.** A page says when its Lean statement is weaker than its text (SPEC §8.3).
- **Conditional proofs** are mentioned (`/lean/#conditional`): they show what would be gained by closing the gap. They count nowhere as proved. The place and the wording *(implementation)*.

## 5. The site

### Technique

- **Static, without a framework**; formulas are rendered at build time with KaTeX, simple values as plain HTML in KaTeX's font; plain JavaScript modules in the browser; no request to another server.
- **The data are static files** in `/data/`: no REST service, no MCP server, and no write path for programs beside the form (SPEC §10.2).
- **The data of a grid** are JavaScript modules in several files (SPEC §9.13), not JSON: while the write path is off, the server lets a page load scripts but no data. Zoom and pan draw only the cells in view; the plain table gets its own page `/<atlas>/table/` (the last two are not built, `TODO.md`).
- **"Download PDF"** is the browser's print dialog; no PDF files on the server.

### The explorer

- **The home page** opens on the classical unstable atlas.
- **Rows of buttons** (atlas, base, show): hovering previews, a click keeps. Other atlases are not previewed: more distracting than useful.
- **A selected cell** stays selected, and a change of atlas selects the corresponding cell, by recorded links only (SPEC §9.7).
- **The boundary of the known** stays visible: a window whose last column is full is widened (SPEC §3.11).
- **A wild guess** stands in the drawer only and never contradicts what the atlas knows of the same group; the build stops if one does.

### Pages, words, look

- **Long lists are folded, long pages split**, because folding shortens the look and not the loading.
- **"New results"** stands in the row of buttons under About.
- **The statement on AI**, `/about/ai/`, is signed by Konrad and says "I". About, New results and the Impressum link to it, no menu does.
- **Words.** The atlas says "we". Mistakes in the literature, and disagreements between sources, stand under "Corrections".
- **Look.** The brand hue is 195° (petrol), shared with konradvoelkel.com. The atlases have the signs "rails and board" (SPEC §9.19). One faint drawing for each area of the site, no marks beside headings (SPEC §9.21).

### Public

- **Indexed.** Robots of every kind are allowed, except on `/api/` and `/mod/`; `robots.txt` says yes to search, AI input and AI training; sphere pages with nothing beyond the vanishing range are `noindex`.
- **The contact address** is `mail@spheres.konradvoelkel.com`; its name needs an MX pair of its own in the DNS.

## 6. Contributions by readers

- **The way of a suggestion.** An accepted one is committed, and the site rebuilt, by the server. Pending ones are public with their metadata only. A submission can also end as "noted, no change": useful, but no entry changes (SPEC §11).
- **No CAPTCHA, no votes.** One link "Report a mistake" beside "Add information" (SPEC §11.3).
- **Senders** are at least 18 and give what they write to the public domain under CC0 1.0.
- **Pull requests** are a second door beside the form, with the same rules and no contributor agreement *(implementation; `CONTRIBUTING.md`)*.
- **The moderator** is Konrad alone for now, and gets a mail when submissions wait, looked for every six hours; it quotes the reference, which is public at once, and nothing private (SPEC §11.6).
- **"Draft with Claude"** costs at most $5 a day. The model is `claude-opus-5-5`; it gets an excerpt of the dataset (150,000 tokens), since the whole outgrew its context *(implementation)*. A separate Anthropic key comes when the project grows.
- **The publisher is the only writer** of the site's folder on the server; a deploy only asks it to build, so that no deploy can undo an accepted suggestion *(implementation)*.

## 7. Repository and code

- **Public, with its whole history.** The early commits contain notes on the server and paths of one computer; nothing in them is secret (a scan with gitleaks over all refs found nothing).
- **Licences.** Code is under the Apache License 2.0, the licence of mathlib and TauCeti, so that Lean files can move in both directions; everything up to `v0.5.0` also stays available under MIT. Data, texts and pictures are under CC BY 4.0; what a pull request adds to them is given under CC0 1.0.
- **Credit.** `CITATION.cff` and the README name Konrad and "The Atlas of Spheres Contributors"; Claude is in the README's acknowledgements.
- **`SPEC.md`** becomes a consolidated document for `v1.0.0`: twelve chapters by subject, rewritten one at a time. What the Lean definitions say is in `lean/DEFINITIONS.md`. It does not say who decided a rule or when.
- **CI** is cut into parallel jobs, Lean is built only when its inputs changed, and every night everything is built from scratch; no more work on its speed (`research/fast-ci.md`).
- **CI runs on GitHub's own runners**, never on ours, and never with `pull_request_target`: the code of anyone's pull request would run with our rights *(implementation)*.
- **Versions.** Python 3.14 here and in CI; 3.13 stays supported, because the server builds the site with it. Node 22 or newer. Exact versions and lockfiles *(partly implementation)*.
- **Python style**: ruff (line length 80) and mypy `strict`, in `check.sh` and CI.
- **Contracts.** The pure core has contracts, with `deal` as the one library. `deal.has()` and `deal.pure` are not used, since they swap stdout and the socket for the whole process; the site build switches the contracts off in the process that makes the bundle *(implementation)*.

## 8. Releases, and what is postponed

- **Releases** are tags `vMAJOR.MINOR.PATCH`, announced on `/news/`. `v1.0.0` is the first that is no preview: with the write path, and in one step with the DOI from Zenodo. Until then `/news/` says that addresses may change.
- **Postponed until Konrad brings them up again**: mails to authors about open entries under Corrections; a command that deletes one submission; the rehearsal of "Go back" on the live site.
