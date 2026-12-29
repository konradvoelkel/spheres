# Decisions

What was decided, when, by whom, and why, as far as it still holds. A decision that another one replaced is not here; git has it. The rules that follow from the decisions are in [`SPEC.md`](../SPEC.md), the open tasks in [`TODO.md`](../TODO.md).
"Konrad" is Konrad Völkel, who is responsible for the site. A new decision gets a line in its section; one that replaces an older one takes its place.

## What the atlas is

| Date | Decision | By |
|---|---|---|
| 2026-12-04 | A family of atlases (motivic, classical, equivariant, étale; unstable and stable), joined by maps; two roadmaps, for formalization and for open problems | Konrad |
| 2026-12-17 | The groups stand under a heading of their own, "Groups acting on spheres"; values known only at 2 are entered and marked as completed (SPEC §13.34) | Konrad |
| 2026-12-21 | Ext, named elements and other spectra are layers beside the groups (`research/ext-and-spectra-plan.md` §4 has the single decisions). Ext over ℝ comes before $BP_*BP$ | Konrad |
| 2026-12-26 | Our own results on the split groups, with their proofs as notes in `research/`, go into the atlas, marked "concluded here"; no mathematician has read the proofs (SPEC §13.60) | Konrad |
| 2026-12-24 | The split groups as motivic spaces are atlases of their own, with $\operatorname{Spin}_n$ and not $\operatorname{SO}_n$, which is not $\mathbb A^1$-connected (SPEC §13.54, §13.56) | Konrad |
| 2026-12-25 | The real forms are a page, not an atlas: they bring no new homotopy | Konrad |
| 2026-12-05 | The name is "Atlas of Spheres", short "spheres" | Konrad |
| 2026-12-04 | English only | default, SPEC §11 |
| 2026-12-06 | Order of work: the site and the repository, the submissions, then as much data work as possible, then a release with a DOI, so that the project can pause after it | Konrad |
| 2026-12-06 | Releases are tags `vMAJOR.MINOR.PATCH`. `v1.0.0` is the first that is no preview: with the write path and the DOI. Until then `/news/` says that addresses may change | Konrad |

## Data and sources

| Date | Decision | By |
|---|---|---|
| 2026-12-27 | The goal for the final form of the atlas: it does not depend on external data sources. What is taken from published data sets is in the end reproduced by programs of our own; for Baer's data on the unstable groups this is a task in `TODO.md` | Konrad |
| 2026-12-04 | A cited statement is read at its locator before an item becomes `citation_checked` | Konrad |
| 2026-12-07 | There is no expert review. The step after `citation_checked` is a Lean proof without `sorry` on mathlib and TauCeti ("proved in Lean") | Konrad |
| 2026-12-04 | The first cells are the degree, the Hopf map, $\pi_1(\mathbb{P}^1)$, $[\mathbb{P}^1,\mathbb{P}^1]$ and Morel's line; none on $S^{2,2}=\mathbb{G}_m^{\wedge2}$, which is not connected in the $\mathbb A^1$ sense | Konrad |
| 2026-12-04 | Tables: use the original sources too, or at least record the original attribution. Several sources per table or cell are fine: older ones give the attribution, newer ones are easier to get or explain better (SPEC §13.10) | Konrad |
| 2026-12-04 | Localized and integral values of a cell are both shown, and marked | Konrad |
| 2026-12-06 | Rationalized values are shown in the ℚ view only; a 2-primary base is filled from the integral values | Konrad |
| 2026-12-07 | What needs an expert is recorded in the atlas as `unclear`, not kept as a question for Konrad | Konrad |
| 2026-12-22 | A recent preprint whose author answers for the proofs keeps `status: proved`, with `proofs_unchecked`; the unsigned Lean release of December 2026 does not (SPEC §13.27, §13.42) | Konrad |
| 2026-12-27 | Results of the collection `openai/math`: with a Lean proof they count as true, as far as the Lean statement goes; without one they are treated like a very recent preprint (SPEC §13.42) | Konrad |
| 2026-12-23 | Our own conclusions have a mark of their own, "concluded here"; a table from our programs is a "computation by the atlas" (SPEC §13.43, §13.46) | Konrad |
| 2026-12-06 | An open value ranks after every candidate with a value, so that a bound does not hide a group derived elsewhere (SPEC §2.4) | Konrad |
| 2026-12-07 | `nonzero: true` as a bound, for groups known to be nonzero without a named subgroup or quotient | Konrad |
| 2026-12-23 | An open value may state the order of the $p$-primary torsion (SPEC §2.3.2) | Konrad |
| 2026-12-04 | A sphere with $p<q$ is an error, unless the entry has `regime: stable`: it does not exist as a space | implementation |
| 2026-12-04 | No level for sections over field extensions: they say nothing the sheaf does not say | implementation |
| 2026-12-07 | A pull request may not raise a verification level; `scripts/check_levels.py` refuses it in CI | Konrad |

## The site

| Date | Decision | By |
|---|---|---|
| 2026-12-04 | Static, without a framework; formulas are rendered at build time with KaTeX; plain JavaScript modules in the browser; no request to another server | Konrad |
| 2026-12-04 | The brand hue is 195° (petrol), shared with konradvoelkel.com | Konrad |
| 2026-12-04 | The explorer has rows of buttons (atlas, base, show); hovering previews, a click keeps; the home page opens on the classical unstable atlas. A selected cell stays selected, and a change of atlas selects the corresponding cell, by recorded links only (SPEC §13.8) | Konrad |
| 2026-12-06 | Simple values are plain HTML in KaTeX's font; the data of a grid are one JSON per atlas; zoom and pan draw only the cells in view; the plain table gets its own page `/<atlas>/table/` (the last two are not built, `TODO.md`) | Konrad |
| 2026-12-04 | The boundary of the known stays visible: a window whose last column is full is widened (SPEC §11a) | Konrad |
| 2026-12-16 | A wild guess, in the drawer only, never contradicts what the atlas knows of the same group; the build stops if one does | Konrad |
| 2026-12-07 | The data are static files in `/data/`: no REST service, no MCP server, and no write path for programs beside the form (SPEC §13.26) | Konrad |
| 2026-12-07 | "Download PDF" is the browser's print dialog; no PDF files on the server | Konrad |
| 2026-12-16 | "Rails and board" for the signs of the atlases (SPEC §13.30). Long lists are folded; since 2026-12-23 long pages are split, because folding shortens the look and not the loading | Konrad |
| 2026-12-17 | The console previews no other atlas while hovering: more distracting than useful | Konrad |
| 2026-12-23 | "Dissent" is called "Corrections"; the atlas says "we" | Konrad |
| 2026-12-26 | The ranges from the weight rule for the stems 116, 119, 120, 127 and 128 enter, with $2^4$ to $2^7$ in 120; at least $2^8$ in stem 128 waits (`research/stems-push.md` §18) | Konrad |
| 2026-12-27 | Enter as concluded here: the group in stem 105, a $\mathbb{Z}/4$ in 106, short lists for 95, 98 and 101, and narrower ranges in 112, 113, 121, 127 ($2^{16}$) and 128 ($2^9$) (`research/stems-push.md` §§18 to 21) | Konrad |
| 2026-12-26 | A correction that our own argument settles is marked as concluded by the atlas, not as open: in the end Lean shows what is true | Konrad |
| 2026-12-27 | $\pi_{74}(E_8)$ at the primes from 7 on is entered as concluded here, though it rests only on two computations of ours | Konrad |
| 2026-12-27 | The upper bounds of the 3-primary stable stems are shown as cells, to the end of the grid | Konrad |
| 2026-12-27 | $\mathbf{kq}$ and $\mathbf{kgl}$ over fields are built, with open cells where a source is missing (SPEC §13.62) | Konrad |
| 2026-12-27 | The page of a stable stem names its $v_1$-periodic part (SPEC §13.40) | Konrad |
| 2026-12-27 | A page says when its Lean statement is weaker than its text (SPEC §5.7) | Konrad |
| 2026-12-27 | No measured error rate of the atlas | Konrad |
| 2026-12-27 | Long computations may run, one at a time | Konrad |
| 2026-12-27 | The page of new results opens with a large caveat: not refereed, no claim of originality, only an indicator for researchers of what to look at more closely (SPEC §13.61) | Konrad |
| 2026-12-27 | "New results" stands in the row of buttons under About | Konrad |
| 2026-12-29 | The statement on AI, `/about/ai/`, is signed by Konrad and says "I"; About, New results and the Impressum link to it, no menu does. Claude reads no paper that says language models should not read it | Konrad |
| 2026-12-23 | One faint drawing for each area of the site, no marks beside headings (SPEC §13.51) | Konrad |
| 2026-12-07 | The site is public and indexed. Robots of every kind are allowed, except on `/api/` and `/mod/`; `robots.txt` says yes to search, AI input and AI training; sphere pages with nothing beyond the vanishing range are `noindex` | Konrad |
| 2026-12-04 | The contact address is `mail@spheres.konradvoelkel.com`; its name needs an MX pair of its own in the DNS | Konrad |

## Readers' contributions

| Date | Decision | By |
|---|---|---|
| 2026-12-04 | An accepted suggestion is committed, and the site rebuilt, by the server. Pending ones are public with their metadata only. No CAPTCHA (SPEC §14) | Konrad |
| 2026-12-04 | Senders are at least 18 and give what they write to the public domain under CC0 1.0 | Konrad |
| 2026-12-04 | The publisher is the only writer of the site's folder on the server; a deploy only asks it to build, so that no deploy can undo an accepted suggestion | implementation |
| 2026-12-04 | "Draft with Claude" in the moderation costs at most $5 a day; the model is `claude-opus-5-5` | Konrad; implementation |
| 2026-12-21 | The Claude draft gets an excerpt of the dataset (150,000 tokens): the whole outgrew the model's context | implementation |
| 2026-12-27 | A submission can end as "noted, no change", beside accepted and rejected: useful, but no entry changes | Konrad |
| 2026-12-07 | Konrad is the only moderator for now; a separate Anthropic key when the project grows | Konrad |
| 2026-12-07 | Pull requests are a second door beside the form, with the same rules and no contributor agreement | no explicit word of Konrad's found; in force with `CONTRIBUTING.md` |
| 2026-12-23 | No votes. One link "Report a mistake" beside "Add information"; what the votes had stored is deleted (SPEC §14.3) | Konrad |
| 2026-12-27 | The moderator gets a mail when submissions wait, looked for every six hours; it quotes the reference, which is public at once, and nothing private (SPEC §14.6) | Konrad |

## Repository, licences, code

| Date | Decision | By |
|---|---|---|
| 2026-12-08 | The repository is public, with its whole history. The early commits contain notes on the server and paths of one computer; nothing in them is secret (a scan with gitleaks over all refs found nothing) | Konrad |
| 2026-12-16 | Code is under the Apache License 2.0, the licence of mathlib and TauCeti, so that Lean files can move in both directions. Everything up to `v0.5.0` also stays available under MIT | Konrad |
| 2026-12-23 | Data, texts and pictures are under CC BY 4.0; what a pull request adds to them is given under CC0 1.0 | Konrad |
| 2026-12-06 | `CITATION.cff` names Konrad alone; Claude is in the README's acknowledgements | Konrad |
| 2026-12-07 | Pull requests from forks are checked only on GitHub's own runners, never on ours and never with `pull_request_target`: a fork's code would run with our rights | proposed in an audit; in force |
| 2026-12-23 | The CI is cut into parallel jobs, Lean is built only when its inputs changed, and every night everything is built from scratch; no more work on its speed (`research/fast-ci.md`) | Konrad |
| 2026-12-16 | Python 3.14 here and in CI; 3.13 stays supported, because the server builds the site with it. Node 22 or newer. Exact versions and lockfiles | Konrad; default, SPEC §11 |
| 2026-12-04 | Python: ruff (line length 80) and mypy `strict`, in `check.sh` and CI | Konrad |
| 2026-12-04 | `deal` is the one contract library; `deal.has()` and `deal.pure` are not used, since they swap stdout and the socket for the whole process. The site build switches the contracts off in the process that makes the bundle | implementation |
| 2026-12-04 | Values are terms, the pure core has contracts (`deal`), every item of every atlas has a Lean statement (SPEC §15) | Konrad |

## Lean

The decisions about single definitions, proofs and TauCeti are in [`research/lean-plan.md`](../research/lean-plan.md), with the numbers that code cites.

| Date | Decision | By |
|---|---|---|
| 2026-12-07 | Lean builds on mathlib and TauCeti. Axiom's formalized Stacks project is no dependency; it may be read for statements and routes, never copied | Konrad |
| 2026-12-06 | PaperLib is named as an effort by others; a single definition may be rebuilt after reading; no dependency | Konrad |
| 2026-12-07 | First goal: every statement of the atlas in Lean on formalized notions. End goal: the whole atlas checked by Lean | Konrad |
| 2026-12-07 | TauCeti is pinned to a nightly tag, because its toolchain tags lag far behind its homotopy theory | Konrad |
| 2026-12-07 | TauCeti is built from source; its own fetcher runs remote code without a pin (SPEC §5.4) | recommended; in force |
| 2026-12-11 | `KM` is Morel's unramified sheaf, not the sheaf of symbols; `GW` and `WittSheaf` are `KMW` in degrees 0 and −1 (`research/lean-k-theory-sheaves.md`) | Konrad |
| 2026-12-14 | A placeholder becomes a definition, never an axiom | Konrad |
| 2026-12-15 | The motivic spaces are on separated schemes, so that complex points are Hausdorff | Konrad |
| 2026-12-07 | Companions prove motivic values on TauCeti's definitions; they never change the status of an item (SPEC §5.6) | Konrad |
| 2026-12-27 | The site mentions the conditional Lean proofs (`/lean/#conditional`): they show what would be gained by closing the gap. They count nowhere as proved | Konrad; the place and the wording: implementation |
| 2026-12-28 | The sheaves of motivic cohomology in Lean are defined by Grayson's complexes; that they are Suslin–Voevodsky's is a theorem of Suslin, which is named and not proved (`research/motivic-cohomology-sheaves.md`, SPEC §5.1.3) | Konrad |
| 2026-12-29 | The Betti realization on spectra is built now, so that the maps after completion can be stated; it is built as the right adjoint and not as a functor on the stable homotopy categories (SPEC §5.1.9) | Konrad; the route: implementation |
| 2026-12-07 | On the motivic side, small definitions that say honestly what a notion is are better than placeholders. Since 2026-12-16 no placeholder is left | Konrad |

## Postponed

| Date | Decision | By |
|---|---|---|
| 2026-12-21 | Until Konrad brings them up again: mails to authors about open entries under Corrections; Zenodo and the DOI (and with it `v1.0.0`) | Konrad |
| 2026-12-28 | Until Konrad brings them up again: a command that deletes one submission; the rehearsal of "Go back" on the live site | Konrad |

## Releases

All are previews, announced on `/news/`: `v0.1.0` (2026-12-06), `v0.2.0` (2026-12-07), `v0.3.0` (2026-12-10), `v0.4.0` (2026-12-11), `v0.5.0` (2026-12-16), `v0.6.0` (2026-12-17), `v0.7.0` (2026-12-18), `v0.8.0` (2026-12-20), `v0.9.0` (2026-12-22), `v0.10.0` (2026-12-23), `v0.11.0` (2026-12-27).
