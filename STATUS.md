# Status

What exists, what is checked, what is not. The numbers below are generated from `data/atlas.yaml` by
`scripts/status_numbers.py` (`tests/test_status_numbers.py` fails when they are stale), and so are the counts of Lean
statements and proofs in the prose of this file, each between the comments `<!--n:…-->` and `<!--/n-->` (do not edit
them by hand; `lean/README.md`, "Working in parallel"). What happened when is
in `CHANGELOG.md` and in git; open tasks are in `TODO.md`.

## The data in numbers

<!-- status-numbers:begin -->
| What | Count |
|---|---|
| Atlases | 21: motivic_unstable, motivic_stable, eta_periodic, classical_unstable, classical_stable, c2_unstable, c2_stable, etale, classical_su, classical_so, classical_sp, exceptional, c2_su, c2_spin, c2_sp, c2_exceptional, motivic_sl, motivic_sp, motivic_spin, motivic_exceptional, classical_spectra |
| Entries | 212 (proved 181, open_unknown 31) |
| Families | 416 |
| Tables | 171, with 7976 values |
| Rules | 76 |
| Maps | 70 |
| Map rules | 123 |
| References | 493 (4 not yet seen) |
| Techniques | 33 |
| Notes | 105 (numerology 48, interpretation 31, beyond 26) |
| Problems | 39 (open 18, partly 9, proved 9, refuted 3) |
| Errata | 208 (resolved 203, open 5) |
| Efforts | 125 (formalization 101, tool 24; 2 partly unconfirmed) |
| Formalization targets | 19 |
| Lean statements | 7715 generated; 529 items without a statement (spectrum 229, symbol 146, exceptional 81, c2_group 21, localized 21, map 19, index 5, direct_sum 4, qualifier 2, bound 1); 177 open values, counted as open |

Verification levels (`verification.level`, docs/VERIFICATION.md):

| Section | `citation_checked` | `unverified` |
|---|---:|---:|
| Entries | 211 | 1 |
| Families | 414 | 2 |
| Tables | 158 | 13 |
| Rules | 76 | 0 |
| Map rules | 122 | 1 |
| Exact sequences | 8 | 0 |
| Maps | 70 | 0 |
| Notes | 101 | 4 |
| Problems | 39 | 0 |
| Errata | 208 | 0 |
<!-- status-numbers:end -->

## What exists

| Part | What it is | Checked by |
|---|---|---|
| `SPEC.md` | the rules as they hold: conventions (§1), data model (§2), the family of atlases (§13), write path (§14), contracts and Lean (§15) | the decisions in `docs/DECISIONS.md` |
| `data/atlas.yaml`, `schema/atlas.schema.json` | the single source of truth, schema 2 | the validator; `scripts/fmt_atlas.py --check` |
| `scripts/validate_atlas.py`, `scripts/atlas/` | schema, references, index sanity, status logic, cell consistency, cross-atlas comparison (W065 and the localized comparisons), values as terms, a typed domain with contracts | `tests/test_codes.py` (one mutation per finding code), the other `tests/test_*.py`; the real atlas is clean with `--strict` |
| `scripts/build_browser_data.py` | the bundle: cells per atlas and page, transport along isomorphisms and completions, links between atlases, the coefficients' structured form | Python tests on the bundle and the transport |
| `web/` | the static site: one explorer per atlas (console with atlas, base, coefficients and level; drawer, with a wild guess for a cell without a known value; selection carried across atlases), item pages, `/maps/`, `/open/`, `/lean/`, `/tools/`, `/tables/`, `/notes/`, `/dissent/`, `/refs/`, text pages (with `/news/`, what's new), `/progress/` (how much of its goal each atlas fills, `scripts/atlas/progress.py`, `tests/test_progress.py`); the release or "Unreleased" and the commit in every footer; "Cite this cell" in the drawer and the same `@misc` on item pages and About; per atlas a Source / Reliability / Completeness box; `atlas.json` with release, commit and build date; `/data/` with every cell as JSON, one file for all atlases and one per atlas, and each page's raw data, schema-checked (`tests/test_export_cells.py`, `tests/test_export_pages.py`), readable from other sites (CORS); "Download raw data [JSON]" and "Download PDF" (print layout) at the end of every page; with the write path also `/contribute/`, `/submissions/` | Node unit tests (`web/test/`), Playwright smoke (`web/e2e/`), the build's own checks (links, scripts, escaping, titles, descriptions, canonicals, sitemap, JSON-LD, no page above 2 MB, every plain-HTML formula read as KaTeX reads it); looked at in light, dark and phone width |
| `lean/` | a Lean 4 statement for every item that can be stated, generated, on definitions from mathlib and TauCeti or built here; `lean/README.md` lists the files, SPEC §5.1 says what each definition means and what about it is not proved | `lake build`, the axiom audit (`AtlasAudit.lean`), `scripts/sync_lean_stubs.py --check` |
| `efforts`, `formalization_targets` | formalizations and computational tools elsewhere, each checked against its sources on a date; targets for autoformalization; on `/lean/` and `/tools/others/` | `tests/test_efforts.py`, E090 |
| `service/` | the write path (SPEC §14): public API, moderation with Claude drafts, publisher, local dev runner | `tests/test_service.py` (fake Claude only), Playwright write-path tests against `service.dev`, Caddy in a container in front of `service.mod` |
| `scripts/lit.py` (its parts in `scripts/literature/`), `research/literature/` | the literature campaign: crawl, triage, read, mechanical checks, proposals; campaign data local and gitignored | `tests/test_lit.py` (offline) |
| `scripts/literature/pdf_library.py` | keeps a local folder with the PDF of every cited work, its index, and the list of papers at hand that the atlas does not cite; nothing of it is in git | `tests/test_pdf_library.py` |
| `scripts/frontier.py` | the unknown cells ranked for a literature search | `tests/test_frontier.py` |
| `scripts/find_leads.py`, `scripts/leads_pr.py`, `scripts/leads_gate.py` (shared code in `scripts/leads/`) | the leads pipeline (`research/leads-pipeline.md`): daily leads from arXiv, OpenAlex and GitHub without AI (live); a weekly pull request drafted and reviewed by Claude, and its merge gate (off) | `tests/test_leads.py`, `tests/test_leads_pr.py` (replayed answers, fake Claude, fake GitHub) |
| `scripts/apply_contribution.py` | applies a contribution file to `data/atlas.yaml` | `tests/test_service.py`, fixture `tests/fixtures/contribution_ok.yaml` |
| `site/` | build, deploy (the server's publisher builds `origin/main`), delivery of the service code (`deploy-app.sh`); how: `docs/MAINTENANCE.md` | `./check.sh` (CI and pre-push hook); live smoke after each deploy |

## What is live

The site at `spheres.konradvoelkel.com` is public and indexed since 2026-12-07, with the write path on since 2026-12-06 (server TODO
B57): `/api`, the contribution form, `/submissions/` and `/mod` (behind a login) answer. The publisher on the server
builds the site from `origin/main` and owns the docroot; `site/deploy.sh` asks it to rebuild. The service code on the
server comes from `site/deploy-app.sh`, last run with `9fc1c6c` (2026-12-17); its dry run shows what differs.
The leads pipeline's daily stage A runs there since 2026-12-21 (`spheres-leads`, 05:20 UTC, no AI); its weekly stages B
and C (Claude drafts and reviews a pull request) are off (`research/leads-pipeline.md` §12).

## What is checked

- Every item at `citation_checked` was read at its locator; `docs/VERIFICATION.md` records what was read. The table
  above gives the counts per section. There is no expert-review level (Konrad, 2026-12-07); an item whose Lean
  statements are all proved is shown as "proved in Lean".
- Every finding code of the validator has a failing fixture. The Python code passes ruff and mypy `strict`.
- The Lean statements type-check against mathlib and TauCeti; no axiom of our own is left (2026-12-16). **<!--n:lean.proved-->211<!--/n--> are proved**, with only the
  three standard axioms under them; every other proof is `sorry`:
  - <!--n:lean.proved.classical_unstable-->60<!--/n--> classical unstable: $\pi_i(S^n)=0$ for $i<n$, $\pi_n(S^n)\cong\mathbb{Z}$ for every $n\geq1$, the circle,
    $\pi_3(S^2)\cong\mathbb{Z}$, the Hopf isomorphism $\pi_i(S^2)\cong\pi_i(S^3)$, and Freudenthal's suspension theorem (`Freudenthal.lean`:
    bijective below the edge of the stable range, onto at the edge, and for $n$ even also one step past it, `FreudenthalEven.lean`), bijective at the edge for $S^1$, $S^3$, $S^7$, and
    $\pi_i(S^4)\cong\pi_{i-1}(S^3)\oplus\pi_i(S^7)$, $\pi_i(S^8)\cong\pi_{i-1}(S^7)\oplus\pi_i(S^{15})$ (`HopfSplitting.lean`), and $\pi_{n+1}(S^n)\cong\mathbb{Z}/2$, $\pi_{n+2}(S^n)\cong\mathbb{Z}/2$ for $n\geq3$ (`FirstStem.lean`, `SecondStemValue.lean`); <!--n:lean.proved.classical_stable-->6<!--/n--> classical stable: $\pi^s_1\cong\mathbb{Z}/2$, $\pi^s_2\cong\mathbb{Z}/2$, $\pi^s_k=0$ for $k<0$,
    $\pi^s_0\cong\mathbb{Z}$ and its rational version;
  - <!--n:lean.proved.groups-->60<!--/n--> about the groups acting on spheres (`ClassicalGroupsValues.lean`, `ClassicalStableGroups.lean`, `SpinFive.lean`, `SpinCover.lean`, `BottMap.lean`, `RealificationSix.lean`, `G2LowHomotopy.lean`, `G2PiFive.lean`): the stable range of the stabilization, $\pi_i(\operatorname{SO}(n))$ as a direct sum for $n=2,4,8$,
    $\operatorname{SU}(2)\to S^3$ and $\operatorname{Sp}(1)\to S^3$, and values in degrees 1 to 4; the covering $\operatorname{Sp}(2)\to\operatorname{SO}(5)$
    (conjugation on the Hermitian quaternion matrices of trace zero) with $\pi_4(\operatorname{SO}(5))\cong\mathbb{Z}/2$ and $\pi_3(\operatorname{SO}(n))\cong\mathbb{Z}$ for $n\geq5$; $\pi_4(\operatorname{SU}(n))=0$ for $n\geq3$ by the Bott map
    $\Sigma S^2\cong\operatorname{SU}(2)$, which carries the suspended Hopf map into the image of $\Sigma S^5$ in $\operatorname{SU}(3)$, and $\pi_5(\operatorname{SU}(n))\cong\mathbb{Z}$ for $n\geq3$ (the same argument makes
    $\pi_5(\operatorname{SU}(2))\to\pi_5(\operatorname{SU}(3))$ zero, and the exact sequence of $\operatorname{SU}(2)\to\operatorname{SU}(3)\to S^5$ does the rest); $\pi_4(\operatorname{SO}(n))=0$ for $n\geq6$, because
    $\operatorname{Sp}(1)\to\operatorname{Sp}(2)\to\operatorname{SO}(5)\to\operatorname{SO}(6)$, onto on $\pi_4$, is the realification of $\operatorname{SU}(2)\to\operatorname{SU}(3)$, and $\pi_5(\operatorname{SO}(6))\cong\mathbb{Z}$ by the same square in degree 5;
    $\pi_1$ to $\pi_5$ of $G_2$ (0, 0, $\mathbb{Z}$, 0, 0, also 3-primary), because the stabilizer of a point of $S^6$ is $\operatorname{SU}(3)$ and $\operatorname{SU}(3)\to G_2$ is 5-connected, and in degree 5 by comparing with $\operatorname{SO}(6)\to\operatorname{SO}(7)\to S^6$;
  - <!--n:lean.proved.c2-->67<!--/n--> $C_2$-equivariant (`EquivariantRange.lean`, `EquivariantTrivialTarget.lean`, `EquivariantSignRow.lean`, `EquivariantDegreeRow.lean`, `EquivariantFreudenthal.lean`,
    `EquivariantStableZero.lean`, `EquivariantStableThree.lean`, `EquivariantSignDegree.lean`, `EquivariantStemOne.lean`):
    the degree $\pi^{C_2}_{p,q}(S^{p,q})\cong\mathbb{Z}\oplus\mathbb{Z}$, the rows with a trivial target, the fixed-point map below the underlying dimension, for a source
    without sign coordinates, at the edge, and in negative stable stems; three vanishing rules follow, and the 22 cells of the stable tables in the stems $-1$ and $-2$
    ($\pi^{C_2}_{s,w}\cong\pi^s_{s-w}$ for $s<0$); and the equivariant suspension theorem: the stabilization $\pi^{C_2}_{a,b}(S^{p,q})\to\pi^{C_2}_{a-p,b-q}$ is bijective for
    $a\leq2p-2$, $a-b\leq2(p-q)-2$, $a-b\leq p-2$ and onto when each bound is one larger (both suspensions are, cell by cell of $S^{b\sigma}$); with it three cells of the stem $0$,
    $\pi^{C_2}_{0,0}\cong\mathbb{Z}\oplus\pi^s_0$, $\pi^{C_2}_{0,1}=0$, $\pi^{C_2}_{0,2}\cong\mathbb{Z}$, from unstable values in the range and at its edge, and $\pi^{C_2}_{0,0}\otimes\mathbb{Q}\cong\mathbb{Q}\oplus\mathbb{Q}$;
    and $\pi^{C_2}_{0,3}\cong\mathbb{Z}/2$, $\pi^{C_2}_{1,3}\cong\mathbb{Z}/2$: the based $C_2$-maps $S^{3\sigma}\to S^p$ are the homotopy fibre of the fixed points of $\Omega^\sigma\Omega^\sigma S^p$
    in the whole space, and the boundary map of that fibration is the doubling on $\pi_*(S^p)$ (the free 3-cell of $S^{3\sigma}$ is attached by degree 2);
  - <!--n:lean.proved.motivic-->9<!--/n--> motivic (`MotivicGmValues.lean`), the homotopy sheaves of $S^{1,1}=\mathbb{G}_m$: $\pi_{0,0}=\mathbb{G}_m$, $\pi_{1,1}=\mathbb{Z}$, a point in
    $\pi_{b,b}$ for $b\ge2$, and $0$ off that line.
- <!--n:lean.completed.statements-->289<!--/n--> of the statements (<!--n:lean.completed.items-->36<!--/n--> items of the stable motivic atlas) are about the sphere completed at a prime. They are stated for every
  completion of the sphere, an object of $\operatorname{SH}(k)$ with the universal property of the localization at $\mathbb{1}/\ell$
  (`MotivicCompletion.lean`); that a completion exists is not proved in Lean, and none of these statements is proved.
- Also in Lean, but not a statement of the atlas: the dimension of $\operatorname{Ext}^{s,t}(\mathbb{F}_2,\mathbb{F}_2)$ over the Steenrod algebra for
  $t\le30$, over $\mathbb{C}$ and modulo τ in the same range (`MotivicBitExtMore.lean`, `MotivicBitExt.lean`, from the output of `cmot`), from a resolution found by a program and checked by the kernel, on the three standard axioms.
- What the definitions rest on (SPEC §5.1 in detail, the open comparisons in `research/lean-plan.md` §3.8):

  | Area | Defined here | Proved about it | Not proved |
  |---|---|---|---|
  | Classical | mathlib's and TauCeti's groups, stems and suspension | the <!--n:lean.proved.classical-->66<!--/n--> statements above | the values in positive stems, except for the circle, $\pi_3(S^2)$ and the stems 1 and 2 |
  | $C_2$-equivariant | groups of representation spheres, stable stems, suspensions, fixed points | the groups are the homotopy classes $[S^{a,b},S^{p,q}]^{C_2}_*$; the fixed points commute with the suspensions | that the stable stems do not depend on the start of their sequence; the splittings |
  | Motivic homotopy | sheaves on $\mathrm{Sm}/k$, spaces, fibrant replacement, $\pi_{a,b}$, spectra, $\pi_{s,w}$, the $\eta$-periodic sphere | the point has trivial homotopy; the homotopy sheaves of $\mathbb{G}_m$; the suspension maps are the adjoint ones | that they are the sheaves of the literature (no model structure in Lean) |
  | Milnor and Milnor–Witt K-theory | `KM`, `KMW`, `GW`, `WittSheaf`, on flat and on all morphisms (Morel's unramified sheaves) | the sections over the field; Morel's axioms over a perfect field; in degrees $\le0$ the rings of forms, for $2$ invertible | the Gersten statement that compares them with the sheaf of symbols |
  | Hermitian K-theory | `GWSheaf`, `KSpSheaf`, $\mathbf{KQ}$, its effective cover, Asok and Fasel's sheaves | duality preserves quasi-isomorphisms | `GW00EqGWSm`, `GW1Comparison`; that $\mathbf{KQ}$ is the spectrum of the literature |
  | Realizations, completion | complex, real and $C_2$ realization, unstable and stable; the $\ell$-completed spheres | compatibility of the stable ones with the suspensions | that they come from a realization functor; the link to the étale homotopy type |

  Four companions (SPEC §5.6, `Companions.lean`) prove values on TauCeti's definitions:
  $\mathrm{GW}(\mathbb{R})\cong\mathbb{Z}^2$, $\mathrm{W}(\mathbb{R})\cong\mathbb{Z}$, $\mathrm{W}(\mathbb{C})\cong\mathbb{Z}/2$, $K^M_2(\mathbb{F}_q)=0$. They back items, they do not prove them.

## What is not

- The write path's live checks (a test submission and a report of a mistake rejected, the Playwright smoke
  against the live origin) and the first real "Draft with Claude" are still to do (`TODO.md`); the privacy text for
  the write path awaits Konrad's review.
- The items left `unverified` (table above) say why in their `verification.note`; every map has a
  source read at a locator.
- The $C_2$-unstable atlas has structure and links but no sourced values of its own. The étale atlas is filled by
  ℓ-completion of the classical values; Galois weights over finite fields are not modelled.
- Problems (`problems`) are not in the typed domain (`scripts/atlas/domain.py`) yet.
- Computed values in the coefficients view and on completed bases are display only: no statement, no transport, no
  Lean.
