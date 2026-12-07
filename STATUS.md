# Status

What exists, what is checked, what is not. The numbers below are generated from `data/atlas.yaml` by
`scripts/status_numbers.py` (`tests/test_status_numbers.py` fails when they are stale). What happened when is
in `CHANGELOG.md` and in git; open tasks are in `TODO.md`.

## The data in numbers

<!-- status-numbers:begin -->
| What | Count |
|---|---|
| Atlases | 8: motivic_unstable, motivic_stable, eta_periodic, classical_unstable, classical_stable, c2_unstable, c2_stable, etale |
| Entries | 86 (proved 64, open_unknown 22) |
| Families | 99 |
| Tables | 41, with 2060 values |
| Rules | 22 |
| Maps | 16 |
| Map rules | 42 |
| References | 194 (7 not yet seen) |
| Techniques | 28 |
| Notes | 47 (interpretation 18, numerology 15, beyond 14) |
| Problems | 19 (proved 8, partly 6, open 4, refuted 1) |
| Errata | 34 (resolved 18, open 16) |
| Efforts | 115 (formalization 93, tool 22; 42 partly unconfirmed) |
| Formalization targets | 18 |
| Lean statements | 741 generated, 175 items skipped (localized 101, open 60, symbol 7, expression 3, qualifier 2, direct_sum 1, exponent 1) |

Verification levels (`verification.level`, docs/VERIFICATION.md):

| Section | `citation_checked` | `unverified` |
|---|---:|---:|
| Entries | 85 | 1 |
| Families | 97 | 2 |
| Tables | 40 | 1 |
| Rules | 22 | 0 |
| Map rules | 41 | 1 |
| Maps | 14 | 2 |
| Notes | 44 | 3 |
| Problems | 19 | 0 |
| Errata | 34 | 0 |
<!-- status-numbers:end -->

## What exists

| Part | What it is | Checked by |
|---|---|---|
| `SPEC.md` v0.3 | the specification: conventions (§1), data model (§2), the family of atlases (§13), write path (§14), contracts and Lean (§15) | Konrad's decisions, dated in the text |
| `data/atlas.yaml`, `schema/atlas.schema.json` | the single source of truth, schema 2 | the validator; `scripts/fmt_atlas.py --check` |
| `scripts/validate_atlas.py`, `scripts/atlas/` | schema, references, index sanity, status logic, cell consistency, cross-atlas comparison (W065 and the localized comparisons), values as terms, a typed domain with contracts | `tests/test_codes.py` (one mutation per finding code), the other `tests/test_*.py`; the real atlas is clean with `--strict` |
| `scripts/build_browser_data.py` | the bundle: cells per atlas and page, transport along isomorphisms and completions, links between atlases, the coefficients' structured form | Python tests on the bundle and the transport |
| `web/` | the static site: one explorer per atlas (console with atlas, base, coefficients and level; drawer, with a wild guess for a cell without a known value; selection carried across atlases), item pages, `/maps/`, `/open/`, `/lean/`, `/tools/`, `/tables/`, `/notes/`, `/dissent/`, `/refs/`, text pages (with `/news/`, what's new); the release or "Unreleased" and the commit in every footer; "Cite this cell" in the drawer and the same `@misc` on item pages and About; per atlas a Source / Reliability / Completeness box; `atlas.json` with release, commit and build date; `/data/` with every cell as JSON, one file for all atlases and one per atlas, and each page's raw data, schema-checked (`tests/test_export_cells.py`, `tests/test_export_pages.py`), readable from other sites (CORS); "Download raw data [JSON]" and "Download PDF" (print layout) at the end of every page; with the write path also `/contribute/`, `/submissions/`, `/votes/` | Node unit tests (`web/test/`), Playwright smoke (`web/e2e/`), the build's own checks (links, scripts, escaping, titles, descriptions, canonicals, sitemap, JSON-LD, no page above 2 MB, every plain-HTML formula read as KaTeX reads it); looked at in light, dark and phone width |
| `lean/` | `Core.lean` placeholders for the motivic, $C_2$ and étale atlases; `TauCeti.lean` the classical objects on TauCeti (homotopy groups of spheres, stable stems, stabilization); one generated statement per item or table cell that can be stated; 30 classical proofs from TauCeti, the rest `sorry`; TauCeti pinned to a nightly tag, mathlib through it | `lake build`; `scripts/sync_lean_stubs.py --check`; the axiom audit (`--status-from-lean`); `tests/test_lean_*.py` |
| `efforts`, `formalization_targets` | formalizations and computational tools elsewhere, each checked against its sources on a date; targets for autoformalization; on `/lean/` and `/tools/` | `tests/test_efforts.py`, E090 |
| `service/` | the write path (SPEC §14): public API, moderation with Claude drafts, publisher, local dev runner | `tests/test_service.py` (fake Claude only), Playwright write-path tests against `service.dev`, Caddy in a container in front of `service.mod` |
| `scripts/lit.py`, `research/literature/` | the literature campaign: crawl, triage, read, mechanical checks, proposals; campaign data local and gitignored | `tests/test_lit.py` (offline) |
| `scripts/frontier.py` | the unknown cells ranked for a literature search | `tests/test_frontier.py` |
| `scripts/apply_contribution.py` | applies a contribution file to `data/atlas.yaml` | `tests/test_service.py`, fixture `tests/fixtures/contribution_ok.yaml` |
| `site/` | build, quick check, deploy (`DEPLOY_MODE=rebuild`: the server's publisher builds `origin/main`; `files` uploaded the static tree before the write path), delivery of the service code (`deploy-app.sh`) | `./check.sh` (CI and pre-push hook); live smoke after each deploy |

## What is live

The site at `spheres.konradvoelkel.com` is staging (`noindex`), with the write path on since 2026-12-06 (server TODO
B57): `/api`, the contribution form, `/submissions/` and `/mod` (behind a login) answer. The publisher on the server
builds the site from `origin/main` and owns the docroot; `site/deploy.sh` asks it to rebuild. The service code on the
server comes from `site/deploy-app.sh`, last run 2026-12-07 at `1fdc119`.

## What is checked

- Every item at `citation_checked` was read at its locator; `docs/VERIFICATION.md` records what was read. The table
  above gives the counts per section. There is no expert-review level (Konrad, 2026-12-07); an item whose Lean
  statements are all proved is shown as "proved in Lean".
- Every finding code of the validator has a failing fixture. The Python code passes ruff and mypy `strict`.
- The Lean statements type-check against mathlib, TauCeti and the placeholders. 31 are proved: 30 classical unstable
  ($\pi_i(S^n)=0$ for $i<n$, $\pi_n(S^n)\cong\mathbb{Z}$, the circle, $\pi_3(S^2)\cong\mathbb{Z}$ and the Hopf isomorphism
  $\pi_i(S^2)\cong\pi_i(S^3)$) and $\pi^s_k=0$ for $k<0$, from connectivity; the audit finds only the three standard
  axioms under them. Every other proof is `sorry`.
- Four companions (SPEC §5.6, `lean/AtlasOfSpheres/Companions.lean`) prove motivic values on TauCeti's definitions,
  without placeholders: GW(ℝ) ≅ ℤ², W(ℝ) ≅ ℤ, W(ℂ) ≅ ℤ/2, K₂ᴹ(𝔽_q) = 0. They back items, not prove them.

## What is not

- The write path's live checks (a vote and a doubt through moderation, a test submission rejected, the Playwright smoke
  against the live origin) and the first real "Draft with Claude" are still to do (`TODO.md`); the privacy text for
  the write path awaits Konrad's review.
- The items left `unverified` (table above) say why in their `verification.note`; several maps are among them.
- The $C_2$-unstable atlas has structure and links but no sourced values of its own. The étale atlas is filled by
  ℓ-completion of the classical values; Galois weights over finite fields are not modelled.
- Problems (`problems`) are not in the typed domain (`scripts/atlas/domain.py`) yet.
- Computed values in the coefficients view and on completed bases are display only: no statement, no transport, no
  Lean.
- The Lean job's TauCeti cache in CI (keyed on `lean/lake-manifest.json`, `lean/lean-toolchain` and the imports of
  `TauCeti.lean` and `Companions.lean`) has not run on GitHub yet; the build was checked locally only.
