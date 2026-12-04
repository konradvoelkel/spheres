# Status (2026-12-04)

## What exists

| Part | State | Checked by |
|---|---|---|
| `SPEC.md` v0.3 | family of atlases (§13), decisions of 2026-12-04 | Konrad's answers |
| `schema/atlas.schema.json` | schema 2: atlases, maps, map rules, tables | `tests/test_codes.py` (E001) |
| `scripts/validate_atlas.py` | 48 finding codes with file:line; cross-atlas check W065 (isomorphisms and ℓ-completion); values compared as terms (W063, W065, W066, W067); localized values (SPEC §13.11: `localization` on items and bases, E034, E035, W068; ranked below integral values, no Lean, marked ∧₂ / [1/p] in the grid; no data uses it yet); builds the typed domain after a clean run | one mutation per code; real atlas clean with `--strict` |
| `scripts/atlas/terms.py`, `domain.py` | values as terms (SPEC §15.2), the typed domain (§15.3), `deal` contracts on the core (§15.4); ruff and mypy `strict` on every Python file | `tests/test_terms.py` (33), `tests/test_contracts.py` (30, Hypothesis), `tests/test_domain.py` (11); every atlas value parses and round-trips |
| `data/atlas.yaml` | 7 atlases (display windows widened 2026-12-04, 6166 cells), 15 maps (6 citation-checked), 8 map rules, 19 entries, 20 families, 8 rules, 4 tables (380 values), 23 references, 15 techniques with summaries, 7 notes (3 numerology, 4 interpretation) | 58 of 59 results, the 15 technique summaries and 6 of 7 notes `citation_checked` (E046 keeps quotations short); maps partly `unverified` with notes; log in `docs/VERIFICATION.md` |
| `scripts/build_browser_data.py` | per-atlas pages and cells, links between atlases, transport, open cells | Python goldens |
| `web/` | 160 static pages: home (opens on the classical unstable explorer), 7 atlas explorers with the console (atlas, base, show; hover previews; hover-only wild guesses; a selected cell carried to the corresponding cell of another atlas; folds to one line on a phone), a sphere selector next to the heading of paged atlases, a drawer grouped by atlas with collapsed notes, entry/family/table/rule pages, maps, open problems, Lean roadmap, contribute, submissions, vote lists; vote buttons and Add information | Node unit tests (14), Playwright smoke (16, incl. console previews and guesses, the selection across atlases, bases on cross-atlas links, search metadata, drawer order, sphere selector, phone width), link/script/escape and search-metadata checks in the build (titles, descriptions, canonicals, sitemap, JSON-LD); looked at in light, dark and phone width |
| `service/` | write path (SPEC §14): public API, moderation with Claude drafts, publisher, dev runner | `tests/test_service.py` (25, fake Claude, temp git remotes, thread cap, IPv6 /64, migrations, mod on a socket file, requirements equal to `uv.lock`), Caddy 2 in a container in front of `service.mod --socket` (401/200/403, 2026-12-04), Playwright write-path tests (2, incl. storage before the first vote) against `service.dev` |
| `scripts/lit.py`, `research/literature/` | literature campaign: crawl, triage, read (subagent `literature-reader`), mechanical checks, proposals; data local and gitignored | `tests/test_lit.py` (15, offline; one-off HTTP errors retried, unavailable papers rechecked after 24 h); seeds crawled 2026-12-04; pilot: one paper read by the Sonnet reader; its two proposed values verified at the PDF and applied (`motivic_stable_pi_6_4`, `motivic_stable_pi_3_1`, plus `_c` at C); its range and map findings not yet drafted |
| `scripts/apply_contribution.py` | apply a contribution to `data/atlas.yaml` | `tests/test_service.py`, fixture `tests/fixtures/contribution_ok.yaml` |
| `lean/` | Core placeholders per atlas kind; 443 generated statements for entries, table cells, families, rules and map rules in all atlases (300 on mathlib notions only, the classical unstable ones; 17 items skipped with a reason); mathlib `v4.36.0`; shown on `/lean/` and every item page from `build/lean.json` (`scripts/atlas/lean_report.py`, SPEC §5.5) | `lake build`; axiom audit 2026-12-04 (all `sorry`; the placeholders `lean_report` computes agree with it on all 441 audited statements); `tests/test_lean_sync.py` (10), `tests/test_lean_render.py` (35), `tests/test_lean_report.py` (13), `web/test/lean.test.mjs` (6) |
| `site/deploy-app.sh` | delivers the service code and its dependencies, restarts the three units | dry run against an unreachable host only; never run against the server |
| deploy | live as staging at spheres.konradvoelkel.com since 2026-12-04; `762614c` (as `aac8c7b`, plus the Lean statements for every item, the typed domain and contracts, base `char2_field`) since 2026-12-04 (late night), built without the write path (`SPHERES_WRITE=0`) | live smoke 2026-12-04 after `762614c`: 14 passed, the 2 write-path tests skip on a live origin |
| server | role `spheres` with the write path applied (server `a648f05`, `6ac327b`), switch `spheres_write` off: `make site` changed nothing | `make check`, `make dry`/`make site TAGS=spheres` changed=0 |

## Schema features for the literature lanes (2026-12-04; no data uses them yet)

- Exponent rules (`kind: exponent`, SPEC §2.4.1): E069 against entries, tables and families; drawer and rule page; no Lean; expressions gain `//` and `adams_m`, `landweber_b`. Checked by `tests/test_exponent.py`, a scratch build with Selick and Cohen–Moore–Neisendorfer rules (the Toda tables satisfy both).
- Status `announced` (SPEC §2.2.1): between proved and conditional; may stand beside a proved value on its cell (W043 if they differ), which the resolver prefers; `✓*`, badge, legend, filter, contribution form, conventions. Checked by `tests/test_announced.py`.
- Templated bounds for families (SPEC §2.3.1): `@{expr}` in `value.bounds`, filled per cell, in the drawer ("Known"), on family and table pages. Checked by `tests/test_family_bounds.py` and a scratch build with an Adams image-of-J family.
- Map-rule properties `nonzero` and `image_in: {multiple}` (SPEC §13.12): E085, W086, E050; `/maps/`, drawer, Lean (`≠ 0`, `(n : ℤ) • y`, not yet type-checked by `lake build`: no data uses them). Checked by `tests/test_map_constraints.py`.
- Families against localized values (SPEC §13.11): E062 and W063 only for equal localizations, otherwise W068 after localizing; an open integral family against a 5-primary 0 is clean (A-31's stem 116 may now be entered). Checked by `tests/test_localization.py` (9 cases).
- Problems without a cell (`problems`, SPEC §13.13): status open/proved/refuted/partly, dated history with located sources, `about` atlases or cells; E014, E020, E023, E025, E045, E046, W087; on `/open/`, in the drawer of the cells named, under "Cited by" on `/refs/`; contributions may add them. Not in the typed domain (`domain.py`) yet. Checked by `tests/test_problems.py` and a scratch build.
- Citation roles (`role`, `second_hand`) and a table cell's own `citations` (SPEC §13.10): E088, E089, E014; drawer, table page, citation lists, `/refs/`. The Toda tables do not use them yet. Checked by `tests/test_cell_citations.py`.
- SPEC §13.11 says over which fields the motivic Adams completion is the 2-completion (Hu–Kriz–Ormsby, not yet read for the atlas); text only, no `eta` flag.

## Not done / not checked

- The write path is not live: the server role has it, but the switch is off (vault entries, deploy key and the switch are Konrad's); `site/deploy-app.sh` has never run against the server; no real Claude API call has been made (only the fake client); the new privacy text awaits Konrad's review.

- The $C_2$-unstable atlas has structure and links but no sourced values of its own. The étale atlas is filled by
  ℓ-completion of the classical values (map rule `bousfield_kan_completion`, family `etale_s1_aspherical`); Galois weights
  over finite fields are not modelled.
- See `TODO.md`.
