# Status (2026-12-04)

## What exists

| Part | State | Checked by |
|---|---|---|
| `SPEC.md` v0.3 | family of atlases (§13), decisions of 2026-12-04 | Konrad's answers |
| `schema/atlas.schema.json` | schema 2: atlases, maps, map rules, tables | `tests/test_codes.py` (E001) |
| `scripts/validate_atlas.py` | 40 finding codes with file:line; cross-atlas check W065 | one mutation per code; real atlas clean with `--strict` |
| `data/atlas.yaml` | 7 atlases, 15 maps (6 citation-checked), 6 map rules, 13 entries, 12 families, 5 rules, 3 tables (158 values), 10 references | 38 of 39 results `citation_checked`; maps partly `unverified` with notes; log in `docs/VERIFICATION.md` |
| `scripts/build_browser_data.py` | per-atlas pages and cells, links between atlases, transport, open cells | Python goldens |
| `web/` | 160 static pages: home, 7 atlas explorers, entry/family/table/rule pages, maps, open problems, Lean roadmap, contribute, submissions, vote lists; vote buttons and Add information | Node unit tests (13), Playwright smoke (7), link/script/escape checks in the build |
| `service/` | write path (SPEC §14): public API, moderation with Claude drafts, publisher, dev runner | `tests/test_service.py` (24, fake Claude, temp git remotes, thread cap, IPv6 /64, migrations, mod on a socket file, requirements equal to `uv.lock`), Caddy 2 in a container in front of `service.mod --socket` (401/200/403, 2026-12-04), Playwright write-path tests (2, incl. storage before the first vote) against `service.dev` |
| `scripts/apply_contribution.py` | apply a contribution to `data/atlas.yaml` | `tests/test_service.py`, fixture `tests/fixtures/contribution_ok.yaml` |
| `lean/` | Core placeholders, 4 stubs (motivic unstable), mathlib `v4.36.0` | `lake build`; axiom audit consistent |
| `site/deploy-app.sh` | delivers the service code and its dependencies, restarts the three units | dry run against an unreachable host only; never run against the server |
| deploy | live as staging at spheres.konradvoelkel.com since 2026-12-04 (schema-1 site; the family-of-atlases site is not deployed yet) | live smoke 2026-12-04 |

## Not done / not checked

- The write path is not live: the server patch (`docs/server/0003…`) is not applied, no real Claude API call has been made (only the fake client), and the new privacy text awaits Konrad's review.

- The $C_2$-unstable and étale atlases have structure and links but no sourced values of their own.
- See `TODO.md`.
