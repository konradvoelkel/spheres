# Status (2026-12-04)

## What exists

| Part | State | Checked by |
|---|---|---|
| `SPEC.md` v0.3 | family of atlases (§13), decisions of 2026-12-04 | Konrad's answers |
| `schema/atlas.schema.json` | schema 2: atlases, maps, map rules, tables | `tests/test_codes.py` (E001) |
| `scripts/validate_atlas.py` | 40 finding codes with file:line; cross-atlas check W065 | one mutation per code; real atlas clean with `--strict` |
| `data/atlas.yaml` | 7 atlases, 15 maps (6 citation-checked), 6 map rules, 13 entries, 12 families, 5 rules, 3 tables (158 values), 10 references | 38 of 39 results `citation_checked`; maps partly `unverified` with notes; log in `docs/VERIFICATION.md` |
| `scripts/build_browser_data.py` | per-atlas pages and cells, links between atlases, transport, open cells | Python goldens |
| `web/` | 156 static pages: home, 7 atlas explorers, entry/family/table/rule pages, maps, open problems, Lean roadmap | Node unit tests (13), Playwright smoke (5), link/script/escape checks in the build |
| `lean/` | Core placeholders, 4 stubs (motivic unstable), mathlib `v4.36.0` | `lake build`; axiom audit consistent |
| deploy | live as staging at spheres.konradvoelkel.com since 2026-12-04 (schema-1 site; the family-of-atlases site is not deployed yet) | live smoke 2026-12-04 |

## Not done / not checked

- The $C_2$-unstable and étale atlases have structure and links but no sourced values of their own.
- See `TODO.md`.
