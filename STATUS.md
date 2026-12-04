# Status (2026-12-04)

## What exists

| Part | State | Checked by |
|---|---|---|
| `SPEC.md` v0.2 | written, decisions recorded | Konrad's answers of 2026-12-04 |
| `schema/atlas.schema.json` | Draft 2020-12, strict (`additionalProperties: false`) | `tests/test_codes.py` (E001) |
| `scripts/validate_atlas.py` | 35 finding codes with file:line, `--format text/json/github` | one mutation per code; real atlas clean with `--strict` |
| `scripts/fmt_atlas.py` | canonical key order, order check | atlas canonical in CI |
| `data/atlas.yaml` | 12 entries, 9 families, 2 rules, 8 external targets, 7 references | 22 of 23 results and all 8 external targets `citation_checked`; 2 of 5 sheaf evaluations (log in `docs/VERIFICATION.md`); the rest `unverified` with reasons |
| `scripts/build_browser_data.py` | bundle with cell table (853 cells), computed realization targets, Lean stubs | Python goldens |
| `web/` | 117 static pages, explorer, entry/family/rule pages, techniques, references, projection, Lean roadmap | Node unit tests (11), Playwright smoke (3), link and script checks in the build |
| `lean/` | Core placeholders, 4 stubs, mathlib `v4.36.0` | `lake build` green; axiom audit consistent |
| `site/build.sh`, `site/deploy.sh` | precompression; canonical rsync line, `DRY_RUN` strict | first deploy 2026-12-04 (568 files, dry run read first) |
| `.github/workflows/ci.yml` | data+site job and Lean job | not yet run on GitHub |

## Not done / not checked

- Live as staging since 2026-12-04 at https://spheres.konradvoelkel.com (dataset `498ae0f`): `noindex`, banner, `robots.txt` disallows all. Checked live: Playwright explorer and no-JS tests under the real CSP, all 116 sitemap pages 200 with one `h1`, Brotli served, own 404 page.
- The Impressum uses the postal address of the sibling sites; Konrad to confirm it for this site.
- See `TODO.md` for open work.
