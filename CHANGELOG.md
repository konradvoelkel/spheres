# Changelog

## 2026-12-04 (later)

- DNS for `spheres.konradvoelkel.com` live: A, AAAA and the Fastmail MX pair, applied from the server repo.
- Server role `spheres` applied: HTTPS, strict CSP, `noindex`.
- First deploy: https://spheres.konradvoelkel.com live as staging, dataset `498ae0f`. The Playwright smoke can now run against a live origin (`SMOKE_BASE_URL`, optional `SMOKE_PIN_IP`).

## 2026-12-04

- Specification v0.2 (`SPEC.md`) with the decisions of the day.
- JSON Schema, validator (35 codes), formatter, Python tests.
- Seed atlas read against Morel (author manuscript), Asok–Fasel (Duke 2014, JAMS 2015, ICM survey), Asok–Bachmann–Hopkins (v3) and Hatcher; log in `docs/VERIFICATION.md`.
- Static site (explorer, entry/family/rule pages, techniques, references, projection, Lean roadmap), build and deploy scripts, Playwright smoke.
- Lean 4 statement registry against placeholders, sync script with axiom audit, CI workflow.
