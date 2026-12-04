# Changelog

## 2026-12-04 (evening)

- **Atlas of Spheres**: schema 2, a family of seven atlases (motivic, classical and $C_2$, unstable and stable, plus étale) joined by 15 maps. Tables and map rules as new item kinds; values carried across proved isomorphisms; W065 when two atlases disagree across one.
- New sourced data: Hatcher's tables after Toda (unstable $n\le8,i\le12$; stable stems $\le19$), Freudenthal; Morel's stable zero line and Röndigs–Spitzweck–Østvær's first stem; Dugger–Isaksen's comparison theorem and part of their Table 1 (Araki–Iriye); Quick's étale realization of spheres.
- Site: home with all atlases, explorers per atlas, cell links to other atlases (also as `#cell=` addresses), `/maps/`, `/open/`; About and Conventions rewritten.
- Impressum: the address lines showed as `<br>` text; fixed, and the build now fails on escaped tags. Citation box: sources first (with `\cite[locator]`), then the atlas page without a `note` field.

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
