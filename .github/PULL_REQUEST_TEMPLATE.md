<!-- Thank you. CONTRIBUTING.md has the rules; the checklist below is the short form. -->

## What this changes

<!-- In a few words. For data: which atlas, which cells or results. For code: what and why (SPEC.md § if it applies). -->

## Sources (for data)

<!-- One line per source: authors, title, year, arXiv id or DOI, and the locator (theorem, table, page) of each value. Say which version you read. -->

## Checklist

- [ ] Every new or changed value cites a source with a locator, and states its hypotheses.
- [ ] Every item I added or changed stays at `verification.level: unverified`, with a note on what I read.
- [ ] I did not add or change any `lean.statement`.
- [ ] `scripts/fmt_atlas.py` and `scripts/validate_atlas.py --strict` pass (CI runs `./check.sh`).
- [ ] Changes to lockfiles, workflows or the build, if any, are in a pull request of their own.
- [ ] I agree to the licence terms in CONTRIBUTING.md: what I add to `data/` is dedicated to the public domain under CC0 1.0; code is under the Apache License 2.0.
