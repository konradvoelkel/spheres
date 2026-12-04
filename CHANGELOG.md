# Changelog

## 2026-12-04 (night) — site deployed without the write path; server role applied with the switch off

- **Reader contributions and expert votes** (SPEC §14). Every result and every cell has **Add information**: a form prefilled with atlas, cell, base and item, all editable, where a reference and a description suffice. Submissions go to a moderation queue (`/mod/`, behind basic auth) and are listed on `/submissions/` (metadata while pending). In moderation, **Draft with Claude** sends the submission to Claude Opus 5.5, which reads the cited source and proposes a contribution in YAML; the moderator edits, validates (findings and diff) and accepts. A publisher process commits accepted contributions to GitHub and rebuilds the site. Claude calls are capped at $5 per day through a ledger that books the worst case first.
- **Expert votes**: ✓ confirm and ⚑ doubt with counts on every entry, family, table value, rule and map rule; one vote per browser (random token, hashed on the server); `/votes/confirmations/` and `/votes/doubts/`; moderators resolve doubts with a public comment.
- `scripts/apply_contribution.py`: apply a contribution file to `data/atlas.yaml` (canonical position, format, validate). `service/`: web, moderation, drafting, publisher, local dev runner with a fake Claude.
- Privacy notice and Impressum describe the write path (local storage only after a vote, what is public when, Claude API, e-mail deleted six months after the decision).
- Hardening after comparing with the sibling projects: at most 16/8 handler threads and a 30 s socket timeout per connection (compete's pattern), rate limits count IPv6 clients per /64 (hAInrich2 D26), a doubt's reason stays private until a moderator publishes it, and accept refuses a contribution that marks an item above `unverified` unless the moderator states what was read; that statement goes into `docs/VERIFICATION.md` with the commit. The smoke test checks that nothing is stored in the browser before the first vote.
- Moderation listens on a socket file (`service.mod --socket`), so other services on the server cannot reach it past basic auth; `site/deploy-app.sh` delivers the service code and its hashed, wheel-only dependencies (`service/requirements.txt`, kept equal to `uv.lock` by a test) and restarts the three units. Server patch `0003` updated to both.
- Licence of contributions (Konrad): senders are at least 18 and dedicate descriptions, values and doubt reasons to the public domain under CC0 1.0; consent version 2 in the form, next to the doubt reason, in the privacy notice, About and Impressum; stored per submission and per reason.
- `SPHERES_WRITE=0` builds the site without the write path (no vote buttons, no "Add information"), for a server that has no `/api` yet; `site/deploy.sh` in files mode refuses any other tree. Found by the live smoke: the first deploy of these pages asked `/api/votes` under a CSP that forbids it.
- `site/deploy.sh`: `DEPLOY_MODE=rebuild` (the server builds `origin/main`) for when the publisher runs; the upload mode now refuses a tree whose `data/` differs from `origin/main`.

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
