# Development plan

Section numbers are stable. The specification is `SPEC.md`; this file records decisions and the
order of work.

## 1. Decisions

| Date | Decision | By |
|---|---|---|
| 2026-12-04 | Seeds: drop the v0.1 cells on $S^{2,2}=\mathbb{G}_m^{\wedge2}$; core seeds are the degree, the Hopf map, $\pi_1(\mathbb{P}^1)$, $[\mathbb{P}^1,\mathbb{P}^1]$ and Morel's line | Konrad |
| 2026-12-04 | Verification: Claude reads each cited statement at its locator before `citation_checked`; `expert_reviewed` is Konrad's | Konrad |
| 2026-12-04 | Web: static, no framework, KaTeX at build time, one vanilla ES module | Konrad |
| 2026-12-04 | Repository: private GitHub `konradvoelkel/motivic-sphere-atlas`; code MIT, data CC BY 4.0; staging with `noindex` | Konrad |
| 2026-12-05 | Project name "Atlas of Spheres", short "spheres"; GitHub repo renamed to `konradvoelkel/spheres` before going public | Konrad |
| 2026-12-04 | Runtime: Python 3.13 + uv for data and Lean tooling, Node 24 for the site; exact pins and lockfiles | default, SPEC §11 |
| 2026-12-04 | English only | default, SPEC §11 |
| 2026-12-04 | Brand hue 195° petrol, shared with konradvoelkel.com (no seventh hue) | Konrad |
| 2026-12-04 | Contact `mail@spheres.konradvoelkel.com`: Fastmail takes `*@*.konradvoelkel.com`; DNS still needs the name's own MX pair (no wildcard MX) | Konrad / DNS check |
| 2026-12-04 | Lean: mathlib `v4.36.0`, Lean `v4.36.0`; placeholders as axioms | implementation |
| 2026-12-04 | Tables: ingest the original sources too whenever possible, at least record the original attribution; several sources per table or cell are fine (older ones give the attribution, newer ones are easier to get or explain better). SPEC §13.10 | Konrad |
| 2026-12-04 | Scope: a family of atlases (motivic, classical, equivariant, étale; unstable and stable), joined by maps; two roadmaps (formalization, open problems) | Konrad |
| 2026-12-04 | Name "Atlas of Spheres"; first round seeds all four new atlases; atlas prefixes in URLs without redirects | Konrad |
| 2026-12-04 | Reader contributions (SPEC §14): accepted ones are committed and the site rebuilt by the server; votes are anonymous counts, one per browser via a random token; pending submissions public with metadata only; Claude API capped at $5/day; no CAPTCHA yet | Konrad |
| 2026-12-04 | Contributions: senders are at least 18 and dedicate what they write (suggestions, doubt reasons) to the public domain under CC0 1.0; consent version 2 (as hAInrich2 D30/D48) | Konrad |
| 2026-12-04 | Explorer: a console of button rows (atlas, base, show) replaces the breadcrumb, hover previews, click keeps; quiet site colours, not full LCARS; sections by default; the home page opens on the classical unstable atlas; a hover-only "wild guesses" button | Konrad |
| 2026-12-04 | Explorer: a selected cell stays highlighted, and switching atlas selects the corresponding cell (from the recorded links only; SPEC §13.8) | Konrad |
| 2026-12-04 | Claude drafts use `claude-opus-5-5` with server-side `fallbacks: "default"`, `web_fetch`/`web_search`; the publisher is the docroot's only writer, Konrad's deploy becomes a rebuild request | implementation |
| 2026-12-04 | Python code quality as in the EiPy notes: ruff (E, F, I, UP, B; line length 80), mypy `strict`, both in `check.sh` and CI; `.python-version` | Konrad |
| 2026-12-04 | Design by contract and Lean extraction (SPEC §15): values as terms, a typed domain, `deal` contracts on the pure core, Lean statements for every item and atlas, derivations as Lean certificates; in the order M5–M9 | Konrad |
| 2026-12-06 | Order of work: the site and the repository ready (M10, M11), then the submissions feature (M12), then public with a DOI (M13), then back to the data (M14); no DOI before the submissions are built | Konrad |
| 2026-12-06 | Lean: PaperLib is referenced (efforts `paperlib_*`) and single definitions may be mirrored after reading; no dependency, no test build | Konrad |
| 2026-12-06 | Aim for a public repository and a Zenodo DOI per release | Konrad |
| 2026-12-06 | Lean library and namespace `AtlasOfSpheres` (was `MotivicAtlas`, after the old repository) | Konrad |

## 2. Milestones

This section is the one roadmap: the order of work and what "done" means for each step. Tasks live in
`TODO.md`, sorted under these milestones; what is done goes to `CHANGELOG.md`.

### Done

M0–M3 of SPEC §10 are implemented (see `STATUS.md`). M4 (comparison and expansion, redefined by
SPEC §13: atlases of their own, maps with transport, `/maps/`) is done except the `freudenthal_range`
rule and the stable-range imports it allows (moved to M14). M5–M8 of SPEC §15.8 (code quality, value
terms, typed domain and contracts, Lean for all items) are done (2026-12-04). M9 (derivations as Lean
certificates, the engine on the typed domain) continues alongside M14.

### M10 — Ready to show (the site)

Done when a homotopy theorist can land on any page, understand what it says and trust what it claims.

1. **Pages of sane size.** Today `/` is 19.6 MB of HTML, 15 MB of it inline grid data, and repeats
   `/classical-unstable/`. The grid data goes into one cacheable JSON per atlas; `/` stops duplicating an
   atlas page. Target: no HTML page above 2 MB.
2. **The shipped build is tested.** The end-to-end smoke runs on the `SPHERES_WRITE=0` tree too, as deployed.
3. **The site explains itself.** Console labels in words (or with a tooltip that links to the legend on
   `/conventions/`); an index of the source tables; a "what's new" page, one entry per release, the first the
   initial release (not yet made); every page shows its version.
4. **Nothing misleading on a cell.** The image of J's family shows "open" on cells whose group is known
   (the status belongs to the group, not to the summand); fix the label.
5. **Expert review, a first round (Konrad).** The seed items in `TODO.md` and a sample (one table per atlas,
   the maps), set to `expert_reviewed` or corrected. Not every item: the site says what is reviewed.

### M11 — Ready to publish the repository (audit, PLAYBOOK §5.10)

Done when nothing in the repository or its history should stay private, and the release metadata exist.

1. **Secret scan** of the whole history (gitleaks or similar; its download needs Konrad's word).
2. **Operational notes out of the repository.** `docs/server/` (server patches, vault steps) belongs to the
   server repo; local paths (home directory, library, external disk) leave CLAUDE.md, SPEC, the runbook,
   the skill, the deploy scripts and `docs/VERIFICATION.md` (a library copy is named by title and SHA-256).
3. **History (Konrad decides):** rewrite it to drop those paths and notes, or publish it as it is.
4. **Names that are hard to change once cited:** the Lean library and namespace are `AtlasOfSpheres`
   (renamed 2026-12-06); the GitHub repository becomes `spheres`, and the server patch's repository remote
   follows it (server repo).
5. **Release metadata.** `CITATION.cff`; `.zenodo.json` (a dataset, CC BY 4.0 for the data, MIT for the code
   named in the description); third-party notices (KaTeX and its fonts; the licences of the locked
   dependencies); versions as tags `vMAJOR.MINOR.PATCH`, the site shows tag and commit.

### M12 — Submissions (the write path, SPEC §14)

Done when readers can vote on statements and suggest information, a moderator can accept it, and an
accepted suggestion reaches the site without Konrad's hands on a terminal.

1. **Design pass (Konrad with Claude).** What the "upvote/downvote" idea adds to the existing ✓/⚑ votes
   (confirm/doubt per statement, one per browser): what is voted on (statements, cell values,
   suggestions), what the counts show and where, whether votes rank anything (open cells, the review
   queue), and the abuse limits.
2. **Build** what the design changes, with tests, on the hardened write path (2026-12-06).
3. **Go live** on the staging site (`noindex`), in the order of the `TODO.md` item (privacy text, vault,
   server patch 0003, `deploy-app.sh`, `DEPLOY_MODE=rebuild`, one real draft, the live smoke), each on Konrad's word; the decisions on the
   database backup and on splitting the build from the deploy key come first. The first public release
   (M13) then has the write path.

### M13 — Public

Done when the site is indexed, the repository is public and the first release has a DOI. Not before M12.

1. Repository public on GitHub (Konrad).
2. Zenodo linked to the repository (Konrad's Zenodo account).
3. Tag `v1.0.0`, the first release, with the write path: Zenodo mints the DOI; it goes into README, `CITATION.cff` and the about page.
4. The site built with `STAGING=0`, `spheres_noindex: false` in the server inventory, deployed (Konrad's word).
5. Announcement (Konrad: where and when).

### M14 — Back to the data

The literature campaign (`research/literature/README.md`); the $C_2$-unstable and étale atlases; the
numerology "whys"; Guillou–Isaksen's charts at weights 15 and 16; the `freudenthal_range` rule and the
stable-range imports (the rest of M4); the PaperLib mirrors on the Lean side. Releases as the data grows.

## 3. How an entry is added

1. Read the source; note version and locator.
2. Add the entry (or family/rule) to `data/atlas.yaml`, `verification.level: unverified` until read.
3. `uv run python scripts/fmt_atlas.py data/atlas.yaml`, then the validator.
4. Log what was read in `docs/VERIFICATION.md`; set `citation_checked` with `by` and `date`.
5. `uv run python scripts/sync_lean_stubs.py --generate`, `lake build` (every item has a statement; SPEC §15.5).
6. `./check.sh`.

Or through the site: a reader's suggestion is drafted (optionally by Claude), edited, validated and
accepted in `/mod/`; the publisher commits it and rebuilds (SPEC §14). Steps 4–5 still apply before
anything becomes `citation_checked`.
