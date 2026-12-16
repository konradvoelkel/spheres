# Development plan

Section numbers are stable. The specification is `SPEC.md`; this file records decisions and the
order of work.

## 1. Decisions

| Date | Decision | By |
|---|---|---|
| 2026-12-04 | Seeds: drop the v0.1 cells on $S^{2,2}=\mathbb{G}_m^{\wedge2}$; core seeds are the degree, the Hopf map, $\pi_1(\mathbb{P}^1)$, $[\mathbb{P}^1,\mathbb{P}^1]$ and Morel's line | Konrad |
| 2026-12-04 | Verification: Claude reads each cited statement at its locator before `citation_checked`; `expert_reviewed` is Konrad's | Konrad |
| 2026-12-07 | No expert review: `expert_reviewed` is retired; after `citation_checked` the last step is a sorry-free Lean proof on mathlib and TauCeti ("proved in Lean") | Konrad |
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
| 2026-12-06 | Order of work: the site and the repository ready (M10, M11), the submissions (M12), then as much data work as Konrad can think of (M13), then public with a DOI (M14), so that the project can pause after publication | Konrad |
| 2026-12-06 | Releases: tags `vMAJOR.MINOR.PATCH`; `v0.1.0` now, on the staging site; `v1.0.0` is the first public release, with the write path and the DOI | Konrad |
| 2026-12-06 | Votes: confirm and doubt only, no "I want this"; votes change nothing (no status, level or order); confirmations are shown at once, doubts once a moderator has shown them | Konrad |
| 2026-12-06 | History: a secret scan (gitleaks, the pinned release binary checked against its checksums), then right before going public `git filter-repo` drops `docs/server/` and the local path strings | Konrad |
| 2026-12-06 | Pages: simple group values as plain HTML in KaTeX's font, the grid data in one JSON per atlas, `/` loads the same JSON; zoom and pan with only the cells in view drawn; the plain table on its own page `/<atlas>/table/` | Konrad |
| 2026-12-06 | `CITATION.cff`: Konrad alone, with ORCID, affiliation and website as on konradvoelkel.com; Claude in the README's acknowledgements | Konrad |
| 2026-12-06 | Lean: PaperLib is referenced (efforts `paperlib_*`) and single definitions may be mirrored after reading; no dependency, no test build | Konrad |
| 2026-12-06 | Aim for a public repository and a Zenodo DOI per release | Konrad |
| 2026-12-06 | Lean library and namespace `AtlasOfSpheres` (was `MotivicAtlas`, after the old repository) | Konrad |
| 2026-12-07 | Release `v0.2.0`, still a preview: the site may be indexed; `/news/` keeps "addresses may change" until v1.0.0; sphere pages with nothing beyond the vanishing range are `noindex`; `robots.txt` with `Content-Signal` (search, ai-input, ai-train: yes) | Konrad |
| 2026-12-07 | Lean builds on mathlib and TauCeti; Axiom's formalized Stacks project is not a dependency (`research/lean-stacks-comparison.md`); placeholder-free companions state the motivic values on TauCeti's definitions (SPEC §5.6) | Konrad |
| 2026-12-10 | Release `v0.3.0`, still a preview: the first Lean code of the atlas's own beyond mathlib and TauCeti (`Equivariant.lean`, `EquivariantSmash.lean`), announced on `/news/`; the plan is to offer it to TauCeti and later to mathlib | Konrad |
| 2026-12-11 | Release `v0.4.0`, still a preview: the motivic stable stems of algebraically closed fields carried from ℂ (completion at η and base rules, SPEC §13.29), and the motivic homotopy sheaves, the motivic sphere spectrum and the $C_2$-equivariant stable stems defined in Lean; announced on `/news/` | Konrad |
| 2026-12-16 | Release `v0.5.0`, still a preview: every Lean statement of the atlas is written on definitions, no placeholder is left; new stable stems and $C_2$-stems; announced on `/news/` | Konrad |
| 2026-12-16 | All code is under the Apache License 2.0, the licence of mathlib and TauCeti, so that Lean files can move in both directions; data stay CC BY 4.0, data contributions CC0 1.0. Replaces MIT (2026-12-04, 2026-12-07); `v0.5.0` and everything published before stays available under MIT | Konrad |
| 2026-12-07 | Lean proof campaign (`research/archive/lean-proof-campaign.md` §5): no roadmap pull request to TauCeti, no tag watch, no generated proofs, no agent on TauCeti targets, no request for further roadmaps, for now; the pin moves by hand when TauCeti lands Freudenthal or a stem | Konrad |
| 2026-12-07 | Pull requests: what a pull request adds is licensed like the form, CC0 1.0 for data, MIT for code (`CONTRIBUTING.md`); a CI guard (`scripts/check_levels.py`) refuses any rise of a verification level in a pull request | Konrad |
| 2026-12-07 | `v1.0.0` includes the write path; Konrad is the only moderator for now; a separate Anthropic key when the project takes off | Konrad |
| 2026-12-07 | The site leaves staging now, before the repository is public: `STAGING=0`, `spheres_noindex: false`, robots of every kind allowed (except `/api/`, `/mod/`), `/llms.txt`, the sitemap submitted to Google and Bing; imprint data in the gitignored `site/site.local.env` | Konrad |
| 2026-12-07 | Lean, motivic side: new placeholders are welcome; better still, small Lean fragments that define the notions honestly (on mathlib and TauCeti, no axioms) where a statement needs no proof | Konrad |
| 2026-12-08 | No history rewrite: the old server notes and this machine's paths stay in the history (nothing secret in them; gitleaks over all refs found nothing); this replaces the `git filter-repo` part of the decision of 2026-12-06 | Konrad |

## 2. Milestones

This section is the one roadmap: the order of work and what "done" means for each step. Tasks live in
`TODO.md`, sorted under these milestones; what is done goes to `CHANGELOG.md`.

### Done

M0–M3 of SPEC §10 are implemented (see `STATUS.md`). M4 (comparison and expansion, redefined by
SPEC §13: atlases of their own, maps with transport, `/maps/`) is done except the stable-range imports
that the `freudenthal_range` rule (map rules `abh_p1_freudenthal_iso`, `_edge`) allows (moved to M13). M5–M8 of SPEC §15.8 (code quality, value
terms, typed domain and contracts, Lean for all items) are done (2026-12-04). M9 (derivations as Lean
certificates, the engine on the typed domain) continues alongside M13.

### M10 — Ready to show (the site)

Done when a homotopy theorist can land on any page, understand what it says and trust what it claims.

1. **Pages of sane size, and zoom and pan.** Pages of sane size done 2026-12-06: `/` was 20 MB of HTML (15.6 MB
   inline grid data) and is 0.9 MB; simple formulas are plain HTML in KaTeX's fonts, the grid data is one module
   per atlas (per sphere in the paged atlases) with a hashed name, which `/` shares with `/classical-unstable/`;
   the build fails on a page above 2 MB (SPEC §13.23). Zoom and pan done 2026-12-07: the grid is a map (SPEC §13.28).
   Still to do: drawing only the cells in view; the plain table on its own page `/<atlas>/table/`.
2. **The shipped build is tested.** The end-to-end smoke runs on the `SPHERES_WRITE=0` tree too, as deployed.
3. **The site explains itself** (done 2026-12-06): console labels in words, `/tables/`, "What's new", the
   release in every footer, the image of J as "bound only".
4. ~~Expert review, a first round~~: dropped 2026-12-07 (no expert review; the last step is a Lean proof).

### M11 — Ready to publish the repository (audit, PLAYBOOK §5.10)

Done when nothing in the repository or its history should stay private, and the release metadata exist.

1. **Secret scan** of the whole history (gitleaks, approved 2026-12-06).
2. **Operational notes out of the repository** (done 2026-12-06 for the tree): the server notes are out of git
   and go to the server repo; local paths live in the gitignored `CLAUDE.local.md`, and `docs/VERIFICATION.md`
   names a library copy by its SHA-256.
3. **History:** no rewrite (Konrad, 2026-12-08): the old notes and paths stay in the history; gitleaks over all refs
   found nothing (2026-12-08).
4. **Names that are hard to change once cited** (done 2026-12-06): the Lean library `AtlasOfSpheres`, the
   GitHub repository `spheres`, the server's remote for it.
5. **Release metadata.** `CITATION.cff` (done); `.zenodo.json` (a dataset, CC BY 4.0 for the data, Apache 2.0 for the code
   named in the description); third-party notices (KaTeX and its fonts; the licences of the locked
   dependencies); versions as tags `vMAJOR.MINOR.PATCH`, the site shows tag and commit.

### M12 — Submissions (the write path, SPEC §14)

Done when readers can vote on statements and suggest information, a moderator can accept it, and an
accepted suggestion reaches the site without Konrad's hands on a terminal.

1. **Design** (Konrad, 2026-12-06): the ✓/⚑ votes stay as they are, without an "I want this" vote; votes
   change nothing; confirmations count at once, doubts once a moderator has shown them (built the same day).
   Still open: moderators, the database backup, splitting the build from the deploy key, the abuse limits, the
   go-live test draft (questions 16–20).
2. **Build** what the remaining answers change, with tests.
3. **Go live** on the staging site (`noindex`), in the order of the `TODO.md` item (privacy text, vault,
   server patch 0003, `deploy-app.sh`, `DEPLOY_MODE=rebuild`, one real draft, the live smoke), each on Konrad's word; the decisions on the
   database backup and on splitting the build from the deploy key come first. The first public release
   (M14) then has the write path.

### M13 — The data, before going public

Done when the data work Konrad can think of is done (Konrad, 2026-12-06: as much as possible before going
public, so that the project can pause after publication). The literature campaign
(`research/literature/README.md`) and the papers still to obtain; the $C_2$-unstable and étale atlases; the
numerology "whys"; Guillou–Isaksen's charts at weights 15 and 16; the
stable-range imports (the rest of M4); the PaperLib mirrors on the Lean side. Releases
`v0.x` on the staging site as the data grows.

### M14 — Public

Done when the site is indexed, the repository is public and the first release has a DOI. After M13, so that the project can pause after it.

1. Repository public on GitHub (Konrad).
2. Zenodo linked to the repository (Konrad's Zenodo account).
3. Tag `v1.0.0`, the first public release, with the write path: Zenodo mints the DOI; it goes into README, `CITATION.cff` and the about page.
4. The site built with `STAGING=0`, `spheres_noindex: false` in the server inventory, deployed (Konrad's word): done on 2026-12-07, ahead of the repository.
5. Announcement (Konrad: where and when).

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
