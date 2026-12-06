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

## 2. Milestones

M0–M3 of SPEC §10 are implemented (see `STATUS.md`). M4 (comparison and expansion, redefined by
SPEC §13: atlases of their own, maps with transport, `/maps/`) is done except the `freudenthal_range`
rule and the stable-range imports it allows; growing the data is the open work in `TODO.md`.
M5–M9 (SPEC §15.8): code quality, value terms, typed domain and contracts, Lean for all items,
derivations as certificates. M5–M8 are done (2026-12-04); M9 is under way, and the engine moves
onto the typed domain with it.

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
