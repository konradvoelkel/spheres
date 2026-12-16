# Atlas of Spheres

<https://spheres.konradvoelkel.com>

The Atlas of Spheres collects what is known about homotopy groups of spheres in several homotopy theories:
motivic (unstable, stable and η-periodic), classical (unstable and stable), $C_2$-equivariant (unstable and
stable) and étale. Each theory has an atlas of its own, with its values, hypotheses, sources at theorem-level
locators and techniques; the atlases are joined by the maps between the theories (realizations, stabilization,
fixed points, completion), along which values are carried and checked. Every value says whether its source was
read at the stated locator. 

## Architecture

One hand-edited YAML file, `data/atlas.yaml`, is the source of truth. `scripts/validate_atlas.py` checks it
against `schema/atlas.schema.json` and against itself (references, indices, status logic, values as terms,
consistency within and across atlases). `scripts/build_browser_data.py` expands families, rules and transport
along the maps into a bundle, and `web/build.mjs` renders the static site from it (KaTeX at build time, a
little vanilla JavaScript, nothing loaded from other servers). `scripts/sync_lean_stubs.py` generates a Lean 4 statement for
every item that can be stated: the classical ones against real definitions from mathlib and TauCeti
(`lean/AtlasOfSpheres/TauCeti.lean`), 32 of them proved with TauCeti's theorems; the others against placeholder
notions in `lean/AtlasOfSpheres/Core.lean`, proof `sorry`. The write path in `service/` (suggestions, moderation with Claude drafts, expert votes, a publisher that
commits and rebuilds) is live since 2026-12-06: the contribution form, `/submissions/` and the moderation behind a login.

## Quick start

Python 3.13 with `uv`, Node with `npm`; Lean, TauCeti and mathlib only for the Lean build (TauCeti is built from source, a few minutes).

```bash
uv sync --frozen
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json
uv run python scripts/fmt_atlas.py data/atlas.yaml
uv run pytest
uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json
npm ci --ignore-scripts && node web/build.mjs        # the site in dist/
uv run python scripts/sync_lean_stubs.py --check
uv run python scripts/status_numbers.py               # the numbers in STATUS.md
cd lean && lake exe cache get && lake build
```

The write path locally, with a fake Claude (build the site first): `uv run python -m service.dev`.
Everything at once, as CI runs it: `./check.sh`.

## Documents

| File | What it holds |
|---|---|
| `SPEC.md` | The specification (v0.3): conventions, data model, the family of atlases, write path, Lean. |
| `DEVELOPMENT_PLAN.md` | Decisions and milestones as they stand. |
| `STATUS.md` | What exists, what is checked, what is not; numbers generated from the data. |
| `CHANGELOG.md` | Dated, important changes. |
| `TODO.md` | Open tasks only. |
| `docs/VERIFICATION.md` | How an item becomes `citation_checked`, and the log of what was read. |
| `SECURITY.md` | What the site exposes; how to report a problem. |
| `CONTRIBUTING.md` | How to contribute data or code as a pull request, and the rules for data. |
| `research/going-public.md` | Pull requests beside the form, the audit before the repository goes public, the checklist. |
| `research/literature/README.md` | Runbook of the literature campaign (`scripts/lit.py`). |
| `research/archive/` | Notes whose decision is taken (PaperLib and TauCeti for the Lean side, the Lean proof campaign, the data API); the decisions are in `DEVELOPMENT_PLAN.md`. |

## Contributing

Corrections, sources and values are welcome. The site's ["Add information"](https://spheres.konradvoelkel.com/contribute/)
page needs only a reference and a few words (until its form opens, the contact address in the Impressum). Pull
requests to this repository are welcome too, for data and for code: [`CONTRIBUTING.md`](CONTRIBUTING.md) has the
rules. Security problems: [`SECURITY.md`](SECURITY.md).

## Licences

Code: Apache License 2.0, in `LICENSE` (MIT until 2026-12-16). Data (`data/`): CC BY 4.0, in `LICENSE-DATA.md`. The mathematics belongs to its
authors; cite them, with the locator.

## How to cite

`CITATION.cff` says how to cite the atlas as a whole; releases are the tags `vMAJOR.MINOR.PATCH`, and every page
of the site names the release it was built from. A DOI for the dataset will follow with the first public release.
Until then, please do not cite the preview; for corrections, write to the contact address in the site's
[Impressum](https://spheres.konradvoelkel.com/impressum/).

## Acknowledgements

Compiled and maintained by [Konrad Völkel](https://www.konradvoelkel.com/). Entries, code and checks are drafted with
the help of Claude (Anthropic) and checked against the cited sources as `docs/VERIFICATION.md` records.
