# Atlas of Spheres

<https://spheres.konradvoelkel.com>

The Atlas of Spheres collects what is known about homotopy groups of spheres in several homotopy theories:
motivic (unstable, stable and η-periodic), classical (unstable and stable), $C_2$-equivariant (unstable and
stable) and étale; three more atlases hold the homotopy of the groups acting on spheres,
$\mathrm{SU}(n)$, $\mathrm{SO}(n)$ and $\mathrm{Sp}(n)$, and a small one that of the exceptional groups $G_2$, $F_4$, $E_6$, $E_7$ and $E_8$. Each theory has an atlas of its own, with its values, hypotheses, sources at theorem-level
locators and techniques; the atlases are joined by the maps between the theories (realizations, stabilization,
fixed points, completion), along which values are carried and checked. Every value says whether its source was
read at the stated locator, and whether it is proved in Lean.

## Architecture

One hand-edited YAML file, `data/atlas.yaml`, is the source of truth. `scripts/validate_atlas.py` checks it
against `schema/atlas.schema.json` and against itself (references, indices, status logic, values as terms,
consistency within and across atlases). `scripts/build_browser_data.py` expands families, rules and transport
along the maps into a bundle, and `web/build.mjs` renders the static site from it (KaTeX at build time, a
little vanilla JavaScript, nothing loaded from other servers). `scripts/sync_lean_stubs.py` generates a Lean 4 statement for
every item that can be stated, on definitions from mathlib and TauCeti or built on them in `lean/`;
<!--n:lean.proved-->157<!--/n--> are proved (<!--n:lean.proved.classical-->62<!--/n--> classical ones, with TauCeti's theorems and our proofs of Freudenthal's suspension theorem, of the first stem $\mathbb{Z}/2$ and of the splitting of $\pi_i(S^4)$ and $\pi_i(S^8)$, <!--n:lean.proved.groups-->49<!--/n--> about the classical groups, <!--n:lean.proved.c2-->42<!--/n--> over $C_2$, among them the equivariant suspension theorem, <!--n:lean.proved.motivic-->4<!--/n--> motivic ones about $\mathbb{G}_m$), every other proof is still `sorry`. The write path in `service/` (suggestions, moderation with Claude drafts, expert votes, a publisher that
commits and rebuilds) is live.

## Quick start

Python 3.14 with `uv` (3.13 works too), Node with `npm`; Lean, TauCeti and mathlib only for the Lean build (TauCeti is built from source, a few minutes).

```bash
uv sync --frozen
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json
uv run python scripts/fmt_atlas.py data/atlas.yaml
uv run pytest
uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json
npm ci --ignore-scripts && node web/build.mjs        # the site in dist/
uv run python scripts/sync_lean_stubs.py --check
uv run python scripts/status_numbers.py               # the numbers in STATUS.md
uv run python scripts/lean_history.py                 # the graph of the Lean proofs, after a new one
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
| `lean/README.md` | The Lean side: what is generated, what is written by hand, file by file. |
| `research/` | Open plans and proposals; each says at its top what is decided. `research/archive/` has those that are done or decided. |
| `research/literature/README.md` | Runbook of the literature campaign (`scripts/lit.py`). |
| `THIRD_PARTY_NOTICES.md` | Licences of the dependencies. |

## Contributing

Corrections, sources and values are welcome. The site's ["Add information"](https://spheres.konradvoelkel.com/contribute/)
page needs only a reference and a few words. Pull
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
