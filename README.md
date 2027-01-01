# Atlas of Spheres

<https://spheres.konradvoelkel.com>

The Atlas of Spheres is a collection of tables of homotopy groups of spheres: classical, $C_2$-equivariant, motivic
and étale, stable and unstable. Every value comes with its hypotheses, the paper and the theorem or table it was taken
from, and says whether that place was read and whether the value is proved in Lean. There are also tables for the groups
acting on spheres ($\mathrm{SU}(n)$, $\mathrm{SO}(n)$, $\mathrm{Sp}(n)$) and for the exceptional groups, and
[maps between the theories](https://spheres.konradvoelkel.com/maps/), such as realization and stabilization, along
which values are carried and checked.

To look up a group, use the website. This repository holds the data, the programs that build the site, and the Lean library.

## Where to go

| You want to | Go to |
|---|---|
| look up a group | [the site](https://spheres.konradvoelkel.com/), which opens with the classical table |
| know how far to trust a value | [About](https://spheres.konradvoelkel.com/about/) on the site; [`docs/VERIFICATION.md`](docs/VERIFICATION.md) has the log of what was read |
| use the data in a program | [the JSON files](https://spheres.konradvoelkel.com/data/) on the site; their source is `data/atlas.yaml`, which is too big for GitHub to show |
| read or use the Lean proofs | [the list on the site](https://spheres.konradvoelkel.com/lean/), and [`lean/README.md`](lean/README.md) for the files |
| report a mistake or send a source | [the form on the site](https://spheres.konradvoelkel.com/contribute/), no account needed, or an [issue](https://github.com/konradvoelkel/spheres/issues) |
| change the data or the code | [`CONTRIBUTING.md`](CONTRIBUTING.md) |
| keep the site running, or take it over | [`docs/MAINTENANCE.md`](docs/MAINTENANCE.md) |
| cite the atlas | [How to cite](#how-to-cite), below |

## How it is built

The data are edited by hand in one file, `data/atlas.yaml`. The programs in `scripts/` check it, derive further values
from families, rules and the maps between the theories, and write the Lean statements; `web/` makes the static site from
the result, which loads nothing from other servers. `service/` is the form for suggestions, with its moderation and the
publisher that rebuilds the site.

In Lean 4, on mathlib and TauCeti, there are <!--n:lean.statements-->8,588<!--/n--> statements, and
for <!--n:lean.proved-->213<!--/n--> of them there is a proof: <!--n:lean.proved.classical-->66<!--/n--> classical ones,
among them Freudenthal's suspension theorem, the first stem $\mathbb{Z}/2$ and the splittings of $\pi_i(S^4)$ and
$\pi_i(S^8)$; <!--n:lean.proved.groups-->60<!--/n--> about the classical groups; <!--n:lean.proved.c2-->67<!--/n--> over
$C_2$, among them the equivariant suspension theorem; and <!--n:lean.proved.motivic-->9<!--/n--> motivic ones about
$\mathbb{G}_m$. The other statements type-check, and their proofs are still `sorry`.

## Quick start

You need Python 3.14 (3.13 works too) with [`uv`](https://docs.astral.sh/uv/), and Node 22 or newer with `npm`. To see the site locally:

```bash
cp site/site.local.env.example site/site.local.env   # the imprint; the build stops without this file
uv sync --frozen
npm ci --ignore-scripts
uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json
node web/build.mjs                                   # writes dist/
uv run python -m http.server -d dist 8000            # then open http://localhost:8000
```

With the form and the moderation page, and a fake Claude: `uv run python -m service.dev` instead of the last line,
then open <http://127.0.0.1:8796>.
To check a change as CI does: `./check.sh` ([`CONTRIBUTING.md`](CONTRIBUTING.md)).

The Lean library is not needed for the site. With [elan](https://github.com/leanprover/elan) installed, `cd lean && lake exe cache get && lake build` downloads mathlib (several GB)
and builds TauCeti from source, which took an hour on GitHub's machines.

## Documents

For readers:

| File | What it holds |
|---|---|
| [`STATUS.md`](STATUS.md) | What exists, what is checked, what is not; numbers generated from the data. |
| [`docs/VERIFICATION.md`](docs/VERIFICATION.md) | How an item becomes `citation_checked`, and the log of what was read; the older days are in [`docs/verification/`](docs/verification/). |
| [`CHANGELOG.md`](CHANGELOG.md) | Dated, important changes. |
| [`CITATION.cff`](CITATION.cff) | How to cite the atlas. |
| [`LICENSE`](LICENSE), [`LICENSE-DATA.md`](LICENSE-DATA.md), [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) | The licences of the code, of the data, texts and pictures, and of the dependencies. |

For contributors:

| File | What it holds |
|---|---|
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | How to contribute data or code as a pull request, and the rules for data. |
| [`lean/README.md`](lean/README.md) | The Lean side: what is generated, what is written by hand, file by file. |
| [`docs/MAINTENANCE.md`](docs/MAINTENANCE.md) | Release, deploy, go back, raise the pinned versions, recover; the kinds of accounts and keys. |
| [`scripts/README.md`](scripts/README.md) | Which program lies where, and which are needed daily. |
| [`data/README.md`](data/README.md) | Which works stand behind some of the tables. |
| [`data/ext/README.md`](data/ext/README.md) | How each table of Ext and of the stems was made. |
| [`SECURITY.md`](SECURITY.md) | What the site exposes; how to report a problem. |

The project's working papers:

| File | What it holds |
|---|---|
| [`SPEC.md`](SPEC.md) | The rules as they hold: conventions, data model, the family of atlases, write path, Lean. |
| [`docs/DECISIONS.md`](docs/DECISIONS.md) | What was chosen and why, by subject. |
| [`TODO.md`](TODO.md) | Open tasks. |
| [`proofs/`](proofs/README.md) | The proofs behind the values concluded here. |
| [`papers/`](papers/README.md) | Preprints whose theorems are proved in Lean here. |
| [`research/`](research/README.md) | Open plans and notes; its README lists them. |
| [`research/literature/README.md`](research/literature/README.md) | Runbook of the literature campaign (`scripts/lit.py`). |

## Contributing

Corrections, sources and values are welcome. The site's ["Add information"](https://spheres.konradvoelkel.com/contribute/)
page needs only a reference and a few words. You can also open an issue, send a pull request ([`CONTRIBUTING.md`](CONTRIBUTING.md)
has the rules, for data and for code), or write to the address in the [Impressum](https://spheres.konradvoelkel.com/impressum/).
Security problems: [`SECURITY.md`](SECURITY.md).

## Licences

Code: Apache License 2.0, in `LICENSE` (MIT until 2026-12-16). Data (`data/`), and the texts and pictures of the site and the documentation: CC BY 4.0, in `LICENSE-DATA.md`. The mathematics belongs to its
authors; cite them, with the locator.

## How to cite

For a value, cite the source it comes from first; every entry names it, with the theorem or table. For the atlas:

> Konrad Völkel and the Atlas of Spheres Contributors. Atlas of Spheres. <https://spheres.konradvoelkel.com>

with the release and the date. [`CITATION.cff`](CITATION.cff) has the same for programs, and every page of an entry and every
cell on the site offers its own citation, with BibTeX. Releases are the tags `vMAJOR.MINOR.PATCH`; the footer of every
page names the release and the commit it was built from.

## Acknowledgements

The atlas is by [Konrad Völkel](https://www.konradvoelkel.com/), who maintains it, and the Atlas of Spheres Contributors. Entries,
code and checks are drafted with the help of Claude (Anthropic) and checked against the cited sources as
[`docs/VERIFICATION.md`](docs/VERIFICATION.md) records.
