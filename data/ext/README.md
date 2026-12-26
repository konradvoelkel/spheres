# The tables of Ext and of the stems: where each comes from

37 files: computed by the atlas, cut from published data, or copied from papers. **None is edited by hand.** The programs' docstrings say what a table means; the fields at the top of each JSON file name its program, its range and its sources. Most files have a test in `tests/`.
How the tables are used: `SPEC.md` §13.38 and after.

The site does not need any of the programs below: it reads these files. They matter only if a table is to be extended or checked.

## Made by a script of this repository alone

`uv run python scripts/NAME.py --write` makes them again, `--check` compares. No input from outside.

| Files | Script | Cost |
|---|---|---|
| `classical-2`, `classical-A1-2`, `classical-A2-2`, `motivic-c-2`, `motivic-c-A1-2`, `motivic-c-A2-2` | `ext_motivic.py` | about a minute for `--check` |
| `motivic-r-2`, `motivic-r-generators-2` | `ext_motivic_r.py` | half a minute for `--check` |
| `motivic-r-adams-2` | `ext_motivic_r_adams.py --write`, with the products of `ext_motivic_r_products.py` and the rules of `ext_motivic_r_groups.py`; the printed values it uses are in the first script | two to four minutes |
| `low-stems-2` | `low_stems.py` (without `--write`; it writes by default) | reads `motivic-c-large.csv.gz`, `mod-tau-2`, `names-c-2` |

The tests compute only a small range anew. `EXT_FULL=1 uv run pytest tests/test_ext_motivic.py tests/test_ext_subalgebras.py` computes the whole range of the first line (about 70 seconds more).

## Made from the output of the atlas's programs

Three programs in Rust, each in a public repository with a README on its use and its checks:

| Program | Computes | Repository |
|---|---|---|
| `cmot` | Ext over the C-motivic Steenrod algebra at 2 | [`sseq`](https://github.com/konradvoelkel/sseq) (a fork), `ext/examples/cmot.rs` |
| `algnov` | the algebraic Novikov spectral sequence at 2, that is the Adams spectral sequence of the cofibre of τ | [`algnov`](https://github.com/konradvoelkel/algnov) |
| `oddnov` | the same at an odd prime | [`oddnov`](https://github.com/konradvoelkel/oddnov) |

| Files | Program and commit | Then here | Cost of the run |
|---|---|---|---|
| `motivic-c-large.csv.gz`, `large-2` | `cmot`, `bc1744f507`, to stem + filtration 267; `cmot_table.py` of the same repository turns its output into a table | `ext_large.py TABLE.csv --tmax 267 --commit bc1744f507 --reference DIR`, DIR = Zenodo 8021736 | about 60 hours in several parts, up to 49 GB of memory and a graphics card. To 205: 35 minutes, 7.5 GB |
| `mod-tau-2` | `algnov` to stem 115, s ≤ 40, r ≤ 14, then its `scripts/cmot_basis.py` and `cmot_maps.py`; commit `a9d38f4-dirty` | `mod_tau_tables.py TABLES MAPS COFIBRES` | to stem 120: 2.5 minutes, 2.6 GB (3.2 GB with names) |
| `mod-tau-cofibre-2`, `-eta`, `-nu` | the same, then `scripts/cofibre_tables.py`; commit `5d42756` | the same command | not recorded |
| `adams-novikov-3` to `-23` | `oddnov` through its `scripts/far.py`, `stems.py`; commit `51a534e` for p = 3, 5, 11, 17, 19, 23 and `fea9dff` for 7, 13 | `odd_prime_tables.py RUNS` | 2 to 12 minutes, 1 to 4 GB; `program_run` in each file |
| `stem-bounds-2` | `algnov-150.csv`, stored in the repository of `algnov` at `20a36be` (21 minutes, 11 GB) | `ext_bounds.py --reference DIR --algnov FILE --tmf DIR2 --write`, DIR = Zenodo 8021736, 6987157, 6987227; DIR2 = 14272279 | the script itself: not recorded |

**What cannot be repeated exactly.**

- `mod-tau-2` says `a9d38f4-dirty`: the program had changes that were not committed. The changes are not known. The file records the SHA-256 of its five inputs (`inputs_sha256`), so a new run can be compared with them.
- The comparison between `cmot` and `algnov` needs the stored resolution of `cmot` (16 GB to stem + filtration 232). It is not published; `cmot` computes it again.
- The settings of the parts of the 60-hour run are not recorded. The result does not depend on them.

## Measured

| Files | What |
|---|---|
| `cmot-timing`, `algnov-timing` | time and memory of the programs, shown on `/tools/`. The field `method` says how. `algnov` measures itself with its `scripts/measure.py`; for `cmot` the times come from the program's own reports, and no script is kept |

## Cut from published data

Download the record from Zenodo by hand and unpack it into a folder. All are under CC BY 4.0. Each file names its record, authors and what was changed.

| Files | Zenodo | Script |
|---|---|---|
| `iwx-classical-e2-2`, `iwx-classical-einfty-2`, `iwx-motivic-c-e2-2`, `iwx-motivic-c-e2-stems-2` | [6987157](https://zenodo.org/records/6987157), Isaksen, Wang, Xu | `ext_reference.py DIR` |
| `lin-classical-e2-rank-2`, `lin-classical-e2-stems-2` | [7865526](https://zenodo.org/records/7865526), Lin | `ext_reference.py DIR` |
| `bcc-classical-e2-rank-2` | [8021736](https://zenodo.org/records/8021736), Beauvais-Feisthauer, Chatham, Chua | `ext_reference.py DIR` |
| `names-c-2` | 6987157; the names are theirs, matched to the classes of `motivic-c-large.csv.gz` | `ext_names.py --reference DIR` |
| `stem-ranges-lwx-2` | [14272279](https://zenodo.org/records/14272279), Lin, Wang, Xu | `ext_published_ranges.py DIR --write` |

## Copied from papers

| Files | Source |
|---|---|
| `stable-stems-table8` | Isaksen, *Stable stems*, arXiv 1407.8418v2, Table 8, from the text layer of the PDF |
| `motivic-r-belmont-isaksen` | Belmont and Isaksen, arXiv 2001.03606v1; one misprint corrected, listed in the file |

## The same programs elsewhere

`scripts/ext_certificate.py`, `ext_certificate_motivic.py` and `ext_certificate_cmot.py` write data for Lean (`lean/AtlasOfSpheres/Theory/Steenrod/`); Lean checks them and trusts none of the programs. Their docstrings have the commands.
