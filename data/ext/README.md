# The tables of Ext and of the stems: where each comes from

44 files: computed by the atlas, cut from published data, or copied from papers. **None is edited by hand.** The programs' docstrings say what a table means; the fields at the top of each JSON file name its program, its range and its sources. Most files have a test in `tests/`.
How the tables are used: `SPEC.md` §6.1 and after.

The site does not need any of the programs below: it reads these files. They matter only if a table is to be extended or checked.

## Made by a script of this repository alone

`uv run python scripts/tables/NAME.py --write` makes them again, `--check` compares. No input from outside.

| Files | Script | Cost |
|---|---|---|
| `classical-2`, `classical-A1-2`, `classical-A2-2`, `motivic-c-2`, `motivic-c-A1-2`, `motivic-c-A2-2` | `ext_motivic.py` | about a minute for `--check` |
| `motivic-r-2`, `motivic-r-generators-2` | `ext_motivic_r.py` | half a minute for `--check` |
| `motivic-r-A2-2` | `ext_motivic_r_a2.py`, with the resolution of `ext_motivic_r.py` | half a minute |
| `c2-2` | `ext_c2.py`, on the resolution of `ext_motivic_r.py` | three minutes, 0.3 GB |
| `c2-adams-2` | `ext_c2_groups.py --write`, with the matrices of `ext_c2_maps.py`, the differentials of `ext_c2_adams.py` and the printed tables in `c2-guillou-isaksen` | five minutes, 1 GB |
| `motivic-r-adams-2` | `ext_motivic_r_adams.py --write`, with the products of `ext_motivic_r_products.py` and the rules of `ext_motivic_r_groups.py`; the printed values it uses are in the first script | two to four minutes |
| `motivic-c-adams-2` | `ext_motivic_c_adams.py --write`; the printed values it uses are in the script | a second |
| `stunted-projective-2-n43.txt.gz` (text, no JSON) | the same program with the arguments `43 47 24 17`; read by `tests/test_metastable_splitting.py` for $\pi_{102}(S^{43})$ |
| `stunted-projective-2.txt.gz` (text, no JSON) | `stunted_ext.cpp`, in C++; its head has the command and says what the lines mean; $15\leq n\leq42$. Read by `stunted_projective.py` | three seconds |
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
| `motivic-c-large.csv.gz`, `large-2` | `cmot`, `bc1744f507`, to stem + filtration 269; `cmot_table.py` of the same repository turns its output into a table | `ext_large.py TABLE.csv --tmax 269 --commit bc1744f507 --reference DIR`, DIR = Zenodo 8021736 | about 70 hours in several parts, up to 49 GB of memory and a graphics card. To 205: 35 minutes, 7.5 GB |
| `mod-tau-2` | `algnov 116 41 14 table.csv - NAMES cofibres`, then its `scripts/cmot_basis.py` (to stem 115, s ≤ 40, r ≤ 14) and `cmot_maps.py` (to stem 112, stem + filtration 224); commit `5cd94ef` | `mod_tau_tables.py TABLES MAPS COFIBRES` | 11 minutes, 5.4 GB |
| `mod-tau-cofibre-2`, `-eta`, `-nu` | the same, then `scripts/cofibre_tables.py`; commit `5d42756` | the same command | not recorded |
| `adams-novikov-3` to `-23` | `oddnov` through its `scripts/far.py`, `stems.py`; commit `51a534e` for p = 3, 5, 11, 17, 19, 23 and `fea9dff` for 7, 13 | `odd_prime_tables.py RUNS` | at 3: 28 minutes, 13.5 GB on 8 threads; the others 2 to 12 minutes, 1 to 4 GB on 2; `program_run` in each file |
| `stem-bounds-2` | `algnov-180.csv`, stored in the repository of `algnov` at `5d55f17` (3 hours, 46 GB) | `ext_bounds.py --reference DIR --algnov FILE --tmf DIR2 --write`, DIR = Zenodo 8021736, 6987157, 6987227; DIR2 = 14272279 | the script itself: not recorded |

**What can be repeated exactly, and what cannot.**

- `mod-tau-2` can be: run again on 2026-12-26 from commit `5cd94ef`, it gave the same five inputs byte for byte (`inputs_sha256`) and the same table. `cmot_basis.py` also reads the permanent cycles of an earlier run to stem 60 and the comparison of `cmot` with
  `algnov` to stem + filtration 160; these two were taken from the first run. Without the cofibres (2.5 minutes to stem 120) the differentials are the same, and `degrees.csv` counts fewer translated classes in 51 degrees, which changes no row of the table.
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
| `c2-guillou-isaksen` | Guillou and Isaksen, arXiv 2404.14627v1, Tables 9.1, 10.1, 10.2, 11.3, 11.4, 12.1, 13.1 and 13.2, as printed; typed from the pages |

## The same programs elsewhere

`scripts/ext_certificate.py`, `ext_certificate_motivic.py` and `ext_certificate_cmot.py` write data for Lean (`lean/AtlasOfSpheres/Theory/Steenrod/`); Lean checks them and trusts none of the programs. Their docstrings have the commands.

## What the tables hold

The pages that show them, and the rules for what a page may say: `SPEC.md`, in the sections named here. A bare § is a section of it.

### The steps of a computation (SPEC §6.1)

- **Bounds from longer differentials.** `scripts/tables/ext_bounds.py` derives which differentials are forced from published tables (d₂, d₃ to stem 90), the cofibre of τ by the atlas's program `algnov` (compared with the published table in every run), the weights
  of the large table and the unit map of tmf, and writes `data/ext/stem-bounds-2.json`; the site shows the column with tmf. They are the atlas's conclusion (§5.5), and the pages say so; the argument, its tests and what it depends on:
  `proofs/stem-bounds.md`. They determine no group.
- **The large table**: Ext over ℂ far beyond $t=60$, computed with the atlas's fork of `sseq` (`cmot`): `data/ext/motivic-c-large.csv.gz`, with the counts per stem in `large-2.json`. `scripts/tables/ext_large.py` writes both and compares every bidegree at τ = 1 with the published
  classical table. The published d₂ (Zenodo 8021736) enters only as the number of classes it leaves in a stem. `/ext/large/` has the download, an overview chart and the bounds.
- **Our classical d₂ against the published one**, `scripts/tables/ext_d2_compare.py` (a comparison, no table; under a minute, needs the ledger of `scripts/stems/cofibre_transport.py` and Zenodo 8021736). The ledger reads no published
  differential. In the stems 1 to 112 the rank of d₂ is the same in all 898 bidegrees where we know d₂ on every class (in 357 it is not zero), and nothing contradicts in the 154 where we know a part; 186 are not decided by us. One change of basis
  that respects the products with $h_0,\dots,h_7$ carries all our d₂ to theirs. Bidegrees are counted where source and target are not zero. `tests/test_ext_d2_compare.py` repeats this on an excerpt to stem 40.
- **Our classical d₂ against the secondary Steenrod algebra's output**, `scripts/tables/ext_d2_secondary.py` (a comparison, no table; needs the same ledger and `num_gens`, `filtration_one`, `d2` of Zenodo 4766457 or 6329875, whose `d2` for the sphere are
  the same 4135 lines). The counts in the stems 1 to 112 are those above, and one change of basis exists. To stem 140 the published table 8021736 has the same rank of d₂ as these files in all 2274 bidegrees that both cover. This is no second check: the three
  data sets share an author (D. Chua), and 4766457 and 6329875 say they come from `ext-rs`. Independent of them is the way our d₂ are derived (`algnov` and the cofibre of τ); our Ext over ℂ comes from a fork of the same code base.
- **The cofibre of τ.** `/ext/mod-tau/` shows its Adams spectral sequence over ℂ to stem 95 with every differential, from `algnov` and the maps between it and Ext over ℂ. `scripts/tables/mod_tau_tables.py` writes `data/ext/mod-tau-2.json`: in each degree a basis in which every
  differential goes from one class to one class, each class a sum of images $x$ and lifts $\bar x$ of classes over ℂ, the $h_1$-towers after their first class left out. `/ext/mod-tau/2/`, `/eta/` and `/nu/` do the same for the cofibres of 2, η and ν modulo τ
  (`mod-tau-cofibre-*.json`), whose classes are named by the classes of the cofibre of τ on the two cells, $x[0]$ and $x[n]$. Each has two pages, stems 0 to 60 and 61 to 95 (`higher/`): the published names end at 95. Where only $d_r=0$ for $r\le14$ is proved, the file
  (`zero_through`) and the page say so: one class in stem 95 modulo 2, and one in stem 96 of the cofibre of τ.
- **The Adams spectral sequence over ℂ to stem 40**, `/ext/motivic-c/#differentials`: `scripts/tables/ext_motivic_c_adams.py` holds the printed $d_2$, $d_3$, $d_4$ and hidden extensions by τ, 2, η and ν of Isaksen–Wang–Xu (arXiv 2001.04511v3, §8) and of Isaksen, *Stable stems*, each with its
  locator, matches the names with our classes by stem, filtration and weight, continues the differentials by the products with τ, $h_0,h_1,h_2$, and writes the last page and the groups (`data/ext/motivic-c-adams-2.json`). Only $f_0$, $f_1$ and $\Delta h_3^2$ have a second class in their place, with the same differentials.
  `tests/test_ext_motivic_c_adams.py` checks the degrees and compares the groups with every group over ℂ that the atlas has in stems 1 to 30; the build does the same with the cells it shows. It also compares the orders, in the stems 2 to 30 and all weights, with
  the exact sequence of the cofibre of τ and `mod-tau-2.json`.
- **Names.** `scripts/tables/ext_names.py` matches the classes with the published chart data of Isaksen–Wang–Xu: all identifications that respect degree, torsion and the products with $h_0,h_1,h_2$. A class gets a name (or a sum of names) if all of them agree on it, up to
  multiples of τ and classes killed by a smaller power of τ (`data/ext/names-c-2.json`); else a product that is exactly that class; else none, and its place stands for it.

### The odd primes (SPEC §6.3)

- **File.** `data/ext/adams-novikov-P.json`, written by `scripts/tables/odd_prime_tables.py`: a row per class of filtration $s\ge2$ with its products by $p$, $\alpha_1$, $\beta_1$, the groups, and the published differentials with their sources. The line $s=1$ is the image
  of $J$ and is stated as a formula. Names only where Miller–Ravenel–Wilson's Theorem 2.6 fixes the class up to a unit, and for its products with $\alpha_1$ and $\beta_1$.

### The stable stems: generators, products, reasons (SPEC §6.4)

- **Stems 1 to 29 at 2, computed here.** `scripts/tables/low_stems.py` writes `data/ext/low-stems-2.json` from our own tables (Ext over ℂ with its weights, the differentials of the cofibre of τ): which classes survive, the columns under multiplication by $h_0$, the products by
  $h_1$ and $h_2$. The program stops if a differential is undecided. The columns are the 2-primary groups of the atlas, but for one hidden extension by 2 in stem 23 ($4\nu\bar\kappa=\eta^3\bar\kappa$).
- **Why 29.** Into stem 29 goes one $d_3$, from the class at (30, 6), whose value is a multiple of τ. These tables do not see it; the ledger proves that it is not zero (rule C of `proofs/tau-multiples.md`, which also uses published $d_2$), and one target is possible. The program
  takes it from there, as `LEDGER`. From stem 30 on some differentials are open in the ledger too.
- **Stems 30 to 60, from published data.** `stable_elements_30_to_60`: the classes of the $E_\infty$-page of Isaksen, Wang and Xu with their hidden extensions by 2 (`data/ext/iwx-classical-einfty-2.json`, written by `scripts/tables/ext_reference.py`), and Toda's names at 3. The page says that this is not our
  computation. $\{x\}$ is an element detected by $x$.
- **Stems 62 to 92, the same way.** `stable_elements_62_to_92`, without the stems 85 and 86, whose groups are not known; $\pi^s_{61}=0$. The page is older than the computations of Lin, Wang and Xu: seven classes in the stems 70, 71, 84 and 90 to 92 are left out, as they do not survive
  there, and then the columns are the groups of the atlas. At 3 and 5 the names are those of Ravenel's tables A3.4 and A3.5, with Toda's $\lambda$ in stem 68.

### Ext over ℝ (SPEC §6.2)

- **The printed tables**, `/ext/motivic-r/`, file `data/ext/motivic-r-belmont-isaksen.json`, typed by hand: differentials and hidden extensions as Belmont and Isaksen print them (arXiv 2001.03606v1, Tables 4, 5, 7, 8 and 12 to 17), first the ρ-Bockstein spectral sequence from Ext over ℂ to Ext over ℝ,
  then the Adams spectral sequence; classes in TeX, with the paper's names. No $E_\infty$ page: the paper has it only as charts (§6.1). No value of the atlas rests on the tables. `tests/test_motivic_r_tables.py` computes the degree of every monomial and compares it with the printed place, and the target with
  what the differential or extension asks for; it found the misprint `belmont_isaksen_table_7_tau_power`.
- **Computed again.** `scripts/tables/ext_motivic_r.py` computes a minimal resolution over the ℝ-motivic Steenrod algebra to stem + filtration 45 and coweight 13; `data/ext/motivic-r-2.json` keeps the ρ-Bockstein differentials by degree. `tests/test_ext_motivic_r.py` checks the Adem relations on
  $H^*((B\mu_2)^3)$, the resolution modulo ρ against our table over ℂ, and all rows of Tables 4, 5, 7 and 8. The comparison is by degree. The other direction: all 621
  differentials of the program follow from the rows of Tables 4 and 5 by multiplication, and its hidden $h_0$- and $h_1$-extensions to stem + filtration 40 and coweight 12 from those of Tables 7 and 8, but for one row missing in Table 8
  (`belmont_isaksen_table_8_missing_row`). Extensions that depend on the choice of a lift are not counted.
- **A faster program**, `programs/rmot`: the resolution, the $\rho$-Bockstein differentials and the products of these two scripts, in the same order, for longer ranges. To stem + filtration 45 its table is `motivic-r-2.json` byte for byte. No file of the atlas is made with it yet.
- **Over $A(2)$**, file `data/ext/motivic-r-A2-2.json`, no page: the generators over $\mathbb{F}_2[\rho]$ of Ext over the subalgebra generated by $\mathrm{Sq}^1$, $\mathrm{Sq}^2$, $\mathrm{Sq}^4$, by degree and by the power of $\rho$ that kills them, in coweights to 24. `scripts/tables/ext_motivic_r_a2.py` uses the resolution of the whole algebra with a basis of 64 words.
  Compared on 2026-12-28 with Emming (arXiv 2509.11266v2) in a longer run, to stem + filtration 80: his charts (doi 10.5281/zenodo.17114000) and we have the same generators at all 10,517 places with stem + filtration to 73 and coweight below 40. His Tables 8 and 18 to 21, the differentials and the hidden extensions by $\tau^8$, $h_0$, $h_1$, $h_2$, agree too, but for one row of Table 20 at $(61,18,36)$, which our run does not reach.
  `tests/test_ext_motivic_r_a2.py` keeps the 70 rows of Table 8. One printed degree is wrong (`emming_2025_degree_tau_p_h0_squared_e`).
- **The classes**, `/ext/motivic-r/classes/`, file `data/ext/motivic-r-generators-2.json` of the same program: the generators over $\mathbb{F}_2[\rho]$ in stems 0 to 30, stem + filtration below 40, coweight at most 12, with the power of $\rho$ that kills them and their products by $h_0$ and $h_1$. The name is
  that of the class over ℂ to which a generator reduces (the data of Isaksen, Wang and Xu), two names where the degree has two classes. Closer to the end of the resolution (45) long bars are cut off; runs to 50 and 56 agree with 45 in the stored range. A test compares the free generators with the classical Ext
  (Dugger–Isaksen, Theorem 4.1).
- **Products, differentials, groups.** `scripts/tables/ext_motivic_r_products.py` computes all products in Ext over ℝ by chain maps of the resolution, exactly; only the choice of the class behind a printed name stays free. `scripts/tables/ext_motivic_r_adams.py` (two to four minutes;
  `data/ext/motivic-r-adams-2.json`) finds the maps that satisfy the Leibniz rule, a space of dimension 10 for $d_2$ and 7 for $d_3$; the printed values single out one of each, and all rows of Tables 12 and 13 agree with it. $E_4=E_\infty$ gives the orders.
  The file has the differentials on the generators in stems 0 to 30 (`differentials`) and, for each group, the classes of the last page.
- **From the last page to the groups over ℝ**: `scripts/tables/ext_motivic_r_groups.py`, an argument of ours that nobody has refereed; the numbered proofs are in [`proofs/ext-r-groups.md`](../../proofs/ext-r-groups.md). It reads Table 14 as complete, uses single rows of Tables 15 and 16, chooses no lifts, and bounds the subgroups $2^nM$ and $M[2^n]$ of each group $M$.
  The file lists the groups that stay possible; a group is entered if it is the only one (`r_stems_adams_8_11`, 46 cells). Three arguments apply to single cells of degree 11, one of them with $C_2$-equivariant K-theory. Blind test: of the 95 known groups in Milnor–Witt degrees 4 to 11 none is excluded, and 92 are
  the only possibility.
- **Further stems over ℝ**: `scripts/tables/ext_motivic_r_long.py`, the same rules with classes to stem + filtration 65 and filtration 30, from the output of `programs/rmot` (read by `ext_motivic_r_read.py`), file `data/ext/motivic-r-adams-long-2.json`: the cells of the coweights 4 to 11 to the stem 30 that `motivic-r-adams-2.json` does not have.
  Each has one group (`r_stems_adams_further`, 80 cells; two more cells were known). The input files are not kept: `rmot` makes them in about ten minutes with 2.5 GB.

### Ext over $C_2$ (SPEC §6.2)

- **The part of the negative cone**, `/ext/c2/`, file `data/ext/c2-2.json`: `scripts/tables/ext_c2.py` applies $\operatorname{Hom}(-,NC)$ to the minimal resolution over the ℝ-motivic Steenrod algebra to stem + filtration 60; its docstring has the argument in five steps. A row is a class $x$ with
  $\rho x=0$ in stems 0 to 30 and coweights −9 to 13, with the number $r$ of its quotients $x,x/\rho,\dots,x/\rho^{r-1}$, the target of $d_r(x/\rho^r)$, and the products with $h_0$ and $h_1$. `counts` has the number of classes over ℝ and of the negative cone in each stem to 25 and coweight to 12.
- **The printed tables**, `data/ext/c2-guillou-isaksen.json`: Bockstein differentials, hidden $h_0$- and $h_1$-extensions, Adams $d_2$ and $d_3$ on the negative cone, hidden extensions by ρ, $\mathsf h$ and η on the last page. `tests/test_ext_c2.py` checks their degrees, which found the misprints `guillou_isaksen_table_11_3_p_h1` and `guillou_isaksen_table_12_1_c_0`, and finds every row of Tables 9.1, 10.1 and 10.2 and
  every class of Tables 11.3 and 11.4 in our table.
- **Differentials, last page, groups**, `data/ext/c2-adams-2.json`, coweights −1 to 8 and stems to 25. `scripts/tables/ext_c2_adams.py` finds $d_r$ on both parts together, as the linear map that commutes with ρ, the underlying map, the transfer and the products with Ext over ℝ; its docstring has the equations. Two printed values go in,
  and 15 bits that stay open are 0 by theorems of Guillou and Isaksen (`decided` in the file). `ext_c2_groups.py` goes from the last page to the groups, an argument of ours that nobody has refereed: [`proofs/ext-c2-groups.md`](../../proofs/ext-c2-groups.md). `possible` lists the groups that are left; in coweight 8 only the order is given.
  `tests/test_ext_c2_adams.py` compares with the groups of the atlas (199 forced, none of the known ones excluded) and, by the cofibre of ρ, with the classical stems; `EXT_FULL=1` runs the programs again and compares Tables 11.3 and 11.4 class by class.
- **Other checks** in the same test: the first page of the ρ-Bockstein spectral sequence against `motivic-c-2.json`; in coweights below −1 the ρ-torsion over ℝ; the orders of the finite groups in `c2_stable`. `EXT_FULL=1` makes the whole file again. A second program, written separately by another instance of Claude (squares over ℝ from the classical ones, on Borel cohomology), gave the same dimensions and the same ranks of ρ, $h_0$ and $h_1$ in the whole range; it is not in this repository.
