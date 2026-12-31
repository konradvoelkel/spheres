# Data

Everything on this site is also data, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/): plain JSON files, made by the same build as the pages (this build: {{release}}, commit {{commit}}, {{date}}). Scripts, notebooks, language models and other sites may read them; nothing needs a key, and nothing is counted.

## The cells

A cell is one group, such as $\pi_{6,4}(S^{3,2})$ in the motivic unstable atlas. Its values come from the atlas's results only after the families are expanded, the rules applied and values carried along the maps between the atlases; these files hold that result, as the grids show it. One file holds every atlas, and each atlas has a file of its own with the same layout:

{{data_files}}

Each file begins with the release, commit and build date, the format version, the licence and how to cite the atlas, then the list of cells, one per line. For each cell:

- `atlas`, `id` (as in `#cell=` of its address: $\pi_{6,4}(S^{3,2})$ is `3.2_6.4`), the group in TeX, its indices and every coordinate the grids use (stems, weights), and `url`, its address on the site (add `?base=…&level=…` before the `#` for another base or level);
- `values`: every value known for the cell, as its source states it: the value in TeX and as plain text (in the atlas's own notation, where an argument such as `perfect_field` or `number_field` names the kind of base a symbol is taken over: `W(char0_field)` is what the TeX writes $W(k)$), the bases it holds over, whether it is integral or localized (completed, with a prime inverted, tensored with $\mathbb{Q}$), its status in the literature (with `conclusion: "atlas"` where no source we read states the value and it is concluded here) and how far the atlas has checked it, the result it comes from (for a value carried along a map, the map rule and the result it was first carried from), what it needs of the base, its techniques and its sources, with their locators where the atlas records one, `proofs_unchecked: true` where one of them is a recent preprint whose proofs were not checked here, and `lean`, the name of the theorem, where the value is [proved in Lean](/lean/);
- `shown`: what the site shows on each level and base: the best value there, in the form the grid writes it (equal summands merged, symbols of other cells replaced by their values), `whole_group` (true when the value is the group itself; false when it is only a localization of it, has an unknown part or needs more hypotheses than the base gives), its localization (where no integral value is known, the grid shows a localized one, such as a 0 that holds only after tensoring with $\mathbb{Q}$), the hypotheses the base does not give, and the other values after it. Where the value is the whole group and a sum of copies of $\mathbb{Z}$ and $\mathbb{Z}/n$, `finitely_generated` gives its rank, its invariant factors and its order as numbers.

**As a table:** [cells.csv](/data/cells.csv) has what the site shows, one line for each cell, level and base: value, rank, invariant factors, order, status, whether it is proved in Lean, and the works it rests on. It leaves out the locators and the other values.

A cell that is not in the file has no value in the atlas. The schema: [cells.schema.json](/data/cells.schema.json).

**Test `whole_group` before you use a value as the group.** The sources know $\pi_{56}(S^4)$, for instance, only rationally: its shown value is `0` with status `proved`, and `whole_group` is false.

{{data_example}}

## Each page's data

A page with data of its own ends with **Download raw data [JSON]**: its own file, at the page's address under `/data/`. A sphere's page gives that sphere's cells, in the layout above (/motivic-unstable/s/3-2/ has `/data/motivic-unstable/s/3-2.json`); a result's page gives the result as written in the atlas, the cells with values that rest on it (only those values) and the works it cites; the lists (references, notes, open problems, maps, techniques, tables, corrections, tools) give their lists. An atlas's page gives its cells file. The pages of the stems and of the real forms, and overviews such as [How the values are known](/how-known/), have no file: what they show is in the cells files. The schema: [page.schema.json](/data/page.schema.json) (the pages under [Ext](/ext/) give their tables instead, described below).

**Download PDF** opens your browser's print dialog: choose “Save as PDF”. The print layout leaves out the menus and buttons, fits a wide grid to the page (zoom in on the PDF to read it), and ends with the page's address, release and commit.

The pages of the Adams spectral sequence ([Ext](/ext/)) are drawn from [motivic-c-large.csv.gz](/data/ext/motivic-c-large.csv.gz), described [on its page](/ext/large/), with the names in [names-c-2.json](/data/ext/names-c-2.json): stem, filtration, number in that place, name. Smaller tables, up to stem + filtration 60 and computed by a second program, are [classical-2.json](/data/ext/classical-2.json) and [motivic-c-2.json](/data/ext/motivic-c-2.json). There a row is a class; `columns` names its entries: stem, filtration, name, and its products with h₀, h₁, h₂ as pairs of a row number (from 0) and a power of τ; the motivic table has in addition the weight and the power of τ that kills the class (`null` for none).

At the odd primes p = 3, 5, 7, 11, 13, 17, 19 and 23 the files are `/data/ext/adams-novikov-p.json`, for example [adams-novikov-3.json](/data/ext/adams-novikov-3.json): the E₂ page of the Adams–Novikov spectral sequence for s ≥ 2 ([Odd primes](/ext/odd/)). A row is a class: s, t (the degree divided by 2p − 2), Adams filtration, name, and its products with p, α₁ and β₁ as pairs of a row number (from 0) and a coefficient.

The tables of Belmont and Isaksen over ℝ ([Over ℝ](/ext/motivic-r/)) are in [motivic-r-belmont-isaksen.json](/data/ext/motivic-r-belmont-isaksen.json): per table its number in the paper, the locator, `columns`, and rows with stem, filtration, weight, the class and its target in TeX. The factor ρʳ of a Bockstein differential is left out there, as in print. [motivic-r-2.json](/data/ext/motivic-r-2.json) has the Bockstein differentials that our own program finds, without names: stem, filtration and weight of the source, the length r, and how many there are. [motivic-r-generators-2.json](/data/ext/motivic-r-generators-2.json) has the generators of Ext over ℝ ([classes and charts](/ext/motivic-r/classes/)): coweight, stem, filtration, the power of ρ that kills the generator, the names of the class over ℂ, and the products with h₀ and h₁ as sums of [stem, number, power of ρ].

The part of the negative cone in Ext over C₂ ([Over C₂](/ext/c2/)) is in [c2-2.json](/data/ext/c2-2.json), with the number of classes in each stem and coweight; the tables of Guillou and Isaksen about it are in [c2-guillou-isaksen.json](/data/ext/c2-guillou-isaksen.json). [c2-adams-2.json](/data/ext/c2-adams-2.json) has the Adams spectral sequence over C₂ in coweights −1 to 8: our differentials, the last page and the groups it leaves possible. Their fields say what the columns mean.

## The results and the sources

[atlas.json](/data/atlas.json) is the atlas as it is written: its entries, families, rules, source tables, map rules, references, notes and open problems, under the ids the cells files use for `origin`, `root` and `sources`. Its schema: [atlas.schema.json](/data/atlas.schema.json). The works cited are also in one BibTeX file, [spheres.bib](/data/spheres.bib) (UTF-8; its titles use `amsmath` and `amssymb`, and one Vietnamese name needs LuaLaTeX). The Lean targets, with their statements where there is one: [/data/lean-targets.json](/data/lean-targets.json).

The grid's own data under `/assets/data/` is made for the pages; its names and layout change with every build. Use the files above.

## Versions

The addresses of these files stay; their content changes with each build, which the head of each JSON file of cells and of each page names (the CSV, the BibTeX file and the Ext tables carry no such head). A field changes its meaning or goes away only with a new `format_version` (`schema_version` in atlas.json); new fields may appear without one. Until the first release (see [What's new](/news/)) the atlas is a preview and its addresses may still change. Each release will be archived with a DOI, its files included, so that a citation can name the exact data.

## Citing

Cite the sources a value rests on, with their locators: the files carry them. To cite the atlas itself, see [About](/about/#licences-and-versions); each cell has its own citation in its drawer, under “Cite this cell”.
