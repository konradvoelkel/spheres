# About the Atlas of Spheres

{{logo}}

The Atlas of Spheres is a reference for the homotopy groups of spheres. It started with the classical groups $\pi_i(S^n)$ and now also covers their versions in motivic homotopy theory (over many base fields and rings, unstable and stable), in $C_2$-equivariant homotopy theory and in étale homotopy theory, together with the homotopy groups of the Lie groups SU(n), SO(n), Sp(n) and the exceptional groups. Each theory has its own table, called an atlas here, with its own values and sources.

I am Konrad Völkel. I started the atlas and decide what goes in. Claude, a language model made by Anthropic, does most of the work: it reads the papers, writes the entries, compares them with the sources and writes most of the code. I do not check every entry, and no expert has reviewed them. Before you rely on a value, open its source: each page names the theorem or the table.

Claude went through {{lit_considered}} research papers, sorted them by title and abstract, and read {{lit_read}} of them, most only in part, writing down each value with the paper and the theorem it comes from (counts as of {{lit_date}}). This first reading looked only for statements, not for proofs. The [references page](/refs/) lists {{refs}} works. Every entry says whether its citation has been checked against the paper.

## Why all of them together

The theories are related by maps such as complex and real realization, stabilization, or taking fixed points, and a group known in one theory often tells you something about a group in another. If the map between two groups is known to be an [isomorphism](/maps/), a value found on one side is also the value on the other. If it only maps a known group onto an unknown one, the unknown group must be a quotient of the known one. Looking at all the tables together therefore shows which groups are already determined, which are only partly known, and which are still [open](/open/#open-cells). It also lets you test a conjecture in one theory against what the others already know. The build does part of this itself: values cross proved isomorphisms, and two atlases that disagree across one are reported. That is how, for instance, the [classical unstable table](/classical-unstable/) and the [stable stems](/classical-stable/) are checked against each other along the Freudenthal range; both are transcribed from [Hatcher's tables](/refs/#ref-Hatcher2002), whose original is [Toda's book of 1962](/refs/#ref-Toda1962). Both are also checked against Toda directly: the unstable groups up to stem 19 against his own tables, and the stable stems cell by cell against [his pp. 186–189](/classical-stable/t/toda_stable_stems/) (see the [source tables](/tables/)).

## Why formalize an atlas

A table of homotopy groups is not one large conjecture but a dense grid of sharp claims, each of which can be checked on its own. That makes it good ground for formalization by people and machines together.

- **A goal in every cell.** Each cell states a group up to isomorphism, under stated hypotheses, with a source and a locator. Its [Lean statement](/lean/statements/) is a precise goal even while the proof is still `sorry`, and the [targets for autoformalization](/lean/#targets) name where to begin.
- **Where a number comes from.** For each value the atlas records the source, the [techniques](/techniques/) it rests on, and the rule or [map rule](/maps/) that carried it from another cell. A formal proof would complete this into a dependency graph: which exact sequence, which differential, which extension produced the value.
- **Theory on demand.** Computing the stems brought about the Freudenthal suspension theorem, Whitehead products, the [EHP sequence](/techniques/ehp_spectral_sequence/) and Toda brackets. Proving single cells pulls just these notions into Lean, as they are needed; the [Lean page](/lean/definitions/) says which ones this project had to define itself.
- **Deduction apart from computation.** Many values rest on machine computation: minimal resolutions, Ext groups, differentials found by computer (see the [computational tools](/tools/others/)). Recording which claims rest on a computation and which on deduction alone would give exact specifications for programs that produce certificates; the atlas does not record this yet.
- **Beyond homotopy theory.** The stems reach into [framed manifolds](/notes/#framed_manifolds_and_lie_groups), [spin structures](/notes/#stem_1_spin), [exotic spheres](/notes/#exotic_spheres_and_coker_j), the homology of symmetric groups (Barratt–Priddy–Quillen, and [Kahn–Priddy](/notes/#kahn_priddy_stems_from_rp_infinity)), and through bordism the classification of topological phases in physics. A checked table with its sources makes [patterns and periodicities](/notes/#notes-numerology) easier to look up from those fields too.

## A benchmark for autoformalization

The same grid could also measure language models that write proofs; the idea is Max Völkel's. The {{atlases}} atlases have {{cells}} cells, and behind them stand {{lean_statements}} Lean statements, each under the atlas id of its item or cell, with the source and locator it comes from, and with `sorry` as its proof until someone writes one. All of them are stated on definitions, so a proof of one of them is a proof in Lean; {{lean_proofs}} are proved today. They are graded by difficulty: from $\pi_1(S^1)$ and the Hopf fibration through the stable stems, which need the Freudenthal suspension theorem, Steenrod squares or the $e$-invariant, to stems whose values rest on machine computations of Ext, and on to the [open cells](/open/#open-cells). Checking is mechanical, `lake build` and the audit of the axioms, so a convincing text cannot pass for a proof. Proofs, once published, become training data; the cells still unproved are the honest test, and the literature campaign keeps adding new ones. The statements and cells are machine-readable: the [cells](/data/) and the [targets](/lean/targets.json), with their Lean statements.

What would be measured: how many cells, and which, a model proves for a given wall time, number of tokens or amount of money; how much new Lean code it needs per cell, counting the lemmas it writes on the way; and what it builds on the way, such as computer algebra whose results Lean can check. The rules would have to come first: frozen releases of the statements with fixed versions of Lean, mathlib and TauCeti; no axioms beyond the three standard ones, which the audit already checks; a statement changed after a release counts only in the next one; and results reported cell by cell, with the proofs, so that anyone can run the check again. None of this is built yet.

## Roadmaps

- the [open problems](/open/): [conjectures](/open/#conjectures), conditional results and [undetermined cells](/open/#open-cells), each with what the other atlases say about it, and the [history of the big problems](/open/#problems);
- the [formalization roadmap](/lean/): the statements of the atlas in Lean, which of them are proved, the [notions defined for them](/lean/definitions/), and what is [already in mathlib or on the way](/lean/elsewhere/);
- a computational roadmap, not started: which claims rest on a computation, and which certified programs would check them.

## How to read it

- Start from the [list of atlases](/). Each atlas is a grid; the buttons above it choose the base, the coefficients (ℤ, ℚ, a prime) and sheaves or groups, filters choose statuses and techniques, and the address bar keeps the view so it can be shared.
- Clicking a cell shows its value, status, source, and the cells it is linked to in the other atlases.
- Each result has its own page. **Entries** are single results, **families** are parameterized ones, **tables** are values taken over from a published table, **rules** relate cells within an atlas, **map rules** say what a map does on a region.
- The [conventions](/conventions/) fix the indexing of every atlas. Read them before comparing with a paper.

## How the content is made and checked

Entries are drafted with the help of a language model (Claude, by Anthropic) and checked against the sources: an entry is marked *citation checked* only when the cited statement was read at the stated theorem number or table, and the log of what was read is kept with the data. Each check records who made it and when: so far {{who_checked}}, and the badges say "citation checked by Claude" where that is so. Everything else is marked *unverified*. There is no expert-review step: the last step is a Lean proof. An item is marked *proved in Lean* when every Lean statement of it is proved on mathlib and TauCeti, with no `sorry` ({{lean_proved}} so far; see [Lean](/lean/)). Misprints, errors and disagreements found in the literature along the way are listed under [Corrections](/corrections/), each with what the atlas enters. Errors of the atlas are still possible; please report them with the page's address to {{contact}}.

To find what the atlas is still missing, Claude also goes through the literature itself, following citations and authors outward from the sources the atlas already has. By {{lit_date}} it had considered **{{lit_considered}} papers** and sorted them by title and abstract. It read {{lit_read}} of them, most only in part, looking for statements and not for proofs, and compared the statements it found on homotopy groups of spheres with the atlas, cell by cell, and it set {{lit_set_aside}} aside as not about spheres. What it found went through the same checks as everything else; what it could not settle is under [Corrections](/corrections/), as "Didn't understand". Most of what is left is older work with no copy online; the [sources not yet seen](/refs/#not-seen) are the most wanted.

## Size, and how long the checks take

This build has {{atlases}} atlases with {{cells}} cells shown, {{open_cells}} of them open; behind them {{entries}} entries, {{families}} families, {{rules}} rules, {{tables}} source tables ({{table_cells}} cells) and {{map_rules}} map rules along {{maps}} maps. Of the entries, families, rules and tables, {{checked}} are *citation checked* and {{unverified}} *unverified*. They cite {{refs}} works; {{errata}} misprints and disagreements are recorded under [Corrections](/corrections/), and {{efforts}} formalizations and computer tools elsewhere are listed. There are {{lean_statements}} Lean statements.

Every change runs the whole check before it is published. Rough times on a 16-thread desktop (December 2026), about five minutes in all:

| part | time | share |
|---|---|---|
| Python: validating the data, about 570 tests of the data and the code, linting and type checks | about 2¾ min | ~55 % |
| Python: expanding families, rules and the maps into the cells of the site | about 1 min | ~20 % |
| Lean: compiling the statements and their proofs against mathlib and TauCeti, and the audit of their axioms | seconds when only the statements change (TauCeti is built from source once, and mathlib's compiled library is a one-time download of several GB) | ~3 % |
| JavaScript: rendering the {{atlases}} atlases and every page, unit tests | about 10 s | ~3 % |
| a browser clicking through the site (23 scenarios) | about 35 s | ~12 % |

So most of the time is spent in Python, checking the data against itself. Lean is fast because only {{lean_proofs}} of the {{lean_statements}} statements have a proof so far; the others are still `sorry`.

## Contributing

{{^write}}Corrections, missing sources and values are welcome by e-mail to {{contact}}: name the source, with the theorem or table, and the cell or result it is about. Suggestions through the site and expert votes are not open yet.{{/write}}{{#write}}Every result and every cell has **Add information** (for people aged 18 or over): name a source and say in a few words what is in it; the form is prefilled with the cell you came from, and you can change atlas, cell and base. A moderator reads the source (with the help of Claude, which fetches the paper and drafts an entry), edits the draft, and accepts it into the dataset or rejects it with a reason. Every submission and its state is on the [submissions page](/submissions/).
{{/write}}
{{#write}}If you know a statement is right or wrong, use **✓ confirm** or **⚑ doubt** on its page: “confirm” says that, as an expert, you know it is true or stated so in the cited source; “doubt” says that the source may be wrong here, or that the atlas transcribed it wrongly. Votes are anonymous and counted once per browser, and they change nothing in the data by themselves: they are readers' signals of where to look, not a review step. Confirmations count at once; a doubt counts once a moderator has looked at it, and a reason given with it is published once a moderator has read it; the [doubts](/votes/doubts/) are the list of what to investigate, and a moderator marks each one resolved with a comment once it is cleared.{{/write}}

{{#repo}}If you work in git, you can also send a pull request to [the repository]({{repo}}), for data or for code; [CONTRIBUTING.md]({{repo}}/blob/main/CONTRIBUTING.md) has the rules, the same as for every entry: a source with its locator, *unverified* until the cited statement has been read at its locator (so far always by Claude), and the checks passing.{{/repo}}


## Who runs it

The Atlas of Spheres is compiled and maintained by [Konrad Völkel](https://www.konradvoelkel.com/) (Düsseldorf, Germany; [ORCID 0000-0002-4144-4199](https://orcid.org/0000-0002-4144-4199)), who used to work in motivic homotopy theory. It is hosted without any tracking or advertising, now and in the future (see [privacy](/privacy/)). The server costs are low enough, for now, that the maintainer covers them as a donation to the mathematical community.

## Licences and versions

The data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); the code under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0) (until 16 December 2026 under the MIT licence). {{#write}}What readers write into a suggestion or a doubt's reason they dedicate to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/), so it can enter the dataset; accepted suggestions credit their sender by name if they gave one. {{/write}}The mathematics belongs to its authors: cite them, with the locator; each page shows how. Every page names its release in the footer (this build: {{release}}, commit {{commit}}, {{date}}), and [What's new](/news/) lists the releases; the whole dataset is available as [atlas.json](/atlas.json) with its [schema](/atlas.schema.json), and every cell with its values and sources as [cells.json](/data/cells.json), also one file per atlas ([Data](/data/)); each names its release, commit and build date at the top. Formulas are typeset with [KaTeX](https://katex.org/) (MIT) when the site is built; the site loads nothing from other servers.

To cite the atlas as a whole (the same as the repository's `CITATION.cff`; every item page and every cell, in its drawer under “Cite this cell”, has its own):

{{cite_atlas}}
