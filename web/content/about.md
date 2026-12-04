# About the Atlas of Spheres

The Atlas of Spheres collects what is known about homotopy groups of spheres in several homotopy theories at once: motivic (unstable and stable, over many bases), classical (unstable and stable), $C_2$-equivariant (unstable and stable), and étale. Each is an atlas of its own, with its own grid, entries and sources. They are joined by the maps between the theories: complex and real realization, $C_2$-realization, étale realization, stabilization, fixed points, the underlying space, $\ell$-completion.

## Why all of them together

A value in one atlas says something in the others. A proved isomorphism carries a value across, a surjection bounds it, a vanishing forces it. Put side by side, the atlases show which values are determined, which are only constrained, and which are open; a conjecture can be held against everything the other theories already know. The build does part of this itself: values cross proved isomorphisms, and two atlases that disagree across one are reported. That is how, for instance, Hatcher's unstable table and his table of stable stems are checked against each other along the Freudenthal range.

Two roadmaps come out of this:

- the [open problems](/open/): conjectures, conditional results and undetermined cells, each with what the other atlases say about it;
- the [formalization roadmap](/lean/): proved statements as Lean stubs, with the notions mathlib would need to state them for real.

## How to read it

- Start from the [list of atlases](/). Each atlas is a grid; filters choose the base, sheaves or groups, statuses and techniques, and the address bar keeps the view so it can be shared.
- Clicking a cell shows its value, status, source, and the cells it is linked to in the other atlases.
- Each result has its own page. **Entries** are single results, **families** are parameterized ones, **tables** are values taken over from a published table, **rules** relate cells within an atlas, **map rules** say what a map does on a region.
- The [conventions](/conventions/) fix the indexing of every atlas. Read them before comparing with a paper.

## How the content is made and checked

Entries are drafted with the help of a language model (Claude, by Anthropic) and checked against the sources: an entry is marked *citation checked* only when the cited statement was read at the stated theorem number or table, and the log of what was read is kept with the data. *Expert reviewed* is set by the editor alone; everything else is marked *unverified*. Errors are still possible; please report them with the page's address to {{contact}}.

Right now the atlas holds {{atlases}} atlases and {{maps}} maps, with {{entries}} entries, {{families}} families, {{tables}} tables ({{table_cells}} values), {{rules}} rules and {{map_rules}} map rules.

## Licences and versions

The data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); the code under the MIT licence. The mathematics belongs to its authors: cite them, with the locator; each page shows how. Every page names the dataset version (commit {{commit}}, {{date}}); the whole dataset is available as [atlas.json](/atlas.json) with its [schema](/atlas.schema.json). Formulas are typeset with [KaTeX](https://katex.org/) (MIT) when the site is built; the site loads nothing from other servers.
