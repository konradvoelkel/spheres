# What's new

One entry per release, newest first. Each release is a tag of the repository; the footer of every page names the release it was built from, or "Unreleased" with the commit.

## First public release, v1.0.0 — not yet released

The first public version of the Atlas of Spheres, with a DOI. Until it is out, this site is a preview: its content changes without notice, and its addresses may still change. This build is {{release}}, commit {{commit}} ({{date}}).

What the first release will contain, counted on this build:

- {{atlases}} atlases (motivic unstable and stable, η-periodic, classical unstable and stable, $C_2$-equivariant unstable and stable, étale), joined by {{maps}} maps and {{map_rules}} map rules that carry values and constraints across;
- {{entries}} entries, {{families}} families, {{rules}} rules and {{tables}} source tables with {{table_cells}} cells, each with its sources at a theorem, table or page, its status in the literature and how far the atlas has checked it;
- the [open problems](/open/), the [Lean statements](/lean/) of the proved results, the [notes](/notes/) on why the numbers are what they are, and the [dissent](/dissent/): misprints and disagreements in the literature, with what the atlas enters;
- the whole dataset as [atlas.json](/atlas.json), under CC BY 4.0.

## v0.3.0 — 10 December 2026, a preview

The third tagged version, and the first with Lean code of the atlas's own that goes beyond what mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti) provide. The unstable $C_2$-equivariant homotopy groups of representation spheres are now defined in Lean instead of assumed: for any group, the homotopy groups of the space of based equivariant maps; for $C_2$, the representation spheres $S^{a,b}$, their fixed points and the fixed-point map. It is proved, without gaps, that $\pi^{C_2}_{a,b}(S^{p,q})$ so defined is the set of based $C_2$-homotopy classes of based $C_2$-maps $S^{a,b}\to S^{p,q}$: by the exponential law, and $S^N\wedge S^{b\sigma}\cong S^{N+b\sigma}$ through an explicit map. Nine of the eleven $C_2$-unstable statements on the [Lean page](/lean/) are now stated on these definitions, without placeholders; their proofs are still open. The code is `Equivariant.lean` and `EquivariantSmash.lean`{{#repo}} in the [repository]({{repo}}/tree/main/lean/AtlasOfSpheres){{/repo}}; the plan is to offer it to TauCeti, and later to mathlib. Also new since v0.2.0: every classical item has a Lean statement, the repository is public, and every stable stem and classical sphere has a page of its own.

## v0.2.0 — 7 December 2026, a preview

The second tagged version, the first that search engines may index. It is still a preview: its content changes without notice, its addresses may still change, and it has no DOI yet. New since v0.1.0, among much else: the [Lean page](/lean/) separates what is formally proved from what is only formalized, the [notes](/notes/) start with a reading order, the [conventions](/conventions/) have a section on bases, sphere pages with nothing beyond the vanishing range stay out of search, and formulas read as text where they are extracted.

## v0.1.0 — 6 December 2026, a preview

The first tagged version, shown to colleagues before the first public release. It is not indexed by search engines and has no DOI; please do not cite it yet. Corrections and doubts are welcome, see [about](/about/).
