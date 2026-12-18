# What's new

One entry per release, newest first. Each release is a tag of the repository; the footer of every page names the release it was built from, or "Unreleased" with the commit.

The statements of the atlas proved in Lean, day by day ([progress](/progress/) has the rest):

{{lean_graph}}

## First public release, v1.0.0 — not yet released

The first public version of the Atlas of Spheres, with a DOI. Until it is out, this site is a preview: its content changes without notice, and its addresses may still change. This build is {{release}}, commit {{commit}} ({{date}}).

What the first release will contain, counted on this build:

- {{atlases}} atlases (motivic unstable and stable, η-periodic, classical unstable and stable, $C_2$-equivariant unstable and stable, étale, and the groups $\operatorname{SU}(n)$, $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$ and the exceptional groups), joined by {{maps}} maps and {{map_rules}} map rules that carry values and constraints across;
- {{entries}} entries, {{families}} families, {{rules}} rules and {{tables}} source tables with {{table_cells}} cells, each with its sources at a theorem, table or page, its status in the literature and how far the atlas has checked it;
- the [open problems](/open/), the [Lean statements](/lean/) of the proved results, the [notes](/notes/) on why the numbers are what they are, and the [dissent](/dissent/): misprints and disagreements in the literature, with what the atlas enters;
- the first [proofs in Lean](/lean/), of classical, $C_2$-equivariant and motivic values and of values of the groups;
- the whole dataset as [atlas.json](/atlas.json) and every cell as [data files](/data/), under CC BY 4.0.

## v0.7.0 — 18 December 2026, a preview

The seventh tagged version. Four new atlases, of the groups acting on spheres: the homotopy groups of [$\operatorname{SU}(n)$](/su/), [$\operatorname{SO}(n)$](/so/) and [$\operatorname{Sp}(n)$](/sp/) to degree 23 and further at the prime 2, with Bott's stable groups, the maps to the spheres and the $J$-homomorphism, and those of the [exceptional groups](/exceptional/) $G_2$, $F_4$, $E_6$, $E_7$, $E_8$ as far as the sources go. Long exact sequences are now data: the atlas checks its tables against the EHP sequence and the sequences of the fibrations at every place where three neighbouring groups are known. In [Lean](/lean/), 130 statements are proved, after 39 in v0.6.0. Among them are Freudenthal's suspension theorem, the first stem $\pi_{n+1}(S^n)\cong\mathbb{Z}/2$ for $n\geq3$, the splitting of the homotopy groups of $S^4$ and $S^8$ by the Hopf fibrations, the stable groups of $\operatorname{SU}$, $\operatorname{SO}$ and $\operatorname{Sp}$ in low degrees, the suspension theorem over $C_2$ with the stems it reaches, and the first motivic values, the homotopy sheaves of $\mathbb{G}_m$ over every field. The exceptional groups are defined in Lean, so every cell of their atlas has a statement. A new page shows the [progress](/progress/) of every atlas towards its goal, and this page starts with the graph of the proofs.

## v0.6.0 — 17 December 2026, a preview

The sixth tagged version, a consolidation. The first [proofs in Lean](/lean/) outside the classical atlases: seven statements over $C_2$, on the fixed-point map $\pi^{C_2}_{a,b}(S^{p,q})\to\pi_{a-b}(S^{p-q})$ in the range where it is bijective or onto, and in negative stable stems. The [classical unstable atlas](/classical-unstable/) now has the integral groups $\pi_{n+k}(S^n)$ for $23\leq k\leq31$: the sources print them one prime at a time, the atlas adds the primary parts up, and the [étale atlas](/etale/) reaches stem 32 with them. The table of [$C_2$-equivariant stable stems](/c2-stable/) goes further to the right, where little is known, and the sentence above every table says how many of its groups have no value. Wild guesses for open cells now agree with everything the atlas knows about the group. The site has a new frame, a sign for every atlas, long lists folded to one line per item, and a switch between light and dark; the grids tell what is proved in Lean from what is proved in the literature. All code is now under the Apache License 2.0, the licence of mathlib and TauCeti; the data stay under CC BY 4.0.

## v0.5.0 — 16 December 2026, a preview

The fifth tagged version. Every [Lean](/lean/) statement of the atlas is now written on definitions built on mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti): no placeholder is left. New as definitions since v0.4.0 are, among others, the sheaves of Milnor–Witt and Milnor K-theory on all morphisms of smooth schemes, the Grothendieck–Witt sheaves, the completed and the $\eta$-periodic spheres, the complex, real and $C_2$-equivariant realization maps, and the hermitian K-theory spectrum $\mathbf{KQ}$ with its effective cover. This says what the statements mean, not that they hold: most of their proofs are still open, and that $\mathbf{KQ}$ and its effective cover, as defined, are those of the literature is argued in the files, not proved. Among the values, the [classical stable stems](/classical-stable/) $\pi^s_{70}$, $\pi^s_{71}$, $\pi^s_{84}$, $\pi^s_{87}$ and $\pi^s_{90}$ are now determined, from the work of Isaksen–Wang–Xu, Burklund–Isaksen–Xu and Lin–Wang–Xu, and $\pi^s_{40}$ is corrected; the rational $C_2$-equivariant stems are complete. Some values are the atlas's own conclusions, stated by no source we read, and are marked so, among them the 2-completed stem $\pi_{15,8}$, $C_2$-equivariant and over $\mathbb{R}$. Many points of the [dissent](/dissent/) page are settled, and $\pi_{-1,-2}$ over finite fields is corrected.

## v0.4.0 — 11 December 2026, a preview

The fourth tagged version. Over an algebraically closed field, the [motivic stable atlas](/motivic-stable/) now shows the values known over $\mathbb{C}$: Bachmann–Burklund–Xu prove that the stems of the sphere completed at $2$ and $\eta$ are the same over every algebraically closed field of characteristic $\neq2$, and in characteristic $0$ this completion is the 2-completion. To say this, the atlas has two new tools: a completion at $\eta$, kept apart from the 2-completion wherever the two are not known to agree, and base rules, which carry the values of one base to another. Over algebraically closed fields of characteristic $0$, 1081 cells that showed only a rational value now show a 2-complete group; in characteristic $p>2$ the values with $s\geq w\geq0$ follow from Wilson–Østvær. In [Lean](/lean/), the motivic homotopy sheaves $\pi_{a,b}$ (for $a\geq b+1$), the motivic sphere spectrum with its stems $\pi_{s,w}$, and the $C_2$-equivariant stable stems are now definitions instead of placeholders, and $\pi_n(S^n)\cong\mathbb{Z}$ is proved for every $n\geq1$. Also new since v0.3.0: stories of the spheres of the division algebras and of the Hopf bundles, on the sphere pages, answers to several of the points the atlas [did not understand](/dissent/), and Theorem 3 of the Asok–Bachmann–Hopkins survey (arXiv 2607.26190), stated there without a complete proof: complex realization of morphisms of quadrics is onto $\pi_n(S^m)$.

## v0.3.0 — 10 December 2026, a preview

The third tagged version, and the first with Lean code of the atlas's own that goes beyond what mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti) provide. The unstable $C_2$-equivariant homotopy groups of representation spheres are now defined in Lean instead of assumed: for any group, the homotopy groups of the space of based equivariant maps; for $C_2$, the representation spheres $S^{a,b}$, their fixed points and the fixed-point map. It is proved, without gaps, that $\pi^{C_2}_{a,b}(S^{p,q})$ so defined is the set of based $C_2$-homotopy classes of based $C_2$-maps $S^{a,b}\to S^{p,q}$: by the exponential law, and $S^N\wedge S^{b\sigma}\cong S^{N+b\sigma}$ through an explicit map. Nine of the eleven $C_2$-unstable statements on the [Lean page](/lean/) are now stated on these definitions, without placeholders; their proofs are still open. The code is `Equivariant.lean` and `EquivariantSmash.lean`{{#repo}} in the [repository]({{repo}}/tree/main/lean/AtlasOfSpheres){{/repo}}; the plan is to offer it to TauCeti, and later to mathlib. Also new since v0.2.0: every classical item has a Lean statement, the repository is public, and every stable stem and classical sphere has a page of its own.

## v0.2.0 — 7 December 2026, a preview

The second tagged version, the first that search engines may index. It is still a preview: its content changes without notice, its addresses may still change, and it has no DOI yet. New since v0.1.0, among much else: the [Lean page](/lean/) separates what is formally proved from what is only formalized, the [notes](/notes/) start with a reading order, the [conventions](/conventions/) have a section on bases, sphere pages with nothing beyond the vanishing range stay out of search, and formulas read as text where they are extracted.

## v0.1.0 — 6 December 2026, a preview

The first tagged version, shown to colleagues before the first public release. It is not indexed by search engines and has no DOI; please do not cite it yet. Corrections and doubts are welcome, see [about](/about/).
