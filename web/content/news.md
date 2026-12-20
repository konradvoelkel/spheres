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

## v0.8.0 — 20 December 2026, a preview

In [Lean](/lean/), 157 statements are proved (130 in v0.7.0), among them $\pi_5(S^3)\neq 0$, which closes the second stem $\pi_{n+2}(S^n)$, and
$\pi_1$ to $\pi_5$ of $G_2$. The Freudenthal rule and the realization rule of the quadrics are stated on their whole ranges. The Lean code was
worked on by five sessions at once and then went through a quality round: nearly every declaration now says its mathematics in a sentence,
and the next steps towards mathlib are planned (`research/lean-superstructure.md` in the repository).

## v0.7.0 — 18 December 2026, a preview

Four new atlases, for the groups acting on spheres: [$\operatorname{SU}(n)$](/su/), [$\operatorname{SO}(n)$](/so/), [$\operatorname{Sp}(n)$](/sp/) and the [exceptional groups](/exceptional/). The atlas now checks its tables against long exact sequences. In [Lean](/lean/), 130 statements are proved, among them Freudenthal's suspension theorem and the first stem.

## v0.6.0 — 17 December 2026, a preview

The first Lean proofs over $C_2$. The [classical unstable atlas](/classical-unstable/) gets the integral groups $\pi_{n+k}(S^n)$ for $23\leq k\leq31$. All code is now under the Apache License 2.0; the data stay under CC BY 4.0.

## v0.5.0 — 16 December 2026, a preview

Every [Lean](/lean/) statement now rests on definitions built on mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti), with no placeholder left. The [classical stable stems](/classical-stable/) $\pi^s_{70}$, $\pi^s_{71}$, $\pi^s_{84}$, $\pi^s_{87}$ and $\pi^s_{90}$ are now determined.

## v0.4.0 — 11 December 2026, a preview

Over algebraically closed fields, the [motivic stable atlas](/motivic-stable/) shows the values known over $\mathbb{C}$, after Bachmann–Burklund–Xu. In Lean, $\pi_n(S^n)\cong\mathbb{Z}$ is proved for every $n\geq1$.

## v0.3.0 — 10 December 2026, a preview

The $C_2$-equivariant homotopy groups of representation spheres are defined in Lean. Every classical item has a Lean statement, and the repository is public.

## v0.2.0 — 7 December 2026, a preview

The first version that search engines may index.

## v0.1.0 — 6 December 2026, a preview

The first tagged version, shown to colleagues.
