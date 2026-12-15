# Milestone 4: realizations and completion, as work packages (2026-12-15)

> **Status: a plan, 4.1 built.** One decision is open (§2): whether the site consists of separated schemes. The rules for
> agents are those of `lean-milestones-1-2-work-packages.md`.

Removes: `complex_unstable`, `real_unstable`, `complex_stable`, `completion`, `EtalePi`. The map
`c2_stable_realization` is milestone 5, so the axiom `AtlasMap` itself stays until then.

## 1. The route for the realizations

A class of $\pi_{a,b}(X)(\mathbb C)$ is a map into the fibrant replacement $RX$, not into $X$. `IsMotivicFibrant` is a
right lifting property against `motivicJ`, and maps $X\to W$ into a fibrant $W$ extend over $X\to RX$, uniquely up to
homotopy (`MotSpaceFtOn.fibrantReplacementLift`, `piGrpMap_eq_of_toFibrantReplacement_comp_eq`; both built). So it is enough
to find one fibrant target:

$$W(U)=\mathrm{Sing}\,\mathrm{Map}(U(\mathbb C),K),\qquad K=S^p=S^{p,q}(\mathbb C),$$

and to prove that $W$ is motivically fibrant. The map of homotopy groups is then: extend $S^{p,q}\to W$ over $RS^{p,q}$,
take $\pi_{a,b}$, and identify $\pi_{a,b}(W)(\mathbb C)$ with $\pi_a(K)$. No model structure is needed. This route is ours;
it was checked by hand, not in Lean.

Fibrancy of $W$ is three statements:

- **Homotopy invariance:** $\mathbb A^1(\mathbb C)=\mathbb C$ is contractible. Easy.
- **The empty scheme:** $W(\emptyset)$ is a point. Easy.
- **Nisnevich descent:** for a distinguished square ($j:U\to X$ open, $p:V\to X$ étale, an isomorphism over
  $Z=X\setminus U$) the map from the double mapping cylinder $M=U\cup(U\times_XV)\times I\cup V$ to $X$, on complex points,
  is a homotopy equivalence. Here $p$ has a section $s$ on a neighbourhood $O$ of $Z(\mathbb C)$; with a Urysohn function
  $\lambda$ (1 on $Z$, support in $O$) the inverse sends $x$ to $x$ in $U$ where $\lambda=0$, to the point $(s(x),\lambda(x))$ of
  the cylinder in between, and to $s(x)$ in $V$ where $\lambda=1$.

## 2. Open decision: separated schemes

The homotopy of the last point needs $X(\mathbb C)$ and $V(\mathbb C)$ Hausdorff, that is $X$ and $V$ **separated**.
`SmFtSite` (`SmFtSite.lean`) has the smooth quasi-compact $S$-schemes, separated or not. Asok and Fasel take the smooth
*separated* schemes of finite type (arXiv:1209.5631v4, "Write $\mathrm{Sm}_k$ for the category of schemes that are smooth,
separated and have finite type").

- **(a) Restrict `SmFtSite` to separated schemes.** Follows that source; every definition on the site (motivic homotopy,
  stable groups, hermitian K-theory sheaves) changes its site, and the proofs have to be rebuilt. Not tried, so the
  effort is not known. Proposed.
- **(b) Keep the site** and prove descent for non-separated schemes. The explicit homotopy fails there. I expect the map to
  be a weak equivalence still, by a local criterion for weak equivalences (McCord), which I did not find in mathlib or
  TauCeti.

That the two sites give the same homotopy sheaves is expected and would not be formalized.

## 3. The packages

| | Content | Needs | State |
|---|---|---|---|
| 4.1 | `EtalePi`, `completion`: the Bousfield–Kan completion | – | built, `BousfieldKan.lean` |
| 4.2 | $X(\mathbb C)$, $X(\mathbb R)$ as spaces, functorial; open immersions, products, $\mathbb A^n$, $\mathbb G_m$ | – | open |
| 4.3 | Separated gives Hausdorff; second countable, hence normal for smooth $X$; étale gives local homeomorphism | 4.2 | open |
| 4.4 | The homotopy equivalence of §1 as a statement on topological spaces | – | open |
| 4.5 | $W$ is motivically fibrant | §2, 4.3, 4.4 | open |
| 4.6 | `complex_unstable`, `real_unstable` | 4.5 | open |
| 4.7 | `complex_stable`, the colimit along the $\mathbb P^1$-suspension | 4.6 | open |

**4.1.** Source: Bousfield–Kan, *Homotopy Limits, Completions and Localizations* (LNM 304), Ch. I, 2.1 (p. 14), 3.3 (p. 19),
4.1 and 4.2 (pp. 20–21). `EtalePi ℓ n i` is $\pi_i$ of the realization of $R_\infty\mathrm{Sing}(S^n)$ for $R=\mathbb Z/\ell$;
`completionHom` is induced by $\phi:X\to R_\infty X$. Not proved: that $R_\infty X$ is a Kan complex, and the cosimplicial
identities of the resolution (the definition does not use them).

**4.2.** The topology: $X(\mathbb C)$ has the final topology for the maps $\mathrm{Hom}(A,\mathbb C)\to X(\mathbb C)$ of the affine
opens $\mathrm{Spec}\,A$, where $\mathrm{Hom}(A,\mathbb C)\subseteq\mathbb C^A$ has the product topology. TauCeti has analytic models
of affine schemes only (`Geometry/ComplexAnalyticSpace/Affine/Scheme.lean`). The step to check first: for a basic open
$D(f)$ the two topologies agree.

**4.3.** The étale statement needs the implicit function theorem for standard étale maps. Probably the largest step.

**4.4.** Independent of schemes. The hypotheses: $X$ normal Hausdorff, $V$ Hausdorff, $p:V\to X$ a local homeomorphism, $U$ open,
$p$ bijective over $X\setminus U$. A first lemma: a section over the closed set extends to a neighbourhood.

**4.6.** Also needed: the sections over $\mathrm{Spec}\,\mathbb C$ of the Nisnevich sheafification are those of the presheaf
(every Nisnevich cover of the spectrum of a field splits), and $\pi_{a,b}(W)(\mathbb C)\to\pi_a(K)$.
