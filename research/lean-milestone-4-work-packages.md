# Milestone 4: realizations and completion, as work packages (2026-12-15)

> **Status: 4.1–4.7 built.** The site consists of separated schemes since 2026-12-15 (§2). The rules for agents are
> those of `lean-milestones-1-2-work-packages.md`.

Removes: `complex_unstable`, `real_unstable`, `complex_stable`, `completion`, `EtalePi`. The map
`c2_stable_realization` was milestone 5 (5.3, built the same day), and with it the axiom `AtlasMap` is gone.

## 1. The route for the realizations

A class of $\pi_{a,b}(X)(\mathbb C)$ is a map into the fibrant replacement $RX$, not into $X$. `IsMotivicFibrant` is a
right lifting property against `motivicJ`, and maps $X\to W$ into a fibrant $W$ extend over $X\to RX$, uniquely up to
homotopy (`MotSpaceFtOn.fibrantReplacementLift`, `piGrpMap_eq_of_toFibrantReplacement_comp_eq`; both built). So it is enough
to find one fibrant target:

$$W(U)=\mathrm{Sing}\,\mathrm{Map}(U(\mathbb C),K),\qquad K=S^p=S^{p,q}(\mathbb C),$$

and to prove that $W$ is motivically fibrant. The map of homotopy groups is then: extend $S^{p,q}\to W$ over $RS^{p,q}$,
take $\pi_{a,b}$, and identify $\pi_{a,b}(W)(\mathbb C)$ with $\pi_a(K)$. No model structure is needed. This route is ours;
it was checked by hand; in Lean so far the descent statement below (4.3, 4.4).

Fibrancy of $W$ is three statements:

- **Homotopy invariance:** $\mathbb A^1(\mathbb C)=\mathbb C$ is contractible. Easy.
- **The empty scheme:** $W(\emptyset)$ is a point. Easy.
- **Nisnevich descent:** for a distinguished square ($j:U\to X$ open, $p:V\to X$ étale, an isomorphism over
  $Z=X\setminus U$) the map from the double mapping cylinder $M=U\cup(U\times_XV)\times I\cup V$ to $X$, on complex points,
  is a homotopy equivalence. Here $p$ has a section $s$ on a neighbourhood $O$ of $Z(\mathbb C)$; with a Urysohn function
  $\lambda$ (1 on $Z$, support in $O$) the inverse sends $x$ to $x$ in $U$ where $\lambda=0$, to the point $(s(x),\lambda(x))$ of
  the cylinder in between, and to $s(x)$ in $V$ where $\lambda=1$.

## 2. The site: separated schemes (decided)

The homotopy of the last point needs $X(\mathbb C)$ and $V(\mathbb C)$ Hausdorff, that is $X$ and $V$ **separated**. Konrad
decided on 2026-12-15 to restrict `SmFtSite` to separated schemes, as Asok and Fasel do (arXiv:1209.5631v4, "Write
$\mathrm{Sm}_k$ for the category of schemes that are smooth, separated and have finite type"). Built the same day
(`SmFtSite.lean`): objects are quasi-compact and separated as schemes, over a separated base the same as separated over $S$
(`Scheme.isSeparated_iff_of_hom`); in a distinguished square $V$ is required to be separated, $U$ and $U\times_XV$ then are.
That the site with the non-separated schemes gives the same homotopy sheaves is expected and not formalized.

## 3. The packages

| | Content | Needs | State |
|---|---|---|---|
| 4.1 | `EtalePi`, `completion`: the Bousfield–Kan completion | – | built, `BousfieldKan.lean` |
| 4.2 | $X(\mathbb C)$, $X(\mathbb R)$ as spaces, functorial; open immersions, products | – | in TauCeti |
| 4.3 | Hausdorff, paracompact; étale gives a local homeomorphism; §1 for distinguished squares | 4.4 | built, `ComplexPoints.lean` |
| 4.4 | The homotopy equivalence of §1 as a statement on topological spaces | – | built, `NisnevichHomotopy.lean` |
| 4.5 | $W$ is motivically fibrant | 4.3, 4.4 | built, `MappingPresheaf.lean`, `PointsRealization.lean` |
| 4.6 | `complex_unstable`, `real_unstable` | 4.5 | built, `RealizationMaps.lean` |
| 4.7 | `complex_stable`, the colimit along the $\mathbb P^1$-suspension | 4.6 | built, `StableRealization.lean` |

**4.1.** Source: Bousfield–Kan, *Homotopy Limits, Completions and Localizations* (LNM 304), Ch. I, 2.1 (p. 14), 3.3 (p. 19),
4.1 and 4.2 (pp. 20–21). `EtalePi ℓ n i` is $\pi_i$ of the realization of $R_\infty\mathrm{Sing}(S^n)$ for $R=\mathbb Z/\ell$;
`completionHom` is induced by $\phi:X\to R_\infty X$. Not proved: that $R_\infty X$ is a Kan complex, and the cosimplicial
identities of the resolution (the definition does not use them).

**4.2.** Nothing to build, against the first version of this plan: TauCeti has the functor `complexPointsFunctor` (and
`pointsFunctor k R` for other coefficients) in `Topology/Algebra/PointTopology/Scheme/`, which preserves finite limits,
with Hausdorff points for separated schemes, local compactness, and openness of smooth morphisms.

**4.3.** Built 2026-12-15 for any locally compact, second countable, complete normed field: an étale morphism is a local
homeomorphism on points (open as a smooth morphism, locally injective since its diagonal is an open immersion), the points
of a scheme of finite type are second countable, and a point outside $U$ lifts uniquely to $V$. The result is
`SmFtSite.DistSquare.exists_homotopyEquiv_points`. No implicit function theorem had to be proved here.

**4.5.** Built 2026-12-15. From the homotopy equivalence to the lifting property against `motivicJ`: $W$ must turn the
homotopy pushout of presheaves into maps out of `DoubleCyl` $\times\,\Delta^n$, and a homotopy equivalence must give the
extension along the pushout products with $\partial\Delta^n\to\Delta^n$ (the mapping cylinder inclusion of a homotopy
equivalence is a deformation retract). `motivicJ` also contains the images under $\mathbb G_m\times-$; for them
$W(\mathbb G_m\times-)$ has to be of the same form, with $K$ replaced by a mapping space.

**4.4.** Built 2026-12-15: `DoubleCyl.exists_homotopyEquiv`, for $X$ paracompact and normal, $V$ Hausdorff, $p:V\to X$ a local
homeomorphism, $U$ open, $p$ bijective over $X\setminus U$; the equivalence is the projection. The section over the closed set
extends to a neighbourhood by `exists_section_of_isLocalHomeomorph`, which needs paracompactness (this plan first asked
only for normality). So 4.3 has to give $X(\mathbb C)$ paracompact.

**4.6.** Also needed: the sections over $\mathrm{Spec}\,\mathbb C$ of the Nisnevich sheafification are those of the presheaf
(every Nisnevich cover of the spectrum of a field splits), and $\pi_{a,b}(W)(\mathbb C)\to\pi_a(K)$.
Built 2026-12-15. The loop in $\mathbb C^\times$ is TauCeti's cube map $I\to S^1$, and $z\mapsto z/|z|$ sends it back to that
cube map exactly. Real realization is the $C_2$-equivariant map followed by the fixed points.
