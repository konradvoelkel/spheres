# What's new

One entry per release, newest first. Each release is a tag of the repository; the footer of every page names the release it was built from, or "Unreleased" with the commit. What the atlas concludes itself, not refereed and without a claim of originality, is on [New results](/new-results/).

The statements of the atlas proved in Lean, day by day ([progress](/progress/) has the rest):

{{lean_graph}}

## v1.0.0, the first stable release — planned

The first stable version of the Atlas of Spheres, with a DOI. Until then every release is a preview: the content changes without notice, and addresses may still change. This build is {{release}}, commit {{commit}} ({{date}}).

What v1.0.0 will contain, counted on this build:

- {{atlases}} atlases (motivic unstable and stable, η-periodic, classical unstable and stable, $C_2$-equivariant unstable and stable, étale; the groups $\operatorname{SU}(n)$, $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$ and the exceptional groups, also $C_2$-equivariant and motivic; the spectra ko, ku and tmf and the $K(1)$-local sphere, and the motivic spectra kq and kgl), joined by {{maps}} maps and {{map_rules}} map rules that carry values and constraints across;
- {{entries}} entries, {{families}} families, {{rules}} rules and {{tables}} source tables with {{table_cells}} cells, each with its sources at a theorem, table or page, its status in the literature and how far the atlas has checked it;
- the [open problems](/open/), the [Lean statements](/lean/) of the proved results, the [notes](/notes/) on why the numbers are what they are, and the [corrections](/corrections/): misprints and disagreements in the literature, with what the atlas enters;
- the first [proofs in Lean](/lean/), of classical, $C_2$-equivariant and motivic values and of values of the groups;
- the whole dataset as [atlas.json](/data/atlas.json) and every cell as [data files](/data/), under CC BY 4.0.

## v0.12.0 — 31 December 2026, a preview

**Homotopy spheres.** A new page gives [the groups of homotopy spheres](/groups-of-homotopy-spheres/) $\Theta_n$ for $n\leq126$, computed from our stable stems: the group wherever the stem is known, otherwise bounds.

**Unstable groups.** Our groups at the prime 2 in the stems 33 to 50 no longer need Baer's data. We computed the unstable Adams spectral sequence with [a program of our own](/tools/#unstable), and our arguments hold on its pages. Still taken from others are the rules of Baer's preprint, the stable differentials of Lin, Wang and Xu, and published groups. A few groups at 2 are new since the last version, for example $\pi_{53}(S^{10})$, and so is the order of $\pi_{55}(S^6)$ at 2. Two of the orders, those of $\pi_{59}(S^{14})$ and $\pi_{60}(S^{14})$, still assume that one differential $d_4$ vanishes. Six more groups of [$G_2$ and $F_4$](/classical-exceptional/) are worked out from the literature.

**With an involution, and motivic.** 66 more [unstable $C_2$-equivariant groups](/c2-unstable/). The second unstable homotopy sheaf of [$\operatorname{Spin}_n$](/motivic-spin/) for $n\geq10$, and the second and third of [$\operatorname{Sp}_{2n}$](/motivic-sp/), now also in the lower weights, both over fields of characteristic 0 that contain an algebraically closed field. Over $\mathbb{R}$ the table of [stable groups](/motivic-stable/) has 80 more places, 62 of them zero, worked out from the tables of Belmont and Isaksen. The [motivic cells of the octonionic plane](/notes/hopf-fibrations/#the-octonionic-plane-over-a-field) are described in the essay on Hopf fibrations. Over any base scheme Lean proves how the plane is glued from the octonionic line and an $\mathbb{A}^8$, from one hypothesis on the Nisnevich topology that is not proved there.

**Two more tables.** [K-groups, hermitian K-groups and Witt groups](/k-kq-kw/) of the bases side by side, and [lower bounds for the stable stems from tmf](/classical-stable/f/bmq_stems_with_image_in_tmf/).

**What is new, and how it is known.** [New results](/new-results/) now counts only what we computed or derived ourselves. What a specialist gets from the sources without a new idea stands apart, with credit to them. Two tables of Mahowald's memoir of 1967, which we had not compared before, already give the form of most of our groups near the stable range, so these are no longer counted. None of our own results is refereed. Another new page says [how the values are known](/how-known/): whether a source or an argument of ours names a computer program, whether Lean checks the value, or whether we have no record.

**Mistakes of ours, corrected.** 801 motivic values that were carried from one place to another did not show a condition they need (a value counts once for each kind of base field). For example, a group proved only for some $p$-adic fields stood over all of them. 322 of them, 161 over $\mathbb{R}$ and the same 161 over number fields, are not proved there at all and are removed; at the others the condition is now marked with †. And in positive characteristic our values away from 6 were given at the prime equal to the characteristic too, where we had no proof. For $\pi_3$ of $S^{3,2}$ and $\operatorname{SL}_3$ we now have one; the values of $\pi_3$ of $G_2$ and $F_4$ are withdrawn.

**Lean.** For 2,376 of the groups in our tables Lean checks the value shown: 420 are not zero, 863 are zero, and for 1,093 it checks only the group after tensoring with $\mathbb{Q}$. New proofs in Lean: the punctured plane $\mathbb{A}^2\smallsetminus0$ is the motivic sphere $S^{3,2}$, and $\mathbf{K}^{MW}_1/h\cong\mathbf{I}^1$ where 2 is invertible. Many more results have a [Lean statement](/lean/), among them those on motivic cohomology and on kq and kgl; these are statements only, not proofs. Our stable homotopy categories are now compared with the ∞-categories of [TauCeti](/lean/elsewhere/), and Freudenthal's theorem is taken from there.

**Corrections.** 26 more entries on the page of [corrections](/corrections/) to papers, seven of them on Mahowald's memoir. Ten of the 26 are misprints, and one is still open.

**On AI.** Konrad Völkel's statement [on AI and the atlas](/about/ai/) says what the atlas is for, how it uses a language model and how it gives credit.

**New addresses.** The atlases of the classical groups moved, for example from `/su/` to [`/classical-su/`](/classical-su/), and all data files are below [`/data/`](/data/). Old links still work.

**Easier to use.** The grids load in pieces, so the home page starts with 0.4 MB of data instead of 21 MB. They are easier to use by touch and without colours, and wide tables keep their first column in view on a phone. The filter by technique now covers about five sixths of the values. There are two new essays, on [polynomial maps between spheres](/notes/polynomial-maps/) and on [combing a sphere over a field](/notes/combing-spheres/), and the pages of $S^5$ and $S^6$ tell their story, with the open question whether $S^6$ is a complex manifold.

## v0.11.0 — 27 December 2026, a preview

**What the atlas adds.** A new page, [New results](/new-results/), collects what we conclude ourselves: what was known before, what we add, how, and how far to trust it. No expert has refereed these results, and some rest on data that we did not compute again; the page says which are the least certain.

**Stable stems.** The atlas now gives whole groups in eleven more stems from 85 to 110, for example $\pi_{85}^s$ and $\pi_{110}^s$. The first stem without a group is [95](/first-unknown-stable-stem/), where four groups remain possible.

**Unstable groups.** Several hundred groups are new. At the prime 2 they lie in the stems 33 to 50; most of these rest on a preprint of Baer whose proofs we did not check. Between the stems 35 and 89 there are whole groups near the stable range, for example $\pi_{125}(S^{63})$. More [$C_2$-equivariant groups](/c2-unstable/) and more groups of [$\operatorname{SU}(n)$](/classical-su/), [$\operatorname{SO}(n)$](/classical-so/) and [$\operatorname{Sp}(n)$](/classical-sp/) are in too.

**New atlases.** The split groups [$\operatorname{SL}_n$](/motivic-sl/), [$\operatorname{Sp}_{2n}$](/motivic-sp/), [$\operatorname{Spin}_n$](/motivic-spin/) and [$G_2$ to $E_8$](/motivic-exceptional/) as motivic spaces, the compact groups [with an involution](/c2-su/), and [spectra other than the sphere](/classical-spectra/): $ko$, $ku$ and $tmf$. Their motivic relatives [$\mathbf{kq}$ and $\mathbf{kgl}$](/motivic-spectra/), hermitian and algebraic $K$-theory, have cells left open where we found no source.

**Motivic stable stems.** Over $\mathbb{C}$ the [Adams spectral sequence](/ext/motivic-c/) is there up to stem 40, with differentials, hidden extensions, groups and generators.

**Forty new essays.** Among them are [the history](/notes/history/) of the subject told through the works we use, [why quadratic forms appear](/notes/why-quadratic-forms/) in motivic homotopy theory, [braids and the homotopy groups of $S^2$](/notes/braids/), [knots](/notes/knots/) and [four-manifolds](/notes/four-manifolds/). The [notes page](/notes/) suggests three ways in.

**Lean.** The Steinberg relation in motivic homotopy is proved in [Lean](/lean/), in a form for motivically fibrant spaces; that this is the usual statement is so far only on paper. The homotopy groups of $F_4$ in degrees 1 to 5 are proved too. That makes 213 statements proved, after 158. For the new stable stems, Lean checks [the steps from named hypotheses to the groups](/lean/#conditional), not the hypotheses. A page now says so when its Lean statement is weaker than its text.

**Easier to use.** Pages are lighter and shorter, and "Go to a group" on the home page finds a group by its name.

**Thanks.** Our thanks to Alon Amit, who pointed us to the papers of Thomeier and Toda on the unstable groups. With Claude, he compared our groups with his own data: all 910 of our 3-primary groups up to stem 79, and 265 groups and 57 orders near the stable range in the stems 34 to 89. No difference was found.

## v0.10.0 — 23 December 2026, a preview

**Stable stems beyond 90.** The atlas has three whole groups beyond stem 90, [$\pi_{91}^s$](/classical-stable/stem/91/), [$\pi_{92}^s$](/classical-stable/stem/92/) and [$\pi_{97}^s$](/classical-stable/stem/97/), for the other stems up to 127 [a range for the order](/ext/large/#ranges) of the 2-primary part, and an upper bound for it up to stem 158. We conclude the groups and the ranges from the dataset of Lin, Wang and Xu, and the bounds from published tables and our own; no source we read states them, and nobody has refereed them. Such values now carry the mark ∴, "concluded here". A new page answers a common question: [What is the first unknown stable stem?](/first-unknown-stable-stem/)

**Generators.** The pages of the [stable stems](/classical-stable/) 0 to 29 name the generators and say how they multiply. The pages of the spheres $S^2$ to $S^{21}$ name those at the prime 2 up to stem 19, after Toda ([example: $S^3$](/classical-unstable/s/3/#generators)). For 584 unstable groups in the stems 33 to 50 the order of the 2-primary part is now given, exactly or between two bounds, after a preprint by Baer whose proofs were not checked here.

**Our own computations.** Three programs of the atlas, all [public](/tools/), stand behind new tables: [Ext over $\mathbb{C}$](/ext/large/) up to stem + filtration 269, the spectral sequence [modulo $\tau$](/ext/mod-tau/) with all its differentials up to stem 95, and the Adams–Novikov $E_2$ page at [the primes 3 to 23](/ext/odd/). No expert has reviewed these programs; each page says what the tables were compared with. If spectral sequences are new to you, start with [In plain words](/ext/explainer/).

**Lean.** For stem + filtration up to 30, [Lean](/lean/) has checked the table of Ext, classically, over $\mathbb{C}$ and modulo $\tau$. The group $\pi_5(S^2)\cong\mathbb{Z}/2$ is proved too.

**Easier to read and to correct.** Long pages list their sections beside the text, and every work, note and map has a page of its own. Five essays tell the main subjects at length, for example [why 24](/notes/why-24/) and [Hopf fibrations](/notes/hopf-fibrations/). "Dissent" is now called [Corrections](/corrections/). The votes have ended; instead, every result and every cell has "Report a mistake", where a few words are enough. The texts and pictures are now under CC BY 4.0, like the data.

## v0.9.0 — 22 December 2026, a preview

[How the groups are computed](/ext/): the atlas now shows the first step behind the stable groups at the prime 2, the $E_2$ page of the Adams spectral sequence, [classical](/ext/classical/) and [over $\mathbb{C}$](/ext/motivic-c/), with a chart, the name of nearly every class, and how large each stem can be at most. The pages of the [stable stems](/classical-stable/) up to 54 link to their classes. Differentials and extensions are still missing.

New values: the [exceptional groups](/classical-exceptional/) now have $E_6$ integrally in degrees 10 to 22, $\pi_{25}(G_2)\cong\mathbb{Z}/224\oplus\mathbb{Z}/2$, and $F_4$, $E_6$, $E_7$ and $E_8$ at the large primes, after Mimura and Toda; $\operatorname{SU}(3)$, $\operatorname{SU}(4)$ and $\operatorname{Sp}(2)$ have $\pi_{26}$. In the [motivic unstable atlas](/motivic-unstable/), two preprints of December 2026 settle Morel's question on the degree-one Hurewicz map, and a third describes $\pi_1(S^1\wedge\mathbb{G}_m^{\wedge i})$ for $i\geq3$ outside characteristic 2. Pages that cite the third say that its proofs were not checked here.

The site is more careful about what it claims. A value that no source states, but that the atlas concludes from several, now says so; groups known only in part are no longer counted as known; and the [open problems](/open/) were compared with the literature up to December 2026.

## v0.8.0 — 20 December 2026, a preview

In [Lean](/lean/), 157 statements are proved (130 in v0.7.0), among them $\pi_5(S^3)\neq 0$, which closes the second stem $\pi_{n+2}(S^n)$, and
$\pi_1$ to $\pi_5$ of $G_2$. The Freudenthal rule and the realization rule of the quadrics are stated on their whole ranges. The Lean code was
worked on by five sessions at once and then went through a quality round: nearly every declaration now says its mathematics in a sentence,
and the next steps towards mathlib are planned (now in `research/lean-plan.md` in the repository).

## v0.7.0 — 18 December 2026, a preview

Four new atlases, for the groups acting on spheres: [$\operatorname{SU}(n)$](/classical-su/), [$\operatorname{SO}(n)$](/classical-so/), [$\operatorname{Sp}(n)$](/classical-sp/) and the [exceptional groups](/classical-exceptional/). The atlas now checks its tables against long exact sequences. In [Lean](/lean/), 130 statements are proved, among them Freudenthal's suspension theorem and the first stem.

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
