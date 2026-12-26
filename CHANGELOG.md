# Changelog

Important changes, newest first. Entries before `v0.4.0` (2026-12-04 to 2026-12-11) are in
[`docs/CHANGELOG-before-v0.4.0.md`](docs/CHANGELOG-before-v0.4.0.md).

## Unreleased

- **Five stable stems concluded here:** $\pi^s_{85}$, $\pi^s_{93}$, $\pi^s_{94}$, $\pi^s_{109}$ and $\pi^s_{110}$ as whole groups, by our own arguments from published tables and our own computations, unrefereed and marked as such (`research/stems-push.md`). Stem 86 is argued too but waits for one hidden 2-extension.
- **Smaller upper bounds for 20 of the 2-primary stable stems 152 to 176**, for example $2^{67}$ instead of $2^{77}$ in stem 158 and $2^{71}$ instead of $2^{79}$ in stem 159 ([`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/#bounds)); no bound rises. The table of
  [`algnov`](https://github.com/konradvoelkel/algnov) goes to stem 180 now (before: 150). For its differentials beyond stem 120 we know no published table to compare with. What was checked: `research/stem-bounds.md` §4.
- **118 more unstable groups, of which only the order was known**: 57 just before the stable range in the stems 35 to 87 (after Thomeier, 1966), among them the three next to the Kervaire class in stem 62, and 61 at the prime 3 in the stems 58 to 78
  (after Toda, 2003). 70 of them are conclusions of ours that nobody has refereed, and say so. And 52 more orders at 2, for spheres from $S^{36}$ on, after Baer (2026).
- **Names for 3122 more generators.** At the prime 3 the unstable stems 46 to 79 after Toda (2003), except for 11 groups that the pages name; the stable stems 62 to 84 and 87 to 92 from the published $E_\infty$-page of Isaksen, Wang and Xu, corrected by the
  computations of Lin, Wang and Xu. In stem 32 the last two names of Miyauchi and Mukai are matched with ours, by an argument of our own.
- **Stable stems over ℝ**: 22 groups and 24 orders in the stems 14 to 26 of Milnor–Witt degrees 8 to 11, where the atlas had nothing. Our program now computes all products in Ext over ℝ and, with the published differentials and extensions of Belmont and Isaksen, the
  last page of the Adams spectral sequence. It reproduces the 95 groups known before.
- **Stable stems beyond 90, at the prime 2.** The order at 2 in stem 94 is $2^7$, by an argument of ours that nobody has refereed; the group rests on it. For 48 of the stems 91 to 173 the range is narrower: the image of J, what $tmf$ sees, $\theta_6$ and $\eta_7$ now count at the lower end.
  `research/stems-beyond-90.md` lists for every stem from 94 to 127 which differentials are open.
- The 144-periodic families of elements of order 3 now cover 35 classes of stems (31 before), with Carrick and Davies as the source for the new ones; in the stems ≡ 3 mod 4 they lie outside the image of J.
- **The documents put in order, so that people can maintain the atlas without an assistant.** New: `docs/MAINTENANCE.md` (release, deploy, go back, raise the pins, recover), `data/ext/README.md` (how each computed table was made),
  `docs/DECISIONS.md` (in place of `DEVELOPMENT_PLAN.md`), `research/README.md` (a line for each note). `SPEC.md` says only what holds now, with its section numbers unchanged. The log of checks has a file for each day in
  `docs/verification/`. Finished notes are deleted; git has them, for example `git show 506d09df:research/lean-track-plan.md`; nine plans for Lean are now one, `research/lean-plan.md`.
- **The rational motivic stems over $\mathbb{Z}$ are explicit**: for positive Milnor–Witt stem and negative weight they are $\mathbb{Q}$ in stem $-1$ and weight $-3,-5,-7,\dots$, and 0 elsewhere (Déglise–Fasel–Khan–Jin with Borel's ranks). A new essay, [the two halves of zeta](https://spheres.konradvoelkel.com/notes/two-halves-of-zeta/),
  sets them beside the image of J.
- **A lowest height for every class at an odd prime**: Morava's vanishing theorem bounds the height of a class of the Adams–Novikov $E_2$ page from its line alone (our step). It is drawn in the charts and counted at the primes 5 to 23 (for example
  [`/ext/odd/5/`](https://spheres.konradvoelkel.com/ext/odd/5/)). The essay on the [chromatic picture](https://spheres.konradvoelkel.com/notes/the-chromatic-picture/) explains it, and now also gives the rational homotopy of the $K(n)$-local spheres and how the heights are glued.
  Hopkins's chromatic splitting conjecture is a new entry among the open problems.
- **Eighteen essays, and the [notes page](https://spheres.konradvoelkel.com/notes/) rearranged**: on weights, $\tau$, how to read an Ext chart, the maps between the atlases, $\eta$, Toda brackets, the odd primes, the exceptional groups and more.
  The history comes first, then three suggested ways in and the essays in four groups. What was read for them: `docs/VERIFICATION.md`.
- **Five new entries on the [Corrections page](https://spheres.konradvoelkel.com/corrections/)**: misprints in Ravenel 1984 and 2003, Isaksen's *Stable stems* and Lin–Wang–Xu 2024, and the group $\pi_{23}(E_8)$ in Mimura–Toda 1991. No value of the atlas changes.
- Four more entries on the Corrections page: a gap in the proof of Theorem C of Davies 2026, in stem 129, and three misprinted degrees in Isaksen–Wang–Xu 2023. No value of the atlas changes.
- A link to a cell far out in a large grid shows the answer first and draws the rest of the grid afterwards: on a slow processor after 6 seconds instead of 12.
- **Faults and additions found while writing the essays.** Where dimension 126 of the Kervaire problem is called settled, the site now says that it rests on a preprint whose proofs we did not check. Voevodsky's conjecture on the slices of the
  sphere holds integrally over all fields, by Röndigs–Spitzweck–Østvær and a recent preprint of Bachmann and Hopkins; the last step is ours. New: eleven integral groups of $E_7$ and $E_8$ (Mimura–Toda 1991), a splitting of the
  realization in $\pi_{9,6}(\mathbb{A}^2\smallsetminus0)$, and proofs of two cases of what Bredon announced, from groups of Araki and Iriye. No value of the atlas changes.
- **Corrected: false equations between names on the Ext pages**, for example "h₁²d₀ = h₀⁴h₁h₄" in stem 16, where the right-hand side is 0. Two names are now equated only where both are exactly that class (`web/lib/ext.mjs`).
- **Lean: our docstrings are in Verso**, Lean's own markup, as mathlib's since 2026-12-18. Comments only: no statement and no proof changed. The generator of the statements writes Verso too, and escapes the free text of the data, since
  Verso can run code. The rules: `lean/STYLE.md` §3.
- **Stable stems beyond 127, generators, and more unstable groups.** The ranges for the 2-primary stable stems after Lin, Wang and Xu now go to stem 173 (before: 127); twelve of the upper bounds fall by a factor 2. Toda's generators at 3 go to stem 45 (650 more),
  and four of the names of Miyauchi and Mukai in the stems 30 to 32 are matched with ours. New groups: 15 near the stable range, in the stems 38, 46, 54, 70 and 78, and 32 at the prime 3 in the stems 76 and 77. Belmont and Isaksen's tables of Ext over $\mathbb{R}$ are
  complete but for one missing row (a misprint).
- From the preprints: 144-periodic families of elements of order 3 in 31 classes of stems (Davies; Carrick and Davies), and elements of arbitrarily large order in the $C_2$-equivariant stems, with Adams differentials of every length (Kong, Ma, Xu, Zhang).
- **Site: easier for screen readers and on phones.** Every table has a name (925 of 1,624 had none), the lines that open on the map pages are headings of the page's outline, a phone draws a corner of the large grid first and blocks
  less than half as long, and the structured data name version, date, keywords and the files with their sizes, with a catalogue on `/data/`.
- **The large Ext table over $\mathbb{C}$ reaches stem + filtration 267** ([`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/), before: 240): 258,413 classes, complete over $\mathbb{C}$ to stem 133 and classically to stem 177. The upper bounds for the 2-primary stable stems
  now go to stem 176 (before: 158), and 37 of the 68 older ones fall. What the table was compared with, and how far: `docs/VERIFICATION.md`; the bounds: `research/stem-bounds.md`.
- **The homotopy groups of $F_4$ in degrees 1 to 5 proved in Lean**: $\pi_3=\mathbb{Z}$, the other four $0$, eleven cells. Down a chain of stabilizers from $F_4$ to $G_2$, whose orbits have no homotopy up to degree 6; on the way, $F_4$ acts
  transitively on the Cayley plane, and the Cayley plane is 7-connected.
- A second reading of the 131 stable cells over $\mathbb{R}$ carried over from $C_2$ and of the 68 bounds for the stems 91 to 158 that use tmf: no value and no bound changes; sources, wording and one gap in a lemma corrected (`docs/VERIFICATION.md`).
- **Lean: TauCeti `main-2026-12-25`** (before: `main-2026-12-24`), the same mathlib and Lean; one lemma of ours dropped for TauCeti's more general one, no statement changed. `scripts/tauceti_pin.py` compares two nightlies with our library: the imported modules that changed,
  new names that we have too, the commits near the atlas (also those from TauCeti's own server, which `tauceti_survey.py` does not see).
- **Lean: TauCeti `main-2026-12-24`**, mathlib `3b556f8`, Lean `v4.38.0-rc2` (before: `main-2026-12-20`, `59eeb89`, `v4.38.0-rc1`). One file of ours changed: an import added, a lemma dropped for TauCeti's of the same name; no
  statement changed, all 162 proofs stand. mathlib's docstrings are in Verso from here on. TauCeti now has the dual Steenrod algebra too, as a Hopf algebra
  (`research/lean-upstream.md`, "Since the pin of 2026-12-24").
- **First $C_2$-equivariant groups of $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$ proved in Lean**: degree 0 in weights up to 2 and degree 1 in weights 0 and 1, from the fixed groups $\operatorname{SO}(n)$ and $\operatorname{U}(n)$.
- **The groups of Toda's range checked a second way.** The orders of the 2-primary parts of $\pi_{n+k}(S^n)$ for $k\leq19$ agree in all 199 cells with the EHP spectral sequence that Behrens computed independently of Toda; two lines missing in Behrens's table are entered as a
  misprint. New notes on the largest orders in the stable stems (Burklund) and on boundaries of highly connected manifolds (Burklund, Hahn, Senger).
- Draft of a **history** of the homotopy groups of spheres, told through the works the atlas uses: `/notes/history/`, with a table of all of them by year at `/notes/history/works/`, made from the citations
  (`web/lib/works.mjs`, `research/history-lens.md`). Reworked the same day: explicit citations with a list of references (`[@Id, p. 3]` in an essay, `web/lib/essay-cite.mjs`; works outside the atlas in
  `web/content/essays/history.refs.json`), new chapters on chromatic theory and on foundations, Rokhlin's twelve for the third stem, the author named as Claude.
- **The last unstable groups in the stems 34 to 89**: 257 groups after Thomeier (1966), from the known stable stems, and 66 orders at 2 where he gives only the order. They agree with Baer's orders in all 105 places where both
  have one. For them the grid of the classical unstable atlas now reaches $S^{90}$ and stem 89.
- **3-primary groups of odd spheres in twelve more stems, 58 to 79**, after Toda (2003): 154 groups, and 61 orders with a quotient where the extension is not settled. Toda's table leaves out the unstable alpha
  family; putting it back is our step. Two misprints in his report are recorded.
- **Ext over ℝ with names and charts** ([`/ext/motivic-r/classes/`](https://spheres.konradvoelkel.com/ext/motivic-r/classes/)): the generators over $\mathbb{F}_2[\rho]$ to stem 30 and coweight 12, with $\rho$-torsion and products by $h_0$ and $h_1$, computed by us. And
  **131 stable groups over ℝ**, completed at 2, in cells that were empty: the $C_2$-equivariant groups carried over by realization, which is our step; the orders of Ext confirm them. For this the groups over $C_2$ in Milnor–Witt degrees 8 to 12 are entered to stem 13, after Iriye
  (`SPEC.md` §13.58).
- From the preprints of December 2026: $\pi_{1+b,b}(S^{i+1,i})$ for $b>2i$ after Du, and Lin's theorem that the differentials on $h_i^2$ get arbitrarily long, in the history of the Kervaire invariant problem and of Minami's conjecture.
- **Sharper bounds for the stems 91 to 158** ([`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/#bounds)): a class that goes to a class of tmf with a differential does not survive. All 68 bounds fall, by a factor up to $2^6$ (`research/stem-bounds.md` §3a). Of the six open
  factors of 2 in the stems 94 to 123, tmf excludes one length each in the stems 101 and 105; none is settled.
- **More integral groups**, concluded here from the primary parts: $\operatorname{SU}(3)$ in degrees 28 to 36, $\operatorname{Sp}(2)$ and $\operatorname{SU}(4)$ in degree 29. And the first sheaf outside the stable range of the split $\operatorname{Spin}_n$ for even $n\geq10$, as an extension, by an
  argument of our own (`SPEC.md` §13.56).
- **Generators of the stable stems 30 to 60**, from the $E_\infty$-page that Isaksen, Wang and Xu publish and, at 3, Toda's list of 2003; the orders agree with the groups of every stem (`SPEC.md` §13.52).
- **Generators at the odd primes.** The unstable groups at 3 in the stems 20 to 32 after Toda's diagrams of 2003, and at 5, 7, 11, 13, 17 and 19 in the stems 1 to 42 after his theorem of 1965, on every sphere to the first stable one, with order and suspension
  (`SPEC.md` §13.53). The five classes at 3 that had no name are $\alpha^*_4$ and $\alpha^*_5$. All orders agree with the values of the atlas.
- Three new atlases: the split groups **$\operatorname{SL}_n$**, **$\operatorname{Sp}_n$** and **$G_2$ to $E_8$** as motivic spaces, after Asok–Fasel, Morel–Sawant and Asok–Hoyois–Wendt. In the stable range the
  sheaves are algebraic K-theory, one degree further an extension; of $F_4$ to $E_8$ only $\pi_0$ and $\pi_1$ are known to us. Maps lead to the compact groups and to the motivic spheres. In Lean the spaces of
  $\operatorname{SL}_n$, $\operatorname{Sp}_n$ and $G_2$ are defined, no value is proved (`SPEC.md` §13.54, `research/motivic-groups.md`).
- Five more atlases of groups. The split **$\operatorname{Spin}_n$** as a motivic space: Milnor and Milnor–Witt K-theory in degree 1, Hermitian K-theory in the stable range, after Asok–Hoyois–Wendt and Wendt
  (`SPEC.md` §13.56). And the compact groups **$\operatorname{SU}(n)$, $\operatorname{Spin}(n)$, $\operatorname{Sp}(n)$ and $G_2$ to $E_8$ with the involution of the split form**, over $C_2$: weight 0 is the homotopy of
  a maximal compact subgroup of the real points, the stable range of $\operatorname{SU}(n)$ is K-theory with Reality. We found no source that states these $C_2$-equivariant groups; the values in weight $b\geq1$ and the degrees 0 and 1 are our conclusions from
  general theorems and say so (§13.57). In Lean the split $\operatorname{Spin}_n$, and $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$ with their involution, are defined and their values stated.
- **[The real forms of the simple groups](https://spheres.konradvoelkel.com/real-forms/)**: the 17 forms of $G_2$ to $E_8$, each with its maximal compact subgroup and its homotopy groups to degree 23, the seven classical families
  and the forms of $\operatorname{SO}(8)$, after Yokota, Mimura–Toda and Adams–Taïbi. Two corrections to Mimura–Toda (1991) (`SPEC.md` §13.59).
- **Integral groups in degrees 26 to 29**, concluded here from the known primary parts: $\operatorname{SO}(n)$ for $n\geq7$ in degrees 26 to 28, except $\pi_{28}(\operatorname{SO}(11))$, and for $n\geq15$ in degree 29; $\operatorname{Sp}(2)$ and
  $\operatorname{SU}(4)$ in degree 28; $G_2$ in degrees 26 and 28.
- **Over ℝ** ([`/ext/motivic-r/`](https://spheres.konradvoelkel.com/ext/motivic-r/)): the differentials and hidden extensions that Belmont and Isaksen print, ten tables with 183 rows, for the ρ-Bockstein and the Adams spectral sequence (`SPEC.md` §13.58).
  One misprint in their Table 7 is under Corrections. A program of our own, a minimal resolution over the ℝ-motivic Steenrod algebra, finds every printed ρ-Bockstein differential and hidden extension by h₀ and h₁ again (`scripts/ext_motivic_r.py`).
- **$\pi_{27}(\operatorname{SU}(3))$ corrected** to $\mathbb{Z}/180\oplus\mathbb{Z}/6$: Furukawa's table (1978), which we had copied, lacks a $\mathbb{Z}/3$ that his own splitting gives. A test now compares the groups of $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$,
  $\operatorname{SU}(3)$ and $\operatorname{SU}(4)$ at odd primes with the splittings of Harris (1961, 1962). The $C_2$-equivariant Freudenthal range cites Hauschild (1977) first-hand; his Korollar (2.6) is under Corrections.
- A second look at our own unrefereed arguments (bounds for the stems, hidden extensions, rules H, F, E and K, the 3-primary bounds): no wrong value found. The notes in `research/` now say where a proof was worded wrongly, that the bounds beyond stem 90
  rest on the published $d_3$ below it, and which conditions the programs do not check. `scripts/small_complexes.py` left out some weights where the torsion by τ has order 3 or more; corrected.
- The rational motivic stable stems in weight $-1$ over a field now show $0$ instead of the name of a K-group that is $0$ (67 cells). The validator compares the values of families with proved zeros.
- **$\pi_{9,5}$ over ℂ is no longer open**: it is $(\mathbb{Z}/2)^3$, integrally. Gant and Williams (2026) prove that complex realization is an isomorphism on the integral stable stems for
  $s\geq1$, $-1\leq w\leq\frac12s+1$, and on the unstable groups in the range of the $\mathbb{P}^1$-Freudenthal theorem; both are rules now. The first unstable sheaf of the split
  $\operatorname{Spin}_n$ for odd $n\geq9$ is entered after Wendt, with its contractions. Three corrections: Minami 2024, Gant–Williams 2026, Wendt 2018.
- The pages of the spheres name the generators at the prime 2 in the stems **20 to 32** too, and in stem 33 to $S^9$, after Mimura and Toda (1963), Mimura (1965), Mimura, Mori and Oda (1975), from stem 25 on Oda (1979), and in stem 32 Miyauchi and Mukai (2017), with order, suspension and Hopf invariant (`SPEC.md` §13.53).
- **Generators at the prime 3** of the unstable groups in the stems 1 to 19, after Toda (1962, Chapter XIII): 131 elements, with their suspensions. The names of the unstable sources are matched with our stable generators to stem 28.
- **$\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$ beyond the stable range, for every $n$:** $\pi_{2n+4}$ to $\pi_{2n+6}$ of $\operatorname{SU}(n)$ and $\pi_{4n+3}$ to $\pi_{4n+8}$ of $\operatorname{Sp}(n)$, after Mimura's survey (1995), 19 rules
  (`SPEC.md` §13.34).
- [Techniques](https://spheres.konradvoelkel.com/techniques/): every one of the 33 pages has a worked example now.
- Twelve of Baer's ranges for orders of unstable 2-primary groups (stems 36 to 50) are narrowed by counting along exact sequences, nine of them to one order; our conclusion, given as a note.
- The map of all atlases is redrawn as an overview, with the atlases of groups in three boxes, split, compact and with an involution; `/maps/` has a second picture with a floor for each theory (`SPEC.md` §13.55).
- A sixth essay, **[Why quadratic forms appear in motivic homotopy theory](https://spheres.konradvoelkel.com/notes/why-quadratic-forms/)**: from the degree of a map to $\mathrm{GW}(k)$ and Milnor–Witt K-theory, and what is right and wrong in
  "motivic = classical + quadratic forms + Galois". Every essay now ends with a list of its sources. One correction: Röndigs–Spitzweck–Østvær (2019), Corollary 3.53.

## 2026-12-23 — v0.10.0: three stems beyond 90, generators, our own Ext tables

- Announced on [`/news/`](https://spheres.konradvoelkel.com/news/). 158 statements are proved in Lean (157 in `v0.9.0`).
- The **orders** of 584 unstable 2-primary groups in the stems 33 to 50, for the spheres up to $S^{35}$, after Baer (2026): 376 exactly, the others between two powers of 2. Twelve
  more groups there have order 2 and are entered as $\mathbb{Z}/2$. The groups themselves stay open; the order stands under "Known". For this an open value can state the order
  of its $p$-primary torsion (`bounds.order`, `SPEC.md` §2.3.2). Baer's preprint is recent and its proofs, by computer, were not checked here; its pages say so.
  The drawer of a cell gives the order on the integral base too.
- **[The large Ext table over ℂ](https://spheres.konradvoelkel.com/ext/large/)** goes to stem + filtration 240 (before: 231): 151,596 classes, complete over ℂ to stem 120 and classically to 159,
  with 78,184 products settled that were unknown before. The upper bounds for the 2-primary stable stems now cover 91 to 158, and 22 of the earlier ones are smaller, by 1 to 4 factors 2
  (`research/stem-bounds.md`). In the stems 91 to 127 the program contradicts none of the differentials of Lin, Wang and Xu.
- The tables at the odd primes go further: complete to stem 261 at $p=3$, 1,046 at 5, 8,262 at 11, 21,390 at 17, 27,492 at 19 and 42,418 at 23 (7 and 13 unchanged).
- The draft of a Tau Ceti roadmap for **Milnor–Witt K-theory of fields** is complete (`research/roadmaps/MilnorWittKTheory/`): six layers, from the presentation in every
  characteristic to a sheaf on the small Nisnevich site of a normal scheme, with a survey of what Tau Ceti already has. Not filed there.
- The Ext pages, the tools, the essays and other long pages have the list of their sections beside the text; on the Ext pages it also leads to the parts of the chart and to
  every tenth stem of the table (`SPEC.md` §13.31).
- The pages of the **spheres** $S^2$ to $S^{21}$ name the generators at the prime 2 in stems 1 to 19 after Toda, with order, suspension, stable image and Hopf invariant. The exact sequence of suspension, Hopf
  invariant and $\Delta$ checks them (`SPEC.md` §13.53).
- The pages of the **stable stems 0 to 29** name the generators, with order, Adams class and definition, and say how they multiply. The classes and orders at 2 are computed from our
  own tables (`scripts/low_stems.py`) and compared with Toda, Ravenel and Isaksen–Wang–Xu; the names and the hidden products are Toda's (`SPEC.md` §13.52). A new note explains
  what the image of J leaves in these stems, above all the $\mathbb{Z}/8$ in stems 18 and 20, and a second one the multiples of $\bar\kappa$ in stems 21 to 28.
  The drawer takes its generators from the same table.
- **Lean checks an output of our program `cmot`**: Ext over the ℂ-motivic Steenrod algebra for $t\le30$ and all $s$ (before: $t\le16$, from a Python program), by a check on packed numbers that is
  proved sound (`MotivicBitExt.lean`). The same output gives classical Ext for $t\le30$ (before: $t\le20$) and Ext modulo τ, the $E_2$ page of the cofibre of τ (`MotivicBitExtMore.lean`). These are theorems about Ext in this range, not about the program. What can and cannot be proved about `cmot`, `algnov` and `oddnov`: `research/verified-programs.md`.
- The Ext pages say which tables are a **computation by the atlas**, and which part is a **Lean-verified computation by the atlas**: over ℂ, classically and
  for the cofibre of τ for stem + filtration ≤ 30, with a mark on each class there. [`/ext/#labels`](https://spheres.konradvoelkel.com/ext/#labels) says what the labels mean (`SPEC.md` §13.46).
  The pages of the stable stems say which of their classes Lean has checked, and that this does not prove the group.
- What no source we read states, and we conclude from the results cited, is marked **concluded here**: ∴ in the grids, a filter of its own, a badge on the pages,
  `conclusion` in the cells files, and the same words on corrections that rest on our argument alone (`SPEC.md` §13.43). The table of $\pi_{21}$ and $\pi_{22}$ of
  $\operatorname{SO}(n)$ after Hirato, Kachi and Mukai has the mark now: the odd components are our argument.
- The votes (✓ confirm, ⚑ doubt) have ended. Beside "Add information", every result, map rule and cell now has **Report a mistake**: a few words are enough,
  a source is optional (`SPEC.md` §14.3). What the votes had stored is deleted, on the server and in the browser.
- The texts and pictures of the site are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), like the data; the code stays under the Apache License 2.0.
- [Techniques](https://spheres.konradvoelkel.com/techniques/) stands under Notes in the menu, at its old address. Ten more pages, among them
  [Conventions](https://spheres.konradvoelkel.com/conventions/) and [Open problems](https://spheres.konradvoelkel.com/open/), list their sections beside the text (`SPEC.md` §13.31).
- Ten pages have a faint drawing beside their heading, one motif for each area of the site: the Adams chart on [`/ext/`](https://spheres.konradvoelkel.com/ext/), the sphere in 48
  triangles on [`/lean/`](https://spheres.konradvoelkel.com/lean/), every source as a book on a shelf on [`/refs/`](https://spheres.konradvoelkel.com/refs/), and so on. All are computed at
  the build; [Conventions](https://spheres.konradvoelkel.com/conventions/#the-drawings-beside-the-headings) says what each shows.
- Dissent is called [Corrections](https://spheres.konradvoelkel.com/corrections/). The list has one line per entry, and each entry has a page with its argument; the old addresses are
  forwarded (`SPEC.md` §13.14, §13.50).
- [`/refs/`](https://spheres.konradvoelkel.com/refs/) has one line per work, and each of the 274 works a page of its own with what it contains, what was read and what cites it. The groups not
  determined moved from `/open/` to [`/open/groups/`](https://spheres.konradvoelkel.com/open/groups/), the running times of our programs to
  [`/tools/speed/`](https://spheres.konradvoelkel.com/tools/speed/); old addresses arrive (`SPEC.md` §13.50).
- Every note and every map between two atlases has a page of its own, for example [stem 1](https://spheres.konradvoelkel.com/notes/stem_1_spin/) and
  [suspension](https://spheres.konradvoelkel.com/maps/stab_classical/). [`/notes/`](https://spheres.konradvoelkel.com/notes/) and
  [`/maps/`](https://spheres.konradvoelkel.com/maps/) keep a line for each; old addresses still arrive (`SPEC.md` §13.50).
- [`/lean/`](https://spheres.konradvoelkel.com/lean/) is an eighth as long: what a proof covers, what is proved, what to prove next. The statements by atlas, the definitions and the
  formalizations elsewhere have pages of their own; old addresses are forwarded (`SPEC.md` §13.50).
- [`/about/`](https://spheres.konradvoelkel.com/about/) says in its second paragraph who does what: Konrad Völkel decides what goes in, Claude does most of the work, nobody checks every entry.
- $\pi_5(S^2)\cong\mathbb{Z}/2$ is proved in Lean.
- The atlas is by Konrad Völkel and the Atlas of Spheres Contributors: in `CITATION.cff`, in the attribution of `LICENSE-DATA.md` and in every citation the site
  offers. The footer links to the source code and to the files of the build instead of the last change, and `README.md` starts with where to go.
- [`/about/`](https://spheres.konradvoelkel.com/about/) no longer says that seven citation checks were made by a person: they are those of the exact sequences, and Claude made them like all others.
- The cells files have a new field `whole_group` for every shown value: false where the value is only a localization of the group, has an unknown part or needs more
  hypotheses. The Python example on [`/data/`](https://spheres.konradvoelkel.com/data/) tests it; before, it could print a group known only rationally as 0.
- [`/conventions/`](https://spheres.konradvoelkel.com/conventions/#other-indexings-of-motivic-and-equivariant-groups) translates the indexings of other papers into the atlas's.
- [`/tools/others/`](https://spheres.konradvoelkel.com/tools/others/) orders the programs of others by task, in place of one table of 22 rows. Outdated statements on it and on `/tools/`
  are corrected: what the fork of `sseq` and `algnov` now contain, and the run to 231. `/data/tools.json` and `/data/tools/others.json` list only the programs;
  the formalizations, which were in them too, are in `/atlas.json`.
- The page of a stable stem says why the group is what it is: "Why this group" lists the notes about the stem, for example eleven for
  [stem 3](https://spheres.konradvoelkel.com/classical-stable/stem/3/#why), which until now only the drawer of the grid showed. Five essays with a page each tell the main
  subjects at length: [why 24](https://spheres.konradvoelkel.com/notes/why-24/), [the image of J](https://spheres.konradvoelkel.com/notes/image-of-j/) (with its "ruler" as a
  figure), [exotic spheres](https://spheres.konradvoelkel.com/notes/exotic-spheres/), [Hopf fibrations](https://spheres.konradvoelkel.com/notes/hopf-fibrations/) and
  [exponents](https://spheres.konradvoelkel.com/notes/exponents/).
- Corrected in the notes: over $\mathbb{Q}$ the group $\pi_{-1,-2}(\mathbb{1})$ is torsion (the note on motivic Serre finiteness said that no such group over a number field is);
  the first of Mahowald's elements $\eta_j$ can be taken in the image of J, only the later ones cannot; the complex e-invariant detects 12 in stem 3, not 24. Two notes that
  gave the fixed points of $\eta$ different signs now say that the sign is a choice of orientation. Three notes no longer call something open or missing that the atlas has.
- The counts say what is known: the home page called all 1,425 classical unstable cells without a whole value "known in part", open groups included. Groups known
  in part, known only rationally and open are now counted apart, with the same numbers on the home page and above the grid. Zoomed out, a group known at one prime only
  no longer looks like a whole one, and a key names the marks.
- $\pi_{50}(S^{26})\cong(\mathbb{Z}/2)^2$ is given as the whole group, from the stable stem 24, no longer only its 2-primary part. A value known only after localization
  kept the whole group out of the cell; the same repair gives whole groups in some fifty motivic cells over $\mathbb{C}$ and $\mathbb{R}$, for example
  $\mathbb{Z}/480\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$ in $\pi_{7,4}$ over $\mathbb{R}$.
- The grid's buttons stand under it and cover no cell, the sphere picker lies above the grid's column numbers, and an address of a cell that does not exist says so.
- The atlas speaks of itself as "we", like a research paper (`SPEC.md` §13.48).
- [Techniques](https://spheres.konradvoelkel.com/techniques/): 20 of the 33 pages have a worked example with its sources. New pages: the Freudenthal suspension theorem, Serre's
  method, Toda brackets, the cofibre of $\tau$; the page on Hopf fibrations covers the classical ones. The tables from Toda to stem 33 name their method, so highlighting the EHP
  sequence or Toda brackets marks the values they gave; before, it marked only open cells. An open cell is no longer highlighted, "Highlight in the atlas" always opens a view with
  highlighted cells, and a technique's page lists the map rules and exact sequences that rest on it.
- [`/dissent/`](https://spheres.konradvoelkel.com/dissent/) is a table of corrections by paper: place, printed, should be, how we know, with the argument behind each line
  (69 of 79 entries; the others are gaps in proofs, disagreements and questions). "Resolved" is replaced by who settles it: the authors, another source, the paper itself, or our argument alone (9
  entries). Gaps in proofs and values corrected by later work are no longer called errors. The page starts with the atlas's own corrections since 7 December, and every entry has a link by which an author can object.
- The entry on $\pi^{C_2}_{15,8}$ is open again and named after what it disputes, a group in Mahowald's table of 1967: only the atlas's own argument speaks against it. Two entries that contradicted the page
  or themselves are corrected (stem 40 in Mahowald–Tangora 1967, $\pi_{23}(E_7)$ in Kachi 1968).
- [References](https://spheres.konradvoelkel.com/refs/): each work now says separately what it contains, how its notation translates to the atlas's, and what was read here (in the data
  the fields `contains`, `notation` and `read` take the place of `note`). 108 DOIs added, 29 preprints given with their published version, and all works
  [as one BibTeX file](https://spheres.konradvoelkel.com/data/spheres.bib). Corrected: the site said that 906 papers had been read in full; most were read in part, and all of them, on this first
  reading, only for their statements and not their proofs.
- `/maps/` says what each map does: a table of the first classes over $\mathbb{R}$ under complex and real realization, and a worked example for each of the
  30 maps, whose groups the build compares with the atlas. The maps are one list, by kind, with their rules inside (it was two lists).
- In a cell's drawer and on the pages of the entries, a map to another atlas shows its strongest proved statement with the work that proves it; weaker
  statements and further sources wait behind a fold. A copied value says in words which group it was copied from, along which map and by which theorem.
- [`/open/`](https://spheres.konradvoelkel.com/open/) begins with a table of the twelve problems that are open or partly settled: who asked, the last step, what is left.
  The ten settled problems moved to [`/open/solved/`](https://spheres.konradvoelkel.com/open/solved/). New among the open ones: is there a $\theta_6$ of order 2, and a
  $\theta_5$ with $\theta_5^2=0$? The two questions stood at the end of the Kervaire problem, which is marked proved.
- Corrected: real realization of $\mathbb{A}^3\smallsetminus0$ is onto $\pi_3(S^2)$ only in the weights 0 to 5, not in every weight; beyond, the image is
  $2^{j-5}\mathbb{Z}$. The atlas had both the claim of Asok and Fasel (2015) and its correction by Asok, Fasel and Williams (2020). Also corrected: two sentences of
  `/ext/explainer/` (what the number of surviving classes says, which weights exclude a differential), its bound for stem 126 (now $2^{10}$ from the dataset of Lin, Wang
  and Xu, not $2^{43}$), the orders of the stems from 93 on in the tables of `/ext/classical/` and `/ext/large/`, the count of motivic proofs on `/lean/`, and two points
  of the privacy page (addresses are now cleared from memory also when no request follows; what a moderator may send to Claude).
- [`/ext/odd/`](https://spheres.konradvoelkel.com/ext/odd/): the odd primes. Tables and charts of the $E_2$ page of the Adams–Novikov spectral sequence at the primes 3, 5, 7, 11, 13, 17, 19 and 23, with the
  products by $p$, $\alpha_1$ and $\beta_1$, computed with a new program of the atlas ([`oddnov`](https://github.com/konradvoelkel/oddnov)), which has
  [a section on the Tools page](https://spheres.konradvoelkel.com/tools/#odd-primes). Every page says how far the groups were known before.
- Ext in Lean further: the classical table is proved for $t=$ stem + filtration $\le20$ (was 18), with the first group of dimension 2 at $(s,t)=(5,20)$, and Ext over
  $\mathbb{C}$ for $t\le16$ (was 8), with six classes killed by $\tau$. The torsion is now read off the certificate by one general theorem
  (`lean/AtlasOfSpheres/Theory/Steenrod/MotivicExtPairs.lean`) instead of place by place.
- [`/ext/mod-tau/`](https://spheres.konradvoelkel.com/ext/mod-tau/): the first chart of the atlas with differentials, the Adams spectral sequence of the cofibre of $\tau$ over
  $\mathbb{C}$ at 2 to stem 95, computed with [`algnov`](https://github.com/konradvoelkel/algnov). Every class says what becomes of it and which class over $\mathbb{C}$ it comes from.
  Three more pages do the same for the cofibres of 2, $\eta$ and $\nu$ modulo $\tau$, for which we know of no published table.
- Faster checks (`research/fast-ci.md`): `check.sh` runs its checks side by side (about 2 minutes instead of 3½ without Lean); CI runs in parallel jobs, builds the
  Lean library only when something it reads has changed (`scripts/lean_key.py`) and then from the last build of `main`, and checks everything from scratch every
  night. The atlas is read with libyaml (new dependency PyYAML), 0.5 s instead of 7.3.
- Stem 109: the 2-primary part is $(\mathbb{Z}/2)^4\oplus\mathbb{Z}/4$, and in stem 108 it has at most $2^4$ elements. The one differential that Lin, Wang and Xu leave open there is
  settled by the table of Isaksen, Wang and Xu for the cofibre of $\tau$. The atlas's conclusion, without a second reader.
- Stems 92 and 97: $\pi_{92}^s\cong(\mathbb{Z}/2)^3\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/3)^2$ and $\pi_{97}^s\cong(\mathbb{Z}/2)^7$, and the 2-primary part $(\mathbb{Z}/2)^8\oplus(\mathbb{Z}/4)^2$ of stem 110; stem 93
  has order 80640, its group is open. For the order of the 2-primary part in the other stems up to 127 there is now
  [a range](https://spheres.konradvoelkel.com/ext/large/#ranges), for example $2^6$ to $2^7$ in stem 94, where the atlas had $2^{17}$ as a bound. All of this is the atlas's conclusion from
  the dataset of Lin, Wang and Xu, without a second reader.
- Stem 91: $\pi_{91}^s\cong(\mathbb{Z}/2)^2\oplus\mathbb{Z}/8\oplus(\mathbb{Z}/3)^3\oplus\mathbb{Z}/47$
  ([entry](https://spheres.konradvoelkel.com/classical-stable/e/classical_stable_pi_91_lwx/)), the first whole group in the atlas beyond stem 90. No text read here states it:
  it is the atlas's conclusion from the dataset of Lin, Wang and Xu and Lemma 5.65 of Isaksen, Wang and Xu, without a second reader.
- [What is the first unknown stable stem?](https://spheres.konradvoelkel.com/first-unknown-stable-stem/): a page that answers this question. It is stem 84 by
  the published table of Isaksen, Wang and Xu and stem 85 with the dataset of Lin, Wang and Xu; from 94 on the atlas has mostly only bounds, from 160 on none.
- [`/ext/explainer/`](https://spheres.konradvoelkel.com/ext/explainer/), "In plain words": what a spectral sequence is, what the Adams spectral
  sequence, its motivic form and the cofibre of $\tau$ are, and why a page of them gives an upper bound and not a group, worked through for stem 126. Its
  last section says what the atlas's own unreviewed programs prove, what its Lean files prove, that nothing connects the two but the subject, and what a
  bridge would need. Linked from [`/ext/`](https://spheres.konradvoelkel.com/ext/), [`/tools/`](https://spheres.konradvoelkel.com/tools/),
  [`/lean/`](https://spheres.konradvoelkel.com/lean/) and the pages of the stems.
- [`/dissent/`](https://spheres.konradvoelkel.com/dissent/): a new open question, "Didn't understand": three rows of Isaksen, Wang and Xu's data for the cofibre of $\tau$ whose products
  the atlas's programs do not reproduce. For one of them only our own computation speaks against the tables, and the entry says that it may be wrong.
- Smaller bounds for 22 of the stems 120 to 150, for example $2^{43}$ instead of $2^{83}$ in stem 126 and $2^{56}$ instead of $2^{94}$ in stem 127: the table of
  [`algnov`](https://github.com/konradvoelkel/algnov) goes to stem 150 now. Most of its differentials beyond stem 120 have no published table to compare with;
  in the stems 122 to 127 up to filtration 25 nothing contradicts that of Lin, Wang and Xu. [`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/#bounds) says which bound rests on what.
- The bounds for the stems 94, 95, 110 and 111 are smaller by a factor 4 each: $2^{17}$, $2^{29}$, $2^{23}$, $2^{31}$. The first two use differentials that Isaksen, Wang and Xu
  published but the program had not read; the last two rest on two $d_3$ of the atlas's program `algnov` that nobody has confirmed.
  [`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/#bounds) says which bound rests on what, and that `algnov` finds all 2436 differentials of their machine table.
- [`/tools/`](https://spheres.konradvoelkel.com/tools/) has two pages, "Our tools" and ["Other tools"](https://spheres.konradvoelkel.com/tools/others/). New among ours:
  [`algnov`](https://github.com/konradvoelkel/algnov), for the algebraic Novikov spectral sequence at 2 with its differentials (the Adams spectral
  sequence of the cofibre of $\tau$ over $\mathbb{C}$), by Guozhen Wang's method with a different way to lift the resolution, and with a chart of its measured time and memory for the stems 50 to 150.
- The Lean statement of [$\theta_6$](https://spheres.konradvoelkel.com/classical-stable/e/classical_stable_pi_126_theta6/) says what the entry says: some
  element of $\pi^s_{126}$ does not have mod 2 Adams filtration $\geq3$, which is the survival of $h_6^2$. Before, it said only
  $\pi^s_{126}\neq0$, which already follows from a class of order 3. The Adams filtration is a new definition, by maps that are zero on homology. The
  statement has no proof, and why it means the survival of $h_6^2$ is argued in words
  (`lean/AtlasOfSpheres/Theory/Classical/AdamsFiltration.lean`). Other statements that say less than their item: `research/lean-weaker-statements.md`.
- The charts of the Adams $E_2$ page, [classical](https://spheres.konradvoelkel.com/ext/classical/) and [over $\mathbb{C}$](https://spheres.konradvoelkel.com/ext/motivic-c/), are drawn
  from the atlas's large table and go to stem 95 (before: stem + filtration 60), with the names of Isaksen, Wang and Xu matched to the classes by their
  products. [`/ext/`](https://spheres.konradvoelkel.com/ext/#hopf) says how $h_0,h_1,h_2,h_3$ belong to 2 and the Hopf maps $\eta,\nu,\sigma$.
- [`/tools/`](https://spheres.konradvoelkel.com/tools/#our-program) begins with the atlas's own program for Ext over $\mathbb{C}$, its fork of `sseq`: what it
  does, why it is fast (Nassau's signatures, a split by weight, products on a graphics card) and whose work it builds on. It has curves of the measured cost: time and memory on 16 threads up to stem 136 (stem + filtration 205), on 8 cores up to stem 132, and on fewer cores and without the GPU up to stem 100 at most. An extrapolation says how far the same computer would get in 12 hours, a day and a week, and where its memory ends. [`/ext/`](https://spheres.konradvoelkel.com/ext/#method) explains how Ext is computed in general.
- Sharper bounds for the 2-primary stable stems 91 to 152, a conclusion of the atlas from published differentials and its own table over
  $\mathbb{C}$: for example at most $2^{13}$ in stem 109, where $d_2$ alone leaves $2^{27}$. On the pages of the stems and at
  [`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/#bounds); the argument is in `research/stem-bounds.md`.
- [`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/): Ext over $\mathbb{C}$ at 2 up to stem + filtration 231, computed for the atlas with its fork of `sseq`, as a table to
  download, with every class's weight, $\tau$-torsion and products with the $h_i$. With the $d_2$ published by Beauvais-Feisthauer, Chua and Chatham it bounds
  the 2-primary part of every stable stem it has completely; the pages of the stems beyond 40 and the check E103 use these bounds.
- [`/tools/others/`](https://spheres.konradvoelkel.com/tools/others/): the entry of `sseq` has Nassau's algorithm over the $\mathbb{C}$-motivic Steenrod algebra modulo
  $\tau$, the open pull requests for the lift to $\mathbb{C}$, and timings made for the atlas. The atlas has a public fork,
  [konradvoelkel/sseq](https://github.com/konradvoelkel/sseq), with a program that resolves over the
  $\mathbb{C}$-motivic Steenrod algebra on a GPU.

## 2026-12-22 — v0.9.0: the Ext pages, new values, more careful labels

- Announced on [`/news/`](https://spheres.konradvoelkel.com/news/); what it contains is in the entries from here to `v0.8.0`. The statements proved in
  Lean are the 157 of `v0.8.0`.
- Headings write their indices ($\pi^{C_2}_{15,12}$, no longer "π^(C₂)₁₅,₁₂"), page titles use Unicode where it has the sign. The public notes no longer
  say at which resolution a page was read or on whose word an entry was made (112 texts; `docs/VERIFICATION.md` has the record).
- The fixed point map $\pi^{C_2}_{2w,w}\to\pi_w$: whether it splits for $w\geq31$, with $w=45$ as the best candidate for a failure, is an open problem of
  its own (`c2_fixed_points_split_diagonal`); the Dissent entry on the wrong citation (`dugger_isaksen_2017_split_citation`) is resolved.
- The last open Dissent entry, on when Asok–Bachmann–Hopkins's comparison map of quadrics is bijective (`abh_survey_bijectivity_claim`), is resolved:
  their method gives bijective for $n\geq m$ except $(n,m)=(4r-2,2r)$, with kernel $\mathbb{C}^\times$. The survey is marked as a preprint whose
  proofs were not checked here.
- CI: the Lean job may take 120 minutes and saves the TauCeti build right after building it; a push to `main` no longer stops the run
  before it.

## 2026-12-22 — The Ext pages

- [`/ext/`](https://spheres.konradvoelkel.com/ext/), "How the groups are computed": the $E_2$ page of the Adams spectral sequence at 2 up to
  stem + filtration 60, classical (360 classes) and over $\mathbb{C}$ (732), each with a chart, the classes stem by stem with their names, and
  the map $\tau=1$ between the two. The pages of the stems up to 54 say what the $E_2$ page allows. The tables are served under `/data/ext/`.
- The number of classes bounds the 2-primary part of a stem. The build checks every 2-primary value of the two stable atlases against
  it (E103), in the stems the tables have completely (40 and 30, tested against longer published tables). The seven cells over
  $\mathbb{C}$ without an integral value get a bound.

## 2026-12-22 — $\pi_1$ of $S^1\wedge\mathbb{G}_m^{\wedge i}$ and the degree-1 Hurewicz map

- Found by a catch-up of the leads for 2026-12-07 to 12-21 and read at the locators: two preprints of December 2026 prove
  that the degree-1 motivic Hurewicz map is an epimorphism over every perfect field (Wittich, arXiv 2612.22232; Du,
  arXiv 2612.24342). The Dissent entry `morel_remark_5_42_degree_one_hurewicz` is resolved, and the contractions of the
  fundamental sheaf of $S^1\wedge\mathbb{G}_m^{\wedge i}$ again carry the bound onto $\KMW_{i-b}$.
- Morel's question (Remark 5.42) answered outside characteristic 2 by Du (arXiv 2612.28733): for $i\geq3$ the sheaf is
  non-abelian, of class 2 for even and 3 for odd $i$, with abelianization $\KMW_i$ (families `pi1_s1_gm_even`,
  `pi1_s1_gm_odd`). Characteristic 2 stays open. $\pi_2(\mathrm{SL}_2)$ gets its exact kernel $\KMW_4/6h\KMW_4$ and a
  nonsplit extension (Du, Theorem C).
- The rest of Du's paper: $\pi_{2+m,m}(\mathrm{SL}_2)$ for every $m$ (Theorem C), and for $S^1\wedge\mathbb{G}_m^{\wedge i}$, $i\geq3$, the
  summands $\KM_{i+2-m}/3$, $\KM_{2i+2-m}/3$ of $\pi_{2+m,m}$ (Theorem 7.1) and the quotient of the contractions of $\pi_1$ in odd weight
  (Corollary 4.3) as bounds of open cells. Also $\pi_{25}(G_2)=\mathbb{Z}/224\oplus\mathbb{Z}/2$: its $5$-component is $0$ (Toda 1962).
- Pages that cite Du's paper say under the answer that it is a recent preprint whose proofs were not checked here (SPEC §13.42).

## 2026-12-22 — Published sources instead of personal communications

- Where a paper states what the atlas had by e-mail from Jean Fasel, the paper is cited and the e-mail no longer: the
  range of Asok–Fasel's Corollary 6 and the isomorphism clause of Asok–Bachmann–Hopkins' Theorem 7.2.1 (both from p. 69 of
  the latter), their Theorem 7.2.2(3) at $d=3$ (Asok–Fasel–Williams), the degree-1 Hurewicz map (Wittich, Du), and
  Bachmann's Example 1.2. Two claims still rest on e-mails, because no publication read here states them: Theorem 7.2.2(3)
  at $d=2$, and the splitting of $\pi_3((\mathbb{P}^1)^{\wedge2})$ (Fasel, Asok).

## 2026-12-22 — Pages no longer claim more than the data says

- Four false or misleading statements found by the SEO audit, corrected (SPEC §13.43). Sixteen items whose value no source states
  carry `conclusion: atlas` and the badge "the atlas's conclusion" instead of "proved in the literature". The counts of
  groups "with a value" are those with a whole integral value (`/classical-unstable/`: 1,200, not 2,625), with the ones known in
  part beside them. Open groups with a proved bound are described as "Partly known", not "Open". Tables are no longer all described
  as laid out as in their source.

## 2026-12-22 — The open problems checked against the literature of 2023–2026

- Every problem and open item of `/open/` checked (`research/open-problems-review-2026-12-22.md`): no status changes.
  Morel's finite generation conjecture now says that the $p$-completed stems of fields of characteristic $p$ are known
  (Bachmann–Hopkins 2026); Minami's New Doomsday Conjecture gets the 2026 results on the Adams 4-line (Li–Li,
  Benson–Li), where two of seven families remain.
- `/open/` lists the conjectures apart from the groups that are not determined, and marks a proved bound on an open group
  *bound known*: under one heading with the badge "open / unknown", the entry "The 126-stem contains a Kervaire invariant
  class" had read, to a language model, as if the Kervaire problem in dimension 126 were open. The problems section
  counts its problems by status, and `llms.txt` names `/data/open.json`.

## 2026-12-21 — The daily leads run on the server

- Stage A of the leads pipeline (`research/leads-pipeline.md`) is live: every day at 05:20 UTC `scripts/find_leads.py`
  asks arXiv, OpenAlex and GitHub (mathlib, TauCeti) for what is new near the atlas, without any AI and without a secret,
  and writes one file of scored leads (unit `spheres-leads`, server repo `895ace3`). The first run wrote 28 leads.
  The weekly pull requests drafted and reviewed by Claude (stages B and C) stay off until Konrad's accounts and keys
  exist; the cost ledger they need goes into its own database, away from the submitters' e-mail addresses (decided,
  built on a branch).

## 2026-12-21 — The bases `p_geq_5` and `p_geq_11`: Mimura–Toda's components of F₄, E₆, E₇, E₈ at the large primes

- A localization `{kind: inversion, at: [2, 3]}` (SPEC §13.41): the groups tensored with $\mathbb{Z}[1/6]$, all primes $\geq5$ at once.
  It is carried through the schema, the comparison with integral values, the validator (E034, new E047), the site (mark $[1/6]$) and Lean
  (the cell tensored with `Localization.Away (6 : ℤ)`). The base `p_geq_5` of the exceptional atlas uses it.
- New check W049: a value on a localized base (`two_primary`, `three_primary`, `p_geq_5`) is compared with the integral value of its cell,
  which is localized first. No check had compared them before, and the data pass it.
- Mimura–Toda's Tables 3 and 4 entered on it, $F_4$ to degree 33 and $E_6$ to degree 31 (`mimura_toda_1970_p_geq_5`). Every row of
  Tables 3–6 was recomputed from the factors of their Table 1 first. Two Dissent entries came out of that: Table 6 prints
  $\mathbb{Z}/19^2$ for $\pi_{74}(E_8)$, which is $\mathbb{Z}/19$, and Table 1 has three misprinted factors of $K_p(E_8)$.
- Tables 5 and 6 ($E_7$, $E_8$) begin at $p=11$, so they went on a second base, `p_geq_11` (2, 3, 5, 7 inverted; Konrad): $E_7$ to degree
  41 and $E_8$ to degree 81, without $\pi_{74}(E_8)$. The window of the exceptional atlas now runs to degree 81.

## 2026-12-21 — π₂₆ of SU(3), SU(4) and Sp(2)

- $E_6$ integrally in degrees 10 to 22 (entry `e6_integral_from_primary_parts`), from the primary parts at 2 (Kachi), 3
  (Kachi–Mimura) and $p\geq5$ (Mimura–Toda's Table 4, checked in this range). Mimura–Toda's Table 2 leaves out $\mathbb{Z}/7$
  in $\pi_{25}(G_2)$, which the splitting at 7 and two exact sequences force: a Dissent entry of kind `error`.
- `lit.py status` counts the papers flagged `needs_konrad` without those already merged: 2 of 40 are open.
- Furukawa 1978's groups in degree 26 contradicted the bundle sequences (erratum `furukawa_1978_degree_26`, open since
  2026-12-17). His proofs settle it: his table of odd components leaves out $\mathbb{Z}/13$ in $\pi_{26}(S^3)$, and his printed
  $\pi_{26}(\operatorname{SU}(3))$ disagrees with his own splitting at odd primes. The three groups are entered with a note, the
  erratum is resolved (kind `error`), and check E096 passes on them.

## 2026-12-21 — The Claude draft fits again

- The first real submission's draft (#1, 2026-12-17) failed: the prompt carried the whole dataset, 1 120 591 tokens against a
  context of 1 000 000. The draft now sends an excerpt chosen for the submission (SPEC §14.2, `service/draft_context.py`): its
  item, the items naming the same source or that item, their references, the atlas's other items and every other id, within
  150 000 estimated tokens; a test builds the prompt for every item and fails over the budget. The moderation page says in a
  sentence why a draft failed and what the draft saw; a request the API refuses outright no longer keeps $1.50 booked.
- A contribution may add or replace an efforts record, so a suggested formalization can be accepted on `/mod/` like a value.
- `/lean/`: "Where cubical Agda is ahead" comes back (Konrad) once the efforts record of a reader's suggestion is in: a project
  written by LLM agents states every πₙ₊ₛ(Sⁿ) with s ≤ 13 in safe cubical Agda; Lean has the stable stems through 2 (counted
  from the audit). The library's theorems that the paragraph named until 2026-12-18 are all proved in Lean.

## 2026-12-21 — An interim plan while Tau Ceti builds its foundations; the Zulip post; the footer links the commit

- Konrad posted the atlas in the Tau Ceti channel on Zulip, topic "Atlas of Spheres up/downstream", with a preliminary draft of roadmap C
  (`039fb7c`). Robin Carlier replied: the motivic work waits for Tau Ceti's higher-categorical roadmaps; he welcomes roadmap C's treatment
  of characteristic two and pointed to his KMilnorWitt (`research/tauceti-plan.md` §7.5).
- `research/interim-plan.md`, adopted: until those roadmaps land, the Lean work is statements (the 28 items without one, the hidden hard
  theorems), rebase readiness (a map of what Tau Ceti will supply, seams in our frames) and a small, gated roadmap C; proof work on frames
  Tau Ceti will replace pauses, and the five Lean lanes are archived. Outside Lean, W2 leads. Milestone I1 is six sessions; between I1 and
  I2 the docstrings move to Verso, as mathlib's did on 2026-12-18. Four items are postponed indefinitely (`TODO.md`, last section).
- The footer's commit links to that commit on GitHub (to the repository for a build with local changes).
- Copied formulas paste as their TeX source (`$\mathbb{Z}/24$`), from tables, the drawer and every page, and copied
  rows leave the vote buttons behind. The plain-HTML formulas carry their source in `data-tex` (the largest page grows
  from 1.48 to 1.58 MB). The drawer leads from its value down to the cell's notes and says who wrote them;
  `/refs/` puts the call for the sources not yet seen above the list; the Conventions page explains the addresses of
  cells. Dissent: Ravenel 1984, Theorem 8.10 leaves its exponent undefined (a misprint for $k+1$, after Bousfield).
- The site for search engines and other programs: every description fits in 160 characters (a build check); `/lean/` names its
  proofs by group ($\pi_3(S^2)$, not `n2_i3`); the drawer's heading is no longer empty; `/news/` calls v1.0.0 the first stable
  release, not the first; `/favicon.ico` and a theme colour; `/refs/` no longer shifts on load; the hidden marks of single
  sub- and superscripts read in place in the extracted text. Three CodeQL alerts are closed in the code (HTML stripping in the
  build check, an attribute escaped in the frame).
- Four readings in the library: Kachi's Proposition 4.4 settles $\pi_{23}(E_7)$ ($\mathbb{Z}_2\oplus(\mathbb{Z}/2)^2$ at 2; the table of
  his §1 misprints it), Mazza–Voevodsky–Weibel make the rational stems of weight $-1$ over a field zero for $s\geq0$ (a new rule,
  223 cells), Mimura–Toda 1970 confirms the components at $p\geq5$ of $G_2$ and $F_4$, and Mimura's $p$-components are read for the
  Lean statement of $G_2\subset\operatorname{Spin}(7)$. The archived Lean lanes' hand-overs are in `research/lane-handovers.md`; the
  work for cloud sessions is in `research/cloud-work-packages.md`.
- The literature campaign has no paper left for a verifier: Asok–Bachmann–Hopkins' Theorem 7.2.2 gives the first stem of $S^{2+d,d}$ in
  characteristic $0$ as an extension of a known sheaf by an unknown one (`abh_s2_first_stem_char0`, $d\geq4$, 24 cells); Oguchi 1964's
  relations among Toda's generators wait for the unstable elements (W9).
- The atlas's Ext tables ($t\leq60$, classical and over ℂ) are compared class by class with three published computations (Isaksen–Wang–Xu,
  Lin, Beauvais-Feisthauer–Chatham–Chua; all CC BY 4.0, cut copies in `data/ext/`): all agree, including the ranks of $h_0$, $h_1$, $h_2$.
- Read against Google's Modern Web Guidance: text follows the browser's font size; copy buttons keep their names and say
  "Copied" beside them; breadcrumbs are a labelled list; the browser bar follows a chosen dark or light mode; the grid map's
  name no longer carries its instructions; the contribute form ties its hints to their fields; "Open all" says one thing and
  follows rows opened by hand; votes work where the browser keeps no site data. The larger findings are in `TODO.md`.

## 2026-12-21 — TauCeti: the way in decided (§7.3); roadmap C drafted; more modules; a five-minute check

- After reading the Tau Ceti channel on Zulip, Konrad adopted `research/tauceti-plan.md` §7.3. Roadmaps are the route in, and Tau Ceti's
  worker writes the code; there are no `Roadmap: none` pull requests. Roadmap C (Milnor–Witt K-theory) comes first. We contribute to the
  motivic roadmaps in review (TauCetiRoadmap#7211, #6633), to the equivariant one in preparation and to the model-category series, instead
  of writing our own. The atlas keeps its frames and builds no general foundations beyond what its statements need. §7.4 surveys who works
  on what; `scripts/tauceti_survey.py` repeats the survey.
- `research/roadmaps/MilnorWittKTheory/`: the draft of roadmap C (four layers, Layer 1 in full, `Suggested.lean` compiling against Tau Ceti
  `main`). `research/tauceti-prs/`: the pilots T2 and T3, prepared and parked; T1 dropped, since on Lean 4.38 it is `rfl`.
- `Foundations/FibreHomology` and the 18 files above it are Lean modules, and no file uses `import all` any more. A changed proof in
  `FibreHomology` rebuilds in 59 seconds instead of 9 minutes 19.
- The `lean_debt` export shares the audit's walk of the axioms (`lean/AtlasOfSpheres/AxiomWalk.lean`): 35 seconds instead of 441, with
  byte-identical output. `check.sh` runs pytest after the Lean build, because the exporter test needs the library just built. The full
  check with the Lean build now takes about five minutes.

## 2026-12-21 — Lean: TauCeti `main-2026-12-20`, Lean v4.38.0-rc1; the TauCeti plan agreed

- The pin moved from TauCeti `main-2026-12-17` to `main-2026-12-20` (mathlib `59eeb89`, Lean `v4.38.0-rc1`); 21 files changed, no
  statement of the atlas changed, all 157 proofs stand. `Nat.iterate` now unfolds on the other side, so the `𝔾ₘ`-loops and the loops of
  `EqSpace` go through two iterates of their own (`gmLoopsIter`, `EqSpace.loopsIter`), each proved equal to the iterate. None of the files
  that TauCeti seemed to duplicate states the same thing as ours, so none was dropped (`research/lean-upstream.md`). Under Lean 4.38 one
  `#print axioms` per statement made the axiom audit take about 45 minutes; `lean/AxiomAudit.lean` now walks all statements with
  one cache, in 34 seconds, with the same result (SPEC §5.3).
- Konrad agrees with `research/tauceti-plan.md`: the preparation of our files, pull requests against TauCeti's existing roadmap targets, and
  new roadmaps, Milnor–Witt K-theory first. The rest of the library becomes modules, from the bottom up (decision 2 of the superstructure).
  Nothing goes outside the repository without his word, each time.

## 2026-12-21 — Widening to elements, spectra and Ext decided; the format of elements

- Konrad agreed to `research/elements-spectra-ext-plan.md` (K1–K8) and with it to the Ext plan except D5. SPEC §13.38 (the steps of a
  computation), §13.39 (element tables and relations), §13.40 (spectra under a heading of their own; the K(1)-local sphere as rows).
- Element tables name the elements of a cell with order, Adams filtration and detecting Ext class; relations are products, Toda brackets
  and hidden extensions. New checks E098–E102 (`scripts/atlas/checks_elements.py`). No data yet.
- `research/spectra-reading.md`: what was read for ko, ku, tmf, the K(1)-local sphere, kgl and kq; tmf is in Bruner–Rognes as tables; the
  very effective covers of KQ come in three kinds up to periodicity.

## 2026-12-21 — Ext over A(1) and A(2), classical and over ℂ, as generated data

- `scripts/ext_motivic.py` resolves over the sub-Hopf algebras $A(1)$ and $A(2)$ too: the dual is the quotient by the monomials outside a box
  of exponents, over ℂ with the same weights. `data/ext/classical-A1-2.json` (166 classes) and `data/ext/motivic-c-A1-2.json` (202, 36 killed
  by τ) for $t\le 40$; `data/ext/classical-A2-2.json` (1,864) and `data/ext/motivic-c-A2-2.json` (5,100, 3,236 killed by a power of τ) for
  $t\le 100$; 7 s together. Not yet on the site; `research/elements-spectra-ext-plan.md` W4.
- `tests/test_ext_subalgebras.py` compares with the literature: Ext over $A(1)$ class by class with Bruner–Rognes Proposition 2.29 and over ℂ
  with Isaksen–Shkembi Theorem 6.6 (arXiv 1002.2368); the classical $A(2)$ with Bruner–Rognes Table 1.4 (the resolution for $s\le6$,
  $t\le22$) and Table 1.3 (the 13 indecomposables with their generator numbers); over ℂ with Isaksen's Table 7 (15 generators, arXiv 0903.5217)
  and the relations of his Theorem 4.16 that need only $h_0,h_1,h_2$, the exotic products of $\Delta c$ and $\Delta u$ included. All agree.
  Also checked: the box over ℂ is the subalgebra generated by $Sq^1,Sq^2$ (and $Sq^4$), and the relations among $h_0,h_1,h_2$ over $A$ hold
  over $A(n)$.

## 2026-12-20 — Lean: the first modules (S0, the module spike)

- 35 files are Lean modules: 27 in `Theory/Equivariant/` and 8 that they import (`TauCeti.lean` among them). A changed proof in
  `Equivariant.lean` now rebuilds 13 files instead of 36. The generated tables still rebuild; they gain only once everything they import is
  a module. Proofs that saw through a definition of TauCeti now use its lemmas (17 files); no statement changed. Lane U's recommendation on
  converting the rest (yes, from the bottom up) and on separate statement files (no) waits for Konrad (`research/lean-track-plan.md`, R4).

## 2026-12-20 — Lean: the stable frame written once (S3 part one)

- `SH(S)` and `SH(C₂)` are now two instances of one stable frame (`ForMathlib/CategoryTheory/SequentialSpectrumFrame.lean`,
  `SequentialSpectrumCompletion.lean`, `Theory/Presheaf/SPshStableFrame.lean`): the sphere in the stable category, the cylinder, homotopic
  maps equal in `SH`, the completion and the completed sphere are defined and proved once, in library namespaces. The old motivic and `C₂`
  names stay as deprecated aliases; no statement of the atlas changed. Lines: −30 in the instances, +399 in the general files (half
  docstrings); about 250 fewer once the aliases go. Part two (maps of homotopy data, `η` on them) waits.

## 2026-12-20 — Lean: the folders by subject (S1 of the superstructure plan)

- Konrad's decisions on `research/lean-superstructure.md`: the folders first, alone; the `module` spike S0 beside them; namespaces by
  option (3), library namespaces for general declarations as they become general; the common stable frame (S3) before C2C and before
  stability. Recorded in `research/lean-track-plan.md`, R4.
- 43 Lean files moved to another folder, no declaration changed its name or statement. New folder `Theory/Simplicial/` (pointed simplicial
  sets, loops, mapping objects, Bousfield–Kan), imported by the others and importing none of them; `Theory/Stable/` split into
  `Stable/Motivic/` and `Stable/C2/`. The folders of `Theory/` now import each other without a cycle (before: `Morel/` and `MilnorWitt/`,
  `Presheaf/` and `Motivic/`, `Equivariant/` and `Realization/`, `Classical/` with three others). Five files split, no declaration
  renamed: the general part of Freudenthal's proof (`Foundations/ConnectedMapHomology.lean`), `flipFirst` (`Foundations/FlipFirst.lean`),
  the quaternion and octonion matrices (`Foundations/DivisionAlgebraMatrices.lean`), the exchange of loops (its general half in
  `Simplicial/`, its half on the frame in `Presheaf/SPshLoopsExchange.lean`), the orders of coordinates of `StableEval`
  (`Equivariant/RepSphereOrder.lean`).

## 2026-12-20 — v0.8.0: 157 proofs in Lean, the Lean code in five lanes, a quality round

- The release of what stands below down to `v0.7.0`; the entry for readers is on `/news/`. It is the state after waves 1–3 of
  `research/lean-track-plan.md` and its quality round, before the superstructure of `research/lean-superstructure.md` is built.

## 2026-12-20 — Lean: a quality round in five lanes, and a plan for the superstructure

No new proof: 157 as before, 3,455 statements. No statement changed.

- **Documentation.** 94% of the 8,058 hand-written declarations have a docstring (73% before); every area but K-theory and Motivic is at
  or near all of them. Module docstrings name main results, generality and references.
- **Proofs that read as their reason.** Among others: the Jacobi identity of $\mathfrak{e}_8$ by its six components, each with its
  reason; the smash product of the $C_2$ representation spheres read off from the coordinate-free one; the lifting lemma of covers as
  "subdivide, then fill the prisms"; "a map is $n$-connected exactly when its endpoint fibration is" as one lemma instead of two copies.
  48 declarations are longer than about 55 lines (60 before).
- **Hygiene.** Most `set_option backward.isDefEq.respectTransparency.types false` had one cause, sites built from `@Smooth` and `@Flat`
  with unfolded types; with the folded `smoothMorphisms` and `flatMorphisms` 5 are left of 27.
- **The superstructure** (`research/lean-superstructure.md`, plans only): folders by subject, the
  bottleneck of the interface files, one general form for each construction that exists several times (stabilizations, the stable frame of
  $SH(S)$ and $SH(C_2)$, cylinders, block embeddings, fibre sequences), and stability (Freudenthal for $n$-connected Kan complexes) as the
  one foundation that the completions, K2's realization rules and G2 wait on.

## 2026-12-20 — Lean: the third round of wave 3: the two-row sequence in homology, homotopies in SH(C₂)

No new proof: 157 as before, 3,455 statements.

- **The exact sequence of a fibration with two rows (C3.2b).** For a fibration over a CW complex whose fibre has homology in two
  rows $d$ apart, $H_{m+1}(K; H_0F) \to H_{m-d}(K; H_dF) \to H_m(E) \to H_m(K; H_0F) \to H_{m-d-1}(K; H_dF)$ is exact for $m \ge d+1$,
  with homology in local coefficients.
- **$Q_q$ as a space (M3).** $Q_q$ is a fibrant local discrete motivic space, and the homotopy presheaves behind its groups are trivial.
- **The Betti realization preserves products (R3).** $\mathrm{Re}(X \times Y) \cong \mathrm{Re}\,X \times \mathrm{Re}\,Y$ and
  $\mathrm{Re}(*) \cong *$.
- **Homotopies in $SH(C_2)$ (C2C.1).** Homotopic maps of $C_2$-spectra are equal in $SH(C_2)$; the cylinder is now shared with the
  motivic side. A completion in $SH(C_2)$ needs stability (fibre sequences are cofibre sequences), which needs Freudenthal or
  Blakers–Massey for simplicial sets.
- **Representation spheres (E3b).** Their smash product for any group, with the $C_2$ case as an instance.

## 2026-12-20 — Lean: the second round of wave 3: the Serre spectral sequence, 𝔾ₘ^{∧q} as a quadric, homotopies in SH

No new proof: 157 as before, 3,455 statements.

- **The Serre spectral sequence (C3.2a).** Over a CW complex it converges strongly in every degree, and in the coordinates of the Gysin
  sequence it gives its exact sequence (`serreGysin_exact`); left is to name the abutment $H_m(E)$ and $E^2$ as twisted homology.
- **$\mathbb{G}_m^{\wedge q}$ and $Q_q$ (M3).** The comparison map is a Nisnevich-local isomorphism, and $Q_q$ is $\mathbb{A}^1$-invariant
  in every characteristic.
- **The Betti realization (R2).** The realization of motivic spaces over $\mathbb{R}$ and its right adjoint, with the realization of
  representables.
- **Homotopies in $SH(S)$ (K5.2).** Homotopic maps of motivic spectra are equal in $SH(S)$, through a cylinder that works for any
  homotopy data. K5 stops here: the existence of a completion of the sphere stays open.
- **Representation spheres (E3a).** $S^\rho$ for an orthogonal representation of any group, with its fixed points and underlying sphere;
  the $C_2$ spheres are the sign representation's.

## 2026-12-20 — Lean: the first round of wave 3: a spectral sequence with two rows apart, the start of the Betti realization

No new proof: 157 as before, 3,455 statements.

- **Two rows $d$ apart (C3.1).** A converging spectral sequence whose $E_2$ page has only two rows, $d$ apart, gives the long exact
  sequence; it generalises TauCeti's case of adjacent rows and is the shape the Serre and Gysin sequences will use.
- **The Betti realization $SH(\mathbb{R}) \to SH(C_2)$ (decision 38 (a), R1).** Its first step, on points and fixed points.
- **$\mathbb{G}_m^{\wedge q} \to Q_q$ (M3).** The comparison map of the smash powers of $\mathbb{G}_m$ into the quadrics' model, bijective
  on sections.
- **A completion of the sphere in $SH(k)$ (K5.1).** A lemma on maps into a localization; the existence stays open.
- **Debt.** Foundations owes nothing on the proof paths either; `research/lean-upstream.md` covers waves 2 and 3.

## 2026-12-20 — Lean: wave 2 finished: π₅(S³) ≠ 0, the second stem; the stabilization and the realization out of sheaves of sets

157 proved (142), 3,455 statements, 28 items without a statement, 5 open values counted apart.

- **$\pi_5(S^3) \neq 0$, and the second stem (C2).** For the loops on $K(\mathbb{Z},3)$ with $\mathbb{F}_2$ coefficients, $H_3$ vanishes and
  $H_6$ is spanned by products, so $H_6$ of the 3-connected cover of $S^3$ vanishes and $\pi_5(S^3) \neq 0$. That closes the second
  stem ($\pi_{n+2}(S^n)$ for $3 \le n \le 11$, $\pi^s_2$) and $\pi_5$ of $SO(3)$, $SO(4)$, $SO(5)$ and $Sp(2)$: 15 cells.
- **Sheaves of sets (M4).** The simplicial suspension in degree 0 ($\pi_0(\Omega K) \cong \pi_1(K)$, the exchange of the loops with the
  $\mathbb{G}_m$-fibre), the stabilization and the complex realization out of the motivic homotopy sheaves of sets; with them the
  Freudenthal rule of Asok–Bachmann–Hopkins and the realization rule of the quadrics are stated on their whole ranges, and no data
  is cut (decision 25 is moot).
- **$SH(C_2)$ (K4, K2).** The map $X \to \Omega\Omega^\sigma Y$ of a map $S^\rho \wedge X \to Y$, pointed homotopies, the homotopy data of
  $C_2$-spectra, $SH(C_2)$ as the second instance of the stable frame, and the completion at $p$ there by its universal property.
  K2's ten realization rules after completion wait on decision 38.
- **Decisions 32 (a) and 35 (b).** "Completed at $p$" on an unstable sheaf is read as $\otimes\,\mathbb{Z}_p$ for finite $p$-group values;
  the rational vanishing of Asok–Fasel–Hopkins is three rules in the data, one per range. The rule on $\eta$ after completion over
  $\mathbb{C}$ is stated.
- **Debt (U2).** Classical, Groups, Motivic and Presheaf owe nothing on the proof paths, and `scripts/lean_debt.py check` keeps it so
  (`check.sh`, CI). $G_2 \to SO(7)$ is in Lean as the map `g2_in_spin7`; L5 ($Spin(9) \subset F_4$) is parked again.

## 2026-12-19 — Lean: the sixth packages of wave 3: Whitehead's stable J, a model of the cover of S³

No new proof: 142 as before. 3,452 statements, 31 items without a statement, 5 open values counted apart.

- **Whitehead's stable $J$ (G1).** $J$ commutes with suspension, with sign $+1$, so a stable $J : \pi_i(SO) \to \pi^s_i$ exists in Lean; the
  two rules of $J$ rest on Adams' theorem alone.
- **The second stem, piece 1 of (a3) (C).** A CW model of the 3-connected cover of $S^3$, homotopy equivalent to TauCeti's; $\pi_5(S^3) \neq 0$
  now follows from $H_6$ of the model with $\mathbb{F}_2$ coefficients, 500 to 900 lines away.
- **The groups wait on $\pi_5(S^3)$ (L).** $\pi_5$ of $SO(3)$, $SO(4)$, $SO(5)$ and $Sp(2)$ follow from $\pi_5(S^3) \neq 0$; every other open
  cell of the groups needs $\pi_6(S^3)$ or more, or Bott periodicity.
- **Loops along the sign representation (K4).** Mapping spaces, homotopy fibres and loops for any frame of presheaves; $\Omega^\sigma$ on
  $C_2$-spaces, fibrant for fibrant spaces.
- **$\mathbb{G}_m^{\wedge q}$ (M3).** Its local model is a Nisnevich sheaf.

## 2026-12-19 — Lean: the fifth packages of wave 3: π₅(G₂), π₅(S³) reduced to one statement; the site's marks from `lean/proved.txt`

142 proved (140), 3,452 statements, 31 items without a statement, 5 open values counted apart.

- **$\pi_5(G_2) = 0$ (L).** $G_2$ acts on $\operatorname{Im}\mathbb{O} \cong \mathbb{R}^7$ through $SO(7)$, so its fibre sequence maps to
  $SO(6) \to SO(7) \to S^6$; since $\pi_5(SO(7)) = 0$ the boundary onto $\pi_5(SU(3))$ is onto. Two cells more.
- **The second stem, the assembly (C).** $\pi_5(S^3) \neq 0$ follows from one statement, $H_6(Y; \mathbb{F}_2) = 0$ for the 3-connected cover
  $Y$ of $S^3$; that statement, 800 to 1,500 lines, is what is left of route (a).
- **The frame's pointed layer (K4).** Base points and the pointed fibrant replacement, the motivic and the $C_2$-spaces as instances.
- **$\mathbb{G}_m^{\wedge q}$ (M3).** A design page for V4 and V5; $S^{q,q} \cong \mathbb{G}_m^{\wedge q}$ with its vertices described; its local
  model as a pointed presheaf.
- **Step 1 of Whitehead's stable $J$ (G1).** Three steps are left; the rules of $J$ also need Adams' theorem.
- **The site's marks "proved in Lean" come from `lean/proved.txt`.** They came from the untracked `build/lean-audit.json`, so a build without
  it, or with a stale one, drew another site and failed the check of the preview images. The tracked list is checked against `#print axioms` by
  every Lean build; an audit is now only compared with it.

## 2026-12-19 — Lean: the fourth packages of wave 3: π₁ to π₄ of G₂, the Jacobi identity of 𝔢₈, one frame of presheaves

140 proved (134), 3,452 statements, 31 items without a statement, 5 open values counted apart.

- **$\pi_1$ to $\pi_4$ of $G_2$ (L).** The stabilizer of a point of $S^6$ in $G_2$ is $SU(3)$, so $SU(3) \to G_2 \to S^6$ is a fibre sequence and
  the inclusion is 5-connected: $\pi_1(G_2) = \pi_2(G_2) = 0$, $\pi_3(G_2) \cong \mathbb{Z}$, $\pi_4(G_2) = 0$, six cells of the exceptional atlas
  proved (Mimura 1967, Kachi–Mimura 1999). $\pi_5(G_2) = 0$ is open.
- **The Jacobi identity of $\mathfrak{e}_8$ (L4).** With the adjoint identity of the complex Albert algebra and its polarization. $E_8$, like
  $E_7$, no longer rests on a numerical test.
- **The second stem, (a4) and (a1) (C).** A 2-connected space $X$ with $H_3(X; \mathbb{F}_2) \neq 0$ and $H_5(X; \mathbb{F}_2) = 0$ has
  $\pi_4(X) \neq 0$. Route (a) has the homology of the 3-connected cover of $S^3$ and the assembly left, 1,000 to 1,800 lines.
- **The rules of $J$ (G1).** Both rules of the stable $J$ follow from two named hypotheses, Whitehead's stable $J$ and Adams' theorem; the rest is
  proved. The rules stay unproved.
- **One frame of presheaves (K4, decision 37).** Fibrant simplicial presheaves on any category, with the small object argument and the cotensor
  theorem; the motivic and the $C_2$-spaces are its two instances. No statement changed.

## 2026-12-19 — Lean: the third packages of wave 3: G₂ on S⁶, Yokota's lemma, the CW model, the start of C₂-spectra

No new proof: 134 as before. 3,452 statements (3,451), 31 items without a statement, 5 open values counted apart.

- **$G_2$ acts transitively on $S^6$ (L).** The fibre sequence of the stabilizer, $G_2$ and $S^6$ now holds without hypotheses: the orbit map has a
  continuous local section, built from two kinds of explicit automorphisms of the octonions. The stabilizer is not yet identified with $SU(3)$.
- **Yokota's Lemma 4.1.1 in general (L4).** The identities behind the definition of $E_7$ that were checked only numerically are proved, by
  sorting by weights and the associativity of the trace form of the Albert algebra. $E_8$ still rests on the numerical test (the Jacobi identity).
- **The second stem, (a2) for every $(m+1)$-connected space (C).** A CW model without cells below dimension $c + 2$, and the transfer along a weak
  equivalence. Route (a) has 1,750 to 2,850 lines left.
- **"Rationally 0" on sheaves of groups (M, decision 36).** Locally torsion sheaves of groups, on any site; the cell $a = b + 1$ of
  `afh_rational_vanishing_above_weight` is stated with it; a sheaf of abelian groups has $F \otimes \mathbb{Q} = 0$ exactly when it is locally
  torsion (proved).
- **$C_2$-spectra begin (K4, decision 34).** One layer of stable homotopy for sequential spectra, with $SH(S)$ as its first instance (no statement
  changed); $C_2$-spaces as presheaves of pointed simplicial sets on the orbit category, the sign sphere, the $\rho$-suspension and $C_2$-spectra.
  $SH(C_2)$ waits for the $C_2$ homotopy groups.

## 2026-12-19 — Lean: the second packages of wave 3, and two decisions

No new proof: 134 as before. 3,451 statements (3,450), 31 items without a statement (32), 5 open values counted apart.

- **The two $\eta$-periodic homotopy sheaves of the sphere agree (K).** The colimit along $\eta$ of $\pi_{s+j,w+j}(\mathbb{1})$ on $SH(S)$ and the
  $\eta$-periodic homotopy sheaf are isomorphic, over every base and in every degree, by cofinality of the diagonal in a double sequence of
  suspensions and unstable $\eta$'s. That $\eta$ is the Hopf map stays open.
- **The second stem, step (a2), for any number of cells (C).** The kernel of the homology suspension is spanned by the products with the loops
  of the cells, for every CW complex whose $(m+1)$-skeleton is the base point and which is $(m+1)$-connected. The CW model and the spherical
  classes remain (480 to 910 lines); route (a) stays at 3,000 to 4,500 lines.
- **$SO(4)$, $SO(8)$ and $G_2$ (L).** The splittings of $SO(4)$ and $SO(8)$ are now instances of the splitting by a global section. $G_2$ acts on
  $S^6$, and the fibre sequence of the stabilizer, $G_2$ and $S^6$ is proved under two hypotheses (transitivity, a local section) that are
  named in it and not proved yet; an automorphism of the octonions preserves the norm, over any field.
- **Stem 1 in the weights $4j$ (E), and the clean-up of the equivariant files.** For the sphere the splitting rests on one named hypothesis,
  that $\pi^{C_2}_{1,w}$ is torsion (proved for $w = 3$). The duplicates are gone, 26 docstrings are written and two wrong ones corrected; three
  proofs of the $C_2$ tables now take shorter routes, so their argument pages change.
- **One new statement at $(2, \eta)$ (M).** `bbx_alg_closed_eta_from_c`, on the completed sphere at 2 and $\eta$; not proved.
- **Decided by Konrad.** $C_2$-spectra (K4) are built on presheaves of pointed simplicial sets on the orbit category, as the motivic spaces
  are. "Rationally 0" on a sheaf of groups means for now that every section is locally of finite order; a real rationalization of sheaves is an
  open item for later.

## 2026-12-19 — Lean: the first packages of wave 3, merged from five sessions

No new proof: 134 as before. 3,450 statements (3,448), 32 items without a statement (33), 5 open values counted apart.

- **The boundary of a generator (L).** For $SO(m) \to SO(m+1) \to S^m$ with $m \geq 3$ the boundary of a generator of $\pi_m(S^m)$ is the
  image of a generator of $\pi_{m-1}(S^{m-1})$ under the characteristic map: the cone loop of a generator is a generator (TauCeti's Hurewicz
  criterion). And a global section of an orbit map splits the group, $G \cong X \times H$, with its homotopy groups; $SO(4)$ and $SO(8)$ as
  instances are not done.
- **The second stem, step (a2), for one cell (C).** For a CW complex with one cell above the base point the kernel of the homology suspension
  $H_{2m+2}(\Omega X) \to H_{2m+3}(X, b)$ is spanned by the products with the loop of the cell; the core holds for any number of cells.
  Several cells, the fibre conditions, the CW model and the spherical classes are still missing; route (a) stays at 3,000 to 4,500 lines.
- **The lift and the splitting in the weights $4, 8, 12, \dots$ (E).** The map $S^{(2k+2)\sigma} \to S^{2k+1}$ and its lift exist for every
  $k$, with order two for odd $k$; the splitting in weight 4 is now the case $k = 1$. No new value: for the sphere in weight $4j$ one hypothesis
  needs a torsion statement that is not in Lean.
- **Two new statements (M).** `pi_6_4_of_s_3_2_three_part` in the narrow reading of "completed at $p$" (both sides tensored with
  $\mathbb{Z}_p$, only for a finite $p$-group as value; decision 32, one commit to undo), and `afh_rational_vanishing_above_weight` for
  $a \geq b + 2$. Neither is proved.
- **$\eta$-periodic homotopy against the colimit along $\eta$ (K).** A map from the $\eta$-periodic homotopy sheaf to the colimit of
  $\pi_{s+j,w+j}(\mathbb{1})$ along $\eta$ on $SH(S)$; that it is an isomorphism is not proved (cofinality, a medium package). A design note for
  $C_2$-spectra (K4) and the lemma that a right adjoint keeps complete objects complete.

## 2026-12-18 — Lean: wave 2 after its reviews, and the covering SU(4) → SO(6) on homotopy

134 proved statements (133 before), 3,448 statements (3,447), 33 items without a statement (34), 5 open values counted apart.

- **One new proof.** The map rule `spin_cover_su_iso` has its generated statement and is proved: $SU(4) \to SO(6)$ is bijective on $\pi_i$
  for $i \geq 2$, on the covering of lane L.
- **The corrections of the five reviews.** The docstrings now say what Lean proves and no more: the characteristic map has content over
  $\mathbb{R}$ only (checked by hand: over $\mathbb{C}$ and $\mathbb{H}$ both sides are trivial); the kernels of the spin coverings are
  proved equal to $\pm 1$, not only contained in it; the lift of E1 is a map for every odd $k$ (weights $4, 8, 12, \dots$, by hand, not in
  Lean); "complete" is the orthogonal, a completion only in a stable setting; TauCeti's torsors under a sheaf of groups are named beside the
  Čech $H^1$ of M1.
- **Shared lemmas used where they were copied.** The four stabilizations of the classical, the equivariant and the group side apply lane K's
  colimit lemmas, now for any filtered index category. A fibre inclusion is injective on $\pi_n$ when the projection is onto on
  $\pi_{n+1}$ (for any fibre sequence). The reflection of a sphere into a property has a bridge to mathlib's corepresentability, and the
  completions have names that cannot be confused (`SphereCompletionAtPrimeEta`, `SH.IsCompleteAtEta`, …).
- **Where the lanes stopped.** At Konrad's word the sessions run on Opus 5.5 and paused after these corrections. L3, K2, M2, the next steps
  of the second stem and the lift of E1 in the weights $4j$ wait for the next wave; each lane's note says how it would go on. K2 turned out
  to need a category of $C_2$-spectra first. `research/lean-track-plan.md` has the two new decisions (32, 33).

## 2026-12-18 — Lean: the first packages of wave 2, merged from five sessions

133 proved statements (130 before), 3,447 statements (3,446), 34 items without a statement (35), 5 open values counted apart.

- **Three new proofs.** $\pi_5(SO(7)) = 0$ and $\pi_5(SO(9)) = 0$ (`mimura_1967_so.n7_i5`, `n9_i5`; in Lean $\pi_5(SO(n)) = 0$ for every
  $n \geq 7$), and the $C_2$-equivariant stable stem $\pi^{C_2}_{1,4} \cong \mathbb{Z}/2 \times \mathbb{Z}/2$ (`araki_iriye_low_stems.s1_w4`).
- **The characteristic map of $SO(n+1) \to S^n$ (L1).** For every $n$ and every degree: in the fibre sequence of the first column the boundary
  of the cone of a loop of the sphere is the class of its image under $x \mapsto r_x r_w$. (The Lean statement is written over $\mathbb{R}$,
  $\mathbb{C}$, $\mathbb{H}$; a review found that over $\mathbb{C}$ and $\mathbb{H}$ both sides are trivial, so it has content over
  $\mathbb{R}$ only.) The first
  column of that map, $x \mapsto r_x(e_0)$, has degree $1 + (-1)^m$ on the sphere of $\mathbb{R}^m$, stated up to the choice of generators (the
  sign between two base points is not proved). Not proved: that the cone of a generator is a generator.
- **Coverings of groups, and $SU(4) \to SO(6)$ (L2).** A continuous surjective homomorphism from a compact group with finite kernel is a
  covering map (on mathlib's theorem for quotient maps). $SU(4) \to SO(6)$ on the real form of $\Lambda^2\mathbb{C}^4$ is a homomorphism onto
  with kernel inside $\pm 1$ and bijective on $\pi_i$ for $i \geq 2$; the generated statement of the map rule `spin_cover_su_iso` is not written yet.
- **The extension in weight 4 splits, and stem 0 in every weight (E1, E2).** A map $S^{4\sigma} \to S^3$ invariant under $-1$ lifts the fibre
  inclusion, and the lift has order two; this splits $\pi^{C_2}_{1,4}$. $\pi^{C_2}_{2,4}$ is reduced to the second stem. The generator of $C_2$
  acts on the homotopy groups of $\operatorname{Map}_*(S^{c\sigma}, X)$ by the $(-1)^c$-th power, and from it
  $\pi^{C_2}_{0,w} \cong \mathbb{Z}$ for even $w \geq 2$ and $\mathbb{Z}/2$ for odd $w \geq 3$, for every weight (no new atlas statement: the
  tables have stem 0 up to weight 3).
- **The second stem: the route, and its first two steps (C1, C2).** Three routes to $\pi_5(S^3) \neq 0$ are compared against what TauCeti
  has; the one taken is Serre's method as the first unstable step of the homology suspension (the exact sequence
  $H_c \otimes H_c \to H_{2c}(\Omega X) \to H_{2c+1}(X) \to 0$ from the Wang maps of cells). Built: $\pi_{n+2}(S^n) \cong \pi_5(S^3)$ for
  $n \geq 3$, $\pi^s_2 \cong \pi_5(S^3)$, and $\pi_5(S^3) \cong \mathbb{Z}/2$ if and only if it is not zero; cup squares of even degree vanish
  modulo two on Pontryagin products with spherical classes, in every topological monoid. $\pi_5(S^3) \neq 0$ is not proved.
- **Completion as a localization, $\eta$ on the stable homotopy sheaves, one stabilization (K1, K3).** A reflection of an object into a
  property of objects, on mathlib's local maps, with uniqueness; the motivic completions at $\ell$, at $\eta$ and at $(\ell, \eta)$ are its
  instances (existence still not proved, and the identification of "complete at $\ell$ and $\eta$" with the localization of the literature is
  not formalized). $\eta : \pi_{s,w}(E) \to \pi_{s+1,w+1}(E)$ for every motivic spectrum. A sequence whose maps are isomorphisms (injective,
  surjective) from some index on has that term as its colimit, in the form the four stabilizations need; three older copies of the argument are
  not replaced yet.
- **The free strongly $\mathbb{A}^1$-invariant sheaf of groups, and the statement of $\pi_1^{\mathbb{A}^1}(\mathbb{P}^1)$ (M1).** Morel's notion
  as he defines it (bijections on the sections and on $H^1_{Nis}$ along $X \times \mathbb{A}^1 \to X$, with a first Čech cohomology at an object
  of a site on mathlib's cocycles), and the free one on a pointed sheaf of sets as a structure with the universal property; two free ones are
  isomorphic. `pi_1_0_of_s_2_1` has its statement: there is a free one on $\mathbb{G}_m$ whose sheaf of groups is $\pi_{1,0}(S^{2,1})$.
  $\mathbf{kq}$ over $\operatorname{Spec}\mathbb{Z}$ and in characteristic 2 stays unstated: the source builds $\mathbf{KQ}$ on homotopy
  symmetric forms, and our spectrum is not known to agree with it where 2 is not invertible.
- **The motivic homotopy sheaves of sets on maps (M4, first part).** They are defined on maps of spaces, and the suspension by $\mathbb{G}_m$ is
  defined on them in every degree; in positive degree it is the suspension of the groups (proved). The simplicial suspension in degree 0 is
  missing, so the two map rules whose range reaches $\pi_{b,b}$ stay without a statement.
- **Reviews.** Each lane was read by a fresh reader against `lean/STYLE.md`. No Lean statement was found wrong; docstrings that say more than
  Lean proves are listed for the lanes (among them: the general "completion" is only the orthogonal outside a stable setting; the lift of E1 is
  not special to $S^{4\sigma}$; TauCeti has torsors under a sheaf of groups, which the note of M1 missed; the characteristic map says
  nothing over $\mathbb{C}$ and $\mathbb{H}$). The route to the second stem was read by a referee and holds. `research/lean-track-plan.md` has the
  open decisions (7 and 22 to 31).

## 2026-12-18 — Lean: wave 1 of the plan, five packages from five sessions

No new proof: 130 as before. 3,446 statements (3,437 before), 35 items without a statement (49 before), 5 open values counted apart.

- **Statements over low-dimensional fields, and bookkeeping that several branches can share (A3).** The requirement $\operatorname{cd}k\leq2$ has
  its Lean term (`IsLowDimensional`: TauCeti's cohomological dimension of the absolute Galois group, the supremum over all primes, as in
  Ormsby–Østvær, Definition 1.1), and a quotient $A/n$ inside a completed value is read; nine items of the stable motivic atlas get their
  statements. The five values that are open and have no bound are counted as open, not as missing statements. The proved statements are listed in
  `lean/proved.txt`; the counts in `README.md`, `STATUS.md` and the research notes are written by `scripts/status_numbers.py`; the graph and
  these counts are written on the trunk by `scripts/lean_bookkeeping.py`, and a branch checks with `LANE=1` (`lean/README.md`, "Working in
  parallel").
- **The argument of a proved statement as a page generated from the Lean code (A4).** `lean/ArgumentExport.lean` follows the proof through our
  declarations to mathlib and TauCeti, `scripts/argument_page.py` makes one HTML file from the docstrings and the statements. The pilot is the
  first stem; the page type is not on the site. `lean/STYLE.md` has the rules of the Lean files, each with an example that keeps it and one that
  breaks it. `scripts/lean_debt.py` reports what the files on the proof paths owe (629 of 1,712 declarations without a docstring).
- **Fibre sequences behind one interface (A5).** `TauCeti.IsFiberSequence`: the maps of the long exact sequence of a Serre fibration, exactness
  as pointed sets and as groups, naturality, the consequences of trivial groups; the sphere bundles of `SO` and `SU`, both Hopf fibrations,
  coverings and the homotopy fibre are instances. Homotopy groups are transported along an equality of degrees by `HomotopyGroup.castEquiv`.
  The users in `Theory/Classical` and `Theory/Foundations` moved to it; those in `Theory/Groups` and `Theory/Equivariant` have not yet.
- **One orientation of the realization maps (A6).** The unstable and the stable realization maps use one identification of the simplicial with
  the topological homotopy groups (the reversal of the cube, `TopCat.toSSetPiMulEquivHomotopyGroupReverse`). The first term of the stable
  complex realization is the unstable map followed by stabilization, by definition (`complexStable_ι_zero`). By a computation by hand, not in
  Lean, the unstable complex and real realization maps changed by the sign $(-1)^{i(i+1)/2}$, $i = a - b$; no value of the atlas depends on it.
- **The classical groups over $\mathbb{R}$, $\mathbb{C}$, $\mathbb{H}$ at once (L0).** The fibration $U(n) \to U(n+1) \to S(K^{n+1})$ by the
  first column, its local section (a Householder matrix), the connectivity of $B \mapsto \operatorname{diag}(1, B)$ and the stable range are
  proved once for a normed division algebra $K$ with $\bar a a = \lVert a\rVert^2$; `SO`, `SU`, `Sp` are the three instances, with the
  determinant where $K$ is commutative. No statement changed.
- **Reviewed by a fresh reader each (A5, A6, L0), against `lean/STYLE.md`.** No statement was wrong. Corrected after it: docstrings that said
  more than Lean proves (the sign of the realization maps, a comparison that no statement makes, a wrong scalar in the section of the first
  column); `lemma` for facts about the encoding and a paragraph "Proof: …" where a theorem combines steps; the first-column fibrations of
  $U(n+1)$ and $SU(n+1)$ are fibre sequences of the interface, by the orbit map of a continuous action with a local section
  (`TauCeti.isFiberSequence_orbitMap`), and their connectivity comes from it.

## 2026-12-18 — v0.7.0: the groups acting on spheres, exact sequences, 130 proofs in Lean

- The release of what stands below down to `v0.6.0`; the entry for readers is on `/news/`. It is the state before several sessions work on the
  Lean track at once (`research/lean-track-plan.md`, wave 1).

## 2026-12-18 — Lean: the files by area, the notions by atlas

- The 216 hand-written theory files moved from one flat folder into `lean/AtlasOfSpheres/Theory/<Area>/` (eleven areas; `lean/README.md` lists them by
  folder). Module names change with the paths (`AtlasOfSpheres.Theory.Classical.FirstStem`); namespaces and declarations do not.
- `Core.lean` is split into `Interface/`, one file per atlas (`Values`, `Classical`, `Groups`, `Equivariant`, `Motivic`, `Maps`). A generated file imports
  only the interface of its atlas, so work on one atlas no longer rebuilds the statements of the others. `Core.lean` imports them all.
- Both are the architecture step of the plan for several sessions at once (`research/lean-track-plan.md`, A2). No statement changes.

## 2026-12-18 — Lean: TauCeti raised to `main-2026-12-17`

- The pin moves from `main-2026-12-06` to `main-2026-12-17` (Lean `v4.37.0`, mathlib `b19a33d`). TauCeti now has the whole second page of the Serre
  spectral sequence over any base, which the plan of the Lean track needs (`research/lean-track-plan.md`).
- TauCeti has Milnor's exact sequence for $F(T)$ itself now (`RingTheory/MilnorK/BassTate.lean`). Our file that proved it
  (`ForTauCeti/RingTheory/MilnorK/PolynomialExactSequence.lean`) keeps only what TauCeti does not state and is renamed `RatFuncResidueAtX.lean`; our copy of
  `anodyneExtensions_δ` is gone too.
- Ten files follow two changes of mathlib (`Ideal.comap` takes a ring homomorphism; `Finsupp.single_apply` compares in the other order) and the new names
  of deprecated lemmas. No statement changes; 3,437 statements, 130 proved, as before.

## 2026-12-18 — Lean: statements about the completed motivic sphere

- `MotivicCompletion.lean`: the completion of an object of $\operatorname{SH}(S)$ at a prime $\ell$ by its universal property (complete objects, the
  initial map to them), and the proof that two completions are isomorphic. No construction: that a completion exists is not proved.
- The generator states the stable motivic items completed at a prime for every completion of the sphere: 65 statements of 22 items (five entries,
  Dugger–Isaksen's three tables over $\mathbb{C}$ and $\mathbb{R}$, eleven families of non-zero classes, the vanishing in negative stems over $\mathbb{C}$, the two
  base rules from $\mathbb{C}$). 3,437 statements; 49 items have none, 71 before. None of the new ones is proved.
- Whether statements of this form are wanted is a decision for Konrad (`research/lean-track-plan.md`).

## 2026-12-18 — Lean: the map rule of the coverings $\operatorname{Sp}(1)\to\operatorname{SO}(3)$ and $\operatorname{Sp}(2)\to\operatorname{SO}(5)$

- `spin_cover_sp_iso` is stated and proved (`SpinCover.lean`): the two coverings are one Lean map, defined for the two pairs of groups, and a covering
  induces isomorphisms on $\pi_i$ for $i\geq2$. 3,372 statements, 130 proofs.
- The generator writes the index of the target of a map that exists for single groups only (`kinds.RANKS`) as the line through its points, here $2n+1$.

## 2026-12-18 — Lean: $\pi_4(\operatorname{SO}(6))=0$ and $\pi_5(\operatorname{SO}(6))\cong\mathbb{Z}$

- `RealificationSix.lean`: the realification $\operatorname{SU}(3)\to\operatorname{SO}(6)$. The covering $\operatorname{Sp}(2)\to\operatorname{SO}(5)$ sends
  $\operatorname{diag}(1,a)$ to the right multiplication by $\bar a$ on $\mathbb{H}=\mathbb{C}\oplus\mathbb{C}j$, a matrix of $\operatorname{SU}(2)$, so
  $\operatorname{Sp}(1)\to\operatorname{Sp}(2)\to\operatorname{SO}(5)\to\operatorname{SO}(6)$ equals $\operatorname{Sp}(1)\to\operatorname{SU}(2)\to\operatorname{SU}(3)\to\operatorname{SO}(6)$.
  The first is onto on $\pi_4$, the second passes through $\pi_4(\operatorname{SU}(3))=0$.
- Two cells follow: $\pi_4(\operatorname{SO}(7))=\pi_4(\operatorname{SO}(9))=0$ ($\pi_4(\operatorname{SO}(n))=0$ for every $n\geq6$).
- In degree 5 the same square makes $\pi_5(\operatorname{SO}(5))\to\pi_5(\operatorname{SO}(6))$ zero, and the exact sequence of
  $\operatorname{SO}(5)\to\operatorname{SO}(6)\to S^5$ gives the cell $\pi_5(\operatorname{SO}(6))\cong\mathbb{Z}$: 129 proofs in all.

## 2026-12-18 — Lean: $\pi_4(\operatorname{SU}(3))=0$ and $\pi_5(\operatorname{SU}(3))\cong\mathbb{Z}$

- `BottMap.lean`: the Bott map $\Sigma S^{2n-1}\to\operatorname{SU}(n)$, $(v,t)\mapsto R_v(2\pi t)R_b(2\pi t)^{-1}$ with $R_v(\theta)$ the rotation of the
  line of $v$. For $n=2$ it is a homeomorphism $\Sigma S^2\cong\operatorname{SU}(2)$, and the block embedding carries it to the Bott map of
  $\operatorname{SU}(3)$ on the equator $S^3\subset S^5$. So the suspended Hopf map, the generator of $\pi_4(\operatorname{SU}(2))$, dies in
  $\operatorname{SU}(3)$ because $\pi_3(S^5)=0$: the boundary map $\pi_5(S^5)\to\pi_4(S^3)$ hits $\eta$.
- Two cells follow: $\pi_4(\operatorname{SU}(3))=\pi_4(\operatorname{SU}(4))=0$ ($\pi_4(\operatorname{SU}(n))=0$ for every $n\geq3$).
- One degree up the same argument (the suspension $\pi_4(S^2)\to\pi_5(S^3)$ is onto, $\pi_4(S^5)=0$) makes $\pi_5(\operatorname{SU}(2))\to\pi_5(\operatorname{SU}(3))$
  zero. By the exact sequence of $\operatorname{SU}(2)\to\operatorname{SU}(3)\to S^5$, $\pi_5(\operatorname{SU}(3))$ is the kernel of
  $\pi_5(S^5)\to\pi_4(\operatorname{SU}(2))$, a subgroup of $\mathbb{Z}$ containing $2\mathbb{Z}$: two more cells,
  $\pi_5(\operatorname{SU}(3))\cong\pi_5(\operatorname{SU}(4))\cong\mathbb{Z}$, 126 proofs in all.

## 2026-12-18 — Lean: the covering $\operatorname{Sp}(2)\to\operatorname{SO}(5)$

- `SpinFive.lean`: $\operatorname{Sp}(2)$ acts by conjugation on the Hermitian $2\times2$ matrices of trace zero over the quaternions, a Euclidean
  $\mathbb{R}^5$. The homomorphism $\operatorname{Sp}(2)\to\operatorname{SO}(5)$ has kernel $\pm1$ and is onto (a unit vector acts as minus a reflection,
  and pairs of reflections generate the rotations), so it is a covering map and $\pi_i(\operatorname{SO}(5))\cong\pi_i(\operatorname{Sp}(2))$ for $i\geq2$.
- Three cells follow, 122 proofs in all: $\pi_4(\operatorname{SO}(5))\cong\mathbb{Z}/2$, and $\pi_3(\operatorname{SO}(7))\cong\pi_3(\operatorname{SO}(9))\cong\mathbb{Z}$
  ($\pi_3(\operatorname{SO}(n))\cong\mathbb{Z}$ for every $n\geq5$, by the stabilization).

## 2026-12-18 — Lean: $\pi^{C_2}_{0,3}$ and $\pi^{C_2}_{1,3}$

- Two more cells of the Araki–Iriye table are proved, 119 proofs in all: $\pi^{C_2}_{0,3}\cong\mathbb{Z}/2$ and $\pi^{C_2}_{1,3}\cong\mathbb{Z}/2$
  (`EquivariantStableThree.lean`). For a $C_2$-space $Y$ the based $C_2$-maps $S^\sigma\to Y$ are the homotopy fibre of $Y^{C_2}\to Y$, and the boundary
  map of that fibration is the inclusion of the fixed points (`EquivariantFixedBoundary.lean`). For $Y=\Omega^\sigma\Omega^\sigma S^p$ with $C_2$ acting
  trivially on $S^p$ the fixed points have the homotopy groups of $\Omega^2S^p$ and the inclusion is the doubling, because $C_2$ reverses the loops of
  $\Omega^\sigma S^p$ (`EquivariantLoopFixed.lean`): the free 3-cell of $S^{3\sigma}$ is attached by degree 2. So $\pi^{C_2}_{p,3}(S^{p,0})\cong\pi_p(S^p)/2$ and
  $\pi^{C_2}_{p+1,3}(S^{p,0})\cong\pi_{p+1}(S^p)$ for $p\geq4$, both in the stable range of the suspension theorem.

## 2026-12-18 — Lean: the equivariant suspension theorem for $C_2$

- Proved in Lean: `c2_freudenthal_iso` and `c2_freudenthal_edge`, 113 proofs in all. The stabilization $\pi^{C_2}_{a,b}(S^{p,q})\to\pi^{C_2}_{a-p,b-q}$ is
  bijective for $a\leq2p-2$, $a-b\leq2(p-q)-2$, $a-b\leq p-2$, and onto when each bound is one larger. Both suspensions are
  (`EquivariantFreudenthal.lean`): the trivial one is induced by the map of $C_2$-spaces $S^{p,q}\to\Omega S^{p+1,q}$, the sign one by
  $S^{p,q}\to\Omega^\sigma S^{p+1,q+1}$; a map of $C_2$-spaces that is connected on the underlying spaces and on the fixed points induces a bijection on the
  homotopy groups of the based $C_2$-maps out of $S^{b\sigma}$ in a range, one free cell at a time (`EquivariantCompression.lean`, by compressing cubes
  relative to their boundary, `CubeCompression.lean`), and the connectivity is Freudenthal's theorem on the underlying spheres and on the fixed points.
- With it three cells of the Araki–Iriye table in the stem $0$ and the rational value of $\pi^{C_2}_{0,0}$ are proved, 117 proofs in all: $\pi^{C_2}_{0,0}\cong\mathbb{Z}\oplus\pi^s_0$,
  $\pi^{C_2}_{0,1}=0$ and $\pi^{C_2}_{0,2}\cong\mathbb{Z}$ (`EquivariantStableZero.lean`), from the unstable values $\pi^{C_2}_{4,2}(S^{4,2})$,
  $\pi^{C_2}_{2,1}(S^{2,0})$ and $\pi^{C_2}_{4,2}(S^{4,0})$; the second one is at the edge of the stable range, where the stabilization is onto.

## 2026-12-18 — Lean: the stable $C_2$ stems $-1$ and $-2$

- 22 cells of the tables of Araki–Iriye are proved, 111 proofs in all: for $s<0$ the fixed-point map $\pi^{C_2}_{s,w}\to\pi^s_{s-w}$ is bijective (proved on
  2026-12-16), so the cell is the classical stable stem, or zero for $s<w$.

## 2026-12-18 — Lean: $E_6$, $E_7$ and $E_8$ are defined

- `ExceptionalGroups.lean`: $E_6$ is the group of $\mathbb{C}$-linear automorphisms of the complex Albert algebra $H_3(\mathbb{O})\otimes\mathbb{C}$
  that preserve the determinant and the Hermitian form, and $E_7$ that of the automorphisms of Freudenthal's 56-dimensional space that preserve
  its cross product and its Hermitian form (Yokota's forms of the compact, simply connected groups, read in *Exceptional Lie groups*, §§3.1, 4.1,
  4.2), as Hausdorff topological groups. 128 new statements: the values of $E_6$ and $E_7$ at 2 and at 3 and their first groups.
- $E_8$ is the group of automorphisms of the Lie algebra $\mathfrak{e}_8^{\mathbb{C}}$ of dimension 248 that preserve its Hermitian form (Yokota, Theorem 5.1.1 and
  §5.5). 77 new statements; every cell of the exceptional atlas has one now. The maps of that atlas stay without a statement.
- `lean/numerics/yokota_check.py` checks the transcribed formulas of $E_7$ and $E_8$ numerically on random elements: Yokota's Lemma 4.1.1, the Jacobi identity of
  $\mathfrak{e}_8^{\mathbb{C}}$, and that the Hermitian form is positive and invariant under the compact real form. Lean proves only special cases of these.
  Proved in Lean: Yokota's $\lambda$ is an element of $E_7$ with $\lambda^2=-1$ (his Lemma 4.3.3), the first element of the group that is not a scalar.
- Two more motivic statements, 3,371 in all: the uniform torsion bound of the higher stems (one number for all perfect fields), and the zeroth Milnor–Witt stem over $\mathbb{Z}_{(p)}$, $p>5$, on the naive Milnor–Witt K-theory of the ring
  (`MilnorWittK.degree`).
- `TopologicalGroupPi.lean`, proved: the homotopy groups of an H-space at its unit are commutative, $\pi_1$ included; so those of a topological group
  at $1$. With it the values of $\pi_1(E_6)$, $\pi_1(E_7)$, $\pi_1(E_8)$ at 2 are stated as tensor products.

## 2026-12-18 — Lean: $G_2$ and $F_4$ are defined

- `ExceptionalGroups.lean`: $G_2$ is the group of automorphisms of the real octonions and $F_4$ that of the compact Albert algebra $H_3(\mathbb{O})$
  (both algebras are TauCeti's), as topological groups. 116 new statements, 3,164 in all: every value of the exceptional atlas for $G_2$ and
  $F_4$, integral, at 2 and at 3 (SPEC §13.37). $E_6$, $E_7$, $E_8$ and the maps of that atlas stay without a statement.

## 2026-12-18 — Lean: statements with the characteristic inverted, and rationalized

- 22 new statements, for 16 motivic items and six cells of a table: 3,048 statements instead of 3,026, and 67 motivic items have none, 16 fewer.
  An item with the characteristic inverted, or rationalized, tensors its cell and its value with $\mathbb{Z}[1/e]$ ($e$ the exponential
  characteristic) or with $\mathbb{Q}$: groups on the level of sections, and on the level of sheaves `AbSheaf.tensor`, the sheaf associated
  to $U\mapsto F(U)\otimes A$ (`LocalizedSheaves.lean`, SPEC §5.7). New too: $W[1/2]\otimes\pi^s_m$ and the $N$-torsion of $W$ in the
  η-periodic values, and the two rational bounds of Asok–Wickelgren–Williams.
- The base $\mathbb{F}_q$ carries `ringChar k ≠ 2` in Lean ($q$ is odd; no statement over it existed before). A requirement of a base that
  has no Lean rendering (`cd_le_2`) now leaves the item without a statement; the generator dropped such a requirement silently before, which
  no statement had met.
- Data: the two bounds `\KMW_{2q-j}\otimes\mathbb{Q}` are written with the template `@{2*q-j}`, as every other bound with a parameter.

## 2026-12-18 — Lean: Freudenthal's theorem one step past the edge

- `freudenthal_even_sphere_2n_surjective` is proved: $\pi_{2n}(S^n)\to\pi^s_n$ is onto for $n$ even. A map $S^{2n}\to\Omega S^{n+1}$ is zero on $H_{2n}$, because the
  square of a class of $H^n(\Omega S^{n+1};\mathbb{Z})$ is twice a class that does not vanish on the generator (`FreudenthalEven.lean`); and a map which is zero on
  homology lifts one step past the connectivity of $S^n\to\Omega S^{n+1}$ (`FibreLifting.lean`).

## 2026-12-17 — Lean: the first stem is $\mathbb{Z}/2$

- `serre_stem_1` is proved: $\pi_{n+1}(S^n)\cong\mathbb{Z}/2$ for $n\geq3$, with the twelve cells of the sphere tables it settles (also $\pi_4(S^2)$ and $\pi^s_1$), and $\pi_4$ of
  $\operatorname{SO}(3)$, $\operatorname{SO}(4)$, $\operatorname{Sp}(2)$. The group is not zero because the square of the generator of $H^2(\mathbb{CP}^2;\mathbb{F}_2)$ is not zero, while every
  square in degree two of $\Omega S^3$ is zero (`ProjectivePlane.lean`, `LoopCup.lean`); twice the suspension of the Hopf map is zero by the complex
  conjugation of $S^3$ (`FirstStem.lean`).

## 2026-12-17 — Lean: the Hopf fibrations split the homotopy groups of $S^4$ and $S^8$

- `hopf_splitting_s4_s8` is proved: $\pi_i(S^4)\cong\pi_{i-1}(S^3)\oplus\pi_i(S^7)$ and $\pi_i(S^8)\cong\pi_{i-1}(S^7)\oplus\pi_i(S^{15})$. The Hopf map of
  any bilinear multiplication with $\lVert ab\rVert=\lVert a\rVert\lVert b\rVert$ is locally trivial, without associativity (`HopfBundle.lean`); the suspension map lifts
  to its total space, and the end of the lift shows that the boundary map after the suspension is bijective (`HopfSplitting.lean`).
- `hopf_edge_suspension_iso` is proved: $\pi_{2n-1}(S^n)\to\pi^s_{n-1}$ is bijective for $n=1,3,7$.

## 2026-12-17 — The stable groups SU, SO, Sp in Lean; the first two $C_2$ rows with a trivial target

- $\pi_i(\operatorname{SU})$, $\pi_i(\operatorname{SO})$, $\pi_i(\operatorname{Sp})$ are colimits of $\pi_i(G(n))$ along the block embeddings
  (`ClassicalStableGroups.lean`, SPEC §13.36); the six rules of the stable range of `stabilization` (Mimura–Toda IV (6.11), (6.12)) are stated and proved in Lean
  from TauCeti's connectivity of the Stiefel fibrations. The generator renders a cell of the row $n=\infty$ as the stable group.
- `c2_trivial_target_sign_row` and `c2_trivial_target_two_sign_row` (E4a) are proved: for a trivial action, $\mathrm{Map}_*(S^\sigma,X)^{C_2}$ is
  contractible, and the exact sequence of the equator restriction gives $\pi^{C_2}_{a,2}(S^{p,0})\cong\pi_a(S^p)$.
- `c2_sign_suspended_self_maps` (E4b, $q=1$) is proved: $\pi^{C_2}_{p,1}(S^{p,1})\cong\mathbb Z\times\mathbb Z$ for $p\ge4$. The first $\mathbb Z$ embeds because its
  composite with the underlying map is the square (a reflection acts by $-1$ on $\pi_p(S^p)$, also proved, `SphereReflection.lean`); the second is the fixed-point map.
- `c2_equivariant_degree` (E4b, $q\ge2$, $p-q\ge2$) is proved: $\pi^{C_2}_{p,q}(S^{p,q})\cong\mathbb Z\times\mathbb Z$. The first $\mathbb Z$ embeds because the class of the
  identity has an underlying class of infinite order and the reflection of one sign coordinate keeps the fixed-point class and inverts the underlying class
  (`EquivariantDegreeRow.lean`).
- The underlying map and the two equivariant suspensions are compared with TauCeti's suspension (`EquivariantUnderlying.lean`): the trivial suspension
  is TauCeti's up to the cube permutation `trivRot` (the new coordinate stands before the sign coordinates), the sign suspension (for $b\ge1$) up to the
  permutation `signPerm` of the sphere's coordinates (the new sign coordinate stands before the trivial ones, degree $(-1)^{p-q}$). The cube maps of
  $S^{(b+1)\sigma}$ and $S^{b\sigma}\wedge S^\sigma$ are nowhere antipodal, hence homotopic.

## 2026-12-17 — SO(n) in degree 29 at the prime 2

- `yang_2026_so_29` for $n\leq6$ and $15\leq n\leq27$ (the book leaves $7\leq n\leq14$ open); the window of the SO atlas reaches degree 29.

## 2026-12-17 — SU(3), SU(4), Sp(2) at the prime 2, degrees 24 to 36

- Oda (1978): the 2-primary components; the SU and Sp windows reach degree 36, and the Sp atlas gets the base `two_primary`.

## 2026-12-17 — SU(3), SU(4), Sp(2) in degrees 24, 25, 27

- Furukawa (1978): the integral groups, so $\operatorname{SO}(5)$ and $\operatorname{SO}(6)$ have their odd parts in degree 27 too. Degree 26 is left out: the printed groups
  lack summands that the bundle sequences force (erratum). Windows of the SU and Sp atlases reach degree 27.

## 2026-12-17 — SO(n) in degrees 27 and 28 at the prime 2

- Tables `yang_2026_so_27` and `yang_2026_so_28` (Yang et al., Theorems 12.1.1 and 13.1.1) for $3\leq n\leq27$; the window of the SO atlas reaches degree 28.
  $\pi_{28}(\operatorname{SO}(11))$ is undecided in the source (two groups): open entry. Kachi (1968, Shinshu), degrees 15 and 16, is read and agrees with the atlas.

## 2026-12-17 — The 3-primary components of the exceptional groups

- New base `three_primary` (completion at 3, like `two_primary`). The exceptional atlas has Kachi–Mimura's (1999) table for $G_2$, $F_4$, $E_6$, $E_7$, $E_8$ to degrees 36, 34, 34,
  33, 36, window to degree 36. The table prints 0 for $\pi_{11}(E_6:3)$ and $\pi_{15}(E_6:3)$, but both have rank 1: entered as $\mathbb{Z}_3$ with an erratum.
  Harper (1974), the splitting of $F_4$ at 3, is read at p. 58.

## 2026-12-17 — $E_6$, $E_7$, $E_8$ at the prime 2, and $\pi_{22}(F_4)$

- Rows 6, 7, 8 of the exceptional atlas hold the 2-primary components from Kachi (1968), to degrees 22, 25 and 28, and the first groups (Bott–Samelson) integrally.
  $\pi_{23}(E_7)$ is empty: the printed group has no free summand (erratum). $\pi_{22}(F_4)=\mathbb{Z}/27$: Kachi–Mimura (1999) decide the case Mimura left as
  $\mathbb{Z}/9$ or $\mathbb{Z}/27$.

## 2026-12-17 — SO(n) in degrees 24 to 26

- $\pi_i(\operatorname{SO}(n))$ in degree 23 integrally (the odd components added) and in degrees 24 and 25 integrally, degree 26 at the prime 2, from
  Yang et al. (2026), Theorems 9.1.1, 10.1.1, 11.1.1 and Propositions 8.6.1, 9.7.1, 10.8.1. The grid of $\operatorname{SO}$ now reaches $i=26$ and $n=27$
  (SPEC §13.34). The odd components of degree 26 are not in the book and stay open; so do degrees 27 to 29.
## 2026-12-17 — Property tests for exact sequences and Lean terms

- `tests/test_sequences_exact.py`: sequences that are exact by construction (random finitely generated abelian groups, the groups of a long exact
  sequence as extensions of its images), one group hidden. What `derived` forces is exactly the hidden group, what `says` claims is exactly what the
  neighbours allow, an exact sequence is never objected to, an added summand is an error. 16 example tests of `test_sequences.py` went; planted errors
  in `sequences.py` that the tests did not notice: 13 of 45 before, 8 of 45 after (5 of those equivalent mutants).
- `lean_terms.py` has contracts (`deal`: balanced, no Python syntax, closed arguments) and `tests/test_lean_terms.py` reads its text back with an evaluator of
  its own. A bug found on the way: `adams_m(a*b + c*d)` was rendered `adamsM (a * b) + (c * d)`, which Lean reads as `(adamsM (a * b)) + …`; no
  expression of the data has that shape, the generated Lean files do not change.

## 2026-12-17 — Ext tables over the Steenrod algebra and over ℂ, as generated data

- `data/ext/classical-2.json` (360 classes) and `data/ext/motivic-c-2.json` (732 classes, 372 of them killed by a power of τ), $t\le 60$, from
  `scripts/ext_motivic.py` (43 s): generators of Ext as a module over $\mathbb{F}_2[\tau]$ with the power of τ that kills them, products
  with $h_0,h_1,h_2$ and the names of Isaksen's Table 8 (arXiv 1407.8418v2) where the degree decides. Computed here, not copied; the tests compare
  with the minimal resolution of `ext_certificate.py`, with Isaksen–Wang–Xu Theorem 2.13 and with all 76 generators of Table 8. Not yet on the
  site or in `data/atlas.yaml`; `research/ext-pages-plan.md` P1.
- `lean/AtlasOfSpheres/DualSteenrodWeight.lean`: over ℂ the power of τ at every term of the coproduct is non-negative, for all monomials
  (the first step of the Lean trial over $\mathbb{F}_2[\tau]$, P4).
- Lean trial over $\mathbb{F}_2[\tau]$ (P4) done for $t\le 8$: the ℂ-motivic Steenrod algebra as a graded $\mathbb{F}_2[\tau]$-algebra
  with the module $\mathbb{F}_2[\tau]$ (`MotivicSteenrod.lean`), a weighted certificate (`scripts/ext_certificate_motivic.py`) whose check in the
  kernel gives a resolution (`MotivicResolution*.lean`), and `Ext^{s,t}` over ℂ read off the complex whose entries are powers of τ
  (`MotivicExt.lean`): free of the stated rank, except $\mathrm{Ext}^{3,8}=0$ and $\mathrm{Ext}^{4,8}\cong\mathbb{F}_2[\tau]/\tau$ (the class $h_1^4$
  killed by τ). The resolution is not minimal over $\mathbb{F}_2[\tau]$ (one unit term $\tau\,e_2$ in $d\,e_1$ from $C_4$ to $C_3$), so
  `TruncatedResolution.extEquiv` does not apply; the cohomology description (`extOf`) replaces it. Three standard axioms, no `sorry`.

## 2026-12-17 — The site ships its text font

- Noto Sans, with the signs of Noto Sans Math, comes with the site (`web/assets/fonts/`, 45 kB per file, SIL Open Font License) instead of the
  reader's system font: the same line breaks everywhere. GitHub's checks had failed since the morning because the home page was one line longer
  in the runner's font.

## 2026-12-17 — Faster site build and checks

- The site build takes 1 minute instead of about 4 to 6, with the same pages to the byte: the cells are worked out three times but the bundle is made
  once, the search over a family's parameters stops as soon as its condition cannot hold, the validator and the count for `/progress/`
  run beside the build, and the contracts are off in the process that builds (SPEC §15.4).
- The compressed copies use brotli 9 and zstd 12 instead of 11 and 19: 10 % larger, 30 times faster.
- `check.sh` without Lean takes under 3 minutes: the data are no longer checked three times over, a text of the atlas is parsed once
  per process, and the browser tests run in parallel.

## 2026-12-17 — An atlas of the exceptional groups, starting with G₂ and F₄

- $\pi_i(G_2)$ to degree 23 and $\pi_i(F_4)$ to degree 21 and in degree 23, from Mimura (1967), with later 2-primary groups of $G_2$ from Yang et al.
  (2026) (SPEC §13.37). They are tied to $\operatorname{SU}(3)$, $\operatorname{SO}(7)$, $\operatorname{SO}(9)$ and $S^6$ by maps and two exact sequences.
- Mimura left two extensions open in degree 23. $\pi_{23}(G_2)\cong\mathbb{Z}/4\oplus\mathbb{Z}/2$ is due to Miyauchi–Mukai–Ohara;
  $\pi_{23}(F_4)\cong\mathbb{Z}\oplus\mathbb{Z}/4$ is the atlas's own argument, found in no source at hand. Two misprints are recorded.
- The table pages of $\operatorname{SU}(n)$, $\operatorname{SO}(n)$ and $\operatorname{Sp}(n)$ were captioned as tables of spheres; they now show group against degree.

## 2026-12-17 — SO(n) up to degree 22

- 39 more groups of $\operatorname{SO}(n)$, $10\le n\le20$, in degrees 15 to 22: from Kachi–Mukai (1999, 2000), Hirato–Kachi–Mukai (2006) and Yang et al. (2026), with
  the odd components added by the atlas; $\pi_{15}(\operatorname{SO}(10))\cong\mathbb{Z}\oplus(\mathbb{Z}/2)^2$ is derived from Mimura's and Kervaire's groups. No
  cell up to degree 22 is empty any more.
- Corrected: $\pi_{22}(\operatorname{SO}(9))$ is twice as large as Mimura's table of 1967 has it. The mistake is recorded with a count of orders,
  with three mistakes in the tables of Kachi–Mukai.

## 2026-12-17 — No previews on hovering the console

- Resting the pointer on a console button no longer shows another atlas, base or view in the place of the grid, and the code for it is gone
  (Konrad: more distracting than useful). A click on an atlas still leads to the corresponding cell there. An atlas page loads half a
  megabyte less.

## 2026-12-17 — The stable groups SU, SO and Sp

- The atlases of the groups acting on spheres have a row $n=\infty$ (SPEC §13.36): the stable groups, with Bott's values.
- New maps: the inclusions $\pi_i(G(n))\to\pi_i(G)$, with their stable range, and the stable J-homomorphism
  $\pi_i(\operatorname{SO})\to\pi^s_i$ into the classical stable atlas, with Adams's theorems.
- In the data files (`/data/`) the index $n$ of these rows is the string `"inf"`, also in a cell's address.

## 2026-12-17 — A page on the progress

- `/progress/`, under About: each atlas has a goal (128 stems for the stable stems), and a bar shows how many of its groups are proved in Lean,
  wholly known, partly known or open, and how far there is no gap. Every group is a square on demand. SPEC §13.35.
- Today 89 of the 129 stable stems to 128 are wholly known, without a gap to 84; over all goals it is 2,591 of 10,098 groups.
- The bar of the stable stems is on the home page, and "What's new" starts with a graph of the statements proved in Lean.
- New data file `/data/progress.json`. After a new Lean proof, `scripts/lean_history.py` brings the graph up to date (a test asks for it).

## 2026-12-17 — Lean: Ext over the Steenrod algebra

- The dimension of $\operatorname{Ext}^{s,t}(\mathbb{F}_2,\mathbb{F}_2)$ over the Steenrod algebra at 2, the $E_2$ page of the classical Adams
  spectral sequence, is proved in Lean for $t\le18$ and all $s$ (`lean/AtlasOfSpheres/SteenrodExt.lean`, on the three standard axioms). It is
  the first computed table proved here: `scripts/ext_certificate.py` finds a minimal resolution, and Lean's kernel checks it.
- On the way: the dual Steenrod algebra as a bialgebra, its primitive elements (the sums of $\xi_1^{2^i}$), the Steenrod algebra with its
  Milnor basis, and a general theorem: a free complex that is exact up to degree $N$ gives Ext up to degree $N$.
- It is not yet connected to the atlas: the Adams spectral sequence is not formalized, so nothing follows about stable stems.

## 2026-12-17 — Three atlases of the groups acting on spheres

- $\pi_i(\operatorname{SU}(n))$, $\pi_i(\operatorname{SO}(n))$ and $\pi_i(\operatorname{Sp}(n))$ have atlases of their own (SPEC §13.34), under the
  heading "Groups acting on spheres": Bott's stable groups, the evaluation maps to the spheres with their exact sequences, the
  J-homomorphism, the spin coverings, and $\operatorname{SO}(4)$ and $\operatorname{SO}(8)$ as products.
- Their groups to degree 23, from the original papers: Bott, Kervaire (1960), Mimura–Toda (1964), Mimura (1967), and 2-primary components from
  Ôguchi (1964) and Yang et al. (2026). Every place of the fibre sequences that can be checked agrees. Four misprints are recorded.
- Proved in Lean: $\operatorname{SO}(n)\cong S^{n-1}\times\operatorname{SO}(n-1)$ for $n=2,4,8$ on homotopy groups, the maps
  $\operatorname{SU}(2)\to S^3$ and $\operatorname{Sp}(1)\to S^3$, $\pi_1(\operatorname{SO}(2))$, and eight values in degrees 2 and 3.
- The J-homomorphism with Adams's theorems on its stable image, and its definition in Lean. The validator now rejects a rule that calls a map
  one-to-one or onto where the two groups have no such map.
- A map between atlases may now exist for some cells only, and a direct sum may have summands in another atlas.

## 2026-12-17 — Exact sequences as data

- A long exact sequence between cells is an item of its own (`sequences`, SPEC §13.33). The validator checks every place whose three groups
  are known, the model fills a cell between zeros, and the drawer of an open cell says what its neighbours leave. Extensions are not chosen.
- First data: James's EHP sequence, integrally for odd spheres and at 2 for all. The classical unstable table agrees with it at every place
  where it can be checked.

## 2026-12-17 — Lean: the first motivic values

- The homotopy sheaves of $S^{1,1}=\mathbb{G}_m$ are proved in Lean over every field: $\pi_{0,0}=\mathbb{G}_m$, $\pi_{1,1}=\mathbb{Z}$, a point in
  $\pi_{b,b}$ for $b\ge2$, and $0$ off that line. 47 statements are proved now, and these four are the first motivic ones.
- The reason is that $\mathbb{G}_m$ is discrete, a sheaf and $\mathbb{A}^1$-invariant, so it is its own fibrant replacement; the rest is the
  computation of the invertible functions on $\mathbb{G}_m\times U$ for a reduced scheme $U$.

## 2026-12-17 — Lean: 25 more items have a statement

- 2,478 statements instead of 2,404; 83 items have none, 25 fewer. New are the stable $C_2$ groups completed at 2 or rationalized, the first
  stem with $\pi_{n+1,n}\mathbf{kq}$, the $\eta$-periodic groups over $\mathbb{R}$, and the bounds of open motivic values, as a mono or an
  epi of sheaves.
- New definitions: the very effective cover of a motivic spectrum, for $\mathbf{kq}$, and $\pi^s_m[1/n]$.

## 2026-12-17 — Lean: Freudenthal's suspension theorem

- $\pi_i(S^n)\to\pi^s_{i-n}$ is bijective for $i<2n-1$ and onto for $i=2n-1$: the two map rules `freudenthal_iso` and `freudenthal_edge` are
  proved in Lean, and with them $\pi^s_0\cong\mathbb{Z}$ and its rational version. 43 statements are proved now.
- The proof is new in three files (`SimplyConnectedCW.lean`, `FibreHomology.lean`, `Freudenthal.lean`). It studies the fibre of
  $S^n\to\Omega S^{n+1}$ by homology and needs neither a spectral sequence nor the route planned on 2026-12-16
  (`research/lean-next-steps.md` §5). Blakers–Massey stays open.

## 2026-12-17 — Search: complete Dataset entries, values in the stem titles, true dates

- Every schema.org Dataset has a description, a creator and a licence, also where a page only names the atlas it belongs to (Google
  reported 357 pages). The build fails if one lacks them.
- The title of a stem's page states the group where it is known integrally (89 of 128): "π₃ˢ = ℤ/24: 3rd stable homotopy group of spheres
  (3-stem)".
- The pages of spheres, stems and atlases give search engines the date of the newest result they show; pages of text give none. They had the
  build's date, which changed with every deploy.
- A link with a formula in its text is a link again (one on `/news/` showed its Markdown); the build fails if one is left as text.

## 2026-12-17 — v0.6.0: a consolidation, the first proofs over $C_2$, integral groups to stem 31

- The release of what stands below down to `v0.5.0`; the entry for readers is on `/news/`.

## 2026-12-16 — Page titles keep their hypotheses

- The titles search engines show were cut at the end of a clause to stay near 70 characters and could say something false
  ("Rationally, the stable stems vanish", without "in nonzero degree"; 2-primary groups without "at the prime 2"). A title now
  carries its item's whole statement, 75 titles changed, and the build fails if one does not.
- Accents ($\bar\sigma$, $\hat\pi$) and exponents without a Unicode form ($\pi^{C_2}$) are no longer lost in plain-text titles and labels.

## 2026-12-16 — The code taken apart and put in order: Python, JavaScript, Lean

- Nothing a reader sees changed: every page and data file is byte-identical, and the statements in Lean are the same (names, types and
  axioms compared with the state before).
- JavaScript: the site's generator is in modules under `web/site/` (it was one file of 3,100 lines), the browser's part in
  `web/assets/` (`app.js` had 1,650 lines), in prettier's format at 120 characters. The style sheet is written in nineteen parts
  (`web/assets/style/`), which the build joins. The head of a page names the modules it loads, so the
  grid is there sooner than before on a slow connection.
- Python: the validator's checks, the Lean renderer, the literature program and the bundle's build in smaller modules and functions;
  ruff checks more (simplifications, time zones, paths, the complexity of a function).
- Lean: no hand-written proof is longer than 100 lines (the longest had 545), no hand-written line longer than 100 characters.
- Mistakes found on the way and fixed: a selected cell without a value had no frame; the value `Z_p/0` hung the validator and the
  moderation's check, and `Z/0` passed it (a quotient by 0 is now reported); `frontier.py` compared rounded with unrounded scores, so that rounding decided between equally promising bases.

## 2026-12-16 — The documents consolidated, before v0.6.0

- The notes that are done are in `research/archive/` (the Lean milestones that replaced the placeholders, the K-theory sheaves, the Stacks
  comparison, going public). The changelog before `v0.4.0` has a file of its own.
- `lean/README.md` lists the Lean files; `STATUS.md` says in a table what each group of definitions rests on, instead of retelling SPEC §5.1.
- `TODO.md`: finished and outdated items out, the two search audits merged, a checklist for releases. `CLAUDE.md` describes the deploy as it is.
- `SECURITY.md` names the repository's private vulnerability reporting, which is on.

## 2026-12-16 — Lean: the first C₂ proofs, and the test for Freudenthal's theorem

- Seven statements over $C_2$ are proved, the first outside the classical atlases (39 in all): the fixed-point map
  $\pi^{C_2}_{a,b}(S^{p,q})\to\pi_{a-b}(S^{p-q})$ is bijective for $a<p$ and for $b=0$, onto for $a=p$, and
  $\pi^{C_2}_{s,w}\to\pi^s_{s-w}$ is bijective for $s<0$; three vanishing rules follow (`EquivariantRange.lean`).
- Behind them: restricting equivariant maps from $S^{(b+1)\sigma}$ to the equator $S^{b\sigma}$ is a fibration with fibre
  $\Omega^{b+1}$ of the underlying space, with its exact sequence (`EquivariantRestriction.lean`, `EquivariantFibration.lean`).
- Hatcher's Proposition 4K.1 for two open sets (`CartesianUpTo.lean`): the gluing step of Rezk's proofs of the theorems of
  Freudenthal and Blakers–Massey. Neither theorem is proved yet.

## 2026-12-16 — the site's frame in LCARS style

- Konrad, from a mock-up: an elbow with the site's name and a bar over every page, its counterpart at the foot, a result's key
  statement and facts on tinted panels with an edge in the colour of their theory, section headings with a cap and a line
  (SPEC §13.32).
- The menu has eleven entries: source tables are under References, conventions, data and what's new under About, submissions and expert
  votes under Contribute, each with a row of buttons. The footer keeps the version, the licences, Impressum and Privacy.
- "All data" beside "Download raw data"; the remaining square buttons (copy, close) are rounded like the others.

## 2026-12-16 — wild guesses agree with what is known

- Konrad found π₂₇(S⁴) guessed as ℤ/4⊕ℤ/8 beside "contains ℤ/1365". A wild guess looked only at the proved values at a prime of
  its own base. It now respects everything the atlas knows of the group: bounds, "nonzero", the rank, the 2-primary values of
  the separate base, exponent rules, proved suspensions. A value that does not fit is corrected prime by prime
  (π₂₇(S⁴): ℤ/8⊕ℤ/4⊕ℤ/9⊕ℤ/3⊕ℤ/5⊕ℤ/7⊕ℤ/13); where the known facts cannot be compared with a guess (sheaves, K-groups), there is
  none. The build stops on a contradiction (`web/lib/guess.mjs`). Display only: no value of the atlas changed.
- Layout: the header, the table on `/tables/` and the start page hold with wide system fonts too (GitHub's checks had failed on them).

## 2026-12-16 — The integral unstable groups of stems 23 to 31, and what is unknown over C₂

- The atlas had every primary part of $\pi_{n+k}(S^n)$ for $23\le k\le31$, but not the integral groups, so 242 cells of the classical
  unstable atlas and the étale cells behind them said "unknown" (Konrad's question about $\pi_{28}((S^5)^\wedge_\ell)$). Two tables now hold
  the sums (234 groups; $n=2$ follows by the Hopf fibration). The same sum gives the 63 groups of stems 20 to 22 as Mimura and Toda
  print them (`tests/test_integral_assembly.py`). The étale table now reaches to stem 32.
- The table of $C_2$-stable stems goes to Milnor–Witt stem 12 (it stopped at 7, the last column with many values), and the sentence above
  every table says how many of its groups have no value.
- In the ℚ view a cell with a $p$-complete and a rational value shows the rational one.

## 2026-12-16 — Python 3.14, and a faster build

- Python 3.14 here and in CI. 3.13 stays supported: the server builds and serves the site with Debian's Python 3.13. Both write the same files.
- Each expression and each group of the data is parsed once and not again for every cell; the build of the browser data needs about half the
  processor time it needed before.

## 2026-12-16 — Code scanning: tags, links and backslashes

- The places that GitHub's code scanning marks are rewritten: HTML is turned into text by a scan instead of by repeated replacement, the links of
  the lookup only lead to this site, and a backslash in a cited URL is escaped.

## 2026-12-16 — No more "placeholders" on the site, a light/dark switch, one shape of button

- Every Lean statement is on definitions since v0.5.0, so the site no longer counts placeholders (Konrad): the section, the two cards, the
  column on `/lean/` and the line on every item page are gone. What the project defines itself, and that its agreement with the
  literature is in general not proved, stands under "What the names mean". The build stops if a notion is ever only an axiom again.
- A button in the header switches between light and dark; without it the site follows the system, as before. The choice stays in the browser.
- The atlases' plates and the console's other buttons have the same rounding (they were rectangular and pill-shaped).

## 2026-12-16 — Proved in Lean and proved in the literature told apart in the grids

- The status filter has "proved in Lean" and "proved in the literature, not in Lean here" as two choices (Konrad); `?status=lean`,
  `?status=literature`, and `?status=proved` for both, so older links keep their meaning.
- A cell proved in Lean says "Lean" in place of the ✓ and is tinted, also when the grid is zoomed out; it had a small ∎ after the ✓.

## 2026-12-16 — The code is under the Apache License 2.0

- All code of the repository (site, scripts, service, Lean) moves from MIT to Apache 2.0 (Konrad), the licence of mathlib and
  TauCeti, so that Lean files can be reused there without a change of licence. The data stay under CC BY 4.0, and what
  one adds to the data is still dedicated under CC0 1.0.
- What was published under MIT before, `v0.5.0` included, stays available under MIT.

## 2026-12-16 — Lean: clean-up, about 2,800 lines fewer

- What mathlib and TauCeti already have is taken from there: the homotopy fibre, homotopy equivalences, square classes, duals of
  complexes. Milnor K-theory is an instance of the general theory of unramified sheaves, no longer a second construction. The
  homotopy groups of motivic spaces are taken at the base point of one fibrant replacement.
- The definitions changed on the way (`KM`, `GWtilde`, the duality of complexes, the homotopy fibre, the motivic homotopy
  groups) were compared with the former ones. No statement of the atlas changed its meaning.
- General lemmas are prepared for mathlib and TauCeti in `ForMathlib/` and `ForTauCeti/` (`research/lean-upstream.md`); nothing was
  sent there.

## 2026-12-16 — Lean: $\mathbb{G}_m$ is the sheaf of units itself

- `GmSheaf` is now the restriction of TauCeti's sheaf $\mathbb{G}_m$ to smooth schemes, without sheafification: its sections over $U$
  are the units of $U$ by definition, over $\mathrm{Spec}\,k$ they are $k^\times$. Proved for it: the inclusion of the smooth $S$-schemes
  into all $S$-schemes is continuous for the Nisnevich topologies.
- The former definition is kept as `GmSheafified`, and the two are proved isomorphic by the sheafification map, so the atlas
  statements about $\mathbb{G}_m$ mean the same as before.

## 2026-12-16 — Long pages folded: one line per item

- `/dissent/`, `/refs/`, `/notes/` and `/maps/` show one line per item, which opens on a click (Konrad; SPEC §13.31). At 1,280 px `/dissent/`
  is 5 screens long (formerly 59), `/refs/` 14 (50), `/notes/` 5 (34), `/maps/` 6 (30). All addresses stay and open their item, without
  JavaScript too; "Open all" opens a whole page, and printing does so by itself.
- On a wide screen the sections of `/dissent/`, `/notes/` and `/maps/` stay in view beside the text. The map rules on `/maps/` are listed by map.

## 2026-12-16 — Every atlas has a sign: rails and board

- Konrad chose "Rails + board" from the directions drawn for the layout review (SPEC §13.30). An atlas's sign has three bars for motivic, two for
  $C_2$, one for classical, dots for étale; unbroken for stable, in pieces for unstable, with one gap for η inverted. It stands beside the atlas's
  name across the site, and as rails around the heading of its explorer pages. The console's atlas buttons became a board: theories
  from left to right, unstable over stable, with the maps between neighbours as arrows.
- The colours of the theories are new (blue, plum, red, slate): the old ones were hard to tell apart and close to status colours. They are on
  the bars only. The key is on `/conventions/`.

## 2026-12-16 — Tables: columns of short words are no longer squeezed

- A column of short words beside one of prose shrank to a few letters ("spaces (integral)" on four lines on `/open/classical-unstable/`,
  "Classical, unstable" on fourteen in a family's table): since 2026-12-06 cells may break anywhere, so the browser took one letter as a
  column's least width. The build now gives every column of a `.tablewrap` table a width from its own content
  (`web/lib/tables.mjs`, SPEC §13.23): one line for short columns, the rest where it saves the most lines. Of 484 tables, 189 had
  a broken column at 1,280 px and 344 at 390 px; 10 and 34 are left (long URLs, Lean names, values of many summands).
- On a phone the first column and the caption stay in view while a table scrolls, and seven table pages no longer scroll sideways as a
  whole; on paper wide tables are set smaller (`/tables/`: 8 sheets, formerly 40).

## 2026-12-16 — v0.5.0: every Lean statement on definitions, and new stable stems

- Release `v0.5.0` (Konrad), still a preview: no DOI, addresses may change. `CITATION.cff`, `package.json`,
  `pyproject.toml` and `lean/lakefile.toml` say 0.5.0; `/news/` announces the main changes since v0.4.0, all below: no
  placeholder is left in Lean, the stable stems 70, 71, 84, 87 and 90 are determined and 40 is corrected, the rational
  $C_2$-stems are complete, and $\pi_{15,8}$ is entered as the atlas's own conclusion.

## 2026-12-16 — The fixed point map on the line $s=2w$

- The map rule `fixed_points_split` claimed a splitting for $s\geq2w$ on Dugger–Isaksen's sentence. It now has the proved region
  $s>2w$; Crabb (1980) states the same strict range.
- On $s=2w$ there are two new rules: `fixed_points_onto_2w` (onto, every $w$) and `fixed_points_split_2w` (split for
  $0\leq w\leq30$), the second elementary for $w\leq7$ and the atlas's own derivation for $8\leq w\leq30$, stated by no source read and only partly
  checked by a second reader.
- The Dissent entry `dugger_isaksen_2017_split_citation` is narrowed to $w\geq31$.

## 2026-12-16 — The stem $\pi_{15,8}$ determined, $C_2$-equivariant and over $\mathbb{R}$

- New entries `c2_stable_pi_15_8` and `motivic_stable_pi_15_8_r`, the atlas's own conclusion, stated by no
  source read: the 2-completed group is $\mathbb{Z}/64\oplus(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^2$, and $\rho_{15}$ has order $64$.
- The Dissent entry `gi_bi_two_extension_stem_15_coweight_7` is resolved: Mahowald's table of 1967 has an extension split there
  that does not split.

## 2026-12-16 — Lean: the spectrum $\mathbf{KQ}$ is a definition, no placeholder is left (milestone 5, packages 5.4 and 5.5)

- `KQ` is the hermitian K-theory spectrum over every base: Grothendieck–Witt spaces of complexes of free modules, with the
  product with the Bott element as structure map. That it is the $\mathbf{KQ}$ of the literature is argued in the file, not proved.
- `PiF0KQ`, the last axiom of our own, is now $\pi_{s,w}$ of the effective cover of `KQ`. Every statement of the atlas
  is written on definitions built on mathlib and TauCeti; the five milestones are done. No further statement is proved by this.

## 2026-12-15 — Lean: the effective cover of a motivic spectrum (milestone 5, package 5.5 without its last step)

- `MotSpectrumOn.effectiveCover` defines $f_0E$ for every motivic spectrum $E$ over every base, by the small object argument.
  That it is the effective cover of the slice filtration is argued in the file, not proved.
- The last placeholder, `PiF0KQ`, stays until the spectrum $\mathbf{KQ}$ is defined (5.4).

## 2026-12-15 — Lean: the stable complex and $C_2$-realizations are definitions (milestones 4 and 5, packages 4.7 and 5.3)

- `complex_stable` and `c2_stable_realization` are the maps induced on complex points, on the colimit along the
  $\mathbb{P}^1$-suspension; that they commute with the suspensions is proved. Their 5 map rules need no placeholder (none is
  proved), and the axiom `AtlasMap` is removed: no atlas map is a placeholder any more.
- The colimit of the $C_2$-stems now starts at a multiple of the regular representation, like the motivic one (the same
  group).

## 2026-12-15 — $C_2$-stems: the two infinite lines; motivic Hopf maps on small spheres

- The rational $C_2$-stems are now complete: $\mathbb{Q}$ on the lines $s=w$ and $s=0$, $w$ even, $\mathbb{Q}^2$ where they meet, and
  $0$ elsewhere (Greenlees–Quigley; three families). A note describes the stems modulo nilpotent elements
  (Belmont–Xu–Zhang, `c2_stems_modulo_nilpotents`).
- New note `unstable_null_hopf_relations`: $\eta h=0$ and $\eta\nu=0$ already hold on small spheres over
  $\operatorname{Spec}\mathbb{Z}$, with the nonzero Toda brackets that follow (Dong, three papers).
- Two misprints recorded, both resolved: `bxz_2022_theorem_1_3_index`, `dong_2025_corollary_3_8_diagonal`.

## 2026-12-15 — Dissent: 13 entries settled, a wrong cell over finite fields corrected

- Corrected: $\pi_{-1,-2}\mathbb{1}[1/p]$ over $\mathbb{F}_q$ is $\mathbb{Z}/(q^2-1)$, not $0$ as Ormsby–Østvær §8.10 prints
  (new entry `ormsby_ostvaer_2014_finite_field_weight_minus_two`).
- New values: $\pi_{-2,-i-1}(\mathbb{1}^\wedge_2)=\mathbb{Z}/w_i$ over $p$-adic fields (`ormsby_padic_stem_minus_two`), and the order
  of $\pi_{-1,-i}$; seven 3-primary groups from Toda 2003 where his table and theorems differ. The degree of
  $\mathbb{A}^2\smallsetminus0$ stabilizes isomorphically over every perfect field.
- Entered as the atlas's own conclusions, stated by no source read: the 3-part $(\mathbb{Z}/3)^3$ of $\pi_{65}(S^9)$, where Toda's
  table and theorem lack a summand (new entry `toda_2003_cell_9_56`), and $\pi^{C_2}_{15,12}$, $\pi^{C_2}_{16,12}$,
  $\pi^{C_2}_{17,12}$, from Mahowald's table of 1967 (`c2_stable_pi_15_12` and its neighbours).
- Resolved: `oda_1977_pi_39_s_6`, `yigit_2021_pi_2_sigma_s_4sigma`, `abh_2023_thm_7_2_2_range`,
  `abh_2023_thm_7_2_2_part_2_even_d`, `abh_survey_c_times_indices`, `aww_conjecture_5_2_10_subscript`, `toda_1956_appendix_ii`,
  `bachmann_2021_example_1_2_positive_characteristic`, `ormsby_padic_copy_of_hz`, `gi_2024_two_extensions_stems_15_17`, the three
  entries on Toda 2003; narrowed: `dugger_isaksen_2017_split_citation`, `gi_bi_two_extension_stem_15_coweight_7`,
  `abh_survey_bijectivity_claim`.
- The atlas's 745 2-primary unstable values in the range of Baer's tables (arXiv 2609.23984) agree with his bounds.

## 2026-12-15 — Stable stems 70, 71, 84, 87 and 90 determined, 40 corrected

- The published machine computation of Lin, Wang and Xu decides the Adams differentials that Isaksen–Wang–Xu left open:
  $\pi^s_{70}$ and $\pi^s_{71}$ have the values Burklund–Isaksen–Xu announced, $\pi^s_{84}=(\mathbb{Z}/2)^5\oplus(\mathbb{Z}/3)^2$,
  $\pi^s_{90}=(\mathbb{Z}/2)^3\oplus\mathbb{Z}/8\oplus\mathbb{Z}/3$; $\pi^s_{85}$ is down to two alternatives. $\pi^s_{87}$ is from the
  2023 paper, which also narrows $\pi^s_{86}$.
- $\pi^s_{40}$ has the value of the 2023 paper, $(\mathbb{Z}/2)^5\oplus\mathbb{Z}/4\oplus\mathbb{Z}/3$ (the 2020 survey has one $\mathbb{Z}/2$ less).
- Three Dissent entries are resolved: `iwx_stem_40_two_versions`, `iwx_stem_85_alternatives`, `iwx_2023_stems_70_71`.

## 2026-12-15 — Lean: the unstable complex and real realizations are definitions (milestone 4, packages 4.5 and 4.6)

- `RealizationMaps.lean`: `complex_unstable` and `real_unstable` are the maps induced on complex points, and on the fixed
  points of complex conjugation, so their 9 map rules need no placeholder (none is proved). `AtlasMap` is left for the two
  stable realizations.
- Proved on the way: the presheaf of equivariant maps on the points of schemes is motivically fibrant; the points of
  `𝔾ₘ` over a field are its units; the sections over a field of a Nisnevich sheafification are those of the presheaf.

## 2026-12-15 — Lean: the sheaves over ℤ_(r) are definitions, a criterion for motivic fibrancy (packages 5.1 and 4.5a)

- `GWSmOverRing` and `WittSheafSmOverRing` are the Nisnevich sheaves of the Grothendieck–Witt and Witt groups of symmetric
  complexes of vector bundles, so the two statements over ℤ_(r) need no placeholder (neither is proved).
- `MotivicFibrantCriterion.lean`: a presheaf of Kan complexes with descent for the empty scheme, the distinguished
  squares and `𝔸¹` lifts against the generating maps (proved; `MappingPath.lean`, `MappingObject.lean`).

## 2026-12-15 — Lean: the η-periodic sheaves are a definition (milestone 5, package 5.2)

- `EtaMotivic.lean`: multiplication by `η` on the motivic homotopy presheaves, proved to be natural and to commute with
  the suspension; `EtaPeriodicPi` is a colimit along both, so its 4 statements need no placeholder for it (none is
  proved). `KanPiComm.lean`: `π_n` of a Kan complex is commutative for `n ≥ 2`.

## 2026-12-15 — Lean: the completed spheres are a definition (milestone 4, package 4.1)

- `BousfieldKan.lean`: the Bousfield–Kan completion of a simplicial set; `EtalePi` and the map `completion` are
  definitions, so the two statements of the étale atlas need no placeholder (neither is proved).
- `research/archive/lean-milestone-4-work-packages.md`: the plan for the realizations.
- The motivic site `SmFtSite` has only separated schemes (Konrad): smooth, separated, of finite type, as in Asok–Fasel.
  The realizations need the complex points to be a Hausdorff space.
- `NisnevichHomotopy.lean`: the double mapping cylinder of a topological Nisnevich square is homotopy equivalent to the
  base. `ComplexPoints.lean`: for a distinguished square of the motivic site this holds on complex and on real points
  (packages 4.3 and 4.4, proved).

## 2026-12-15 — Lean: `GWSheaf`, `KSpSheaf`, `TprimeSheaf`, `FSheaf` are definitions (milestone 3, packages 3.3–3.5)

- `HomotopyFibrePi.lean`, `GrothendieckWittHigher.lean`: `GW^{[j]}_n(X)` for `n ≥ 2` functorial and small, its Nisnevich
  sheaf, and `gwSheaf S j n` for all integers `j`, `n`. `AsokFaselSheaves.lean`: `𝐓'_{2n+2}` and `𝐅_{2n+1}` as the cokernels
  by which Asok and Fasel define them. The four axioms are gone from `Core.lean`; the 9 statements that used them now speak
  about definitions (none is proved by this). Not proved and stated as Props: `GW1Comparison`, `GW00EqGWSm`.
- `DualQuasiIso.lean`: the shifted dual of a quasi-isomorphism of bounded complexes of vector bundles is one, on every
  scheme (`dualPreservesQuasiIso`), the axiom of Schlichting's Definition 1.37 that was still a Prop.

## 2026-12-15 — Lean: the Grothendieck–Witt space and the sheaf `GW_1` (milestone 3, package 3.3)

- `WaldhausenS.lean`, `HermitianR.lean`, `GrothendieckWittSpace.lean`, `GrothendieckWittSpaceFunctor.lean`:
  Waldhausen's `wS•`, the hermitian `(wR•)_h`, the map between them and its homotopy fibre (Schlichting,
  arXiv:1209.0848v3, §4.1–4.4), with the action of exact form functors.
- `SimplicialCategoryPi.lean`, `GrothendieckWittDeloop.lean`, `GrothendieckWittOne.lean`: `GW^{[j]}_1(X)`, defined as
  `π_2` of the next space of Schlichting's spectrum (decision of 2026-12-15), functorial, small, with its Nisnevich
  sheaf. That it is `π_1` of the Grothendieck–Witt space when `2` is invertible is a Prop (`GW1Comparison`), neither
  proved nor assumed.

## 2026-12-15 — Lean: Grothendieck–Witt and Witt sheaves in degrees ≤ 0 (milestone 3, packages 3.1 and 3.2)

- `ComplexDuality.lean`, `VectorBundleDuality.lean`: the shifted dualities `[-, 𝒪_X[j]]` of complexes, for vector
  bundles, compatible with pullback. `VectorBundleQuasiIso.lean`: pullback preserves quasi-isomorphisms of bounded
  complexes of vector bundles. That the dual does was still a Prop (`DualPreservesQuasiIso`; proved later that day).
- `GrothendieckWitt.lean` to `GrothendieckWittSheaf.lean`: `GW^{[j]}_0(X)` and `W^{[j]}(X)` by generators and
  relations (Schlichting, arXiv:1209.0848v3, Definition 1.39), functorial along exact form functors and pullback,
  small, and their Nisnevich sheaves on `Sm/S`; `gwSheafNonpos S j n` for `n ≤ 0`, with negative degrees defined as
  Witt sheaves. Removes no placeholder yet: `GWSheaf` also needs the higher groups (package 3.3). The test that
  `𝐆𝐖^0_0` is `GWSm` is a Prop (`GW00EqGWSm`).

## 2026-12-15 — Lean: vector bundles on a scheme and their K-groups

- `VectorBundleExact.lean` (step 1 of milestone 3, without the sheaf): the finite locally free sheaves as an exact
  category, pullback exact along every morphism, `VectorBundleK n X` and the presheaf of `K_{n+1}`. Removes no
  placeholder yet.
- `VectorBundleSheaf.lean` (the rest of step 1): the vector bundles on a scheme are essentially small, and
  `vectorBundleKSheaf S n` is the Nisnevich sheaf of `K_{n+1}` on the smooth `S`-schemes.

## 2026-12-14 — Lean: (B5) proved; the K-theory sheaves on all morphisms are definitions (milestone 2)

- `MorelTransversalModel.lean`: the axiom (B5) holds for Milnor–Witt and Milnor K-theory over every field
  (`milnorWittResidueTheory_B5`, `milnorResidueTheory_B5`). The route is ours and avoids Gabber's presentation
  lemma: a power series model `κ⟦t⟧⟦X⟧` of a regular local ring of dimension two and Weierstrass preparation
  (`MorelCompletionB5.lean`), with substitution of entries and purity for symbols (`MorelSymbols.lean`,
  `MorelSymbolTheories.lean`).
- `SmKTheory.lean`: `KMWSm`, `KMSm`, `GWSm`, `WittSheafSm` over a perfect field are real definitions; 17
  statements lose these placeholders. The two statements over ℤ_(r) keep placeholders, now named `GWSmOverRing` and
  `WittSheafSmOverRing`.
- `lakefile.toml`: `allowNonModules`. Without it Lake repeated one import warning millions of times and aborted with a
  stack overflow once the import graph grew.

## 2026-12-14 — Lean: Morel's Theorem 1.46, (A4) from the axiom (B5); milestone 1 is through

- `MorelTheorem146.lean`: for a theory with residues satisfying (HA), (B5) over `k₀` implies (A4) over `k₀`
  (`ResidueTheory.a4_of_B5`), for every field `k₀`. **Asks less than Morel:** Lemma 1.43, (B4) and infinite residue
  fields are not used; the arrangement of the argument is ours.
- `MorelSheafSmKTheory.lean`: `KMWSm' k n`, `KMSm' k n` on all smooth schemes over a perfect field, as functions of
  the unproved axiom (B5) alone, and `KMWSmOfA4`, `KMSmOfA4` from (A4) alone; on the flat morphisms they are `KMW k n` and `KM k n`. The placeholders `KMWSm`,
  `KMSm` stay.

## 2026-12-14 — Lean: Morel's Lemmas 1.38 to 1.40, and 1.43 for the local ring of the affine line

- `MorelAffineLine.lean`, `MorelAffineLocal.lean`, for every theory with residues satisfying (HA) and (B4): the
  diagram (1.3), Lemma 1.39, Corollary 1.40 (`affineLine_H2Equiv`) and the surjectivity of Lemma 1.43 for
  `O[T]_q`, `O` a discrete valuation ring. **Narrower than the manuscript:** the divisor `y₀` must be unramified
  over `O` (its proof needs this). `MorelSpecializationAxiom.lean`: axiom (A3) (Lemma 1.38) for Milnor–Witt and
  Milnor K-theory; for a general theory (A3)(i) only at ramification index one.

## 2026-12-14 — Lean: étale coordinates at a regular point with separable residue field

- `MorelEtaleCoordinates.lean` (the commutative algebra behind Morel's Lemma 1.47; the argument is ours): a local ring
  essentially of finite type over `k₀` with separably generated residue field `κ` has an essentially étale local
  extension `A'` with the same residue field that contains `κ`, and for `A` regular a regular system of parameters
  makes `A'` essentially étale over `κ[T₁, …, T_d]_(T)`. Lemma 1.47 itself and (A4) are not proved.

## 2026-12-14 — Lean: Morel's unramified sheaf on all morphisms (Lemma 1.12)

- `UnramifiedDatum.sheafSm` is the abelian Nisnevich sheaf on all smooth schemes over a perfect field of a datum with
  (A4), and `restrictFlatSheafSmIso` identifies its restriction to the flat morphisms with `UnramifiedTheory.sheaf`
  (`MorelRestriction.lean`, `MorelPullback.lean`, `MorelSheafSm.lean`). No datum for Milnor or Milnor–Witt K-theory
  exists yet (it needs (A4)), so `KMSm` and `KMWSm` stay placeholders. The uniqueness in Lemma 1.12 is not formalized.

## 2026-12-14 — Lean: Morel's axiom (B4) for Milnor–Witt and Milnor K-theory (Theorem 2.27)

- `MorelB4.lean` states (B4) as `ResidueTheory.B4`; `MilnorWittB4.lean` proves `milnorWittResidueTheory.B4` and
  `milnorResidueTheory.B4`, over every field and discrete valuation. `MorelB4Generation.lean` is Lemma 2.28,
  `MorelB4Reduction.lean` the reduction to infinite residue fields.

## 2026-12-14 — Lean: Morel's Lemma 1.13, the restriction does not depend on the flag

- `MorelDivisor.lean`: the restriction of unramified classes to a smooth divisor of a regular local ring, and the
  two consequences of (A4): it is unramified on the divisor, and two flags of length two with the same end agree.
- `MorelFlag.lean`: for a regular local ring of any dimension, essentially of finite type over a perfect field,
  the restriction along the flag of a regular system of parameters down to a residue field does not depend on the
  parameters (`UnramifiedDatum.flag_eq_flag`). The base field is perfect; for an imperfect one the localizations
  used have inseparable residue fields, where (A4) is not asked.

## 2026-12-14 — Lean: Morel's datum with specializations (Definition 1.9)

- `MorelSpecializationDatum.lean`: `SpecializationTheory` ((D1) to (D3), (A3)), the axiom (A4) as
  `SpecializationTheory.A4At` and `A4 k`, and `UnramifiedDatum k`, which carries `A4 k`. (D3) for a theory with
  residues; its (A3) is stated (`SpecializationCommutes`, `SpecializationOfConstants`), not proved. (A4) is asked
  only of rings essentially smooth over `k` with residue field separable over `k`.
- `MorelSpecializationSections.lean`: unramified sections have values at the points of codimension one, for any
  such theory.

## 2026-12-14 — Lean: Morel's complex of a local ring of dimension two

- `MorelLocalComplex.lean`: the points of codimension one of a domain with their valuations, $M(A)$, $H^1_y$,
  $H^2_z$, the exact sequence (1.5) and the map (1.7). The surjectivity of Lemma 1.43 and the axiom (B5) are
  stated as `ResidueTheory.Lemma143` and `ResidueTheory.B5`, not proved. Two readings of ours: (B5) takes for
  $\pi$ a generator of the prime of $y_0$ in $A$ (not any uniformizer of $\mathcal{O}_{X,y_0}$), and both are
  asked only of rings whose residue field is separable over $k$.

## 2026-12-14 — Lean: (HA) for Milnor–Witt K-theory (Morel's Theorem 2.24)

- $0\to K^{MW}_n(F)\to K^{MW}_n(F(T))\to\bigoplus_PK^{MW}_{n-1}(F[T]/P)\to0$ is exact and
  $\partial_{(T)}([T]\alpha)=\alpha$, for every field and every integer $n$: `milnorWittResidueTheory.HA`
  (`MilnorWittFiltration.lean`, `MilnorWittExactSequence.lean`). Axiom (B4) (Theorem 2.27) is still open.

## 2026-12-14 — Lean: Milnor's exact sequence for $F(T)$; (HA) for Milnor K-theory

- $0\to K^M_n(F)\to K^M_n(F(T))\to\bigoplus_PK^M_{n-1}(F[T]/P)\to0$ is exact, for TauCeti's `MilnorK`
  (`MilnorExactSequence.lean`), and Milnor K-theory satisfies Morel's axiom (HA)
  (`MilnorExactSequenceHA.lean`).

## 2026-12-14 — Lean: Morel's graded data with residues (axioms (B0) to (B3), Lemmas 1.36 and 1.37)

- `ResidueTheory` (`MorelDatum.lean`): a functor from fields to graded groups with $\langle u\rangle$, $[u]$ and
  residues. Proved: each degree with the classes of residue zero is an `UnramifiedTheory` (Lemma 1.36), and on
  unramified classes $\partial([\pi]\alpha)$ does not depend on $\pi$ (Lemma 1.37). Milnor–Witt and Milnor K-theory
  are instances.
- (B2) carries the factor $-\langle-1\rangle$ of Morel's Proposition 2.17 (2), which the printed axiom lacks.

## 2026-12-14 — Correction: the naive monoid in $[\mathbb{P}^1,\mathbb{P}^1]$ over an algebraically closed field

- `pi_2_1_of_s_2_1_alg_closed` said, after Cazanave's Example 3.12(1), that the monoid of pointed naive classes is
  $\mathbb{N}\times k^\times$. In degree 0 it has one element, not $k^\times$. The value $\mathbb{Z}\oplus\mathbb{G}_m$ is
  unchanged. Erratum `cazanave_2012_corollary_3_11_degree_zero`.

## 2026-12-14 — Lean: $\widetilde{\mathrm{GW}}(k)$ is a definition

- `GWtilde k` (`GWtilde.lean`) is no longer a placeholder: the fibre product
  $\mathrm{GW}(k)\times_{k^\times/k^{\times2}}k^\times$ over the discriminant, for a field of any characteristic,
  with $\mathrm{GW}(k)=K^{MW}_0(k)$. Proved: the discriminant $\langle a\rangle\mapsto a$; the exact sequence
  $0\to k^\times/\{\pm1\}\to\widetilde{\mathrm{GW}}(k)\to\mathrm{GW}(k)\to0$; and
  $\widetilde{\mathrm{GW}}(k)\cong\mathbb{Z}\times k^\times$ if every unit is a square. The statement of
  `pi_2_1_of_s_2_1_sections` no longer rests on a placeholder; it is not proved.

## 2026-12-14 — Lean: "finite cohomological dimension and level at most 4" is a definition

- `FiniteCdLevelFour k` (`Core.lean`) is no longer a placeholder: $-1$ is a sum of four squares in $k$, and the
  cohomological dimension of the absolute Galois group of $k$ (TauCeti, over all primes) is finite. Ormsby–Röndigs
  write $\operatorname{cd}k$ without defining it; this reading is ours. Proved (`FieldHypotheses.lean`): it holds
  for separably closed fields and $\mathbb{C}$ (with $\operatorname{cd}=0$), and fails for $\mathbb{R}$ and
  $\mathbb{Q}$.

## 2026-12-14 — Lean: "contains a quadratically closed subfield" is a definition

- `ContainsQuadClosedSubfield k` (`Core.lean`) is no longer a placeholder: a subfield of $k$ in which every element
  is a square. Proved (`FieldHypotheses.lean`): it passes to field extensions, holds for algebraically closed fields
  and $\mathbb{C}$, and fails for $\mathbb{R}$ and $\mathbb{Q}$. The statement of `aww_z24_line` no longer rests on a
  placeholder; it is not proved.

## 2026-12-14 — Lean: Quillen's K-groups of an exact category and of a ring

- `QuillenK E n` (`QuillenK.lean`): $K_n(E)=\pi_{n+1}(BQ(E),[0])$ on TauCeti's Q-construction, with the map of
  an exact functor, functoriality, and the invariance under natural isomorphisms. The first step toward
  `GWSheaf`; decided with Konrad that the Q-construction and hermitian K-theory are defined, not assumed as
  axioms.
- `KRing R n` (`KRing.lean`): the K-groups of a ring, and `KRing.functor n`, $K_{n+1}$ as a functor on the
  commutative rings by extension of scalars.

## 2026-12-14 — Lean: the map from Milnor–Witt to Milnor K-theory, as rings and as sheaves

- `kmwToKM k n : KMW k n ⟶ KM k n` (`MilnorWittComparison.lean`): the map of unramified sheaves on the smooth
  $k$-schemes with flat morphisms, for every integer $n$; over $\operatorname{Spec}k$ it is
  $K^{MW}_n(k)\to K^M_n(k)$, surjective with kernel $\eta K^{MW}_{n+1}(k)$.
- Morel's Remark 2.2 for every commutative ring (`MilnorWittToMilnor.lean`): `toMilnor`, $[a]\mapsto\{a\}$ and
  $\eta\mapsto0$, is surjective and its kernel is generated by $\eta$; it carries Morel's residue at a discrete
  valuation to the residue of Milnor K-theory.
- The grading (`MilnorWittGrading.lean`): $K^{MW}_*(R)$ is the direct sum of the groups $K^{MW}_n(R)$, and the
  residue lowers the degree by one.
- Not proved: that the map of sheaves is an epimorphism with kernel $\eta\,\mathbf{K}^{MW}_{n+1}$.

## 2026-12-11 — Fasel's second e-mail: Theorem 7.2.2(3) holds at $d=3$, and the first stem of $(\mathbb{P}^1)^{\wedge2}$

- The erratum on Asok–Bachmann–Hopkins' Theorem 7.2.2(3) is narrowed from $d=2,3$ to $d=2$: by personal
  communication (Jean Fasel, 11 December) the form holds at $d=3$, as Asok–Fasel–Williams prove on
  $(\mathbb{P}^1)^{\wedge3}$; the cells at $r>0$ follow by contraction (not entered yet).
- New family `fasel_first_stem_p1_wedge_2`, announced: $\pi_{3+r,r}((\mathbb{P}^1)^{\wedge2})\cong\KMW_{4-r}\oplus\pi_{2+r,r}(\mathbb{A}^2\smallsetminus0)$,
  stated without proof in the same e-mail; the first value of the atlas that rests on a personal communication
  alone (Konrad, 2026-12-11). It is one suspension below the sphere of (3) at $d=2$, whose cells stay open.
- Vocabulary: the cell symbol $\pi_{a,b}(S^{p,q})$ of the motivic unstable atlas.

## 2026-12-11 — Lean: the sheaf of Milnor symbols, and why it is not $\mathbf{K}^M$ over $\mathbb{F}_2$

- `MilnorSymbols.lean` (non-generated, no `sorry`, standard axioms): `KMSymbols k n`, the Nisnevich sheaf of
  $U\mapsto K^M_n(\Gamma(U,\mathcal{O}_U))$ on smooth $k$-schemes, with TauCeti's Milnor K-theory of rings. In
  degree 0 it is the constant sheaf $\mathbb{Z}$, in degree 1 it is $\mathbb{G}_m$ (proved). It does not replace
  the placeholder `KM`.
- Proved on rings: a local ring with residue field $\mathbb{F}_2$ has no Steinberg pairs, so its Milnor K-theory
  is the tensor algebra of its units; near an $\mathbb{F}_2$-point the symbol $\{a,a\}$ of a unit with non-zero
  derivative is not zero in $K^M_2$, while it vanishes in $K^M_2$ of the function field (instance:
  $\{1+t,1+t\}$ on the affine line over $\mathbb{F}_2$). So the sheaf of symbols, the Milnor K-sheaf of the
  literature over infinite fields, is not the unramified sheaf over $\mathbb{F}_2$.
- Decided with it (Konrad): `KM` will be Morel's unramified sheaf, joined to the sheaf of symbols by a comparison
  theorem; the order is in `research/archive/lean-k-theory-sheaves.md` §4.
- The first layer of that sheaf, `MilnorUnramified.lean` (non-generated, no `sorry`, standard axioms): the
  unramified Milnor K-groups of an integral scheme, the classes of $K^M_n$ of the function field with residue zero
  at every point whose local ring is a discrete valuation ring, and the map into them from the symbols of global
  units; their restriction along dominant morphisms that send such points to points whose local ring is a field
  or a discrete valuation ring (open immersions and smooth morphisms of smooth schemes over a field, proved),
  functorial and natural for the symbols. No restriction along closed immersions yet, so `KM` is still a
  placeholder.
- The second layer in general, `MilnorSections.lean`: the unramified sections of a scheme with several components
  (families of classes over the generic points of the components), their restriction along flat morphisms to a
  scheme with regular local rings, hence the presheaf of Morel's Proposition 1.8 on the smooth $k$-schemes with
  flat morphisms, with the natural map from the symbols; on an integral scheme the groups of the first layer.
- Its sheaf condition for Nisnevich coverings, `MilnorNisnevich.lean`: for a Nisnevich covering of schemes with
  regular local rings a section is determined by its restrictions, and sections on the members that agree on
  the fibre products glue (the second half of Morel's Proposition 1.8, as a statement about coverings). With
  it: along an étale morphism, at a point with the residue field of its image, a class whose pullback is
  unramified is unramified.
- The sheaf, `MilnorSheaf.lean`: the Nisnevich topology on the smooth $k$-schemes with flat morphisms and
  `unramifiedMilnorSheaf k n`, the unramified Milnor K-theory as a sheaf for it (Morel's Proposition 1.8 for
  Milnor K-theory). Not `KM` yet: the category has no closed immersions.
- Towards the closed immersions, `MilnorSpecialization.lean`: the specialization of unramified classes in
  codimension one (Morel's (D3), (A3)), the value of a section at a point of codimension at most one, and the
  restriction of a section to the generic points of a scheme mapping into such points. Not proved: that it is
  unramified for a closed immersion (Morel's (A4)).
- **`KM` is a definition** (Konrad's decision; `MilnorKM.lean`): Morel's unramified sheaf on the smooth
  $k$-schemes with flat morphisms, zero in negative degrees, with sections $K^M_n(k)$ over the field (proved).
  The 6 atlas statements that need these sections (stable values of Röndigs and Ormsby, three table entries)
  mention no placeholder any more. The 7 statements about extensions of sheaves on all morphisms use the new
  placeholder `KMSm`, the extension of `KM` to all morphisms (Morel's Theorem 1.11); the track to it rests.
- The comparison from the sheaf of symbols to `KM` (`MilnorComparison.lean`): sheaves on all morphisms restrict
  to the flat ones, and the restricted sheaf of symbols maps to `KM` by the only map that sends a symbol of
  global units to its unramified class. It is an isomorphism exactly when the symbols map locally bijectively
  to the unramified classes: the Gersten theorem (Kerz 2009 over infinite fields), stated, not proved.
- Milnor–Witt K-theory of fields in Lean (`MilnorWitt.lean`, `MilnorWittResidue.lean`; neither mathlib nor TauCeti
  has it): the ring by Morel's presentation with his Lemmas 2.5 and 2.7 (the symbols commute up to $\varepsilon$),
  the groups $K^{MW}_n$ for every integer $n$, the residue at a discrete valuation by Serre's method (his
  Theorem 2.15 and Lemma 2.16), his Lemma 2.19 for extensions of valuations without any finiteness, and the
  unramified classes. First layer of the definition of `KMW`.
- `KMW` is a definition in Lean (`MilnorWittSheaf.lean`; the pattern of `KM`): Morel's unramified sheaf of
  Milnor–Witt K-theory on the smooth $k$-schemes with flat morphisms, for every integer degree, with sections
  $K^{MW}_n(k)$ over the field (proved). The sheaf construction is written once for any theory of unramified
  classes on fields (`UnramifiedSheaf.lean`, Morel's Proposition 1.8). The atlas statements that need the
  sections over a field mention no placeholder any more; those about sheaves on all morphisms use the new
  placeholder `KMWSm`.
- `GW` and `WittSheaf` are definitions in Lean (`WittSheaves.lean`): unramified Milnor–Witt K-theory in degrees
  0 and −1 on the smooth $k$-schemes with flat morphisms. Morel's Lemma 2.10 is proved for fields with 2
  invertible (`MilnorWittForms.lean`): $GW(F)\cong K^{MW}_0(F)$ and $W(F)\cong K^{MW}_n(F)$ for $n<0$, with
  TauCeti's rings of quadratic forms; so the sections of `GW` and `WittSheaf` over such a field are these rings.
  New placeholders `GWSm`, `WittSheafSm` for the sheaves on all morphisms and over $\mathbb{Z}_{(r)}$.
- Kerz's improved Milnor K-theory in Lean (`MilnorImproved.lean`): the rings $A(t_1,\dots,t_m)$, the groups
  $\hat K^M_n(A)$, the sheaf `KMImproved k n` with the map from the sheaf of symbols, and the comparison with
  `KM` as a cited statement (`ImprovedIsUnramified`, Kerz 2010, Proposition 10 (8); not proved).
- Found on the way and entered under Dissent (Konrad's word): the misprint `morel_2012_lemma_2_9_second_third`.
  The two sentences after Morel's Lemma 2.9 (the presentation of $GW(F)$) have "second" and "third" exchanged:
  in characteristic $\neq2$ relations (i) and (iii) imply (ii), not (i) and (ii) the third (over $\mathbb{F}_3$
  they do not), and in characteristic 2 it is (ii) that becomes $2(\langle u\rangle-1)=0$. The lemma is not
  affected.
- A third Milnor K-sheaf, on all smooth schemes (its own object, not `KM`): `MilnorPointwise.lean`, `KMPointwise k n`, the
  Nisnevich sheaf of $U\mapsto K^M_n(\Gamma(U))$ modulo the classes that vanish in the residue field of every
  point, functorial for all morphisms by the naturality of evaluation; an epimorphism from the sheaf of symbols
  and a map to the unramified classes. Not proved: that its stalks are the unramified classes. Decided
  (Konrad): `KM` is not defined by it and stays Morel's sheaf.

## 2026-12-11 — Lean: the motivic homotopy sheaves of sets $\pi_{a,b}$, $a\ge b$, are a definition

- `MotivicHomotopySet.lean` (non-generated, no `sorry`, standard axioms): `UnstablePiSet`, the last placeholder under
  the motivic homotopy sheaves, is `motivicPiSet`: the Nisnevich sheaf of the homotopy classes of the values of the
  derived $\mathbb{G}_m$-loops of the fibrant replacement, for $a=b$ the sheaf of connected components. Six
  statements of the atlas (among them Morel's vanishing rule and $\pi_{0,0}(\mathbb{G}_m)\cong\mathbb{G}_m$) no
  longer mention a placeholder; none is proved.
- Proved: for $a\ge b+1$ the set level is the underlying sheaf of sets of the group level
  (`unstablePiGrp_toSet_iso`), although the two are built differently (derived loops of the space, kernels of the
  restrictions of the homotopy groups).
- `MotivicPoint.lean`: a first value computed from the definitions. The homotopy groups of the fibrant replacement
  of the point are trivial, so the presheaves behind $\pi_{a,b}(\mathrm{pt})$, $a\ge b+1$, are trivial and the
  abelian sheaf is zero. Not proved: $a=b$ for the point.
- Still without a statement: the map rule `abh_p1_freudenthal_iso` (it needs the stabilization on the set level).

## 2026-12-11 — Lean: the fixed-point map of the $C_2$ stable stems is a real map

- `EquivariantFixedPoints.lean` (non-generated, no `sorry`, standard axioms): `c2StableFixedPoints s w`, the
  fixed-point map $\phi\colon\pi^{C_2}_{s,w}\to\pi^s_{s-w}$, replaces the placeholder `AtlasMap` in the map rules
  `fixed_points_negative` and `fixed_points_split` (stated on it, not proved). On a term of the stabilizing sequence
  it is the unstable fixed-point map followed by the classical stabilization.
- Proved on the way: the sign suspension does not change the fixed points; the fixed points of the trivial
  suspension are TauCeti's suspension of the fixed points (the two representatives are nowhere antipodal, hence
  homotopic along great arcs); the classical stabilization `stabClassical` commutes with the suspension.
- `AtlasMap` now stands only for the Betti realizations and the $\ell$-adic completion (15 statements, before 17).

## 2026-12-11 — The 2026 resolution claim: the mirror's checks recorded, the characteristic restrictions sorted by reason

- Prompted by Konrad's question whether the con-leche check of the GitHub mirror of the resolution release changes
  anything, in particular about inverting $p$. The effort `resolution_lean_2026` gains the mirror (commit 35194a3e,
  with its comparator statements and Lean names) and the checks its pull requests report: `lake comparator` accepted
  the Formal Conjectures statement over perfect fields of characteristic $p$ and a regular resolution over
  $\mathbb{Z}$, with the three standard axioms only. No public record of a con-leche run was found. Still `announced`.
- The note `beyond_char_p_inverted_and_resolution_2026` now says what is kernel-checked and what is not, and that no
  source behind a characteristic restriction of the atlas says it is there only for lack of resolution. Most trace
  the inverted $p$ to motivic cohomology at the characteristic. Two references were added: `Hoyois2015` and
  `HoyoisKellyOstvaer2013`. The log of what was read is in `docs/VERIFICATION.md`. No value, status or level
  changed: whether resolution in characteristic $p$ now counts as proved is Konrad's decision.

## 2026-12-11 — v0.4.0: the stems of algebraically closed fields, and motivic homotopy defined in Lean

- Release `v0.4.0` (Konrad), still a preview: no DOI, addresses may change. `CITATION.cff`, `package.json`,
  `pyproject.toml` and `lean/lakefile.toml` say 0.4.0; `/news/` announces the two main changes since v0.3.0, both
  below: the completion at η and the base rules that carry the 2-complete values from ℂ to algebraically closed fields
  (1081 cells over algebraically closed fields of characteristic 0 gain a value), and the motivic homotopy sheaves
  `π_{a,b}`, the motivic sphere spectrum with its stems `π_{s,w}`, and the $C_2$-equivariant stable stems as
  definitions in Lean instead of placeholders, with $\pi_n(S^n)\cong\mathbb{Z}$ proved for every $n\geq1$.
