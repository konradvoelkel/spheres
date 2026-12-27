# Changelog

Important changes, newest first. Older entries: [v0.4.0 to v0.9.0](docs/CHANGELOG-v0.4.0-to-v0.9.0.md) (2026-12-11 to 2026-12-22),
[before v0.4.0](docs/CHANGELOG-before-v0.4.0.md) (2026-12-04 to 2026-12-11).

## Unreleased

- **The simplicial spheres in motivic homotopy, proved in Lean**: over a perfect field the contractions of the homotopy sheaves of $S^s$ vanish, for $s\geq1$, and the circle has no homotopy sheaves above $\pi_1$ (`simplicial_sphere_contracted`, `simplicial_circle_contracted`, `simplicial_circle_higher_vanishing`).
  The spheres $S^{q,q}=\mathbb{G}_m^{\wedge q}$ have no homotopy sheaves in positive simplicial degree, and $\pi_{b,b}(S^{q,q})=0$ for $b>q$ (`gm_smash_discrete_vanishing`, `gm_smash_higher_contractions`).
  The proofs are ours: they compare $S^s$ with the locally constant functions with values in a Kan complex, and $S^{q,q}$ with tuples of units taken component by component. On the way: the sections of $\mathbf{I}^n$ over a field are the $n$-th power of its fundamental ideal.
- **About 185 more Lean statements**, all still to be proved: the groups of the split $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$, $\operatorname{Spin}_n$ and $G_2$ after inverting 2 and 3, and the groups with the powers $\mathbf{I}^n$ of the fundamental ideal, $\mathbf{K}^{MW}_n/6h$ or the roots of unity in them.
  The sheaves $\mathbf{I}^n$ and $\mathbf{K}^{MW}_n/6h$ have definitions in Lean, built from Morel's sheaf $\mathbf{K}^{MW}_n$ over any perfect field. A sheaf with $N$ inverted is stated as its tensor product with $\mathbb{Z}[1/N]$.
- **The Adams spectral sequence of the $C_2$-equivariant sphere at 2** is on [Over C₂](https://spheres.konradvoelkel.com/ext/c2/) for coweights $-1$ to $7$ and stems to 25: a differential or a reason against one for every class, the last page, and the groups it leaves possible. Fifteen groups in the stems 14 to 22 are new in the atlas. The step to the groups is our own argument, not refereed (`research/ext-c2-groups.md`).
- **Unstable $C_2$-equivariant groups**: 284 new cells $\pi^{C_2}_{a,b}(S^{p,q})$, for few sign coordinates in the source ($b\leq q$) or a target with trivial action ($b=3,4$). They split into classical homotopy groups and maps out of suspended projective planes. The argument is ours, not refereed (`research/c2-unstable-splitting.md`); it agrees with the 113 cells known before.
- **The groups of $\operatorname{Sp}(2)$ and $\operatorname{SU}(4)$ in degrees 30 to 36 are known integrally** ([`/sp/`](https://spheres.konradvoelkel.com/sp/), [`/su/`](https://spheres.konradvoelkel.com/su/)): the odd parts are added to Oda's 2-primary ones. With them come the odd parts of $\pi_i(\operatorname{Sp}(3))$ for $i=30,31,32,35$. The argument at 3 is ours, not refereed.
- **At the prime 3, the last nine open groups of the stems up to 79**, with generators: $\pi_{81}(S^5)$ is $\mathbb{Z}/9\oplus\mathbb{Z}/3$, $\pi_{82}(S^5)$ is $\mathbb{Z}/3$, $\pi_{83}(S^7)$ is $(\mathbb{Z}/3)^3$, $\pi_{84}(S^5)$ is $(\mathbb{Z}/3)^2$, and five even spheres follow. Toda's report of 2003 leaves two cases open, and in one place its table and its theorem differ.
  Our own arguments, not refereed, decide for his table, and a correction says so.
- **24 more $C_2$-equivariant stable stems**, completed at 2, in the stems 15 to 24, for example $(\mathbb{Z}/2)^{12}$ at $(17,8)$: our groups over $\mathbb{R}$, carried over by a theorem of Belmont, Guillou and Isaksen. Mahowald's table of 1967 confirms 22 of the 24 groups that it can be compared with; three of its entries are on the [Corrections page](https://spheres.konradvoelkel.com/corrections/).
- **Reasons for the 2-primary stable stems now go to stem 92** (85 and 86 left out). For 19 generators of the stems 61 to 80 and 12 of the stems 81 to 92 we know none, or only what explains the order, and the notes say so.
- **Seven more motivic stable stems over $p$-adic fields**: the Witt group $W(F)$, by a theorem of Ormsby and Röndigs, since $-1$ is a sum of four squares in every $p$-adic field.
- **Two comparisons with outside data are tests now**: our Adams $d_2$ agrees with the published one of Beauvais-Feisthauer, Chatham and Chua in all 898 places to stem 112 where we know it fully; our orders of the stable stems agree with OEIS A048648 in 81 of 83 stems (at 70 and 71 the entry has values that have been corrected since).
- **The records of other people's formalizations and programs**: of nine partly unconfirmed ones, eight are settled. The open pull requests are as of 2026-12-26.
- **New essay: [Permutations and the first stems](https://spheres.konradvoelkel.com/notes/permutations/)**: a transposition is $\eta$, two commuting permutations are $\eta^2$, and the binary tetrahedral group with its 24 elements gives $\nu$, its subgroups the multiples of $\nu$.
- **After works of Daniel Quillen**, for a good part the notebooks at the Clay Mathematics Institute: [what the K-theory of the integers keeps](https://spheres.konradvoelkel.com/notes/image-of-j/#what-the-k-theory-of-the-integers-keeps) of the stable stems, and what the finite fields see; [where the heights come from](https://spheres.konradvoelkel.com/notes/the-chromatic-picture/#where-the-heights-come-from), with the first coefficients of the formal group law and a problem sheet of March 1969;
  [loops with even cells](https://spheres.konradvoelkel.com/notes/bott-periodicity/#loops-with-even-cells) and Witten's table of 1983; the period 8 of vector fields from spinors; two paragraphs in the history. One new entry on the [Corrections page](https://spheres.konradvoelkel.com/corrections/). No value of the atlas changes.
- **New essay: [Braids and the homotopy groups of $S^2$](https://spheres.konradvoelkel.com/notes/braids/)**: how braids that need all their strands give every homotopy group of $S^2$, why the Hopf map is the Borromean rings (computed again), and how braids build the spectrum of $\mathbb{F}_2$.
- **After works of Haynes Miller**: [vector fields and Whitehead squares](https://spheres.konradvoelkel.com/notes/from-unstable-to-stable/#vector-fields-and-whitehead-squares), how far a Whitehead square can be pushed back; [what comes from the circle](https://spheres.konradvoelkel.com/notes/image-of-j/#what-comes-from-the-circle); the Sullivan conjecture and phantom maps beside [Segal's conjecture](https://spheres.konradvoelkel.com/notes/segals-conjecture/);
  Ext over $\mathbb{C}$ after inverting $h_1$, compared with our table to stem 134, in [the essay on $\eta$](https://spheres.konradvoelkel.com/notes/eta-is-not-nilpotent/); [the upper edge](https://spheres.konradvoelkel.com/notes/odd-primes/#the-upper-edge) at the odd primes, tested for 3 to 23; that [the root invariant](https://spheres.konradvoelkel.com/notes/the-root-invariant/) at least doubles the stem is a theorem, not only a pattern;
  five new entries on the [Corrections page](https://spheres.konradvoelkel.com/corrections/), and a second witness, of 1965, for two older ones. No value of the atlas changes.
- **After works of Frederick R. Cohen**: what a map of degree 2 does on [odd spheres](https://spheres.konradvoelkel.com/notes/from-unstable-to-stable/#doubling-an-odd-sphere), with our reading of the tables that it doubles every element up to stem 32; [exponents](https://spheres.konradvoelkel.com/notes/exponents/) with Moore spaces, where $\nu_4$ has order $2d$, and with the order of bundles over configuration spaces;
  the [odd primes](https://spheres.konradvoelkel.com/notes/odd-primes/) with the torsion of $\operatorname{SL}_2(\mathbb{Z})$; seven new entries on the [Corrections page](https://spheres.konradvoelkel.com/corrections/). Two new [open problems](https://spheres.konradvoelkel.com/open/): degree 2 after many loops, and Moore's conjecture, which two preprints of December 2026 refute. No value of the atlas changes.
- **New essay: [Segal's conjecture in the table](https://spheres.konradvoelkel.com/notes/segals-conjecture/)**: why the $C_2$-equivariant stems of weight 0 are the cohomotopy of the infinite projective space, with the groups up to stem 11 compared with a table of 1967.
- **After works of Hirosi Toda**: the generators of $\pi_i$ of [$\operatorname{SU}(3)$ and $\operatorname{SU}(4)$](https://spheres.konradvoelkel.com/su/t/mimura_toda_1964_su/) and of [$\operatorname{Sp}(2)$](https://spheres.konradvoelkel.com/sp/t/mimura_toda_1964_sp/) at the prime 2 to degree 23; the boundary map $\Delta$ of the EHP sequence in the stems 1 to 7 on the pages of the [spheres](https://spheres.konradvoelkel.com/classical-unstable/s/4/), with a test that the sequence is exact; 23 more products and Toda brackets of stable elements;
  new sections on [Toda brackets](https://spheres.konradvoelkel.com/notes/toda-brackets/), on [the odd primes](https://spheres.konradvoelkel.com/notes/odd-primes/) (brackets that count, a multiplication that is not associative, the sphere where a relation begins) and on [Hopf invariant one at the prime 3](https://spheres.konradvoelkel.com/notes/hopf-fibrations/); seven new entries on the [Corrections page](https://spheres.konradvoelkel.com/corrections/). No value of the atlas changes.
- **After works of Dennis Sullivan**: [exotic spheres](https://spheres.konradvoelkel.com/notes/exotic-spheres/) with a table of $\pi_i(G/O)$, $\pi_i(G/PL)$ and $\Theta_i$ for $i\leq19$, computed again from our stems, and with the primes of the spheres that bound; [why 24](https://spheres.konradvoelkel.com/notes/why-24/) with bundles of lattices, whose Euler class the same numbers kill (the proof of the bound is ours, not refereed); [the odd primes](https://spheres.konradvoelkel.com/notes/odd-primes/) with the odd spheres that are loop spaces; [from unstable to stable](https://spheres.konradvoelkel.com/notes/from-unstable-to-stable/) with what a map of degree $d$ does to $\pi_i(S^4)$.
- **After works of J. F. Adams**: ten Toda brackets with their values in the essay on [the image of J](https://spheres.konradvoelkel.com/notes/image-of-j/#brackets-inside-the-image); [the edge](https://spheres.konradvoelkel.com/ext/classical/#edge) of the classical Ext chart, drawn and tested in the filtrations 1 to 90; where exactly real K-theory gains its factor 2;
  Adams named as the source of the numbers 24, 240, 504, …; two new entries on the [Corrections page](https://spheres.konradvoelkel.com/corrections/) (a bracket in *On the groups J(X). IV*, three differentials in the lectures of 1961). No value of the atlas changes.
- **99 new groups of $\operatorname{SO}(n)$, in degrees 30 to 36** (before: up to degree 29), for $17\leq n\leq37$, after a theorem of Barratt and Mahowald and a table that Mahowald printed in 1967. The odd parts are ours and unrefereed. The same table and rule give every
  group up to degree 29 that we had from other sources, for $n\geq13$ ([`/so/`](https://spheres.konradvoelkel.com/so/)).
- **New essay: [the root invariant](https://spheres.konradvoelkel.com/notes/the-root-invariant/)**, Mahowald's rule that turns 2 into $\eta$, $\eta$ into $\nu$, $\nu$ into $\sigma$: the definition, the first case by hand, and tables of the known first values.
- **Two essays grew**: [exponents](https://spheres.konradvoelkel.com/notes/exponents/) by a formula for the large cyclic groups in $\pi_*(\operatorname{Sp}(n))$, which holds in all 20 places of our table that we could compare; [Kervaire invariant one](https://spheres.konradvoelkel.com/notes/kervaire-invariant-one/) by
  the spheres on which the classes $\theta_j$ are born, and by what exists for every $j$.
- **Correction: the bo-resolution.** The note on the vanishing line quoted a bound of 1981 that Mahowald corrected in an addendum of 1984. The box now cites the addendum; what it says about the stable stems does not change.
- **25 more 2-primary groups $\pi_{n+s}(S^n)$ in the stems 36 to 45**, for instance $\pi_{53}(S^9)$: $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$ and $\pi_{59}(S^{15})$: $\mathbb{Z}/8$. Baer (2026) gives their orders and the last page of the unstable Adams spectral sequence; in these places the page allows one group only.
  This is a conclusion of ours, not refereed, and rests on the data of a preprint. How it was done, and what stays open: `research/unstable-groups-plan.md`.
- **The Adams spectral sequence over $\mathbb{C}$ to stem 30** (before: 22). [The page](https://spheres.konradvoelkel.com/ext/motivic-c/#differentials) has the published differentials and hidden extensions, the fate of every class and the groups. 19 groups in high weights are new in the atlas, completed at 2, and the generators over $\mathbb{C}$ go to stem 30;
  the drawer of a cell shows them. The step from the tables to the groups is our own argument, not refereed: `research/c-motivic-stems-23-to-30.md`.
- **Ext over the $C_2$-equivariant Steenrod algebra at 2 has a page, [Over C₂](https://spheres.konradvoelkel.com/ext/c2/)**: the part of the negative cone, computed by us to stem 30 in coweights $-9$ to $13$, with charts, products, the printed tables of Guillou and Isaksen, and the number of classes beside the groups of the atlas.
- **The groups over $\mathbb{R}$ from the Adams spectral sequence, read a second time.** No group changes. Two steps of our argument got a better proof, and a new test compares the groups with those over $\mathbb{C}$. The numbered proofs, not refereed, are in `research/ext-r-groups.md`.
- **Correction: Zhang and Zhang on Mahowald invariants** (arXiv 2510.05062, Table 1): three entries lie in the wrong Adams filtration. Two are known from Behrens; the third is open.
- **Lower bounds over $C_2$ and $\mathbb{R}$ from real K-theory**: where the $C_2$-equivariant stems have an image $\mathbb{Z}/2$ or $(\mathbb{Z}/2)^2$ in $ko_{C_2}$ (Kong, Ma, Xu and Zhang), the group now shows it, in 14 open places over $C_2$ and about 230 over $\mathbb{R}$. We have a proof of these bounds of our own, not refereed (`research/c2-lower-bounds-ko.md`).
  Two families of Quigley over $\mathbb{R}$ and one over $C_2$ are in too. On $S^n$, $n\geq23$, there are elements of order 3 in the stems 10, 20, 30 and 40 modulo 144 (Galaz-García; computer-aided, not refereed).
- **Odd parts of the groups acting on spheres, by Harris's theorem (1961)**: $\pi_{29}(\operatorname{SO}(n))$ for $7\leq n\leq14$ and $\pi_{28}(\operatorname{SO}(11))$ away from 2, where only the 2-primary part is still open; $\pi_{29}(\operatorname{Sp}(3))$ and six groups of $\operatorname{SU}(7)$, $\operatorname{SU}(9)$, $\operatorname{SU}(11)$ away from 2;
  and four whole groups, $\pi_{20}$ to $\pi_{22}$ of $\operatorname{SU}(5)$ and $\pi_{22}(\operatorname{SU}(6))$. They are conclusions of ours that nobody has refereed.
- **At the prime 3**: $\pi_{94}(S^{17})$ and $\pi_{95}(S^{18})$ are $(\mathbb{Z}/3)^2$. Toda's report of 2003 has two answers for the first; our own argument, not refereed, decides for his theorem against his table, and a correction says so. And 882 generators have names in the stems 80 to 92, on the spheres in the stable range at 3.
- **Reasons for the numbers in the 2-primary stable stems now go to stem 80**, stem by stem: brackets, products, $tmf$, and the relations behind the orders. For 20 of the 97 generators in the stems 61 to 80 that are neither in the image of $J$ nor in the $\mu$ family we know no reason beyond the Adams spectral sequence, and the notes say so.
- **Open groups say what is settled about them**: "group open" stands beside "order proved", "bound proved" or "order concluded here". Twelve orders that we narrow from Baer's ranges are an item of their own, marked as concluded here.
- **The records of other people's formalizations and programs** were checked again against their public pages: 39 of 46 partly unconfirmed ones are settled, and four are new.
- **Corrections that our own argument settles are marked "concluded here", no longer open**: Mahowald 1967, Table 4.1 (stem 15), and Davies 2026, Corollary 4.4 and Theorem C at stem 129. Nobody has refereed these arguments, and the entries say so. Five entries stay open, because we have no argument or one for a part only.
- **An atlas of spectra other than the sphere, [`/classical-spectra/`](https://spheres.konradvoelkel.com/classical-spectra/)**: $ko$, $ku$, $tmf$ (at 2, at 3 and integrally, degrees 0 to 191, after Bruner and Rognes) and the $K(1)$-local sphere at 2, 3, 5 and 7, in positive and negative degrees, with
  the unit maps from the stable stems, $ko\to ku$ and $tmf\to ko$. It stands under "Spectra" and is not counted among the atlases of spheres (SPEC §13.40).
- **Ten new entries on the [Corrections page](https://spheres.konradvoelkel.com/corrections/)**, after reading the pages: Morel's *$\mathbb A^1$-algebraic topology over a field* (the axioms (B1), (B2) and (B5), Lemmas 1.43 and 1.47, slips around Theorem 2.27),
  Colliot-Thélène–Hoobler–Kahn (§3), Thomeier 1966 (4.2, which fails in the stems 6, 14, 30 and 62), Ormsby–Röndigs 2020 (Corollary 4.9 in odd characteristic) and Carrick–Davies 2026 (Proposition 3.34). No value of the atlas changes.
- **Four new sections in the essays, after works of Victor Snaith**: a short proof that only $S^1$, $S^3$ and $S^7$ have maps of Hopf invariant one ([Hopf fibrations](https://spheres.konradvoelkel.com/notes/hopf-fibrations/)), the [Kervaire invariant](https://spheres.konradvoelkel.com/notes/kervaire-invariant-one/) seen by K-theory with a manifold
  in dimension 30, [24](https://spheres.konradvoelkel.com/notes/why-24/) as the largest number whose units square to 1, and K-theory built from projective space ([Bott periodicity](https://spheres.konradvoelkel.com/notes/bott-periodicity/)). No value of the atlas changes.
- **The large Ext table goes on to stem + filtration 269** (before: 267): 268,488 classes, complete to stem 178 classically and to stem 134 over $\mathbb{C}$. With it there is a first upper bound for the 2-primary stable stem 177, $2^{59}$, and the bounds of the stems 124, 125, 163 and 164
  are smaller by a factor 2 ([`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/)).
- **One more homotopy sheaf of $\operatorname{SL}_n$ and $\operatorname{Sp}_{2m}$ in high weights, by a proof of our own** (characteristic $0$): $\pi_{n+1}(\operatorname{SL}_n)$ for $n\geq4$ in weights from $n+3$ on and $\pi_{2m+2}(\operatorname{Sp}_{2m})$ for $m\geq2$ in weights from $2m+3$ on, some of the lowest weights only over fields that contain a quadratically closed subfield.
  The tables of both groups show more degrees and weights, $\operatorname{SL}_n$ up to $n=7$. No mathematician has read the proof: `research/motivic-groups-metastable.md`. Where this leads: `research/homogeneous-spaces-plan.md`.
- **The same sheaf of $\operatorname{SL}_n$ one weight further down** (2026-12-26): $\pi_{n+1}(\operatorname{SL}_n)$ in weight $n+2$, for $n\geq4$, over fields of characteristic $0$ that contain an algebraically closed subfield. Our own conclusion, read by no mathematician: `research/motivic-groups-next-weight.md`. Over the same fields the extension left open in weight $n+3$ splits.
- **The same for $\operatorname{Sp}_{2m}$** (2026-12-26): $\pi_{2m+2}(\operatorname{Sp}_{2m})$ in weight $2m+2$, for $m\geq2$, over the same fields, with all extensions decided. Our own conclusion, read by no mathematician: `research/motivic-groups-next-weight.md` §3.
- **And for $\operatorname{SL}_n$ in weight $n+1$** (2026-12-26): $\pi_{n+1}(\operatorname{SL}_n)$, $n\geq4$, over the same fields. A summand $\mu_{(n+1)!}$ or $\mu_{(n+1)!/2}$ of roots of unity appears. Our own conclusion, read by no mathematician: §4 of the same note.
- **And in weight $n$** (2026-12-26): $\pi_{n+1}(\operatorname{SL}_n)$, $n\geq4$, over the same fields (§6 of the note). It uses a lemma of ours (§5): over a field that contains $\overline{\mathbb{Q}}$ the motivic cohomology groups $H^{i,j}(F;\mathbb{Z})$ with $i<j$ are divisible. Our own conclusions, read by no mathematician.
- **New values for the split groups as motivic spaces, by proofs of our own.** In characteristic $0$, 120 of the 654 open cells of $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$, $\operatorname{Spin}_n$, $G_2$ to $E_8$ and $S^{3,2}$ get a value, and 221 more a value away from some small primes:
  the second unstable sheaf of $\operatorname{SL}_n$ and $\operatorname{Sp}_{2n}$ in high weights, $\pi_2$, $\pi_3$ and $\pi_4$ of $F_4$, $E_6$, $E_7$ and $E_8$ in most weights, and a rule that reads the odd-primary part off the degrees of the group. Nobody outside the project has read the proofs, and many use recent
  preprints; each value says so. The proofs: `research/motivic-groups-proofs.md`, `research/motivic-groups-odd-primes.md`.
- **Suslin's conjecture**: $\mathbf{S}_n=\KM_n/(n-1)!$, after Röndigs for $n=4$ and a preprint of Feng, Yang and Yin in general; so $\pi_{n-1}(\operatorname{SL}_n)$ for odd $n$ and $\pi_2(G_2)$ have no undetermined term any more. An unclear step in Röndigs's proof is on the Corrections page.
- **Correction: $\pi_{m-2}(\operatorname{Spin}_{2m-1})$ for even $m$.** The atlas followed Proposition A.3 of Wendt (2018), whose second sheaf is $\KM_m/2$, not $\KMW_m/2$. In weights above $m$ the group is $0$ (it was given as $\W/2$ for $m\equiv2$ modulo $4$), in weight $m$ it is $\mathbb{Z}/2$, now for every even $m\geq6$.
- **Five stable stems concluded here:** $\pi^s_{85}$, $\pi^s_{93}$, $\pi^s_{94}$, $\pi^s_{109}$ and $\pi^s_{110}$ as whole groups, by our own arguments from published tables and our own computations, unrefereed and marked as such (`research/stems-push.md`).
- **Stem 86, and the orders at 2 in the stems 95, 96, 98 and 108**, by further arguments of ours that nobody has refereed: $\pi^s_{86}\cong(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/8)^2\oplus\mathbb{Z}/3\oplus\mathbb{Z}/5$; the 2-primary orders are $2^{16}$, $2^{10}$, $2^6$ and $2^3$. Each entry names its weak points
  (`research/stems-push.md` §§10 to 13). The first stem without a group in the atlas is 95 now. The ranges change with them in 99, 102, 103 and 107; in stem 102 both ends are $2^9$.
- **Three more stable stems, and one more order**, by arguments of ours that nobody has refereed: $\pi^s_{96}\cong\mathbb{Z}/8\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^3$, $\pi^s_{102}\cong\mathbb{Z}/4\oplus(\mathbb{Z}/2)^7\oplus(\mathbb{Z}/3)^2$, $\pi^s_{108}\cong(\mathbb{Z}/2)^3\oplus\mathbb{Z}/3$, and the 2-primary order $2^7$ in stem 101.
  The weakest is stem 96: its $\mathbb{Z}/8$ rests on one computed value, without which three groups would remain possible (`research/stems-push.md` §§14 to 17). The lower end in stem 100 rises to $2^5$.
- **Narrower ranges for the order at 2 in five stable stems**, by arguments of ours that nobody has refereed (weights in motivic homotopy, and $\bar\kappa^6\ne0$): the exponent is 8 to 9 in stem 116 (before: 7 to 9), 8 to 14 in 119 (7 to 14), 4 to 7 in 120 (2 to 8), 15 to 24 in 127 (13 to 24) and 6 to 20 in 128 (4 to 20); `research/stems-push.md` §18.
- **Smaller upper bounds for 20 of the 2-primary stable stems 152 to 176**, for example $2^{67}$ instead of $2^{77}$ in stem 158 and $2^{71}$ instead of $2^{79}$ in stem 159 ([`/ext/large/`](https://spheres.konradvoelkel.com/ext/large/#bounds)); no bound rises. The table of
  [`algnov`](https://github.com/konradvoelkel/algnov) goes to stem 180 now (before: 150). For its differentials beyond stem 120 we know no published table to compare with. What was checked: `research/stem-bounds.md` §4.
- **118 more unstable groups, of which only the order was known**: 57 just before the stable range in the stems 35 to 87 (after Thomeier, 1966), among them the three next to the Kervaire class in stem 62, and 61 at the prime 3 in the stems 58 to 78
  (after Toda, 2003). 70 of them are conclusions of ours that nobody has refereed, and say so. And 52 more orders at 2, for spheres from $S^{36}$ on, after Baer (2026).
- **Names for 3122 more generators.** At the prime 3 the unstable stems 46 to 79 after Toda (2003), except for 11 groups that the pages name; the stable stems 62 to 84 and 87 to 92 from the published $E_\infty$-page of Isaksen, Wang and Xu, corrected by the
  computations of Lin, Wang and Xu. In stem 32 the last two names of Miyauchi and Mukai are matched with ours, by an argument of our own.
- **Stable stems over ℝ**: 46 groups in the stems 14 to 26 of Milnor–Witt degrees 8 to 11, where the atlas had nothing. Our program computes all products in Ext over ℝ and, with the published differentials and extensions of Belmont and Isaksen, the last page of the
  Adams spectral sequence. The step from there to the groups is an argument of ours that nobody has refereed. It excludes none of the 95 groups known before and singles out 92 of them.
- **The stable stem 105: $(\mathbb{Z}/2)^6$** (2026-12-27), by an argument of ours that nobody has refereed (`research/stems-push.md` §19). Stem 106 contains a $\mathbb{Z}/4$. In 95, 98 and 101, where the order at 2 is known, four, two and two groups are left. The ranges are narrower in the stems 112, 113, 121, 127 and 128.
- **Stable stems beyond 90, at the prime 2.** The orders at 2 in the stems 94 and 105 are $2^7$ and $2^6$, by arguments of ours that nobody has refereed; the group in stem 94 rests on the first, and stem 105 has an entry of its own now, with its group open. For 48 of the stems 91 to 173 the range is narrower: the image of J, what $tmf$ sees, $\theta_6$ and $\eta_7$ now count at the lower end.
  `research/stems-beyond-90.md` lists for every stem from 94 to 127 which differentials are open.
- **The $C_2$-equivariant stem $\pi_{15,8}$**: the value is unchanged, the argument is complete (`research/c2-stem-15-8.md`, ours, unrefereed). The group of the e-invariant is now taken from Balderrama's computation of the $K(1)$-local $C_2$-equivariant stems, and the
  hidden extensions are no longer needed. The argument against a row of Mahowald's table of 1967 is shorter; that question stays open.
- **Why the 2-primary groups in the stable stems 30 to 60 look as they do.** Twelve new notes go through these stems and give a reason for 64 of the 69 cyclic summands outside the image of J and the family $\mu$: a product, a Toda bracket, an image in $tmf$, or the Kervaire class. They also explain most orders above 2, for example $\mathbb{Z}/8$ in stem 44.
  For the other five generators the notes say that we know only the Adams spectral sequence. Two more notes go on to stem 90, with the brackets $\langle x,2,\theta_5\rangle$ and what $tmf$ sees.
- **Generators over ℂ.** The ℂ-motivic stable stems 0 to 20, completed at 2, have named generators in every weight, with their orders, their multiples by τ and the classical elements they realize to. The names are those of Isaksen and of Isaksen, Wang and Xu;
  the orders and the multiples by τ are our conclusions. In 19 degrees of high weight to stem 22, where the atlas had no 2-completed value, it now has the group.
- **52 more groups of $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$**: $\pi_i(\operatorname{SU}(n))$, $5\leq n\leq12$, up to $i=2n+9$ and $\pi_i(\operatorname{Sp}(n))$, $3\leq n\leq6$, up to $i=4n+16$ (at most degree 36), after Lundell's tables (1992). For 12 of them the odd part is a conclusion of ours that nobody has refereed. One value was wrong and is gone: the 2-primary part of $\pi_{22}(\operatorname{SU}(11))$ is $\mathbb{Z}/256$, not 0; we had copied a misprint. Four new corrections, to Ôguchi 1964 and Lundell 1992.
- **The stems over algebraically closed fields of characteristic 0 are integral now.** For $s\geq1$ and $w\geq-1$ the motivic stable stems are the same groups over every such field (Gant and Williams, arXiv 2510.10033), so 1199 cells take the integral value known over ℂ; 1198 of them showed only its
  2-completion before. For example $\pi_{3,2}$ is $\mathbb{Z}/24$, not only $\mathbb{Z}/8$ at 2.
- **The Adams spectral sequence over ℂ to stem 22, and over ℝ in coweights 4 to 11.** [Over ℂ](https://spheres.konradvoelkel.com/ext/motivic-c/#differentials): the published differentials and hidden extensions, the fate of every class, and the groups; they agree with the atlas.
  [Over ℝ](https://spheres.konradvoelkel.com/ext/motivic-r/#differentials): the differentials on all generators to stem 30, the last page, and the groups it leaves possible. The step to these groups is our own argument, and nobody has refereed it.
- **The site on a phone, with a keyboard and with a screen reader**: the menu takes two rows, columns keep their words whole, wide tables can be scrolled with the keyboard, and a verification badge opens to say what was checked and when. Formulas in remarks are typeset, and an item named in a note is a link.
- The 144-periodic families of elements of order 3 now cover 35 classes of stems (31 before), with Carrick and Davies as the source for the new ones; in the stems ≡ 3 mod 4 they lie outside the image of J.
- **The documents put in order, so that people can maintain the atlas without an assistant.** New: `docs/MAINTENANCE.md` (release, deploy, go back, raise the pins, recover), `data/ext/README.md` (how each computed table was made),
  `docs/DECISIONS.md` (in place of `DEVELOPMENT_PLAN.md`), `research/README.md` (a line for each note). `SPEC.md` says only what holds now, with its section numbers unchanged. The log of checks has a file for each day in
  `docs/verification/`. Finished notes are deleted; git has them, for example `git show 506d09df:research/lean-track-plan.md`; nine plans for Lean are now one, `research/lean-plan.md`.
- **The rational motivic stems over $\mathbb{Z}$ are explicit**: for positive Milnor–Witt stem and negative weight they are $\mathbb{Q}$ in stem $-1$ and weight $-3,-5,-7,\dots$, and 0 elsewhere (Déglise–Fasel–Khan–Jin with Borel's ranks). A new essay, [the two halves of zeta](https://spheres.konradvoelkel.com/notes/two-halves-of-zeta/),
  sets them beside the image of J.
- **A lowest height for every class at an odd prime**: Morava's vanishing theorem bounds the height of a class of the Adams–Novikov $E_2$ page from its line alone (our step). It is drawn in the charts and counted at the primes 5 to 23 (for example
  [`/ext/odd/5/`](https://spheres.konradvoelkel.com/ext/odd/5/)). The essay on the [chromatic picture](https://spheres.konradvoelkel.com/notes/the-chromatic-picture/) explains it, and now also gives the rational homotopy of the $K(n)$-local spheres and how the heights are glued.
  Hopkins's chromatic splitting conjecture is a new entry among the open problems.
- **Tidied for maintenance, second round.** `scripts/` has folders for what only research needs (`tables/`, `stems/`; `scripts/README.md`), the browser tests are seven files by area, `SPEC.md` §13 is shorter: sources are in `data/README.md`,
  what the computed tables hold in `data/ext/README.md`, the Lean definitions in `lean/README.md`. `TODO.md` starts with what only Konrad can decide; wishes for the site are in `research/site-wishes.md`. The table of the cofibre of τ
  was computed again from a committed version of the program and is the same.
- **Eighteen essays, and the [notes page](https://spheres.konradvoelkel.com/notes/) rearranged**: on weights, $\tau$, how to read an Ext chart, the maps between the atlases, $\eta$, Toda brackets, the odd primes, the exceptional groups and more.
  The history comes first, then three suggested ways in and the essays in four groups. What was read for them: `docs/VERIFICATION.md`.
- **Five new entries on the [Corrections page](https://spheres.konradvoelkel.com/corrections/)**: misprints in Ravenel 1984 and 2003, Isaksen's *Stable stems* and Lin–Wang–Xu 2024, and the group $\pi_{23}(E_8)$ in Mimura–Toda 1991. No value of the atlas changes.
- Four more entries on the Corrections page: Theorem C of Davies 2026, which fails at stem 129 by our own computation, after a gap in its proof, and three misprinted degrees in Isaksen–Wang–Xu 2023. No value of the atlas changes.
- A link to a cell far out in a large grid shows the answer first and draws the rest of the grid afterwards: on a slow processor after 6 seconds instead of 12.
- **Faults and additions found while writing the essays.** Where dimension 126 of the Kervaire problem is called settled, the site now says that it rests on a preprint whose proofs we did not check. Voevodsky's conjecture on the slices of the
  sphere holds integrally over all fields, by Röndigs–Spitzweck–Østvær and a recent preprint of Bachmann and Hopkins; the last step is ours. New: eleven integral groups of $E_7$ and $E_8$ (Mimura–Toda 1991), a splitting of the
  realization in $\pi_{9,6}(\mathbb{A}^2\smallsetminus0)$, and proofs of two cases of what Bredon announced, from groups of Araki and Iriye. No value of the atlas changes.
- **Corrected: false equations between names on the Ext pages**, for example "h₁²d₀ = h₀⁴h₁h₄" in stem 16, where the right-hand side is 0. Two names are now equated only where both are exactly that class (`web/lib/ext.mjs`).
- **More of the $C_2$-equivariant stable stems proved in Lean**: $\pi_{1,1}\cong\mathbb{Z}$, $\pi_{1,2}=0$, $\pi_{2,2}\cong\mathbb{Z}$, $\pi_{2,3}=0$, $\pi_{2,4}\cong(\mathbb{Z}/2)^2$, $\pi_{2,5}\cong\mathbb{Z}/2$, $\pi_{1,0}\cong(\mathbb{Z}/2)^2\oplus\pi_1$, $\pi_{1,-1}\cong\mathbb{Z}/2\oplus\pi_2$, $\pi_{2,1}\cong\mathbb{Z}/2\oplus\pi_1$ (stem, weight),
  stem 0 in the weights $-1$ to $-9$, and the rational stems. Two maps are proved too: the geometric fixed points are onto for $s\geq2w$ and split for $s>2w$. On the way, Serre's theorem on the rational homotopy groups of
  spheres. No statement changed.
- **Lean: nine more map rules have a statement, five of them a proof.** Proved: on $\pi^{C_2}_{a,b}$ of $\operatorname{SU}(n)$ with complex conjugation the fixed points are an isomorphism onto $\pi_{a-b}(\operatorname{SO}(n))$ for $b=0$ or $a\leq2$
  and onto for $a=3$; the same for $\operatorname{Sp}(n)$ and $\pi_a(\operatorname{SU}(n))$ for $b=0$, $a\geq2$; and $\operatorname{SU}(2)$ and $\operatorname{Sp}(1)$ are $S^{1+2\sigma}$. Stated: the stable range of the split $\operatorname{SL}_n$ and $\operatorname{Sp}_n$, with
  the stable groups $\operatorname{SL}$ and $\operatorname{Sp}$ now defined.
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
