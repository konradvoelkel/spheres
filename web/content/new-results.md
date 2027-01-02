{{caveat}}

This page collects what the atlas concludes itself, area by area: what was known before, what we add, how, and how far to trust it. We sort what we conclude into three classes. A value that a source states is not on this page, or only listed and not counted; if we disagree with the source, that is a [correction](/corrections/). A value that a specialist with the sources open gets without a new idea (by reading a chart or a table, putting a later value into a known formula, or following an exact sequence that leaves no choice) is [worked out from the literature](#worked-out-from-the-literature), with credit to the sources, and we do not call it new. Only the rest is counted as new: what needs the output of our own programs, a differential or an extension that no source settles, or a new proof. Where we cannot decide between the last two, we take the weaker. A second instance of Claude has read most of the arguments. On the pages of the atlas such values are marked "concluded here", ∴ in the grids. What Konrad Völkel, who maintains the atlas, thinks about AI in mathematics is in [a statement](/about/ai/).

## In short

- **[Stable stems](#stable-stems).** The groups in the {{stems_n}} stems {{stems}}, for example $\pi_{85}^s\cong{{g85}}$, and short lists for the stems {{lists}}.
- **[Unstable groups of spheres](#unstable-groups-of-spheres).** {{baer_n}} groups at the prime 2 in the stems {{baer_stems}}, the orders of {{far_n}} groups at 2 in the stems 51 to 56, {{near_n}} whole groups near the stable range in the stems {{near_stems}}, and {{three_n}} groups at the prime 3.
- **[Classical and exceptional groups](#classical-and-exceptional-groups).** {{lie_n}} values, most of them odd parts, for example $\pi_{23}(F_4)\cong{{f4_23}}$ and the odd part ${{su5_31}}$ of $\pi_{31}(\operatorname{SU}(5))$.
- **[With an action of $C_2$](#with-an-action-of-c-2).** {{c2u_n}} unstable groups, and one stable one, $\pi^{C_2}_{15,8}\cong{{c2_15_8}}$ after completion at 2.
- **[Motivic homotopy](#motivic-homotopy).** The second and third unstable sheaves of $\operatorname{SL}_n$ (except for some residue classes of $n$ mod 8 in low weights), and of $\operatorname{Sp}_{2m}$, over fields that contain an algebraically closed field of characteristic 0; low sheaves of the exceptional groups, $\pi_3$ and $\pi_4$ of $\mathbb{A}^2\smallsetminus0$.
- **[Tables of Ext and bounds](#tables-of-ext-and-bounds).** Ext over $\mathbb{C}$ up to stem + filtration {{ext_max}}, and bounds for the 2-primary stable stems up to stem {{bound_last}}.
- **[Worked out from the literature](#worked-out-from-the-literature).** {{worked_n}} more groups, which we do not call new.
- **[Corrections](#corrections-to-published-papers).** {{corr_n}} corrections to papers that we found in no publication.
- **[Open questions](#open-questions).** Three partial answers to a question of Hornbostel on nilpotence, and one step on Voevodsky's conjecture about the slices of the sphere.

**The least certain:** $\pi_{96}^s$; the orders in the stems 51 to 56, which rest on our own programs; the unstable stems 33 to 50, which rest on the rules of [Baer's preprint](/refs/#ref-Baer2026) and on our programs; the few unstable groups near the stable range with $s-n\geq17$, $s$ the stem.

{{lean}} The programs have [a page of their own](/tools/), and [another page](/how-known/) counts which values of the atlas need a program and which do not.

## Stable stems

**Before.** Isaksen, Wang and Xu computed the 2-primary stems up to 90 ([Table 1](/refs/#ref-IsaksenWangXu2023)). From stem 84 on they leave four groups open, in the stems 84, 85, 86 and 90. [Burklund, Isaksen and Xu](/refs/#ref-BurklundIsaksenXu2024) settled the stems 82 and 83. Lin, Wang and Xu published [a dataset](/refs/#ref-LinWangXu2024Dataset) of differentials and extensions, found and proved by machine, that goes much further. It has no list of groups. The parts at 3 and 5 are in [Ravenel's tables](/refs/#ref-Ravenel2003), at 3 up to stem 108 (his Theorem 7.5.3 stops at 106).

**Here.** These groups are our conclusions:

{{stems_table}}

In stem 101 only the 2-primary part is ours; the 3-primary part, $(\mathbb{Z}/3)^2$, is [Nakamura's](/classical-stable/t/nakamura_1975_three_primary_stem_101/). In stem 95 the 2-primary part has order $2^{16}$ and is one of four groups, in stem 98 it has order $2^6$ and is one of two. Stem 106 contains a $\mathbb{Z}/4$. The first stem without a group is {{gap}}; [a page of its own](/first-unknown-stable-stem/) tells that story.

**How.** At 2, stem 109 needs a comparison over $\mathbb{C}$, and stem 110 a product in the homotopy of $\mathrm{tmf}$ ([Bruner and Rognes](/refs/#ref-BrunerRognes2021)). The others need an argument for a hidden extension or an open differential, by comparison with motivic homotopy over $\mathbb{C}$ or with small complexes such as the cofibre of 2. The 3-primary parts of 109 and 110 come from the Adams–Novikov spectral sequence, with our table of its $E_2$ page and published differentials.

**How sure.** Everything rests on the dataset, which we read and did not compute again. The arguments for 85, 86, 93, 94, 96, 101, 102, 105 and 108 were checked by a second instance of Claude, which repaired steps in several. The groups in 109 and 110 were derived again by two others. **The weakest is stem 96:** its $\mathbb{Z}/8$ rests on one computed value, which two programs using the same method give; without it three groups are possible.

Lean checks only the last deduction: it [proves these groups from named hypotheses](/lean/#conditional), for stems 95 and 98 the short lists. The hypotheses contain what the dataset says and key conclusions of our arguments, and Lean does not check them.

{{list_stems}}

**At the prime 3, stems 107 to 126.** Our table of the Adams–Novikov spectral sequence, with eight published differentials, leaves the 3-primary part $\mathbb{Z}/81\oplus\mathbb{Z}/3$ in stem 107, $\mathbb{Z}/3$ in 108 and 114, and $0$ in 124. In the other stems from 111 to 126 it gives upper bounds for the order. In stem 107 Ravenel's Table A3.4 lists one element more, [which depends on the other](/corrections/ravenel_2003_table_a3_4_stem_107/). No second program computed all of the products that this uses, the argument for stem 107 had a second reading, which computed them again there.

{{list_stems_three}}

## Unstable groups of spheres

### Stems 33 to 50

**Before.** Toda, Mimura, Mori, Oda and others computed the 2-primary groups up to stem 32, and some in stem 33. Table 4.2 of [Mahowald's memoir](/refs/#ref-Mahowald1967Metastable) of 1967 prints 2-primary groups up to stem 40, for $n\geq12$. It uses the stable stems of its time, which are [wrong](/corrections/mahowald_tangora_1967_table_1_1_2/) in the stems 33, 34, 37, 38 and 40. [Baer's preprint](/refs/#ref-Baer2026) of 2026 computes the unstable Adams spectral sequence of all spheres by machine. It gives the orders of the 2-primary groups up to stem 50, exactly or between two bounds, but not the groups. Curtis and Mahowald computed the groups of $S^3$ further, according to Baer through the 52-stem (Contemporary Mathematics 96, 1989). We have not seen that paper, so groups listed here for $S^2$, $S^3$ and, through it, $S^4$ may be in it.

**Here.** The 2-primary group in {{baer_n}} places, and in {{orders_n}} more places, where the preprint has a range, the exact order or (three times) a narrower range. In {{baer_printed}} further places our group is the one that Mahowald's table prints, and in {{orders_printed}} our order is; the lists contain these, but we do not count them. {{baer_worked}} groups of $S^2$, $S^3$ and $S^4$ are counted as [worked out](#worked-out-from-the-literature), since we have not seen the computation of Curtis and Mahowald. In the stems 33 to 40 many of our other groups with $n\geq12$ differ from that table, most of them in the stems 37, 38 and 40. With some published 2-primary parts and Toda's groups at odd primes all this gives {{whole_n}} whole groups, among them $\pi_{50}(S^4)\cong{{s4_50}}$. In {{whole_worked}} further whole groups the 2-primary part is in print, or may be.

**How.** The last page of the spectral sequence allows several groups. The suspension, the Hopf invariant, the Whitehead product and compositions are homomorphisms between them; all spheres together usually leave one group.

**How sure.** Most of these 2-primary groups and orders were first found on Baer's data, and have since been derived again on the pages of our own programs. Those use none of Baer's values, but his rules, the stable differentials of Lin, Wang and Xu, and published groups. The preprint is not refereed, and we did not check its proofs, though a second instance of Claude replayed those of the differentials in these stems and found no error that touches an order. Two of the exact orders, of $\pi_{59}(S^{14})$ and $\pi_{60}(S^{14})$, assume that one differential $d_4$, which our pages leave open, vanishes. The step from the page to the groups was done by several programs written apart. Given only the stable groups, one of them finds 408 known groups in the stems 1 to 32, none wrong. These programs were written for Baer's pages. Those of our own program are the same on the spheres below $S^{40}$ up to stem 51, but for a few places where one of the two decides more, so an error in them would have to be in both. Seven more groups, in the stems 43, 49 and 50, come from one program alone, on pages from our own computation, and a second instance checked the argument step by step; the six on $S^7$ to $S^9$ also use a stable differential of Lin, Wang and Xu, whose proof we have not checked, and the Leibniz rule for compositions of Ivanov, Mikhailov and Wu. A second reading of the orders found two of them wrong, $\pi_{65}(S^{22})$ and $\pi_{66}(S^{22})$; they are corrected. Baer announces joint work with Balderrama, Belmont and Isaksen on the metastable groups that stabilize to the stems 0 to 66. It may confirm or correct some of these groups.

{{list_baer}}

{{list_whole}}

{{list_orders}}

### Orders in the stems 51 to 56

**Before.** Curtis and Mahowald computed the groups of $S^3$ through the 52-stem, according to [Baer](/refs/#ref-Baer2026), whose own tables stop at stem 50. We have not seen their paper. Near the stable range and for large spheres, groups are known (some of them are listed in the next section); for the spheres between we found no table that reaches stem 51.

**Here.** For {{far_n}} groups at the prime 2 that the atlas had nothing on, the order, exactly for 108 and between two powers of 2 for the others. The groups are not determined. The places of $S^2$ and $S^3$ that the paper of Curtis and Mahowald may cover are left out.

**How.** [Our own program](/tools/) computes the unstable Adams spectral sequence of all spheres far enough, with $d_2$ to $d_8$ derived from the stable differentials of Lin, Wang and Xu; exact sequences between the spheres bound the orders. The argument is in the repository (`proofs/unstable-groups.md` §31).

**How sure.** Not refereed, and no second computation of these stems is known to us. A second instance of Claude, asked to refute the table, did not; it derived the upper bounds again, not the lower ones, which rest on excluding the differentials $d_9$ and longer.

{{list_far_orders}}

### Near the stable range, stems 35 to 89

**Before.** [Thomeier](/refs/#ref-Thomeier1966) described the last few groups before the stable range, sometimes only by their order or under a condition. [Mahowald's table](/refs/#ref-Mahowald1967Metastable) of 1967 has the homotopy of stunted projective spaces, from which the part that dies stably comes, and his Table 4.2 has the resulting 2-primary groups up to stem 40. His Tables 4.3 and 4.4 say, for $n\geq40$, stems above 40 and $s-n\leq28$, how the group is made of the stable stem and the homotopy of a stunted projective space, with exceptions and cases left open; he gives little proof.

**Here.** {{near_n}} whole groups $\pi_{n+s}(S^n)$ with $s-n\leq18$: those where Mahowald's tables give another group, for example $\pi_{125}(S^{63})\cong{{s63_125}}$, and those outside his tables. The other {{near_worked}} groups of our lists are [worked out](#worked-out-from-the-literature): his tables give their form. At 2 such a group is as a rule the sum of the stable stem and a part that dies stably, a quotient of a homotopy group of a stunted projective space. The exceptions are in the stems 62 to 66, around $\theta_5$, and in four places in the stems 68 and 69.

**How.** We computed the homotopy of the stunted projective spaces again; in the cases that occur here it differs from Mahowald's table in six classes. Then we showed for each stable class whether it comes from $S^n$, and that the sum splits. Beyond stem 40 Mahowald's Tables 4.3 and 4.4 state this second step. We compared all 467 cells of our tables with them: 384 are the group that the memoir gives once today's stable stems are put in (for four of these, in stem 81, it leaves one alternative undecided), 17 contain a letter of its Table 4.1 that we did not evaluate (we count them as worked out, the weaker class), 40 lie outside its two tables, and 26 differ; the reasons for the differences are under [Corrections](/corrections/). One of the 40 is $\pi_{141}(S^{62})$, where his Table 4.1 prints another group than ours.

**How sure.** Two readings by separate instances of Claude, with separate programs; for the {{split_n}} groups that split off on a smaller sphere the second reader checked the argument and compared with the table of 1967, and did not run the whole computation again. Six of those, in the stems 35 to 47, rest on our group of the smaller sphere, so on the pages of the programs above. In the stems 84 to 86 the stable group is our conclusion too. Of the {{theta_n}} groups in the table around $\theta_5$ all but 12 use Baer's data. From stem 67 on nothing else confirms that the classes lift, and one step uses a fact about the Goodwillie tower for which we opened no source. **The weakest** are those with $s-n\geq17$: no known group tests the method there.

{{list_near}}

### At the prime 3, stems 56 to 79

**Before.** [Toda's report](/refs/#ref-Toda2003) of 2003 has the 3-primary groups of odd spheres in this range up to a cyclic subgroup, and calls two stems not settled.

**Here.** {{three_n}} groups that needed an argument. It settles a case that Toda leaves open, or decides where the report contradicts itself or is wrong. For $S^5$ to $S^8$ in the stems 76 and 77 the result is what Toda prints as an example, for one of two possible cases. On $S^9$ we have ${{s9_65}}$ for $\pi_{65}(S^9)$ in place of the printed $(\mathbb{Z}/3)^2$. The lists also have {{three_toda}} groups that follow from what Toda states, and {{three_worked}} in the stems 58, 59, 70 and 71 whose splitting Toda's introduction states for these families in general, citing Gray; these are [worked out](#worked-out-from-the-literature).

**How sure.** Toda's report is not refereed. A second instance of Claude read the splittings in the stems 58 and 70 and the arguments for $S^5$ to $S^8$ and $S^{17}$ in the stems 76 and 77. $\pi_{65}(S^9)$ was derived again by a second instance.

{{list_three}}

## Classical and exceptional groups

**Before.** Mimura and Toda, Kervaire, Kachi, Lundell, Oda and others have the groups in low degrees, often one prime at a time. [Oka](/refs/#ref-Oka1969) has odd parts, some up to an extension; [Imanishi](/refs/#ref-Imanishi1967) has them in a limited range of degrees. [Mahowald's table](/refs/#ref-Mahowald1967Metastable) of 1967 has 2-primary parts of $\pi_i(\operatorname{SO}(n))$ just beyond the stable range.

**Here.** {{lie_n}} values that needed an argument of ours:

- $\pi_{23}(F_4)\cong{{f4_23}}$, where Mimura leaves two groups;
- odd parts of $\operatorname{SU}(n)$, $\operatorname{Sp}(n)$ and $\operatorname{SO}(n)$ in degrees 27 to 36, mostly at the prime 3: for example ${{su5_31}}$ in $\pi_{31}(\operatorname{SU}(5))$, where Oka leaves $\mathbb{Z}/27$ or $\mathbb{Z}/9\oplus\mathbb{Z}/3$;
- $\pi_{29}(\operatorname{Sp}(3))\cong{{sp3_29}}$, where the 2-primary part is ours too.

{{so_odd_n}} of the {{lie_n}} are odd parts of $\operatorname{SO}(n)$ that follow from ours for $\operatorname{Sp}(m)$ through Harris's splittings. Odd parts that follow from published inputs by a splitting or an exact sequence are [worked out](#worked-out-from-the-literature).

We also computed {{so_meta_n}} groups $\pi_i(\operatorname{SO}(n))$ with $17\leq n\leq22$ and $30\leq i\leq36$ from stunted projective spaces. We do not count them, because Mahowald's table gives all but two of their 2-primary parts, those in degree 30 through a letter with a rule. Two differ from it, with the same order: for $\pi_{30}(\operatorname{SO}(20))$ it gives $\mathbb{Z}/64\oplus\mathbb{Z}/8$ at 2 and we have $\mathbb{Z}/128\oplus\mathbb{Z}/4$; the other is $\pi_{35}(\operatorname{SO}(21))$.

**How sure.** Most arguments are short: exact sequences of fibre bundles, K-theory, Harris's splittings. A second instance of Claude checked most of the odd parts and derived some on its own. The argument for $F_4$ was written without a second reading; while this page was made, another instance went through it and found no error. The longest is for $\pi_{29}(\operatorname{Sp}(3))$ at 2: it uses Adams filtrations and $J$-homology and rests on two groups of [Lundell](/refs/#ref-Lundell1992) whose proofs we did not read; further instances of Claude read it.

{{list_lie}}

## With an action of $C_2$

**Before.** Bredon, Landweber, Araki and Iriye computed stable groups in low stems. [Guillou and Isaksen](/refs/#ref-GuillouIsaksen2024) have the Adams spectral sequence with its differentials and many hidden extensions, up to stem 25 and coweight 7; they give charts from which the groups can be read, not a list. Of unstable groups with a sign representation we found few in print.

**Here, unstable.** {{c2u_n}} groups $\pi^{C_2}_{a,b}(S^{p,q})$ with small $p$ and $q$ that need an argument of ours: for the targets $S^{2,q}$, $S^{3,q}$, $S^{4,2}$ and $S^{4,4}$ from the group structure of $S^3$, and just beyond the metastable range from James's Hopf invariant, made equivariant, and for $S^{7,q}$ and $S^{8,q}$ from the octonions.

**Here, stable.** One group, $\pi^{C_2}_{15,8}$: an extension that Guillou and Isaksen leave open, where we also contradict [Mahowald's table](/refs/#ref-Mahowald1967Metastable) of 1967.

**How sure.** Only a few of the unstable cells could be compared with other sources: for the targets up to $S^{4,4}$ there are 6 such cells, and the groups just beyond the metastable range have no outside check; second readings of these found one wrong value, which is corrected.

{{list_c2_unstable}}

{{list_c2_stable}}

## Motivic homotopy

**Before.** The first unstable sheaves of $\operatorname{SL}_n$ ([2014a](/refs/#ref-AsokFasel2014Spheres)) and $\operatorname{Sp}_{2m}$ ([2014b](/refs/#ref-AsokFasel2014Duke)) are due to Asok and Fasel, an exact sequence for $\operatorname{Spin}_n$ with $n$ odd to [Wendt](/refs/#ref-Wendt2018WittCancellation) (for half of these $n$ [in a corrected form](/corrections/wendt_2018_proposition_a_3_even/)), $\pi_2(G_2)$ to [Asok, Hoyois and Wendt](/refs/#ref-AsokHoyoisWendt2019Octonions). Of the spheres, $\pi_2(\mathbb{A}^2\smallsetminus0)$ and $\pi_3(\mathbb{A}^3\smallsetminus0)$ are due to Asok and Fasel, and the first stem of $\mathbb{A}^d\smallsetminus0$ for $d\geq4$ to [Asok, Bachmann and Hopkins](/refs/#ref-AsokBachmannHopkins2023). The first two stable stems are due to Röndigs, Spitzweck and Østvær. The groups of the stable stems over $\mathbb{C}$ and $\mathbb{R}$ follow from tables of [Isaksen](/refs/#ref-Isaksen2019StableStems), [Isaksen, Wang and Xu](/refs/#ref-IsaksenWangXu2023) and [Belmont and Isaksen](/refs/#ref-BelmontIsaksen2022). The last determine those over $\mathbb{R}$ for $s-w\leq11$, as charts and tables; we found no list of the groups.

**Here, unstable.** {{motivic_items}} entries and families, by weight, nearly all over fields of characteristic 0, and most only if the field contains an algebraically closed one, so not over $\mathbb{Q}$ or $\mathbb{R}$:

- the second and third unstable sheaves of $\operatorname{SL}_n$, except for some residue classes of $n$ mod 8 in low weights;
- those of $\operatorname{Sp}_4$ and $\operatorname{Sp}_6$, and those of $\operatorname{Sp}_{2m}$ for larger $m$, now in the lower weights too;
- the first unstable sheaf of $\operatorname{Spin}_n$ for even $n$ as well, the second one for all $n\geq10$, and the third with 2 inverted for $n\geq9$; for some residue classes of $n$ and $m$ a value of these lists stands only in the text of a neighbouring entry, in no table;
- for $E_6$, $E_7$ and $E_8$ over perfect fields: $\pi_i(E_8)$ is the motivic cohomology sheaf $\mathbf{H}^{3-i,2}$ for $2\leq i\leq6$, and likewise for $E_7$ up to $i=4$ and $E_6$ up to $i=3$; further sheaves of $G_2$ to $E_8$ up to $\pi_7$;
- $\pi_3$ and $\pi_4$ of $S^{3,2}=\mathbb{A}^2\smallsetminus0$ in every weight, for example $\pi_{9,6}(S^{3,2})\cong\mathbb{Z}/3$, and low sheaves of $S^{5,2}$, $S^{5,3}$ and $S^{6,3}$.

**Stably** we conclude nothing new over $\mathbb{C}$ or $\mathbb{R}$: the groups that we wrote out there are [worked out from the literature](#worked-out-from-the-literature).

**How.** Unstably, fibre sequences such as $\operatorname{SL}_n\to\operatorname{SL}\to\operatorname{SL}/\operatorname{SL}_n$, whose quotient has few cells in the range, with the known low stable stems and K-theory; for $E_6$ to $E_8$ the affine Grassmannian.

**How sure.** The unstable proofs are the longest on this page. Nearly all were written in one session of Claude and gone through in another; no mathematician has read them. The general sequence for $\operatorname{Spin}_n$ with $n$ even had no second reading. The second readings found at least five wrong values, two in the third sheaf of $\operatorname{SL}_n$, two in low sheaves of $F_4$ and $E_6$ and one in the second sheaf of $\operatorname{Spin}_n$; they are corrected. Most values use [Asok, Bachmann and Hopkins](/refs/#ref-AsokBachmannHopkins2023) on $\mathbb{P}^1$-stabilization, whose proofs we did not check, and {{du_n}} use [a recent preprint of Du](/refs/#ref-Du2026SheavesSimplicialDimensionOne), also unchecked.

{{list_motivic_groups}}

{{list_motivic_spheres}}

## Tables of Ext and bounds

**Before.** At the prime 2, Ext over $\mathbb{C}$ with its weights was published by Isaksen, Wang and Xu; we could compare up to stem + filtration 132. Classical Ext is published nearly as far as ours, to stem 256 by Beauvais-Feisthauer, Chatham and Chua (with products to stem 200) and to stem + filtration 261 by Lin, Wang and Xu. Modulo $\tau$, Isaksen, Wang and Xu published the spectral sequence of the sphere with its differentials. At the prime 3, Belmont and Wang computed the Adams–Novikov $E_2$ page to stem 158.

**Here.**

- [Ext over $\mathbb{C}$](/ext/large/) up to stem + filtration {{ext_max}}, complete to stem {{ext_c}}, with weights, $\tau$-torsion and products by the $h_i$.
- [The $\mathbb{C}$-motivic Adams spectral sequence modulo $\tau$](/ext/mod-tau/) for the cofibres of 2, $\eta$ and $\nu$, with the differentials to stem {{modtau}} (one class there is not settled). We know of no published table to compare these three with.
- [The Adams–Novikov $E_2$ page at 3](/ext/odd/3/), complete to stem {{odd3}}. We have entered no new stems from it alone.
- [Upper bounds](/ext/large/#bounds) for the order of the 2-primary stable stems {{bound_first}} to {{bound_last}}, and [narrower ranges](/ext/large/#ranges) for the stems {{range_first}} to {{range_last}} from the dataset of Lin, Wang and Xu.

**How sure.** The tables agree with the published ones wherever both exist; for the large table a second program of ours agrees in the number of classes up to stem 180. No person has reviewed the programs. **The weakest:** that the method for differentials modulo $\tau$ works for the three cofibres is an argument of ours, which no expert has read. The ranges add arguments of ours to published data; the bounds also use differentials that only our own program has. A second reader computed all the bounds again with a program of its own.

## Corrections to published papers

Of the {{corr_all}} settled entries on [the page of corrections](/corrections/), {{corr_n}} are corrections that we found in no publication: {{corr_err}} errors, {{corr_mis}} misprints and a few gaps and unclear passages. The conclusion is ours, but many rest on published groups or on another line of the same paper. We did not search for later corrections of every paper, and some we read only as preprints. We name these because others may build on the statement:

{{corr_list}}

The other entries were settled by a source, by the authors or in another way. What the atlas had wrong stands [on the same page](/corrections/#dissent-own).

## Open questions

- **[Which torsion elements of the motivic stable stems are nilpotent?](/open/#problem-motivic_nishida_nilpotence)** (Hornbostel, 2015). We argue: on the line $s=2w>0$ all torsion prime to the characteristic is, over every field; over $\mathbb{C}$ all torsion with $2w\leq s$ is; and at every odd prime there is a torsion element over $\mathbb{C}$, and one over $\mathbb{R}$, that is not. The first uses Balderrama's stable motivic Kahn–Priddy theorem. It was known that the answer is no at the prime 2 over $\mathbb{C}$; over $\mathbb{R}$ Hornbostel reports the same from unpublished computations of Isaksen. Zibrowius settled the line $s=w$ over perfect fields of characteristic not 2. Over $\mathbb{C}$ A. Krause's thesis (Bonn 2018, Theorem 6.12) already has a non-nilpotent element at every prime; new are its bidegree, its integral lift and the case of $\mathbb{R}$. A second instance of Claude found no gap and repaired some steps.
- **[Voevodsky's conjecture on the slices of the motivic sphere](/open/#problem-voevodsky_slices_of_the_sphere).** Levine wrote out a proof from the Hopkins–Morel theorem in 2013. Röndigs, Spitzweck and Østvær proved it over fields once the characteristic is inverted, so integrally in characteristic 0. A recent preprint of Bachmann and Hopkins supplies the main missing input at the characteristic. Putting the two together, which gives the integral statement over every field, is our step; it is short, and the preprint's proofs were not checked.
- **[Nonzero groups on $S^n$ for $n\equiv3,5$ mod 8](/classical-unstable/f/mahowald_image_of_j_nonvanishing/).** That $\pi_{n+k}(S^n)\neq0$ for $n>3$ and $k\geq n$ is a theorem of Mahowald (1982). It is derived from a theorem whose range [is too large](/corrections/mahowald_1982_theorem_1_5_range/). We have a proof that uses neither theorem, though it uses other parts of the paper. A second instance of Claude read it; nobody has refereed it. So the result is not new, only the proof.

## Worked out from the literature

{{worked_n}} groups that a specialist with the sources open gets without a new idea, and that we therefore do not call new. The work of writing them out, and any mistake in it, is ours; the mathematics is that of the sources.

- **Stable stems.** The stems {{worked_stems}}: read off [the dataset](/refs/#ref-LinWangXu2024Dataset) of Lin, Wang and Xu, three of them with a lemma of [Isaksen, Wang and Xu](/refs/#ref-IsaksenWangXu2023).
- **Stable stems over $\mathbb{C}$.** {{cmot_worked}} groups in the stems 10 to 40, in weights where they need not be the classical ones, from the charts and tables of [Isaksen](/refs/#ref-Isaksen2019StableStems) and of Isaksen, Wang and Xu. Our tables of Ext give the same.
- **Stable stems over $\mathbb{R}$ and $C_2$.** [Belmont and Isaksen](/refs/#ref-BelmontIsaksen2022) determine the stems over $\mathbb{R}$ with $s-w\leq11$. We wrote out {{rmot_n}} of these groups and carried {{c2_real_n}} of them over to $C_2$ by a theorem of [Belmont, Guillou and Isaksen](/refs/#ref-BelmontGuillouIsaksen2020). {{c2s_worked}} further groups over $C_2$ follow from the tables of [Guillou and Isaksen](/refs/#ref-GuillouIsaksen2024).
- **Near the stable range.** {{near_worked}} groups whose form [Mahowald's memoir](/refs/#ref-Mahowald1967Metastable) gives, with today's stable stems.
- **Stems 33 to 50.** {{baer_worked}} groups of $S^2$, $S^3$ and $S^4$ at 2, which Curtis and Mahowald may state, and {{whole_worked}} whole groups with such a 2-primary part or one that Mahowald prints.
- **At the prime 3.** Groups that follow from [Toda's report](/refs/#ref-Toda2003).
- **With an action of $C_2$.** Unstable groups that split into classical ones, or follow from stunted projective spaces and Bredon's sequence; and four stable results that follow from Mahowald's table and the charts of Guillou and Isaksen.
- **Classical and exceptional groups.** Odd parts that follow from Harris's splittings, Imanishi's theorems and exact sequences without a choice; and $\pi_{24}$, $\pi_{27}$ of $G_2$ and $\pi_{24}$, $\pi_{25}$, $\pi_{27}$, $\pi_{28}$ of $F_4$, from published groups of $\operatorname{Spin}(7)$ and a fibre bundle of Mimura. For $F_4$ this needs an argument of ours; we count it here because a paper of Hirato, Kachi and Mimura (2001), which we have not seen, may have these groups.
- **Motivic groups.** A few values that are a short step from published exact sequences; and {{away_n}} tables of values away from small primes. These rest on [a preprint](/refs/#ref-BachmannHopkins2026Characteristic) of Bachmann and Hopkins and on relations for which we opened no source, and stay marked "unverified".
- **Parts put together.** Mostly a source gives the 2-primary part, and the odd part comes from another source or from a short argument. For example {{int_n}} groups of spheres in the stems 23 to 31, after Oda, Mimura and Toda, and the integral groups of $\mathrm{tmf}$.
- **Short steps.** A stated result and one short step, such as a contraction, a covering or a periodicity; for the first unstable sheaf of $\operatorname{Spin}_n$ with $n$ odd also with our correction of the source.

{{list_rest}}

Values that follow from a source by a mere change of notation do not carry the mark at all.

## Where we looked

Claude sorted {{lit_judged}} papers by title and abstract and read {{lit_read}} of them for statements on these groups, most only in part ({{lit_date}}). The [list of references](/refs/) says of nearly every work what was read, and which works we [could not see](/refs/#not-seen). So a value above may well be in a paper we did not open, or known to an expert who never wrote it down. If you know a source, please [tell us]({{tell}}); we will name it and take the value off this page. The same goes for mistakes.
