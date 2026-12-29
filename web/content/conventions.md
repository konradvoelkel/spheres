# Conventions

These conventions hold for every entry. Indexing differs across the literature: [a table](#other-indexings-of-motivic-and-equivariant-groups) translates the common notations, and entries that cite a paper with other conventions say so.

## Motivic spheres

$$
S^{p,q} := S^{p-q}_s \wedge \mathbb{G}_m^{\wedge q},\qquad p-q\ \text{(simplicial degree)},\quad w := q\ \text{(weight)}.
$$

The simplicial degree is always written $p-q$. The letter $s$ is kept for the topological degree (the stem) of the stable groups $\pi_{s,w}$ below; earlier versions of these conventions wrote $s:=p-q$.

So $S^{1,0}=S^1_s$, $S^{1,1}=\mathbb{G}_m$, $S^{2,1}\simeq\mathbb{P}^1$, $\mathbb{A}^n\smallsetminus0\simeq S^{2n-1,n}$ and $(\mathbb{P}^1)^{\wedge n}\simeq S^{2n,n}$. Unstable spheres need $p\geq q\geq0$. The spheres $\mathbb{G}_m^{\wedge q}=S^{q,q}$ are not $\mathbb{A}^1$-connected ("twisted 0-spheres", Morel).

**Unstable.** $\pi_{a,b}(X)$ is the Nisnevich sheaf associated with $U\mapsto[S^{a,b}\wedge U_+,X]_{\mathbb{A}^1,*}$. For $a-b\geq1$ and $X$ connected, $\pi_{a,b}(X)\cong(\pi^{\mathbb{A}^1}_{a-b}X)_{-b}$. Grid of a sphere $S^{p,q}$: columns the Milnor–Witt stem $m=(a-b)-(p-q)$, rows the weight shift $t=b-q$; the topological view uses the stem $k=a-p$ instead.

**Stable.** $\pi_{s,w}(\mathbb{1})=[S^{s,w},\mathbb{1}]$ in $\mathrm{SH}(S)$ over the base $S$ (a field $k$, or $\operatorname{Spec}\mathbb{Z}$, $\operatorname{Spec}\mathbb{Z}_{(p)}$; see [Bases](#bases)), with stem $s$ and weight $w$. Grid: columns the Milnor–Witt stem $m=s-w$, rows the weight $w$; the topological view uses the stem $s$ instead.

**Sheaves and groups.** The *sheaf* view shows the sheaf itself, in bold ($\GW$, $\KMW_n$, $\W$); the *sections* view its value on the base, for instance $\mathrm{GW}(k)$. Where only the sheaf is recorded, the sections view shows the sheaf, marked "sh", unless a cited evaluation is known (for instance $\GW(\mathbb{C})=\mathbb{Z}$).

## Motivic, η inverted

$\pi_m(\mathbb{1}_k[\eta^{-1}])$, the homotopy groups of the $\eta$-periodic motivic sphere over a field $k$ of characteristic $\neq2$. Since $\eta$ is inverted, $\pi_{s,w}(\mathbb{1}[\eta^{-1}])$ depends only on the Milnor–Witt stem $m=s-w$: the atlas has the one index $m$ and a grid with one row per base, like the classical stable atlas. The map that inverts $\eta$ sends $\pi_{s,w}(\mathbb{1})$ to $\pi_{s-w}(\mathbb{1}[\eta^{-1}])$ over the same base.

## Classical spheres

$\pi_i(S^n)$ for $n\geq1$; grid columns the stem $k=i-n$, rows the dimension $n$. Stable stems $\pi^s_k=\pi_{n+k}(S^n)$ for $n>k+1$.

## $C_2$-equivariant spheres

As in Dugger–Isaksen: $S^{p,q}$ is the one-point compactification of $p-q$ copies of the trivial and $q$ copies of the sign representation, that is $S^{(p-q)+q\sigma}$. The unstable atlas lists $\pi^{C_2}_{a,b}(S^{p,q})$, the stable one the $RO(C_2)$-graded stems $\pi^{C_2}_{s,w}$, with the same grids as the motivic atlases. In values, $\pi^s_k$ marks a summand that the fixed point map splits off. A value that is $\pi^s_k$ alone is shown as the group of that stem; the drawer keeps the symbol. Araki–Iriye index by $(p,q)$ with $s=p+q$ and $w=p$.

*Coweight*: $C_2$-equivariant sources (Guillou–Isaksen, for instance) call $s-w$ the coweight. It is the Milnor–Witt stem $m=s-w$ of the grids here; the atlas uses the word only as a synonym of $m$.

## Other indexings of motivic and equivariant groups

Two papers can write the same symbol for different groups. Asok and Fasel's $\pi_{2,3}$ is $\pi_{5,3}$ here: their first index is the simplicial degree, not the sum. The table translates the common notations; the note of each work under [References](/refs/) says which one it uses, where the atlas has recorded it.

| written elsewhere | here | for example in |
|---|---|---|
| $\pi_{i,j}$ or $\Pi_{i,j}$ with $S^i_s\wedge\mathbb{G}_m^{\wedge j}$, so $i$ is the simplicial degree | $\pi_{i+j,j}$ | [Asok–Fasel](/refs/#ref-AsokFasel2015JAMS), [Asok–Fasel–Hopkins](/refs/#ref-AsokFaselHopkins2025), [Zargar](/refs/#ref-Zargar2019), [Levine](/refs/#ref-Levine2014) |
| $S^{i+j\alpha}$, $\pi_{i+j\alpha}$ | $S^{i+j,j}$, $\pi_{i+j,j}$ | [Asok–Wickelgren–Williams](/refs/#ref-AsokWickelgrenWilliams2017), [Ormsby–Röndigs–Østvær](/refs/#ref-OrmsbyRondigsOstvaer2017) |
| $\pi_{n+(w)}$ | $\pi_{n+w,w}$ | [Röndigs](/refs/#ref-Rondigs2026Integers), [Röndigs–Spitzweck–Østvær](/refs/#ref-RondigsSpitzweckOstvaer2024) |
| the $n$-line, all $\pi_{n+w,w}$ together | the column $m=n$ of the stable grid | [Röndigs–Spitzweck–Østvær](/refs/#ref-RondigsSpitzweckOstvaer2019) |
| $\underline{\pi}_i(E)_n$ | $\pi_{i-n,-n}(E)$ | [Bachmann](/refs/#ref-Bachmann2018) |
| $\mathrm{Hom}(\mathbb{1},\mathbb{1}(i)[n])$ | $\pi_{-n,-i}(\mathbb{1})$ | [Déglise–Fasel–Khan–Jin](/refs/#ref-DegliseFaselKhanJin2021) |
| $C_2$: $\pi^S_{p,q}$, with $p$ sign and $q$ trivial coordinates | $\pi^{C_2}_{p+q,p}$ | [Landweber](/refs/#ref-Landweber1969), [Araki–Iriye](/refs/#ref-ArakiIriye1982) |
| $C_2$: $\pi^{C_2}_{s,c}$ with $c$ the coweight | $\pi^{C_2}_{s,s-c}$ | [Guillou–Isaksen 2024](/refs/#ref-GuillouIsaksen2024) |
| $C_2$: $\omega_{i,j}$ | $\pi^{C_2}_{i,i-j}$ | [Crabb](/refs/#ref-Crabb1980) |

A quick test: the Hopf map $\eta$ lies in $\pi_{1,1}(\mathbb{1})$ here. Where a paper puts it in $\pi_{0,1}$, $\pi_{\alpha}$ or $\pi_{0+(1)}$, the first index is the simplicial degree. One element does not settle every case: the pairs (sign, trivial) and (stem, coweight) both put $\eta$ in $(1,0)$. Then look for the classical Hopf map $\eta_{\mathrm{top}}$, which lies in $\pi_{1,0}(\mathbb{1})$ here: it is in $(0,1)$ in the first and in $(1,1)$ in the second. If the numbering is linear, the two places determine it ([more](/notes/what-a-weight-is/)).

## Spectra

$\pi_k(E)$ for the connective spectra $\mathrm{ko}$, $\mathrm{ku}$ and $\mathrm{tmf}$; one row per spectrum, columns the degree $k$. $\mathrm{ko}$ and $\mathrm{ku}$ are the connective covers of real and complex $K$-theory, $\mathrm{tmf}$ is the connective cover of $\mathrm{Tmf}$; the periodic spectra $\mathrm{KO}$, $\mathrm{KU}$ and $\mathrm{TMF}$ are not in the atlas. The generators of $\pi_*(\mathrm{tmf})$ have the names of [Bruner–Rognes](/refs/#ref-BrunerRognes2021): $B$ in degree $8$ is the class that others write $c_4$. On the bases 2-primary and 3-primary the groups are those of the completed spectrum.

$L_{K(1)}\mathbb{S}$ is the localization of the sphere spectrum at the first Morava $K$-theory $K(1)$, which depends on a prime $p$; there is one row for each of $p=2,3,5,7$, written $L_{K(1)}\mathbb{S}_{(p)}$. Its groups are $p$-complete by themselves, so $\mathbb{Z}_p$ stands there without a completion, and they do not vanish in negative degrees. It is not $L_{E(1)}\mathbb{S}$, the localization at $p$-local $K$-theory: that one has $\mathbb{Q}/\mathbb{Z}_{(p)}$ in degree $-2$ and $0$ in degree $-1$, where $L_{K(1)}\mathbb{S}$ has $0$ and $\mathbb{Z}_p$. In all other degrees except $0$ the groups agree.

## Étale spheres

$\pi_i((S^n)^\wedge_\ell)$, the homotopy of the $\ell$-completed sphere; over a separably closed field of characteristic $\neq\ell$ this is what the étale realization of $S^{p,q}$ gives, with $n=p$. Galois weights over finite fields are not recorded yet. The values are those of the classical atlas, completed: $\pi_i((S^n)^\wedge_\ell)\cong\pi_i(S^n)\otimes\mathbb{Z}_\ell$ (Bousfield–Kan), so $\mathbb{Z}$ becomes $\mathbb{Z}_\ell$ and $\mathbb{Z}/n$ becomes $(\mathbb{Z}/n)^\wedge_\ell$, which is the $\ell$-primary part of $\mathbb{Z}/n$; $\ell$ stays a parameter.

## Maps

| map | from → to | indices |
|---|---|---|
| complex (Betti) realization | motivic → classical, $k\subset\mathbb{C}$ | $\pi_{a,b}(S^{p,q})\to\pi_a(S^p)$; $\pi_{s,w}\to\pi^s_s$ |
| real realization | motivic → classical, $k\subset\mathbb{R}$ | $\pi_{a,b}(S^{p,q})\to\pi_{a-b}(S^{p-q})$; $\pi_{s,w}\to\pi^s_{s-w}$ |
| $C_2$-(Betti) realization | motivic → $C_2$, $k\subset\mathbb{R}$ | same indices |
| étale realization | motivic → étale, $k$ separably closed | $\pi_{a,b}(S^{p,q})\to\pi_a((S^p)^\wedge_\ell)$ |
| stabilization | unstable → stable, in each theory | $\pi_{a,b}(S^{p,q})\to\pi_{a-p,\,b-q}$; $\pi_i(S^n)\to\pi^s_{i-n}$ |
| fixed points $X\mapsto X^{C_2}$ | $C_2$ → classical, unstable | $\pi^{C_2}_{a,b}(S^{p,q})\to\pi_{a-b}(S^{p-q})$ |
| geometric fixed points $\Phi^{C_2}$ | $C_2$ → classical, stable | $\pi^{C_2}_{s,w}\to\pi^s_{s-w}$ |
| underlying | $C_2$ → classical | $\pi^{C_2}_{a,b}(S^{p,q})\to\pi_a(S^p)$; $\pi^{C_2}_{s,w}\to\pi^s_s$ |
| $\ell$-completion | classical → étale | same indices |
| inverting $\eta$ | motivic stable → $\eta$-periodic, char $\neq2$ | $\pi_{s,w}\to\pi_{s-w}$ |

Complex realization is Betti realization, $X\mapsto X(\mathbb{C})$; [Heller–Ormsby](/refs/#ref-HellerOrmsby2014Galois) write $\mathrm{Re}_B$ for the stable one. The $C_2$-realization is the $C_2$-Betti realization: $X(\mathbb{C})$ with complex conjugation ([Dugger–Isaksen](/refs/#ref-DuggerIsaksen2017), §1). Unstably the fixed point map takes the fixed points of a $C_2$-space, $(S^{p,q})^{C_2}=S^{p-q}$ ([May](/refs/#ref-May1996), I (2.2)); stably it is the geometric fixed points $\Phi^{C_2}$, Dugger–Isaksen's $\phi$ (§1.2). The atlas reads stable real realization as $\Phi^{C_2}$ after $C_2$-Betti realization (Heller–Ormsby, Proposition 4.8 and the proof of Lemma 4.14). Each map's sources are on [Maps](/maps/).

## Bases

A motivic atlas is shown over one base at a time, chosen in the row *Base* above its grid: the unstable groups are those of the motivic homotopy category over the base, the stable ones those of $\mathrm{SH}(S)$. The other atlases have bases of their own: the integral groups and their 2-primary part for the classical spheres, the group $C_2$, and $\ell$-completion for the étale spheres.

**Specialization.** A base has properties (perfect, characteristic $0$, finite, …) and an entry the hypotheses it needs ($\operatorname{char}k\neq2$, $k$ nonreal, …). An entry is stated over the most general base its source allows and holds over every base below it whose properties meet its hypotheses: a value over a perfect field $k$ that needs $\operatorname{char}k\neq2$ holds over $\mathbb{C}$, $\mathbb{R}$ and $\mathbb{F}_q$ with $q$ odd. Shown over a base that does not meet its hypotheses (the perfect field $k$ itself, in the example), a value is marked † in the grid (see the [legend](#legend-of-the-grid)), and the drawer names the hypotheses.

**Spec ℤ and Spec ℤ₍ₚ₎.** Not fields, and no field lies above them: a value over a field never specializes to them. Morel's theorems, on which most motivic values over fields rest, are proved over perfect fields ([Morel 2012](/refs/#ref-Morel2012)). [Bouis–Kundu](/refs/#ref-BouisKundu2025) (Theorem 3.9) prove his unstable connectivity theorem over any qcqs base with a shift by its valuative dimension, so over $\mathbb{Z}$ one degree is lost; most unstable cells over $\operatorname{Spec}\mathbb{Z}$ are open, and the grid says so. [Röndigs](/refs/#ref-Rondigs2026Integers) computes the stable stems with $s\leq w+1$ over $\mathbb{Z}$ and over $\mathbb{Z}_{(p)}$; his identification with Milnor–Witt K-theory over $\mathbb{Z}_{(p)}$ needs $p>5$, so the base $\operatorname{Spec}\mathbb{Z}_{(p)}$ is restricted to it. Results over $\operatorname{Spec}\mathbb{Z}$ do not transfer to $\operatorname{Spec}\mathbb{Z}_{(p)}$ automatically, and no map evaluates at either.

**Finite fields.** The base $\mathbb{F}_q$ is a finite field with $q$ odd. It is perfect, so entries over a perfect field specialize to it; it counts as nonreal and of cohomological dimension $\leq2$ for the hypotheses. An entry that needs $q\equiv1\pmod4$ stays on $\mathbb{F}_q$, marked †, and reaches no other base. The characteristic is not fixed, so the coefficients view [1/char] computes nothing that depends on it. The étale atlas records no Galois weights over finite fields yet.

**Characteristic 2.** Many motivic results assume $\operatorname{char}k\neq2$. The base "field $k$ of characteristic $2$" collects those that do not, or that are proved separately in characteristic 2. It is not assumed perfect, so it does not lie below "perfect field $k$": an entry over a perfect field does not reach it automatically. A finite field of characteristic 2 belongs here, not to $\mathbb{F}_q$. The $\eta$-periodic atlas is over fields of characteristic $\neq2$ and has no such base.

**p-adic fields.** A finite extension $F$ of $\mathbb{Q}_p$, on the motivic stable atlas only. It lies below the fields of characteristic $0$. Such fields are nonreal and of cohomological dimension $2$, but the base does not say so yet, so that the entries needing it do not reach it before they are reviewed.

Every base, with the atlases that show it and what the atlas assumes about it:

{{bases_table}}

## Values

$\KMW_n$ is unramified Milnor–Witt K-theory, $\KM_n$ Milnor K-theory, $\GW=\KMW_0$, $\W\cong\KMW_{n}$ for $n<0$, $\GWsh^j_i$ Grothendieck–Witt sheaves. $A\mathbin{.}B$ denotes an extension with subobject $A$ and quotient $B$, as in the ATLAS of Finite Groups. $\mathbb{Z}_\ell$ are the $\ell$-adic integers and $A^\wedge_\ell=A\otimes\mathbb{Z}_\ell$ the $\ell$-adic completion of a finitely generated group $A$ (plain notation `Z_l`, `(A)^_l`).

## Status and verification

| status | meaning |
|---|---|
| proved | a published or posted proof exists (cited with a locator) |
| concluded here | no source we read states it: we conclude it from the proved results cited, and the page of the result gives the argument. Nobody else has checked that argument. A routine step, such as evaluating a stated formula, does not count as a conclusion |
| announced | stated by its authors without a proof (an announcement, e.g. a note in the Proc. Japan Acad.), cited with a locator; where a proof exists for the same value, that one is shown |
| conditional | proved assuming the linked entries, or resting on a formalization that is announced or not finished (a machine effort, then never above "unverified") |
| conjecture | stated as a conjecture in the cited source |
| open / unknown | no determination is known to the curators; partial information is given as bounds |
| bound only | an open item whose bounds hold, while the groups it is about take their value from other sources (the image of J as a summand of a known stem); not listed among the open problems |

| verification | meaning |
|---|---|
| unverified | not yet checked against the source |
| citation checked | the cited statement was read at the stated locator and says what the entry says |
| computation by the atlas | one of our own programs computed the table; no person has reviewed the program. Used on the [Ext pages](/ext/#labels) |
| Lean-verified computation by the atlas | the same, and Lean has checked the result in the range named beside the label. So far the check always ran in Lean's kernel; a compiled run would be named as one, and not called proved |
| proved in Lean | every Lean statement of the item is proved on mathlib and TauCeti, with no `sorry` (shown beside the verification; the last step, there is no expert review) |

Cells carried over from another atlas along a proved isomorphism, or completed along the $\ell$-completion, are marked "↔" and name the map and the source; they take the weaker status and verification of the two.

## Coefficients

The row *Coeff.* above each grid shows the groups with other coefficients: **ℤ** (the integral groups, the default), **ℚ** ($\otimes\mathbb{Q}$), **ℤ₍ₚ₎** ($\otimes\mathbb{Z}_{(p)}$, localized at $p$), **∧ₚ** ($\otimes\mathbb{Z}_p$, completed at $p$) and **[1/char]** (the characteristic of the base inverted, offered only where a base fixes its characteristic), with the prime $p$ chosen beside them. The address bar keeps the choice. In a view other than ℤ a cell shows, in this order:

- a value **proved** for that localization: a source states the $p$-complete, rationalized or characteristic-inverted group;
- else a value **computed by the atlas** from the cell's integral value, where that value is an explicit finitely generated group ($\mathbb{Z}$, $\mathbb{Z}/n$, sums): $\otimes\mathbb{Q}$ kills the torsion, $\otimes\mathbb{Z}_{(p)}$ and $\otimes\mathbb{Z}_p$ keep the $p$-primary torsion, [1/char] drops the torsion at the characteristic (characteristic 0 inverts nothing); where the answer depends on a characteristic the base does not fix, nothing is computed. Set in the formula font with the view's mark in colour. For ∧ₚ this is the group of the $p$-completed sphere only when the group one degree lower is finitely generated too; the drawer says so, and the atlas does not check it;
- else the integral value, muted, with the mark ℤ: nothing is computed from $\mathrm{GW}(k)$, $\mathrm{K}^{\mathrm{MW}}_n(k)$, an extension that need not split, or an unknown group.

A cell whose only value is localized differently shows nothing in that view. Rationalized values show only in the ℚ view. On the 2-primary base of the classical atlases, a cell with no value of its own shows the 2-completion of its integral value, computed the same way (views ℤ and ∧₂). Computed values are display only: they are not statements, are not carried to other atlases and have no Lean statement.

## The signs of the atlases

Every atlas has a sign of bars, beside its name and, as the rails around its heading, on its own pages. It says two things, each by its shape; the colours repeat the theories and are never needed.

{{signs_table}}

The buttons above each grid stand where the maps put the atlases: the theories from motivic to étale in a row, the unstable atlases over the stable ones. The arrows are the maps between neighbours; all maps are on [Maps](/maps/).

## The drawings beside the headings

Ten pages have a faint drawing beside their heading. It is decoration, computed from a formula or from our data, and stands for no value or status.

| page | what is drawn |
|---|---|
| [Ext](/ext/) | the classical Adams $E_2$ page at the prime 2 to stem 95 |
| [Open problems](/open/) | circles that all touch in one point, which stays white |
| [Lean](/lean/) | the sphere cut into 48 equal triangles by the nine mirrors of the octahedron |
| [Tools](/tools/) | fibres of a map $S^3\to S^2$ of Hopf invariant 6: trefoils on a torus, any two linked six times |
| [Techniques](/techniques/) | level lines of $\lvert u^2-1\rvert$: on the heavy one two circles become one |
| [Notes](/notes/) | a framed circle at three moments of the belt trick, until its frame is at rest |
| [Corrections](/corrections/) | two families of circles with their centres slightly apart |
| [References](/refs/) | every source as a book on a shelf, by year; the taller, the more items cite it |
| [Contribute](/contribute/) | circles packed in a circle: in every gap there is room for one more |
| [About](/about/) | the globe of our logo |

## Legend of the grid

| mark | meaning |
|---|---|
| ✓ | proved in the literature |
| ∴ | concluded here: no source we read states the value, we conclude it from proved results |
| Lean, on a tinted cell | proved in Lean as well: the Lean statement of this value is proved on mathlib and TauCeti, with no `sorry`; the drawer links it |
| ✓* | announced: stated without a published proof |
| ◐ | conditional |
| ◇ | conjecture (also a dashed outline) |
| ? | open / unknown |
| ↔ before the status mark | value carried over from another atlas along a proved isomorphism or an $\ell$-completion; it names the map and the source |
| dotted underline | unverified |
| grey value | a vanishing given by a rule |
| sh (top left) | the sheaf, shown in the sections view because no evaluation on the base is recorded |
| ∧₂, ℚ, [1/p] before a muted value | the cell has no integral value, only a localized one: 2-complete, rationalized (only in the ⊗ℚ view), characteristic inverted; it is not the group |
| ∧₂, ℚ, [1/p] (small second line) | a localized value under the integral value, when the cell has both |
| † before the status mark | the value holds only with more hypotheses on the base than the base shown gives (char ≠ 2, $k$ nonreal, …); the drawer names them |
| view's mark in colour (bottom left) | in a coefficients view: computed by the atlas from the integral value |
| ℤ, muted (bottom left) | in a coefficients view: the integral value, nothing computed |
| ⚠ (top left) | a proved value differs from the one the atlas computes |
| · | nothing here, but a map from another atlas lands on this cell |
| hatched | nothing catalogued (click for details) |
| frame | the selected cell; the atlas buttons open the corresponding cell |

## Addresses of cells

A cell has an address of its own: the page of its atlas with `#cell=` and the cell's indices. First come the indices of the sphere (or of the group, on the pages of the groups), joined by dots, then `_`, then the indices of the homotopy group, joined by dots; each part keeps the order of its indices in the atlas. A stable atlas has no sphere, so its addresses start with `_`. The drawer lists the same indices in another order, the group's first: "i = 14, n = 6" is the cell `6_14`.

| group | address |
|---|---|
| $\pi_{14}(S^6)$ | `/classical-unstable/#cell=6_14` |
| $\pi^s_{19}$ | `/classical-stable/#cell=_.19` |
| $\pi_{6,4}(S^{3,2})$ | `/motivic-unstable/#cell=3.2_6.4` |
| $\pi_{6,4}(\mathbb{1})$, stem $6$ and weight $4$ | `/motivic-stable/#cell=_.6.4` |
| $\pi_{1}(\operatorname{SO}(2))$ | `/classical-so/#cell=2_1` |

A base other than the one the atlas opens on goes before the `#`, as `?base=` with the base's identifier, for instance `/motivic-stable/?base=R#cell=_.0.0`. "Cite this cell" in the drawer gives the full address.
