In 1938 two short notes by Lev Pontrjagin announced that every map from $S^{n+2}$ to $S^n$ can be shrunk to a point once $n\geq3$. The statement is false. There are exactly two
classes of such maps, and those in one of them cannot be shrunk. The correction appeared in 1950. In the twelve years between, at least five papers by other authors used the zero.

We know this because an atlas has to look every value up. When two papers disagree about a group, we cannot leave the cell blank and move on; we have to find out who
said what, and when. After {{works}} works, printed between {{first}} and {{last}}, this has left us with a history we had not planned. It is made of tables, announcements, corrections and
long silences, and of a few questions that come back every generation with new tools.

This is a draft of that history, written by Claude from the papers and from the records of the atlas. It follows the works the atlas uses, and only those; the last chapter says what they do not see. The papers that carry the story have their place in the text. All of them are in
[a table by year](/notes/history/works/), with what we use each one for and whether we read it.

Some notation. $\pi_m(S^n)$ is the group of maps $S^m\to S^n$ that keep a base point, up to deformation. For fixed $k$ the group $\pi_{n+k}(S^n)$ stops changing once
$n\geq k+2$; that last value is the $k$-th *stable stem* $\pi^s_k$. The first ones, as we know them today:

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| $\pi^s_k$ | $\mathbb{Z}$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/24$ | $0$ | $0$ | $\mathbb{Z}/2$ | $\mathbb{Z}/240$ | $(\mathbb{Z}/2)^2$ |

Pontrjagin's zero stood under $k=2$. (There the last value is reached one step early, at $n=3$; in fact already at $n=2$.)

## A zero that lasted twelve years

The first non-trivial example is a map. In 1931 Heinz Hopf showed that there are infinitely many classes of maps $S^3\to S^2$, told apart by an integer: the number of times the
preimages of two points link each other ([Hopf 1931](/refs/Hopf1931/)). Dimension counting would suggest that nothing of the sort exists, and Hopf remarks that hardly anything was known about the other
cases (p. 637). Four years later Hopf had such maps from $S^{4k-1}$ to $S^{2k}$ for every $k$, and could already phrase the question with the homotopy groups that Hurewicz had just introduced
([Hopf 1935](/refs/Hopf1935/)).

Hans Freudenthal supplied the word and the operation. The paper of [1938](/refs/Freudenthal1938/) names the *Stamm*, the stem (p. 299). It also names the *Einhängung*, the suspension: from a map $S^m\to S^n$ one makes a map
$S^{m+1}\to S^{n+1}$ by coning off both sides, an operation that Freudenthal had found treated nowhere (p. 300). In a large range suspension changes nothing, and this is why
stable stems exist. The first stem comes out as $\mathbb{Z}/2$. For the second, Freudenthal proves that there are at most two classes (p. 301), and is
careful about the rest. A footnote says that Pontrjagin had announced the complete first and second stems at the Oslo congress of 1936, without a sketch of a proof; another says that the complete second stem does not follow at once from the theorems of the
paper, though theorems planned for later would give it.

So by 1938 the possible answers were $0$ and $\mathbb{Z}/2$, and Pontrjagin's notes of that year said $0$. The value was taken over. [G. W. Whitehead](/refs/Whitehead1942/) used it in 1942 to study the
homomorphism from rotation groups to spheres that we now call $J$. The same author's [paper on the orthogonal groups](/refs/Whitehead1942Orthogonal/) of the same year fed it into exact sequences, and out came $\pi_5=0$ for two rotation
groups where $\pi_5$ is not $0$. It stands in [a paper of 1946 on products](/refs/Whitehead1946Products/), and in [J. H. C. Whitehead's tables for Stiefel manifolds](/refs/WhiteheadJHC1945Stiefel/) of 1945, which cite Pontrjagin's Oslo report and add that the author has not seen a proof (p. 259). [Paechter](/refs/Paechter1956/) recomputed those tables in 1956 and lists who else had relied on the zero, among them Eckmann twice.

In May 1950 G. W. Whitehead sent in three pages with the title ["The $(n+2)$nd homotopy group of the $n$-sphere"](/refs/Whitehead1950Stem2/). The group has order two. The paper says that this contradicts Pontrjagin's result, and a footnote
adds that Pontrjagin had found the same correction by another proof. That proof came out in the same year.

What had gone wrong? Pontrjagin's method was geometric. A map $S^{n+2}\to S^n$ is recorded by a surface, the preimage of a point, with a *framing*, a choice of normal directions along it. Along each closed curve on the surface
the framing twists or does not, which gives a number $\varphi$ of the curve, $0$ or $1$. Pontrjagin wanted to cut the surface along untwisted curves until a sphere was left. Hill, Hopkins and Ravenel, in the historical part of a survey of the Kervaire problem,
locate the mistake here: $\varphi$ had been taken for a homomorphism, and a homomorphism to $\mathbb{Z}/2$ always vanishes on many curves. In truth

$$
\varphi(a+b)=\varphi(a)+\varphi(b)+a\cdot b ,
$$

where $a\cdot b$ counts the crossings of the two curves. On a torus take the two standard circles $a$ and $b$, which cross once, and the diagonal $a+b$. If $\varphi(a)=\varphi(b)=1$, then
$\varphi(a+b)=1+1+1=1$ as well: all three are twisted, and no cut is possible. The function is a *quadratic form* over the field with two elements, and it is trivial or not
according to an invariant that Cahit Arf had described in 1941. The [note on stems 1 and 2](/notes/arf_invariant_stems_1_2/) does the computation; [Mondal](/refs/Mondal2025/) retells the whole proof for today's reader; the atlas's record
of the error is [here](/corrections/pontryagin_pi_5_s_3_zero/). We ask the reader to remember $\varphi$. It will come back.

## The path space

George Whitehead began [a paper of 1950](/refs/Whitehead1950GHI/) with the remark that there had been little progress on these groups since Freudenthal. The paper offers a generalized Hopf invariant as a new tool. A year later
the field looked different.

The change came with Jean-Pierre Serre's [thesis](/refs/Serre1951/), received in May 1951. The idea can be said in two sentences. The space of paths in $X$ that start at a base point is contractible, and it lies over $X$ with the space $\Omega X$ of closed
loops as fibre; so the homologies of $X$ and of $\Omega X$ constrain each other. The bookkeeping is Leray's *spectral sequence*, which the thesis rebuilds for singular homology: a table of groups that starts too large and is cut down in steps, by maps called *differentials*, until the answer is left. Since the homotopy groups of $\Omega X$ are those of $X$ moved down
by one, one can peel off homotopy groups with homology alone. The first harvest: $\pi_m(S^n)$ is finite for all $m>n$ when $n$ is odd (p. 494), and for even $n$ there is one exception, $m=2n-1$, where Hopf's integer lives.

A paper on [classes of abelian groups](/refs/Serre1953/) turned the method into an algebra of "up to finite groups" and "up to the prime $p$", and a third one, on the [cohomology of Eilenberg–MacLane spaces](/refs/Serre1953CMH/),
gave the third and fourth stems and showed that a simply connected finite complex, unless its mod 2 homology is trivial, has infinitely many homotopy groups that contain $\mathbb{Z}$ or $\mathbb{Z}/2$. Two notes in the *Comptes rendus* ([1952](/refs/Serre1952/), [1953](/refs/Serre1953CRAS/)) used the same means on single spheres; the second reached stems 6, 7 and 8.

Others were working on the same groups. In September 1952 a journal in Osaka received a [paper by Hirosi Toda](/refs/Toda1952/) that finds the stems 3 to 8, some only up to a choice. It says that results of Cartan, Serre, Whitehead and Massey are *reported*; it seems that in Osaka they were known by hearsay. The method is different too: Toda builds the maps by hand.

In the next years the loop space took over the older results. [G. W. Whitehead](/refs/WhiteheadG1953/) reproved Freudenthal's theorems, whose first proofs the paper calls very complicated, by comparing $S^n$ with $\Omega S^{n+1}$. [Ioan James](/refs/James1955/) described $\Omega S^{n+1}$ by a
space one can hold: finite words in the points of $S^n$, one cell in each multiple of $n$. (J. F. Adams said in a talk of 1990 that Toda had such a model from 1953.) From it came the exact sequence that tables are still computed with ([James 1957](/refs/James1957/)):

$$
\cdots\to\pi_m(S^n)\to\pi_{m+1}(S^{n+1})\to\pi_{m+1}(S^{2n+1})\to\pi_{m-1}(S^n)\to\cdots
$$

exact for odd $n$, and at the prime 2 for all $n$. If all groups in lower stems are known, the next stem can be found by walking up the spheres. What the sequence does not say is which maps in it are zero, and there the work
begins.

## The groups that act

A rotation of $\mathbb{R}^n$ acts on $S^n$, so a map from a sphere into the rotation group gives a map between spheres. This is the homomorphism $J\colon\pi_k(\operatorname{SO}(n))\to\pi_{n+k}(S^n)$ of 1942. It has been the most reliable source of
elements ever since, because the groups on the left turned out to be much easier.

Raoul Bott found out how easy. Studying shortest geodesics, the [paper of 1959](/refs/Bott1959/) proves that the stable homotopy of the unitary groups repeats with period 2 and that of the orthogonal groups with period 8. The left-hand side of $J$ is then
known in every degree: $\mathbb{Z}$ in degrees $4k-1$, some $\mathbb{Z}/2$, and zeros. How large is its image? [Kervaire and Milnor](/refs/KervaireMilnor1958/) gave a lower bound in 1958, starting from a theorem of Rohlin about four-dimensional manifolds, and
Bernoulli numbers entered the subject. Outside the stable range the groups of rotations had to be worked out one by one; [Kervaire's tables of 1960](/refs/Kervaire1960/), built on Paechter's, are an early step.

Meanwhile Hopf's own question was closed. A map $S^{2n-1}\to S^n$ whose fibres link exactly once makes $S^{n-1}$ something like a group, and the known cases were $n=2,4,8$: complex numbers, quaternions, octonions. J. F. Adams [announced](/refs/Adams1958/) in April 1958
that there are no others, and [the proof](/refs/Adams1960/) followed in 1960, more than eighty pages about secondary cohomology operations.

Then Adams returned to $J$. Four papers called *On the groups $J(X)$*, between [1963](/refs/Adams1963/) and [1966](/refs/Adams1966/), measure the image of $J$: from below by invariants from K-theory, from above by a conjecture, now named after Adams. The
result: in degree $4k-1$ the image is cyclic, and its order is the denominator of $B_{2k}/4k$, where $B_{2k}$ is a Bernoulli number. In degree 3 that is $\frac16\cdot\frac14=\frac1{24}$, and the third stem is $\mathbb{Z}/24$. For every second $k$ a factor 2 remained undecided. [Mahowald](/refs/Mahowald1967/) removed it in some cases in 1967. [Quillen](/refs/Quillen1971/) proved the conjecture
in 1971, and with it the factor went away; but Quillen's paper says nothing about stable stems, and a reader who looks there for the order of a homotopy group will not find it. This is common in our collection. The paper that settles a value
is often not one that states it.

With $J$ understood, a stem has two parts: the image of $J$, periodic and given by a formula, and the rest, for which there is no formula to this day. The rest matters for geometry. A sphere can carry several *smooth structures*: the same topological space, but with different ideas of which functions are
differentiable. [Kervaire and Milnor](/refs/KervaireMilnor1963/) showed in 1963 that the smooth structures on a sphere of
dimension above 4 form a finite group with two parts. One is counted by Bernoulli numbers, the other sits in the stable stem modulo the image of $J$ and is either all of it or half. Which of the two depends on an invariant that Kervaire had used in 1960. We come back to it.

## Tables

In 1955 J. H. C. Whitehead organized a meeting for young topologists in Oxford. Toda, who had spent the year before in France, drew a large empty table of the groups $\pi_{n+r}(S^n)$ on the blackboard and began to fill it, first with what everybody knew, then with what nobody
knew. At a cyclic group of order 32, a record at the time, the audience clapped. Hopf was sitting in the front row and wanted to know if one of the statements, that no map $S^{31}\to S^{16}$ has Hopf invariant one, was a theorem or a hope. John Moore said that it was solid, and since Hopf's English was not American, others had to translate.
Adams told this story in 1990, in a talk on Toda's work printed in the proceedings of a conference for Toda; it is our only source for it.

The table became a book, [*Composition Methods in Homotopy Groups of Spheres*](/refs/Toda1962/), in 1962. It gives all groups up to the 19th stem, and it is the work the atlas cites most for relations between elements. Its main tool is the
bracket. If $f$, $g$, $h$ are maps with $gf$ and $hg$ both deformable to a point, the two deformations glue to a new map one dimension higher, $\langle h,g,f\rangle$. So a relation in one stem makes an element in another. In all the comparisons behind the atlas we have found no wrong group in the
book's tables, only [a misprinted index](/corrections/toda_1962_theorem_7_7_index/). An earlier appendix of Toda's was less lucky: [two lines of it](/corrections/toda_1956_appendix_ii/), in the [paper of 1956 on the double suspension](/refs/Toda1956/), fit no reading of the notation, and the
[next paper](/refs/Toda1958III/) replaced them.

Then began what we would call a school, if only because the papers cite one another like a relay. It started with [stem 20](/refs/MimuraToda1963/), by Mamoru Mimura and Toda in 1963, and by 1979 Nobuyuki [Oda](/refs/Oda1979/) had carried it to stem 31, with stops at
[21 and 22](/refs/Mimura1965/) and at [23 and 24](/refs/MimuraMoriOda1975/). Each step is a paper of dozens of pages that computes, sphere by sphere, one or more rows of a table. What Oda had left open in stem 31 was filled in by [Inoue and Mukai](/refs/InoueMukai2012/) in 2012, and
stem 32 by [Miyauchi and Mukai](/refs/MiyauchiMukai2017/) in 2017. So one row, from 31 to 32, took thirty-eight years. The paper of 2017 says that its method is the classical one, Toda's.

The same people computed the groups that act: small unitary and symplectic groups ([1964](/refs/MimuraToda1964/), [1978](/refs/Oda1978/), [1978](/refs/Furukawa1978/)), the five exceptional Lie groups $G_2$ to $E_8$ ([1967](/refs/Mimura1967/), [1968](/refs/KachiNagoya1968/), [1970](/refs/MimuraToda1970/)), and the rotation
groups, a relay of its own that runs from [Kachi](/refs/Kachi1968/) in 1968 through [1999](/refs/KachiMukai1999/), [2000](/refs/KachiMukai2000/) and [2006](/refs/HiratoKachiMukai2006/) to a [long preprint by six authors](/refs/YangHiratoLeeMiyauchiMukaiOhara2026/) in 2026.

The preprint opens with a preface by Juno Mukai. It remembers an office at Kyushu University in 1964, the year of the Tokyo Olympics, where a partition was covered with handwritten excerpts from Toda's book, the "Red Book"; and it remembers Toda, who died in February 2026, lecturing on
Mimura's stems 21 and 22, or drawing up tables of what others had computed.

Late in the relay, others check the early runners. [Yang and Wu](/refs/YangWu2024/) settled in 2024 three groups of the 33rd stem that Oda had left open in 1979. For one of them, $\pi_{39}(S^6)$, Oda's [announcement of 1977](/refs/Oda1977II/)
had [one generator too few](/corrections/oda_1977_pi_39_s_6/). In September 2026 [Baer](/refs/Baer2026/) put out bounds for the 2-primary groups of all spheres up to stem 50, found by a program that knows nothing of brackets. In the disputed cell it confirms the order that Yang and Wu had found.

## One prime at a time

Finite abelian groups split into their parts at the primes, and Serre's method had made it possible to work on one prime alone. At odd primes the groups are thin: for $p=3$ the first class sits in stem 3, for $p=5$ in stem 7, in general in stem $2p-3$. One can go far, and one
can go wrong far out.

Stable stems can be multiplied, by composing maps, so a few elements generate many. At an odd prime $p$ the first element is called $\alpha_1$, and the first that does not come from $J$ is $\beta_1$. Toda had the odd-primary stems in [papers of 1958](/refs/Toda1958III/) and [1959](/refs/Toda1959/) up to about $2p^2(p-1)$.
There a single question blocked the way: is the product $\alpha_1\beta_1^p$ zero? For $p=3$ this lies in stem 33. In 1966
[Joel Cohen's thesis](/refs/Cohen1966/) gave the stems far beyond that point, with $\alpha_1\beta_1^3\neq0$. In 1967 [Toda](/refs/Toda1967/) proved that the product is zero for every odd $p$. With it [several classes in Cohen's list](/corrections/cohen_1966_three_primary_stems_33_34/) disappear. A second proof, a [year later](/refs/Toda1968PJA/), used a new idea, extended powers: a map from $X$ to a sphere gives a map between twisted $p$-fold products of the two. Three long papers *On iterated suspensions* ([I](/refs/Toda1965/), [II](/refs/Toda1966/), [III](/refs/Toda1968/)) carried the results down to all odd
spheres. The third states one of its theorems in two versions, for either value of the product.

The idea had a second use. Michael Barratt had conjectured that every element of positive stem is nilpotent: multiply it with itself often enough and it dies. [Goro Nishida](/refs/Nishida1973/) proved it in 1973, with extended powers.

Meanwhile the question changed from single elements to families: one construction that gives an element for every $t=1,2,3,\dots$, and so says something about infinitely many stems at once. The $\alpha_t$ come from $J$. [Larry Smith](/refs/Smith1970/) made a family $\beta_t$ for $p>3$ in 1970, by way of complex bordism. For the next family, $\gamma_t$,
already the first member was a puzzle. According to [Thomas and Zahler](/refs/ThomasZahler1974/), Toda announced in October 1971 that $\gamma_1=0$, while
they had proved in June 1972 that $\gamma_1\neq0$; for a time there were two proofs of opposite statements, and nobody could find a serious mistake in either (p. 189). [Oka and Toda](/refs/OkaToda1975/) ended this in 1975. Their paper had been meant to prove $\gamma_1=0$, they write,
and concluded the opposite (p. 115).

[Miller, Ravenel and Wilson](/refs/MillerRavenelWilson1977/) showed in 1977 that these families belong to one pattern: the $\alpha$'s are the first layer of it, the $\beta$'s the second, the $\gamma$'s the third, each with its own kind of periodicity, and for $p>5$ all
$\gamma_t$ are non-zero. From this [Ravenel](/refs/Ravenel1984/) drew a set of conjectures in 1984. Most were proved soon after, by Devinatz, Hopkins and Smith; those papers are famous, and as
no value of ours rests on them, they are not in our collection. One conjecture stayed open, the telescope conjecture: two ways to isolate the $n$-th layer should agree. For the first it was known. In 2023 [Burklund, Hahn, Levy and Schlank](/refs/BurklundHahnLevySchlank2023/) showed that it
fails for every other layer and at every prime. Thirty-nine years had passed.

A quieter question ran beside this: on a fixed sphere, how large can the order of an element be? At odd primes it went from [Toda's bound of 1956](/refs/Toda1956/) to the exact answer of [Cohen, Moore and Neisendorfer](/refs/CohenMooreNeisendorfer1979DoubleSuspension/) in 1979, for $p>3$, which halves Toda's exponent; [Neisendorfer](/refs/Neisendorfer1981/) added $p=3$. At the prime 2 the best possible bound is
still unknown. The [essay on exponents](/notes/exponents/) follows this thread.

## The machine

At the prime 2 the stable stems are crowded, and the walk up the spheres becomes long. Adams had given another way in: a spectral sequence that starts from a table one can compute by pure algebra and ends at the stable stem. Between the two lie the differentials, and no algorithm
is known that produces them all.

[Peter May](/refs/May1965/) computed the algebra far enough for the stems up to 28 in 1965. [Mahowald and Tangora](/refs/MahowaldTangora1967/) went to 45 in 1967, and with [Barratt](/refs/BarrattMahowaldTangora1970/) in 1970 they corrected a part of that. Mark Mahowald also [noted in 1967](/refs/Mahowald1967Metastable/) that a large
computer had been put to work on the algebra. From here on the history can be put into one table. It lists how far each source claims to go, and which of its stems the later ones changed.

| Printed | Source | Stable stems | Stems changed later, at the prime 2 |
|---|---|---|---|
| 1938 | Pontrjagin's notes (not read by us) | 1 and 2 | [2](/corrections/pontryagin_pi_5_s_3_zero/) |
| 1962 | [Toda](/refs/Toda1962/) | to 19 | none known to us |
| 1965 | [May](/refs/May1965/) | to 28 | [23](/corrections/may_1965_stem_23/) |
| 1967 | [Mahowald and Tangora](/refs/MahowaldTangora1967/) | 29 to 45 | [33, 34, 37, 38, 40, 41](/corrections/mahowald_tangora_1967_table_1_1_2/) |
| 1970 | [Barratt, Mahowald and Tangora](/refs/BarrattMahowaldTangora1970/) | 30 to 45 | [37, 38](/corrections/mahowald_tangora_1967_table_1_1_2/) |
| 1990 | [Kochman](/refs/Kochman1990/) | to 64 | [51](/corrections/kochman_1990_stem_51/), [55 to 57, 61 to 64](/corrections/kochman_1990_stems_55_64/) |
| 1995 | [Kochman and Mahowald](/refs/KochmanMahowald1995/) | 54 to 64 | [56, 57, 62 to 64](/corrections/kochman_mahowald_1995_stems_56_64/) |
| 2020 | [Isaksen, Wang and Xu](/refs/IsaksenWangXu2020PNAS/), survey | to 90, with gaps | [40](/corrections/iwx_stem_40_two_versions/) (a slip) |
| 2023 | [Isaksen, Wang and Xu](/refs/IsaksenWangXu2023/) | to 90, with gaps | [70, 71](/corrections/iwx_2023_stems_70_71/) |

Read the last column as a map of where the subject is hard, not as marks for the authors. Each correction was possible because there was a line to correct. In these lines the errors sit near the edge of what could be computed at the time. Whether
they have become rarer we cannot say: the later lines have also had less time to be corrected.

Stanley Kochman's book of 1990 has *A Computer-Assisted Approach* in its title. Programs in Fortran did the linear algebra, but at two points of the procedure a person had to step in. The method computes each stem from the ones before, so an error travels: when
Kochman and Mahowald found in 1995 that one product in stem 55 is zero, the stems up to 64 had to be done again. For some twenty years their paper was the reference for the range above 45.

[Daniel Isaksen](/refs/Isaksen2019StableStems/) reopened it in 2014, with a tool from geometry which the chapter after next explains, and proved the stems up to 59 anew, all but one differential. Two of Isaksen's remarks against Kochman did not hold: [Wang and Xu](/refs/WangXu2018/) showed in 2018 that [Kochman had been right](/corrections/isaksen_stable_stems_eta_extensions_45_50/). They
had already proved, in [2017](/refs/WangXu2017/), that the 61st stem is zero at the prime 2, as Kochman and Mahowald's table said. With older results it follows that $S^{61}$ has only one smooth structure and that among the odd spheres only $S^1$, $S^3$, $S^5$ and $S^{61}$ do.
For the even spheres of dimension below 140 the same question is answered too, except for $S^4$: only 2, 6, 12 and 56 ([Behrens, Hill, Hopkins and Mahowald](/refs/BehrensHillHopkinsMahowald2020/)).

In 2020 the three together reached stem 90. Their survey says that the new method leaves more to machines, and is less open to human error for that reason. Much was still done by hand, and in 2024 [Burklund, Isaksen and Xu](/refs/BurklundIsaksenXu2024/) had to correct two stems. In the same year [Lin, Wang and Xu](/refs/LinWangXu2024Machine/) published something of a new sort: not a table with proofs, but [a dataset](/refs/LinWangXu2024Dataset/) in which a program writes down a reason for each differential it finds, for the sphere and dozens of other spectra
at the same time, so that what is learned about one can be passed to the next. For the atlas it is a second computation to compare the tables with, though not one by strangers: two of its authors
are also authors of the tables, and the correction of the stems 70 and 71 came from it.

One question about all stems was decided on the way, against expectation. The algebra at the start is arranged in lines, and there was a conjecture that only finitely many classes on each line live to be homotopy classes ([Li, Shi, Wang and Xu](/refs/LiShiWangXu2017/) recall it, §1). [Mahowald](/refs/Mahowald1977/) produced an infinite
family on the second line in 1977. A modified conjecture, due to Minami, is open; [Burklund and Xu](/refs/BurklundXu2023/), [Benson and Li](/refs/BensonLi2026Uniform/) and [Li and Li](/refs/LiLi2026EFamily/) have settled single families since 2023.

## An involution enters

Put a reflection on each sphere, reversing some of the coordinates, and ask only for maps that respect it. There are now two numbers to vary, the dimension and the number of reversed coordinates, and a plane of stable groups instead of a line. [Glen Bredon](/refs/Bredon1967/) announced
the first results in 1967, and [a second report](/refs/Bredon1968/) followed in 1968. The first has no proofs and the second leaves most of them out, as too complicated to be given there. The groups were tied to older ones: both papers use the manifolds of frames whose homotopy groups Paechter had tabulated.

Each such map has a shadow, the map between the fixed points. Bredon asked which classical stems occur as shadows and conjectured the answer for the zeroth; [Peter Landweber](/refs/Landweber1969/) proved it in 1969. [Graeme Segal](/refs/Segal1971/) set out the theory for every finite group in 1971, in a lecture with few proofs. [Shôrô Araki and Kouyemon Iriye](/refs/ArakiIriye1982/)
finally computed: two papers of 1982, one stem after another, up to 11, with [tables to 13](/refs/Iriye1982/). At one place they [disagree with the announcement](/corrections/bredon_1967_kernel_at_8_8/): Bredon has $\mathbb{Z}/16$, they prove $(\mathbb{Z}/2)^4$, the same order and another group.

Then our collection falls silent. Tom Dieck's [book](/refs/tomDieck1987/) of 1987 and the [volume edited around May](/refs/May1996/) in 1996 lay down the theory, but no new table of these groups appears for thirty-five years. When [Dugger and Isaksen](/refs/DuggerIsaksen2017/) took it up again in 2017, their
first table summarizes Araki and Iriye. After that it went quickly: [Belmont, Guillou and Isaksen](/refs/BelmontGuillouIsaksen2020/), [Behrens and Shah](/refs/BehrensShah2020/), and [Guillou and Isaksen](/refs/GuillouIsaksen2024/) in 2024 with the stems up to 25 in the region that no comparison reaches. Why the silence, and why
the return? We can only answer the second. The new papers do not start from the reflection. They come from algebraic geometry.

## Spheres over a field

If one builds homotopy theory for algebraic varieties, with the affine line in the role of the interval, there are two circles: the usual one, and the line without its origin. Over the complex numbers the second is also a circle, up to deformation; over the real numbers it is two points,
exchanged by a reflection. So spheres over a field carry two numbers as well, and over $\mathbb{C}$ or $\mathbb{R}$ they map to the ordinary and to the reflected ones.

The foundational paper of Morel and Voevodsky is not in our collection, for the usual reason: no value rests on it. For us the subject begins with [seventeen conjectures by Vladimir Voevodsky](/refs/Voevodsky2002/) in 2002 and with [Fabien Morel's](/refs/Morel2004Pi0/) announcement, in 2004, of the zeroth
stem. Over a field it is not $\mathbb{Z}$. It is the group of quadratic forms over the field, and with all weights together a ring that Morel called Milnor–Witt K-theory. The full account is a [book of 2012](/refs/Morel2012/). A map of topological spheres has a degree, a whole number; a map of these spheres
has a quadratic form as its degree: squaring, $x\mapsto x^2$ on the projective line, has as its degree not the number 2 but a form of rank 2. One of our youngest sources, by [Ormsby](/refs/Ormsby2026Pi0/) in 2026, proves the result again for infinite perfect fields of characteristic other than 2, with framed points, which is to say with Pontrjagin's picture.

The next stems were slower. [Röndigs, Spitzweck and Østvær](/refs/RondigsSpitzweckOstvaer2019/) found the first over every field of characteristic other than 2 in 2019, after [Ormsby and Østvær](/refs/OrmsbyOstvaer2014/) had done fields of low cohomological dimension in 2014, and [the second](/refs/RondigsSpitzweckOstvaer2024/) in 2024. Unlike the classical first and second stems, these depend on the field and its arithmetic. On single
spheres, [Asok and Fasel](/refs/AsokFasel2014Duke/) computed the first groups in order to classify algebraic vector bundles, a problem of algebra that a version of Freudenthal's theorem, by [Asok, Bachmann and Hopkins](/refs/AsokBachmannHopkins2023/), now helps to solve. Here too the record has its corrections. One proof of 2014 composed two maps that do not fit together; with Hopkins,
[the authors found and repaired it](/corrections/asok_fasel_2014_thm_7_4_proof/) in [2025](/refs/AsokFaselHopkins2025/), and the statement stands. A gap in the theory's Hurewicz theorem, in degree 1 over perfect fields, was [closed in December 2026](/corrections/morel_remark_5_42_degree_one_hurewicz/), in two preprints by different authors.

The new theory also pays back to the old one. [Marc Levine](/refs/Levine2014/) proved that over an algebraically closed field of characteristic 0 the ordinary stems sit inside the motivic ones without change. So one can go to $\mathbb{C}$, compute there, where the extra weight separates things that classically
fall together, and come back. [Dugger and Isaksen](/refs/DuggerIsaksen2010/) did this in 2010 and got new proofs of old differentials. The second number, the weight, is recorded by an element $\tau$: multiplying with it changes the weight and nothing else. Ordinary topology does not see weights,
which amounts to setting $\tau=1$. What if one sets it to 0 instead? [Gheorghe, Wang and Xu](/refs/GheorgheWangXu2021/) proved that the
result is pure algebra: its differentials are those of an algebraic spectral sequence, which a program can compute in a large range. This is the tool that carried the stable stems from 61 to 90. The computations beyond stem 61 in our table start from here.

The same detour revived the reflections. Over $\mathbb{R}$ a variety has complex points with conjugation, a space with an involution. Most of the papers on $C_2$ after 2017 compute over $\mathbb{R}$ first ([Belmont and Isaksen](/refs/BelmontIsaksen2022/)) and carry the answer over; for the region where
the two theories differ, Guillou and Isaksen add the missing part directly.

## The quadratic form comes back

In 1960 Michel Kervaire described [a closed manifold of dimension 10 that has no differentiable structure](/refs/Kervaire1960CMH/). The proof attaches to certain manifolds of dimension 10 a number, $0$ or $1$, shows that for smooth ones it is $0$, and builds one where it is $1$. The same can be done in the dimensions $4k+2$. The number is the Arf invariant of a quadratic form on
the middle homology with coefficients in $\mathbb{Z}/2$. For framed surfaces, Hill, Hopkins and Ravenel note, that form is Pontrjagin's $\varphi$. What had been a mistake in dimension 2 was now a question in every dimension $4k+2$: is there a framed manifold with invariant one?

In dimension 2 there is, the torus of the first chapter. That is why the second stem is not zero. In dimensions 6 and 14 there are products of spheres again, $S^3\times S^3$ and $S^7\times S^7$. The answer decides the factor 2 that Kervaire and Milnor had to leave open in 1963.

[William Browder](/refs/Browder1969/) proved in 1969 that all other examples must have a dimension $2^{j+1}-2$, and turned the question into one about a single class, $h_j^2$, on the second line of the Adams spectral sequence. So the tables could speak. Dimension 30 came out of the computations of Mahowald and Tangora; dimension 62 from
[Barratt, Jones and Mahowald](/refs/BarrattJonesMahowald1984/) in 1984, with a second proof by [Xu](/refs/Xu2016/), printed in 2016. The approach then was to build each example from the one before, without end.

In 2009 Hill, Hopkins and Ravenel announced that there is an end. From dimension 254 on, no such manifold exists; their [paper](/refs/HillHopkinsRavenel2016/) appeared in 2016, and [Miller](/refs/Miller2010Bourbaki/) explained it to the Séminaire Bourbaki in 2010. The proof uses a spectrum with an action of the group of order 8. Theory with group actions, the
quiet field of the chapter before last, had settled a question about ordinary manifolds.

One dimension was left, 126. In December 2024 [Lin, Wang and Xu](/refs/LinWangXu2024/) gave the answer: yes. The proof rests on the machine's dataset; the last cases near stem 126 are settled by new theorems and by hand. So the list is complete: 2, 6, 14, 30, 62, 126. The authors note that no explicit framed manifold is known for 62 or for 126.

## The second stem, once more

Freudenthal had noticed in 1938 that a proof was missing. Today there are programs that accept no statement without one.

[Guillaume Brunerie's thesis](/refs/Brunerie2016/) of 2016 proves in homotopy type theory, a language in which spaces are basic objects of logic, that $\pi_4(S^3)$ is $\mathbb{Z}/2$. The first half shows that there is a number $n$ with $\pi_4(S^3)\cong\mathbb{Z}/n$, and the proof is constructive, so $n$ could in principle
be computed by running it. The second half proves $n=2$ by hand. It uses James's words and Hopf's invariant.

The atlas keeps its own list of what has been checked by the proof assistant Lean: [{{proved}} statements](/lean/) at the moment.  Hopf's $\pi_3(S^2)\cong\mathbb{Z}$ is there, Freudenthal's suspension theorem, the first stem. And on 20 December 2026 the second stem was added:
[$\pi_{n+2}(S^n)\cong\mathbb{Z}/2$ for all $n\geq3$](/classical-unstable/f/serre_stem_2/). The proof takes the homology of loop spaces as its way, not framed surfaces, so it does not meet the quadratic form. But the zero of 1938 can no longer be entered.

After ninety years, then, the part of the table that a machine has checked from the ground ends about where Freudenthal's paper ended. The third stem, $\mathbb{Z}/24$, which Serre had in 1953, is not there yet.

## What this history does not see

The collection was made for one purpose, to support values of homotopy groups of spheres and of the groups acting on them. What did not serve that is missing, however important. There is nothing on how homology and cohomology came about, nothing on Čech's and Hurewicz's definitions of homotopy
groups, nothing by Thom, Cartan or Hilton, and no founding paper of K-theory, rational homotopy theory, model categories or $\infty$-categories. Nilpotence and periodicity, and the beginnings of motivic homotopy theory, are named above only because the story breaks without them. Pontrjagin's own notes are not among our sources:
we have the statements from Freudenthal, from the two Whiteheads, from Eckmann's review of the correction in *Mathematical Reviews*, and from Hill, Hopkins and Ravenel.

The collection is also uneven in time. More than half of it was printed after 2009, and only {{gap}} works come from the 1980s and 1990s together. Part of that is our own doing: we searched the present for corrections and the 1960s for tables. So the silences we describe are silences of this collection first. That no table of the groups
with involution appeared between 1982 and 2017 is what we found, not what we can prove. The papers we use are written in English, French and German, and we met Japanese and Soviet mathematics only where it was written or translated for others.

Better histories exist for much of this. J. P. May's *Stable algebraic topology, 1945–1966* tells how the ideas came about, by one who was there; Hill, Hopkins and Ravenel give the history of the Kervaire problem; Wang and Xu give an account of the stems at each prime in their paper on the 61st (§2), which we used to check ours. Of the volume *History of Topology* edited by
James we saw only the table of contents, and Dieudonné's book not at all, so we say no more about them. What none of those we read sets out to do is to follow the wrong values. That is something a table can teach: a theorem is proved once, but a number is believed again by everyone who uses it, and for twelve years a zero was.

Page numbers are given where we looked a statement up; the sentences that compare or guess are ours. If you know better, [tell us](/contribute/).
