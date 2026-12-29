The root invariant takes a class of the stable stems and returns another one, in a higher stem. Applied again and again it runs through the Hopf maps:

$$
2\;\mapsto\;\eta\;\mapsto\;\nu\;\mapsto\;\sigma\;\mapsto\;\sigma^2 .
$$

Mark Mahowald introduced it, and it is also called the Mahowald invariant. It comes from a theorem that rebuilds the sphere from real projective spaces.

## Projective spaces that go down for ever

Let $P_n=\mathbb{RP}^\infty/\mathbb{RP}^{n-1}$, which has one cell in each dimension from $n$ on. Cells far apart do not notice where they start: up to a shift, a finite piece of $P_n$ depends only on $n$ modulo a power of 2. This is James periodicity. It gives a meaning to $P_n$ for negative
$n$, as a stable object. Dividing out the lowest cell gives maps

$$
\cdots\to P_{-3}\to P_{-2}\to P_{-1}.
$$

**Lin's theorem** says that the limit of this tower is the sphere $S^{-1}$, completed at 2 [@Behrens2007Root, Theorem 4.1, p. 9; @MahowaldRavenel1987Global, Theorem 10, p. 11]. So the sphere, whose groups we want to know, is spread out over infinitely many cells.

## The definition

Take a class $\alpha$ in the stem $\pi^s_t$, for $t>0$ or for $\alpha$ an even number in stem 0. It is a map $S^{t-1}\to S^{-1}$. Follow it into $P_{-1}$, $P_{-2}$, $P_{-3}$ and so on. At first it is zero there; by Lin's theorem it cannot stay zero for ever. Let $N$ be the first number for which

$$
S^{t-1}\xrightarrow{\ \alpha\ }S^{-1}\to P_{-N}
$$

is not zero. One step before it was zero, so the map comes from the lowest cell $S^{-N}$. The map $S^{t-1}\to S^{-N}$ found in this way is the root invariant $R(\alpha)$ [@Behrens2007Root, Definition 4.2, p. 9]. Its stem is $t+N-1$.

There may be several such maps, so $R(\alpha)$ is a set of classes, a coset. As usual we name one element of it. All values here are at the prime 2 and up to an odd factor, unless we say otherwise.

## The first case by hand

We compute $R(2)$. This is our own version of a known argument.

- In $P_{-1}$ the cell of dimension 0 is glued to the cell of dimension $-1$ by a map of degree 2. So twice the lowest cell is zero, and $N\geq2$.
- In $P_{-2}$ the cell of dimension 0 is glued to two cells: by degree 2 to the one in dimension $-1$, and by $\eta$ to the one in dimension $-2$. The second is seen by $\mathrm{Sq}^2x^{-2}=\binom{-2}{2}x^0=3x^0\neq0$.
- So in $P_{-2}$ twice the class of the cell in dimension $-1$ equals $\eta$ on the lowest cell. It is not zero: the group $\pi_{-1}(P_{-2})$ is $\mathbb{Z}/4$.

Hence $N=2$ and $R(2)=\eta$. The two groups were $\mathbb{Z}/2$ and $\mathbb{Z}/4$, and 2 is zero in the first and not in the second.

## The powers of 2

For $R(2^i)$ the answer is known for every $i$ [@Behrens2007Root, p. 23; @MahowaldRavenel1987Global, p. 12]. The stem depends on $i$ modulo 4:

| $i$ modulo 4 | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| stem of $R(2^i)$ | $2i-1$ | $2i-1$ | $2i-2$ | $2i-3$ |

The first values are

| $\alpha$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
|---|---|---|---|---|---|---|---|
| $R(\alpha)$ | $\eta$ | $\eta^2$ | $\eta^3=4\nu$ | $8\sigma$ | $\mu$ | $\eta\mu$ | $\eta^2\mu=4\zeta$ |
| stem | [1](/classical-stable/stem/1/) | [2](/classical-stable/stem/2/) | [3](/classical-stable/stem/3/) | [7](/classical-stable/stem/7/) | [9](/classical-stable/stem/9/) | [10](/classical-stable/stem/10/) | [11](/classical-stable/stem/11/) |

Here $\mu$ lies in stem 9 and $\zeta$ generates the summand $\mathbb{Z}/8$ of stem 11. For $i\equiv0$ and $i\equiv3$ modulo 4 the value is the element of order 2 in the [image of J](/notes/image-of-j/). So the powers of 2 walk along the edge of the image of J and its companions, four steps for every eight stems.

**A test (ours).** If $R(2^i)$ sits on the cell $-N$, then $2^i$ is not zero in $\pi_{-1}(P_{-N})$, and the next higher power of 2 is zero there until its own cell is reached. So the stems above predict the order of the lowest map $S^{-1}\to P_{-N}$. Mahowald printed the groups
$\pi_{-1}(P_{-N})$ in 1967, for other purposes [@Mahowald1967Metastable, Table 4.1, p. 6]:

| $N$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| order predicted | 2 | 4 | 8 | 16 | 16 | 16 | 16 | 32 | 32 |
| orders of the summands | 2 | 4 | 8 | 16, 4 | 16 | 16 | 16, 2 | 32, 8, 2 | 32, 2 |

The largest summand has the predicted order each time. The same table confirms our [groups of $\operatorname{SO}(n)$](/classical-so/) in degrees 30 to 36.

## One step further

Mark Behrens computed the values on the next classes [@Behrens2007Root, Theorem 11.1, p. 30]:

| $\alpha$ | stem | $R(\alpha)$ | stem |
|---|---|---|---|
| $\eta$ | 1 | $\nu$ | 3 |
| $\eta^2$ | 2 | $\nu^2$ | 6 |
| $\nu$ | 3 | $\sigma$ | 7 |
| $2\nu$ | 3 | $\eta\sigma$ | 8 |
| $4\nu=\eta^3$ | 3 | $\nu^3$ | 9 |
| $\sigma$ | 7 | $\sigma^2$ | 14 |
| $2\sigma$ | 7 | $\eta_4$ | 16 |
| $4\sigma$ | 7 | $\eta\eta_4$ | 17 |
| $8\sigma$ | 7 | $\eta^2\eta_4$ | 18 |
| $\eta\sigma$ | 8 | $\nu^*$ | 18 |
| $\eta^2\sigma$ | 9 | $\nu\nu^*$ | 21 |
| $\mu$ | 9 | $\nu\bar\kappa$ | 23 |
| $\eta\mu$ | 10 | $\kappa^2=\varepsilon\bar\kappa$ | 28 |
| $\zeta$ | 11 | $\nu^2\bar\kappa$ | 26 |
| $2\zeta$ | 11 | $\bar q$ | 32 |
| $4\zeta=\eta^2\mu$ | 11 | $\eta\bar q$ | 33 |

The theorem speaks of classes $\bar\alpha_{i/j}$; the translation into $\mu$ and $\zeta$ is ours. Some of the values may have more than one element. The class $\eta_4$ belongs to [Mahowald's infinite family](/notes/eta_j_family/), and $\bar q$ lies in stem 32.

Two rules can be read off. The stem at least doubles in every row. This is a theorem of Jones for all elements, and at every prime there is a similar bound [@Miller1990Jones, (1.5), (1.6) and (1.8), pp. 211–212]. And doubling a class raises the stem: as long as $\alpha$ is zero in $P_{-N}$, so is $2\alpha$, and therefore $2\alpha$ is never seen before $\alpha$.

## At the prime 3

The same construction works at every prime, with the classifying space of the group with $p$ elements in place of $\mathbb{RP}^\infty$. At the prime 3 Behrens found the values on the first eight classes $\alpha_{i/j}$ of the image of J [@Behrens2006Root, Proposition 12.1, p. 45]:

| $\alpha$ | $\alpha_1$ | $\alpha_2$ | $\alpha_{3/2}$ | $\alpha_3$ | $\alpha_4$ | $\alpha_5$ | $\alpha_{6/2}$ | $\alpha_6$ |
|---|---|---|---|---|---|---|---|---|
| stem | 3 | 7 | 11 | 11 | 15 | 19 | 23 | 23 |
| $R(\alpha)$ | $\beta_1$ | $\pm\beta_1^2\alpha_1$ | $-\beta_{3/2}$ | $\beta_3$ | $\pm\beta_1^5$ | $\beta_5$ | $\beta_{6/2}$ | $-\beta_6$ |
| stem | [10](/classical-stable/stem/10/) | [23](/classical-stable/stem/23/) | [38](/classical-stable/stem/38/) | [42](/classical-stable/stem/42/) | [50](/classical-stable/stem/50/) | [74](/classical-stable/stem/74/) | [86](/classical-stable/stem/86/) | [90](/classical-stable/stem/90/) |

Here $3\alpha_{3/2}=\alpha_3$ and $3\alpha_{6/2}=\alpha_6$. One might expect $R(\alpha_i)=\pm\beta_i$. For $\alpha_4$ this cannot be, as $\beta_4$ does not exist. But $\beta_2$ does exist, in the stem 26, and still $R(\alpha_2)$ is another class, three stems below. So the root invariant can pass by the class that the algebra proposes.

One more value holds at every odd prime: $R(\beta_1)=\beta_1^p$ [@Behrens2006Root, Corollary 11.2]. For $p=3$ it goes from the stem 10 to the stem 30.

## At most three times the stem

The root invariant of an element in stem $n$ lies in stem $2n$ at least. Is there an upper bound? At the prime 2, Mahowald and Ravenel conjectured that it never more than triples the stem. (At 3 this fails: $\alpha_1$ goes from the stem 3 to the stem 10.) This is the same as an older conjecture of Bredon and Löffler, after completion at 2: a $C_2$-equivariant map from the sphere of $n$ trivial and $k$ sign directions to $S^0$ restricts to zero on the fixed points, if $k>2n>0$ [@BrunerGreenlees1995, Conjecture 1.3, p. 290]. The bound would be sharp: the values $R(\eta^2)=\nu^2$ and $R(\eta^3)=\nu^3$ in the table above are three times as far out.

Bruner and Greenlees tested the algebraic version in Ext on the elements of the stems below 30, by computer. It holds there [@BrunerGreenlees1995, §5, p. 294]. The conjecture is [open](/open/) as far as we know.

## What it is good for

**It climbs the chromatic ladder.** The stable stems are sorted by [height](/notes/the-chromatic-picture/). Multiplication by $p$ belongs to height 0, the image of J to height 1. The root invariant tends to raise the height by one. At odd primes it does so from the start [@Behrens2007Root, p. 10]:

- $R(p^i)=\alpha_i$ for $p\geq3$, from height 0 to height 1;
- $R(\alpha_i)=\beta_i$ for $p\geq5$, from height 1 to height 2.

These are the [families of the odd primes](/notes/odd-primes/). That the height goes up in general is a conjecture of Mahowald and Ravenel. At 2 it needs a start: $\eta$, $\nu$ and $\sigma$ all have height 1. Of the values in the table, all but $\nu$, $\sigma$, $\eta\sigma$ and
$\nu^3$ are periodic of height 2 [@Behrens2007Root, pp. 10 and 30].

**It appears with an involution.** The spaces $P_{-N}$ measure the difference between a [$C_2$-equivariant](/notes/c2-and-real-motivic/) stem and ordinary ones. Whether an ordinary class is the fixed-point part of an equivariant one in a given weight depends on the cell where its root invariant sits. The atlas uses this for
[$\pi^{C_2}_{15,12}$](/c2-stable/e/c2_stable_pi_15_12/). There are motivic versions too, over $\mathbb{R}$ and other fields [@Quigley2019Mahowald].

## What is open

Mahowald and Ravenel conjectured that $R(\theta_j)$ contains $\theta_{j+1}$ if both exist, where $\theta_j$ is a class of [Kervaire invariant one](/notes/kervaire-invariant-one/) [@MahowaldRavenel1987Global, p. 12]. The first cases are in the tables above: $\eta^2\mapsto\nu^2$. From $\nu^2$ on we have not looked up what is known. There is no
$\theta_7$, so the chain ends at $\theta_6$ at the latest.
