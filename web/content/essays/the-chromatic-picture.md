Much of the torsion in the stable stems comes in families that repeat with a fixed step. The chromatic picture sorts it by *height* $n=1,2,3,\dots$. Height 1 is essentially the [image of J](/notes/image-of-j/), and it is completely known. Higher
heights have longer periods and are much harder. The telescope conjecture said that two natural ways to isolate one height agree. This is true at height 1 and, by a preprint of 2023, false from height 2 on.

We work at one prime $p$; our example is $p=5$.

## Two families at the prime 5

The stems from 1 to 90 with 5-torsion, read off [the table of stable stems](/classical-stable/) and [a note on odd torsion](/notes/odd_torsion_outside_image_of_j/); for stem 86, where the table has no whole group, from the note alone.

| Stems | 5-primary part | Name |
|---|---|---|
| 7, 15, 23, 31, 47, 55, 63, 71, 87 | $\mathbb{Z}/5$ | image of J |
| [39](/classical-stable/stem/39/), [79](/classical-stable/stem/79/) | $\mathbb{Z}/25$ | image of J |
| [38](/classical-stable/stem/38/), [86](/classical-stable/stem/86/) | $\mathbb{Z}/5$ | $\beta_1$, $\beta_2$ |
| 45, 76, 83 | $\mathbb{Z}/5$ | $\alpha_1\beta_1$, $\beta_1^2$, $\alpha_1\beta_1^2$ |

Together the first two rows have step 8. The stems 38 and 86 are the start of a family with step 48: [the $\beta_t$](/classical-stable/f/mrw_beta_family_nonzero/) in stem $48t-10$ are nonzero for all $t\ge1$.

## Where a step comes from

It cannot come from multiplying by a stable element: by Nishida's theorem [every element of positive stem is nilpotent](/notes/nilpotence/). But finite complexes other than the sphere can have self-maps $\Sigma^dX\to X$, $d>0$, that are not nilpotent.

Let $S/5$ be the cofibre of $5\colon S\to S$, with cells in dimensions 0 and 1. Adams and Toda found a map $\alpha\colon\Sigma^8S/5\to S/5$ of which no iterate is zero. Include the bottom cell and pinch to the top one:

$$
S^{8t}\to\Sigma^{8t}S/5\xrightarrow{\ \alpha^t\ }S/5\to S^1.
$$

This is an element $\alpha_t$ of stem $8t-1$, and it is never zero. (In stem 39 it is 5 times a generator.) Now repeat the construction. The cofibre $V(1)$ of $\alpha$ has a top cell in dimension 10 and, by Smith and Toda, a self-map $\beta\colon\Sigma^{48}V(1)\to V(1)$. It gives $\beta_t$ in stem $48t-10$
[@Ravenel1992Orange, Examples 2.4.1 and 2.4.2].

Two theorems make this a pattern. They use the Morava K-theories $K(n)$ at $p$, homology theories with coefficients $\mathbb{F}_p[v_n^{\pm1}]$ and $|v_n|=2(p^n-1)$. For $p=5$ the degrees are 8, 48, 248, … A finite $p$-local complex has *type* $n$
if $K(n)$ is the first of $K(0)=H\mathbb{Q},K(1),K(2),\dots$ that does not vanish on it. The sphere has type 0, $S/5$ type 1, $V(1)$ type 2.

- **Nilpotence** (Devinatz, Hopkins, Smith). A self-map of a finite spectrum that is zero in complex bordism is nilpotent [@DevinatzHopkinsSmith1988, Corollary 2].
- **Periodicity** (Hopkins, Smith). Every finite $p$-local complex of type $n\ge1$ has a self-map that is an isomorphism on $K(n)$ and nilpotent on the other $K(m)$. Some iterate of such a *$v_n$-self-map* acts
  on $K(n)$ as a power of $v_n$ [@HopkinsSmith1998, Theorem 9 and Corollary 3.3].

The degree of that iterate is a multiple of $2(p^n-1)$, and so are the steps found this way. Often only a power of $v_n$ is available. At $p=2$ the Moore spectrum has a $v_1^4$-map and no smaller one [@Ravenel1992Orange, Example 2.4.1], which gives the step 8. At height 2 the atlas has
[families with step 192](/classical-stable/f/hm_kappa_bar_192_periodic/), the degree of $v_2^{32}$ [@CarrickDavies2025, footnote 3].

## What the K(1)-local sphere sees

The K(1)-local sphere $L_{K(1)}S$ keeps only what $K(1)$ sees. For odd $p$ it is the fibre of $\psi-1$ on a summand of $p$-complete K-theory, where $\psi$ is an Adams operation [@BarthelBeaudry2020, (4.4) and Remark 4.3].

For $p=5$ the summand has a $\mathbb{Z}_5$ in each degree $8k$, and with the choice of $\psi$ in the source, $\psi-1$ is multiplication by $6^{4k}-1$. For $k\neq0$ the cokernel appears one degree lower, in stem $8k-1$. For $k=1$ the number is $1295=5\cdot259$. In general it has one more factor 5 than $k$, so $k=5$ gives $\mathbb{Z}/25$. For $k=0$ the map is zero and leaves $\mathbb{Z}_5$ in the degrees 0 and $-1$. This is the whole answer [@BarthelBeaudry2020, p. 33]. Beside the stems:

| Stem | 5-primary part of $\pi^s$ | $\pi_*L_{K(1)}S$ |
|---|---|---|
| $-9$ | 0 | $\mathbb{Z}/5$ |
| 7 | $\mathbb{Z}/5$ | $\mathbb{Z}/5$ |
| 38 | $\mathbb{Z}/5$ | 0 |
| 39 | $\mathbb{Z}/25$ | $\mathbb{Z}/25$ |

At odd primes the image of J maps isomorphically onto the positive stems of the local sphere [@Chedalavada2026, p. 3; @Ravenel1984, Theorem 8.10(c) and Remark 8.12].
The $\beta_t$ become zero, and so do all their multiples, since the local groups in the stems $48t-10$ are zero (our own step).

At height 2 the answer is also computed for $p\ge5$ [@Behrens2012SE2, §1], and [it is far more complicated](/notes/beyond_k2_local_sphere/).

## Putting the heights together

Let $L_nS$ be the localization that keeps the heights $0,\dots,n$. The limit of the tower $\dots\to L_2S\to L_1S\to L_0S$ is the $p$-local sphere [@Ravenel1992Orange, Theorem 7.5.7]. Every nonzero class is seen at some finite stage [@Ravenel1992Orange, (8.6.2)].

## The telescope conjecture

Take a finite complex $X$ of type $n$ with a $v_n$-self-map $v$. There are two ways to keep only height $n$:

- the *telescope* $v^{-1}X$, in which $v$ is made invertible. Its homotopy groups record the elements of $\pi_*X$ that no power of $v$ kills.
- the localization $L_{K(n)}X$, which one can hope to compute, from formal groups.

There is a map $v^{-1}X\to L_{K(n)}X$. The telescope conjecture says that it is an equivalence [@Ravenel1992Orange, 7.5.5]; Ravenel's first version, of 1984, is in terms of Bousfield classes [@Ravenel1984, 10.5].

| Height | State, at every prime | Source |
|---|---|---|
| 0 | true, trivially | [@Ravenel1992Orange, p. 76] |
| 1 | proved, published | [@Ravenel1984, Theorem 10.12]; Mahowald ($p=2$) and Miller ($p$ odd), as credited in [@BurklundHahnLevySchlank2023, p. 3] |
| $\ge2$ | disproved, in a preprint | [@BurklundHahnLevySchlank2023, Theorem A] |

The disproof, by Burklund, Hahn, Levy and Schlank, is on the arXiv since October 2023; in December 2026 we found no journal version.

By the thick subcategory theorem [@HopkinsSmith1998, Theorem 7] the conjecture holds, at a given prime, for all complexes of type $n$ if it holds for one [@Ravenel1992Orange, p. 76]. So for $n\ge2$ it fails for every one, by our own step: if it held for all, the telescopes would have the Bousfield class of $K(n)$, by the smash product theorem [@Ravenel1992Orange, 7.5.6], against Theorem A. So the telescope of $\beta$ on $V(1)$ at $p=5$ is not the K(2)-local $V(1)$.

## What the failure means for the tables

No entry of the atlas assumes the conjecture.

What is lost is a guarantee: we no longer know that K(2)-local computations find every family of height 2. The height of a class can be defined by telescopes or by the $L_nS$. The two would agree if the conjecture were true [@Ravenel1992Orange, pp. 76–77]; our sources do not say whether they differ on a class of the stems.
