The homotopy groups of a single sphere look wild. But a part of them repeats with a fixed step for ever, and this part is completely known, for every sphere and every prime. Here we say what it is, and hold it against our tables. Where it is missing at the beginning, a pattern shows as well.

## Cutting out what repeats

Work at one prime $p$. Adams found a map between suspensions of the space $S^{m}\cup_{p}e^{m+1}$ that raises the degree by $q=2p-2$ (by 8 for $p=2$) and can be repeated for ever without becoming zero. It is the periodicity of height 1 in the [chromatic picture](/notes/the-chromatic-picture/), called $v_1$. With maps out of such spaces one can define, for a space $X$, groups

$$
v_1^{-1}\pi_i(X;p),
$$

which keep what survives multiplication by $v_1$ again and again and forget the rest [@Davis1995Computing, Definition 2.2, p. 6]. They are defined for negative $i$ too. For spheres and for the classical groups there is a map from the ordinary homotopy groups to these *periodic* ones, and each periodic group is a direct summand of an ordinary homotopy group in some higher degree of the same space [@Davis1995Computing, Proposition 2.4, p. 6].

So whatever stands in the periodic groups also stands, sooner or later, in the real ones.

## Odd primes

The periodic groups of spheres can be computed, by a theorem of Mahowald at 2 and of Thompson at odd primes [@Davis1995Computing, Theorem 3.1, p. 7]. Write the degree as $2n+1+i$, so that $i$ is the stem. For odd $p$ [@Davis1995Computing, Theorem 4.2, p. 22]:

$$
v_1^{-1}\pi_{2n+1+i}(S^{2n+1};p)\cong\mathbb{Z}/p^{\min(n,\,\nu_p(a)+1)}\quad\text{for }i=qa-2\text{ and }i=qa-1,
$$

and it is zero for all other $i$. Here $\nu_p(a)$ is the exponent of $p$ in $a$.

In the stem $qa-1$ this is the [image of J](/notes/image-of-j/), cut off at $p^n$ because [no element of $S^{2n+1}$ has a higher order](/notes/exponents/#odd-primes). The stem $qa-2$ is a surprise: stably there is no such class. On $S^3$ at the prime 3 we see

| stem $i$ | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|
| periodic | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ |
| 3-part of $\pi_{3+i}(S^3)$ | $0$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ |

and the periodic groups vanish in all other stems. Only the first class is missing. On $S^5$ the first two are missing, on $S^7$ three. This continues. In our tables the summand in the stem $qa-1$ is always there. In the stem $qa-2$ there is one of order

$$
p^{\min(n,\ \nu_p(a)+1,\ a-n)}\quad\text{if }a>n,\qquad\text{and none if }a\leq n.
$$

So the higher the sphere, the later these classes begin. That is as it must be: on a sphere of infinite dimension they never come. For $a>n+\nu_p(a)$ Thompson proved that the homotopy of the sphere maps onto the group $J_{qa-2}(B^{qn})$, which has this order [@Thompson1990, Theorem 1.3, p. 537, and (3.8), p. 552]. For the other $a$ the rule is our own reading of the tables. We compared it with all our values for $p=3,5,7$ with $n\leq16$ and $a\leq13$, in more than 550 cases, and it fails in two:

- $\pi_{15}(S^5)$ has the 3-part [$\mathbb{Z}/9$](/classical-unstable/#cell=5_15), not $\mathbb{Z}/3\oplus\mathbb{Z}/3$;
- $\pi_{47}(S^9)$ has the 5-part $\mathbb{Z}/25$.

These are the stems 10 and 38 of $\beta_1$, the first class at $p=3$ and $p=5$ that does not repeat. In both cases the group is $\mathbb{Z}/p^2$, as large as the whole periodic group. So the rule, which expects a separate $\mathbb{Z}/p$ beside $\beta_1$, fails there. Both have $n<a\leq n+\nu_p(a)$, where the theorem says nothing.

## The prime 2

At 2 the step is 8, and the answer depends on $n$ modulo 4 [@Davis1995Computing, Theorem 4.2, pp. 22–23]. The table gives $v_1^{-1}\pi_{2n+1+i}(S^{2n+1};2)$. In the last two columns $i=8j-2$ and $i=8j-1$.

| $i$ modulo 8 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $n\equiv1,2$ (4) | $2$ | $2^2$ | $2\oplus8$ | $2\oplus8$ | $2^2$ | $2$ | $2^{\min(n-1,\,\nu_2(j)+4)}$ | the same |
| $n\equiv0,3$ (4) | $2^3$ | $2^3$ | $2\oplus8$ | $8$ | $0$ | $0$ | $2^{\min(n,\,\nu_2(j)+4)}$ | $2\,\oplus$ the same |

Here $2^2$ in the columns 0 to 5 means $\mathbb{Z}/2\oplus\mathbb{Z}/2$, while $2^{\min(\dots)}$ is the order of a cyclic group. For $n=1$ the 8 has to be replaced by 4, as on $S^3$ no element has order 8.

Look at $S^3$. From the stem 5 on the periodic group is a direct summand of the 2-part of $\pi_{3+i}(S^3)$ wherever our table reaches, that is, up to the stem 31. In 11 of these 27 stems it is the whole 2-part. The same comparison for the next spheres:

| sphere | $S^3$ | $S^5$ | $S^7$ | $S^9$ | $S^{11}$ | $S^{13}$ | $S^{15}$ | $S^{17}$ | $S^{19}$ | $S^{21}$ | $S^{23}$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| the periodic part is there from stem | 5 | 5 | 8 | 8 | 13 | 15 | 15 | 15 | 21 | 23 | 23 |

From the given stem on it is a summand, up to the stem 31, and one stem earlier it is not. (We compare the groups only, not the maps.)

Again the wait grows with the sphere. What is missing before is, stably, really missing: for example the groups $\mathbb{Z}/8$ in the stems $i\equiv2$ modulo 8 have no counterpart among the stable periodic groups.

## The groups $\operatorname{SU}(n)$

The same can be done for the groups that act on spheres. For odd $p$ and $k\geq n$ the periodic group in degree $2k$ is cyclic [@Davis1995Computing, Theorem 1.3, p. 4; @Davis1991SU]:

$$
v_1^{-1}\pi_{2k}(\operatorname{SU}(n);p)\cong\mathbb{Z}/p^{e},\qquad e=\min_{n\leq j\leq k}\nu_p\Bigl(\sum_{i=0}^{j}(-1)^{j-i}\binom ji i^k\Bigr).
$$

The sum counts the maps from a set of $k$ elements onto a set of $j$ elements. For $k=n$ it is $n!$, and we find the old result that $\pi_{2n}(\operatorname{SU}(n))\cong\mathbb{Z}/n!$, here at the prime $p$.

This is a strong test of our [table of $\operatorname{SU}(n)$](/classical-su/), as the formula knows nothing of how the table was made. For $p=3,5,7$ and $2\leq n\leq12$ the cyclic group $\mathbb{Z}/p^e$ is a summand of $\pi_{2k}(\operatorname{SU}(n))$ in every case that the table has. In the first degrees the two agree. The first further summands at the prime 3 come, for example, with $\pi_{16}(\operatorname{SU}(2))$ and $\pi_{16}(\operatorname{SU}(3))$.

And the formula goes on for ever. It shows elements of high order that no table will reach. Davis and Sun derived from it that some homotopy group of $\operatorname{SU}(n)$ has an element of order [@DavisSun2007, Theorem 1.1, p. 2]

$$
p^{\,n-1+\nu_p(\lfloor n/p\rfloor!)}.
$$

At the prime 3 we looked for the first degree in which the formula gives one:

| group | $\operatorname{SU}(2)$ | $\operatorname{SU}(3)$ | $\operatorname{SU}(4)$ | $\operatorname{SU}(5)$ | $\operatorname{SU}(6)$ | $\operatorname{SU}(7)$ |
|---|---|---|---|---|---|---|
| order | $3$ | $3^2$ | $3^3$ | $3^4$ | $3^5$ | $3^6$ |
| first even degree | 6 | 16 | 42 | 42 | 118 | 334 |

The degrees soon become absurd. For $\operatorname{SU}(29)$ the paper expects the largest order $3^{34}$ only near the degree $16\cdot3^{20}$, some 56 billion [@DavisSun2007, p. 6]. Whether still larger orders hide in the part that does not repeat is not known. Davis conjectured that at odd primes they do not [@DavisSun2007, p. 7].

## What does not repeat

The periodic groups are the first floor of a building. In the stems up to 31 they already leave out a good part, for example $\beta_1$ at odd primes, and $\nu^2$, $\bar\nu$ and $\kappa$ at 2. These belong to the [next height](/notes/the-chromatic-picture/), whose period is longer. For it we know of no formula like the ones above for all spheres.
