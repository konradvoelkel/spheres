The stable stems are finite groups, all but the first. How big are they? Nobody has a formula, and the complete tables at the prime 2 stop near stem 90. But one can ask for the growth. This essay collects what is proved about it, next to what our tables show. We look at the prime 2 most of the time.

A finite abelian 2-group is a sum of cyclic groups $\mathbb{Z}/2^k$. It has a *height*, the largest $k$ that occurs, and a *width*, the number of summands. The two behave quite differently.

## Height

The largest orders we know come from the image of J. An element of order $2^{t+1}$ appears there for the first time in stem $2^t-1$, for $t\geq2$: order 8 in stem 3, 16 in stem 7, 32 in stem 15, 64 in stem 31, 128 in stem 63. In our table of the stems nothing beats this. So the height is at least about $\log_2 n$ from time to time, and in 2022 no better lower bound was known [@Burklund2022HowBig, Remark 1.2, p. 3].

From above the first bound was a straight line. An [Ext chart](/notes/reading-an-ext-chart/) shows why. Multiplication by 2 goes up at least one row, and the chart is empty above a line of slope $1/2$. So a tower in stem $n$ has at most about $n/2$ dots. Better lines followed, and then no line was left [@Burklund2022HowBig, §1.1, p. 2]:

| | height in stem $n$, at the prime 2, up to smaller terms |
|---|---|
| Adams, 1966 | $\frac12n$ |
| Davis and Mahowald, 1989 | $\frac3{10}n$ |
| Burklund, Hahn and Senger, 2019 | $\frac14n$ |
| Burklund, 2022 | less than $cn$, for every $c>0$ |

The third line is the case $p=2$ of a formula for all primes, $\frac{2p-1}{(2p-2)(2p^2-2)}n$. The last one is Theorem 1.1 of that paper. It uses the Adams–Novikov spectral sequence in place of the Adams spectral sequence, and the nilpotence theorem of Devinatz, Hopkins and Smith.

Between $\log_2n$ and "less than any line" there is a lot of room.

## Width

The groups grow in width. Here are the 2-primary parts of our stems, summed up to stem $k$:

| $k$ | 10 | 20 | 30 | 40 | 50 | 60 | 70 | 80 |
|---|---|---|---|---|---|---|---|---|
| number of cyclic summands in the stems $1$ to $k$ | 11 | 27 | 43 | 79 | 112 | 135 | 186 | 246 |
| per stem | 1.10 | 1.35 | 1.43 | 1.98 | 2.24 | 2.25 | 2.66 | 3.08 |

The average grows. Does it go on? The image of J cannot be the reason, since it has at most one cyclic summand in each stem. In 2022 Burklund wrote that nothing better was known. There was no proof that the average exceeds every bound, and he posed it as a challenge [@Burklund2022HowBig, Challenge 1.8, p. 4].

**It does.** In a report for the congress of 2026 Schlank states a theorem of Burklund, Carmeli, Hahn, Levy, Schlank and Yanovski: the average width over a stretch of fixed length after stem $N$ is at least a constant times $\log N$ [@Schlank2026, Theorem 16.3, p. 448] (the report has only a sketch, and we have not seen the full proof). The classes come from the failure of the [telescope conjecture](/notes/the-chromatic-picture/). There is an infinite group at height 2, and each element of it gives a periodic family in the homotopy of a finite complex. The conjecture was expected to be false for years. That its failure, if it happens in a certain precise way, would fill the stems is explained in Burklund's paper [@Burklund2022HowBig, §1.4, p. 5, and §7].

From above there is a bound that is not exponential but almost: the logarithm of the width is at most a constant times $(\log n)^3$ [@Burklund2022HowBig, Theorem 1.3, p. 3]. The number of dots on the second page of the Adams spectral sequence, in all stems up to $n$, grows like this too (Theorem 1.4, p. 3). Burklund conjectures that the width itself does. In a slogan: the Adams spectral sequence has few differentials (Conjecture 1.6, p. 4). For the $\mathbb{C}$-motivic stems the analogue, summed over the stems up to $n$, is a theorem (Theorem 1.7, p. 4). There the element $\tau$ keeps what the classical differentials destroy, so [the motivic groups](/notes/what-tau-is/) are as big as the algebra allows.

## Size

Put height and width together and ask for the order of the group. Isaksen, Wang and Xu computed the stems up to 90 and looked at the numbers

$$
\frac1{k^2}\sum_{n=1}^{k}\log_2|\pi_n^s|_{(2)}.
$$

They conjecture that this converges to a positive constant [@Schlank2026, Conjecture 1.1, p. 435]. From our table:

| $k$ | 10 | 20 | 30 | 40 | 50 | 60 | 70 | 80 |
|---|---|---|---|---|---|---|---|---|
| $\sum\log_2$ of the orders | 16 | 44 | 67 | 116 | 164 | 198 | 264 | 344 |
| divided by $k^2$ | 0.160 | 0.110 | 0.074 | 0.073 | 0.066 | 0.055 | 0.054 | 0.054 |

The last three numbers look settled. But this is a small range. If the width grows as fast as Burklund conjectures, then the sum outgrows every power of $k$, and the quotient cannot converge. So **the two conjectures contradict each other** (this remark is ours), and 90 stems do not decide between them. The proved bounds allow both: they say that the sum is at least a constant times $k\log k$ and at most $e^{C(\log k)^3}$ [@Schlank2026, p. 448].

## A picture

Draw each stem as a diagram of boxes, with one column of $k$ boxes for every summand $\mathbb{Z}/2^k$. Stem 15 at the prime 2 is a column of five and a column of one. Is there a simple random process that makes diagrams with the same statistics? Burklund asks this [@Burklund2022HowBig, Question 1.11, p. 5]. An answer would not compute a single group. It would say what a typical one looks like.
