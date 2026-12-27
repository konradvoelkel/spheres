The [stable stems are the K-theory of finite sets](/notes/permutations/). K-theory of the integers is made from matrices with whole numbers. Between the two lies a third thing: matrices whose entries are stable maps between spheres. Friedhelm Waldhausen introduced their K-theory in the 1970s. It contains every stable stem once more, and beside it a second part, which is about diffeomorphisms of discs. Up to degree 18 almost all of it is known.

## Three kinds of matrices

A permutation of $k$ things is a matrix with entries 0 and 1. A matrix in $\operatorname{GL}_k(\mathbb{Z})$ is an isomorphism of $\mathbb{Z}^k$. In place of $\mathbb{Z}$ take now the sphere: an equivalence of a sum of $k$ copies of the sphere spectrum with itself is a $k\times k$ matrix, and its entries are stable maps $S^0\to S^0$. One can say that the sphere is the ring over which $\mathbb{Z}$ is only a shadow. From these matrices one builds K-theory as from any others. Waldhausen wrote $A(*)$ for it, today one also writes $K(\mathbb{S})$. There are maps

$$
\pi^s_n\longrightarrow\pi_nK(\mathbb{S})\longrightarrow K_n(\mathbb{Z}).
$$

The first treats a permutation as a matrix, the second takes the degree of each entry.

What the composite keeps is told [elsewhere](/notes/image-of-j/#what-the-k-theory-of-the-integers-keeps): not much more than the image of J. In the middle nothing is lost. The stems are a direct summand:

$$
\pi_nK(\mathbb{S})\cong\pi^s_n\oplus\pi_n\mathrm{Wh}
$$

[@Waldhausen1987Concordance, Theorem, p. 392]. The second part is called the Whitehead spectrum of a point.

## One entry is enough for something new

The way back to the stems is a kind of trace. Look at matrices with one row and one column. A family of them over a sphere $S^n$ is an element $x$ of the stem $n-1$. (A bundle over $S^n$ is glued along $S^{n-1}$.) What is its trace? One should think $x$, but the degree must be $n$. Bökstedt and Waldhausen found that for $n\geq3$ it is

$$
\operatorname{tr}(x)=\eta x
$$

[@BokstedtWaldhausen1987, p. 419]. The Hopf map enters because a trace moves something around a circle, and a circle that turns once is $\eta$.

Now there are two elements of $\pi_nK(\mathbb{S})$ with the same trace: the $1\times1$ matrix $x$ and the class of $\eta x$ that comes from permutations. Their difference has trace 0, so it lies in the second part. Is it zero? Take $x=\eta^2$ and $n=3$, and pass to the integers. The $1\times1$ matrix becomes the number 1, so nothing is left of it. But $\eta x=\eta^3=12\nu$ goes to 24 in $K_3(\mathbb{Z})=\mathbb{Z}/48$, which is not zero. So the difference is not zero, and in fact there is nothing else [@BokstedtWaldhausen1987, Theorem 1.1, Corollary 1.2 and Theorem 1.3, pp. 420–421] (the upper bound is quoted there from another paper):

$$
\pi_3K(\mathbb{S})=\mathbb{Z}/24\oplus\mathbb{Z}/2.
$$

Both parts together do not reach all of $\mathbb{Z}/48$: $\nu$ goes to twice a generator, and the new element to 24. This is the case $p=2$ of a general rule: at each prime $p$ the first place where $K(\mathbb{S})\to K(\mathbb{Z})$ is not onto is the degree $2p-1$, and there the cokernel has the $p$-part $\mathbb{Z}/p$ [@Waldhausen1982Manifold, Corollary 3.7, p. 24].

## The groups

For the second part John Rognes computed the 2-primary groups up to degree 18 [@Rognes2002TwoPrimary, Theorem 5.8, p. 915], and those at the odd regular primes in a range [@Rognes2003Whitehead, Theorem 4.7 and Example 4.8, pp. 173–174]. Put together (this step is ours) they give:

| $n$ | the stem $\pi^s_n$ | the new part $\pi_n\mathrm{Wh}$ |
|---|---|---|
| 0 | $\mathbb{Z}$ | 0 |
| 1 | $\mathbb{Z}/2$ | 0 |
| 2 | $\mathbb{Z}/2$ | 0 |
| 3 | $\mathbb{Z}/24$ | $\mathbb{Z}/2$ |
| 4 | $0$ | 0 |
| 5 | $0$ | $\mathbb{Z}$ |
| 6 | $\mathbb{Z}/2$ | 0 |
| 7 | $\mathbb{Z}/240$ | $\mathbb{Z}/2$ |
| 8 | $(\mathbb{Z}/2)^2$ | 0 |
| 9 | $(\mathbb{Z}/2)^3$ | $\mathbb{Z}\oplus\mathbb{Z}/2$ |
| 10 | $\mathbb{Z}/6$ | $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$ |
| 11 | $\mathbb{Z}/504$ | $\mathbb{Z}/6$ |
| 12 | $0$ | $\mathbb{Z}/4$ |
| 13 | $\mathbb{Z}/3$ | $\mathbb{Z}$ |
| 14 | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/36\oplus\mathbb{Z}/3$ |
| 15 | $\mathbb{Z}/480\oplus\mathbb{Z}/2$ | $(\mathbb{Z}/2)^2$ |
| 16 | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/24\oplus\mathbb{Z}/2$ |
| 17 | $(\mathbb{Z}/2)^4$ | $\mathbb{Z}\oplus(\mathbb{Z}/2)^2$ |
| 18 | $\mathbb{Z}/8\oplus\mathbb{Z}/2$ | $\mathbb{Z}/480\oplus(\mathbb{Z}/2)^3$ |

(In the degrees 8, 12 and 16 the table leaves out the groups $K_8$, $K_{12}$ and $K_{16}$ of the integers, which would also belong to the new part [@BlumbergMandell2019, Theorem 1.2 and p. 4]. They are expected to be zero.) At a regular prime $p\geq5$ the first torsion of the new part is in degree $4p-2$. For 5 this is 18, for 7 it is 26, and so in the table only the primes 2, 3 and 5 occur. The infinite groups are those of $K_*(\mathbb{Z})$: the two K-theories differ by finite groups only.

## Every stem comes from a symmetric group

What are the stems made of? Kahn and Priddy proved in the 1970s that the $p$-part of every stem in positive degree comes from the stable homotopy of the classifying space $B\Sigma_p$ of one group, the permutations of $p$ things. For $p=2$ this is an infinite projective space. Waldhausen's proof for matrices over the sphere follows Segal's for the sphere, and it is short enough to tell [@Waldhausen1982Operations, pp. 391–392].

Take a finite set with $x$ elements, and look at the lists of $n$ *different* elements. There are

$$
x(x-1)(x-2)\cdots(x-n+1)
$$

of them. The group $\Sigma_n$ permutes the entries of a list and fixes none. So the operation "make all lists" passes through $B\Sigma_n$. Now read $x$ as an element of a stem of degree $j>0$. There the product of two elements over the same sphere is zero, so of the polynomial only the linear term is left:

$$
x\longmapsto(-1)^{n-1}(n-1)!\cdot x.
$$

For $n=p$ the factor $(p-1)!$ is not divisible by $p$. So up to a number prime to $p$ every $x$ passes through $B\Sigma_p$. (One more step removes the base point.)

For matrices over $\mathbb{Z}$ this fails already in degree 3: at the prime 2 not all of $K_3(\mathbb{Z})=\mathbb{Z}/48$ comes from $\Sigma_2$ [@Waldhausen1982Operations, pp. 408–409]. One cannot recognize the lists without repetition once vectors take the place of points. In this respect the sphere is simpler than the integers.

## At odd primes, what K-theory misses comes twice

In 1982 Waldhausen asked how large the difference between $K(\mathbb{S})$ and $K(\mathbb{Z})$ must be. His argument needs no computation [@Waldhausen1984Chromatic, §4, pp. 192–194]. The K-theory of $\mathbb{Z}$ was expected to have [height 1](/notes/the-chromatic-picture/) at odd primes in high degrees. A map from the sphere to something of height 1 factors through the image of J. But the stems stand unharmed in $K(\mathbb{S})$. So there whatever in the stems is not in the image of J must be lost on the way from $K(\mathbb{S})$ to $K(\mathbb{Z})$, and the difference "must in some way or other account for" all of it.

It accounts for it twice. At an odd prime the torsion of $\pi_n\mathrm{Wh}$ contains, beside other things, the part of $\pi^s_{n-1}$ outside the image of J, moved up by one degree [@BlumbergMandell2019, Theorem 1.2, p. 3]. At $p=3$ the first such class is $\beta_1$ in stem 10. It stands in the table in the line 10, in $\mathbb{Z}/6$, and again in the line 11, in the $\mathbb{Z}/6$ on the right. In the same way $\alpha_1\beta_1$ stands in the lines 13 and 14.

## Discs

What is the new part about? Let $D^k$ be a disc. A *concordance* is a diffeomorphism of the cylinder $D^k\times[0,1]$ that leaves the bottom and the sides fixed. On the top it gives a diffeomorphism of $D^k$. All concordances together form a space $C(D^k)$. If $k$ is large compared with $j$, then

$$
\pi_jC(D^k)\cong\pi_{j+2}\mathrm{Wh}
$$

[@Rognes2003Whitehead, §6, pp. 178–179]. The theorem is Waldhausen's, and that one may stop at a finite $k$ is due to Igusa.

- $\pi_2\mathrm{Wh}=0$: two concordances of a high-dimensional disc can always be deformed into each other.
- $\pi_3\mathrm{Wh}=\mathbb{Z}/2$: there is a loop of concordances that cannot be contracted, but run through twice it can. For this $k\geq11$ is enough (our reading of the bound there). It comes from $\eta^2$ above, seen as a $1\times1$ matrix, after its part $12\nu$ in the stems is taken away.
- $\pi_5\mathrm{Wh}=\mathbb{Z}$: here there are infinitely many classes. Farrell and Hsiang concluded that for large odd $k$ the diffeomorphisms of $D^k$ that fix the boundary have $\pi_3\otimes\mathbb{Q}=\mathbb{Q}$, and for even $k$ zero [@Rognes2003Whitehead, p. 179]. The number behind it is the one that makes $K_5(\mathbb{Z})$ infinite.

[Exotic spheres](/notes/exotic-spheres/) are the first case of the same question. They come from diffeomorphisms of a disc that cannot be deformed into the identity, that is from $\pi_0$, and there the answer is given by the stems. For $\pi_1,\pi_2,\dots$ the stems do not suffice, and matrices over the sphere are needed.
