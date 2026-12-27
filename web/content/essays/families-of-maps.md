Rotate a sphere and watch the north pole. A whole family of rotations, with parameters in a sphere $S^m$, moves the pole along a map $S^m\to S^n$, an element of $\pi_m(S^n)$. Now allow all maps of the sphere to itself that can be deformed to the identity, not only rotations. Which elements of $\pi_m(S^n)$ are paths of the pole?

They form a subgroup $G_m(S^n)$ of $\pi_m(S^n)$, named after Daniel Gottlieb. The same question for other spaces of maps is behind the numbers 12, 24, 40, 60 and 120 in gauge theory.

## The test

An element $\alpha\in\pi_m(S^n)$ is the path of the pole in a family of maps near the identity if and only if its [Whitehead product](/notes/from-unstable-to-stable/) with the identity is zero, $[\iota_n,\alpha]=0$ [@GolasinskiMukai2004, p. 3]. One direction can be seen at once. A family $f_t$ with parameters $t\in S^m$ is a map $S^m\times S^n\to S^n$. On the two axes it is $\alpha$ and the identity. The Whitehead product is the obstruction to extending a map from the axes $S^m\vee S^n$ to the whole product.

Three cases follow quickly.

- **The identity itself.** For $m=n$ the test asks whether $[\iota_n,\iota_n]=0$. That holds exactly for $n=1,3,7$, the spheres with a multiplication. There the family is $f_t(x)=t\cdot x$, and every $\alpha$ in every degree is the path of a pole.
- **Odd spheres.** For the other odd $n$ the product $[\iota_n,\iota_n]$ has order 2. So $G_m(S^n)$ contains all elements $2\alpha$, and with them everything of odd order [@GolasinskiMukai2004, Corollary 1.3, p. 4].
- **Even spheres.** For even $n$ no multiple of $\iota_n$ other than zero qualifies, as $[\iota_n,\iota_n]$ has infinite order. And in the stable range, $\pi_{n+k}(S^n)$ with $k<n$, no element of odd order qualifies either [@GolasinskiMukai2004, Proposition 1.4, p. 5].

## The first elements

For $\eta$, $\nu$ and $\sigma$ the answer depends on $n$ alone. The second column is the order of $[\iota_n,\alpha]$; the family exists when it is 1 [@GolasinskiMukai2004, (2.1)–(2.3), (2.5) and Theorem 2.2, pp. 7–9].

| $\alpha$ | order of $[\iota_n,\alpha]$ |
|---|---|
| $\eta_n$ | 1 for $n\equiv3$ mod 4 and for $n=2,6$, otherwise 2 |
| $\eta_n^2$ | 1 for $n\equiv2,3$ mod 4 and for $n=5$, otherwise 2 |
| $\nu_n$, $n\geq5$ | 1 for $n\equiv7$ mod 8 and for $n=2^i-3$; 2 for the other odd $n$; 12 for $n\equiv2$ mod 4 and for $n=12$; 24 for the other $n\equiv0$ mod 4 |
| $\nu_n^2$, $n\geq5$ | 1 for $n\equiv4,5,7$ mod 8 and for $n=2^i-5$, otherwise 2 |
| $\sigma_n$, $n\geq9$ | 1 for $n\equiv15$ mod 16 and for $n=11$, 2 for the other odd $n$, 240 for even $n$ |

Apart from a few small $n$, most of this is regular in $n$: it depends on $n$ modulo a small power of 2. The exceptions $2^i-3$ and $2^i-5$ are not. They come from Mahowald's elements $\eta_i$ in the stems $2^i$, which exist for all $i\geq3$. Such an element is born on the sphere of dimension $2^i-2$, and its Hopf invariant there is $\nu$ [@GolasinskiMukai2004, p. 21]. By the EHP sequence a class $\nu$ that is a Hopf invariant on $S^{n+1}$ has $[\iota_n,\nu_n]=0$, and here $n+1=2^i-2$. The same elements give the exceptions $2^i-5$ (same page). So these families of maps exist because of one infinite family in the stable stems. As Golasiński and Mukai report it, Mahowald's own memoir of 1967, ten years before the $\eta_i$ were found, missed a third exception of this kind, $[\iota_n,\eta_n^2\sigma]=0$ for $n=2^i-7$ ([the correction](/corrections/mahowald_1967_whitehead_product_eta_eta_sigma/)).

## A check against our tables

For $\alpha$ in $\pi_{n+k}(S^n)$ with $k\leq n-2$ the product $[\iota_n,\alpha]$ is the map $P$ of the EHP sequence, applied to a suspension of $\alpha$ [@GolasinskiMukai2004, p. 4], and every element there is such a suspension. The exact sequence then gives the order of the subgroup of all these products from the orders of homotopy groups alone. Write $c_k$ for it, at the prime 2. Counting along
$$\cdots\to\pi_{2n+k+1}(S^{2n+1})\xrightarrow{P}\pi_{2n+k-1}(S^n)\xrightarrow{E}\pi_{2n+k}(S^{n+1})\xrightarrow{H}\pi_{2n+k}(S^{2n+1})\xrightarrow{P}\cdots$$
gives
$$c_{k}\,c_{k-1}=\frac{|\pi_{2n+k-1}(S^n)|\cdot|\pi^s_{k-1}|}{|\pi_{2n+k}(S^{n+1})|}\qquad(k\geq2).$$
Here is $c_k$ from the atlas's tables. It is the index of $G_{n+k}(S^n)$ in $\pi_{n+k}(S^n)$ at 2, so 1 means that every element of 2-power order is the path of a pole.

| $n$ | $k=0$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ | $k=5$ | $k=6$ | $k=7$ | $k=8$ | $k=9$ | $k=10$ | $k=11$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 8 | ∞ | 2 | 2 | 8 | 1 | 1 |  |  |  |  |  |  |
| 9 | 2 | 2 | 2 | 2 | 1 | 1 | 2 |  |  |  |  |  |
| 10 | ∞ | 2 | 1 | 4 | 1 | 1 | 2 | 16 |  |  |  |  |
| 11 | 2 | 1 | 1 | 2 | 1 | 1 | 1 | 1 | 1 |  |  |  |
| 12 | ∞ | 2 | 2 | 4 | 1 | 1 | 1 | 16 | 4 | 4 |  |  |
| 13 | 2 | 2 | 2 | 1 | 1 | 1 | 1 | 2 | 4 | 2 | 2 |  |
| 14 | ∞ | 2 | 1 | 4 | 1 | 1 | 2 | 16 | 2 | 2 | 1 | 4 |
| 15 | 2 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 16 | ∞ | 2 | 2 | 8 | 1 | 1 | 2 | 16 | 4 | 8 | 2 | 8 |
| 17 | 2 | 2 | 2 | 2 | 1 | 1 | 2 | 2 | 4 | 4 | 2 | 1 |
| 18 | ∞ | 2 | 1 | 4 | 1 | 1 | 2 | 16 | 2 | 2 | 1 | 4 |
| 19 | 2 | 1 | 1 | 2 | 1 | 1 | 2 | 2 | 1 | 1 | 1 | 1 |
| 20 | ∞ | 2 | 2 | 8 | 1 | 1 | 1 | 16 | 4 | 4 | 2 | 8 |

The formula is the usual count along an exact sequence, the computation is ours. Golasiński and Mukai end their paper with a table of the groups $G_{n+k}(S^n)$ for $n\leq26$ and $k\leq13$, found with Toda's composition methods [@GolasinskiMukai2004, pp. 34–35]. Where our tables reach, for $9\leq n\leq26$, there are 178 groups with $k\leq n-3$ to compare, and all 178 orders agree at the prime 2. One step further, at $k=n-2$, there is a difference: $G_{18}(S^{10})$ is larger than printed ([the correction](/corrections/golasinski_mukai_2004_g18_s10/)).

## Bundles over the four-sphere

Take a compact group $G$ in place of the sphere. The bundles with group $\operatorname{SU}(n)$ over $S^4$ are numbered by an integer $k$, the instanton number of physics. The symmetries of the $k$-th bundle form a huge group, the *gauge group* $\mathcal G_k$. A symmetry acts on the fibre over the south pole as an element of $\operatorname{SU}(n)$, so there is again an evaluation at one point. The obstruction to going back is again a product, now the commutator $\langle\epsilon,x\rangle$ of $x$ with the generator $\epsilon$ of $\pi_3(\operatorname{SU}(n))=\mathbb{Z}$, taken $k$ times [@CutlerTheriault2022, section 2, pp. 2–3].

For $\operatorname{SU}(2)=S^3$ this can be done by hand. The exact sequence of the evaluation contains
$$\pi_3(S^3)\xrightarrow{\;k\langle\epsilon,\epsilon\rangle\;}\pi_6(S^3)\to\pi_2(\mathcal G_k)\to\pi_2(S^3)=0.$$
The commutator $\langle\epsilon,\epsilon\rangle$ of two unit quaternions generates $\pi_6(S^3)=\mathbb{Z}/12$, a classical fact. Hence
$$\pi_2(\mathcal G_k)\cong\mathbb{Z}/\gcd(12,k).$$
So the gauge groups for $k=1$ and $k=2$ are different spaces. Akira Kono proved in 1991 that $\gcd(12,k)$ is all there is to know: $\mathcal G_k\simeq\mathcal G_l$ if and only if $\gcd(12,k)=\gcd(12,l)$. There are infinitely many bundles and just six homotopy types of symmetry groups, one for each divisor of 12.

For other groups the number 12 is replaced as follows, by the results listed in [@CutlerTheriault2022, p. 1]. The last column says in which sense the greatest common divisor with $k$ decides.

| group | number | its divisors | known |
|---|---|---|---|
| $\operatorname{SU}(2)$ | 12 | 6 | for the spaces themselves |
| $\operatorname{SU}(3)$ | 24 | 8 | for the spaces themselves |
| $\operatorname{Sp}(2)$ | 40 | 8 | one prime at a time |
| $\operatorname{SU}(4)$ | 60 | 12 | one prime at a time, after passing to loop spaces |
| $\operatorname{SU}(5)$ | 120 | 16 | one prime at a time |

The numbers 24, 60 and 120 are $n(n^2-1)$ for $n=3,4,5$. For every $n>2$ this product divides the order of the commutator with $\epsilon$, by calculations of Bott and, for odd $n$, of Hamanaka and Kono [@CutlerTheriault2022, Lemma 2.1, p. 3]. For $n=2$ it would give 6, half of the true number, so $\operatorname{SU}(2)$ is an exception. For $\operatorname{SU}(n)$ with $n\geq6$ no classification was known when that paper was written.
