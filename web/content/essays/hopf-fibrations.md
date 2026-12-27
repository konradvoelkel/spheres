Four spheres are the unit spheres of a division algebra: $S^0$, $S^1$, $S^3$ and $S^7$. Each gives a fibration of spheres, and three of these maps
generate the stable stems 1, 3 and 7.

## The four bundles

| Algebra | Unit sphere | Bundle | Element | Complex built from it |
|---|---|---|---|---|
| $\mathbb{R}$ | $S^0$, a group | $S^0\to S^1\to S^1$ | $2$ | $\mathbb{RP}^2$ |
| $\mathbb{C}$ | $S^1$, a group | $S^1\to S^3\to S^2$ | $\eta$ | $\mathbb{CP}^2$ |
| $\mathbb{H}$ | $S^3$, a group | $S^3\to S^7\to S^4$ | $\nu$ | $\mathbb{HP}^2$ |
| $\mathbb{O}$ | $S^7$, an H-space | $S^7\to S^{15}\to S^8$ | $\sigma$ | $\mathbb{OP}^2$ |

In each algebra $|ab|=|a||b|$, so multiplication restricts to the unit sphere. On pairs of elements the map $(z_0,z_1)\mapsto z_0z_1^{-1}$ sends the unit sphere of the plane to the projective line, which is the
algebra with a point at infinity ([Hatcher 2002](/refs/#ref-Hatcher2002), Examples 4.45–4.47). For $\mathbb{C}$ and $\mathbb{H}$ the fibres are the orbits of a group. The octonions are not associative, so $S^7$ is not a group, and the
last bundle needs its own argument.

## Linked circles

Any two fibres of $S^3\to S^2$ are circles in $S^3$ that are linked once. Hopf used this in 1931 to show that the map is not homotopic to a constant. For any map $f\colon S^3\to S^2$ the linking number of two fibres is an integer
$H(f)$, the Hopf invariant, and it identifies $\pi_3(S^2)$ with $\mathbb{Z}$. (Hopf's paper itself was not read for the atlas.)

The modern definition uses cup products. Attach a $2n$-cell to $S^n$ along $f\colon S^{2n-1}\to S^n$. The square of the generator in degree $n$ is $H(f)$ times the generator in degree $2n$
([Hatcher 2002](/refs/#ref-Hatcher2002), §4.B). For the Hopf maps the resulting complexes are projective planes, and $H=1$.

## Why there are no more

Adams proved that a map $S^{2n-1}\to S^n$ of Hopf invariant one exists only for $n=2,4,8$ ([Adams 1960](/refs/#ref-Adams1960)). It follows that $S^0,S^1,S^3,S^7$ are the only spheres that are H-spaces, and that the bundles in the table are the only fibre
bundles in which fibre, total space and base are all spheres ([Hatcher 2002](/refs/#ref-Hatcher2002), §3.C and §4.B). For even $n$ a map of Hopf invariant two always exists, namely the Whitehead square of the identity.

## How many multiplications?

$S^1$, $S^3$ and $S^7$ have a multiplication with a unit, from the complex numbers, the quaternions and the octonions. Are there others? Count two as the same if one can be deformed into the other. James found in 1957 that the multiplications on $S^n$, if there are any, correspond to the elements of $\pi_{2n}(S^n)$ [@James1957Multiplication2, Theorem 1.1, p. 545].

| Sphere | $\pi_{2n}(S^n)$ | Multiplications | associative up to homotopy | commutative up to homotopy |
|---|---|---|---|---|
| $S^1$ | $0$ | 1 | 1 | 1 |
| $S^3$ | [$\mathbb{Z}/12$](/classical-unstable/#cell=3_6) | 12 | 8 | 0 |
| $S^7$ | [$\mathbb{Z}/120$](/classical-unstable/#cell=7_14) | 120 | 0 | 0 |

The last two columns are James's as well [@James1957Multiplication2, Theorems 1.2 to 1.4, pp. 545–546; @James1957Multiplication1, Theorem 1.1, p. 192]. So the octonions are no accident: whatever multiplication one takes on $S^7$, it is not associative, not even up to homotopy.

On $S^3$ one can see the twelve. Two multiplications agree if one factor is the unit. What is left of $S^3\times S^3$ is an open 6-cell, and there they differ by an element of $\pi_6(S^3)$. Let $\omega$ generate this group, and let $\mu_m$ differ from the quaternions $\mu_0$ by $m\omega$. Then $\mu_m$ is associative up to homotopy exactly for $m\equiv0$ or $1$ modulo 3 [@James1957Multiplication2, Theorem 3.2, p. 548]. Reading $xy$ as $yx$ turns $\mu_m$ into $\mu_{1-m}$, and the difference between $xy$ and $yx$ is $\pm(2m-1)\omega$. This last formula is our own step, from the equations (3.1) and (3.4) of the same paper.

| $m$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| associative up to homotopy | yes | yes | no | yes | yes | no | yes | yes | no | yes | yes | no |
| order of the difference between $xy$ and $yx$ | 12 | 12 | 4 | 12 | 12 | 4 | 12 | 12 | 4 | 12 | 12 | 4 |

The number $2m-1$ is odd, so the difference is never zero. And it has the full order 12 exactly for the eight that are associative up to homotopy. Only two of the eight contain a multiplication that is associative on the nose: the quaternions and their mirror image, $m=0$ and $m=1$ [@James1957Multiplication2, p. 546].

## A proof with a 2×2 matrix

Adams's first proof is long. K-theory gives a short one, and the following version is Snaith's ([Snaith 2009](/refs/#ref-Snaith2009), Theorem 6.3.2, pp. 129–130). It answers the same question on the fibre sphere: a map $S^{2n+1}\to S^{n+1}$ of Hopf invariant one
exists exactly if the Whitehead square $[\iota_n,\iota_n]$ is zero ([G. W. Whitehead 1946](/refs/#ref-Whitehead1946Products), Theorem 3.12). For $n=1,3,7$ it is zero, because $S^n$ is an H-space. For even $n$ it has Hopf invariant $\pm2$, so it is not zero. Let $n=2t+1\geq3$.

**The square lives on a projective space.** The map $[\iota_n,\iota_n]\colon S^{2n-1}\to S^n$ takes the same value on a point and on its mirror image under an involution whose quotient is $\Sigma^n\mathbb{RP}^{n-1}$. So it factors through that quotient. By theorems that go back to Kahn, Priddy and
Snaith, nothing is lost at the prime 2: if the square is zero, then the double cover $S^{n-1}\to\mathbb{RP}^{n-1}$ is stably zero at 2. This cover attaches the top cell of $\mathbb{RP}^n$. So stably and at 2 the top cell comes off,

$$
\mathbb{RP}^n\simeq\mathbb{RP}^{n-1}\vee S^n .
$$

**K-theory sees whether it comes off.** The group $\mathrm{KU}_n(\mathbb{RP}^n)$ at the prime 2 has a generator $x$ of infinite order, which goes to the generator of the top cell, and a generator $y$ of order $2^t$, which comes from $\mathbb{RP}^{n-1}$ ([Snaith 2009](/refs/#ref-Snaith2009), Proposition 6.1.7).
For odd $k$, and for a suitable $y$, the Adams operation $\psi^k$ acts on $y$ and $x$ by the matrix

$$
\psi^k=\begin{pmatrix}k^{t+1}&c\\0&1\end{pmatrix},\qquad c=\frac{1-k^{t+1}}{2}\ \text{ modulo }2^t .
$$

If the top cell comes off, the sphere $S^n$ contributes a class $x+uy$ that $\psi^k$ leaves fixed. This means $c+u(k^{t+1}-1)\equiv0$ modulo $2^t$. Multiply by 2:

$$
(k^{t+1}-1)\,(2u-1)\equiv0\pmod{2^{t+1}} .
$$

The second factor is odd. So $2^{t+1}$ divides $k^{t+1}-1$ for every odd $k$.

**Arithmetic.** Take $k=3$ and write $m=t+1$. The power of 2 in $3^m-1$ is $2$ for odd $m$, and $4$ times the power of 2 in $m$ for even $m$.

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| $n=2m-1$ | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 |
| $3^m-1$ | 2 | 8 | 26 | 80 | 242 | 728 | 2186 | 6560 |
| power of 2 in it | $2$ | $2^3$ | $2$ | $2^4$ | $2$ | $2^3$ | $2$ | $2^5$ |
| divisible by $2^m$? | yes | yes | no | yes | no | no | no | no |

From $m=5$ on, $2^m$ is larger than $4m$, so there is no further "yes". What is left is $n=1,3,7$, the spheres $S^1$, $S^3$ and $S^7$. The number 80 for $S^7$ is the last accident of this kind.

(The matrix is ours. The book, Proposition 6.1.10, prints it in another normalisation, with 1 in place of $k^{t+1}$ and another power of $k$ in $c$. Both lead to the same condition on $k$.)

## The same question at the prime 3

For even $n$ the square $[\iota_n,\iota_n]$ is never zero. The next product to ask about is $[\iota_n,[\iota_n,\iota_n]]$ in $\pi_{3n-2}(S^n)$. By the Jacobi identity it has order 1 or 3 [@NakaokaToda1954, (3.1), p. 9]. It plays the part of the Whitehead square at the prime 3: with $n=2t$, it is zero exactly if some element of $\pi_{6t}(S^{2t+1})$ has mod 3 Hopf invariant one [@Toda1958II, Proposition 2.5, p. 147].

- **On $S^2$** it is zero, because $\pi_4(S^2)=\mathbb{Z}/2$ has no element of order 3.
- **On $S^4$** it is not zero, and neither on any $S^n$ where $n/2$ is not a power of 3 [@NakaokaToda1954, Corollary (3.10), p. 12].
- **On $S^6$** it is not zero, since an element for $t=1$ excludes one for $t=3$ [@Toda1958II, Theorem 2.11 and Corollary 2.13, pp. 155–156].

That leaves $n=18,54,\dots$ Liulevicius announced in 1960 that $n=2$ is the only case; we have read [the announcement](/refs/#ref-Liulevicius1962Memoir), which has no proofs.

The tables show the two products that are not zero. Toda's proof gives $[\iota_n,[\iota_n,\iota_n]]=E\gamma$, where the 3-primary part of $\gamma\in\pi_{3n-3}(S^{n-1})$ generates the kernel of the double suspension. On $S^3$ this kernel is generated by $\alpha_1\alpha_1$, and on $S^5$ by $3\beta_1$, where $\beta_1$ has order 9 on $S^5$ and order 3 from $S^7$ on. So, up to sign (our own step),

$$
[\iota_4,[\iota_4,\iota_4]]=\alpha_1\alpha_1\in\pi_{10}(S^4),\qquad[\iota_6,[\iota_6,\iota_6]]=3\beta_1\in\pi_{16}(S^6).
$$

## A shape that strict rules cannot build

The fact that $[\iota_2,\iota_2]=2\eta$ is not zero once decided a question about foundations. Can every space be described by algebra: points, paths between points, paths between paths, and so on, with rules for composing them? For points and paths this is the fundamental groupoid. In 1991 Kapranov and Voevodsky published a theorem that it works in all dimensions, with compositions that are associative and commute with each other exactly, and only the inverses taken up to higher paths [@KapranovVoevodsky1991, Theorem 3.7, p. 45].

It already fails for $S^2$. A map $S^2\to S^2$ can be composed with another in two directions, side by side and one above the other. If the two compositions commute with each other exactly, then they are equal, and $x\cdot y=y\cdot x$ exactly: this is the usual proof that $\pi_2$ is commutative. In a space it only holds up to a homotopy, which carries $x$ around $y$. Going around twice is a loop of such maps, and it is the class $[x,y]$ in $\pi_3(S^2)$. If the rules are exact, there is nothing to go around, and all products $[x,y]$ are zero. For $x=y=\iota_2$ they must not be.

Simpson turned this into a proof in 1998: no such algebraic object has the homotopy groups $\pi_2$ and $\pi_3$ of $S^2$ joined in the right way [@Simpson1998Strict, Proposition 5.1, p. 16]. The argument there is short in the end. With exact rules $\pi_3$ would split off, which would give a map from $S^2$ to a space with only $\pi_3=\mathbb{Z}$, not zero on $\pi_3(S^2)$. Such maps are the elements of $H^3(S^2;\mathbb{Z})$, and this group is zero (pp. 17–18). The picture with going around is well known; Simpson mentions the product only in the introduction. What replaced the exact rules is told [in the history](/notes/history/).

## What they do to the table

The bundles have long exact sequences, and these split. For $m=2,4,8$ and $i\ge1$

$$
\pi_{i+1}(S^m)\cong\pi_i(S^{m-1})\oplus\pi_{i+1}(S^{2m-1}).
$$

The first summand is embedded by suspension and the second by composition with the Hopf map ([Mimura–Toda 1991](/refs/#ref-MimuraToda1991), Ch. IV, Theorem 6.5).

- For $m=2$ this says $\pi_i(S^2)\cong\pi_i(S^3)$ for $i\ge3$. The rows of $S^2$ and $S^3$ agree from there on.
- For $m=4$ it gives $\pi_7(S^4)\cong\pi_6(S^3)\oplus\pi_7(S^7)\cong\mathbb{Z}/12\oplus\mathbb{Z}$.
- For $m=8$ it gives $\pi_{15}(S^8)\cong\pi_{14}(S^7)\oplus\pi_{15}(S^{15})\cong\mathbb{Z}/120\oplus\mathbb{Z}$.

On other even spheres this fails at the prime 2 but holds after 2 is inverted, with the Whitehead square in place of the Hopf map ([Serre 1953](/refs/#ref-Serre1953), Ch. IV, Corollaries to Proposition 5).

## Stably

The suspensions of the last three maps generate the stems 1, 3 and 7, which are $\mathbb{Z}/2$, $\mathbb{Z}/24$ and $\mathbb{Z}/240$. All of them lie in the [image of J](/notes/image-of-j/), which is the whole stem in these three cases
([Freed 2012](/refs/#ref-Freed2012Bordism), (5.56)). The first bundle gives multiplication by 2 in stem 0.

The cup product does not show that $\eta$ stays nonzero after suspension, because products vanish in a suspension. Adams's e-invariant does, in one line ([Adams 1966](/refs/#ref-Adams1966), Example 7.4, p. 41). Let $L$ be the canonical line bundle on $\mathbb{CP}^2$ and $x$ its first Chern class. The Chern character of $L-1$ is
$$
e^x-1=x+\tfrac12x^2 .
$$
The coefficient $\frac12$ on the upper cell is the invariant. Another choice of the class changes it by a whole number, so in $\mathbb{Q}/\mathbb{Z}$ it is not zero, and it does not change under double suspension. If a suspension of $\eta$ were trivial, the two cells would come apart and the invariant would be 0.
