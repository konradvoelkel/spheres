The Hopf map is given by polynomials of degree 2. Is every map between spheres, up to deformation, given by polynomials? The answer depends on what one calls a sphere. For the real sphere it is no, and it fails early. For the sphere with complex coordinates it is yes, by a theorem stated in a survey of 2026. For the first suspension of the Hopf map we show the polynomials.

## Real spheres: much is lost

Let $S^n$ be the set $x_0^2+\dots+x_n^2=1$ in $\mathbb{R}^{n+1}$, and let a polynomial map be one whose coordinates are real polynomials. Some classes have such maps. On the circle, $z\mapsto z^d$ has degree $d$. The Hopf maps $S^3\to S^2$, $S^7\to S^4$ and $S^{15}\to S^8$ are quadratic.

In 1968 Reg Wood showed that many classes have none. If $n$ is a power of 2, every polynomial map $S^n\to S^{n-1}$ is constant. Hence every polynomial map $S^n\to S^r$ with $n\geq2r$ is constant. (We quote this from [@AsokBachmannHopkins2026Survey, p. 25] and did not read Wood's note.)

So the suspension of the Hopf map, the generator of $\pi_4(S^3)=\mathbb{Z}/2$, has no polynomial representative, since 4 is a power of 2. And in $\pi_n(S^2)$ with $n\geq4$ only 0 has one.

For maps to the circle one can see how rigid polynomials are, although no class is lost there (this argument is ours). Let $p^2+q^2=1$ hold on $S^n$, $n\geq2$. Then it also holds for complex coordinates, and there it says $(p+iq)(p-iq)=1$. But an invertible polynomial function on the complex quadric is a constant if $n\geq2$. So $p$ and $q$ are constant.

## Stably, degree 2 is enough

A year before, Paul Baum had found the opposite in the stable range. He does not ask that the sphere goes to the sphere, only that it misses the origin: a quadratic map $q\colon\mathbb{R}^n\to\mathbb{R}^l$ with $q(x)\neq0$ on $S^{n-1}$ gives a map $S^{n-1}\to S^{l-1}$ after dividing by the length. Every element of every stable stem comes from such a $q$ [@AsokBachmannHopkins2026Survey, p. 25]. The proof only shows that the maps exist.

The two results do not contradict each other. The division by the length is not a polynomial, and the dimensions $n$ and $l$ may be large.

## Complex coordinates

Now take the solutions of $x_0^2+\dots+x_n^2=1$ in $\mathbb{C}^{n+1}$. Write $x=u+iv$ with real vectors $u,v$. The equation says $|u|^2-|v|^2=1$ and $u\perp v$. So $u\neq0$, and by shrinking $v$ to 0 one comes back to the real sphere. The complex quadric has the shape of $S^n$, but far more polynomial maps.

It is convenient to change the coordinates. Over $\mathbb{C}$ the quadrics are

$$
Q_{2n-1}:\ \sum_{i=1}^n x_iy_i=1,\qquad\qquad Q_{2n}:\ \sum_{i=1}^n x_iy_i=z(1-z),
$$

with $Q_m$ of the shape of $S^m$ [@FaselHornslien2026, pp. 1–2]. The equations have integer coefficients, so one can ask for maps with integer coefficients too. Here are some.

| class | from → to | the map |
|---|---|---|
| degree $d$ in $\pi_1(S^1)$ | $Q_1\to Q_1$ | $(x^d,\ y^d)$ |
| $\eta$ in $\pi_3(S^2)$ | $Q_3\to Q_2$ | $(x_2y_1;\ x_1y_2;\ x_1y_1)$ |
| $\eta$ in $\pi_5(S^4)$ | $Q_5\to Q_4$ | $(x_2y_1,x_3;\ x_1y_2,\,y_3x_1y_1;\ x_1y_1)$ |
| $\nu$ in $\pi_7(S^4)$ | $Q_7\to Q_4$ | $(A,B)\mapsto(AB^*;\ \det A)$ |

A point of an even quadric is written $(x;\,y;\,z)$. The two lines for $\eta$ are from [@FaselHornslien2026, Proposition 2.7.1, p. 14], and one checks them by hand: $x_2y_1\cdot x_1y_2=x_1y_1(1-x_1y_1)$, and for the second one adds $x_3\cdot y_3x_1y_1$ and uses $x_2y_2+x_3y_3=1-x_1y_1$. The last line is the Hopf construction for $2\times2$ matrices [@FaselHornslien2026, §2.7, p. 15], here with an adjugate as the second factor. A point of $Q_7$ is a pair of $2\times2$ matrices with $\det A+\det B=1$, and $B^*$ is the adjugate matrix of $B$, so that $BB^*=\det B$. So $\det(AB^*)=\det A\,(1-\det A)$, and up to signs this is the equation of $Q_4$. With quaternions in place of matrices it is Hopf's own formula.

## The first suspension

The generator of $\pi_4(S^3)$ is the first class in the first stem that Wood's theorem forbids over the real numbers. A way of suspending polynomial maps that Turiel found in 2007 gives a complex polynomial map for it, with coefficients in $\mathbb{Z}[i]$ [@FaselHornslien2026, p. 4]. Asok, Fasel and Hopkins showed by motivic methods that there is one, and in 2026 Jean Fasel and William Hornslien wrote down one with integer coefficients [@FaselHornslien2026, pp. 1–2]. The quadric $Q_3$ is the group of $2\times2$ matrices with determinant 1. So what one needs is such a matrix $\begin{pmatrix}a&b\\c&d\end{pmatrix}$ with entries on $Q_4$, where $x_1y_1+x_2y_2=z(1-z)$. This one will do [@FaselHornslien2026, Theorem 1, pp. 2–3]:

$$
\begin{aligned}
a={}&16x_2^3y_1^2y_2+16x_2^2y_1^2z-16x_2^2y_1y_2z-16x_2^2y_1^2-8x_2^2y_1y_2-16x_2^2y_2^2\\
&-24x_2y_1z^2+20x_2y_1z-8x_2y_2z+8z^3+4x_2y_1-8x_1y_2+12x_2y_2-8z^2-2z+1\\
b={}&-32x_2^3y_2z-32x_1x_2^2y_2+32x_2^3y_2-32x_2^2z^2-48x_1x_2z+64x_2^2z\\
&-16x_1^2+40x_1x_2-32x_2^2\\
c={}&-2x_2y_1^3-4x_2y_1^2y_2+2y_1^2z+4y_1y_2z+y_1^2+2y_1y_2+4y_2^2\\
d={}&4x_2y_1z+8x_2y_2z-4x_2y_1+8x_1y_2-12x_2y_2-4z^2+2z+1
\end{aligned}
$$

We checked by computer that $ad-bc=1$ holds on $Q_4$, over the integers. That the map is not contractible is the theorem.

**Why so many even numbers?** Modulo 2 the matrix is $\begin{pmatrix}1&0\\y_1^2&1\end{pmatrix}$. This map can be contracted: put a factor $t$ in front of $y_1^2$ and let it go from 1 to 0. So the formula tells something only where $2\neq0$, and in characteristic 2 it is no Hopf map any more.

**The next group.** The map $Q_5\to Q_4$ of the table can be followed by this matrix, $Q_4\to Q_3$. The composite is $\eta^2$, the generator of $\pi_5(S^3)=\mathbb{Z}/2$, with integer coefficients. That this class has a complex polynomial map was known [@FaselHornslien2026, p. 1].

**And then?** $\pi_6(S^3)=\mathbb{Z}/12$ is generated by a [commutator](/notes/hopf-fibrations/#how-many-multiplications): $(A,B)\mapsto ABA^{-1}B^{-1}$ is constant if $A$ or $B$ is the unit matrix, so on spheres it is a map from $S^3\wedge S^3=S^6$. For matrices of determinant 1 this is a polynomial map $Q_3\times Q_3\to Q_3$. But we need one from $Q_6$, and we know no formula.

Fasel and Hornslien have a second map $Q_4\to Q_3$, by a different construction and of higher degree [@FaselHornslien2026, Theorem 2, p. 3]. On complex points it is the same class. Whether the two can be deformed into each other over the integers is not known [@FaselHornslien2026, p. 4].

## Every class

In 1993 Wood returned to the subject, with complex quadrics, and asked which is the first element of a homotopy group of spheres that has no polynomial map. He thought it optimistic to expect that there is none, but could not exclude it [@AsokBachmannHopkins2026Survey, p. 25].

**Theorem** (Asok, Bachmann, Hopkins) [@AsokBachmannHopkins2026Survey, Theorem 3, p. 2]. Every element of $\pi_n(S^m)$, for all $n,m\geq1$, is given by a polynomial map of the complex quadrics.

So there is no such first element. The paper is a survey. It explains the method in a simpler case and does not give the full proof. The method does not give the polynomials.

The proof goes through [motivic homotopy theory](/motivic-unstable/). There $Q_{2n-1}$ and $Q_{2n}$ are spheres, namely $S^{2n-1,n}$ and $S^{2n,n}$, and for the quadrics every motivic homotopy class of maps contains an honest map of varieties [@FaselHornslien2026, p. 1]. So the question becomes one of our tables: is

$$
\pi_{n,\lceil n/2\rceil}\bigl(S^{m,\lceil m/2\rceil}\bigr)(\mathbb{C})\longrightarrow\pi_n(S^m)
$$

onto? For $\pi_4(S^3)$ it is the cell [$\pi_{4,2}(S^{3,2})$](/motivic-unstable/s/3-2/). In most cases the two sides are even equal. Where they are not, the reason is a copy of $\mathbb{C}^\times$ on the motivic side [@AsokBachmannHopkins2026Survey, Remark 1.5.3, p. 16].

For holomorphic maps in place of polynomials the same statement is much older. It follows from theorems of Grauert and Ramspott [@AsokBachmannHopkins2026Survey, Theorem 2.3.1, p. 25].

| Maps of | which classes in $\pi_n(S^m)$ |
|---|---|
| real spheres, by polynomials | for $n\geq2m$ only 0 |
| real spheres, by quadratic maps that miss the origin | stably all |
| complex quadrics, by holomorphic functions | all |
| complex quadrics, by polynomials | all (2026, full proof not given) |
