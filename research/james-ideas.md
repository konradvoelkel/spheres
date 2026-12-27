# Ideas for the atlas from the works of Ioan James

> 2026-12-27. The ninth of the ten mathematicians Konrad asked for, after Snaith, Mahowald, Adams, Sullivan, Toda, F. Cohen, Haynes Miller and Quillen. **All nine ideas are built** (2026-12-27): 1 in `hopf-fibrations`, 2 in `kervaire-invariant-one`, 3 on the corrections page, 4 and 7 in `bott-periodicity`, 5, 6 and 9 in `from-unstable-to-stable`, 8 in `why-24`. This note keeps the places. The list of works, with what was obtained and read, is [`james-bibliography.md`](james-bibliography.md): 13 of about 130, among them the two papers behind the EHP sequence, both papers on multiplications, and the book on Stiefel manifolds.

The atlas already uses the reduced product, the EHP sequence at 2, the bound $2^{2n}$ for the exponent of $S^{2n+1}$, and the relation between vector fields and Whitehead squares. This note looks for what lies beside them.

How sure each statement is: **theorem** (proved in print, with the place), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the place, not that it checked the proof. "Helper" means that only a cheaper model read it; read the place before anything is cited.

## 1. The answer in short

No new value for a homotopy group of a sphere. The gain is one subject that the essays lack, multiplications on $S^3$ and $S^7$ (idea 1), one open problem of the atlas in words that anyone can follow (idea 2), three errors in print (idea 3), and an independent check of two formulas for $\operatorname{SU}(n)$ (idea 4).

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **Twelve multiplications on $S^3$, 120 on $S^7$**: which are associative or commutative up to homotopy | a section with a table in `hopf-fibrations`, a test against $\pi_6(S^3)$ and $\pi_{14}(S^7)$ | theorem, read; one column ours | none | small |
| 2 | **Can two points of a sphere change places?** The open question on $\theta_6$ is the case $S^{126}$ | a section in `kervaire-invariant-one`, a line at the open problem | theorem, read; the translation to $S^{126}$ ours | read the place that joins halving and $\theta_j$ | small |
| 3 | **Three errors in print**: a lemma that fails on $S^2$, a sphere of the wrong dimension, an inequality the wrong way round | entries on the corrections page | read; proofs ours | none | very small |
| 4 | **James numbers check $\pi_{2n+4}(\operatorname{SU}(n))$** | a test, a paragraph in `bott-periodicity` or `why-24` | table read; the comparison ours | write out why the two must agree | small |
| 5 | **What $H$ does to a word**: the James–Hopf map by hand | an example with a small picture in `from-unstable-to-stable` | theorem; helper | read pp. 176–178 of 1955 | small |
| 6 | **What the Hopf construction reaches**, and the kernel of $E$ as Whitehead products | a section in `from-unstable-to-stable`, a test against the element tables | theorem, read | test $r<3n$ in our tables | small to medium |
| 7 | **Commutators in $\operatorname{U}(n)$** have order $\frac{(m+n-1)!}{(m-1)!\,(n-1)!}$ | a paragraph in `bott-periodicity`, a test | theorem of Bott, read in James; the order ours | none | very small |
| 8 | **The 24 in quaternionic Stiefel manifolds** | a bullet in `why-24` | theorem, read | none | very small |
| 9 | **How often complex and quaternionic vector fields exist**: the numbers $b_k$ and $c_k$ | a table with a test beside the real vector fields | theorem, partly read; checked by a helper for $k\le13$ | read p. 70 of the book | small to medium |


## 2. The ideas in detail

### 1. Multiplications on spheres

Read: *Multiplication on spheres* I (1957), pp. 192 and 194, and II (1957), pp. 545, 546 and 548. A multiplication on $S^n$ is a map $S^n\times S^n\to S^n$ with a two-sided unit; two are counted as one if they are homotopic.

- If $S^n$ has a multiplication, the classes of all multiplications correspond to the elements of $\pi_{2n}(S^n)$ (II, Theorem 1.1). So there is 1 on $S^1$, there are 12 on $S^3$ (II, Theorem 1.3), and **120 on $S^7$**; the number 120 is not printed there, it is the order of our $\pi_{14}(S^7)$.
- None on $S^3$ or $S^7$ is commutative up to homotopy (I, Theorem 1.1).
- On $S^3$ eight are associative up to homotopy and four are not (II, Theorem 1.3). If a multiplication differs from the quaternions by $m\omega$, with $\omega$ a generator of $\pi_6(S^3)=\mathbb{Z}/12$, it is associative up to homotopy exactly for $m\equiv0,1$ modulo 3 (II, Theorem 3.2). Only two classes, the quaternions and their opposite, contain a multiplication that is associative on the nose.
- On $S^7$ none is associative up to homotopy (II, Theorem 1.4). The essay says only that the octonions are not associative.

**Ours**, from (3.1) and (3.4) of II: the commutator of the $m$-th multiplication is $\pm(2m-1)\omega$. The opposite multiplication belongs to $1-m$.

| $m$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| associative up to homotopy | yes | yes | no | yes | yes | no | yes | yes | no | yes | yes | no |
| order of the commutator | 12 | 12 | 4 | 12 | 12 | 4 | 12 | 12 | 4 | 12 | 12 | 4 |

So the commutator has order 12 exactly for the eight. It is never zero, because $2m-1$ is odd: this is Theorem 1.1 of part I again. Whether the same formula holds on $S^7$ with 120 depends on a fact about the octonions that we did not check.

### 2. Can two points of a sphere change places?

Read: the preface of *The Topology of Stiefel Manifolds* (1976), p. viii; Theorem 1.13 = 22.6 (pp. 141–142) in the text layer, by the main session.

Take all pairs of points $x\neq\pm y$ on a sphere. Can this space be deformed into itself until every pair $(x,y)$ has become $(y,x)$? James's theorem, for $n$ odd: on $S^{n-1}$ this is possible exactly if the Whitehead square $w_n\in\pi_{2n-1}(S^n)$ is twice another element. James knew it for $n=3,7,15,31$, that is for $S^2$, $S^6$, $S^{14}$ and $S^{30}$. On spheres of odd dimension it is never possible (ours: hold $x$ fixed, and the swap acts with degree $-1$ on the sphere of directions).

What has become of the question: by Hill, Hopkins and Ravenel, Theorem 1.5, cited in the atlas, $w_{n+1}$ is twice an element only if $n\in\{1,2,6,14,30,62,126\}$. On $S^{62}$ the swap is possible, since $w_{63}$ is divisible by 2 (Cohen–Johnson, in `from-unstable-to-stable`). There remains $S^{126}$. That is the open problem `strong_kervaire_theta_6`: is there a $\theta_6$ of order 2? The step from the order of $\theta_6$ to $w_{127}$ should be read at a source (Barratt, Jones and Mahowald) before this is written.

### 3. Three errors in print

1. *Products between homotopy groups* (1971), Lemma 5.5, p. 340 (read). Let $D\colon\pi_r(S^q)\to\pi_{r+1}(S^q)$ be the relative Samelson product with the generator of $\pi_1(\operatorname{SO}(q))$. The lemma says $D^4=0$ for $q\geq2$, because $\eta_q\eta_{q+1}\eta_{q+2}\eta_{q+3}=0$. For $q=2$ this product is $\eta_2\circ\eta_3^3=6\,(\eta_2\circ\nu')\neq0$ in $\pi_6(S^2)=\mathbb{Z}/12$, and it is $D^4\iota_2$ by the formula (5.4) of the paper. From $q=3$ on the lemma holds. The theorem that uses it, $D^6=0$ on the homotopy of rotation groups, is not touched (helper). The book of 1976 repeats the statement, without a condition on $q$, as Proposition 16.9, p. 106 (read).
2. The preface of the book, p. viii (read), puts the question of idea 2 on $S^n$ and lists $n=1,3,7,15,31$. On these spheres the swap is impossible (idea 2); on $S^1$ it exchanges the two parts of the space. The theorem in the book is about $S^{n-1}$.
3. The book, p. 93 (read), quotes the splitting theorem of Barratt and Mahowald for $n\leq13$. It holds for $n\geq13$; the atlas has it right.

### 4. James numbers check two formulas for SU(n)

Read: the book, Problem 12, p. 153, after Sigrist 1968. Let $W_{n,k}$ be the space of $k$ orthonormal vectors in $\mathbb{C}^n$. The James number $U(n,k)$ is the index of the image of $\pi_{2n-1}(W_{n,k})$ in $\pi_{2n-1}(S^{2n-1})=\mathbb{Z}$. For $k=3$ the book prints it for $n$ modulo 24:

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $U(n,3)$ | 2 | 6 | 24 | 4 | 12 | 3 | 8 | 12 | 6 | 2 | 24 | 12 |

| $n$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $U(n,3)$ | 4 | 3 | 24 | 4 | 6 | 6 | 8 | 12 | 12 | 1 | 24 | 12 |

**Ours:** in all residue classes, where the rules of the atlas apply,

$$
|\pi_{2m+4}(\operatorname{SU}(m))|=\frac{(m+2)!}{U(m+3,3)} .
$$

The atlas has these groups from a handbook that states them without proof (`su_2n_plus_4_even`, `su_2n_plus_4_odd`). The two come from different sources, so the agreement is a real check. It is a comparison of numbers so far; a proof should follow from the exact sequence of $\operatorname{SU}(m)\to\operatorname{SU}(m+3)$. In one line, also ours: $U(n,3)=24/\gcd(n,24)$, divided by 4 if $n\equiv3$ and by 2 if $n\equiv7$ modulo 8.

### 5. What $H$ does to a word

Helper: *Reduced product spaces* (1955), pp. 172–178. A point of $J(S^n)$ is a word $x_1x_2\dots x_k$ in points of the sphere. The map to $J(S^{2n})$ sends it to the word of all pairs $x_i\wedge x_j$ with $i<j$, in the order 12, 13, 23, 14, 24, 34. This is $H$. The essay says that $H$ generalizes the Hopf invariant, and never what it is.

### 6. What the Hopf construction reaches

Read: *On the suspension sequence* (1957), pp. 95–98. A map $S^p\times S^q\to S^n$ gives an element of $\pi_{p+q+1}(S^{n+1})$, as the multiplication on $S^3$ gives $\nu$.

- An element of $\pi_{r+1}(S^3)$, $r\geq3$, made in this way is killed by 12 (Corollary 6.3). So the elements of order $p\geq5$ on $S^3$, the first being $\alpha_1\in\pi_{2p}(S^3)$, need another construction, as James remarks on p. 96. With $p,q\geq3$ it is even killed by 2 (Theorem 6.4).
- For $r<3n$ the kernel of $E\colon\pi_r(S^n)\to\pi_{r+1}(S^{n+1})$ consists of the products $[\alpha,\iota_n]$ (Theorem 7.7). For $r=3n$ this fails: on $\pi_6(S^2)$ the products vanish and $E$ is not injective.
- For $r\leq3n$ every element of $\pi_{r+1}(S^{n+1})$ comes from the Hopf construction; for $r=3n$ this supposes that $\pi_{2n+1}(S^{n+1})$ has no element of Hopf invariant one (Theorem 7.8).

The second line can be tested against the element tables, which list the boundary map in the stems 1 to 7.

### 7. Commutators in unitary groups

Read: the book, p. 123, after Bott. Let $\alpha\in\pi_{2m-1}(\operatorname{U}(m))$ and $\beta\in\pi_{2n-1}(\operatorname{U}(n))$ be the elements that go as far as possible onto the spheres. In $\operatorname{U}(m+n-1)$ their Samelson product, the commutator, is $(m-1)!\,(n-1)!$ times a generator of $\pi_{2(m+n-1)}(\operatorname{U}(m+n-1))=\mathbb{Z}/(m+n-1)!$. So $\operatorname{U}(m)$ and $\operatorname{U}(n)$ commute there up to homotopy only for $m=n=1$. For $m=n=2$ the order is 6: the commutator of $S^3$, of order 12, keeps order 6 in $\pi_6(\operatorname{SU}(3))=\mathbb{Z}/6$.

### 8. The 24 in quaternionic Stiefel manifolds

Read: *Spaces associated with Stiefel manifolds* (1959), (2.10), p. 121. The two-cell quasiprojective space $Q_{m,2}$ over the quaternions is attached by $\pm m\nu$, and the two-cell projective space $P_{m,2}$ by $\pm(m-2)\nu$. So these spaces repeat with period 24. In the book (helper): the pairs of orthonormal vectors in $\mathbb{H}^m$ have a section over the unit sphere exactly if 24 divides $m$.

### 9. Complex and quaternionic vector fields

Read: the book, Theorem 10.11 and (10.12), p. 65. By Atiyah–Todd and Adams–Walker the unit sphere of $\mathbb{C}^n$ has $k-1$ complex vector fields exactly if $b_k$ divides $n$, where $b_k$ is the least $n$ for which the coefficients of $y,\dots,y^{k-1}$ in $(\log(1+y)/y)^n$ are integers: $1,2,24,24,2880,2880,\dots$ For the quaternions (helper, p. 70) the numbers are $c_2=24$, $c_3=1440$, $c_4=362880$. A helper compared the closed formulas with the power series for $k\le13$.

## 3. Smaller things

All from a helper, unless said otherwise.

- On an even sphere every threefold Whitehead product has order dividing 3 and all fourfold ones are zero; on an odd sphere the threefold ones are zero (1957, pp. 86 and 91). `hopf-fibrations` has this for $\iota$ only.
- Problem (12.4) of 1957, p. 106: does a map of degree $-1$ on an odd sphere negate every homotopy group? For stems up to 32 at the prime 2 the answer should be yes by our table of $w\circ H(\alpha)$. The sign conventions were not checked.
- (12.10) of the same list wishes for a set of generators for the homotopy groups of spheres.
- With Fantham and Mather (1996), Theorem 2, p. 387: $J(X)\simeq\Omega\Sigma X$ for a compact Lie group acting, under a condition on $X$ that leaves out spheres with $S^0$ as fixed points. The proof is a sketch. A possible reference for the $C_2$-equivariant EHP sequence.
- The book, chapter 24, collects open problems of 1976 on Stiefel manifolds. Their fate was not looked up.

## 4. Looked at, without use for the atlas

*Submersions and immersions of manifolds* (1967, with Thomas), *Quasigroups and topology* (1964), *On the maps of one fibre space into another* (1971), the report on Quillen's work (1978). The later work on fibrewise topology, uniform spaces and the category of Lusternik and Schnirelmann, and the books on the lives of mathematicians, were left out by their titles.

## 5. Doubts and gaps

- Of about 130 works we had 13. The gaps that matter are named in the bibliography.
- Chapters 8 to 10 of the book were skimmed; formulas of chapters 13, 18, 20, 21 and 23 come from a poor text layer. Look at the page before using one.
- Whether the three errors have been noted in print was not looked up.
