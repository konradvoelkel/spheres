In a commutative ring the order of the factors does not matter. In homotopy theory one asks for more: a homotopy from $xy$ to $yx$, a homotopy between homotopies, and so on without end. All ways to ask for all of this at once are equivalent, by a theorem of May. A symmetry changes that. With the group $C_2$ there are two kinds of commutativity, with $C_4$ there are five, and for the cyclic groups of order $p^n$ one meets a famous sequence of numbers.

## A second product

Let $C_2=\{1,g\}$ act on a ring $R$, for example by complex conjugation on $\mathbb{C}$. From two elements we can form $xy$. From one element we can also form $x\cdot gx$. In $\mathbb{C}$ this is the square of the absolute value, a real number: it is fixed by $g$, because $g(x\cdot gx)=gx\cdot x$ and the factors may be exchanged.

If commutativity only holds up to homotopy, then $x\cdot gx$ is only fixed up to homotopy, and this is not good enough to be a point of the fixed points $R^{C_2}$. That there is such a map, the *norm* from $R$ to $R^{C_2}$, is an extra demand. So there are two kinds of commutative ring spectra with an action of $C_2$, without and with norm [@BlumbergHill2015, Theorem 1.2 and Example 6.12, pp. 3–4 and 26].

The difference is not idle. The norm from $C_2$ to $C_8$ is the tool with which Hill, Hopkins and Ravenel built the cohomology theory that settles [the Kervaire invariant](/notes/kervaire-invariant-one/#why-it-stops) in all dimensions above 126. And a localization, harmless without symmetry, can destroy norms [@BlumbergHill2015, p. 3].

## The rules

For a finite group $G$ one can ask for a norm from $K$ to $H$ for some pairs of subgroups $K\leq H$ and not for others. Write $K\to H$ if it is there. Which choices are possible? There are four rules [@HillMengLi2024, Definition 1.1, p. 1]:

- always $K\to K$, and if $L\to K$ and $K\to H$, then $L\to H$;
- $K\to H$ only if $K$ lies in $H$;
- if $K\to H$, then also $gKg^{-1}\to gHg^{-1}$;
- if $K\to H$ and $J$ lies in $H$, then $K\cap J\to J$.

A choice that obeys the rules is a *transfer system*. By the work of many authors every one of them occurs, and it determines the kind of commutativity completely [@DeMark2026, p. 1]. So a question about infinitely many homotopies has become a finite puzzle.

## Counting

Take $G=C_{p^n}$. Its subgroups form a chain $0<1<\dots<n$, and the last rule says: if $i\to j$, then $i\to k$ for all $k$ between them. For $C_4$ these are the solutions, apart from $i\to i$:

$$
\varnothing,\qquad 0\to1,\qquad 1\to2,\qquad 0\to1\text{ and }0\to2,\qquad\text{all three}.
$$

Five of them. The choice $0\to1$, $1\to2$ alone is not allowed, since then $0\to2$ follows. Balchin, Barnes and Roitzheim proved that the number for $C_{p^n}$ is the Catalan number $\frac1{n+2}\binom{2n+2}{n+1}$ [@HillMengLi2024, Theorem 1.5, p. 2]. The same number counts the ways to bracket a product of $n+2$ factors.

A ring has an addition too, and for sums there are transfers $K\to H$ in the same way, $x+gx$ in the example. Not every kind of addition goes with every kind of multiplication: the norm of a sum contains transfers, as $(x+y)(gx+gy)=x\,gx+y\,gy+(x\,gy+g(x\,gy))$ shows. Hill, Meng and Li counted the pairs that fit together, and found the next row of the same family, the Fuss–Catalan numbers $\frac1{3n+4}\binom{3n+4}{n+1}$ [@HillMengLi2024, Theorem 1.7, p. 2].

| group | 1 | $C_p$ | $C_{p^2}$ | $C_{p^3}$ | $C_{p^4}$ |
|---|---|---|---|---|---|
| kinds of multiplication | 1 | 2 | 5 | 14 | 42 |
| pairs of addition and multiplication | 1 | 3 | 12 | 55 | 273 |

For $C_p$ the three pairs are: no transfer and no norm, a transfer only, both. A norm without a transfer is impossible, by the formula above.

For other groups there is no such formula. We counted with a small program: 9 kinds for the symmetries $S_3$ of a triangle, 10 for $C_6$, and 19 for Klein's four-group.

## Where a norm forbids an equation

In motivic homotopy theory the place of the subgroups is taken by the finite separable extensions of a field, and the sphere has a norm for each of them. On $\pi_{0,0}$, the ring of [quadratic forms](/notes/why-quadratic-forms/), it is a multiplicative transfer that Rost defined.

Now [invert $\eta$](/notes/eta-is-not-nilpotent/#what-the-η-periodic-atlas-shows). In $\pi_{0,0}$ this sets the hyperbolic plane $h=\langle1\rangle+\langle-1\rangle$ to zero, and one gets the Witt ring. Does the new ring still have norms? Then the norm of $h$ from $k(\sqrt a)$ to $k$ would have to be zero too. But in the Witt ring of $k$ it is

$$
N(h)=\langle2\rangle-\langle2a\rangle
$$

[@BachmannHoyois2021, Example 12.12, pp. 65–66]. For $k=\mathbb{R}$ and $a=-1$ this is $\langle1\rangle+\langle1\rangle$, which has signature 2. One can see this without the formula: the signature of a norm from $\mathbb{C}$ is the rank, and $h$ has rank 2 (our check).

So $\mathbb{1}[\eta^{-1}]$ is a commutative ring without all norms, over every base with a point of characteristic other than 2 [@BachmannHoyois2021, Example 12.11, p. 65]. If one insists on norms and inverts $\eta$ in that world, then over a field of characteristic other than 2 nothing at all is left, $1=0$ [@BachmannHoyois2021, Example 12.12, p. 65]. Inverting a number does no harm: $\mathbb{1}[1/n]$ keeps its norms [@BachmannHoyois2021, Proposition 12.8 and Lemma 12.9, p. 65].
