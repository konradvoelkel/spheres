The zeta function takes two kinds of values at whole numbers. Those at negative odd numbers are fractions, and the denominators of their halves are the orders of the [image of J](/notes/image-of-j/). Those at 3, 5, 7, … are not known in closed form, and each belongs to a copy of $\mathbb{Q}$ in the stable stems of the
motivic sphere over $\mathbb{Z}$. Jack Morava pointed out the parallel. Both halves are theorems; that they have one common reason is a hope.

## One list of numbers

For $n\ge2$ put $\zeta(1-n)$ beside $\zeta(n)$. Euler's formula is $\zeta(1-n)=-B_n/n$, with the Bernoulli numbers $B_n$. They vanish for odd $n\ge3$.

| $n$ | $\zeta(1-n)$ | $\zeta(n)$ | Order of the image of J in stem $2n-1$ | $\pi_{-1,-n}$ over $\mathbb{Z}$, tensored with $\mathbb{Q}$ |
|---|---|---|---|---|
| 2 | $-1/12$ | $\pi^2/6$ | 24 | 0 |
| 3 | 0 | $1.2020\ldots$ | – | $\mathbb{Q}$ |
| 4 | $1/120$ | $\pi^4/90$ | 240 | 0 |
| 5 | 0 | $1.0369\ldots$ | – | $\mathbb{Q}$ |
| 6 | $-1/252$ | $\pi^6/945$ | 504 | 0 |
| 7 | 0 | $1.0083\ldots$ | – | $\mathbb{Q}$ |

For even $n$ the first value is a fraction and the second a rational multiple of $\pi^n$. For odd $n$ the first is zero and the second is the interesting one. The last two columns take turns in the same way.

## The even half: finite groups

The order in stem $2n-1$, $n$ even, is the denominator of $\zeta(1-n)/2$. This is the work of Adams, completed by Quillen's proof of the Adams conjecture; [the essay on the image of J](/notes/image-of-j/) tells it.

The groups have a description as extensions. A map $S^{2n-1}\to S^0$ has a cofibre with two cells, and its K-theory is an extension of one copy of $\mathbb{Z}$ by another that respects the Adams operations. At an odd prime $p$ these extensions are the line $s=1$ of the
[Adams–Novikov $E_2$ page](/ext/odd/): a group $\mathrm{Ext}^1$, cyclic in each stem where it is not zero, and equal to the $p$-part of the image of J [@Ravenel2003, Theorems 5.2.6 and 5.3.7].

## The odd half: rational groups

The algebraic K-groups of $\mathbb{Z}$ are known up to finite groups. Borel showed that for $j\ge2$ the rank of $K_j(\mathbb{Z})$ is 1 if $j=5,9,13,\dots$ and 0 otherwise [@Weibel2013KBook, Theorems IV.1.17 and IV.1.18]. So $K_{2n-1}(\mathbb{Z})$ is infinite exactly for odd $n\ge3$.

These groups, too, are extensions. There is a category of mixed Tate motives over $\mathbb{Z}$ with simple objects $\mathbb{Q}(n)$, and for $n\ge2$ [@DeligneGoncharov2005, (2.1.3)]

$$
\mathrm{Ext}^1(\mathbb{Q}(0),\mathbb{Q}(n))=K_{2n-1}(\mathbb{Z})\otimes\mathbb{Q}.
$$

Zeta enters through the regulator, which embeds $K_{2n-1}$ modulo torsion as a lattice in a real vector space. For the field $\mathbb{Q}$ and odd $n\ge3$ that space is a line, and the length of a generator is $\zeta(n)$ up to a rational factor. For even $n$ it is zero, and the same theorem says only that
$\zeta(n)$ is a rational multiple of $\pi^n$ [@Dupont2024MixedTate, Theorem 5.1].

## Where the sphere sees it

Over a regular base such as $\operatorname{Spec}\mathbb{Z}$, rational motivic stems are pieces of rational K-theory. With Borel's ranks [this gives](/motivic-stable/f/dfjk_rational_stems_spec_z/) for $n\ge2$

$$
\pi_{-1,-n}(\mathbb{1}_{\mathbb{Z}})\otimes\mathbb{Q}\cong
\begin{cases}\mathbb{Q}&n=3,5,7,\dots\\0&n\text{ even.}\end{cases}
$$

In all other cells of negative weight and positive Milnor–Witt stem the group is torsion. So the odd zeta values sit in one row of the motivic atlas, in stem $-1$. Topology does not see them there: complex realization ends in $\pi^s_{-1}=0$.

## What the parallel is, and what it is not

|  | Even $n$ | Odd $n\ge3$ |
|---|---|---|
| Value | $\zeta(1-n)$, by its denominator | $\zeta(n)$, up to a rational factor |
| $\mathrm{Ext}^1$ of | modules with Adams operations | mixed Tate motives over $\mathbb{Z}$ |
| The group | finite cyclic | $\mathbb{Q}$ |
| In the sphere | the topological one, stem $2n-1$ | the motivic one over $\mathbb{Z}$, stem $-1$, weight $-n$ |
| Shown by | Adams, Quillen | Borel |

- **Theorems.** Each column by itself.
- **An analogy.** That the columns belong together. Morava set the two groups $\mathrm{Ext}^1$ side by side [@Morava2007MotivicThom, §4.2], and noted that zeta values of both kinds appear in geometry: the first in vector bundles over spheres, the others in bundles of smooth discs [@Morava2009BaseMotives, §1].
- **A hope.** That there are motives over the sphere spectrum, as there are over $\mathbb{Z}$, which explain both. Morava sketched such a theory [@Morava2009BaseMotives]. No theorem that we know of makes the two halves one.

One place holds a trace of both: the K-theory of $\mathbb{Z}$ itself. In the degrees $2n-1$ with $n$ even it is finite, and $K_3(\mathbb{Z})=\mathbb{Z}/48$ [contains the 2-primary 3-stem](/notes/k3_of_the_integers/) with index 2; the image of J [injects in all these degrees](/notes/image-of-j/#what-the-k-theory-of-the-integers-keeps). In the degrees with $n\ge3$ odd it is infinite.
