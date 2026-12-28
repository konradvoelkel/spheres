A hairy ball cannot be combed: every continuous vector field on $S^2$ that is tangent to the sphere has a zero. The equation $x^2+y^2+z^2=1$ makes sense over every field, and so does the question. Over the complex numbers, over the 2-adic numbers and over every finite field of odd characteristic the sphere can be combed. The answer depends on how many squares one needs to write $-1$ as a sum.

## The question

Let $k$ be a field in which $2\neq0$, and $S^n_k$ the quadric $x_1^2+\dots+x_{n+1}^2=1$. A *vector field* is a row of $n+1$ polynomials $v=(v_1,\dots,v_{n+1})$ with $x_1v_1+\dots+x_{n+1}v_{n+1}=0$ on the quadric. To *comb* the sphere is to find a $v$ without a zero, not even one with coordinates in a larger field.

If $n$ is odd, this is always possible: $v=(x_2,-x_1,x_4,-x_3,\dots)$. So let $n$ be even.

Umberto Zannier asked for which fields the row $(x,y,z)$ is the first row of a $3\times3$ matrix with determinant 1 whose entries are polynomial functions on the sphere. This is the same as combing $S^2$ [@AnanyevskiyLevine2025, Remark 1.7, p. 4]. He could do it over the $p$-adic numbers for odd $p$, and asked for $p=2$.

## If −1 is a sum of two squares

Let $a^2+b^2=-1$, for example $a=i$, $b=0$ over $\mathbb{C}$, or $a=b=1$ over the field with three elements. Put $t=(a,b,1)$, and take the vector product

$$
v(x)=t\times x .
$$

It is perpendicular to $x$. It is zero only if $x$ is a multiple of $t$. But $t\cdot t=a^2+b^2+1=0$, so a multiple of $t$ has $x\cdot x=0$ and does not lie on the sphere. Over $\mathbb{R}$ the axis of a rotation meets the sphere in two poles. Here the axis misses the sphere. (Ananyevskiy and Levine have another formula of this kind [@AnanyevskiyLevine2025, Remark 1.10, p. 5].)

In a finite field $-1$ is always a sum of two squares. Over $\mathbb{F}_3$ the sphere $S^2$ has only six points with coordinates in the field, $\pm e_1$, $\pm e_2$, $\pm e_3$, but the $v$ above has no zero over any larger field either.

## The theorem

The *level* $s(k)$ is the least number of squares with sum $-1$, or $\infty$. It is always a power of 2 or $\infty$, by a theorem of Pfister.

**Theorem** (Ananyevskiy, Levine) [@AnanyevskiyLevine2025, Corollary 4.3, p. 17]. For even $n>0$ the sphere $S^n_k$ can be combed if and only if $s(k)\leq2n+1$.

As the level is a power of 2, this gives the following table (the thresholds are computed by us).

| | can be combed exactly if the level is at most |
|---|---|
| $S^2$ | 4 |
| $S^4$, $S^6$ | 8 |
| $S^8$, $S^{10}$, $S^{12}$, $S^{14}$ | 16 |

For some fields this says:

| field | level | even spheres that can be combed |
|---|---|---|
| $\mathbb{R}$, $\mathbb{Q}$, every field with an ordering | $\infty$ | none |
| $\mathbb{C}$, $\mathbb{F}_q$ with $q\equiv1$ mod 4 | 1 | all |
| $\mathbb{F}_q$ with $q\equiv3$ mod 4 | 2 | all |
| the 2-adic numbers $\mathbb{Q}_2$ | 4 | all |
| $\mathbb{Q}(\sqrt{-7})$ | 4 | all |

A number field has level at most 4 or an ordering, so for number fields the only obstruction is the one from topology. Over a field of level 8 the sphere $S^4$ can be combed and $S^2$ cannot. Topology does not see such a thing. (Pfister showed that every power of 2 is a level. We have not read his paper.)

**Where the condition comes from.** The obstruction is the Euler class of the tangent bundle, as in [the splitting of a line](/notes/vector-bundles/#splitting-off-a-line). Over $\mathbb{R}$ it is the Euler characteristic, 2. Over a field the Euler characteristic of the completed quadric is a [quadratic form](/notes/why-quadratic-forms/), and the question is whether this form comes from points at infinity. The answer is: exactly if $-1$ is a *product* of values of $x_1^2+\dots+x_{n+1}^2$ [@AnanyevskiyLevine2025, Theorem 1.1, p. 2]. For $S^2$ over $\mathbb{Q}_2$ one can check the condition by hand (our example). $-1$ is not a sum of three squares there. But $3=1+1+1$ and $5=4+1$ are, and $-15$ is a square in $\mathbb{Q}_2$ because $-15\equiv1$ modulo 8. So $-1$ is $3\cdot5$ times a square.

## An explicit comb over the 2-adic numbers

The theorem gives no formula. Peter Müller found one after he had seen it. Let $\omega$ be a root of $T^2-T+2$, that is $\omega=\frac{1\pm\sqrt{-7}}2$. On the sphere $x^2+y^2+z^2=1$ the matrix

$$
\begin{pmatrix}
x&y&z\\
-y+z+1&(1-\omega)x+y+(1+\omega)z+\omega&-x-y+2z+1-\omega\\
\omega y+(2-\omega)z&(1-2\omega)x+(1+\omega)y+3z+1&-2x+(2-\omega)z-\omega
\end{pmatrix}
$$

has the determinant $2-\omega$ [@AnanyevskiyLevine2025, p. 5]. This is a number, not zero, and one of the two roots makes it invertible even in the 2-adic integers. (We checked the determinant on all points of the sphere over four finite fields.) Subtract from the second and the third row their components along the first. Then one has two vector fields which are independent at every point.

## All or nothing

Two independent fields on $S^2$ are as many as there can be. This is no accident.

**Theorem** (Ananyevskiy, Fasel) [@AnanyevskiyFasel2026, Theorem 2, p. 3]. Let $k$ be perfect and $n>0$ even. If $S^n_k$ has one vector field without zeros, then it has $n$ vector fields that are independent at every point.

The spheres with $n$ independent fields are called parallelizable. In topology these are $S^1$, $S^3$ and $S^7$ and no others. Over $\mathbb{C}$ all spheres $S^n$ are parallelizable, for $n$ even by the two theorems, and for odd $n\geq3$ by a third one [@AnanyevskiyFasel2026, Theorem 3, p. 3]. How does this fit with topology? The complex quadric has the shape of the real sphere, but its tangent bundle is the *complexified* one, $TS^n\otimes\mathbb{C}$. After adding one trivial line it becomes trivial, and a complex bundle of rank $n$ on $S^n$ with this property is trivial itself (this remark is ours). So there is no contradiction.

For odd $n$ there is always one field, and one can ask for the largest number. Over $\mathbb{R}$ this is the classical problem which Adams solved. Over other fields, and for other quadrics, the authors have a complete answer up to dimension 3 and some results beyond. In general they call the question "wildly open" [@AnanyevskiyFasel2026, p. 4].

## Vector fields as elements of a stem

Over $\mathbb{R}$ the vector fields come back in another atlas. Write $n+1=(2a+1)\,2^{c+4d}$ with $0\leq c\leq3$. By Hurwitz, Radon and Adams, $S^n$ has exactly $2^c+8d-1$ independent vector fields. (From here on $k$ is a number and not a field.)

| $n$ | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 31 |
|---|---|---|---|---|---|---|---|---|---|
| fields | 1 | 3 | 1 | 7 | 1 | 3 | 1 | 8 | 9 |

They can be made linear: there are orthogonal matrices $A_1,\dots,A_k$ with $A_i^2=-1$, and $A_iA_j=-A_jA_i$ for $i\neq j$, and the fields are $v\mapsto A_iv$. Put $A_0=1$ and

$$
f(v,x_0,\dots,x_k)=\Bigl(2\sum_i x_iA_iv,\ \ \sum_i x_i^2-|v|^2\Bigr).
$$

For $w=(v,x_0,\dots,x_k)$ we have $|f(w)|=|w|^2$, so $f$ is a quadratic map from the sphere of dimension $n+k+1$ to that of dimension $n+1$. For $n=k=1$, 3, 7 this is a Hopf map. In general it need not be essential. But $f(-w)=f(w)$, and if one remembers this symmetry, it never is trivial. It gives an element of a [$C_2$-equivariant stem](/c2-stable/) in degree $(k,\,n+k+2)$ (stem, weight), and homology with coefficients $\mathbb{F}_2$, taken with the symmetry, detects it: its image is the class $\theta/(\rho^k\tau^n)$ in the equivariant homology of a point.

**Theorem** [@GuoLiLuMaWuXuYangZhang2026, Theorem A, p. 2, and Theorems 6.1 and 6.3, pp. 25–26]. The class $\theta/(\rho^k\tau^n)$ is the image of an element of the equivariant stem if and only if $S^n$ has $k$ independent vector fields.

So the number of vector fields on spheres can be read off from a very simple table, the homology of a point: one only has to know which of its classes come from spheres. The authors write that this was a great surprise to them. (It is a preprint of 2026, and we did not check the proof beyond the formula above.)
