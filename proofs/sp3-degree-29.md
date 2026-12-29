# $\pi_{29}(\operatorname{Sp}(3))$ at the prime 2

**Claim (ours, unrefereed).** $\pi_{29}(\operatorname{Sp}(3))_{(2)}\cong\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$, so with the odd part $\mathbb{Z}/9$ the group is $\mathbb{Z}/72\oplus(\mathbb{Z}/2)^2$.
No source read here states it. Entry: `sp3_degree_29_two_part_order`. `tests/test_sp3_degree_29.py` computes every number of §2.

All groups are 2-primary. $X=\operatorname{Sp}/\operatorname{Sp}(3)$, $Y=\operatorname{Sp}/\operatorname{Sp}(4)$, and $\partial$ is the boundary map of the fibration $S^{15}\to X\to Y$.
Below dimension 34 the space $X$ is the quasi-projective space with one cell in each dimension $15,19,23,27,31$, and $Y$ the same without the cell 15.

## 1. What is taken as known

1. $\pi_{29}(\operatorname{Sp}(3))\cong\mathbb{Z}/2\oplus\pi_{30}(X)$ (Morisugi 1987, Proposition 3.1, p. 372; read as printed, its proof not).
2. $\pi_{30}(X)$ has order $2^4$, the image of $i\colon\pi_{30}(S^{15})\to\pi_{30}(X)$ is $\langle i\rho_{15}\rangle\cong\mathbb{Z}/4$, and $\pi_{30}(Y)$ is stable
   (the order part of the item `sp3_degree_29_two_part_order`, which rests on Lundell's $\pi_{28}(\operatorname{Sp}(3))$, $\pi_{28}(\operatorname{Sp}(4))$ and the order $2^6$ of
   $\pi_{29}(\operatorname{Sp}(4))$, and on $\Delta(\eta_{15}\kappa_{16})=0$ and $\Delta\rho_{15}$ of order 4).
3. $\pi_{29}(S^{15})=\mathbb{Z}/4\,\sigma_{15}^2\oplus\mathbb{Z}/2\,\kappa_{15}$; stably $\sigma^2$ has order 2 and Adams filtration 2 ($h_3^2$), and $\kappa$ has filtration 4 ($d_0$) (Toda, Theorem 10.3, as recorded in the atlas; not reread here).

It follows from 2 that $\ker\partial\subset\pi_{30}(Y)$ has order $2^4/4=4$.

## 2. The numbers from $J$-homology

$J$ is the fibre of $\psi^3-1$ on $KO$. For the cells $4j+3$ with $a\le j\le b$ write $J_{30}(a,b)$; its torsion is the cokernel computed in the test, on the basis of $KO$ described next,
made from the basis $e_j=(L-L^{-1})(L+L^{-1}-2)^j$ of $K^1$. Write $f_j$ for the generator of $KO$ there: the element dual to $e_j$ for $j$ odd, twice it for $j$ even. So
$f_3,\dots,f_7$ belong to the cells $15,\dots,31$, and the doubled ones are those of the cells 19 and 27. The Hurewicz map
$h\colon\pi_{30}\to J_{30}$ commutes with the maps of cells.

- **(a)** $h(i\rho_{15})=[f_3]$ up to a unit (the image of $J$), and $[f_3]$ has order 4 in $J_{30}(3,7)$.
- **(b)** $J_{30}(5,6)$ has order $2^7$, $[f_5]$ has order 16, $4[2f_6]=4[f_5]$.
- **(c)** $[4f_6-2f_5]$ has order 4 in $J_{30}(4,7)$.
- **(d)** In $J_{30}(3,7)$ every $\xi$ whose image in $J_{30}(4,7)$ is $[4f_6-2f_5]$ has $4\xi=2[f_3]\neq0$.

## 3. The proof

**(1) Two elements.** $\pi_{30}$ of the cells $19,23$ is an extension of $\pi_{30}(S^{23})=\mathbb{Z}/16\,\sigma$ by $\pi_{30}(S^{19})=\mathbb{Z}/8$, and maps isomorphically to $J_{30}(4,5)$
(both ends do, and the orders agree). Let $\tilde\sigma$ have $h(\tilde\sigma)=[f_5]$. The class $2\nu$ on the cell 27 lifts to the cells $19,23,27$: the obstruction is
$\varphi\circ2\nu=2(\varphi\circ\nu)$ for the attaching map $\varphi\in\pi_{26}$ of the cells $19,23$,
which is an odd multiple of $\nu$ on the cell 23. Its image on $S^{23}$ is a multiple of $2\nu^2=0$, so $\varphi\circ2\nu$ comes from $\pi_{29}(S^{19})=\pi^s_{10}$, at 2 the
group $\mathbb{Z}/2\,\eta\mu_9$. Now $h(\varphi\circ\nu)$ maps to $J_{29}(S^{23})=J_6=0$, so it comes from $J_{29}(S^{19})=J_{10}$, of order 2, and $h(\varphi\circ2\nu)=0$. The map
$J_{29}(S^{19})\to J_{29}$ of the cells $19,23$ is injective, since the boundary of $h(\sigma)$ is $h$ of the composite of $\sigma$ with the attaching map of the cell 23, an even
multiple of $\nu$. As $h(\eta\mu_9)\ne0$, $\varphi\circ2\nu=0$. Changing the lift by the cells below, and by an odd factor, gives $w$ with $h(w)=[2f_6]$.

**(2) $w$ has Adams filtration 1.** Let $W=S^{23}\cup e^{27}$ be the cells 23 and 27 (attached by an odd multiple of $\nu$) and $\bar w$ the image of $w$. The map
$h$ is injective on $\pi_{30}(W)$, since it is on $\pi_{30}(S^{23})$ and $\pi_{30}(S^{27})$ and $J_{30}(S^{23})\to J_{30}(W)$ is injective (orders, (b)). So (b) gives
$4\bar w=4\sigma\neq0$. Suppose $\bar w$ had filtration $\ge2$. Then $4\bar w$ would have filtration $\ge4$. But $4\sigma$ is detected in $W$ by $h_0^2h_3$ on the bottom cell, in
filtration 3: this class is not zero in $\operatorname{Ext}$ (the cell 27 has nothing in stem 4 to hit it), and no differential reaches it, since the stem 31 of $W$ has no class of
filtration $\le1$. So $\bar w$ has filtration exactly 1.

**(3)** The only class of filtration 1 in $\operatorname{Ext}$ of $Y$ in stem 30 is $h_3$ on the cell 23: the cell 19 (stem 11) and the cell 31 (stem $-1$) have none, and
$h_2$ on the cell 27 does not lift, its boundary $h_2^2$ on the cell 23 not being zero. It detects $\tilde\sigma$. On the cells $19,23,27$ it is also the only class of filtration 1 in stem 30; there $w$ has filtration 1 by (2), and the class stays
nonzero in $Y$ because $\mathrm{Sq}^8x_{23}=0$. So it detects $w$ too, and $w-\tilde\sigma$ has filtration $\ge2$.

**(4) $\partial(2w-2\tilde\sigma)=0$.** The restriction $H^*(X)\to H^*(S^{15})$ is onto, so $\partial$ raises the Adams filtration. Hence $\partial(w-\tilde\sigma)=a\sigma_{15}^2+b\kappa_{15}$
has stably filtration $\ge3$, which forces $a$ to be even by 1.3. So $\partial(2w-2\tilde\sigma)=2a\,\sigma_{15}^2+2b\,\kappa_{15}=0$.

**(5) The group.** Put $z=2w-2\tilde\sigma\in\ker\partial$. By (c) $h(z)$ has order 4, so $z$ has order at least 4 and generates $\ker\partial$. Let $x\in\pi_{30}(X)$ lie over $z$.
Then $4x\in\langle i\rho_{15}\rangle$, on which $h$ is injective by (a), and by (d) $4h(x)=2h(i\rho_{15})$. So $4x=2\,i\rho_{15}\ne0$. The group of order 16 is generated by
$x$ and $i\rho_{15}$, with $8x=0$, $4x=2\,i\rho_{15}$: it is $\mathbb{Z}/8\,x\oplus\mathbb{Z}/2\,(i\rho_{15}-2x)$. With 1.1 this is the claim. $\square$

## 4. What stands behind it

The candidates $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$ and $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$ were found by a second reader of the order on 2026-12-28, with the parity of §3 (4) left open.
The numbers of §2 came out the same with $\psi^5$ in place of $\psi^3$.

A second reading of this note (another instance of Claude, 2026-12-29) rebuilt the lattice from $KO$ of $\mathbb{H}P^\infty$, confirmed (a) to (d) with $\psi^3$ and $\psi^5$ and the
classes of (2) and (3) with a resolution of its own, and found one false statement, in (1), which is repaired above. It did not check Lundell's groups or the inputs of §1
beyond Morisugi's statement. It also found that the sequence of $\operatorname{Sp}(3)\to\operatorname{Sp}(4)\to S^{15}$ cannot tell the two candidates apart.

A third reader (a new instance, 2026-12-29), given §§1–3 without this section and asked to refute them, found that they hold, with $J$ computed from the Chern character and a
resolution of its own. They asked for the link from (2) to (3) and the full list of inputs in 1.2, both now written out.
