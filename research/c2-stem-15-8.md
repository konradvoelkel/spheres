# The $C_2$-equivariant stem $\pi_{15,8}$

**Claim (ours, unrefereed).** For the 2-completed $C_2$-equivariant sphere $\pi:=\pi^{C_2}_{15,8}\cong\mathbb{Z}/64\oplus(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^2$, and
$\rho_{15}$ has order 64. Entries: `c2_stable_pi_15_8`, over $\mathbb{R}$ `motivic_stable_pi_15_8_r`; correction `gi_bi_two_extension_stem_15_coweight_7`.
No source read here states the group. The proof below uses no table of hidden extensions.

## 1. What is taken from the literature

**(B)** Balderrama, arXiv 2103.13895v3. $e:\pi\to J$ is the map to the sphere localized at $KU_{C_2}/2$. Bidegrees there are (stem, coweight), ours is $(15,7)$, so
$a=b=2$ in the row $(8a-1,4b-1)$ of Table 1 (p. 22; proved as Proposition 4.1.4, p. 14):
$J=E_{4,2}\{x,y\}$, $x=\rho_{2,2}$, $y=\omega_0\eta_0x$, with the relations (p. 13)
$$(3^8-1)\,x+\tfrac12(3^4-3^8)\,y=0,\qquad(3^4-1)\,y=0,\qquad\text{that is}\quad 32x=8y,\ 16y=0$$
(up to units, which do not matter as $16y=0$). So $J\cong\mathbb{Z}/64\oplus\mathbb{Z}/8$. The underlying class of $x$ generates $\pi_{15}S_{K(1)}=\mathbb{Z}/32$, that of $y$ is 0.
Here $\omega_0=\rho$ and $\eta_0=-\eta$ (Remark 2.2.2, p. 6).

This replaces the Bott class of $8+8\sigma$ and $\psi^3$ on it. The two agree: the class $\beta^8\tau^{-8}$ of the stem 16 and the weight 8 is invertible, and by Lemma 2.2.3 (p. 6)
$\psi^3$ multiplies it by $3^8(1+\frac12(3^{-4}-1)\rho\eta_0)$. As a function on $C_2$ this is $3^8$ at $1$ and $3^4$ at the involution, where $\rho\eta_0$ is $0$ and $2$; the
formula $81(2+s)^4$ in $\mathbb{Z}_2[s]/(s^2-1)$ has the same two values. The lemma is about the Borel theory of 2-completed KO, with $\psi^3$ acting stably. It is not about
Atiyah's KR, and the complexification of $8+8\sigma$ is not used.

**(E)** Guillou–Isaksen, arXiv 2404.14627v1, Figure 14.5, coweight 7 (p. 99), $E_\infty$ in stem 15, by filtration:

| f | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| classes | $\rho h_1h_4$ | $\rho^2h_1^2h_4$ | $h_0^3h_4$, $\rho^3h_1^3h_4$ | $h_0^4h_4$, $\tau h_1\cdot d_0$ | three | two | two | one |

12 of them are drawn; $\rho^2h_1^2h_4$ and $\rho^3h_1^3h_4$ are meant by the arrows. In stem 18 the filtrations are 4, 8, 9, 10, 11. Our own table of $\operatorname{Ext}$ over $\mathbb{R}$ with
the differentials of Belmont and Isaksen (`data/ext/motivic-r-adams-2.json`, coweight 7) has the same classes in both stems; the comparison theorem (rule `bgi_iso`) covers both.

**(R)** $h=2+\rho\eta$, $\rho h=0$, $\eta h=0$. With $t=\rho\eta$: $ht=0$, $h^2=2h$, $t^2=-2t$. $h$ and $t$ are detected by $h_0$ and $\rho h_1$, so each raises the filtration.

**(U)** The underlying class of $\rho_{15}$ is detected by $h_0^3h_4$ (Figure 14.6, p. 107), so it generates the image of J.

## 2. The proof

Write $F^p$ for the Adams filtration.

1. *The summand.* By (U) $e(\rho_{15})=ux+vy$ with $u$ odd. Such an element has order 64, and with $t\,e(\rho_{15})$ it generates $J$. So $A=\langle\rho_{15},t\rho_{15}\rangle$ maps onto $J$, and $|A|\ge2^9$.
   Conversely $h^k\rho_{15}\in F^{4+k}$, and $t^k\rho_{15}\in F^{5+k}$, because $\rho h_1\cdot h_0^3h_4=0$. As $F^{10}=0$, $32h\rho_{15}=h^6\rho_{15}=0$ and $16t\rho_{15}=0$; and $16h\rho_{15}$ and
   $8t\rho_{15}$ both lie in $F^9$, of order 2. So $\langle h\rho_{15},t\rho_{15}\rangle$ has at most $2^8$ elements, and as $2=h-t$, $|A|\le2^9$. Hence $e:A\cong J$ and $\pi=A\oplus K$, $K=\ker e$, $|K|=2^{14-9}=2^5$.
2. *$F^8\subset A$.* $8h\rho_{15}=h^4\rho_{15}$ and $4t\rho_{15}=t^3\rho_{15}$ lie in $F^8$. In $J$ they generate a group of order 8, and $|F^8|=8$.
3. *The class of order 8.* Let $\eta_4\in\pi_{16,9}$ be detected by $h_1h_4$. As $h\rho=0$, $2^n\rho\eta_4=\pm\rho^{n+1}\eta^n\eta_4$. So $4\rho\eta_4$ is detected by $\rho^3h_1^3h_4$; the elements of $A$ of filtration
   exactly 4 are detected by $h_0^3h_4$, so $4\rho\eta_4\notin A$. And $8\rho\eta_4=\pm\rho^3\cdot(\rho\eta^3\eta_4)$ with $\rho\eta^3\eta_4\in F^5\pi_{18,11}=F^8\pi_{18,11}$, so $8\rho\eta_4\in F^8\subset A$.
   Take $a\in A$ with $e(a)=e(\rho\eta_4)$ and $z=\rho\eta_4-a\in K$. Then $4z\ne0$, and $8z\in A\cap K=0$: **$z$ has order exactly 8.**
4. *The classes of order 2.* Let $w=\eta_{top}\kappa$, with $\eta_{top}$ the classical $\eta$ with trivial action. Then $2w=0$. $w$ is detected by $\tau h_1\cdot d_0$: $\eta_{top}$ is detected by $\tau h_1$, perhaps plus $\rho^2h_2$, and $\kappa\in\pi_{14,8}$ by $d_0$
   (Belmont–Isaksen, Table 9); and
   $\rho^2h_2d_0=0$ on $E_\infty$. $tw$ is detected by $b=\rho h_1\cdot\tau h_1d_0\neq0$. No element $c$ of $A$ is detected by $b$: $h_0b$ and $\rho h_1b$ vanish on the page (filtration 7), so $hc$ and $tc$ would lie in $F^8$; but
   $A\cap F^6=\langle2h\rho_{15},t\rho_{15}\rangle$ (order $2^7$, which is $2^9$ less the classes $h_0^3h_4$, $h_0^4h_4$), and there $hc,tc\in F^8$ only if $c\in\langle4h\rho_{15},2t\rho_{15}\rangle\subset F^7$.
   These elements generate, filtration by filtration: $A\cap F^7$ contains $\langle4h\rho_{15},2t\rho_{15}\rangle$, of order $2^5=|F^7|$, so $F^7\subset A$. In filtration 6, $A$ gives two dimensions
   without $b$, and with $b$ all three. In filtration 5, $h_0^4h_4$ comes from $A$ and $\tau h_1\cdot d_0$ from $w$. In the filtrations 2, 3 and 4 the other classes detect $\rho\eta_4$, $2\rho\eta_4$ and $4\rho\eta_4$.
   So $A$, $\rho\eta_4$, $w$, $tw$ generate $\pi$. With $a'\in A$, $e(a')=e(w)$, one has $2a'=0$; so $w'=w-a'$ and $tw'$ in $K$ have order at most 2, and $K$ is generated by $z$, $w'$, $tw'$. As $|K|=32$,
   $K\cong\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. ∎

The arithmetic in $J$ (all orders of $ux+vy$, the subgroups of steps 2 and 4) was also run through by a small program.

## 3. Attempts to refute the order 8

- **The sequence of $\rho$.** The restriction to $\pi_{15}^s$ (2-primary $\mathbb{Z}/32\oplus\mathbb{Z}/2$) has at most $2^6$ values, so $\rho\,\pi_{16,9}$ has at least $2^{14-6}=2^8$ elements. The atlas has $\pi_{16,9}=\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$
  (`gi_c2_stable_stems`), of order $2^8$. So $\rho$ is injective on it. Multiples of $\rho$ are killed by $h$, and the elements of $J$ killed by $h$ are $\langle y\rangle\cong\mathbb{Z}/16$. As $e(\rho\cdot\eta\rho_{15})$ is an odd
  multiple of $y$, $e$ maps $\rho\,\pi_{16,9}$ onto $\langle y\rangle$, which splits off because the group has exponent 16. The kernel of $e$ on $\rho\,\pi_{16,9}$ is therefore
  $\mathbb{Z}/8\oplus\mathbb{Z}/2$, and it contains $z$, which is a multiple of $\rho$ (last point below). So $8z=0$ again, without step 3. It uses the group of a neighbouring cell, read from the same charts.
- **Fixed points.** Take for $\eta_4$ a class $\beta\in\pi_{16,9}$ with $\Phi(\beta)=2\sigma$ (Belmont–Isaksen, Table 1: $R(2\sigma)=\eta_4$). Its underlying class is detected by $h_1h_4$, so $\beta$ has filtration at most 2,
  and $h_1h_4$ is the only class there. $\Phi(\rho\beta)=2\sigma$ has order 8, so $\rho\beta$ has order at least 8, without the chart. For $z$ one needs also $\Phi(a)\in\langle4\sigma\rangle$ (§4).
- **Over $\mathbb{R}$.** The rules of `scripts/tables/ext_motivic_r_groups.py`, which do not use $e$ in this cell and do not know the value, leave exactly this group for coweight 7, stem 15. They take Belmont–Isaksen's Tables 14 to 16 as complete.
- **The word "corrected".** $h\rho\eta_4=0$, so $e(\rho\eta_4)\in\langle y\rangle$ and $a=n\,t\rho_{15}$ for some $n$. So $z=\rho\eta_4'$ with $\eta_4'=\eta_4-n\eta\rho_{15}$, another class detected by $h_1h_4$; Belmont–Isaksen's
  Table 1 gives just $\eta\rho_{15}$ as the indeterminacy of $R(2\sigma)$. For the other choices of $\eta_4$ the order of $\rho\eta_4$ may be 16.

## 4. Mahowald 1967, Table 4.1, $k=15$, $n\equiv8$ mod 16

The table prints $\mathbb{Z}/32\oplus\mathbb{Z}/16\oplus(\mathbb{Z}/2)^2$ for $\pi_{n+15}(P_n)$, which is $\pi_7(P_{-8})$ by James periodicity. This is $\ker\Phi\subset\pi$: in the exact sequence
$\pi_8^s\to\pi_7(P_{-8})\to\pi\to\pi_7^s$ the first map is 0, because every element of $\pi_8^s$ is $\Phi$ of its norm in $\pi_{16,8}$.

An element of order 64 in $\ker\Phi$ needs less than §2, and no order from the charts:

- $\Phi(\rho_{15})$ is an even multiple of $\sigma$. For $R(\sigma)=\sigma^2$ lies in the stem 14, so $\sigma$ lifts to the weight 7 and not to 8.
- $2\sigma=\Phi(\rho\eta_4)$, because $R(2\sigma)=\eta_4$, for the choice of $\eta_4$ in §3. So $x'=\rho_{15}-m\rho\eta_4\in\ker\Phi$ for some $m$.
- The underlying class of $\rho\eta_4$ is 0. So $x'$ has the same underlying class as $\rho_{15}$, $e(x')$ has the form $ux+vy$ with $u$ odd, and $64\mid\operatorname{ord}(x')$ by (B).

The exponent of the printed group is 32. With §2: $\Phi(a)$ is a multiple of $4\sigma$, so $\Phi(z)$ generates the image $\langle2\sigma\rangle\cong\mathbb{Z}/8$, hence $\pi=\langle z\rangle\oplus\ker\Phi$ and
$\ker\Phi\cong\mathbb{Z}/64\oplus\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$, of the order $2^{11}$ of the printed group.

## 5. What it rests on

Balderrama's Table 1 (a preprint; compared with our own computation in $RO(C_2)$, §1); that Figure 14.5 is right; and, for §4, that there is a class in $\pi$ whose underlying class generates the image of J.
Two instances of Claude have read the argument, the second on 2026-12-26 with the task to refute it; it found no wrong step and asked for four sentences, which are in the text now. No person has read it.
