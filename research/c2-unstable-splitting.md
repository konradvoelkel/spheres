# Unstable $C_2$-equivariant groups from classical ones

**Ours, unrefereed.** Splittings of $\pi^{C_2}_{a,b}(S^{p,q})$ into classical homotopy groups and maps out of suspended projective planes, for few sign coordinates in the source ($b\le q$, $b\le4$) or none in the target ($q=0$); from §9 on for $b>q\ge1$ in low stems; from §16 on for the targets up to $S^4$ through the group $S^3$.
Items: `c2_fixed_points_split_below_target`, `c2_circle_target_vanishing`, `c2_degree_fixed_circle`, `c2_unstable_split_groups`, `c2_unstable_projective_groups`. Program: `scripts/tables/c2_unstable.py`, tests: `tests/test_c2_unstable.py`.
For §§9 to 15: `c2_unstable_above_groups`, `scripts/tables/c2_unstable_above.py`, `tests/test_c2_unstable_above.py`.
For §§16 to 20: `c2_unstable_three_sphere_groups`, `scripts/tables/c2_unstable_groups.py`, `tests/test_c2_unstable_groups.py`.
The stable splitting is Bredon's and Araki–Iriye's; the unstable one, for $b\le q$, is a case of Hauschild 1977 (*Zerspaltung äquivarianter Homotopiemengen*, Satz 3.4 with Bemerkung 3.5 b), p. 282; $V=W=b\sigma$, $M=S^{a-b}$). The remark, which we need because our $Y$ has no separate base point, is stated there without proof; so the argument of §2 stays. The theorem needs $|V^H|=|W^H|$ for all $H$, so it says nothing for $b>q$.

## 1. Notation and cited facts

$G=C_2$ with generator $g$. $S^{p,q}=S^{(p-q)+q\sigma}$, $X=S^{p,q}$, $X^G=S^{p-q}$, $n=a-b\ge1$, $k=a-p$. $S(b\sigma)$ is the unit sphere, $S(b\sigma)/G=\mathbb{RP}^{b-1}$.
$M(p,k)=[\Sigma^{p+k-2}\mathbb{RP}^2,S^p]$, the maps out of $S^{p+k-1}\cup_2e^{p+k}$.

- **(B)** Bredon 1968, pp. 286–287: for a $G$-space $X$ the sequence $\pi_{n+1}(X^G)\xrightarrow{\Delta}\pi^*_{a,b}(X)\xrightarrow{i}\pi_{a,b}(X)\xrightarrow{\varphi}\pi_n(X^G)$ is exact, with $\varphi$ the fixed point map and $\pi^*_{a,b}(X)=[S^{a,b}/S^{n},X]^G$. It is a Puppe sequence.
  As $S^{b\sigma}/S^0\simeq\Sigma S(b\sigma)_+$, we have $\pi^*_{a,b}(X)=[\Sigma^{n+1}S(b\sigma)_+,X]^G=:K_b$. The group is abelian for $n\ge2$ (p. 286); $K_b$ is abelian for $n\ge1$.
- **(O)** May 1996, I (2.3): based $G$-maps from $Y$ to a space with trivial action are based maps from $Y/G$.
- **(T)** Toda 1962, Propositions 5.1, 5.3, 5.6, 5.8, 5.9, 5.11, 5.15 (pp. 39–50): the 2-primary groups $\pi_{n+k}(S^n)$, $k\le7$, with generators. (5.3): $\eta_3^3=2\nu'$; (5.5): $\eta_n^3=4\nu_n$ for $n\ge5$; (5.9): $\eta_n\nu_{n+1}=0$ for $n\ge5$, $\nu_n\eta_{n+3}=0$ for $n\ge6$. All at 2.

## 2. The fixed point map splits for $b\le q$

1. Let $b\le q$. Send $f\colon S^n\to S^{p-q}$ to $f\wedge S^{b\sigma}\colon S^{n+b\sigma}\to S^{(p-q)+b\sigma}\subset S^{p,q}$. Its restriction to the fixed points is $f$. The construction respects the sum in a trivial coordinate, so it is a homomorphism $s$ with $\varphi s=\mathrm{id}$.
2. The same in degree $n+1$ shows that $\varphi$ is onto there, so $\Delta=0$ in (B). Hence $0\to K_b\to\pi^{C_2}_{a,b}(S^{p,q})\to\pi_n(S^{p-q})\to0$ is split exact, and for $n\ge2$
   $$\pi^{C_2}_{a,b}(S^{p,q})\cong K_b\oplus\pi_{a-b}(S^{p-q}).$$
3. For $n=1$ and $p-q\ne1$ the right group is $0$ ($\pi_1(S^0)$ is based at one of two points), and the middle one is $K_b$.
4. For $n=1$, $p-q=1$, $a=p$, $b=q\geq1$: the cells of $\Sigma^2S(q\sigma)_+$ have dimension at most $q+1=p$, so $K_q$ is the top cohomology $H^{q-1}(\mathbb{RP}^{q-1};\mathbb{Z}^{w})$, where $g$ acts on $\pi_p(S^p)$ by $(-1)^q$. This is the orientation character of $\mathbb{RP}^{q-1}$, so $K_q=\mathbb{Z}$.
   A generator is the free cell $G_+\wedge S^p$ mapped by the identity on one copy; its degree is $1+(-1)^q(-1)^q=2$. So the degree is an injective homomorphism on $K_q$. Conjugation does not change the degree, so $\pi_1(S^1)$ acts trivially on $K_q$, and $\pi^{C_2}_{q+1,q}(S^{q+1,q})\cong\mathbb{Z}\oplus\mathbb{Z}$, spanned by the
   identity with degrees $(\deg f,\deg f^G)=(1,1)$ and by the generator of $K_q$ with $(2,0)$. This continues tom Dieck's theorem (`c2_equivariant_degree`) to $p-q=1$.

## 3. The free part $K_b$

1. *$b=1$, any $q\ge1$.* $S(\sigma)=G$, so $K_1=\pi_{n+1}(S^p)=\pi_a(S^p)$.
2. *Untwisting.* Let $\lambda\colon S(b\sigma)\to O(q)$ be a map with $\lambda(-v)=-\lambda(v)$. For a $G$-map $\gamma\colon S(b\sigma)\to\mathrm{Map}_*(S^{n+1},S^{(p-q)+q\sigma})$ put $\delta(v)=\lambda(v)^{-1}\gamma(v)$, where $O(q)$ acts on the $q$ sign coordinates. Then
   $\delta(-v)=(-\lambda(v))^{-1}(-\gamma(v))=\delta(v)$. So $\delta$ is a map $\mathbb{RP}^{b-1}\to\mathrm{Map}_*(S^{n+1},S^p)$, and $K_b\cong[\Sigma^{n+1}\mathbb{RP}^{b-1}_+,S^p]$. The group structure comes from $S^{n+1}$ and is kept.
   This is Bredon's argument for his periodicity (1968, pp. 288–289), before stabilization. Such a $\lambda$ exists for $b\le2$, $q$ even (complex multiplication) and for $b\le4$, $4\mid q$ (quaternions).
3. The suspended base point splits off: $K_b\cong\pi_{n+1}(S^p)\oplus[\Sigma^{n+1}\mathbb{RP}^{b-1},S^p]$.
4. *$b=2$, $q$ even:* $\mathbb{RP}^1=S^1$, so $K_2\cong\pi_{a-1}(S^p)\oplus\pi_a(S^p)$.
5. *$b=3$, $4\mid q$:* $K_3\cong\pi_{a-2}(S^p)\oplus M(p,k)$.
6. *$b=4$, $4\mid q$:* $\Sigma^2\mathbb{RP}^3\simeq\Sigma^2\mathbb{RP}^2\vee S^5$, because the attaching map lies in $\pi_4(\Sigma^2\mathbb{RP}^2)=\mathbb{Z}/2$, generated by $\eta$ on the bottom cell and detected by $Sq^2$, and $Sq^2=0$ on $H^1(\mathbb{RP}^3)$. As $n+1\ge2$,
   $K_4\cong\pi_{a-3}(S^p)\oplus\pi_a(S^p)\oplus M(p,k-1)$.

## 4. Target with trivial action

By (O), $\pi^{C_2}_{a,b}(S^{p,0})=[S^{a,b}/G,S^p]$, and $S^{b\sigma}/G$ is the unreduced suspension of $\mathbb{RP}^{b-1}$. So for $b\ge1$, $n\ge1$ the group is $[\Sigma^{n+1}\mathbb{RP}^{b-1},S^p]$: for $b=3$ it is $M(p,k)$, and for $b=4$, by §3.6, $\pi_a(S^p)\oplus M(p,k-1)$.

## 5. The groups $M(p,k)$

1. For $j=p+k\ge3$ the cofibre sequence $S^{j-1}\xrightarrow{2}S^{j-1}\to\Sigma^{j-2}\mathbb{RP}^2\to S^j$ gives $0\to\pi_j(S^p)/2\to M(p,k)\to\pi_{j-1}(S^p)[2]\to0$.
2. For $j\ge4$ twice the identity of $\Sigma^{j-2}\mathbb{RP}^2$ is the pinch map to $S^j$, then $\eta_{j-1}$, then the inclusion of $S^{j-1}$: it is $0$ on $S^{j-1}$, so it factors through the pinch map, and it is given by an element of $\pi_j(\Sigma^{j-2}\mathbb{RP}^2)=\mathbb{Z}/2$, generated by $\eta$ on $S^{j-1}$. The element is not $0$:
   otherwise $\mathbb{RP}^2\wedge\mathbb{RP}^2$ would split stably, but $Sq^2(x\otimes x)=x^2\otimes x^2\ne0$.
3. So if $\tilde x\in M(p,k)$ lifts $x\in\pi_{j-1}(S^p)$ with $2x=0$, then $2\tilde x$ is the image of $x\circ\eta_{j-1}$ in $\pi_j(S^p)/2$. If $x=2y$, this is $0$.
4. With (T), $x\circ\eta$ is not divisible by 2 exactly for: $x=\eta_p$ ($k=2$, all $p\ge3$); $x=\nu'\eta_6$ ($p=3$, $k=5$); $x=\nu_4\eta_7$, $E\nu'\eta_7$ and their sum ($p=4$, $k=5$); $x=\nu_5\eta_8$ ($p=5$, $k=5$). The other $x$ of order 2 with $k\le7$ that are not multiples of 2:
   $\eta_p^2$, where $\eta_p^3=2\nu'$, $2E\nu'$ or $4\nu_p$; $\nu'\eta_6^2$, where $\pi_9(S^3)=\mathbb{Z}/3$; $\nu_4\eta_7^2$ and $E\nu'\eta_7^2$, where $\eta_7^3=4\nu_7$; $\nu_5\eta_8^2$, where $\eta_8^3=4\nu_8$; $\nu_p^2$ for $p\ge5$, where $\nu_{p+3}\eta_{p+6}=0$.
5. This gives, for $k=0,\dots,7$ ($2$ is $\mathbb{Z}/2$, $4$ is $\mathbb{Z}/4$):

| $p$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 3 | 2 | 2 | 4 | 2² | 2² | 4 | 2 | 0 |
| 4 | 2 | 2 | 4 | 2³ | 2³ | 4² | 2³ | 2 |
| 5 | 2 | 2 | 4 | 2² | 2² | 4 | 2² | 2² |
| 6 | 2 | 2 | 4 | 2² | 2 | 2 | 2 | 2² |
| 7 | 2 | 2 | 4 | 2² | 2 | 0 | 2 | 2² |
| 8 | 2 | 2 | 4 | 2² | 2 | 0 | 2 | 2³ |

6. $M(2,k)\cong M(3,k-1)$ for $k\ge1$, by composition with $\eta_2$: the fibre sequence $S^1\to S^3\to S^2\to\mathbb{CP}^\infty$ applies, and $H^1$ and $H^2$ of $\Sigma^k\mathbb{RP}^2$ with coefficients $\mathbb{Z}$ are $0$ for $k\ge1$.

7. *A check without composites.* Toda's (5.6), $\pi_i(S^4)\cong\pi_i(S^7)\oplus\pi_{i-1}(S^3)$, comes from $\Omega S^4\simeq\Omega S^7\times S^3$, so $M(4,k)\cong M(7,k-3)\oplus M(3,k)$; in the same way $M(8,k)\cong M(15,k-7)\oplus M(7,k)$. The table satisfies both.

## 6. Three sign coordinates in the target

1. Let $a\le2p-2$, that is $k\le p-2$. The source of $K_b$ is a free $G$-complex of dimension $a$, and the underlying space of the target is $(p-1)$-connected. So $K_b$ is the stable group $\{\Sigma^{n+1}S(b\sigma)_+,S^{(p-q)+q\sigma}\}^G=\{\Sigma^{n+1}(\mathbb{RP}^{b-1})^{-qL},S^{p-q}\}$, with $L$ the tautological bundle.
2. $4L$ is stably trivial over $\mathbb{RP}^2$. So for $q\equiv3$ mod 4 we may replace $-qL$ by $L-(q+1)$, and the Thom space of $L$ over $\mathbb{RP}^{b-1}$ is $\mathbb{RP}^b$. Hence $K_b=\{\Sigma^{n-q}\mathbb{RP}^b,S^{p-q}\}$.
3. *$b=2$:* $K_2=M(p,k)$. *$b=3$:* by §3.6, $K_3=\pi_a(S^p)\oplus M(p,k-1)$.
4. *$p=q=3$, $b=2$, all $k$:* $S^{3\sigma}$ is the group $S^3$ with the involution $x\mapsto x^{-1}$. An element of $K_2$ is a path in $\mathrm{Map}_*(S^{n+1},S^3)$ from a point $m$ to $m^{-1}$. The maps $m\mapsto m^{-1}$ and $m\mapsto m\circ(\text{reflection of }S^{n+1})$ are homotopic, as both are the inverse of the same
   homotopy-associative multiplication. So $K_2\cong M(3,k)$ as sets.
   It is an isomorphism of groups: the reflection uses one coordinate of $S^{n+1}$, and the homotopy already exists between the two inversions of $\Omega S^3$ in that coordinate (the pointwise and the loop product agree up to homotopy there). Apply $\Omega^n$, $n\ge1$, to it: every stage is a map of $n$-fold loop spaces, and the sum in $K_2$ can be taken in one of these $n$ coordinates.

## 7. The Hopf fibration

1. $S^3\subset\mathbb{C}^2$ with complex conjugation is $S^{3,2}$, $\mathbb{CP}^1$ is $S^{2,1}$, and the Hopf map $S^{3,2}\to S^{2,1}$ is a $G$-fibration with fibre $S^\sigma$ (on the fixed points it is the double cover $S^1\to S^1$).
2. Let $X=S^\sigma$ or $S^1$, and $n\ge1$, $b\ge1$. Then $\pi^{C_2}_{a,b}(X)=0$: for $S^\sigma$ the group $\pi_n(S^0)$ is $0$, and $K_b$ is built from $\pi_j(S^1)$ with $j\ge n+1\ge2$. For $S^1$ use §4: the orbit space is contractible for $b=1$ and simply connected for $b\ge2$, so its maps to $S^1$ are null-homotopic.
3. So $\pi^{C_2}_{a,b}(S^{3,2})\cong\pi^{C_2}_{a,b}(S^{2,1})$ for $a-b\ge2$. For $b=2$ the left group is $\pi_{a-1}(S^3)\oplus\pi_a(S^3)$ by §§2 and 3.

## 8. How it was tested

In the display window of the atlas the formulas apply to 411 cells. 113 of them had a value before: Araki and Iriye's stable groups through the suspension theorem, the equivariant degree, and the cells that the fixed points determine. All 113 agree. The other 298 are new.
The test also compares the ranks with the rational cohomology of $\mathbb{RP}^{b-1}$, and the orders with the exact sequence $\pi_a(X)\to\pi^{C_2}_{a,b}(X)\to\pi^{C_2}_{a-1,b-1}(X)$ (Bredon's $\alpha$, $\beta$).

A second reader derived the formulas again and wrote a separate program from Toda's generators: it gives the same 284 cells of the two tables. For $b\le q$, $n\le p-2$ and $k\le p-2$ the stable group $\pi^{C_2}_{a-p,b-q}$ is $\pi^s_{n-(p-q)}\oplus K_b$;
this agrees with the stable table of the atlas in 141 cells, 24 of them new. None of these 24 has a $\mathbb{Z}/4$: those rest on §5. For $S^{4,2}$ and $b\le2$ the groups also fit the $C_2$-Hopf fibration $S^{3,2}\to S^{7,4}\to S^{4,2}$.

## 9. More sign coordinates in the source: the range

Let $b=q+d$, $d\ge1$, $r=p-q$, $n=a-b\ge1$, $m=n-r$, so $k=a-p=m+d$. $P_i^j$ is the stunted projective spectrum with cells $i,\dots,j$, the Thom spectrum of $iL$ over $\mathbb{RP}^{j-i}$; $H^*(P_i^j;\mathbb{F}_2)$ has a basis $x^i,\dots,x^j$ with $Sq^sx^t=\binom tsx^{t+s}$. $\Sigma^{-1}M=S^{-1}\cup_2e^0$.

1. *The underlying range.* Suppose $\pi_j(S^p)\to\pi^s_{j-p}$ is bijective for all $j\le a$. This holds for $k\le p-2$, and also for $p=3$, $k=2$ ($\eta_3^2\mapsto\eta^2$) and $p=7$, $k=6$ ($\nu_7^2\mapsto\nu^2$, Toda, Proposition 5.11).
   Let $Q'X=\mathrm{colim}_j\,\Omega^j\Sigma^jX$, with trivial suspension coordinates only. Then $(Q'X)^G=Q(S^r)$. By the five lemma, one free cell at a time, $K_b(X)\to K_b(Q'X)$ is bijective, and also with $n-1$ for $n$: the induction needs the groups $\pi_j$ only for $j\le a$.
2. *The square.* Put $G=\pi^{C_2}_{a,b}(Q'X)$. The map from the sequence (B) of $X$ to that of $Q'X$ is bijective on the terms $K$. A diagram chase gives an exact sequence
   $$0\to E\to\pi^{C_2}_{a,b}(S^{p,q})\to\pi_n(S^r)\times_{\pi^s_m}G\to0,\qquad E=\pi^s_{m+1}\big/\big(\varphi(G')+\mathrm{im}\,\pi_{n+1}(S^r)\big),$$
   with $\varphi\colon G\to\pi^s_m$ the fixed point map and $G'$ the group $G$ for $m+1$. For $r=0$, and for $r=1$, $n\ge2$, read $\pi_n(S^r)=0$.
   The maps $\pi_{r+m}(S^r)\to\pi^s_m$ outside $m\le r-2$ are, by Toda's Chapter V: $\eta_2\mapsto\eta$, $\eta_2^2\mapsto\eta^2$, $\eta_2^3\mapsto12\nu$, $\eta_2\nu'\mapsto0$; $\eta_3^2\mapsto\eta^2$, $\nu'\mapsto2\nu$, $\nu'\eta_6\mapsto0$; $\nu_4\mapsto\nu$, $E\nu'\mapsto2\nu$, and $0$ in the stems 4 and 5.
3. *The spectrum.* The dual of $S(b\sigma)_+$ is $\Sigma^{1-b\sigma}S(b\sigma)_+$, and maps into a free $G$-spectrum are taken on orbits. So $K_b(Q'X)=\pi_m(P_{-d}^{q-1})$, and the map $S(b\sigma)_+\to S^0$ gives $c\colon S^{-1}\to P_{-d}^{-1}\to P_{-d}^{q-1}$.
   For $d=1$ it is the inclusion of the cell $-1$; by naturality in $d$, $c$ splits off the cell $-1$ of $P_{-d}^{-1}$. Hence $G=\pi_m(C_d^q)$ for the cofibre $C_d^q$ of $c$, with cells $-d,\dots,-2,0,1,\dots,q-1$, and
   $H^*(C_d^q)\subset H^*(P_{-d}^{q-1})$ is spanned by the $x^i$, $i\ne-1$. The groups $G$ depend only on $d,q,m$. The map $C_d^q\to C_{d-1}^q$ that collapses the cell $-d$ commutes with $\varphi$, as it is Bredon's $\beta$ (restriction to one sign coordinate less).
4. *Case $n=1$.* Then $r\le1$ or $m<0$. For $r=0$ the group is $K$. For $r=1$ it acts on $K(X)=K(Q'X)$ by conjugation through its image in $G$, and that action is trivial, as $Q'X$ is an infinite loop space. So $K$ is central; the quotient is cyclic, so the group is abelian.
5. *One cell with $b=q$.* By 1, §6 also holds for $p=q=3$, $k\le2$: $\pi^{C_2}_{5,3}(S^{3,3})=\pi_2(P_0^2)=\pi^s_2\oplus\pi_1(M)=(\mathbb{Z}/2)^2$.

## 10. One sign coordinate more, $d=1$

1. $C_1^q=\mathbb{RP}^{q-1}_+$. Stably $\mathbb{RP}^1=S^1$, $\mathbb{RP}^2=\Sigma M$, $\mathbb{RP}^3=\Sigma M\vee S^3$. So $\pi_{a,q+1}$ is governed by $G=\pi^s_m\oplus\pi^s_m(\mathbb{RP}^{q-1})$.
2. $\pi_j(M)$ for $j=0,\dots,6$: $2,2,4,2^2,2,0,2$ (§5, $p=8$). The generator $\tilde\eta\in\pi_2(M)$ lifts $\eta$; $\pi_3(M)$ is spanned by $i\nu$ and $\tilde\eta\eta$; $\tilde\eta\eta^2$ lifts $\eta^3=12\nu$, so it generates $\pi_4(M)$.
3. $\varphi$ is the attaching map of $P_{-1}^{q-1}$ from $\mathbb{RP}^{q-1}_+$ to the cell $-1$: it is 2 on the cell 0, $\eta$ on the cell 1 ($Sq^2x^{-1}=x^1$), and on $\pi_3(\Sigma M)=\mathbb{Z}/4$ it sends the generator into $\langle\eta,2,\eta\rangle=\{6\nu,-6\nu\}$.
4. On the cell 3 it is an odd multiple of $\nu$ at 2 ($Sq^4x^{-1}=x^3$). Only its parity matters: at 3, multiplication by 2 is bijective.

## 11. Two to four sign coordinates more

Below $\eta$, $\nu$ stand on the cell that is named.
1. $C_2^1=\Sigma^{-2}C\eta$, as $Sq^2x^{-2}=x^0$. $\pi_j(C\eta)$, $j=2,\dots,6$: $\mathbb{Z}$, $\mathbb{Z}/12$, $0$, $\mathbb{Z}/24$, $\mathbb{Z}/2$ (from $\eta^3=12\nu$, $\eta\nu=0$, $\pi^s_4=\pi^s_5=0$).
2. $C_2^2=C_2^1\vee S^1$: the attaching map lies in $\pi_0(C_2^1)=\mathbb{Z}$, which homology detects, and there it is 0.
3. $C_2^3$: the 2-cell is attached by $(u,2)\in\mathbb{Z}/12\oplus\mathbb{Z}$, $u$ odd because $Sq^4x^{-2}=x^2$. So $\pi_1=\mathbb{Z}/24$, and $\pi_2=\mathbb{Z}/2$, $\eta$ on the cell 1.
   $\pi_3$ is an extension of $\mathbb{Z}/2$ (a lift $\zeta$ of $\eta$ on the 2-cell) by $\mathbb{Z}/24\oplus\mathbb{Z}/2$, the second summand being $\eta^2$ on the cell 1. $2\zeta\in\langle(u,2),\eta,2\rangle$ has the components $\langle\nu,\eta,2\rangle\subset\pi^s_5=0$ and $\eta^2$, up to twice the first group; so $\zeta$ can be chosen of order 4, and $\pi_3=\mathbb{Z}/24\oplus\mathbb{Z}/4$.
   $\pi_4$: $(\mathbb{Z}/2\oplus\mathbb{Z}/24)/(1,2)=\mathbb{Z}/4$, as $\nu\cdot\nu$ generates $\pi_6(C\eta)$, and $\zeta\eta$ of order 2: $\mathbb{Z}/4\oplus\mathbb{Z}/2$.
4. $C_2^4=C_2^3\vee S^3$: the attaching map lies in $\pi_2(C_2^3)=\mathbb{Z}/2$, detected by $Sq^2x^1$, which is $0$.
5. $C_3^1$: cells $-3,-2$ form $\Sigma^{-3}M$, and $Sq^2x^{-2}=x^0$, so the 0-cell is attached by $\pm\tilde\eta$, of order 4. $\pi_0=\mathbb{Z}\oplus\mathbb{Z}/2$ (four times the 0-cell; $i\nu$), $\pi_1=\pi_2=0$.
   $\pi_3$ is an extension of $\mathbb{Z}/24$ by $\pi_6(M)=\mathbb{Z}/2=\{i\nu^2\}$. It splits: a lift $x$ of $\nu$ has Adams filtration at least 1, so $8x$ has at least 4, but $i\nu^2$ has exactly 2, as $h_2^2$ on the bottom cell is not zero in Ext and nothing can hit it.
6. $C_3^2$: the 1-cell is attached by the element of order 2 of $\pi_0(C_3^1)$, as homology sees 0 and $Sq^4x^{-3}=x^1$. So $\pi_0=\mathbb{Z}$; $\pi_1=\mathbb{Z}$, generated by $g$ of degree 2 on the 1-cell; $\pi_2=\mathbb{Z}/2$, a lift $\hat\eta$ of $\eta$; $\pi_3=\mathbb{Z}/24\oplus\mathbb{Z}/2$, as $i\nu^2$ dies and $\hat\eta\eta$ has order 2.
7. $C_3^3$: the 2-cell has degree 2 on the 1-cell, so it is attached by $\pm g$. $g\eta=0$, since $\pi_2(C_3^2)$ is detected on the 1-cell. So $\pi_0=\mathbb{Z}$, $\pi_1=0$, $\pi_2=\mathbb{Z}/2$. $\pi_3$ has order 96 and maps isomorphically to $\pi_3(C_2^3)$: the lifts of $\nu$, $\eta^2$ and $\eta$ correspond. $C_3^4=C_3^3\vee S^3$ as in 4.
8. $C_4^1$: $P_{-4}^{-2}=S^{-4}\vee\Sigma^{-3}M$, as $4L$ is trivial over $\mathbb{RP}^2$. The 0-cell is attached by $(\text{odd}\cdot\nu,\tilde\eta)$ at 2 ($Sq^4x^{-4}=x^0$, $Sq^2x^{-2}=x^0$). As in 5, $\pi_0=\mathbb{Z}\oplus\mathbb{Z}/2$, $\pi_1=0$, and $\pi_2=0$, since $\nu\cdot\nu$ generates $\pi^s_6$. The 1-, 2- and 3-cells are attached as in 6 and 7:
   $\pi_0,\pi_1,\pi_2$ are $\mathbb{Z},\mathbb{Z},\mathbb{Z}/2$ for $q=2$ and $\mathbb{Z},0,\mathbb{Z}/2$ for $q=3,4$.
9. *Result.* $\pi_m(C_d^q)$ ($2$ is $\mathbb{Z}/2$, and so on):

| $d$ | $q$ | $m=0$ | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|---|
| 1 | 1 | $\mathbb{Z}$ | 2 | 2 | 24 | 0 |
| 1 | 2 | $\mathbb{Z}$ | $2+\mathbb{Z}$ | 2² | 24+2 | 24 |
| 1 | 3 | $\mathbb{Z}$ | 2² | 2² | 24+4 | 2² |
| 1 | 4 | $\mathbb{Z}$ | 2² | 2² | $\mathbb{Z}$+24+4 | 2³ |
| 2 | 1 | $\mathbb{Z}$ | 12 | 0 | 24 | 2 |
| 2 | 2 | $\mathbb{Z}$ | $\mathbb{Z}$+12 | 2 | 24+2 | 24+2 |
| 2 | 3 | $\mathbb{Z}$ | 24 | 2 | 24+4 | 4+2 |
| 2 | 4 | $\mathbb{Z}$ | 24 | 2 | $\mathbb{Z}$+24+4 | 4+2² |
| 3 | 1 | $\mathbb{Z}$+2 | 0 | 0 | 24+2 | |
| 3 | 2 | $\mathbb{Z}$ | $\mathbb{Z}$ | 2 | 24+2 | |
| 3 | 3 | $\mathbb{Z}$ | 0 | 2 | 24+4 | |
| 3 | 4 | $\mathbb{Z}$ | 0 | 2 | $\mathbb{Z}$+24+4 | |
| 4 | 1 | $\mathbb{Z}$+2 | 0 | 0 | | |
| 4 | 2 | $\mathbb{Z}$ | $\mathbb{Z}$ | 2 | | |
| 4 | 3, 4 | $\mathbb{Z}$ | 0 | 2 | | |

10. *$\varphi$ for $d\ge2$* follows from §10.3 and the collapse maps. For $m=0$ it is $2^d$. For $m=1$ it is onto for $d=2$, $q\ge2$, and 0 for $d\ge3$. For $m=2$ it is onto for $q\ge2$. For $m=3$ the image is $2\pi^s_3$ for $q=2,3$.
    For $m=3$, $q=4$ it is onto for all $d\le4$: the Hopf map $S^{15,8}\to S^{8,4}$ of the octonions has the fixed points $\nu_4\colon S^7\to S^4$.

## 12. The groups in the range

1. For $q=1$, and whenever $m\le r-2$: $\pi_n(S^r)\cong\pi^s_m$ and $\pi_{n+1}(S^r)\to\pi^s_{m+1}$ is onto, so the group is $\pi_m(C_d^q)$. For $S^{p,1}$ with $k\le p-2$ this always applies, except $p=3$, $m=1$. In particular $\pi^{C_2}_{a,2}(S^{p,1})\cong\pi^s_{a-p-1}$ for $p<a\le2p-2$, $p\ge4$.
2. The other cells are the kernel of a map of sums of cyclic groups to $\pi^s_m$, which the program computes, and $E$.
3. $E\ne0$ in five cells of the window, each time $\mathbb{Z}/2$. The extension splits:
   - $(p,q;a,b)=(5,4;8,7)$: the quotient is $\mathbb{Z}$.
   - $(5,2;8,3)$, $(5,3;8,4)$, $(6,3;9,4)$, $(6,3;10,5)$, all with $m=2$: the quotient is generated by elements $u\circ\eta$ with $u\in\pi^{C_2}_{a-1,b}(S^{p,q})$ ($m=1$, $E=0$). Here $\eta$ is a suspension in the trivial coordinates and has order 2, so $u\circ\eta$ has order at most 2.
4. *$m=-1$.* Then $\pi_n(S^r)=0$, and the group is $\pi_{-1}(C_d^q)$, the cokernel of $\pi_r(S^r)=\mathbb{Z}$ in $\pi_{-1}(P_{-d}^{q-1})$. New in the window is only $\pi^{C_2}_{5,4}(S^{3,1})=\pi_2(M)/\tilde\eta=0$ (§11.5).

## 13. One sign coordinate, outside the range

1. *The sequence.* The cofibre sequence $G_+\wedge S^{a-1}\to S^{n+(b-1)\sigma}\to S^{n+b\sigma}$ gives
   $$\pi^{C_2}_{a,b-1}(X)\xrightarrow{\ \mathrm{res}\ }\pi_a(X)\xrightarrow{\ \mathrm{tr}\ }\pi^{C_2}_{a,b}(X)\to\pi^{C_2}_{a-1,b-1}(X)\xrightarrow{\ \mathrm{res}\ }\pi_{a-1}(X),$$
   with $\mathrm{res}$ the underlying class (for $a-b\geq1$). Also $\mathrm{res}\,\mathrm{tr}(x)=x+(-1)^b\rho\circ x$, where $\rho$ is the action on $S^p$, of degree $(-1)^q$.
2. *$q=1$, $b=2$.* By §2, $\pi^{C_2}_{n+\sigma}(S^{p,1})=\pi_{n+1}(S^p)\oplus\pi_n(S^{p-1})$, and $\mathrm{res}(x,f)=\theta(x)+Ef$ with $\theta(x)=x-(-\iota_p)\circ x=2x-[\iota_p,\iota_p]\circ H(x)$ in our range. By Toda (5.8), $\theta(\nu_4)=\pm E\nu'$.
3. *$q=2$, $b=3$.* By §3.4, $\pi^{C_2}_{n+2\sigma}(S^{p,2})=\pi_n(S^{p-2})\oplus\pi_{n+1}(S^p)\oplus\pi_{n+2}(S^p)$, and $\mathrm{res}(f,x,y)=E^2f+\eta_p\circ Ex+2y$ if $H(x)=0$ or $p=3$: $\delta$ runs twice through its loop, and $\lambda$ turns two coordinates once.
4. *A subgroup, $q$ even, $b=3$.* $S(3\sigma)/S(\sigma)=S^\sigma\wedge S(2\sigma)_+$. The untwisting of §3.2 over $S(2\sigma)$ gives $[\Sigma^{n+1}S(3\sigma)/S(\sigma),S^{p,q}]^G=[\Sigma^{n+1}\mathbb{RP}^2,S^p]=M(p,k)$, as $\mathbb{RP}^2$ is the Thom space of $L$ over $\mathbb{RP}^1$.
   So a class of $K_3$ whose component $x$ is $0$ comes from $M(p,k)$.
5. *$q$ odd, $b=2$.* The untwisting by two coordinates gives $K_2(S^{p,1})\cong K_2(S^{p,3})$. So for $p=3$ it is $M(3,k)$ (§6.4).
6. The cells. "Order" is the product of the cokernel of one $\mathrm{res}$ and the kernel of the next.

| $(p,q)$, $n$, $b$ | cokernel | kernel | group | why |
|---|---|---|---|---|
| $(3,1)$, 4, 2 | $\pi_6(S^3)/(2,\eta_3^3)=2$ | $x=\eta_3^2$: 2 | 2² | $x$ lifts to $v\circ\eta$, $2v=0$, $v$ from $n=3$ |
| $(3,1)$, 5, 2 | $\pi_7(S^3)=2$, as $\eta_3\circ E\nu'=0$ | $(3\nu',\eta_2^3)$: 4 | 4+2 | twice a lift lies in $K_2=M(3,4)=2^2$ |
| $(4,1)$, 5, 2 | $\pi_7(S^4)/E\nu'=\mathbb{Z}$ | $x=\eta_4^2$: 2 | $\mathbb{Z}$+2 | $v\circ\eta$ |
| $(4,1)$, 7, 2 | $\pi_9(S^4)/E\nu'\eta_7^2=2$ | $(\nu_4\eta_7,\nu'\eta_6)$, $(E\nu'\eta_7,0)$: 2² | 2³ | both are $w\circ\eta$ with $w$ from $n=6$ |
| $(5,1)$, 7, 2 | $0$, as $\nu_5\eta_8=E(\nu_4\eta_7)$ | $\{2x+a+2b=0\}\subset\mathbb{Z}/24\oplus\mathbb{Z}\oplus\mathbb{Z}/12$ | $\mathbb{Z}$+24 | |
| $(5,1)$, 8, 2 | $0$ | $x=\nu_5\eta_8$, $f=E\nu'\eta_7$: 2² | 2² | |
| $(6,1)$, 9, 2 | $\pi_{11}(S^6)=\mathbb{Z}$, as $\theta[\iota_6,\iota_6]=0$ | $f=\nu_5\eta_8$: 2 | $\mathbb{Z}$ | see 7 |
| $(3,2)$, 3, 3 | $\pi_6(S^3)/(2,\eta_3^3)=2$ | $y=\eta_3^2$: 2 | 2² | $v\circ\eta$, see 8 |
| $(3,2)$, 4, 3 | $\pi_7(S^3)=2$ | $(\eta_3^2,3\nu')$: 4 | 4+2 | twice a lift comes from $M(3,4)=2^2$, by 4 |
| $(5,2)$, 6, 3 | $\pi_9(S^5)=2$, as $\eta_5\nu_6=0$, $E^2(\nu'\eta_6)=0$ | $\{y+6x+f\equiv0\ (12)\}$: 24+2 | 24+2² | 12 times a lift of $(f,y)=(-\nu',\nu_5)$ comes from $M(5,4)=2^2$; $x=\eta_5^2$ by $v\circ\eta$ |
| $(3,2)$, 2, 4 | $\pi_6(S^3)/6\nu'=\mathbb{Z}/6$ | $\mathbb{Z}$ | $\mathbb{Z}$+6 | see 8 |

7. *$S^{6,1}$, $n=9$, $b=2$.* The group is an extension of $\mathbb{Z}/2$ by $\mathbb{Z}=\{\mathrm{tr}[\iota_6,\iota_6]\}$. The equivariant Whitehead product $[\iota_{6,1},\iota_{6,1}]\colon S^{9+2\sigma}\to S^{5+\sigma}$ has the fixed points $[\iota_5,\iota_5]=\nu_5\eta_8$ and the underlying class $[\iota_6,\iota_6]$, but
   $\mathrm{res}\,\mathrm{tr}[\iota_6,\iota_6]=2[\iota_6,\iota_6]$ by 1. If the extension were split, all underlying classes would be even multiples. So the group is $\mathbb{Z}$, generated by the Whitehead product.
8. *$S^{3,2}$, $n=2$, $b=4$.* $\pi^{C_2}_{3+3\sigma}$ is generated by $\mathrm{tr}(\pi_6(S^3))$, on which $\mathrm{res}=0$ by 1, and $v\circ\eta$, $v$ the torsion element of $\pi^{C_2}_{2+3\sigma}=\mathbb{Z}\oplus\mathbb{Z}/2$. Stably $v$ is $\eta$ on the cell 0 of $C_1^2$, and the cell $-2$ of $C_2^2$ is attached to it by $\eta$; so $\mathrm{res}(v)=\eta_3^2$ and
   $\mathrm{res}(v\circ\eta)=\eta_3^3=6\nu'$. The kernel of $\mathrm{res}$ on $\pi^{C_2}_{2+3\sigma}$ does not contain $v$, so it is $\mathbb{Z}$.
   Here $n=2$, where $\eta_2$ has infinite order. But $\pi_2(S^1)=0$, so $v$ factors through $\Sigma^3S(3\sigma)_+$, and $v\circ\eta$ uses $\eta_3$, of order 2. The same holds for $S^{3,2}$, $n=3$, $b=3$, in 6.
9. *Five more extensions.* Cokernel and kernel as in 6; components of the kernel as in 2 and 3. In (a), (b) and (e) a class $F$ lifts $f$ (or $x$), and $N\cdot F=\mathrm{tr}(w)$: on one free half $w$ is glued from $N$ times a null-homotopy of the underlying class and the suspension of a null-homotopy of $f\circ N$.
   - *(a) $S^{3,1}$, $n=6$, $b=2$.* Cokernel $\{\nu'\eta_6^2\}=\mathbb{Z}/2$, kernel $\{(x,f)\}=\pi_7(S^3)\oplus\pi_6(S^2)=\mathbb{Z}/2\oplus\mathbb{Z}/12$. Let $F$ lift $f=\eta_2\nu'$. At 2, $4F=\mathrm{tr}(w)$ with $w\in\{\eta_3,E\nu',4\iota_7\}_1$.
     *$w\ne0$:* let $P=S^6\cup_4e^7$ and let $\bar\nu\colon P\to S^3$ extend $\nu'$. Then $E(\eta_2\bar\nu)$ is $w$ on the top cell. If it were $0$, the EHP sequence of $S^2$ (at 2) would give $\eta_2\bar\nu=\Delta(z)$ with $z\colon E^2P\to S^5$. On the bottom cell $z$ is $z_0\in\pi_8(S^5)=\mathbb{Z}/8$ with $4z_0=0$ and $\Delta z_0=\eta_2\nu'$.
     But $\Delta\colon\mathbb{Z}/8\to\pi_6(S^2)=\mathbb{Z}/4$ is onto, as $E(\eta_2\nu')=\eta_3\circ E\nu'=0$, so $z_0$ is a generator. Hence $F$ has order 8 at 2. The group has order 48 and the quotient $\mathbb{Z}/2\oplus\mathbb{Z}/12$, so it is $\mathbb{Z}/24\oplus\mathbb{Z}/2$.
   - *(b) $S^{3,2}$, $n=5$, $b=3$.* Cokernel $\{\nu'\eta_6^2\}$, kernel $\{(x,y)\}=\pi_6(S^3)\oplus\pi_7(S^3)$. $S^{3,2}$ is the group $S^3$ with an inner automorphism, and $\lambda(v)z=\eta_3(v\wedge z)\cdot z$ up to homotopy. So the underlying class of $x$ is $\eta_3\circ Ex$, naturally in the map $x$, and for $F$ over $x=\nu'$ the element $w$ is that of (a). Again $\mathbb{Z}/24\oplus\mathbb{Z}/2$.
   - *(c) $S^{4,1}$, $n=6$, $b=2$.* Cokernel $\{\nu_4\eta_7\}=\mathbb{Z}/2$, kernel $\mathbb{Z}\oplus\mathbb{Z}/12$, its torsion generated by $(x,f)=(E\nu',-2\nu')$. That class lifts to $u\circ\nu'$, $u\in\pi^{C_2}_{3+2\sigma}(S^{4,1})$ over $(\iota_4,-2\iota_3)$, of order 12; $(-2\iota_3)\circ\nu'=-2\nu'$, as $S^3$ is a group. So the group is $\mathbb{Z}\oplus\mathbb{Z}/12\oplus\mathbb{Z}/2$.
     *Second proof:* let $w$ lift the torsion generator. If $4w$ were not $0$ at 2, it would be $\mathrm{tr}(\nu_4\eta_7)$, and $4w\circ\eta=\mathrm{tr}(\nu_4\eta_7^2)\ne0$ by the row $(4,1)$, $n=7$ of 6; but $4w\circ\eta=w\circ4\eta=0$.
   - *(d) $S^{5,2}$, $n=7$, $b=3$.* Cokernel $\{\nu_5\eta_8^2\}=\mathbb{Z}/2$, kernel $\{(f,x,y)\}=\pi_7(S^3)\oplus\pi_8(S^5)\oplus\pi_9(S^5)=2+24+2$. The class over $y=\nu_5\eta_8$ from $M(5,5)=\mathbb{Z}/4$ (4 and §5.4) has order 4. $L\circ\eta$, with $L$ from $n=6$ over $(-\nu',0,\nu_5)$, has order 2.
     $U=u\circ\nu_4$, with $u\in\pi^{C_2}_{4+3\sigma}(S^{5,2})$ over $(\eta_3,\iota_5,0)$, has $x=\nu_5$. As $24\nu_4=\pm12[\iota_4,\iota_4]$, $24U=\pm12\,(u\circ[\iota_4,\iota_4])$; and $u\circ[\iota_4,\iota_4]$ lies over $([\eta_3,\eta_3],E[\iota_4,\iota_4],0)=0$, so in the cokernel, of order 2. So $24U=0$. The three classes give $\mathbb{Z}/24\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$, of order 192.
     *Second proof that some class over $x=\nu_5$ has order 8 at 2:* as in (b), $8$ times such a class is $\mathrm{tr}(w)$, $w\in\{\eta_5,\nu_6,8\iota_9\}$. Let $\bar\nu\colon S^8\cup_8e^9\to S^5$ extend $\nu_5$ and $\bar\eta\colon S^8\cup_8e^9\to S^7$ extend $\eta_7$ over $S^8\cup_2e^9$. Then $\eta_4\bar\nu=E\nu'\circ\bar\eta+\beta$ with $\beta\in\pi_9(S^4)$ on the top cell, as $\eta_4\nu_5=E\nu'\eta_7$, and
     $E(E\nu'\circ\bar\eta)=\nu_5\circ2E\bar\eta=0$. $H(\bar\nu)$ is $\pm4$ on the top cell, as $8\nu_4=\pm4\Delta(\iota_9)$; so $H(\eta_4\bar\nu)=0$, $\beta\in\{0,E\nu'\eta_7^2\}$ and $w=E\beta=0$. $S^5$ is not a group; this adds $[\iota_5,\eta_5]\circ H(\bar\nu)$ to $w$, which is $0$, as $H(\bar\nu)$ is even.
   - *(e) $S^{6,2}$, $n=8$, $b=3$.* Cokernel $\pi_{11}(S^6)/2=\mathbb{Z}/2$, kernel $\{(f,x)\}=\pi_8(S^4)\oplus\pi_9(S^6)=2^2+24$, as $\pi_{10}(S^6)=0$. $u\circ\nu_5$, with $u$ from $n=5$ over $(\eta_4,\iota_6,0)$, has $x=\nu_6$ and order 24. $L\circ\eta$, with $L$ from $n=7$ over $(E\nu',0,-\nu_6)$, lies over $(E\nu'\eta_7,0)$ and has order 2.
     Let $F$ lift $f=\nu_4\eta_7$. Then $2F=\mathrm{tr}(w)$ with $w\in\{\nu_6,\eta_9,2\iota_{10}\}$, and $w$ is odd in $\pi_{11}(S^6)=\mathbb{Z}$: otherwise, as in (a) with $S^9\cup_2e^{10}$, $\nu_5\eta_8=\Delta(z_0)$ with $z_0\in\pi_{11}(S^{11})=\mathbb{Z}$ and $2z_0=0$, but $\nu_5\eta_8\ne0$. So $F$ has order 4, and the group is $\mathbb{Z}/24\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$.
     The same $w$ proves 7 again: there twice a lift of $\nu_5\eta_8$ is an odd multiple of $\mathrm{tr}[\iota_6,\iota_6]$.

## 14. Hopf fibrations

1. $\pi^{C_2}_{a,b}(S^{2,2})\cong\pi^{C_2}_{a,b}(S^{3,2})$ for $b\ge1$, $a-b\ge1$. Let $g$ act on $S^3\subset\mathbb{C}^2$ by $(z_1,z_2)\mapsto(z_1,-z_2)$: this is $S^{3,2}$, and $\mathbb{CP}^1$ with base point $[1:0]$ is $S^{2,2}$. The fibre over the base point is $S^1$ with trivial action, and $\pi^{C_2}_{i+b\sigma}(S^1)=0$ for $i\ge0$, $b\geq1$:
   the orbit space of $S^{i+b\sigma}$ is contractible or simply connected. On fixed points the map is $S^1\to S^0$ onto the base point, a fibration. For $S^{2,1}$ see §7.
2. $\pi^{C_2}_{a,b}(S^{4,2})\cong\pi^{C_2}_{a,b}(S^{7,4})\oplus\pi^{C_2}_{a-1,b}(S^{3,2})$ for $a-b\ge2$. Let $g$ act on $\mathbb{H}$ by conjugation with $i$. The quaternionic Hopf fibration becomes $S^{3,2}\to S^{7,4}\to S^{4,2}$, and the inclusion of the fibre is null-homotopic by a cone to a fixed point.
3. So the cells of $S^{3,2}$ in §§9 to 13 give cells of $S^{2,1}$, $S^{2,2}$ and $S^{4,2}$.

## 15. How §§9 to 14 were tested

- 71 cells of the window with $b>q$ and $a-b\ge1$, $m\ge0$ had a value before, four of them from §7: all agree. The table of §11.9 agrees with the stable table of the atlas for $m\le q-2$, where $C_d^q\to C_d^\infty$ is bijective (24 groups).
- A minimal resolution over the Steenrod algebra of $H^*(C_d^q)$ gives the 2-primary orders and the $h_0$-multiplications of all 68 groups of §11.9.
- $\pi_m(P_{-d}^{q-1})$, from §11.9 as an extension of $\ker\varphi$ by $\mathrm{coker}\,\varphi$, is $\pi_{j+m+d}(V_{j+b,b})$ for large $j\equiv-d$ mod 8. All 56 orders with $1\le m+d\leq5$ agree with Paechter's tables (1956, pp. 249–250).
- The ranks agree with rational cohomology, and for odd $p$ the 3-primary orders with the invariants of the involution.
- Two routes give the same group: $S^{3,1}$, $a=5$, $b=2$ (§9 and §13.2); $S^{3,2}$, $a=5$, $b=3$ (§9 and §13.3); $S^{4,2}$ for $b=3,4$ (§9 and §14.2); $S^{2,2}$ for $b\le2$ (§3 and §14.1).

The cells with $a\ge2p-1$ apart from §§13 and 14 are the subject of §16 and what follows.

A second reader derived §9 again, computed the 133 cells with $a\leq2p-2$ by hand from the cells and attaching maps, with Ext from a separate program, and checked each extension in §§12.3 and 13.6: all 176 cells agree. That reader added §13.9 and the seven cells that rest on it, among them one of $S^{2,1}$ and one of $S^{4,2}$ by §14; a third reader derived the seven groups before reading §13.9, partly in another way (the second proofs in (c) and (d)), and then checked its steps.

## 16. The 3-sphere as a group: one sign coordinate moved

In §§16 to 20, $U\colon\pi^{C_2}_{n+b\sigma}(X)\to\pi_{n+b}(X)$ is the underlying class, $K_b(n)$ is the free part (§1) and $A_b(n)=\pi^{C_2}_{n+b\sigma}(S^{3,2})$. As $\pi_n(S^1)=0$ for $n\ge2$, $A_b(n)=K_b(n)$ for $n\ge2$.

1. $H$ is the group $S^3$ of unit quaternions, $\tau$ an automorphism with $\tau^2=1$, and $\alpha(x)=\tau(x)^{-1}$. For $\tau=\mathrm{id}$, $H_\tau=S^{3,0}$ and $H_\alpha=S^{3,3}$; for $\tau$ the conjugation by $i$, $H_\tau=S^{3,2}$ and $H_\alpha=S^{3,1}$.
2. *Holonomy.* Let $G$ act on $S^{4N+3}\subset\mathbb{H}^{N+1}$ and on $B=\mathbb{HP}^N$ ($N$ large) by $\tau$ in each coordinate, with the fixed base point $e=(1,0,\dots)$. The bundle $S^{4N+3}\to B$ with group $H$ has an invariant connection, the orthogonal complement of the fibres. Let $\mathrm{hol}(\gamma)$ be the holonomy of a loop $\gamma$ from $e$.
   In $\Omega^\sigma B$ the generator sends $\gamma$ to $t\mapsto\tau\gamma(1-t)$. If $\tilde\gamma$ is the horizontal lift from $e$ to $eh$, then $\tau\tilde\gamma(1-t)\tau(h)^{-1}$ is the lift from $e$ to $e\tau(h)^{-1}$. So $\mathrm{hol}\colon\Omega^\sigma B\to H_\alpha$ is a $G$-map. It is an equivalence of underlying spaces below dimension $4N$.
3. *Fixed points.* A fixed $\gamma$ is a path from the base point to $B^G$ and its mirror image. For $\tau=\mathrm{id}$ these paths form a contractible space, and the component of $1$ in $H_\alpha^G=\{\pm1\}$ is a point. For $H_\alpha=S^{3,1}$ take the component $\mathbb{CP}^N$ of $B^G$: the paths that end there form the fibre $H^\tau\backslash H=S^2$ of $\mathbb{CP}^\infty\to\mathbb{HP}^\infty$,
   and $\mathrm{hol}$ is $k\mapsto\tau(k)^{-1}k$, which is injective on $H^\tau\backslash H$ and maps it onto the 2-sphere $H_\alpha^G$.
   In the same way $\mathrm{hol}\colon\Omega B\to H_\tau$ is a $G$-equivalence on the components of the base point, with ordinary loops.
4. So for $i\ge1$, $c\ge0$: $\pi^{C_2}_{i+c\sigma}(H_\alpha)\cong\pi^{C_2}_{i+(c+1)\sigma}(B)\cong\pi^{C_2}_{i-1+(c+1)\sigma}(H_\tau)$, and $U$ corresponds to $U$ up to sign. For $a-b\ge1$, $b\ge0$ (with §4 for the second):
   $$\pi^{C_2}_{a,b}(S^{3,1})\cong\pi^{C_2}_{a,b+1}(S^{3,2}),\qquad\pi^{C_2}_{a,b}(S^{3,3})\cong\pi^{C_2}_{a,b+1}(S^{3,0})=[\Sigma^{a-b}\mathbb{RP}^b,S^3].$$
   For $b=2$ the second is §6.4.
5. *$S^{2,1}$, $n=1$.* For $b\ge2$, §7.2 also holds in degree $b\sigma$: $S^{b\sigma}$ is simply connected, so a pointed $G$-map to $S^\sigma$ lifts to a $G$-map to $\mathbb{R}$ with the action $x\mapsto-x$, and this is null. So $\pi^{C_2}_{a,b}(S^{3,2})\cong\pi^{C_2}_{a,b}(S^{2,1})$ for all $a-b\ge1$, $b\ge2$. For $S^{2,2}$ see §14.1.
6. *Odd primes.* Let $\ell$ be odd. Then $K_b(n)_{(\ell)}$ is the group of invariants of $g$ in $[\Sigma^{n+1}S^{b-1}_+,S^p]_{(\ell)}$, an extension of $\pi_{n+1}(S^p)$ by $\pi_a(S^p)$, where $g$ acts by $\rho$ on the first and $(-1)^b\rho$ on the second. The extension splits, and the mean of a section and its conjugate is an equivariant section.
   So $K_b(n)_{(\ell)}\cong\pi_{n+1}(S^p)_{(\ell)}^{\rho}\oplus\pi_a(S^p)_{(\ell)}^{(-1)^b\rho}$.

## 17. Maps from suspended projective spaces to $S^3$

Let $B_b(n)=[\Sigma^n\mathbb{RP}^b,S^3]=[\Sigma^{n+1}\mathbb{RP}^b,\mathbb{HP}^\infty]$, $n\ge1$. $B_2(n)=M(3,n-1)$ and $B_3(n)=\pi_{n+3}(S^3)\oplus M(3,n-1)$ by §3.6. We write $\bar x$ for an extension of $x$ over the Moore space and $yq$ for $y$ on its top cell. Composites from (T): $\eta_3\circ E\nu'=0$, $\eta_3^3=6\nu'$; the 2-primary groups $\pi_9(S^3)$, $\pi_{10}(S^3)$ are 0.

1. *$b=4$.* $\mathbb{RP}^4/\mathbb{RP}^2=\Sigma^2\mathbb{RP}^2$, and its attaching map to $\mathbb{RP}^2$ is, after suspension, $\tilde\eta\circ q$: it is 0 on the 3-cell (§3.6) and $\eta$ from the 4-cell to the 2-cell, as $Sq^2x^2=x^4$. So there are exact sequences with
   $\delta_n\colon M(3,n)\to M(3,n+1)$, $\delta_n(yq)=(y\eta)q$ and $\delta_n(\bar x)\in\{x,2,\eta\}q$:
   $$0\to\mathrm{coker}\,\delta_n\to B_4(n)\to\ker\delta_{n-1}\to0.$$
   $\delta_0(\iota q)=\eta_3q$. $\delta_1(\eta_3q)=\eta_3^2q$. $\delta_2(\bar\eta_3)=\pm\nu'q$ (Toda's definition of $\nu'$, (5.3)). $\delta_3(\nu'q)=(\nu'\eta_6)q$, $\delta_3(\eta_3\bar\eta_4)=(\eta_3\circ E\nu')q=0$. $\delta_4(\nu'\eta_6q)=(\nu'\eta_6^2)q$, $\delta_4(\eta_3\eta_4\bar\eta_5)=(\eta_3^2\circ E^2\nu')q=0$.
   The orders of $B_4(n)$, $n=1,\dots,4$, are $2,2,4,4$.
   *$n=3$:* let $g$ lift $\eta_3^2q$. Its value $z\in\pi_6(S^3)$ on the 3-cell satisfies $\eta_3^2\circ\eta_5+2z=0$, so $z=\pm3\nu'$, of order 4. Restriction to $\Sigma^3\mathbb{RP}^3=\Sigma^3\mathbb{RP}^2\vee S^6$ is a homomorphism, so $B_4(3)=\mathbb{Z}/4$.
   *$n=4$:* the cokernel is generated by $\nu'\bar\eta_6$, whose value on the 3-cell is $\nu'\eta_6\ne0$; twice any class has the value 0 there, as $2\pi_7(S^3)=0$. So $B_4(4)=(\mathbb{Z}/2)^2$.
2. *$b=5$.* The 5-cell has degree 0 on the 4-cell and $\eta$ on the 3-cell ($Sq^2x^3=x^5$); on the 2-cell it has a class in $\pi_2^s$. Let $h$ be the attaching map. $B_4(1)\to\pi_5(S^3)$: $\bar\eta_3\mapsto\eta_3^2$, injective. $B_4(2)\to\pi_6(S^3)$: the lift of $\eta_3^2$ goes to $6\nu'$, injective.
   $B_4(3)\to\pi_7(S^3)$: $g\mapsto z\eta_6+\eta_3^2\circ(\ldots)=\nu'\eta_6$, as $\eta_3^2\eta_5^2=6\nu'\eta_6=0$; onto, with kernel $\mathbb{Z}/2$. $B_4(4)\to\pi_8(S^3)$: $\nu'\bar\eta_6\mapsto\nu'\eta_6^2$; onto, with kernel $\mathbb{Z}/2$. $B_4(5)\to\pi_9(S^3)=\mathbb{Z}/3$ is 0.
   So $B_5(n)=\mathbb{Z}/6,\ 0,\ \mathbb{Z}/2,\ \mathbb{Z}/6$ for $n=1,\dots,4$.
3. *$b=6$.* $\mathbb{RP}^6/\mathbb{RP}^4=\Sigma^4\mathbb{RP}^2$. The sequence is as in 1 with $B_4(n)\to M(3,n+2)$, which on the bottom cell is the map of 2.
   $n=1,2$: injective by 2. $n=3$: the generator of $\mathbb{Z}/4$ goes to a class that is $\nu'\eta_6$ on the bottom cell, a generator of $M(3,5)=\mathbb{Z}/4$; bijective. $n=4$: $M(3,6)=\mathbb{Z}/2$ is detected on the bottom cell ($\pi_9(S^3)/2=0$); onto, with kernel $\mathbb{Z}/2$. The next group $M(3,7)$ is 0.
   With $M(3,4)=(\mathbb{Z}/2)^2$ for $n=1$: $B_6(n)=\mathbb{Z}/2,\ 0,\ 0,\ \mathbb{Z}/2$.
4. *$b=7$.* $\mathbb{RP}^7$ is parallelizable, so its top cell splits off stably, and $\Sigma^6$ of the attaching map is stable, so 0. Hence $B_6(5)\to\pi_{11}(S^3)$ is 0, as $B_6(5)=[\Sigma^6\mathbb{RP}^6,\mathbb{HP}^\infty]$. $B_6(2)=B_6(3)=0$, $B_6(4)=\mathbb{Z}/2\to\pi_{10}(S^3)=\mathbb{Z}/15$ is 0, and $B_6(1)\to\pi_7(S^3)$ is 0, as $B_6(1)$ comes from the 6-cell, on which the 7-cell has degree 0.
   So there are extensions of $B_6(n)$ by $\pi_{n+7}(S^3)$: $n=2$: $\mathbb{Z}/3$; $n=3$: $\mathbb{Z}/15$. $n=1$: $\Sigma(\mathbb{RP}^7/\mathbb{RP}^5)=S^7\vee S^8$ gives $\pi_7(S^3)\oplus\pi_8(S^3)=(\mathbb{Z}/2)^2$ onto the group.
   $n=4$: twice a lift $F$ is $0$ or $\varepsilon_3$ on the top cell. Stably $F=(F_6,t)$ on $\mathbb{RP}^6\vee S^7$, $2t=0$ in $\pi_8^s=(\mathbb{Z}/2)^2$, but $\varepsilon_3\mapsto\varepsilon\ne0$ (Toda, Theorem 7.1). So the group is $(\mathbb{Z}/2)^2$.

## 18. The groups $A_b(n)=\pi^{C_2}_{n+b\sigma}(S^{3,2})$, $b\le6$

1. *Pairs of cells.* $S(4\sigma)/S(2\sigma)=S^{2\sigma}\wedge S(2\sigma)_+$. For a $G$-map $\gamma$ from it, $\delta(v)(s)=\lambda(v)^{-1}\gamma(v)(\lambda(v)s)$ is invariant under $v\mapsto-v$, where $\lambda(v)$ turns both the source $S^{2\sigma}$ and the target. So $[\Sigma^{n+1}S(4\sigma)/S(2\sigma),S^{3,2}]^G\cong\pi_{n+3}(S^3)\oplus\pi_{n+4}(S^3)$.
2. *The boundary.* With $K_2(n)=\pi_{n+1}(S^3)\oplus\pi_{n+2}(S^3)\ni(x,y)$ as in §3.4, the boundary $\beta\colon K_2(n)\to\pi_{n+2}(S^3)\oplus\pi_{n+3}(S^3)$ is
   $$\beta(x,y)=(\eta_3\circ Ex+2y,\ \eta_3\circ Ey).$$
   Proof: $S(4\sigma)=S(2\sigma)*S(2\sigma)$, with coordinates $u,v$. The class of $\gamma(u)=\lambda(u)\delta_0(2u)$ on the boundary torus, untwisted over $v$, is $(u,w)\mapsto\lambda(u)\delta_0(2u+w)$ with $w=2v$. As $S^3$ is a group and $\lambda(u)$ an inner automorphism, $\lambda(u)z=\eta_3(u\wedge z)\cdot z$ (§13.9 (b)).
   For $\delta_0=x$ this is $\eta_3\circ Ex$ on $u$. For $\delta_0=y$: the factor $y(2u+w)$ has degree 2 on $u$ and, on $u\wedge w$, the Hopf construction $2\eta$ of the map $(2,1)$, so $2(y\circ\eta)=0$; the factor $\eta_3(u\wedge y(2u+w))$ has on $u\wedge w$ the class $\eta_3\circ Ey$.
   So $0\to\mathrm{coker}(\beta|K_2(n+1))\to K_4(n)\to\ker(\beta|K_2(n))\to0$.
3. *$A_4(3)=(\mathbb{Z}/2)^2$.* On $K_2(3)=\pi_4\oplus\pi_5$: $\beta(\eta_3,0)=(\eta_3^2,0)$, $\beta(0,\eta_3^2)=(0,\eta_3^3)$; the kernel is 0. On $K_2(4)=\pi_5\oplus\pi_6$ the image is $(2\pi_6(S^3),0)$, as $\eta_3^3=6\nu'$ and $\eta_3\circ E\nu'=0$. The cokernel is $\mathbb{Z}/2\oplus\pi_7(S^3)$.
4. *$A_4(4)=\mathbb{Z}/8\oplus\mathbb{Z}/2$.* $\beta=0$ on $K_2(5)=\pi_6\oplus\pi_7$, so the cokernel is $Q=\pi_7(S^3)\oplus\pi_8(S^3)=(\mathbb{Z}/2)^2$. The kernel in $K_2(4)$ is $\mathbb{Z}/4$, generated by $(\eta_3^2,3\nu')$. The order is 16.
   James's sequence $X\to\Omega\Sigma X\xrightarrow{H}\Omega\Sigma(X\wedge X)$ is natural, so for $X=S^{2,2}$ it is a sequence of $G$-maps, and at 2 a fibration of underlying spaces. So at 2
   $$K_4(S^{2,2};3)\xrightarrow{E}K_4(S^{3,2};4)\xrightarrow{H}K_4(S^{5,4};4)=\mathbb{Z}\oplus\mathbb{Z}/24\oplus\mathbb{Z}/4$$
   is exact (the last group by §3.6). By §14.1 every class on the left is $\eta\circ f$, $\eta\colon S^{3,2}\to S^{2,2}$ the Hopf map, $f\in K_4(3)$. By 3, $f$ comes from $\pi_6\oplus\pi_7$ on the last two cells. $\eta$ commutes with the circle action that contains $\lambda$, so $E(\eta\circ f)$ has the components $\eta_3\circ E\nu'=0$ and $\eta_3\circ E(\nu'\eta_6)=0$.
   So $H$ is injective, and $A_4(4)$ is a subgroup of order 16 of $\mathbb{Z}/8\oplus\mathbb{Z}/4$: $\mathbb{Z}/8\oplus\mathbb{Z}/2$ or $(\mathbb{Z}/4)^2$. In the second case $Q$ would be the subgroup of all elements of order at most 2, with quotient $(\mathbb{Z}/2)^2$, not $\mathbb{Z}/4$.
   Let $L$ generate $\mathbb{Z}/8$. $4L$ restricts to 0 in $A_3(4)=\mathbb{Z}/4\oplus\mathbb{Z}/2$, so it is $\mathrm{tr}(\nu'\eta_6^2)$.
5. *$A_4(5)=\mathbb{Z}/24\oplus\mathbb{Z}/6$.* $\beta=0$ on $K_2(5)$ and $K_2(6)$. So the order is $|\pi_6||\pi_7||\pi_8||\pi_9|=144$. At 2, the kernel of $A_4(5)\to A_3(5)=\mathbb{Z}/24\oplus\mathbb{Z}/2$ is a quotient of $\pi_9(S^3)=\mathbb{Z}/3$, and the orders are equal. At 3 use §16.6.
6. *Samelson products.* The commutator gives $\langle f,g\rangle\in\pi^{C_2}_{V+W}(S^{3,2})$ for $f\in\pi^{C_2}_V$, $g\in\pi^{C_2}_W$, and $U\langle f,g\rangle=\langle\iota_3,\iota_3\rangle\circ(Uf\wedge Ug)$. $\langle\iota_3,\iota_3\rangle=\pm\nu'$ generates $\pi_6(S^3)$: it is adjoint to the image of $[\iota_4,\iota_4]=\pm(2\nu_4-E\nu')$ in $\pi_7(\mathbb{HP}^\infty)$, where $\nu_4\mapsto0$ and $E\nu'\mapsto\nu'$. Let
   - $\iota\in A_2(1)$ the identity; $e\in A_2(2)$ the class $(\iota_3,0)$ of §13.3, $Ue=\eta_3$; $v\in A_3(2)$ of §13.8, $Uv=\eta_3^2$;
   - $Y$ a generator of $A_3(1)=\mathbb{Z}$, $\varphi(Y)=2$ (§11.10; $Y$ and the classes of $A_4(1)$ lie in the range of §9). $UY=\eta_3$: otherwise $Y$ would lift to $A_4(1)$, where $\varphi$ takes values in $4\mathbb{Z}$.
7. *$b=5$.* $U\colon A_4(n+1)\to\pi_{n+5}(S^3)$ is onto for $n=1,\dots,5$: $U\langle\iota,\iota\rangle=\pm\nu'$, $U\langle\iota,e\rangle=\nu'\eta_6$, $U(\langle\iota,e\rangle\circ\eta)=\nu'\eta_6^2$, and $U\,\mathrm{tr}(z)=2z$ for $b=4$, which is onto $\pi_9=\mathbb{Z}/3$ and $\pi_{10}=\mathbb{Z}/15$. So by §13.1 $A_5(n)=\ker(U\colon A_4(n)\to\pi_{n+4}(S^3))$ for $n=1,\dots,5$:
   $n=1$: $\mathbb{Z}$. $n=2$: $U$ is injective on the torsion $\mathrm{tr}(\pi_6(S^3))=\mathbb{Z}/6$ of $A_4(2)$, so the kernel is $\mathbb{Z}$. $n=3$: $\mathbb{Z}/2$. $n=4$: $U$ is 0 on $4L$ and not on $\langle\iota,e\rangle\circ\eta$, of order 2; so $A_4(4)=\langle L\rangle\oplus\langle\iota,e\rangle\eta$ and the kernel is $\mathbb{Z}/8$. $n=5$: $\mathbb{Z}/24\oplus\mathbb{Z}/2$.
8. *$b=6$.* $U\langle\iota,Y\rangle=\nu'\eta_6$ and $U\langle\iota,v\rangle=\nu'\eta_6^2$, so $U\colon A_5(n+1)\to\pi_{n+6}(S^3)$ is onto for $n=1,2$. For $n=3$ it is 0, as $A_5(4)=\mathbb{Z}/8$ and $\pi_9=\mathbb{Z}/3$. For $n=4$: $A_5(5)\to\pi_{10}(S^3)=\mathbb{Z}/15$ is 0, since by §16.6 the 3-primary part of $A_6(4)$ is that of $\pi_{10}(S^3)$. So
   $A_6(1)=\mathbb{Z}$, $A_6(2)=\mathbb{Z}$; $A_6(3)=\pi_9(S^3)=\mathbb{Z}/3$, as $U$ is injective on $A_5(3)=\mathbb{Z}/2$; $A_6(4)=\mathbb{Z}/15\oplus\mathbb{Z}/8$.
9. *$A_6(5)=\mathbb{Z}/24\oplus(\mathbb{Z}/2)^2$.* Let $X=S^{3,2}$ and $Q'$ be as in §9.
   *$U\colon A_5(6)\to\pi_{11}(S^3)=\{\varepsilon_3\}$ is 0:* $\varepsilon_3$ is not 0 stably, and in $Q'X$ the map $U$ is the attaching map $P_{-3}^1\to S^{-3}$ of the cell $-4$ on $\pi_5$. $P_{-4}^{-1}=\Sigma^{-4}\mathbb{RP}^3_+$ splits off its bottom cell, so the map is 0 on $P_{-3}^{-1}$; and $\pi_5(P_{-3}^{-1})\to\pi_5(P_{-3}^1)$ is onto, since $\pi_5^s=\pi_4^s=0$.
   *$\mathrm{tr}(\varepsilon_3)$ spans a direct summand:* $P_{-4}^{-1}=S^{-4}\vee P_{-3}^{-1}$; let $W=P_{-4}^1/P_{-3}^{-1}$, with cells $-4,0,1$. The 1-cell is attached by an element of $\pi_0(S^{-4}\cup e^0)$, which homology detects, as $\pi_4^s=0$; it is 0. So $W=(S^{-4}\cup e^0)\vee S^1$ and $\pi_4(W)=\pi_8^s\oplus\pi_3^s$. The projection $A_6(5)\to\pi_8^s=(\mathbb{Z}/2)^2$ sends $\mathrm{tr}(\varepsilon_3)$ to $\varepsilon\ne0$.
   *The quotient* is the kernel of $A_5(5)\to\pi_{10}(S^3)$, which is all of $\mathbb{Z}/24\oplus\mathbb{Z}/2$ by 8.
10. *$A_6(0)=\mathbb{Z}/6$,* which is $\pi^{C_2}_{6,5}(S^{3,1})$ by §16.4. $A_b(0)$ is a group, as $S^{3,2}$ is one, and §13.1 holds. $U\colon A_{b-1}(1)\to\pi_b(S^3)$ is onto for $b=3$ ($\iota$), $b=4$ ($Y$) and $b=5$: let $A_4(1)=\mathbb{Z}Y_4$, $\varphi(Y_4)=4$; if $UY_4=0$, then $\varphi=4$ would occur in $A_5(1)$, but it is a multiple of 8 stably. As $\pi_1(S^3)=\pi_2(S^3)=0$, $A_b(0)=0$ for $b\le5$.
    For $b=6$ let $A_5(1)=\mathbb{Z}Y_5$, so $\varphi(Y_5)=8$. Stably (§11.10, $q=2$) $\varphi$ is $8$ on a generator for $d=3$ and $16$ for $d=4$, so $U$ of that generator has order 2 in $\pi_3^s=\mathbb{Z}/24$. $\pi_6(S^3)\to\pi_3^s$ is injective, so $UY_5=6\nu'$ and $A_6(0)=\pi_6(S^3)/6\nu'$.

## 19. $S^{4,2}$ and $S^{4,4}$

1. Let $\tau$ be as in §16 and let $G$ act on $\mathbb{H}^2$ by $(z_1,z_2)\mapsto(\tau z_1,\pm\tau z_2)$, with the sign $+$ for the conjugation by $i$ and $-$ for $\tau=\mathrm{id}$. The Hopf fibration becomes $H_\tau\to S^{7,4}\to S^{4,q}$ with $q=2$ and $q=4$. Its boundary $\partial\colon\pi^{C_2}_{i+b\sigma}(S^{4,q})\to\pi^{C_2}_{i-1+b\sigma}(H_\tau)$ is, by §16.4, the map induced by $\mathrm{hol}\colon\Omega^\sigma S^{4,q}\to H_\alpha$.
   The composite $H_\alpha\xrightarrow{E^\sigma}\Omega^\sigma S^{4,q}\to H_\alpha$ ($S^{4,q}=S^\sigma\wedge H_\alpha$) has the underlying degree $\pm1$. For $q=2$ it has the degree $\pm1$ on the fixed points $S^2$: $E^\sigma$ followed by the midpoint of a path is the inclusion $S^2=\mathbb{CP}^1\subset\mathbb{CP}^\infty$, and so is $\mathrm{hol}^{-1}$ followed by the midpoint, up to sign, since $\pi_2(S^2)\to\pi_2(\mathbb{CP}^\infty)$ is bijective for the fibre $S^2$ in §16.3.
   So $\partial$ has a section for $i\ge1$, $b\ge1$, and
   $$\pi^{C_2}_{a,b}(S^{4,2})\cong\pi^{C_2}_{a,b}(S^{7,4})\oplus\pi^{C_2}_{a-1,b}(S^{3,2}),\qquad\pi^{C_2}_{a,b}(S^{4,4})\cong\pi^{C_2}_{a,b}(S^{7,4})\oplus[\Sigma^{a-b}\mathbb{RP}^{b-1},S^3]$$
   for $a-b\ge1$. (For $a-b=1$ the groups are abelian, as $\pi_1$ of the fixed points $S^2$, $S^0$ is 0.) The first is §14.2 for $a-b\ge2$.
2. *$\pi^{C_2}_{1+b\sigma}(S^{7,4})$* for $b=4+d$, $1\le d\le4$, is $\pi_{-2}(P_{-d}^3)=\pi_{-2}(P_{-d}^{-2})$, by §9 (a cell $-1$ splits off), and by §11.8 it is $0$, $\mathbb{Z}$, $\pi_1(M)=\mathbb{Z}/2$ and $\pi_2^s\oplus\pi_1(M)=(\mathbb{Z}/2)^2$ for $d=1,\dots,4$. The groups $\pi^{C_2}_{2+b\sigma}(S^{7,4})$ are in the atlas: $0$ for $4\le b\le7$ and $\mathbb{Z}/12$ for $b=8$. The others are in §§3 and 9.

## 20. How §§16 to 19 were tested

- The program gives 154 cells of the window. 59 of them had a value from §§1 to 15 or from elsewhere: all agree. The other 95 are new; they are all cells with $b\ge q\ge1$ of $S^{2,1}$, $S^{2,2}$, $S^{3,1}$, $S^{3,2}$, $S^{3,3}$, $S^{4,2}$ and $S^{4,4}$ that were open.
- §16.4 without new input: $\pi^{C_2}_{a,b}(S^{3,1})$ and $\pi^{C_2}_{a,b+1}(S^{3,2})$ agree in the cells where §§9 to 13 give both sides by separate arguments.
- The unstable Adams spectral sequence for $[\Sigma^n\mathbb{RP}^b,S^3]$, from the Λ-algebra $\Lambda(3)$ with the Steenrod operations of $\mathbb{RP}^b$, gives the 2-primary order and the number of cyclic summands of all 16 groups in §17.1 to §17.4.
- The ranks agree with the rational cohomology of $\mathbb{RP}^{b-1}$, and for odd $p$ the 3-primary orders with the invariants of the involution.
- A twisted form of the Λ-algebra for $S^{3,2}$ agrees with $A_4(n)$, $n\le5$, with $A_5(1)$, $A_5(2)$ and $A_6(1)$. For the other groups of §18 this form is not a complex, so it says nothing: $A_5(3),A_5(4),A_5(5)$ and $A_6(2),\dots,A_6(5)$ rest on §18 alone.

*For a second reader.* Every new cell of $S^{2,1}$, $S^{2,2}$, $S^{3,1}$ and $S^{3,2}$, and one summand of $S^{4,2}$, rests on §18; $S^{3,3}$ and one summand of $S^{4,4}$ rest on §17. The steps with most room for error are §18.2 (the sign coordinates act on the target too), §18.9 and §17.4 ($n=4$).
