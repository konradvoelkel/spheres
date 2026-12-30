# Unstable $C_2$-equivariant groups from classical ones

**Ours, unrefereed.** Splittings of $\pi^{C_2}_{a,b}(S^{p,q})$ into classical homotopy groups and maps out of suspended projective planes, for few sign coordinates in the source ($b\le q$, $b\le4$) or none in the target ($q=0$); from §9 on for $b>q\ge1$ in low stems; from §16 on for the targets up to $S^4$ through the group $S^3$, in §§21 to 24 and 26 for single cells with targets up to $S^6$, and in §25 for eleven with targets $S^7$ and $S^8$.
Items: `c2_fixed_points_split_below_target`, `c2_circle_target_vanishing`, `c2_degree_fixed_circle`, `c2_unstable_split_groups`, `c2_unstable_projective_groups`. Program: `scripts/tables/c2_unstable.py`, tests: `tests/test_c2_unstable.py`.
For §§9 to 15: `c2_unstable_above_groups`, `scripts/tables/c2_unstable_above.py`, `tests/test_c2_unstable_above.py`.
For §§16 to 20: `c2_unstable_three_sphere_groups`, `scripts/tables/c2_unstable_groups.py`, `tests/test_c2_unstable_groups.py`. For §§21 to 24 and 26: `c2_unstable_beyond_range_groups`, for §25: `c2_unstable_seven_eight_groups`, in the same program and test.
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

In §§16 to 23, $U\colon\pi^{C_2}_{n+b\sigma}(X)\to\pi_{n+b}(X)$ is the underlying class, $K_b(n)$ is the free part (§1) and $A_b(n)=\pi^{C_2}_{n+b\sigma}(S^{3,2})$. As $\pi_n(S^1)=0$ for $n\ge2$, $A_b(n)=K_b(n)$ for $n\ge2$.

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
- A twisted form of the Λ-algebra (a scratch program, no part of a proof) is a complex in 104 of the 154 cells. It gives the free part $K_b$ if $b=q$, so there $\pi_{a-b}(S^{p-q})$ has to be added (§2). It leaves this summand out of $(3,2)$ on $S^{3,2}$ and $(4,2)$, $(5,2)$, $(6,2)$ on $S^{4,2}$; with it the four cells agree.
  In eight cells the form itself is wrong or stops too early:
  - $S^{3,3}$, $(7,3)$, $(7,4)$, $(7,6)$: the form gives the 2-primary orders 16, 16, 4, not 8, 4, 2. These groups are $[\Sigma^n\mathbb{RP}^b,S^3]$ (§16.4), and the untwisted algebra, which does compute them, has $E_2$ of order 8, 4, 2. A group is never larger than its $E_2$.
  - $S^{2,2}$, $(7,3)$, $(7,4)$, $(8,4)$: the form gives 4, 2, 2, not 8, 4, 16. The groups are those of $S^{3,2}$ (§14.1), and §13.6, §18.3 and §18.4 give the orders from exact sequences. An $E_2$ smaller than the group is impossible, so the form is not an $E_2$ there.
  - $S^{4,2}$, $(9,5)$, $(9,6)$: the form keeps one infinite tower too many. The ranks are 0 and 2 by rational cohomology, so the tower must die, in a later differential if not in a correct $E_2$: this does not contradict the table. The tower lies in the part from $S^{3,2}$, which for $A_5(3)$ and $A_6(2)$ is not a complex by itself, whereas §19.1 splits it off.

  *The reason.* The form treats a leading index $m$ as if the Hopf invariant went to $S^{2m+1,2q}$. This holds for $m\ge q$. For $m<q$ the sphere in the EHP sequence is $S^{m,m}\to\Omega^\sigma S^{m+1,m+1}$. There the reflection of the loop coordinate interchanges the two factors of $S^{m,m}\wedge S^{m,m}$, and the target is $S^{2m+1,m+1}$. So the form has the wrong twist on the words with leading index below $q$.
  With that twist for these words, five of the six cells of $S^{3,3}$ and $S^{2,2}$ above come out as in the table, but the form is then no complex, or wrong, in other cells, since $\Omega^\sigma$ also changes the number of cells. We have no correct twisted form.

Before reading the proofs a second reader derived the isomorphisms of §§16.4, 16.5 and 19.1, and bounds for the orders in §17 and (for $n\ge2$) §18 from the cells of $\mathbb{RP}^{b-1}$: on a class $\beta$ of a cell the second differential is $\eta_3\circ E\beta$, from the twist of the target, plus $\beta\circ\eta$ where $Sq^2\ne0$ in $\mathbb{RP}^{b-1}$. For $S^{3,2}$ the bounds are the orders in §18; for $S^{3,3}$ the differential given by $\langle\eta,2,\eta\rangle=\pm\nu'$ and what follows from it make up the difference.
That reader then checked each extension and each step of §§16 to 19. A check of $U$ in §18.10: $2,4,8$ have the Mahowald invariants $\eta,\eta^2,\eta^3$, which are the underlying classes of $Y$, $Y_4$, $Y_5$.

## 21. The first degree outside the range: $a=2p-1$

Let $X=S^{p,q}$, $p\ge4$, $b>q\geq1$, $a=2p-1$, $n=a-b$, and $G_b(n)=\pi^{C_2}_{n+b\sigma}(X)$. $E$ and $P=\pi_n(S^r)\times_{\pi^s_m}\pi_m(C_d^q)$ are as in §9.2; for $m=-1$, $P=\pi_{-1}(C_d^q)$ (§12.4). $T\subset G_b(n)$ is the subgroup generated by $\mathrm{tr}[\iota_p,\iota_p]$.

1. *Lemma.* $G_b(n)\to P$ is onto, and its kernel $N$ is an extension of $E$ by $T$. So $G_b(n)=P$ if $T=0$ and $E=0$.
   Proof: $\pi_j(S^p)\to\pi^s_{j-p}$ is bijective for $j\le2p-2$ and onto for $j=2p-1$, with kernel $\langle[\iota_p,\iota_p]\rangle$ (Freudenthal). So the fibre $F$ of $X\to Q'X$ is $(2p-2)$-connected, and $\pi_{2p-1}(F)$ maps onto $\langle[\iota_p,\iota_p]\rangle$. The free cells of $K_b(n)$ have dimension at most $2p-1$,
   so $K_b(n)(X)\to K_b(n)(Q'X)$ is onto with kernel generated by $\mathrm{tr}[\iota_p,\iota_p]$, and $K_b(n-1)$ is the same for both. Now compare the sequences (B). If $f\in\pi_n(S^r)$ and $y\in\pi(Q'X)$ have the same image in $\pi^s_m$, then $\Delta f=0$, as this can be seen in $Q'X$; so $f$ lifts, and the lift can be corrected by $K_b(n)(X)$. An element of $N$ comes from some $\kappa\in K_b(n)(X)$ whose image is in $\Delta(\pi^s_{m+1})$.
2. By §13.1, $T=0$ if and only if $[\iota_p,\iota_p]=U(z)$ for some $z\in G_{b-1}(n+1)$. If $p$ is even, $[\iota_p,\iota_p]$ has infinite order and $U\,\mathrm{tr}[\iota_p,\iota_p]=(1+(-1)^b)[\iota_p,\iota_p]$, as $\rho\circ[\iota,\iota]=[\rho,\rho]$. So $T=\mathbb{Z}$ for even $b$, and $T$ has order at most 2 for odd $b$.
3. *Two Whitehead products.* For $p>q$: $W=[\iota_{p,q},\iota_{p,q}]\in\pi^{C_2}_{2p-1,2q}(S^{p,q})$, and $W^t\in\pi^{C_2}_{2p-1,p}(S^{p,q})$, both with $U=\pm[\iota_p,\iota_p]$.
   For $W^t$ let $S^{p,q}=S^V=D(V)/S(V)$ and let $g$ act on $D(V)\times D(V)$ by $(x,y)\mapsto(gy,gx)$. On the boundary send $(x,y)$ to $[y]$ if $|x|=1$ and to $[x]$ if $|y|=1$; this is $[\iota_p,\iota_p]$, and it is equivariant. $V\oplus V$ with this action has $p$ trivial and $p$ sign coordinates. The point $(x,gx)$, $|x|=1$, is fixed and goes to the base point.
   So $T=0$ for $b=2q+1$ and for $b=p+1$.
4. *More maps.* $h\colon S^{7,4}\to S^{4,4}$ and $h'\colon S^{7,4}\to S^{4,2}$ are the Hopf maps of §19.1, with $U=\pm\nu_4$; $\eta_C\colon S^{3,2}\to S^{2,1}$ and $\eta'\colon S^{3,2}\to S^{2,2}$ those of §§7 and 14, with $U=\eta_2$. We use the same letters for their suspensions.
   $h\circ\eta\in\pi^{C_2}_{9,4}(S^{5,4})$ has $U=\nu_5\eta_8=[\iota_5,\iota_5]$. So $T=0$ for $(5,4;9,5)$.
5. *Cells with $T=0$ and $E=0$*, so the group is $P$:
   $(4,1;7,3)$: $\mathbb{Z}/12$; $(4,1;7,5)$: $\mathbb{Z}/12$; $(4,3;7,5)$: $\mathbb{Z}/12$; $(5,1;9,3)$: 0; $(5,2;9,5)$, $(5,2;9,6)$, $(5,3;9,6)$, $(5,3;9,7)$: $\mathbb{Z}$; $(5,4;9,5)$: $\mathbb{Z}\oplus\mathbb{Z}/8$; $(5,4;9,6)$: 0; $(6,1;11,3)$: $\mathbb{Z}/24$; $(6,2;11,5)$: $\mathbb{Z}/2$; $(6,3;11,7)$: 0; $(6,4;11,7)$: $\mathbb{Z}/2$.
   For $(4,1;7,5)$, $m=-1$: at 2, $\pi_{-1}(C_4^1)=(\pi_3^s\oplus\pi_2(M))/(u\nu,\tilde\eta)$ with $u$ odd (§11.8), which is $\mathbb{Z}/4$; at 3 the invariants in $\pi_7(S^4)$ are $\mathbb{Z}/3$.
6. *Cells with $p=6$, $b$ even, $E=0$, and $P$ free:* the group is $T\oplus P$. $(6,1;11,4)$: $\mathbb{Z}$; $(6,2;11,6)$ and $(6,4;11,8)$: $\mathbb{Z}^2$.
7. *Cells with $T=\mathbb{Z}/2$.*
   - $(5,1;9,4)$: $G_3(6)=0$ by 5, so $T\ne0$; $P=E=0$. The group is $\mathbb{Z}/2$.
   - $(5,4;9,7)$: $G_6(3)=0$ by 5; $P=E=0$. The group is $\mathbb{Z}/2$.
   - $(6,1;11,5)$: $G_4(7)=T=\mathbb{Z}$ by 6, on which $U$ takes even values; $P=E=0$. The group is $\mathbb{Z}/2$.
   - $(5,4;9,8)$, $n=1$: $G_7(2)=\{\mathrm{tr}(\nu_5\eta_8)\}$, on which $U=0$ ($\rho\simeq\mathrm{id}$, $b=7$). So $T=\mathbb{Z}/2$; $E=\mathbb{Z}/2$, $P=\mathbb{Z}$. $N$ has order 4. *$N=(\mathbb{Z}/2)^2$:* $\lambda$ on $S(4\sigma)$, acting on the source $S^{4\sigma}$ and on the target, untwists
     $S(8\sigma)/S(4\sigma)=S^{4\sigma}\wedge S(4\sigma)_+$ as in §18.1. So $[\Sigma^{n+1}S(8\sigma)/S(4\sigma),S^{5,4}]^G=\pi_{n+5}(S^5)\oplus\pi_{n+8}(S^5)\oplus M(5,n+2)$, which has exponent 2 for $n=1,2$. $K_4(1)=\pi_5(S^5)=\mathbb{Z}$, so $N$ comes from this group.
     The group is abelian: the generator of $\pi_1(S^1)$ acts on $N$ trivially on $T$ and on $N/T$, so its square acts trivially, and $\varphi$ takes values in $16\mathbb{Z}$. The group is $\mathbb{Z}\oplus(\mathbb{Z}/2)^2$.
8. *$(5,2;9,4)$: $(\mathbb{Z}/2)^3$.* §18.1 and §18.2 hold for $S^{5,2}$ and suspended classes $x,y$, with $\eta_5$ for $\eta_3$: the action $S^1_+\wedge S^5\to S^5$ is $(\iota_5,\eta_5)$. $\beta(x,y)=(\eta_5Ex+2y,\eta_5Ey)$.
   On $K_2(6)=\pi_7\oplus\pi_8$ it is $(12x+2y,0)$, as $\eta_5\nu_6=0$; on $K_2(5)=\pi_6\oplus\pi_7$ it is injective. So $K_4(5)=\pi_8(S^5)/2\oplus\pi_9(S^5)=(\mathbb{Z}/2)^2$, and $\mathrm{tr}(\nu_5\eta_8)$ is the second summand.
   *$\Delta=0$ on $\pi_6(S^3)$:* $\Delta(f)$ is $f$ smashed with $S(4\sigma)_+\to S^0\subset S^{2\sigma}$. Moving the point $0$ of $S^{2\sigma}$ along $v\mapsto tv_1$, $t\to\infty$, where $v=(v_1,v_2)$, shows that it factors through $S(4\sigma)/S(2\sigma)\to S^{2\sigma}$; so $\Delta(f)=(E^2f,0)$, and $E^2\pi_6(S^3)=2\pi_8(S^5)$ is $0$ in $K_4(5)$.
   So $T\ne0$ in $G_4(5)$. $E=P=\mathbb{Z}/2$, and the order is 8. The quotient $\pi_5(S^3)=\{\eta_3^2\}$ lifts to $H\circ\eta$, $H\in\pi^{C_2}_{8,4}(S^{5,2})$ with $\varphi(H)=\eta_3$ (§11.10), of order 2.
   As $\Delta=0$, also $\varphi\colon G_4(6)\to\pi_6(S^3)$ is onto.
   *A second proof, without §18.2,* from §13.1. $U=0$ on $G_3(6)$: this group is generated by $\mathrm{tr}(\nu_5\eta_8)$, where $\rho\simeq\mathrm{id}$ and $b=3$; by $\Sigma^\sigma\ell$, with $\ell\in\pi^{C_2}_{8,2}(S^{4,1})$ over $(\nu_4,\mp\nu')$ and $U(\ell)\in\{0,E\nu'\eta_7\}$ (§22.1); and by $c\circ\eta^2$, with $c\in\pi^{C_2}_{7,3}$ over $(\eta_3,\iota_5)$ and $U(c)\in\{0,\eta_5^2\}$.
   So the cokernel is $\{\nu_5\eta_8\}$. On $\pi^{C_2}_{8,3}=(\mathbb{Z}/2)^3$, generated by $\mathrm{tr}(\nu_5)$, $c\eta$ and $u\eta^2$ with $U(u)=\eta_5$, the map $U$ is $0$ on $\mathrm{tr}(\nu_5)$ and $12\nu_5$ on $u\eta^2$; so the kernel has order 4, and the order is 8 again. We may choose $c$ with $U(c)=0$; its lift composed with $\eta$ has order 2.
   $\mathrm{tr}(\nu_5)$ has the lift $R(\nu_5)$, where $R\colon\pi_8(S^5)\to G_4(5)$ is the homomorphism that sends $\alpha\colon S^{6+2\sigma}\to S^{3+2\sigma}$ to $v\mapsto\lambda(v)\alpha\lambda(v)^{-1}$ on $\Sigma^6S(4\sigma)/S(2\sigma)=S^{6+2\sigma}\wedge S(2\sigma)_+$. $2R(\nu_5)=R(E^2\nu')$, and $E^2\nu'$ commutes with $\lambda(v)$; so $R(E^2\nu')$ factors through
   $S^{5+4\sigma}\to S^{6+2\sigma}\wedge S(2\sigma)_+\to S^{6+2\sigma}$, two successive maps of a cofibre sequence, and is 0. So the group is $(\mathbb{Z}/2)^3$.
9. *$(4,1;7,4)$: $\mathbb{Z}^2$.* $C=\pi_7(S^4)/U(G_3(4))$ is $(\mathbb{Z}\nu_4\oplus\mathbb{Z}/12)/(jE\nu')$, since $G_3(4)=\mathbb{Z}/12$. $C/T$ is the torsion of $P=\mathbb{Z}\oplus\mathbb{Z}/2$, because $G_b/C\subset G_3(3)=\mathbb{Z}$. With $[\iota_4,\iota_4]=\pm(2\nu_4-E\nu')$ this says $\gcd(24,2j)=2$.
   So $j$ is a unit, $C=\mathbb{Z}$, and $U$ is injective on $G_3(4)$, with image $\langle E\nu'\rangle$.
10. *$S^{4,3}$.* $(7,4)$: $E=P=\mathbb{Z}/2$. $U\,\mathrm{tr}(\nu_4)=\nu_4-\rho\nu_4=\pm E\nu'$ for $b=3$, so $C$ is a quotient of $\mathbb{Z}\nu_4$ and contains $T=\mathbb{Z}$: $C=\mathbb{Z}$, with $C/T=\mathbb{Z}/2$. The quotient $G_4(3)/C$ has order 2, so it is $\{\mathrm{tr}(\eta_4^2)\}\subset G_3(3)$.
    $\mathrm{tr}(\eta_4)\in G_3(2)$ lifts to $w\in G_4(2)$, as $2\eta_4=0$. $\varphi(w)\in\pi_2(S^1)=0$, so $w\circ\eta$ uses $\eta_3$ and has order 2. The group is $\mathbb{Z}\oplus\mathbb{Z}/2$.
    $(7,6)$, $n=1$: $E=\mathbb{Z}/2$, $P=\mathbb{Z}$, $C\subset N$, and $N/C$ is finite in $G_5(1)=\mathbb{Z}$, so $C=N$ and $C/T=\mathbb{Z}/2$. As in 9, $C=\mathbb{Z}$ and $U$ is injective on $G_5(2)=\mathbb{Z}/12$. $U\,\mathrm{tr}(\nu_4)=\pm[\iota_4,\iota_4]\ne0$, so conjugation acts trivially on $C$, and the group is $\mathbb{Z}^2$.
11. *$(6,2;11,4)$: $\mathbb{Z}^2\oplus\mathbb{Z}/24\oplus\mathbb{Z}/2$.* $T=\mathbb{Z}$, $E=0$, $P=\mathbb{Z}\oplus\mathbb{Z}/24\oplus\mathbb{Z}/2$. We show that the torsion of $P$ lifts to elements of finite order. Suspension from $\pi^{C_2}_{10,4}(S^{5,2})$, a finite group, gives such elements. A torsion element of $P$ has $\varphi\in\langle E\nu'\rangle$, which 8 reaches.
    What remains has $\varphi=0$ and comes from $K_4(7)$, an extension of $\ker\beta\subset K_2(7)$ by $\pi_{11}(S^6)=\langle[\iota_6,\iota_6]\rangle$; and $\ker\beta$ is the suspension of the same kernel for $S^{5,2}$.
12. *$(6,3;11,4)$: $\mathbb{Z}\oplus(\mathbb{Z}/2)^3$.* $T=\mathbb{Z}$, $E=0$, $P=\pi_7(S^3)\oplus\pi_4(\mathbb{RP}^2_+)=(\mathbb{Z}/2)^3$. It is generated by classes of finite order: $\sigma$-suspensions from $\pi^{C_2}_{10,3}(S^{5,2})$ of the classes of §13.9 (d) over $(\nu'\eta_6,0,0)$ and of $u\circ\nu_4$, and $g\circ\eta$, where $g\in\pi^{C_2}_{10,4}(S^{6,3})$ lies over $(3\nu',\tilde\eta)$.
    In particular $U$ takes only even values on $G_4(7)$, and $\ker U\cong P$.
13. *$(6,3;11,6)$: $\mathbb{Z}\oplus\mathbb{Z}/2$.* $E=P=\mathbb{Z}/2$, $U(W)=\pm[\iota_6,\iota_6]$ and $U(T)$ has index 2. So the group is $\mathbb{Z}W\oplus\ker U$, and $\ker U$ has order $4/2$.
14. *$(6,4;11,5)$: $\mathbb{Z}/12\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$.* $G_4(7)=\pi_{11}(S^6)\oplus(\mathbb{Z}/2)^3$ with $U$ even, so $T=\mathbb{Z}/2$. $E=0$ and $P=G_4(6)=\pi_6(S^2)\oplus\pi_7(S^6)\oplus M(6,3)$, of order 96. Lifts of generators:
    $k\circ\nu'$, of order 12, with $k\in\pi^{C_2}_{8,5}(S^{6,4})$, $\varphi(k)=\eta_2$; $L\circ\eta$ of order 2 over $\bar\eta_6\eta\in M(6,3)$, where $L$ lies over $\bar\eta_6\in M(6,2)$ plus a multiple of $\nu_6$ on the top cell, so that $U=0$.
    $F$ over $\eta_6\in\pi_7(S^6)$: $U$ is $\nu_6\circ E^3$ up to a unit, and $2F=\mathrm{tr}(w)$ with $w\in\{\nu_6,\eta_9,2\iota_{10}\}$ odd in $\pi_{11}(S^6)$ by §13.9 (e). So $2F\ne0$ generates $T$. $F'$ over the last generator $\nu_6q$: $2F'\in T$, and we may replace $F'$ by $F'+F$.
15. *$U$ on $\pi^{C_2}_{9,5}(S^{5,4})$.* By 5 this group is $\ker\varphi\subset\pi_3(C_1^4)=\pi_3^s\oplus\pi_3(\Sigma M)\oplus\pi_3(S^3)$. Let $s$, $t$ be the first two coordinates modulo 2. *Then $U=(s+t)\,\nu_5\eta_8$.*
    - A class $y$ has a unique lift $\tilde y\in\pi_3(P_{-2}^3)=K_6(4)(Q'X)$, as $\pi_5^s=\pi_4^s=0$. $U(y)=0$ if and only if $\tilde y$ comes from $K_6(4)(X)$, that is, if a homomorphism $\delta(\tilde y)\in K_6(3)(F)=\mathbb{Z}/2$ is 0.
    - $\tilde y$ is a stable map over $B=\mathbb{RP}^5$ into the sphere bundle of $W=1+4L$. Its fibrewise cofibre has the cohomology $H^*(B)\{\tilde u,v\}$, $|\tilde u|=5$, $|v|=6$. If $\tilde y$ comes from an unstable map, then $Sq^6\tilde u=0$. Let $Sq^6\tilde u=\beta(\tilde y)x^5v$. So $\ker\delta\subset\ker\beta$.
    - The class $u_0$ of the cofibre of the adjoint map to $S^0$ is $\tilde u$ divided by the Thom class of $W$, so $Sq(\tilde u)=(1+x^4)Sq(u_0)$ up to this class, and $\beta$ is the sum of the $x^5v$-part of $Sq^6u_0$ and the $xv$-part of $Sq^2u_0$. By duality these are $\chi(Sq^6)x^{-2}$ and $\chi(Sq^2)x^2$ in $P_{-2}^3\cup_{\tilde y}e^4$. As $\chi(Sq^6)=Sq^4Sq^2$ and $Sq^2x^{-2}=x^0$,
      $\beta=Sq^4x^0+Sq^2x^2=s+t$.
    - $\varphi=(2,\pm6,\text{odd})$ by §10.3, so $\ker\varphi=\mathbb{Z}/8\oplus\mathbb{Z}$, generated by $\alpha=(\mp3,1,0)$ and $\gamma=(\text{odd},0,2)$. $\beta(\alpha)=0$ and $\beta(\gamma)=1$. $\delta\ne0$, since $U(h\circ\eta_C)=\nu_5\eta_8$. So $\ker\delta=\ker\beta$.
    - *A second proof, without the operation.* By §22.2, $\pi^{C_2}_{8,4}(S^{4,3})$ has an element $c$ of order 8 over $(\mp3,1)$. The map $\pi_3(C_1^3)\to\pi_3(C_1^4)$ is a split injection, so $\Sigma^\sigma c$ generates the torsion $\langle\alpha\rangle$ of $\pi^{C_2}_{9,5}(S^{5,4})$. $U(c)\in\{0,E\nu'\eta_7\}$ (§22.2), so $U(\Sigma^\sigma c)\in\{0,2\nu_5\eta_8\}=0$.
      As $U(h\circ\eta_C)=\nu_5\eta_8$ (or $U(W^t)=\pm[\iota_5,\iota_5]$), $U(\gamma)\ne0$. So $\ker U=\langle\alpha,2\gamma\rangle=\mathbb{Z}/8\oplus\mathbb{Z}$.
16. *$(6,4;11,6)$: $\mathbb{Z}^2\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$.* $T=\mathbb{Z}$, $E=0$, $P=\mathbb{Z}\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$. By 15, $\alpha$ lifts to an element of order 8 of $\pi^{C_2}_{10,6}(S^{5,4})$ (§22.4), and its suspension lifts the summand $\mathbb{Z}/8$. The other torsion class has $\varphi=\eta_2^3$ and lifts to $k'\circ\eta^2$, $k'\in\pi^{C_2}_{9,6}(S^{6,4})$ with $\varphi(k')=\eta_2$.

## 22. Further cells from the exact sequence

By §13.1, $G_b(n)$ is an extension of $\ker(U\colon G_{b-1}(n)\to\pi_{a-1}(S^p))$ by $\mathrm{coker}(U\colon G_{b-1}(n+1)\to\pi_a(S^p))$. "ker" and "coker" below are these groups. $\pi_{10}(S^5)=\{\nu_5\eta_8^2\}$, $\pi_{11}(S^5)=\{\nu_5^2\}$, $\pi_{12}(S^6)=\{\nu_6^2\}$, all $\mathbb{Z}/2$; the last two inject into $\pi_6^s$.

1. *$S^{4,1}$.* Let $H$ be James's map to $S^{7,2}$; $H(\nu_4\eta_7)=\eta_7$, $H(E\nu')=0$, and $E\nu'\eta_7=\pm[\iota_4,\iota_4]\circ\eta_7$.
   - $(8,3)$: $\mathbb{Z}/2$. In §13.6, $\pi^{C_2}_{7,2}=\mathbb{Z}\,\mathrm{tr}(\nu_4)\oplus\{v\eta\}$ with $U\,\mathrm{tr}(\nu_4)=\pm[\iota_4,\iota_4]$. As $\pi^{C_2}_{7,3}$ has order 12 (§21.5) and $\pi_7(S^4)/[\iota_4,\iota_4]$ has order 24, $U(v\eta)=6E\nu'\ne0$. So $U$ is injective and $\ker=0$.
     $\pi^{C_2}_{8,2}$ is generated by $\mathrm{tr}(\nu_4\eta_7)$, $u\nu'$ and a class $\ell$ over $(\nu_4,\mp\nu')$ (§13.9 (c)). $U\,\mathrm{tr}(\nu_4\eta_7)=E\nu'\eta_7$, and $U(u\nu')\in\{\eta_4\circ E^2\nu',0\}=0$. $H(\ell)$ has the coordinates $f=\eta_5$, $x=\iota_7$ of §13.3, so $UH(\ell)=\eta_7+\eta_7=0$ and $U(\ell)\in\{E\nu'\eta_7\}$. So $\mathrm{coker}=\{\nu_4\eta_7\}$.
   - $(8,4)$: $\mathbb{Z}/2$. $U\,\mathrm{tr}(\nu_4\eta_7)=E\nu'\eta_7$ on $\pi^{C_2}_{8,3}$; $\ker=0$ by §21.9.
   - $(8,5)$: $\mathbb{Z}\oplus\mathbb{Z}/2$. The cokernel is $\mathbb{Z}/2$ in the same way. $\ker$ is the kernel of a non-zero map from $\mathbb{Z}^2$ to a group of rank 1.
   - $(9,3)$: $\mathbb{Z}\oplus\mathbb{Z}/12\oplus\mathbb{Z}/2$. $\ker=\mathbb{Z}\ell'\oplus\langle u\nu'\rangle$, $\ell'=\ell$ or $\ell+\mathrm{tr}(\nu_4\eta_7)$. $\pi^{C_2}_{9,2}$ is generated by $\mathrm{tr}(\nu_4\eta_7^2)$, $\ell\eta$ and $u\nu'\eta$, with $U$ in $\{E\nu'\eta_7^2\}$, and $\mathrm{coker}=\{\nu_4\eta_7^2\}$. Let $F$ lift $u\nu'$. At 2, $4F=\mathrm{tr}(w)$, $w\in\{\eta_4,E^2\nu',4\iota_8\}\subset\{0,E\nu'\eta_7^2\}$ (§13.9 (a); the indeterminacy is $\eta_4\nu_5\eta_8=E\nu'\eta_7^2$), so $4F=0$.
2. *$S^{4,3}$.* Here $H$ goes to $S^{7,6}$, whose groups in question are stable (§9.1).
   *$U$ has no component $\nu_4\eta_7$ on $\pi^{C_2}_{8,b}(S^{4,3})$, $b=2,\dots,5$, and no component $\nu_4\eta_7^2$ on $\pi^{C_2}_{9,b}(S^{4,3})$, $b=4,5$,* because $U=0$ on the groups of $S^{7,6}$: for $b=5$ they are $\pi_2$ and $\pi_3$ of $\mathbb{RP}^5$, and the cell 0 of $\mathbb{RP}^5_+$ splits off;
   $\pi^{C_2}_{8,4}(S^{7,6})=\pi_3(P_2^5)$ is spanned by $\eta$ on the cell 2, which goes to $2\eta$, and a class of $\mathbb{RP}^3=\Sigma M\vee S^3$; $\pi^{C_2}_{9,4}(S^{7,6})=\pi_4(P_2^5)$ and $\pi^{C_2}_{8,3}(S^{7,6})=\pi_4(P_3^5)$ are 0, by $Sq^1x^3=x^4$, $Sq^2x^2=x^4$ and $Sq^2x^3=x^5$. For $b=2$ the component of $H$ in $\pi_7(S^7)$ is even, as $\nu_4-\rho\nu_4=\pm E\nu'$ has order 12.
   *A shorter proof, for $S^{4,1}$ too:* every $f\in\pi^{C_2}_{a,b}(S^{p,q})$ satisfies $\rho\circ U(f)=(-1)^bU(f)$. For $q$ odd, $\rho(\nu_4\eta_7)=\nu_4\eta_7-E\nu'\eta_7$ and $\rho(E\nu'\eta_7)=E\nu'\eta_7$, and the same after composition with $\eta_8$; as these groups have exponent 2, $U(f)$ has no component $\nu_4\eta_7$ or $\nu_4\eta_7^2$, for any $b$.
   On $\mathrm{tr}(\nu_4\eta_7)$ and $\mathrm{tr}(\nu_4\eta_7^2)$ the map $U$ is $E\nu'\eta_7$ and $E\nu'\eta_7^2$. So $\mathrm{coker}=\{\nu_4\eta_7\}$ in $\pi^{C_2}_{8,b}$ for $b=3,\dots,6$ and $\mathrm{coker}=\{\nu_4\eta_7^2\}$ in $\pi^{C_2}_{9,b}$ for $b=5,6$.
   - $(7,3)$: $\mathbb{Z}/24\oplus\mathbb{Z}/4$. As $\varphi=0$, the group is $K_3(4)$, and by the proof of §21.1 it is $\pi_3(P_0^2)=\pi_3^s\oplus\pi_3(\Sigma M)$, since the kernel $\mathrm{tr}[\iota_4,\iota_4]$ is 0: $[\iota_4,\iota_4]=\pm U\,\mathrm{tr}(\nu_4)$ on $b=2$.
   - $(8,3)$: $(\mathbb{Z}/2)^2$. $\pi^{C_2}_{7,2}=\mathbb{Z}\,\mathrm{tr}(\nu_4)\oplus\{v_0\eta\}$ with $v_0\in\pi^{C_2}_{6,2}=M(4,2)=\mathbb{Z}/4$ over $\eta_4$. The order 96 of $\pi^{C_2}_{7,3}$ is at most $24\cdot4$, and equality needs $U(v_0\eta)=0$ and $U(v_0)=0$. So $\ker=\{v_0\eta\}$, and it lifts to $v_0'\circ\eta$, of order 2.
   - $(8,4)$: $\mathbb{Z}/8\oplus\mathbb{Z}/2$. On $\pi^{C_2}_{7,3}$ the map $U$ is $(2,\pm6)$ stably (§10.3), so $\ker=\mathbb{Z}/8$, generated by $(\mp3,1)$. If $x$ is a lift, $U(8x)=8U(x)=0$, but $U\,\mathrm{tr}(\nu_4\eta_7)\ne0$; so $8x=0$.
   - $(9,5)$: $\mathbb{Z}/8\oplus\mathbb{Z}/2$. $\ker$ is the kernel in $\pi^{C_2}_{8,4}$ of a map that is not 0 on $\mathrm{tr}(\nu_4\eta_7)$, so it is $\mathbb{Z}/8$. The extension splits as before, with $\mathrm{tr}(\nu_4\eta_7^2)$.
   - $(8,5)$: $\mathbb{Z}/2$. $\ker=0$ as in the first cell of 1: $U\,\mathrm{tr}(\nu_4)=\pm[\iota_4,\iota_4]$, and the order 12 of $\pi^{C_2}_{7,5}$ forces $U(w\eta)=6E\nu'$.
   - $(8,6)$: $\mathbb{Z}/2$, $\ker=0$ by §21.10. $(9,6)$ and $(9,7)$: $\mathbb{Z}/2$, $\ker=0$, as $\pi^{C_2}_{8,5}$ and $\pi^{C_2}_{8,6}$ are generated by $\mathrm{tr}(\nu_4\eta_7)$; for $b=7$ the cokernel is that of $\pi^{C_2}_{9,6}=\{\mathrm{tr}(\nu_4\eta_7^2)\}$.
   - $(8,7)$, $n=1$: $\mathbb{Z}\oplus\mathbb{Z}/2$. $\mathrm{coker}=\mathbb{Z}/2$, as $\pi^{C_2}_{8,6}=\{\mathrm{tr}(\nu_4\eta_7)\}$; $\ker=\mathbb{Z}$, and the subgroup of order 2 is central.
3. *$S^{5,1}$ and $S^{5,2}$, $S^{5,3}$.*
   - $(5,1;10,3)$: $\mathbb{Z}\oplus\mathbb{Z}/24$. $W\in\pi^{C_2}_{9,2}$ has $U(W\eta)=\nu_5\eta_8^2$, so $\mathrm{coker}=0$. $\ker$ has index 2 in $\pi^{C_2}_{9,2}=\mathbb{Z}\oplus\mathbb{Z}/24$. The torsion generator $\ell_5$ lies over $(x,f)=(\nu_5,-E\nu')$ (§13.2). *$U(\ell_5)=0$:* $H(\ell_5)\in\pi^{C_2}_{9,2}(S^{9,2})$ has $f=H(E\nu')=0$, and $2y=UH(\ell_5)$ is torsion in $\mathbb{Z}$, so $H(\ell_5)=0$.
     So at 2, $\ell_5=E\ell_4$, where $\ell_4\in\pi^{C_2}_{8,2}(S^{4,1})$ lies over $(x,-\nu')$ with $H(x)$ odd. As in 1, $U(\ell_4)\in\{E\nu'\eta_7\}$, and $E(E\nu'\eta_7)=0$.
   - $(5,1;10,4)$: 0. $U(W\circ\eta_C)=\nu_5\eta_8^2$ and $\pi^{C_2}_{9,3}=0$.
   - $(5,1;10,5)$: $(\mathbb{Z}/2)^2$. $\mathrm{coker}=\mathbb{Z}/2$ and $\ker=\{\mathrm{tr}(\nu_5\eta_8)\}$. $\mathrm{tr}(\nu_5)\in\pi^{C_2}_{8,4}$ has $U=\nu_5+\rho\nu_5=0$, so it lifts to $w$, and $w\circ\eta$ has order 2.
   - $(5,1;11,3)$: $(\mathbb{Z}/2)^2$. $U$ is 0 on $\pi^{C_2}_{11,2}$, as $\pi_5(C_1^1)=\pi_5^s=0$. $\ker=\{\ell_5\eta\}\subset\pi^{C_2}_{10,2}$, since $U(W\eta)\ne0$. If $\ell_5'$ lifts $\ell_5$, then $\ell_5'\circ\eta$ has order 2.
   - $(5,1;11,5)$: 0. $\ker=0$. Let $L_3$ lift $\ell_5$; add $W\eta_C$ if necessary, so that it lifts to $L_4\in\pi^{C_2}_{11,4}$. Its image in $\pi_3(C_3^1)=\mathbb{Z}/24\oplus\mathbb{Z}/2$ has $\varphi=-2\nu$, so the first component is odd (§11.10). $U\colon\pi_3(C_3^1)\to\pi_6^s$ is onto, as $\pi_2(C_4^1)=0$, and it is 0 on $i\nu^2=\mathrm{tr}(\nu^2)$. So $U(L_4)=\nu_5^2$.
   - $(5,2;10,5)$: $(\mathbb{Z}/2)^2$, and $(5,2;10,6)$: $\mathbb{Z}$. $\mathrm{coker}=0$ by $h'\eta^2$ and $h'\eta_C\eta$. $\ker$ is of index 2 in $(\mathbb{Z}/2)^3$, as $U(h'\eta)=\nu_5\eta_8$, and a subgroup of finite index in $\mathbb{Z}$.
   - $(5,2;11,6)$: $\mathbb{Z}/2$. $\ker$ has index 2 in $(\mathbb{Z}/2)^2$ by $h'\eta_C\eta$. $\mathrm{coker}=0$: by §21.8 there is $L_4\in\pi^{C_2}_{10,4}$ with $\varphi(L_4)=-\nu'$; add $h'\eta^2$ if necessary ($\varphi=\eta_3^3=6\nu'$), so that it lifts to $L_5\in\pi^{C_2}_{11,5}$. Stably $\varphi(L_5)$ is $-2\nu$ or $10\nu$, which on $\pi_3(C_3^2)=\mathbb{Z}/24\oplus\mathbb{Z}/2$ is $2s+12t$;
     so $s$ is odd, and $U(L_5)=\nu_5^2$ by naturality from $C_3^1$. On $\hat\eta\eta$ the map $U$ is 0, as $\pi_5^s=0$.
   - $(5,3;10,7)$: $\mathbb{Z}$. $\mathrm{coker}=0$ by $\Sigma^\sigma h'\circ\eta_C\circ\eta\in\pi^{C_2}_{10,6}(S^{5,3})$; $\ker$ has finite index in $\mathbb{Z}$.
4. *$S^{5,4}$.* For $b=5,6,7$ the cokernel on $\pi_{10}(S^5)$ is 0 by $h\eta^2$, $h\eta_C\eta$, $h\eta_C\eta_C$.
   - $(10,5)$: $(\mathbb{Z}/2)^3$, the kernel of index 2 in $\pi^{C_2}_{9,4}=(\mathbb{Z}/2)^4$ (§3). $(10,6)$: $\mathbb{Z}\oplus\mathbb{Z}/8$, the kernel in $\pi^{C_2}_{9,5}$ by §21.15. $(10,7)$: 0, as $\pi^{C_2}_{9,6}=0$.
   - $(10,8)$: $(\mathbb{Z}/2)^2$. $\mathrm{coker}=\mathbb{Z}/2$, as $\pi^{C_2}_{10,7}=0$, and $\ker=\pi^{C_2}_{9,7}=\mathbb{Z}/2$. Both classes come from top cells and restrict to 0 on $S(4\sigma)$, so by §21.7 the group is a quotient of a group of exponent 2.
5. *$S^{6,q}$.*
   - $(6,1;12,3)$: $\mathbb{Z}/2$. $U$ is injective on $\pi^{C_2}_{11,2}=\mathbb{Z}W$ and 0 on $\pi^{C_2}_{12,2}$, as $\pi_5(C_1^1)=0$.
   - $(6,1;12,4)$: $\mathbb{Z}/24\oplus\mathbb{Z}/2$. $U\,\mathrm{tr}(\nu_6^2)=0$, so $\mathrm{coker}=\mathbb{Z}/2$, and $\ker=\pi^{C_2}_{11,3}=\mathbb{Z}/24$. The map to $\pi_3(C_3^1)=\mathbb{Z}/24\oplus\mathbb{Z}/2$ is injective: it sends $\mathrm{tr}(\nu_6^2)$ to $i\nu^2\ne0$, and $\pi^{C_2}_{11,3}\cong\pi_3(C_2^1)$. The orders agree.
   - $(6,1;12,5)$: 0. $U$ is injective on $\pi^{C_2}_{11,4}=\mathbb{Z}$, and $U$ of a generator of $\pi^{C_2}_{12,4}$ is $\nu_6^2$, as for $L_4$ in 3.
   - $(6,2;12,5)$: $\mathbb{Z}\oplus\mathbb{Z}/24\oplus\mathbb{Z}/2$, the kernel in §21.11, where $U(W)=\pm[\iota_6,\iota_6]$. $\mathrm{coker}=0$ by $h'\circ\nu$, $\nu\colon S^{12,4}\to S^{9,4}$ in trivial coordinates.
   - $(6,2;12,6)$ and $(6,3;12,7)$: $\mathbb{Z}/2$. $\mathrm{coker}=0$ by the suspensions $\Sigma L_5$ and $\Sigma^\sigma L_5$. $\ker$ is $\pi^{C_2}_{11,5}(S^{6,2})=\mathbb{Z}/2$, and the torsion of $\pi^{C_2}_{11,6}(S^{6,3})=\mathbb{Z}W\oplus\mathbb{Z}/2$.
   - $(6,3;12,5)$: $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. $U$ is 0 on $\pi^{C_2}_{12,4}$: stably this is $\pi_5(\mathbb{RP}^2_+)=\{\tilde\eta\eta^2\}$, and $U(\tilde\eta)\in\pi_4^s=0$. So $\mathrm{coker}=\mathbb{Z}/2$, and $\ker\cong(\mathbb{Z}/2)^3$ by §21.12. The map to $\pi_7(S^3)\oplus\pi_4(C_2^3)$ is injective, as $\mathrm{tr}(\nu_6^2)$ goes to $\nu^2$ on the cell $-2$, which is twice a generator (§11.3). Both groups have order 16.
   - $(6,4;12,7)$: $\mathbb{Z}\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$, the kernel in §21.16, where $U(W^t)=\pm[\iota_6,\iota_6]$. $\mathrm{coker}=0$ by $h\circ\Sigma h'\colon S^{12,6}\to S^{9,4}\to S^{6,4}$.

## 23. How §§21 and 22 were tested

- The ranks agree with the rational cohomology of $\mathbb{RP}^{b-1}$, and in all 64 cells the 3-primary orders with the splitting of §16.6; for even $p$ the reflection acts on $\pi_i(S^p)\cong\pi_{i-1}(S^{p-1})\oplus\pi_i(S^{2p-1})$ at 3 by $-1$ and $1$.
- The orders fit the exact sequence of one sign coordinate, up and down, wherever the neighbours are known and finite.
- The twisted form of the Λ-algebra of §20, for $S^{p,q}$ with $p\ge4$, gives the same rank in all 64 cells, and the same 2-primary order in the finite ones except three, where it gives more: $(5,1;11,3)$ (8, not 4), $(4,3;9,5)$ (64, not 16) and $(4,3;9,7)$ (4, not 2). The exact sequence excludes those orders:
  they would need $U=0$ on $\pi^{C_2}_{10,2}(S^{5,1})$, $\pi^{C_2}_{8,4}(S^{4,3})$ and $\pi^{C_2}_{8,6}(S^{4,3})$, but $U(W\eta)=\nu_5\eta_8^2$ and $U\,\mathrm{tr}(\nu_4\eta_7)=E\nu'\eta_7$.
  For odd $q$ this form also gives more than the proved groups in some cells of $S^{3,1}$ and $S^{3,3}$. We have not proved that it computes these groups; it is a check on arithmetic, not an argument.
- §21.15 is the only place with a cohomology operation on the target. For $S^{5,4}$ the same count of $\beta$ gives $T=0$ for $b=5,6$ and $T\ne0$ for $b=7,8$, in agreement with §21.4 to §21.7, which do not use it.

- *Second reading.* A second reader derived the 64 groups without the proofs, from §13.1 one sign coordinate at a time, starting from $b\le q$. 62 came out as here. For $(4,3;9,5)$ the order 16 came out, but not the extension; the argument in §22.2 settles it. For $(4,1;7,5)$ the reader first had $\mathbb{Z}/4$: the 3-primary part was lost, which §16.6 gives as $\mathbb{Z}/3$.
  The reading added the second proofs in §§21.8, 21.15 and 22.2. Both readings use the groups $\pi_m(C_d^q)$ of §11 and Toda's Chapter V.
- The vanishing of $T$ that §21.3 derives from $W^t$ has other proofs: for $S^{4,1}$ and $S^{4,3}$, $U\,\mathrm{tr}(\nu_4)=\nu_4+\rho\nu_4=\pm[\iota_4,\iota_4]$ with $b=4$; for $(5,3;9,6)$, $U(C\circ\eta)=\nu_5\eta_8$ with $C\in\pi^{C_2}_{8,5}$ and $U(C)$ an odd multiple of $\nu_5$ at 2 (the 1-cell of $C_2^3$ is attached to the cell $-3$ by $\nu$).
  For $(5,2;9,6)$ and $(5,4;9,6)$: a class of $K_6(4)(Q'X)$ whose restriction to $b=1$ has degree $2$ mod 4 in $\pi_5(S^5)$ has $Sq^1\tilde u=v$ in the notation of §21.15, and the Adem relations for $Sq^2Sq^2$, $Sq^2Sq^3$, $Sq^1Sq^4$ and $Sq^6=Sq^2Sq^4+Sq^5Sq^1$ give $Sq^6\tilde u=x^5v\ne0$; so it is not unstable, and $U\ne0$ on its restriction to $b=5$.

*Open:* in the window with $p\le6$, $b\ge q$ and $a-b\ge2$ no cell is left (§§24 and 26). For $p=7,8$ see the end of §25.

## 24. The last extensions in the first degree

Notation of §§21 and 22; everything at 2, as the 3-primary parts are clear from §13.1.

1. *Rotating a class.* Let $b\ge3$. $S^{b\sigma}/S^{(b-2)\sigma}=S^{(b-2)\sigma}\wedge\Sigma S(2\sigma)_+$, so there is a map $B\to G_b(n)$ from $B=[S^{n+1+(b-2)\sigma}\wedge S(2\sigma)_+,S^{p,q}]^G$; the restriction $G_{b-2}(n+1)\to B$ followed by it is 0. Let $q$ and $b$ be odd and $\alpha\in\pi_{n+b-2}(S^{p-1})$. Write one sign coordinate of source and target aside and turn the others in pairs by $\lambda(v)$, $v\in S(2\sigma)$:
   $R(\alpha)=(v\mapsto(\lambda(v)\,\alpha\,\lambda(v)^{-1})\wedge\sigma)\in B$. $R$ is a homomorphism. Its image $w$ in $G_b(n)$ restricts to $\mathrm{tr}(E\alpha)\in G_{b-1}(n)$.
2. *Lemma.* In $B$, $\mathrm{tr}(E\alpha)|=2R(\alpha)+t$, where $t$ is on the free cell of the top dimension and
   $$t=\bigl(1+\tfrac{b-3}2\bigr)\,E\alpha\circ\eta+\tfrac{q-1}2\,\eta\circ E^2\alpha .$$
   *Proof.* Over $\mathbb{RP}^1=S(2\sigma)/G$ the transfer $\mathrm{tr}(\iota)|$ is the framed double cover $S(2\sigma)\to\mathbb{RP}^1$. It is $2+\eta$ in $\pi^0(\mathbb{RP}^1_+)$, as the loop of the transposition in $\Sigma_2$ is $\eta$. On the cover $v$ runs once around the circle, so each pair turned in the source adds $E\alpha\circ\eta$ and each pair turned in the target adds $\eta\circ E^2\alpha$ (§13.3). The exchange of the two sheets happens in the coordinates of the source, so it gives $E\alpha\circ\eta$ and not $\eta\circ E^2\alpha$; for $\alpha=\nu_4$ the two differ. ∎
   In the same way $U(w)=\frac{b-3}2E\alpha\circ\eta+\frac{q-1}2\eta\circ E^2\alpha$, from the top cell of $S^2\to\Sigma S(2\sigma)_+$.
   *Checks.* For $\alpha=\eta$ this is the cell structure of $P_{q-b}^{q-b+2}$: $t$ is $\eta^2$ if and only if $Sq^2x^{q-b}\ne0$, and $U(w)$ if and only if $Sq^2x^{q-b-1}\neq0$. The same count for $q=2$, $b=4$ gives $2R(\nu_5)=0$ as in §21.8, and $U(R(\nu_5))\ne0$, so $T=0$ for $(5,2;9,5)$ as in §21.3.
   For $p=5$, $\alpha=\nu_4$: $E\alpha\circ\eta=\nu_5\eta_8$ and $\eta_5\nu_6=0$. So $2w=\mathrm{tr}(\nu_5\eta_8)$ for $b=3$, and $2w=0$ for $b=5$; $U(w)=0$ for $b=3$, and $U(w)=\nu_5\eta_8$ for $b=5$.
3. *$(5,1;9,5)$: $\mathbb{Z}\oplus(\mathbb{Z}/2)^2$.* $U=0$ on $G_4(5)=\{\mathrm{tr}(\nu_5\eta_8)\}$, so $T=\mathbb{Z}/2$. The kernel of $U$ on $G_4(4)=\mathbb{Z}\oplus\{\mathrm{tr}(\nu_5)\}$ is of this form too. $w$ lifts $\mathrm{tr}(\nu_5)$ and has order 2.
4. *$(5,3;9,3)$: $\mathbb{Z}/12\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$.* By §2 it is $\pi_6(S^2)\oplus K_3(6)$. $T\ne0$: $G_2(7)$ is generated by $\pi_7(S^2)=\{\eta_2\nu'\eta_6\}$, where $U$ is $E^2$ followed by the inclusion $S^4\subset S^5$, so 0, by $\mathrm{tr}(\nu_5\eta_8)$, where $U=0$, and by $e\circ\eta^2$ with $e\in G_2(5)$ over $\eta_5$, as $12\nu_5=\eta_5^3$; $U(e)\in\{\eta_5^2\}$ and $\eta_5^4=0$.
   $K_3(6)/T=\pi_4(P_0^2)=\pi_3(M)=(\mathbb{Z}/2)^2$, spanned by $\mathrm{tr}(\nu_5)$ and $\tilde\eta\eta$. The first lifts to $w$ with $2w\ne0$ in $T$; the second to $v\circ\eta$, of order 2, $v\in G_3(5)$ over $\tilde\eta$.
5. *$(5,3;9,4)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$.* On $G_3(6)$, $U$ is $E^3(\eta_2\nu')=\eta_5\circ2\nu_6=0$, $U(v)\eta\in\{6\nu_5\eta_8\}=0$ and $U(w)=0$; so $T=\mathbb{Z}/2$. On $G_3(5)=\mathbb{Z}/24\oplus\mathbb{Z}/4\oplus\{\eta_2^3\}$, $U=(2,\pm6,12)\nu_5$, with kernel $\mathbb{Z}/8\oplus\mathbb{Z}/2$, generated by $(\mp3,1,0)$ and an element of order 2 with $\varphi=\eta_2^3$.
   The first lifts to $\Sigma c$, with $c\in\pi^{C_2}_{8,4}(S^{4,3})$ of order 8 (§22.2); the second to $k\circ\eta^2$, $k\in\pi^{C_2}_{7,4}(S^{5,3})$ with $\varphi(k)=\eta_2$ (§10.3).
6. *$(5,3;9,5)$: $(\mathbb{Z}/2)^3$.* $U$ is 0 on $G_4(5)$: $U(\Sigma c)=E\,U(c)\in\{E^2\nu'\eta_8\}=0$, $U(k)\eta^2\in\{\eta_5^4\}=0$. So $T=\mathbb{Z}/2$. $G_4(4)$ has order 8 and is generated by $\mathrm{tr}(\nu_5)$, by $j=\eta^2$ on the cell 0 and by $k\eta$. We may choose $U(k)=0$, because $U$ of $\eta$ on the cell 0 is $\eta_5^2$ ($Sq^2x^{-2}=x^0$). Then $U(j)=\eta_5^3\neq0$, and the kernel is $\{\mathrm{tr}(\nu_5),k\eta\}$. Lifts of order 2: $w$, and $k'\circ\eta$, where $k'\in\pi^{C_2}_{8,5}(S^{5,3})$ lifts $k$.
7. *$(5,3;10,6)$: $(\mathbb{Z}/2)^2$.* $T=0$ in $G_6(3)$ (§21.3), so $U$ is onto on $G_5(4)=(\mathbb{Z}/2)^3$, with kernel $(\mathbb{Z}/2)^2$. If $U(x)=\nu_5\eta_8$, then $U(x\eta)=\nu_5\eta_8^2$, and the cokernel is 0.
8. *$(6,3;11,5)$: $\mathbb{Z}/24\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$.* $U$ takes the even values on $G_4(7)$ (§21.12), so $T=\mathbb{Z}/2$; and $\pi_{10}(S^6)=0$, so the quotient is $G_4(6)=\pi_3(C_1^3)=\mathbb{Z}/24\oplus\mathbb{Z}/4$, with generators $s$, $t$. It splits off at 2 if $s$, $t$ have lifts $s'$, $t'$ with $8s'=0$ and $4t'=0$.
   $U(\Sigma c)=0$ by 6, so $\Sigma c$ lifts to $x\in\pi^{C_2}_{10,5}(S^{5,3})$, and $8x\in\{\mathrm{tr}(\nu_5\eta_8^2)\}$ goes to 0 on $S^{6,3}$, as $\pi_{11}(S^6)$ has no torsion. $\Sigma x=\mp3s'+t'$ modulo $T$; so $0=8\Sigma x=8s'$, since $8t'\in2T=0$.
   As in 6 there is $k_6'\in\pi^{C_2}_{9,5}(S^{6,3})$ with $\varphi=\eta_3$ and $\pm1$ on the cell 1. $k_6'\circ\eta^2$ has order 2 and lies over $2t+12\epsilon s$. Twice it is $0=4t'+24\epsilon s'=4t'$.

*Tests:* those of §23 for the ranks, the 3-primary orders and the exact sequence. A second instance of Claude worked out the six groups again, by the same exact sequence, and derived the lemma of steps 1 and 2 again (2026-12-27); nobody has refereed them.

## 25. Targets $S^7$ and $S^8$: eleven cells with $\pi_7^s$

Notation of §§21 and 22. $\pi_{13}(S^7)=\{\nu_7^2\}=\mathbb{Z}/2$, $\pi_{14}(S^7)=\mathbb{Z}/120$, generated by $\sigma'$ at 2, with $H(\sigma')=\eta_{13}$ and $\sigma'\mapsto2\sigma$, so $\pi_{14}(S^7)\to\pi_7^s=\mathbb{Z}/240$ is injective; $\pi_{15}(S^8)=\mathbb{Z}\sigma_8\oplus\mathbb{Z}/120\,E\sigma'$, $[\iota_8,\iota_8]=\pm(2\sigma_8-E\sigma')$ (Toda, Lemma 5.14, Proposition 5.15, (5.16)).

1. *The octonions.* Let $\tau$ be the automorphism of $\mathbb{O}=\mathbb{H}\oplus\mathbb{H}\ell$ that is $-1$ on $\mathbb{H}\ell$. It makes the Hopf map $h(x,y)=(|x|^2-|y|^2,2x\bar y)$ a $G$-fibration $S^{7,4}\to S^{15,8}\to S^{8,4}$. As in §14.2, for $a-b\ge2$
   $$\pi^{C_2}_{a,b}(S^{8,4})\cong\pi^{C_2}_{a,b}(S^{15,8})\oplus\pi^{C_2}_{a-1,b}(S^{7,4}).$$
2. *$\pi^{C_2}_{a,b}(S^{7,3})\cong\pi^{C_2}_{a,b+1}(S^{7,4})$ for $a-b\ge2$.* $S^{8,4}=S^\sigma\wedge S^{7,3}$. Let $\theta\colon\Omega S^{7,3}\to\Omega\Omega^\sigma S^{8,4}\to\Omega^\sigma S^{7,4}$ be the suspension followed by the boundary of the fibration. The underlying map is an equivalence, as $\Omega S^8\to S^7$ has the section $E$.
   On fixed points it is a map $\Omega S^4\to\mathrm{fib}(S^3\to S^7)$ over $S^3$, where $\Omega S^4\to S^3$ is the boundary of $h^G=\nu_4$; both fibres are $\Omega S^7$. The degree on them is the degree of the map $S^8\to S^8$ glued from two extensions of $\nu_4\colon S^7\to S^4$ over a disc $D^8$:
   the cone in the coordinate $\sigma$, with image in an $S^5$, and $h$ on the points $(a+t\ell,b)$, $a,b\in\mathbb{H}$, $t\ge0$. A general point $(r,2(u+w\ell))$ with $w\ne0$ has one inverse image under the second: $B=|b|^2$ is given by $r=1-2B$, then $t=|w|/|b|$, and $b$ and $a$ follow. So the degree is $\pm1$. $H^*(\Omega S^7;\mathbb{Z})$ is a divided power algebra without torsion, so a map $\Omega S^7\to\Omega S^7$ that is bijective on $H^6$ is an equivalence; hence $\theta$ is a $G$-equivalence.
3. *Stable groups.* $C_3^q$ and $C_4^q$ as in §11. Let $N^q\subset C_4^q$ consist of the cells $-3,-2,1,\dots,q-1$, $q\leq3$: the cells $1$, $2$ are attached to $\Sigma^{-3}M$ and the 1-cell, and $C_4^q=(S^{-4}\vee N^q)\cup e^0$. $\langle\nu,2\nu,4\rangle\subset4\pi_7^s$ at 2: the Massey product $\langle h_2,h_0h_2,h_0^2\rangle$ has filtration at least 4, so the bracket contains a multiple of $8\sigma$, and its indeterminacy is $4\pi_7^s$. At 3 the group $\pi_*(C_4^1)$ splits as in §16.6.
   - $\pi_4(C_3^1)=\pi_7(M)=(\mathbb{Z}/2)^2$, spanned by $i\sigma$ and a lift of $\nu^2$; twice the lift is $i\nu^2\eta=0$.
   - $\pi_4(C_3^2)=(\mathbb{Z}/2)^2\oplus\mathbb{Z}/12$: the 1-cell is attached by $i\nu$, and $\nu\mapsto i\nu^2\ne0$, so $2\nu$ on it has a lift; four times the lift is in $i\langle\nu,2\nu,4\rangle=0$ at 2.
   - $\pi_3(C_4^1)=\mathbb{Z}/240\oplus\mathbb{Z}/12\oplus\mathbb{Z}/2$, with generators $s$ ($\sigma$ on the cell $-4$), $y$ ($2\nu$ on the 0-cell; $\nu$ does not lift, as $\nu\cdot\nu\ne0$) and $i\nu^2$. At 2, $4y\in\langle\nu,2\nu,4\rangle\subset4\langle s\rangle$ on the cell $-4$, and 0 in $\pi_6(M)$, because the image of $y$ in $\pi_3(C_3^1)=\mathbb{Z}/24\oplus\mathbb{Z}/2$ is twice an element of order 8. So $y$ can be chosen of order 4 at 2.
   - $\pi_3(C_4^2)=\mathbb{Z}/240\oplus\mathbb{Z}/12\oplus\mathbb{Z}/2$: now $i\nu^2=0$, and $\hat\eta\eta$ is new. $\pi_3(C_4^3)=\mathbb{Z}/240\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$: $2\zeta=\hat\eta\eta$ as in $C_3^3$; $\zeta\in\pi_3(N^3)$, which is the kernel $\mathbb{Z}/4$ of the map from $\pi_3(C_3^3)$ onto $\pi_3^s$ on the 0-cell.
   - *$U=0$ on $\pi_4(C_3^q)$, $q\le3$,* since $\pi_4^s=0$ on the 0-cell, so $\pi_4(N^q)\to\pi_4(C_3^q)$ is onto, and the cell $-4$ is not attached to $N^q$.
4. *Underlying classes on $S^7$.* $\rho\circ x=(-1)^qx$ on $\pi_*(S^7)$, as $S^7$ is an H-space. So $U\,\mathrm{tr}(x)=(1+(-1)^{b+q})x$. At 2, $\nu_7^2$ is $U$ of the lifts of $\nu$ on the 0-cell ($\pi_3(C_3^q)$, $q\leq3$) by $Sq^4x^{-4}=x^0$, and $U$ is 0 on the summands $i\nu^2$, $\hat\eta\eta$, $\zeta$.
5. *$(7,1;14,4)$: $\mathbb{Z}/2$.* $\mathrm{coker}$: $U\,\mathrm{tr}(x)=2x$ on $b=3$, so only $\sigma'$ modulo 2 is left. $W=[\iota,\iota]\in\pi^{C_2}_{13,2}(S^{7,1})$ has $U(W)=[\iota_7,\iota_7]=0$, so it lifts to $z\in\pi^{C_2}_{14,3}$ with $\varphi(z)=[\iota_6,\iota_6]$. James's map for $S^{7,1}=\Sigma S^{6,1}$ sends $z$ to $\pi^{C_2}_{14,3}(S^{13,2})=\pi_0(C_1^2)=\mathbb{Z}$, where $\varphi$ is 2 on a generator.
   As $H[\iota_6,\iota_6]=\pm2$, $H(z)$ is a generator, and its underlying class is $\eta_{13}$ ($Sq^2x^{-2}=x^0$). So $U(z)$ is an odd multiple of $\sigma'$ and $\mathrm{coker}=0$. $\ker=\pi^{C_2}_{13,3}(S^{7,1})=\{\mathrm{tr}(\nu_7^2)\}$.
6. *$(7,1;14,5)$ and $(7,2;14,6)$: $\mathbb{Z}/120\oplus\mathbb{Z}/12\oplus\mathbb{Z}/2$.* By 3, and as $\pi_{14}(S^7)\to\pi_7^s$ is injective, $U=0$ on the groups with $a=14$ and one sign coordinate less; so $\mathrm{coker}=\mathbb{Z}/120$. $\ker$ has index 2 in $\mathbb{Z}/24\oplus\mathbb{Z}/2$ and is $\mathbb{Z}/12\oplus\mathbb{Z}/2$.
   The group maps injectively to $\pi_3(C_4^q)$, with $\mathrm{tr}(\sigma')\mapsto2s$ and with an image of index 2. *The image is $\langle2s\rangle\oplus\langle y\rangle\oplus\mathbb{Z}/2$:* let $f$ be in the group. $H(f)$ lies in $\pi^{C_2}_{14,5}(S^{13,2})=\{\mathrm{tr}(\eta)\}$ or $\pi^{C_2}_{14,6}(S^{13,4})=0$, so $U(H(f))=0$ and $U(f)$ is an even multiple of $\sigma'$: stably $U(f)\in4\pi_7^s$ at 2.
   But $U(s)=2\sigma$, and $U$ of an element of order at most 4 is in $4\pi_7^s$. So $f$ has an even coordinate at $s$.
7. *$(7,3;14,7)$, $(7,4;14,8)$: $\mathbb{Z}\oplus\mathbb{Z}/120\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$.* By 2 it is one group; take the first, $n=7$, $r=4$. As in 6, $\mathrm{coker}=\mathbb{Z}/120$: $U$ of a class with an unstable fixed point map is computed stably too, as $\pi_{14}(S^7)\to\pi_7^s$ is injective. And the group maps injectively to $P=\pi_7(S^4)\times_{\pi_3^s}\pi_3(C_4^3)$ with an image of index 2.
   At 2, $\varphi$ is $4\nu$ on $y$ and $\pm6\nu$ on $\zeta$ (§10.3), and $\pi_7(S^4)\to\pi_3^s$ has the kernel $\langle[\iota_4,\iota_4]\rangle$ and maps $E\nu'$ to $2\nu$. So $P=\mathbb{Z}\oplus\mathbb{Z}/240\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$, the first summand generated by $([\iota_4,\iota_4],0)$.
   A torsion element $f$ has $H(f)=0$ in $\pi^{C_2}_{14,7}(S^{13,6})=\pi_0(C_1^6)=\mathbb{Z}$; so its coordinate at $s$ is even as in 6. The torsion subgroup thus has index 2 in that of $P$ and is $\mathbb{Z}/120\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$.
8. *$(8,4;15,8)$: $\mathbb{Z}^3\oplus\mathbb{Z}/120\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$,* by 1, as $\pi^{C_2}_{15,8}(S^{15,8})=\mathbb{Z}^2$.
9. *$S^{8,q}$, $T=0$.* Here $a=15=2p-1$, and §21.1 applies; $E=0$, as $\pi_4^s=\pi_5^s=0$. For odd $q$ and even $b-1$, $U\,\mathrm{tr}(\sigma_8)=\sigma_8+\rho\sigma_8=\pm[\iota_8,\iota_8]$, so $T=0$; for $(8,2;15,5)$ see §21.3. In the three cells $\pi_n(S^r)\cong\pi^s_m$, so the group is $\pi_m(C_d^q)$:
   $(8,1;15,5)$: $\mathbb{Z}/240\oplus\mathbb{Z}/12\oplus\mathbb{Z}/2$. $(8,3;15,7)$: $\mathbb{Z}/240\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$. $(8,2;15,5)$: $\mathbb{Z}/12\oplus(\mathbb{Z}/2)^2$.
10. *$(8,1;15,4)$: $\mathbb{Z}\oplus\mathbb{Z}/2$.* $\pi^{C_2}_{15,3}(S^{8,1})$ comes from the free cell of the top dimension, and $U\,\mathrm{tr}(\sigma_8)=\sigma_8-\rho\sigma_8=\pm E\sigma'$. So $\mathrm{coker}=\mathbb{Z}\sigma_8$. $\ker=\{\mathrm{tr}(\nu_8^2)\}$ lifts to the suspension of the element of order 2 in 5.
11. *$(8,2;15,6)$: $\mathbb{Z}\oplus\mathbb{Z}/120\oplus\mathbb{Z}/12\oplus\mathbb{Z}/2$.* $U=0$ on $\pi^{C_2}_{15,5}(S^{8,2})$: its values are torsion, as $\rho U(f)=-U(f)$ and $\rho\simeq\mathrm{id}$, and stably 0 by 3; and $\pi_{15}(S^8)$ has no torsion that is stably 0. So $\mathrm{coker}=\mathbb{Z}\oplus\mathbb{Z}/120$. $\ker=\mathbb{Z}/12\oplus\mathbb{Z}/2$ is the suspension of $\ker$ in 6, where it lifts to a direct summand.

*Tests.* 2 agrees with all pairs of cells of $S^{7,3}$ and $S^{7,4}$ that were known before, and 1 with the known cells of $S^{8,4}$ (`tests/test_c2_unstable_groups.py`).

A second reader (a fresh instance of Claude) worked out the groups before reading, checked every step and the 2-primary stable groups with a minimal resolution of its own, and found no wrong value; the reading added the cohomology of $\Omega S^7$ in 2. It first missed the class $z$ in 5, without which the group would be $(\mathbb{Z}/2)^2$. Nobody has refereed this section.

*Open*, with what is missing:
- $(7,2;14,5)$ has order 96, an extension of $\mathbb{Z}/12\oplus(\mathbb{Z}/2)^2$ by $\{\mathrm{tr}(\sigma')\}$. Missing is twice a lift of the Whitehead square $W\in\pi^{C_2}_{13,4}(S^{7,2})$: $0$ or $\mathrm{tr}(\sigma')$.
- $(7,3;14,6)$, $(7,4;14,7)$ and $(8,4;15,7)$ need one group, by 1 and 2. $(7,3;15,7)$, $(7,4;15,8)$ and $(8,4;16,8)$ need one more. $(8,3;15,6)$ has the summand $\nu_5\eta_8$ on the fixed points, with the same question as $(7,2;14,5)$.
- $(7,1;15,5)$, $(7,2;15,6)$ and the cells of $S^{8,q}$, $q\le3$, with $a=16$ need $\pi_4(C_4^q)$ with $U$ on $\pi_8^s$, and the elements of $\pi_{15}(S^7)$ that are not stable.

## 26. The rest of the window for $4\le p\le6$: 55 cells

Notation of §§21, 22 and 25; $G_b(n)$ is also written $(a,b)$, $a=n+b$. Everything is at 2, except in 1. "ker" and "coker" are those of §13.1, "stable" means the image in $\pi_m(C_d^q)$, and $x[i]$ is $x$ on the cell $i$.
Toda, Propositions 5.8, 5.9, 5.11 and 5.15 and Theorem 7.1 (pp. 43, 44, 46, 50, 61), at 2: $\pi_{10}(S^4)=\{\nu_4^2\}=\mathbb{Z}/8$, $\pi_{11}(S^4)=0$, $\pi_{12}(S^4)=\{E\varepsilon_3\}$; $\pi_{11}(S^5)=\{\nu_5^2\}$, $\pi_{12}(S^5)=\{\sigma'''\}$, $\pi_{13}(S^5)=\{\varepsilon_5\}$, all $\mathbb{Z}/2$; $\pi_{10}(S^6)=0$, $\pi_{11}(S^6)=\mathbb{Z}[\iota_6,\iota_6]$, $\pi_{12}(S^6)=\{\nu_6^2\}=\mathbb{Z}/2$, $\pi_{13}(S^6)=\{\sigma''\}=\mathbb{Z}/4$, $\pi_{14}(S^6)=\{\bar\nu_6\}\oplus\{\varepsilon_6\}=\mathbb{Z}/8\oplus\mathbb{Z}/2$.
$E\sigma'''=2\sigma''$; $\sigma'''$, $\sigma''$ are $8\sigma$, $4\sigma$ stably; $H(\sigma''')=4\nu_9$, $H(\sigma'')=\eta_{11}^2$, $H(\bar\nu_6)\equiv\nu_{11}$ mod $2\nu_{11}$, $2\bar\nu_6=\pm[\iota_6,\iota_6]\circ\nu_{11}$ (Lemmas 5.13, 5.14 and 6.2, pp. 48, 49, 53).

### Tools

1. *Odd primes.* §16.6, with $\pi_n(S^r)$ as a further summand, gives the odd parts and the ranks.
   The summand splits off for $r,n\ge2$ and odd $\ell$ (for $r\le1$ it is 0): the connecting maps $\pi_j(S^r)\to[\Sigma^jS(b\sigma)_+,X]^G$, $j=n,n+1$, factor through the inclusion $S^r\subset S^p$, which is null for $q\ge1$, and at $\ell$ equivariant classes on a free source are determined by the underlying ones. So $\varphi$ is onto, and its kernel is the group of §16.6.
   For $n=r$ this gives $f\colon S^{r+b\sigma}\to S^{p,q}$ with $\varphi(f)$ of degree prime to $\ell$, and $x\mapsto f\circ\Sigma^{b\sigma}x$ is a section of $\varphi$ up to an automorphism of $\pi_n(S^r)_{(\ell)}$. All 636 known cells with $4\le p\le8$, $q\ge1$, $a-b\ge2$ agree with this.
2. *Two Hopf maps.*
   (a) James's $H\colon\Omega S^{p,q}\to\Omega S^{2p-1,2q}$ is a $G$-map. At 2, $S^{p-1,q}\to\Omega S^{p,q}\to\Omega S^{2p-1,2q}$ is a fibration, on the underlying spaces and on the fixed points (for $r=1$ in positive degrees). So there is a long exact sequence with $E$, $H$, $P$, and $P(E^2y)=[\iota,\iota]\circ y$.
   (b) For $A=S^{p-1,q-1}$ with connected fixed points there is a $G$-map $H^\sigma\colon\Omega^\sigma S^{p,q}\to\Omega^{1+\sigma}\Sigma S^{2p-1,p}$ with the underlying map $\pm EH$. Points of $\sigma$ with labels in $A$ are a model of the source. Send a configuration to its pairs $x<y$, placed at $(\frac{x+y}2,y-x)\in\sigma\oplus1$, with the label in $A\wedge A$. The generator interchanges $x$ and $y$, so it acts on $A\wedge A$ also by the interchange of the factors, and $\Sigma^\sigma(A\wedge A)=S^{2p-1,p}$.
   Here $H^\sigma E^\sigma=0$, and at 2, for homotopy in the degrees $(a,b)$ of the last term with $a-b\le2p-4$ and $a\le4p-4$, $A\to\Omega^\sigma S^{p,q}\to\Omega^\sigma S^{2p-1,p}$ is exact as in (a) (in this range the target desuspends), with $P^\sigma(E^{1+\sigma}y)=W^t\circ y$, $W^t$ as in §21.3.
   Both maps commute with $U$ and $\mathrm{tr}$.
3. *Transfers.* $U\,\mathrm{tr}(x)=x+(-1)^b\rho x$. For even $q$, $\rho x=x$. For odd $q$, $\rho x=-x+[\iota,\iota]\circ H(x)$: this is $x$ if $2x=0$ in the groups above; $\rho\nu_4^2=\nu_4^2$; $\rho\sigma''=-\sigma''$, as $[\iota_6,\iota_6]\circ\eta_{11}^2=0$; $\rho\bar\nu_6=\bar\nu_6$ or $-3\bar\nu_6$.
4. *Stable values of $U$.* On $\pi_m(C_d^q)$, $U$ is the attaching map of the cell $-d-1$.
   - $U(\nu[0])=\nu^2$ for $d=3$, and $U(\nu[1])=\nu^2$ for $d=2$ ($Sq^4x^{-4}=x^0$, $Sq^4x^{-3}=x^1$).
   - $U=0$ on $\pi_4(C_3^q)$ (§25.3; the cell 3 splits off).
   - *$U=0$ on $\pi_5(C_3^q)$.* The cell $-4$ is not attached to $-3$, $-2$, and only by $\nu$ to $0$; $\pi_5^s=\pi_4^s=0$ on the cells 0 and 1. The quotient $C_4^3/P_{-3}^{-2}$ is $(S^{-4}\cup_\nu e^0)\vee\Sigma M$, as $Sq^2x^0=0$; so nothing comes from the cell 2, and the cell 3 splits off.
   - So for $d=4$, $m=4$ there is a map $\chi\colon G\to\pi_4(S^{-4}\cup_\nu e^0)=\pi_8^s=(\mathbb{Z}/2)^2$ with $\chi(\mathrm{tr}\,x)=x$.
   - $\pi_5(C_1^1)=\pi_5(C_1^2)=0$; on $\pi_5(C_1^3)$ and $\pi_5(C_1^4)$, $U=0$: these are spanned by $\tilde\eta\eta^2$ and $\eta^2[3]$, and $U(\tilde\eta)$, $U(\iota[3])$ are in $\pi_4^s=0$.
5. *Lemma.* Let $M\in G_b(n)$, $U(M)=\nu_5\eta_8$ on $S^{5,q}$. Then $M\circ\eta^2$ lifts to $\hat M\in G_{b+1}(n+2)$, and $U(\hat M)=\sigma'''$ if $b+1+q$ is even.
   Proof: $U(M\eta^2)=\nu_5\circ4\nu_8=0$. The stable class of $M$ lifts to $\hat M_s$, since $\pi_4^s=0$; as $\pi_5^s=0$, this lift and the stable null-homotopy of $\nu\eta$ are unique. $\hat M-\hat M_s\eta^2$ is $x$ on the new cell, where $x$ is glued from an unstable null-homotopy of $\nu_5\eta_8\circ\eta_9^2$ and $\eta^2$ times a stable one of $\nu\eta$. Another choice changes $x$ by a multiple of $8\sigma$. So $x$ depends only on $\nu_5\eta_8$, not on $q$, $b$, $M$. $U(\hat M_s)\in\pi_5^s=0$, so $U(\hat M)=2x$ stably.
   $x\equiv4\sigma$ mod $8\sigma$: take $S^{5,1}$, $M=W$, $b=2$. By 10 below, which does not use this lemma, $U(\hat W)=\sigma'''$. ∎
   *Second proof:* $\pi_{12}(QS^5,S^5)=\pi_7^s/8\sigma\cong\pi_7(P_5^\infty)=\mathbb{Z}/8$ at 2, and $\nu_5\eta_8=[\iota_5,\iota_5]$ is the boundary of the bottom class. So $x$ goes to $\eta^2[5]$, which is 4 times a generator.
6. *Lemma.* In $\pi_3(C_4^q)$ let $s=\sigma[-4]$ and let $y$ be the class of order 4 over $2\nu[0]$ (§25.3). Then $U(s)=2\sigma$ and $U(y)\equiv4\sigma$ mod $8\sigma$ (proof in 11). $U(\zeta)\in4\pi_7^s$, and $U(\hat\eta\eta)=0$.
7. *$\{\nu_5,2\nu_8,4\iota_{11}\}=\sigma'''$.* The bracket has no indeterminacy, and $H$ of it is $\Delta^{-1}(2\nu_4^2)\circ4\iota=4\nu_9$.

### $S^{4,1}$

8. $\nu_4-\rho\nu_4=\pm E\nu'$ and $E\nu'\circ\nu_7=0$. $u$, $\ell$, $\ell'$ are as in §22.1.
   - $(9,4)$, $(9,5)$: $\mathbb{Z}/2$. As for $a=8$: $\mathrm{coker}=\{\nu_4\eta_7^2\}$ by $U\,\mathrm{tr}(\nu_4\eta_7^2)=E\nu'\eta_7^2$, and $U\ne0$ on $\{\mathrm{tr}(\nu_4\eta_7)\}$.
   - $(10,3)$: $(\mathbb{Z}/2)^3$. $\pi^{C_2}_{10,2}$ is generated by $\mathrm{tr}(\nu_4^2)$, $\ell\eta^2$, $u\nu'\eta^2$, on which $U$ is $2\nu_4^2$, 0, 0. $\ker=\{\ell'\eta,u\nu'\eta\}$. $\ell'$ and $u\nu'$ lift to $\ell_3$ and $F$ in $(9,3)$, and $\ell_3\eta$, $F\eta$ have order 2.
   - $(10,4)$: $\mathbb{Z}\oplus\mathbb{Z}/8\oplus\mathbb{Z}/4$. $U=0$ on $(10,3)$, as $U(\ell_3),U(F)\in\{E\nu'\eta_7^2\}$. So $\mathrm{coker}=\mathbb{Z}/8$, and $\ker\cong\mathbb{Z}\oplus\mathbb{Z}/4$. The torsion has order 32. In 2 (a), $\pi^{C_2}_{9,4}(S^{3,1})=\mathbb{Z}/8=\langle L\rangle$ and $\pi^{C_2}_{10,4}(S^{7,2})=\mathbb{Z}\oplus\mathbb{Z}/4$, the torsion generated by $\mathrm{tr}(\nu_7)$.
     So $E$ is injective, and $H$ is onto the torsion. $H\,\mathrm{tr}(\nu_4^2)=\mathrm{tr}(\nu_7)$, so with $t=\mathrm{tr}(\nu_4^2)$, $4t=4EL$.
   - $(10,5)$: 0. $\ker=0$. $\pi^{C_2}_{8,4}(S^{3,1})=\mathbb{Z}/2\to(9,4)=\mathbb{Z}/2$ is onto, as $\pi^{C_2}_{9,4}(S^{7,2})=\mathbb{Z}$; so it is injective, and $H$ is onto on $(10,4)$. $U$ is onto from $\pi^{C_2}_{10,4}(S^{7,2})$ to $\pi_{10}(S^7)$, as $\pi^{C_2}_{10,5}(S^{7,2})=\mathbb{Z}$. So $\mathrm{coker}=0$.
   - $(11,4)\cong(10,3)$, as $U=0$ there. $(11,5)=\ker(U|(10,4))$: $\mathbb{Z}\oplus\mathbb{Z}/8$, the torsion being $\{x\in\langle t,EL\rangle:U(x)=0\}=\langle EL\rangle$ with $U(t)=2\nu_4^2$, $U(EL)\in E\pi_9(S^3)=0$.
   - $(12,5)$: $(\mathbb{Z}/2)^4$. $U=0$ on $(12,4)$ by 4, as $\varepsilon\ne0$ stably. $\ker=(11,4)$. $\chi$ splits off $\mathrm{tr}(E\varepsilon_3)$.

### $S^{4,3}$

9. $\pi^{C_2}_{a,b}(S^{3,3})=[\Sigma^{a-b}\mathbb{RP}^b,S^3]$ is the first term in 2 (a).
   - $(9,4)$: $(\mathbb{Z}/2)^2$. $\mathrm{coker}=\{\nu_4\eta_7^2\}$ as before, $\ker=\mathbb{Z}/2$, and twice a lift is not $\mathrm{tr}(\nu_4\eta_7^2)$, on which $U\ne0$.
   - $(10,5)$: $(\mathbb{Z}/2)^2$. $\nu_4^2$ is not in the image of $U$ on $(10,4)$, and $2\nu_4^2$ is: $H$ goes to $\pi_5(P_2^5)$, where $U$ is the attaching map of the cell 1 with values in $\pi_3^s$; $\nu[1]\ne0$ in $\pi_4(P_1^5)$. $\ker$ is generated by the lift of $c\eta$, $c\in(7,3)$ the class of order 8 of §22.2; $c$ lifts to $c_4\in(8,4)$, $c_5\in(9,5)$ with $U=0$ after a change by $\mathrm{tr}$, and $c_5\eta$ has order 2.
   - $(10,6)$: $(\mathbb{Z}/8)^2$. $\pi^{C_2}_{9,6}(S^{3,3})=\pi^{C_2}_{8,6}(S^{3,3})=0$, so $H$ is an isomorphism to $\pi^{C_2}_{10,6}(S^{7,6})=\pi_3^s\oplus\pi_3(\mathbb{RP}^5)$.
   - $(10,7)$: 0. $\ker=0$, and $U$ is odd on a generator of $\pi_3(\mathbb{RP}^5)$, by $Sq^4x^{-1}=x^3$.
   - $(11,6)\cong(10,5)$, as $U(c_5\eta)=0$ and $U\,\mathrm{tr}(\nu_4^2)=0$ for $b=5$. $(11,7)$: $\mathbb{Z}/8$, the kernel of $(2,\text{odd})$ on $(\mathbb{Z}/8)^2$; also $\pi^{C_2}_{11,7}(S^{7,6})$, as in $(10,6)$.
   - $(12,7)$: $(\mathbb{Z}/2)^3$. $\ker=(11,6)$, $\mathrm{coker}=\{E\varepsilon_3\}$ by 4, split by $\chi$.

### $S^{5,1}$

10. $\mathrm{tr}(\nu_5^2)$ has $U=0$ for all $b$.
    - $(11,4)$: $\mathbb{Z}\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$. $(11,3)=\{\mathrm{tr}(\nu_5^2),\ell_5'\eta\}$ has $U=0$. $(10,3)=\mathbb{Z}\oplus\mathbb{Z}/8$; its torsion is generated by $L_3=E\ell_3$ ($\varphi(\ell_3)=-\nu'$), so $U(L_3)=E(E\nu'\eta_7^2)=0$; so $\ker\cong\mathbb{Z}\oplus\mathbb{Z}/8$. $\mathrm{tr}(\nu_5^2)$ goes to the summand $i\nu^2$ of $\pi_3(C_3^1)$.
    - $(12,4)$: $(\mathbb{Z}/2)^2$. $\ker=(11,3)$. *$\mathrm{coker}=0$:* $(12,3)$ contains a lift $\hat W$ of $W\eta^2$. $P$ on $\pi^{C_2}_{12,3}(S^{9,2})=\{\eta^2[0],\eta[1]\}$ goes to $\pi^{C_2}_{10,3}(S^{4,1})$. $[\iota_{4,1},\iota_{4,1}]=\pm\mathrm{tr}(\nu_4)$, as $U$ is injective on $\pi^{C_2}_{7,2}(S^{4,1})$. So $P(\eta^2[0])$ is a transfer from $4\pi_{10}(S^4)$, which is 0 in $(10,3)$.
      So some $z\in(12,3)$ has $H(z)=\eta^2[0]$, and $H(U(z))=U(\eta^2[0])=\eta^3=4\nu_9$ by $Sq^2x^{-2}=x^0$. So $U(z)=\sigma'''$. $(12,3)$ is generated by $\mathrm{tr}(\sigma''')$, $L_3\eta^2$ and $\hat W$, and $U(L_3\eta^2)=0$; so $U(\hat W)=\sigma'''$.
11. - $(12,5)$: $\mathbb{Z}\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$. $(12,4)$ is generated by $L_4\eta$ and $E$ of the lift of $\mathrm{tr}(\nu_4^2)\in\pi^{C_2}_{10,3}(S^{4,1})$ to $\pi^{C_2}_{11,4}$, so $U=0$ and $\mathrm{coker}=\{\sigma'''\}$. $\ker\cong\mathbb{Z}\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$, as $U(L_4)=\nu_5^2$ (§22.3). So the torsion has order 16.
      In 2 (a), $(12,5)$ is an extension of $\pi^{C_2}_{12,5}(S^{9,2})=\mathbb{Z}$ by a quotient of $\pi^{C_2}_{11,5}(S^{4,1})=\mathbb{Z}\oplus\mathbb{Z}/8$ by one element, the image of $\pi^{C_2}_{13,5}(S^{9,2})=\mathbb{Z}$. That element is of infinite order; so $\mathbb{Z}/8$ injects, and the torsion has two generators at most. Hence it is $\mathbb{Z}/8\oplus\mathbb{Z}/2$.
      *Proof of 6:* the lift $N$ of $2L_4$ is $y+es$ stably, up to $i\nu^2$. The lift of $\mathrm{tr}(\nu_5^2)$ has order at most 4, so $N$ has order 8 and $4N=\mathrm{tr}(\sigma''')=8s$, so $e\equiv2$ mod 4. $U(N)=2e\sigma+U(y)\in\{0,8\sigma\}$. So $U(y)\equiv4\sigma$.
    - $(13,5)$: $(\mathbb{Z}/2)^3$. $\ker=(12,4)$; $\mathrm{coker}=\{\varepsilon_5\}$, split by $\chi$.

### $S^{5,2}$

12. $h'\in\pi^{C_2}_{8,4}(S^{5,2})$ has $U=\nu_5$, $\varphi=\eta_3$. $L\in(9,3)$, $u\nu_4\in(10,3)$ and the class $B\in(10,3)$ of order 4 over $\nu_5\eta_8$ are those of §13.9 (d).
    - $(10,4)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^3$. $U=0$ on $(9,3)$ (§21.8) and on $(10,3)$: $U(u\nu_4)\in\{\eta_5^2\nu_7\}=0$, $U(L\eta)=0$, $U(B)=\eta_5\circ E(\nu_5\eta_8)=0$ (§18.2). $\mathrm{coker}=\{\nu_5\eta_8^2\}$. Lifts of the generators of $\ker=\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$: $R(\nu_5)\eta$ and $c_4\eta^2$ of order 2, and $L_4$ with $\varphi(L_4)=-\nu'$ (§21.8).
      $8L_4=0$: $4L_4\in K_4(6)$ lies over $(0,4\nu_5)\in K_2(6)$. On the two new cells twice such a class is $4\nu_5\eta_8=0$ (§5.3) and $\{\eta_5,4\nu_6,2\iota_9\}$, which contains $\{\eta_5,\nu_6,8\iota_9\}=0$ (§13.9 (d)) and has no indeterminacy. The correction $[\iota_5,\eta_5]\circ H$ is 0, as $H$ is even.
    - $(11,4)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. $U=0$ on $(11,3)$, as $\pi_5(C_1^2)=0$, and on $(10,3)$. $\mathrm{tr}(\nu_5^2)$ goes to the summand $\nu^2[-2]$ of $\pi_4(C_2^2)=\mathbb{Z}/8\{\nu[1]\}\oplus\mathbb{Z}/2$.
    - $(11,5)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. $\mathrm{coker}=0$ by $h'\nu$, $\nu$ in trivial coordinates. $\ker$ has index 2 in $(10,4)$, as $U(h'\eta^2)=\nu_5\eta_8^2$; we choose $L_4$ in it.
    - $(12,5)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. $(12,4)$ is generated by $\mathrm{tr}(\sigma''')$, by composites with $\eta$ of classes of $(11,4)$ and by $E$ of a lift of $\mathrm{tr}(\nu_4^2)$; so $U=0$ and $\mathrm{coker}=\{\sigma'''\}$. $\ker\cong(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^2$, as $U$ is $\nu_5^2$ on the generator $h'\nu$ of order 8 and 0 on the others.
      *There is an element of order 8.* $\pi^{C_2}_{11,5}(S^{4,2})=h'_*\pi^{C_2}_{11,5}(S^{7,4})\oplus E\,A_5(5)$ (§19.1), $A_5(5)=\mathbb{Z}/8\oplus\mathbb{Z}/2$. We show that $E$ is injective on $EA_5(5)$. $[\iota_{4,2},\iota_{4,2}]=h'\circ2\iota+E w$ with $w\in A_4(2)$, up to a unit of $\pi^{C_2}_{7,4}(S^{7,4})$ in the first term, so $P(E^2y)=2h'y+E(wy)$ if $y\in Y=\pi^{C_2}_{11,5}(S^{7,4})=\mathbb{Z}\oplus\mathbb{Z}/8\oplus\mathbb{Z}/4$ is a suspension. By 2 (a) it is one unless $\varphi(y)$ is an odd multiple of $\nu'$, since $H(y)\in\pi^{C_2}_{11,5}(S^{13,8})\cong\pi_6(S^5)$; and then $\varphi(P(E^2y))=\pm2\eta_2\varphi(y)\ne0$.
      Let $D(y)$ be the component of $P(E^2y)$ in $Y$. $\varphi=0$ on $EA_5(5)$, so $D(y)=0$ exactly if $2y=0$, and $|\ker D|=4$. $D$ is $\pm2$ on $Y$ modulo torsion, so $|Y/D(Y)|=2\cdot4=8$. If $wy=0$ whenever $2y=0$, then no $P(E^2y)\ne0$ is in $EA_5(5)$, and the order of the quotient by all $P(E^2y)$ is $16\cdot8=128$, which is the order of $(12,5)$. The image of $E^2$ has index 2 in $\pi^{C_2}_{13,5}(S^{9,4})$, and for the other coset $\varphi(P(z))=\Delta(\pm\nu_5)=\pm\eta_2\nu'$, of order 4 in $\pi_6(S^2)$, but $\varphi$ takes only even multiples on the $P(E^2y)$ and is 0 on $EA_5(5)$. So the sums $P(E^2y)+P(z)$ are not in $EA_5(5)$ either.
      It remains to see that $wy=0$ if $2y=0$ (such $y$ are suspensions). If not, the quotient by the $P(E^2y)$ has at most 64 elements, and $P(z)$, which is not among them, halves it again. So the image of $E$ has at most 32 elements, and that of $H$ on $(12,5)$ at least 4; but $P\neq0$ on $\pi^{C_2}_{12,5}(S^{9,4})=\{\eta^2[0],\eta[1]\}$, as $\mathrm{tr}(\eta_7^2)$ has $U=2\eta_7^2=0$ and lifts to $y'\in\pi^{C_2}_{10,5}(S^{7,4})$, and the restriction of $P(E^2y')$ to $b=4$ is $E(w\circ\mathrm{tr}(\eta_6^2))=E\,\mathrm{tr}(\nu'\eta_6^2)\ne0$.
    - $(12,6)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. $\mathrm{coker}=\{\sigma'''\}$ by 4. $\ker\cong\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$, as $U(L_5)=\nu_5^2$ and $U=0$ on the elements of order 2. The lift $N$ of $2L_5$ is an odd multiple of $y$ plus $es$, up to $\hat\eta\eta$; $U(N)\in\{0,8\sigma\}$ and 6 give $e\equiv2$ mod 4. So $4N=8s=\mathrm{tr}(\sigma''')\neq0$.
    - $(13,6)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$. $\ker=(12,5)$ and $\mathrm{coker}=\{\varepsilon_5\}$ by 4, split by $\chi$.

### $S^{5,3}$

13. $w\in(9,3)$ is the class of §24 over $\mathrm{tr}(\nu_5)$, $2w=\mathrm{tr}(\nu_5\eta_8)$. $k_3\in(7,4)$ and $y_0\in(8,5)$ have $\varphi=\eta_2$ (§10.3, §11.10); $c\in(8,3)$ is the class of order 8 with $U(c)=0$, and it lifts to $c_4$, and to $c_5=E$ of the $c_5$ in 9.
    - $(10,4)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$. $U=0$ on $(9,3)=\pi_6(S^2)\oplus\langle w\rangle\oplus\{c\eta\}$ and on $(10,3)$, generated by $\pi_7(S^2)$, $w\eta$, $c\eta^2$. Lifts: $k_3\nu'$ of order 4, $c_4\eta$ of order 2, and $\hat w$ over $w$. *$\hat w$ has order 8:* $2w=\mathrm{tr}(\nu_5)\circ\eta$ and $U\,\mathrm{tr}(\nu_5)=2\nu_5$ for $b=3$.
      So $4\hat w=\mathrm{tr}\{2\nu_5,\eta_8,2\iota_9\}=\mathrm{tr}(\nu_5\eta_8^2)$, as $\{2\iota,\eta,2\iota\}=\eta^2$, without indeterminacy.
    - $(10,5)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^3$. $U=0$ on $(9,4)=\langle c_4\rangle\oplus\{\mathrm{tr}(\nu_5\eta_8),k_3\eta^2\}$, and lifts are $c_5$, $w_5\eta$ with $w_5\in(9,5)$ over $\mathrm{tr}(\nu_5)$ (§24), and $y_0\eta^2$. *$\mathrm{tr}(\nu_5\eta_8^2)\ne0$:* $\mathrm{tr}(\nu_5\eta_8^2)=E^\sigma\mathrm{tr}(\nu_4\eta_7^2)$, and in 2 (b) the image of $P^\sigma$ in $\pi^{C_2}_{9,4}(S^{4,2})$ consists of the $W^t\circ y$, $y\in\pi^{C_2}_{9,4}(S^{7,4})$, as $E^{1+\sigma}$ is onto $\pi^{C_2}_{11,5}(S^{9,5})$; both are $\pi_2^s\oplus\pi_2^s\oplus\pi_2$ of a projective space, of order 8.
      $W^t=\pm(h'\,\mathrm{tr}(\iota_7)+Eb)$ with $U(b)=\pm\nu'$, so $W^ty=h'\,\mathrm{tr}(U(y))+E(by)$, and $\mathrm{tr}(\nu_4\eta_7^2)=h'\,\mathrm{tr}(\eta_7^2)$. If the two are equal, then by the splitting of §19.1 $\mathrm{tr}(U(y))=\mathrm{tr}(\eta_7^2)$, so $U(y)=\eta_7^2$, and $by=0$; but $U(by)=\pm\nu'\eta_6^2\ne0$.
    - $(11,5)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. By the last cell $U=0$ on $(10,4)$, so $\ker=(10,4)$; $U=0$ on $(11,4)$ by 4, so $\mathrm{coker}=\{\nu_5^2\}$. The lifts $y_0\nu'$, $c_5\eta$ have the orders 4 and 2. The lift $\hat w_5$ of $\hat w$ has order 8, as $8\hat w_5\in\{\mathrm{tr}(\nu_5^2)\}$ is 0 stably, where $\pi_4(C_2^3)=\mathbb{Z}/4\oplus\mathbb{Z}/2$, but $\mathrm{tr}(\nu_5^2)$ is not.
    - $(11,6)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. $\mathrm{coker}=0$, as $U(\hat w_5)=\nu_5^2$ by 4 ($\hat w_5=\nu[1]$ stably). $\ker$ has index 2 in $(10,5)$ by $E^\sigma h'\circ\eta^2$, and contains $c_5$. $(11,7)$: $\mathbb{Z}/2$. $\mathrm{coker}=0$ in the same way by the lift $c_6$ of $c_5$, which is $\nu[0]$ stably up to a unit and $\zeta$; $\ker$ has index 2 in $(10,6)=(\mathbb{Z}/2)^2$ (§22.3).
    - $(12,6)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. $U=0$ on $(12,5)$, which is generated by $\mathrm{tr}(\sigma''')$, $y_0\nu'\eta$, $\hat w_5\eta$, $c_5\eta^2$ and $E^\sigma$ of a class over $\mathrm{tr}(\nu_4^2)$. $\ker=(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^2$, generated by $2\hat w_5$, $y_0\nu'$, $c_5\eta$, $\mathrm{tr}(\nu_5^2)$. We may take $y_0=E^\sigma h'$, $U(y_0)=\nu_5$. If $Y$ lifts $y_0\nu'$, then $4Y=\mathrm{tr}\{\nu_5,2\nu_8,4\iota_{11}\}=\mathrm{tr}(\sigma''')\ne0$ by 7.
    - $(12,7)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. $\mathrm{coker}=\{\sigma'''\}$, $\ker\cong\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. The lift $N$ of $2c_6$ is $y+2\zeta+es$ up to units, and as in $(5,2;12,6)$, $e\equiv2$ mod 4 and $4N=\mathrm{tr}(\sigma''')$.
    - $(13,7)$: $(12,6)\oplus\{\mathrm{tr}(\varepsilon_5)\}$, by 4 and $\chi$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$.

### $S^{5,4}$

14. $h\in(8,4)$, $U(h)=\nu_5$. $\alpha$, $\gamma$ are as in §21.15.
    - $(11,5)=(\mathbb{Z}/2)^3$: $\mathrm{coker}=0$ by $h\nu$, and $\ker$ has index 2 in $(10,4)=(\mathbb{Z}/2)^4$ by $h\eta^2$. It is generated by $h\eta_C\eta^2$ and composites $g\eta$, $g\in(10,5)$ with $U(g)=0$.
    - $(11,6)$: $\mathbb{Z}/4\oplus\mathbb{Z}/2$. $\mathrm{coker}=\{\nu_5^2\}$, as $U=0$ on $\pi_5(C_1^4)$. $\ker$ has index 2 in $(10,5)=(\mathbb{Z}/2)^3$ by $h\eta_C\eta$, which is a lift of $\mathrm{tr}(\nu_5\eta_8)$ and stably 0. $\nu[1]$ or $\nu[1]+h\eta$ in $(9,4)$ has $U=0$ and lifts to $(10,5)$. So $\ker$ contains a class that is $\nu[1]$ stably, up to $\tilde\eta\eta$ and $\eta[3]$, whose lifts have order 2. Twice its lift is $2\nu[1]=\mathrm{tr}(\nu^2)\neq0$ (§11.3).
    - $(11,7)$: $\mathbb{Z}\oplus\mathbb{Z}/8$. $\mathrm{coker}=0$ by $U(\nu[1])=\nu^2$. $\ker$ has index 2 in $(10,6)=\mathbb{Z}\oplus\mathbb{Z}/8$ by $h\eta_C\eta_C$; the torsion generator is $E^\sigma c_5$, with $U=0$. $(11,8)$: 0. $\ker=0$, and $U(\nu[0])=\nu^2$.
    - $(12,7)$: $(\mathbb{Z}/2)^2$. $\ker$ has index 2 in $(11,6)$ and does not contain the elements of order 4. $\mathrm{coker}=0$ by 5 with $M=h\eta_C$, $b=5$.
    - $(12,8)$: $\mathbb{Z}\oplus\mathbb{Z}/8$. $\mathrm{coker}=\{\sigma'''\}$ by 4, $\ker\cong\mathbb{Z}\oplus\mathbb{Z}/4$, and the extension is not split, as in $(5,3;12,7)$. $(13,8)$: $(\mathbb{Z}/2)^3$, from $\ker=(12,7)$ and $\{\varepsilon_5\}$, split by $\chi$.

### $S^{6,1}$ and $S^{6,2}$

15. *$S^{6,1}$.*
    - $(13,4)$: $\mathbb{Z}/2$. $\ker=(12,3)=\{\mathrm{tr}(\nu_6^2)\}$. $W\eta\in(12,2)$ lifts to $\hat W\in(13,3)$. $H(W)=\mathrm{tr}(\iota_{11})$, as $U$ is $2$ and $\varphi$ is $H(\nu_5\eta_8)=0$. So $H(\hat W)=\eta[0]\in\pi_1(C_1^2)$ and $H(U(\hat W))=\eta_{11}^2$. So $U(\hat W)=\pm\sigma''$, and $\mathrm{coker}=0$.
    - $(13,5)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. The generator of $(13,4)$ is a suspension from $\pi^{C_2}_{12,4}(S^{5,1})$ with $U=0$, so $\mathrm{coker}=\mathbb{Z}/4$; $\ker\cong\mathbb{Z}/4\oplus\mathbb{Z}/2$ (§22.5). The group is injective in $\pi_3(C_4^1)$, with $\mathrm{tr}(\sigma'')=4s$, and contains the suspensions of the classes $y+es$, $e\equiv2$ mod 4, and $i\nu^2+e's$, $e'\equiv0$ mod 4, of 11. So it is $\langle y+2s\rangle\oplus\langle2y\rangle\oplus\{i\nu^2\}$, as $4s-2(y+2s)=2y$.
    - $(14,5)$: $(\mathbb{Z}/2)^3$. $U\,\mathrm{tr}(\bar\nu_6)=\pm2\bar\nu_6$ for $b=4$, and stably $U=0$; so $\mathrm{coker}=\{\bar\nu_6,\varepsilon_6\}$ modulo 2, split by $\chi$. $\ker=(13,4)$, as $U=0$ on it. Also, $E$ from $\pi^{C_2}_{13,5}(S^{5,1})$ is onto, as $H$ goes to $\mathbb{Z}$, and both groups have order 8.
16. *$S^{6,2}$.* $F\in(11,3)$ over $\nu_4\eta_7$ has $2F=\mathrm{tr}[\iota_6,\iota_6]$ (§13.9 (e)).
    - $(12,4)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. $U=0$ on $(12,3)$ as $\pi_5(C_1^2)=0$, and on the finite group $(11,3)$; split as $(5,2;11,4)$.
    - $(13,5)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. $(13,4)$ is generated by $\mathrm{tr}(\sigma'')$, with $U=2\sigma''$, and by $F'\eta$, $L'\eta^2$ with $F'$, $L'$ lifts of $F$, $EL$, on which $U=0$. So $\mathrm{coker}=\mathbb{Z}/2$. $\ker\cong(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^2$. The lifts of the generators other than $F'$ are suspensions from $\pi^{C_2}_{12,5}(S^{5,2})$; their orders are not changed, as $E\,\mathrm{tr}(\sigma''')=\mathrm{tr}(2\sigma'')=0$. Let $F''$ lift $F'$. *$4F''=\mathrm{tr}(\sigma'')$:*
      $H\,\mathrm{tr}(\sigma'')=\mathrm{tr}(\eta_{11}^2)=0$ in $\pi^{C_2}_{13,5}(S^{11,4})$, as $\eta_{11}^2=U(\eta^2)$. So $\mathrm{tr}(\sigma'')=E(e)$. The restriction of $e$ to $(5,2;11,4)$ is not 0 and is killed by $E$. $E(B)=\mathrm{tr}[\iota_6,\iota_6]=2F$ for the class $B$ of 12, and so the kernel of $E$ on $(5,2;11,4)$ is $\{0,2B'\}$, $B'$ the lift of $B$. Let $B''$ lift $B'$. Then $e=2B''$ up to $\mathrm{tr}(\sigma''')$, so $2E(B'')=\mathrm{tr}(\sigma'')$.
      $E(B'')-2F''$ is a combination of $\mathrm{tr}(\sigma'')$ and of the lift of $\mathrm{tr}(\nu_6^2)$, both of order at most 2. So $4F''=\mathrm{tr}(\sigma'')\ne0$.
    - $(13,6)$: $\mathbb{Z}\oplus\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. $\mathrm{coker}=\mathbb{Z}/4$ by 4. $\ker\cong\mathbb{Z}\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$, as $U(EL_5)=\nu_6^2$. The torsion contains $E$ of $N$ in $(5,2;12,6)$, with $4N=8s=2\,\mathrm{tr}(\sigma'')$, and of an element of order 2 over $\hat\eta\eta$. As in $(6,1;13,5)$ it is $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. Also, it is the image under $E$ of $(5,2;12,6)$, as $H$ goes to $\mathbb{Z}$, and both have order 32.
    - $(14,6)$: $(\mathbb{Z}/8)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$. $\ker=(13,5)$ by 4. $\mathrm{tr}\colon\pi_{14}(S^6)\to(14,6)$ has a left inverse: $H^\sigma$ goes to $\pi^{C_2}_{14,6}(S^{11,6})=\pi_8(S^5)\oplus\pi_3^s\oplus\pi_3(\mathbb{RP}^5)$ and sends $\mathrm{tr}(\bar\nu_6)$ to a generator of $\pi_3^s\otimes\mathbb{Z}_{(2)}=\mathbb{Z}/8$ and $\mathrm{tr}(\varepsilon_6)$ to 0; the second coordinate is that of $\chi$ which is 0 on $\bar\nu$ and 1 on $\varepsilon$.

### $S^{6,3}$ and $S^{6,4}$

17. *$S^{6,3}$.*
    - $(12,6)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$. $\mathrm{coker}=0$ by $\nu[1]$, which occurs in $(12,5)$ (§22.5). $\ker=(11,5)$, which is $P\oplus T$ with $P\cong\pi_3(C_2^3)$ (§§21, 24).
    - $(13,6)$: $(\mathbb{Z}/2)^4$. $U\,\mathrm{tr}(\sigma'')=2\sigma''$ for $b=5$. $\sigma''$ itself is not a value on $(13,5)$: $U=0$ on $\pi^{C_2}_{13,5}(S^{11,6})=\pi_8(S^5)\oplus\pi_3(P_1^5)$, as $f\wedge S^{5\sigma}$ becomes null in $S^{6\sigma}$ and the cell 0 splits off $P_0^5$. So $\mathrm{coker}=\mathbb{Z}/2$. $\ker$ has index 2 in $(12,5)=\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$ and is $(\mathbb{Z}/2)^3$. It is generated by two composites $x\eta$, $x\in(11,5)$, whose lifts are $x'\eta$ with $x'\in(12,6)$ over $x$, and by $\mathrm{tr}(\nu_6^2)$, whose lift $E(T)$ has $2E(T)\in E\{\mathrm{tr}(\sigma''')\}=0$.
    - $(13,7)$: $\mathbb{Z}/8\oplus(\mathbb{Z}/4)^2$. $\mathrm{coker}=\mathbb{Z}/4$ by 4. $\ker\cong(\mathbb{Z}/4)^2\oplus\mathbb{Z}/2$; so the order at 2 is 128. In 2 (a) for $S^{7,3}$, $H$ goes from $\pi^{C_2}_{14,7}(S^{7,3})$ to $\pi^{C_2}_{14,7}(S^{13,6})=\mathbb{Z}$. So the torsion of the former, which is $\mathbb{Z}/8\oplus(\mathbb{Z}/4)^2$ at 2 (§25.7) and also of order 128, is in the image of $E$, and $E$ is an isomorphism onto it.
      *Second proof.* Let $\tau=\mathrm{tr}[\iota_6,\iota_6]=W\circ\mathrm{tr}(\iota_{11})\in(11,5)$. $\mathrm{tr}(\iota_{11})$ lifts to $\hat\iota\in\pi^{C_2}_{12,6}(S^{11,6})$, $\iota[1]$ on the free part and 0 on the fixed points, with $U(\hat\iota)=\eta_{11}$ by $Sq^2x^{-1}=x$. As $(12,6)\cong(11,5)$, the lift of $\tau$ is $\tau'=W\circ\hat\iota$, and $H(\tau')=\mathrm{tr}(\iota_{11})\circ\hat\iota=\mathrm{tr}(\eta_{11})$, that is $\eta[0]$.
      Let $\tau''$ lift $\tau'$. Then $H(U(\tau''))=U(\eta[0])=\eta_{11}^2$, so $U(\tau'')=\pm\sigma''$. Stably $\tau''=cs$ with $2c\sigma=4\sigma$ mod $8\sigma$, so $c\equiv2$ mod 4. So the group is injective in $\pi_3(C_4^3)=\mathbb{Z}/16\oplus(\mathbb{Z}/4)^2$. The values of $U$ are in $4\pi_7^s$, as $\sigma''\mapsto4\sigma$; $U(y)$, $U(\zeta)$ are there too, and $U(s)=2\sigma$. So all coordinates at $s$ are even, and by the order the image is $\langle2s\rangle\oplus\langle y\rangle\oplus\langle\zeta\rangle$.
    - $(14,7)$: $(\mathbb{Z}/2)^6$. $\ker=(13,6)$, and $\mathrm{coker}=\{\bar\nu_6,\varepsilon_6\}$ modulo 2 by $U\,\mathrm{tr}(\bar\nu_6)=\pm2\bar\nu_6$, $b=6$; split by $\chi$.
18. *$S^{6,4}$.* $k'\in(9,6)$ has $\varphi(k')=\eta_2$; $U(k')\in\pi_9(S^6)$ is odd. $\ker(U|(12,4))$ and $h\nu$ give $(12,5)=\ker(U|(11,4))=(\mathbb{Z}/2)^3$.
    - $(12,6)$: $(\mathbb{Z}/4)^3\oplus\mathbb{Z}/2$. $\mathrm{coker}=\{\nu_6^2\}$ by 4. $\ker=(11,5)=(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^2$ (§21.14). Lifts: $k'\nu'$ of order 4; $L'\eta$ of order 2, $L'=E\alpha_6$ with $U(L')=0$, $\alpha_6\in\pi^{C_2}_{10,6}(S^{5,4})$ over $\alpha$; $F_6$ over $F$, with $4F_6=0$, as it is 0 stably and $\mathrm{tr}(\nu^2)$ is not; $F'_6$, which is $\nu[1]$ stably up to $\eta[3]$, with $2F'_6=\mathrm{tr}(\nu_6^2)$ (§11.3).
    - $(13,7)$: $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. $\ker=\langle k'\nu',F_6\rangle\oplus\{L'\eta,\mathrm{tr}(\nu_6^2)\}$, as $U(F'_6)=\nu_6^2$. $U\,\mathrm{tr}(\sigma'')=2\sigma''$ for $b=6$, and $\sigma''$ is not a value: on $\pi^{C_2}_{13,6}(S^{11,8})=\pi_7(S^3)\oplus\pi_4(P_2^7)$ the value $\eta^2$ of $U$ is excluded by $\eta^2[1]\ne0$ in $\pi_3(\mathbb{RP}^7)=\mathbb{Z}/8$. So $\mathrm{coker}=\mathbb{Z}/2$.
      The lift $Y$ of $k'\nu'$ has $4Y=\mathrm{tr}\{\nu_6,2\nu_9,4\iota_{12}\}=\mathrm{tr}(\pm2\sigma'')=0$; those of $L'\eta$ and $\mathrm{tr}(\nu_6^2)$ are $L''\eta$ and a suspension from $\pi^{C_2}_{12,7}(S^{5,4})=(\mathbb{Z}/2)^2$. *The lift $F_7$ of $F_6$ has order 8:* $H(F)=\iota[3]\in\pi_3(P_3^7)=\mathbb{Z}/2$, since $H(F)=0$ would make $F$ a suspension from a group of exponent 2. So $H(F_7)$ is a generator of $\pi_3(\mathbb{RP}^7)=\mathbb{Z}/8$, and $4H(F_7)=\eta^2[1]=H\,\mathrm{tr}(\sigma'')\ne0$.
    - $(12,8)$: $\mathbb{Z}/2$. $\mathrm{coker}=0$ by $E\alpha_7$, which is $\nu[0]$ up to $\zeta$ and a unit; $\ker=(11,7)=\mathbb{Z}/2$.
    - $(13,8)$: $\mathbb{Z}\oplus\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$. $\mathrm{coker}=\mathbb{Z}/4$, $\ker\cong\mathbb{Z}\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$. $E$ of the class $N$ of order 8 in $(5,4;12,8)$ has $4N=2\,\mathrm{tr}(\sigma'')$. The class of order 2 in $(12,7)$ is the lift $k_7\eta$ of $k'\eta^2$, where $k_7\in(11,7)$ lifts $k'\eta$; $k_7$ lifts to $k_8\in(12,8)$, and $k_8\eta$ has order 2.
    - $(14,8)$: $(\mathbb{Z}/8)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$. $\ker=(13,7)$ by 4; $\mathrm{tr}$ has a left inverse as in $(6,2;14,6)$, with $H$ to $\pi^{C_2}_{14,8}(S^{11,8})=\pi_6(S^3)\oplus\pi_3^s\oplus\pi_3(\mathbb{RP}^7)$.

### Tests

- The ranks and the orders at 3 agree with the tests of §23. A further reader derived the ranks and the parts at 3, 5 and 7 of all 55 groups from the classical groups alone, without seeing ours, and proved the splitting in 1 again; all agree.
- Two second readers (fresh instances of Claude, one for 8 to 14, one for 15 to 18) worked out the groups along §13.1 and compared the orders with 2 (a) in many cells, and they computed stable groups with minimal resolutions of their own. One value was wrong: for $(6,3;13,7)$ we had $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$ at 2, from a wrong lift of $\mathrm{tr}(\iota_{11})$; the text has the corrected argument and a second proof.
  In $(5,3;10,5)$ the value was right, but the reason that $\mathrm{tr}(\nu_5\eta_8^2)\ne0$ was not; it is replaced. For $S^{5,3}$ only the order of $(10,5)$ was compared with 2 (a), which gives at most 64 at 2, the order claimed. Another reader went through all corrections and found no wrong value; it added the reason why the coordinates at $s$ are even in the second proof of $(6,3;13,7)$. Toda's statements at the head were read on the page images. Nobody has refereed this section.
