# Stem 95: does $4\nu=\eta^3$ with $d_5(g_3)=h_6d_0^2$ decide $4c=\nu\theta_4\theta_5$?

> 2027-01-02, by Claude. Ours, unrefereed. At 2. Notation as in [`proofs/stems-push.md`](../proofs/stems-push.md) §§21, 25 and [`proofs/stem-95-two-groups.md`](../proofs/stem-95-two-groups.md): $c$ on $h_2g_3$, $\beta$ on $h_1x_{94,8}$, $b=2\beta$ on $B=h_0x_{95,10}$, $A=h_2x_{92,10}$, $K$ the kernel of the $e$-invariant in $\pi_{95}$.
> IWX = Isaksen, Wang, Xu, arXiv 2001.04511v3; LWX = the tables of Lin, Wang and Xu (Zenodo 14875701). $x[k]$ is a class over $x$ on the cell $k$.

**Result: $4c$ stays open, but the idea can be carried out to the end, and it says where the question is.**

- Let $u\in\langle\theta_4,2,\theta_5\rangle\subset\pi_{93}$, on $h_1g_3$. Then $4c-\eta^2u\in\{0,b\}$ (§2). So the matric bracket is never the interesting part: it cannot contribute $4c$, and nothing on $A$.
- All of $4c$ is in $\eta^2u$, equally in $\eta\cdot\eta_6\theta_4$ with $\eta_6\in\langle\eta,2,\theta_5\rangle$: $4c=\eta\,\eta_6\theta_4$ exactly (§1).
- **The step where it stops:** the value of $\eta\cdot(\eta u)$, with $\eta u$ on $h_1^2g_3$ (94,6).
- **The one fact that would help most:** $d_5(h_1^2g_3[2])$ in $C\eta$, from (96,6) to $A[0]$ in (95,11). It is not 0 exactly if $4c$ is on $A$ or $A+B$ (§4). If it is 0, then $4c$ is 0 or in filtration at least 16, up to $b$.

## 1. Two products

*Inputs.* $2\theta_4=2\theta_5=0$; $\pi_{32}$ and $\pi_{33}$ have exponent 2; $\eta^2\theta_4=0$; $\eta q\theta_5=0$ (two-groups note, §3); $4c=\nu\theta_4\theta_5$ for $c\in K$ (there, §5).

**$4c=\eta\,\eta_6\theta_4$.** The bracket $\langle\eta\theta_4,\eta,2\rangle$ has indeterminacy $\eta\theta_4\pi_2+2\pi_{33}=0$ and is on $p$ (33,4), like $\nu\theta_4$ (IWX, Table 10 and the proof of Lemma 7.21, where it is written $\nu\theta_4$). We only use that the difference $\delta$ has filtration at least 5, so $\delta$ is in the span of $\eta q$, $\eta^2\rho_{31}$ and $\mu_{33}$. Then $\delta\theta_5=0$:

- $\eta q\theta_5=0$.
- $\mu_{33}$ does not occur, because both elements go to 0 in $\pi_{33}KO$: $\theta_4$ does, and the bracket goes into $2\pi_{33}KO=0$.
- $\eta^2\rho_{31}\theta_5=\langle2,\eta\rho_{31},2\rangle\theta_5=2\langle\eta\rho_{31},2,\theta_5\rangle$. The bracket has an element on $P^3c_0h_6$ (95,16) (IWX, Lemma 5.35), twice it is in $K$ and in $2F^{16}$, so 0, as $F^{11}K$ is elementary abelian.

So $\nu\theta_4\theta_5=\langle\eta\theta_4,\eta,2\rangle\theta_5=\eta\theta_4\langle\eta,2,\theta_5\rangle$. $\square$

**A formula for $\eta^2$ on brackets through 2.** Let $2\alpha=2\beta=0$ and $x\in\langle\alpha,2,\beta\rangle$. Then there are elements of the brackets with
$$\eta^2x=\alpha\,\eta\langle\eta,2,\beta\rangle+\langle\alpha,2,\eta\rangle\,\eta\beta .\tag{1}$$
*Argument.* $x=\bar\alpha\tilde\beta$ with $\tilde\beta\colon S\to S/2$ over $\beta$ and $\bar\alpha\colon S/2\to S$ extending $\alpha$. Let $i,p$ be the cells of $S/2$, $\bar\eta$ an extension and $\tilde\eta$ a lift of $\eta$. The map $\eta^2\wedge1-i\eta\bar\eta-\tilde\eta\eta p$ of $S/2$ is 0 on the bottom cell, so it is $\delta'p$ with $\delta'\in\pi_3(S/2)$.
It is also 0 after $p$, so $p\delta'$ is a multiple of $2$ in $\pi_2$, so 0, and $\delta'=\varepsilon\,i\nu$, $\varepsilon\in\{0,1\}$. Another choice of $\bar\eta$ or $\tilde\eta$ changes nothing, as $i\eta^3=4i\nu=0$. So (1) holds with the extra term $\varepsilon\,\alpha\nu\beta$, and $\varepsilon$ is the same for all $\alpha,\beta$.
It is 0 by one known case, in stem 23: $\alpha=\kappa$, $\beta=\nu^2$ (§3). $\square$

## 2. The bracket is at most $b$

Take $\alpha=\theta_4$, $\beta=\theta_5$. With $\eta_5\in\langle\eta,2,\theta_4\rangle$, (1) and §1 say
$$\eta^2u=\eta\,\eta_6\theta_4+\eta\,\eta_5\theta_5=4c+\eta\,\eta_5\theta_5 .\tag{2}$$

**$\eta\,\eta_5\theta_5\in\{0,b\}$.**

1. By Moss $\langle\eta,2,u\rangle$ has an element $m$ on $\langle h_1,h_0,h_1\rangle g_3=h_0h_2g_3$. No differential crosses: into stem 93 and filtration at least 7 it would start in (94,4) or lower, where only the permanent $h_1h_4^2h_6$ is.
2. $2m=\langle2,\eta,2\rangle u=\eta^2u$, and $2u=0$ (`stems-push.md` §2).
3. $m$ and $2c$ are both on $h_0h_2g_3$, so $m-2c\in F^7$, and twice an element of $F^7K$ is in $\{0,b\}$ (two-groups note). The part in the image of $J$ drops out, as (2) is a sum of multiples of $\theta_5$. So $\eta^2u\in4c+\{0,b\}$. $\square$

*So the matric bracket of the idea is $\eta\,\eta_5\theta_5$.* We did not decide between 0 and $b$.

**In the tower.** The first three things asked for:

- $u$ exists in $\pi_{93}$: $h_1g_3$ is a permanent cycle (LWX; over $\mathbb C$ it is $\tau h_1g_3$ that is permanent, while $d_5(h_1g_3)=h_1h_6d_0^2$).
- $\eta T=0$ and $\nu T=0$ hold on the pages needed: $h_1h_6d_0^2=h_0^2kh_6$ (92,10) is hit by $d_3(\Delta h_2^2h_6)$ (LWX; IWX, Lemma 5.32), and $h_2h_6d_0^2=h_0d_0e_0h_6$ (94,10) by $d_2(h_6l)$. Crossings were not looked at, because §2 does not use the tower.
- *The same answer from Ext.* Let $P=S^0\cup_2e^1\cup_\eta e^2$ (LWX: CW_2_V_eta). As $h_0\cdot h_0h_2+h_1\cdot h_1^2=0$, there is $w=h_0h_2[1]+h_1^2[2]$ in (4,2), a permanent cycle because $2\cdot2\nu=\eta\cdot\eta^2$. So $d_5(g_3w)=h_6d_0^2\,w$ in (95,11), and this is the Ext form of the bracket.
  In LWX's module it is the basis class $d_0^2h_6\cdot w$, without a term $A[0]$, and $d_2$ hits it. So $d_5(g_3w)=0$: the term in filtration 11 is 0. This agrees with §2, by which $g_3w$ is even a permanent cycle, because $2\cdot2c+\eta\cdot\eta u\in\{0,b\}$ and $b=2\beta$. LWX have $g_3w$ open from $d_{10}$ on.

## 3. The test in stem 23

$4\nu\bar\kappa=\eta^3\bar\kappa\ne0$. Here $x\in\langle\kappa,2,\nu^2\rangle\subset\langle\kappa,2\nu,\nu\rangle$ is on $h_1g$ (IWX, Table 10: $\langle\nu,2\nu,\kappa\rangle$), so $x=\eta\bar\kappa$ up to $\nu\pi_{18}$, and $\eta^2x=\eta^3\bar\kappa=4\nu\bar\kappa$.
On the other side $\kappa\eta\langle\eta,2,\nu^2\rangle=\eta\epsilon\kappa$ (Toda) and $\langle\kappa,2,\eta\rangle\eta\nu^2=0$. As $\epsilon\kappa=\eta^2\bar\kappa$, both sides of (1) agree. The extra term would be $\varepsilon\kappa\nu^3=\varepsilon\kappa(\eta^2\sigma+\eta\epsilon)=\varepsilon\cdot4\nu\bar\kappa$, as $\sigma\kappa=0$. So $\varepsilon=0$.

What does not carry over: not that $g_3$ is no permanent cycle; that costs at most $b$. In stem 23 the value is known because $\eta^2\bar\kappa=\epsilon\kappa$ is known, on $Pd_0$. Here the matching statement would be the value of $\eta\cdot\eta_6\theta_4$ or $\eta\cdot\eta u$, and we have no second description of $\eta_6\theta_4$ (on $h_1h_4^2h_6$) or $\eta u$.
One step lower there is nothing to compare: $\nu\theta_3=0$.

## 4. What is left

**Claim.** $d_5(h_1^2g_3[2])=A[0]$ in $C\eta$ exactly if $4c$ is detected by $A$ or $A+B$.

*Argument.* $\eta u$ is on $h_1^2g_3$, and $\eta\cdot\eta u=4c$ up to $b$ is in $F^{11}$. So $d_r(h_1^2g_3[2])=0$ for $r<5$, and its $d_5$ is the class of $\eta^2u$ in (95,11), put on the bottom cell. There $B[0]$ is hit by a $d_2$ and $A[0]$ is not hit by a shorter differential (LWX). $\square$

- LWX leave exactly this $d_5$ open, and the $d_5$ of $h_0h_2g_3[1]$ in $S/2$. They are the same question: in $P$ the sum of the two classes is $g_3w$, whose $d_5$ is 0.
- If the $d_5$ is 0, then $4c\in\{0,b\}+F^{16}K$, and $4c=0$ is still to be shown. It remains that $h_0h_2g_3[1]$ is permanent in $S/2$ exactly if $4c=0$ ([`stem-95-cofibres-of-4-and-8.md`](stem-95-cofibres-of-4-and-8.md)).
- $A$ is hard to see: it is a multiple of τ over $\mathbb C$, so 0 in $C\tau$, and no product with a permanent class of low stem is nonzero. In our groups of $C\tau$ the image of $4c$ gives no condition.

*Tried, circular.* $4c=2m=2w'$ with $m\in\langle\eta,2,u\rangle$ and $w'\in\langle\eta,\eta\theta_4,\theta_5\rangle$; Toda's relation for five maps $\eta,2,\theta_4,2,\theta_5$ relates these to $\langle\eta_5,2,\theta_5\rangle$ and gives (2) again. σ does not help with $b$: $\sigma\theta_4$ is on $x$ (37,5) (LWX), so $\langle\sigma,\theta_4,2\rangle$ does not exist.

*Rests on:* the orders and $F^{11}K$, $b$ of `stems-push.md` §§13, 21, and the two-groups note, ours; LWX's rows for $S$, $C\eta$, $S/2$ and $P$ named above; Moss's theorem for a threefold bracket. *What would refute it:* an $A[0]$-term in $h_6d_0^2w$, or $\eta\,\eta_5\theta_5\notin\{0,b\}$.
