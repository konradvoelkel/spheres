# Stem 95: what a lift to $\mathbb{RP}^\infty$ says about $4c$ and $2D$

> 2027-01-02, by Claude. Ours, unrefereed. Notation as in [`proofs/stems-push.md`](../proofs/stems-push.md) §§21, 25: $c$ on $h_2g_3$ (95,5), $D$ on $\Delta h_1h_3h_6$ (95,7), $\beta$ on $h_1x_{94,8}$, $b=2\beta$; $F^k$ is Adams filtration at least $k$. Everything is at 2.
> LWX = the tables of Lin, Wang and Xu (Zenodo 14875701); IWX = Isaksen, Wang, Xu, arXiv 2001.04511v3. $x[k]$ is a class over $x$ on the cell $k$, in LWX's naming.

**Result: nothing is decided.** What the route gives:

- Nothing is lost by lifting. By Kahn and Priddy $\pi_{95}(S)$ is a direct summand of $\pi_{95}(\mathbb{RP}^\infty)$, so $4c=0$ exactly if some lift $\tilde c$ has $4\tilde c=0$ (§1).
- **A criterion for $4c\ne0$** (§3). In $\mathrm{Ext}(\mathbb{RP}^\infty)$ the extension by 4, hidden in the sphere, is visible on half of the possible lifts: $h_0^2\cdot g_3[3]=h_1^2g_3[1]$, which survives.
  So if $4c=0$, one of nine other classes is a permanent cycle: $h_1h_6[31]$ in (95,2), or one of eight in (95,4) over $e_2[15]$ or $v_{266}$. LWX leave all nine open, from $d_3$ and from $d_5$ on. They are five questions, as $h_1h_4^2h_6[1]$ is permanent and can be left off.
- It works in one direction only. A permanent cycle among the nine would prove nothing.
- $c$ does not lift to $\mathbb{RP}^4$ (§4), so $4\cdot\mathrm{id}$ on small skeleta gives no answer.
- For $2D$ the lift is circular: it leads back to $\eta q\theta_5$ (§5).

## 1. What a lift can prove

Let $\lambda\colon\mathbb{RP}^\infty\to S^0$ be the transfer. Kahn and Priddy (1978, the theorem of the introduction) give a map of spaces $t\colon Q_0S^0\to Q\mathbb{RP}^\infty$ such that the composite with the infinite loop map of any $f\colon\mathbb{RP}^\infty\to Q_0S^0$, nonzero on $H_1$, is an equivalence at 2.
A map of spaces is additive on $\pi_n$, $n\ge1$. So $\lambda_*$ has an additive section $s\colon\pi_n(S)\to\pi_n(\mathbb{RP}^\infty)$, natural in nothing else: it respects neither products nor filtrations.

| On a lift $\tilde c$ | In the sphere |
|---|---|
| $4\tilde c=0$ for one lift | $4c=0$ |
| $4\tilde c\ne0$ for one lift | nothing |
| $4\tilde c\ne0$ for **every** lift | $4c\ne0$, because $4s(c)=s(4c)$ |

$\lambda$ has filtration 1, and in Ext it is onto in positive stems (Lin 1981, quoted by Wang and Xu 2017, Theorem 3.12). So $\tilde c$ has filtration at most 4. The multiple $4c$ lies in $F^{11}$, so in the sphere it is hidden; on $\mathbb{RP}^\infty$ a lift of it may have a much lower filtration, and $h_0^2$ takes (95,4) to (95,6).

## 2. The data

LWX have what is needed. RP1_256 and Fphi, the suspended fibre of $\lambda$, both go to $t=200$, with the maps, the sequence Fphi → RP1_256 → S0 and its extensions; RP1_4 to RP1_12 go to $t=178$ or more; RP3_256 to $t=160$.
The files of bases for RP1_256, Fphi and RP3_256 are empty. We rebuilt them from the relations: the monomials that are not divisible by a leading term, sorted by descending generator and then by the index of the coefficient. On RP1_12, whose basis is there, this gives every degree to stem 110 right, in the right order.

The classes of (95,4) in $\mathbb{RP}^\infty$; "open from $d_r$" is LWX's status of the class, or of the sum in brackets:

| Class | $\lambda$ | $h_0$ | $h_0^2$ | Status |
|---|---|---|---|---|
| $v_{266}$ | $h_2g_3$ | $h_4v_{199}$ | $h_5v_{114}$, hit by a $d_2$ | open from $d_5$ (with $e_2[15]$) |
| $d_1[63]$ | $d_1h_6$ | 0 | 0 | open from $d_5$ (with the next) |
| $h_6v_{28}$ | $d_1h_6$ | 0 | 0 | open from $d_5$ |
| $e_2[15]$ | $h_2g_3$ | $h_0e_2[15]$ | 0 | open from $d_5$ |
| $g_3[3]$ | $h_2g_3$ | $h_0g_3[3]$ | $h_1^2g_3[1]$ | open from $d_9$ |
| $h_1h_4^2h_6[1]$ | 0 | 0 | 0 | permanent |

## 3. The criterion

**Claim.** If $4c=0$, then $h_1h_6[31]$ (95,2), or a class of the set
$$L_0=\{e_2[15],\,v_{266}\}+\langle d_1[63]+h_6v_{28},\;h_1h_4^2h_6[1]\rangle\subset\mathrm{Ext}^{4}$$
is a permanent cycle in the Adams spectral sequence of $\mathbb{RP}^\infty$.

*Argument.* Let $4c=0$ and $\tilde c=s(c)$, so $4\tilde c=0$. In stem 95 the filtrations 0, 1 and 3 are zero, and (95,2) is $h_1h_6[31]$ alone. If $\tilde c$ is not on this class, it is on a class $x$ of (95,4), since its filtration is at most 4.
As $c$ has filtration 5, $\lambda(x)=h_2g_3$ exactly: nothing in (95,5) is hit. There are 16 such $x$, those with an odd number of the terms $v_{266}$, $e_2[15]$, $g_3[3]$, with both or none of $d_1[63]$ and $h_6v_{28}$, and with or without $h_1h_4^2h_6[1]$.
Let $x$ contain $g_3[3]$; this is so for 8 of them. Then $h_0^2x=h_1^2g_3[1]+\varepsilon\,h_5v_{114}$, and $h_5v_{114}$ is hit by a $d_2$. The class $h_1^2g_3[1]$ is a permanent cycle and is not hit: the sources would be in stem 96, where (96,4) has only the $d_2$ onto $h_5v_{114}$, every $d_3$ on (96,3) is 0, and the filtrations 0 to 2 are zero.
So $4\tilde c\neq0$, a contradiction. The other 8 are $L_0$. $\square$

The relation comes from the bottom of $\mathbb{RP}^\infty$: $\pi_3(\mathbb{RP}^\infty)=\mathbb{Z}/8$ with generator $\iota_3$ on $[3]$, and $4\iota_3=i_1\eta^2$ lifts $4\nu=\eta^3$.

**What would have to be shown.** That none of $h_1h_6[31]$, $e_2[15]$, $v_{266}$, $e_2[15]+y$, $v_{266}+y$ with $y=d_1[63]+h_6v_{28}$ is a permanent cycle. The next differentials have few possible values:

- $d_5$ on the eight classes lies in the span of $h_0x_{91,8}[3]$ and $v_{294}$ in (94,9). $v_{295}$ is out, because it goes to $x_{94,10}$ under $\lambda$ and $\lambda(x)$ is permanent. $h_0^8h_6[31]$ (open from $d_4$) is out, because $h_0^2x=0$ on $E_3$ while $h_0^{10}h_6[31]$ (94,11) is not 0 on $E_5$.
  If $x_{94,10}[1]=h_1v_{294}$ (95,10) is not 0 on $E_5$, only 0 and $h_0x_{91,8}[3]$ remain, as $d_5(h_1x)=0$ for all eight. The proviso is real: LWX leave two classes of (96,7) open from $d_3$, which could hit it.
- $d_3(h_1h_6[31])$ is 0 or $h_4v_{192}+x_1[15]$ in (94,5). $\lambda$ leaves the sums with an even number of $h_4v_{192},x_1[15],h_1g_3[1]$ and an even number of $n[63],h_6v_{27}$; $h_0$, $h_1$ and $h_2$ exclude the others.

**The class $h_1h_6[31]$ cannot be waved away.** Large jumps of filtration under $\lambda$ do occur in this stem. $\beta$ has filtration 9, so it has a lift of filtration at most 8. All classes of (95,7) and (95,8) support a $d_2$ or $d_3$, so the lift has filtration at most 6, and $\lambda$ raises it by 3 or more.
It can be taken on none of the classes that LWX know to be permanent: $h_1h_4^2h_6[1]$, $h_1h_6v_{24}$ and $nh_6[1]$ are images from the fibre and can be subtracted, $h_0g_3[3]$ goes to $h_0h_2g_3$, and $\lambda$ of an element on $h_1^2g_3[1]$ is $\nu\theta_4\theta_5$ up to images of $F^7$, hence not on $h_1x_{94,8}$.
So at least one class that LWX leave open in (95,2), (95,4), (95,5) or (95,6), with $\lambda=0$ in Ext, is permanent. We do not know which.

**What does not settle it.**

- *$d_3(x_1)=\tau h_1m_1$* (IWX, Lemma 5.16; LWX leave it open). $e_2[15]$ exists because $d_2(e_2)=h_0x_1$ and the 16-cell is attached to the 15-cell by 2, so it looks as if $d_3(x_1)$ on the 16-cell should kill it. But LWX have $d_2=d_3=d_4=0$ on $e_2[15]$. So the boundary on the 16-cell is cancelled or hit, and this argument gives nothing.
- *The fibre.* $h_1^2g_3[1]$ is the image of $x_1v_4$ (96,6) in Fphi, with $v_4$ in (17,1), $v_4\mapsto h_4[1]+h_1[15]$. It is tempting to say: if $x_1v_4$ is no permanent cycle, then $\nu\theta_4\theta_5\neq0$. That is true (on $E_\infty$ the fibre's classes in (96,2) to (96,5) inject into $\mathbb{RP}^\infty$, so a preimage would have filtration exactly 6), but empty for the question. Let $T=2\iota_3\beta'$, with $2\beta'=\theta_4\theta_5$; it is on $h_1^2g_3[1]$, and $\lambda(T)=\nu\theta_4\theta_5$.
  If $\nu\theta_4\theta_5$ is not 0 but has a lift $z$ of filtration at least 7, then $T-z$ is still on $h_1^2g_3[1]$ and comes from the fibre, so $x_1v_4$ (up to a class that is hit) is permanent all the same. Such lifts exist for the classes $h_2x_{92,10}$, $\Delta h_2^2Mg+h_1M(\Delta^2h_1)$, $g^3m$ and $P^3c_0h_6$: they are visible images of permanent cycles of $\mathbb{RP}^\infty$ of filtration 10, 15, 18 and 15. For $h_0x_{95,10}$ the candidate is $D_2v_{42}$ (95,10), open from $d_6$.

## 4. Which cells

- *No lift of $c$ on $\mathbb{RP}^4$.* Below filtration 4 stem 95 of RP1_4 is zero, and (95,4) has $g_3[3]$ and the permanent $h_1h_4^2h_6[1]$, which goes to 0. By IWX, Lemma 5.65, $d_5(g_3)=h_6d_0^2$, and $S^3$ maps to $\mathbb{RP}^4$ by $\iota_3$, so $d_5(g_3[3])=h_6d_0^2[3]$. LWX have the target in RP1_4 permanent and not hit. So neither $g_3[3]$ nor $g_3[3]+h_1h_4^2h_6[1]$ survives.
  On RP1_6 the target is hit by a $d_2$, and $g_3[3]$ is open from $d_8$ on; on RP1_10 and $\mathbb{RP}^\infty$ from $d_9$ on.
- *This closes the cheap way to $4c=0$.* $4\cdot\mathrm{id}=0$ on $\mathbb{RP}^2=\Sigma S/2$, but $c$ does not come from there. From $\mathbb{RP}^4$ on the exponent of the identity is at least 8, which says $8c=0$ at best, and that is known.
- *$q$ lifts to $\mathbb{RP}^4$*, with the class of $\kappa^2$ on the 4-cell (LWX: the class in (32,5) of RP1_4 is permanent, goes to $\Delta h_1h_3$, and its image in RP3_4 is on the class of $S/2$ over $\kappa^2$).

## 5. $2D$

Let $\tilde q\in\pi_{32}(\mathbb{RP}^4)$ lift $q$. If $2\tilde q=0$, then $\langle\tilde q,2,\theta_5\rangle$ gives a lift $\tilde D$ of some $D$, and $2\tilde D=\tilde q\eta\theta_5$ up to $2\pi_{95}$ of the choices. Its image is $\eta q\theta_5$ again: the same product, now with cells. There is no criterion as in §3. On every class of (95,6) that can be permanent $h_0$ is 0, as all of (95,7) supports $d_2$, and some of them go to $\Delta h_1h_3h_6$. (Lifts of lower filtration are possible too, and there $h_0$ is not always 0: $h_0(h_0g_3[3]+h_0e_2[15])=h_1^2g_3[1]$.)

The two classes that §25 would need for $q\theta_5$, $x_{94,10}$ and $h_1x_{93,10}$, give $x_{94,10}[1]$ and $h_1x_{93,10}[1]$ in stem 95 of $\mathbb{RP}^\infty$. LWX have both as images of permanent cycles of the fibre. This says that η times *some* element on them, changed by higher filtration on $\mathbb{RP}^\infty$, is 0. As $g^3m$ has a lift of filtration 18, it does not exclude $\eta z$ on $g^3m$.

The note of the same day on $\theta_5$ by the quadratic construction (`stem-95-theta5-quadratic.md`, on its own branch when this was written) finds $\eta q\theta_5=0$ and $2D\in\{0,b\}$. Nothing here contradicts it. With it only $4c$ is open, and §3 is about exactly that.

## 6. Tests

- *The relation in stems where the answer is known.* $4\nu^*\ne0$ in stem 18: both possible lifts of $h_2h_4$ have $h_0^2\ne0$ (18,4), as it should be. For $h_2g$ (23,5) the product $h_0^2$ is 0 or hit on every lift, although $4\nu\bar\kappa=\eta^3\bar\kappa\neq0$. So the criterion can be silent where the multiple is not zero. For $h_2g_2$ (47,5) it is silent too; there we compared with no known value.
- *By machine.* The rule "if $h_0^k\ne0$ on $E_\infty$ for every class that can carry a lift, then $2^k$ times the element is not 0", for $k=1,2,3$ and all classes of the sphere to stem 72: 29 verdicts (26 in the reader's own version, with a shorter range of filtrations), all of them already visible as $h_0^k$ in the sphere. No wrong one, but also **no known case in which the rule finds a hidden extension**. It rests on the argument of §1, not on a test.

## 7. Is it worth going on?

Only for §3, and only to show that the nine classes are no permanent cycles. That is a question about differentials, which a program can treat, and not an extension problem; this is the gain.
Needed: the sequences RP1_256 and Fphi in our engine with the facts of IWX that LWX do not have ($d_3(x_1)$, $d_5(g_3)$), then assume and refute on the five classes. We have not built this, and give no time for it. If one of the nine turns out to be permanent, the route is finished.
A small resolver of our own for stunted projective spaces took 56 seconds for $\mathbb{RP}^\infty$ to stem 60 and filtration 10 on 8 threads; its last stems are wrong (it cuts the range too early), nothing here uses it, and as LWX's tables reach far enough it is not needed.

**Second reading.** A second instance of Claude answered the question of §3 from the tables with a program of its own before it saw this note, and came to the same claim. It then found one wrong sentence in §1 and gaps in §§3 and 5, and supplied the values of $d_3$ and $d_5$, the remark on $\beta$ and the reduction to five questions. The corrected text has not been read again.

*Rests on:* the theorem of Kahn and Priddy; LWX's Ext of $\mathbb{RP}^\infty$, their map to the sphere, and their rows in the degrees (95,2), (95,4) to (95,6), (96,3), (96,4); for the possible values of $d_3$ and $d_5$ also those in stem 94; for the remark on $\beta$ its permanence and §21; for §4 also IWX, Lemma 5.65. That $h_2g_3$ is permanent is `proofs/stem-bounds.md` §6. The claim of §3 does not use the orders of §13.
*What would refute §3:* a differential onto $h_1^2g_3[1]$ in $\mathbb{RP}^\infty$, or an error in the relation $h_0^2[3]=h_1^2[1]$.
