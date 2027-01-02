# Stem 95: what a lift to $\mathbb{RP}^\infty$ says about $4c$ and $2D$

> 2027-01-02, by Claude. Ours, unrefereed. Notation as in [`proofs/stems-push.md`](../proofs/stems-push.md) §§21, 25: $c$ on $h_2g_3$ (95,5), $D$ on $\Delta h_1h_3h_6$ (95,7), $\beta$ on $h_1x_{94,8}$, $b=2\beta$; $F^k$ is Adams filtration at least $k$. Everything is at 2.
> LWX = the tables of Lin, Wang and Xu (Zenodo 14875701); IWX = Isaksen, Wang, Xu, arXiv 2001.04511v3. $x[k]$ is a class over $x$ on the cell $k$, in LWX's naming.

**Result: nothing is decided, and the route is not worth building** (§8, which sharpens §3: only two classes matter, $e_2[15]$ and $v_{266}$; the others on its list are permanent). What the route gives:

- Nothing is lost by lifting. By Kahn and Priddy $\pi_{95}(S)$ is a direct summand of $\pi_{95}(\mathbb{RP}^\infty)$, so $4c=0$ exactly if some lift $\tilde c$ has $4\tilde c=0$ (§1).
- **A criterion for $4c\ne0$** (§3). In $\mathrm{Ext}(\mathbb{RP}^\infty)$ the extension by 4, hidden in the sphere, is visible on half of the possible lifts: $h_0^2\cdot g_3[3]=h_1^2g_3[1]$, which survives.
  So if $4c=0$, then $e_2[15]$ or $v_{266}$, both in (95,4), is a permanent cycle (§8). The first form, with nine classes (§3), is true but empty, because one of them, $h_1h_6[31]$, is permanent.
- It works in one direction only. A permanent cycle among the two would prove nothing.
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

*True but empty: $h_1h_6[31]$ is permanent (§8). Use the claim of §8.*

**What would have to be shown** (superseded by §8: $h_1h_6[31]$ and $y$ are permanent, and only $e_2[15]$ and $v_{266}$ remain). That none of $h_1h_6[31]$, $e_2[15]$, $v_{266}$, $e_2[15]+y$, $v_{266}+y$ with $y=d_1[63]+h_6v_{28}$ is a permanent cycle. The next differentials have few possible values:

- $d_5$ on the eight classes lies in the span of $h_0x_{91,8}[3]$ and $v_{294}$ in (94,9). $v_{295}$ is out, because it goes to $x_{94,10}$ under $\lambda$ and $\lambda(x)$ is permanent. $h_0^8h_6[31]$ (open from $d_4$) is out, because $h_0^2x=0$ on $E_3$ while $h_0^{10}h_6[31]$ (94,11) is not 0 on $E_5$.
  If $x_{94,10}[1]=h_1v_{294}$ (95,10) is not 0 on $E_5$, only 0 and $h_0x_{91,8}[3]$ remain, as $d_5(h_1x)=0$ for all eight. The proviso is real: LWX leave two classes of (96,7) open from $d_3$, which could hit it.
- $d_3(h_1h_6[31])$ is 0 or $h_4v_{192}+x_1[15]$ in (94,5). $\lambda$ leaves the sums with an even number of $h_4v_{192},x_1[15],h_1g_3[1]$ and an even number of $n[63],h_6v_{27}$; $h_0$, $h_1$ and $h_2$ exclude the others.

**The class $h_1h_6[31]$ cannot be waved away.** Large jumps of filtration under $\lambda$ do occur in this stem. $\beta$ has filtration 9, so it has a lift of filtration at most 8. All classes of (95,7) and (95,8) support a $d_2$ or $d_3$, so the lift has filtration at most 6, and $\lambda$ raises it by 3 or more.
It can be taken on none of the classes that LWX know to be permanent: $h_1h_4^2h_6[1]$, $h_1h_6v_{24}$ and $nh_6[1]$ are images from the fibre and can be subtracted, $h_0g_3[3]$ goes to $h_0h_2g_3$, and $\lambda$ of an element on $h_1^2g_3[1]$ is $\nu\theta_4\theta_5$ up to images of $F^7$, hence not on $h_1x_{94,8}$.
So at least one class that LWX leave open in (95,2), (95,4), (95,5) or (95,6), with $\lambda=0$ in Ext, is permanent. By §8, $h_1h_6[31]$ and $d_1[63]+h_6v_{28}$ are such classes; whether the lift of $\beta$ is on one of them we do not know.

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

The note of the same day on $\theta_5$ by the quadratic construction ([`stem-95-two-groups.md`](../proofs/stem-95-two-groups.md)) finds $\eta q\theta_5=0$ and $2D\in\{0,b\}$. Nothing here contradicts it. With it only $4c$ is open, and §3 is about exactly that.

## 6. Tests

- *The relation in stems where the answer is known.* $4\nu^*\ne0$ in stem 18: both possible lifts of $h_2h_4$ have $h_0^2\ne0$ (18,4), as it should be. For $h_2g$ (23,5) the product $h_0^2$ is 0 or hit on every lift, although $4\nu\bar\kappa=\eta^3\bar\kappa\neq0$. So the criterion can be silent where the multiple is not zero. For $h_2g_2$ (47,5) it is silent too; there we compared with no known value.
- *By machine.* The rule "if $h_0^k\ne0$ on $E_\infty$ for every class that can carry a lift, then $2^k$ times the element is not 0", for $k=1,2,3$ and all classes of the sphere to stem 72: 29 verdicts (26 in the reader's own version, with a shorter range of filtrations), all of them already visible as $h_0^k$ in the sphere. No wrong one, but also **no known case in which the rule finds a hidden extension**. It rests on the argument of §1, not on a test.

## 7. Is it worth going on?

*First answer, before §8, which says no. Its count of classes and its last condition are superseded.*

Only for §3, and only to show that the nine classes are no permanent cycles. That is a question about differentials, which a program can treat, and not an extension problem; this is the gain.
Needed: the sequences RP1_256 and Fphi in our engine with the facts of IWX that LWX do not have ($d_3(x_1)$, $d_5(g_3)$), then assume and refute on the five classes. We have not built this, and give no time for it. If one of the nine turns out to be permanent, the route is finished.
A small resolver of our own for stunted projective spaces took 56 seconds for $\mathbb{RP}^\infty$ to stem 60 and filtration 10 on 8 threads; its last stems are wrong (it cuts the range too early), nothing here uses it, and as LWX's tables reach far enough it is not needed.

**Second reading.** A second instance of Claude answered the question of §3 from the tables with a program of its own before it saw this note, and came to the same claim. It then found one wrong sentence in §1 and gaps in §§3 and 5, and supplied the values of $d_3$ and $d_5$, the remark on $\beta$ and the reduction to five questions. The corrected text was read again with §8.

*Rests on:* the theorem of Kahn and Priddy; LWX's Ext of $\mathbb{RP}^\infty$, their map to the sphere, and their rows in the degrees (95,2), (95,4) to (95,6), (96,3), (96,4); for the possible values of $d_3$ and $d_5$ also those in stem 94; for the remark on $\beta$ its permanence and §21; for §4 also IWX, Lemma 5.65. That $h_2g_3$ is permanent is `proofs/stem-bounds.md` §6. The claim of §3 does not use the orders of §13.
*What would refute §3:* a differential onto $h_1^2g_3[1]$ in $\mathbb{RP}^\infty$, or an error in the relation $h_0^2[3]=h_1^2[1]$.

## 8. Feasibility: is the route worth building? (2027-01-02)

> By Claude; ours, unrefereed. Since §3 was written, $2D=0$ is proved for some $D$ ([`stem-95-two-groups.md`](../proofs/stem-95-two-groups.md)), so only $4c=\nu\theta_4\theta_5$ is open. $s$ is the additive section of §1, $\theta_4,\theta_5$ and all elements of $\pi_{32}$ have $2x=0$.

**Result.** Four of the classes of §3 are permanent cycles, by Toda brackets on elements $s(x)$. Read literally, §3 is therefore empty: $h_1h_6[31]$ is permanent and nothing follows. But elements on these four can be subtracted, and a sharper claim is left with **two classes instead of nine**.

**Claim.** In the Adams spectral sequence of $\mathbb{RP}^\infty$ at 2, $E_2^{s}$ in stem 95:

1. $h_1h_6[31]$ (95,2), $d_1[63]$, $h_6v_{28}$ and $h_1h_4^2h_6[1]$ (95,4) are permanent cycles, and each carries an element $z$ with $4z=0$.
2. If $4c=0$, then $e_2[15]$ or $v_{266}$ (95,4) is a permanent cycle.

So $4c\ne0$ follows if $e_2[15]$ **and** $v_{266}$ both support a differential. If one of them is permanent, nothing follows.

*Inputs.* Kahn–Priddy only in this form: a stable map $\lambda\colon\mathbb{RP}^\infty\to S^0$ that is η on the bottom cell has an additive section $s$ on $\pi_n$ at 2, $n\ge1$; used for $n=32,62,95$. $\lambda$ raises filtration by at least 1 and on $E_2$ is LWX's map. Neither Lin's theorem nor naturality of $s$ is used.
$\pi_{32}$ has exponent 2 (IWX, Table 1); $2\theta_5=0$; $\langle2,\alpha,2\rangle\ni\eta\alpha$; Moss's theorem for threefold brackets, in the form with a module ($\mathbb{RP}^\infty$) in the first place; IWX, Theorem 2.16, state it for the sphere.

*Part 1.*

- *Elements on $h_5[1]$ have order at least 4.* One is $e\in\langle\iota_1,2,\theta_4\rangle$, with $\iota_1$ on the bottom cell. $2e=\iota_1\eta\theta_4$ is on $h_1h_4^2[1]$ (32,3), which nothing hits. All others differ from $e$ by $F^3$, as (32,2) is 0, and $2F^3\subset F^4$.
- *$x=s(\eta_5)$*, with $\eta_5$ on $h_1h_5$, has filtration at most 1, and (32,0) is 0. Both $h_1[31]$ and $h_5[1]$ go to $h_1h_5$, so it is on one of them, and as $2x=0$ it is on $h_1[31]$. Let $z\in\langle x,2,\theta_5\rangle$. By Moss, with $d_2(h_6)=h_0h_5^2$, it is on $h_1h_6[31]$. No differential crosses: the sources would be in (33,0) and (33,1) of $\mathbb{RP}^\infty$ and in (63,0) of the sphere.
  $2z=x\langle2,\theta_5,2\rangle=x\eta\theta_5$, so $4z=0$.
- *$d_1[63]$.* $s(\theta_5)$ is on $h_5[31]$ (62,1), the only class of filtration at most 1, and $d_2([63])=h_0h_5[31]$. Let $\delta\in\pi_{32}$ be on $d_1$. Then $\langle s(\theta_5),2,\delta\rangle$ has an element on $d_1[63]$; twice it is $s(\theta_5)\eta\delta$.
- *$h_6v_{28}$.* $s(\delta)$ has filtration at most 3. It is not on $h_1[31]+h_5[1]$, the one class of (32,1) that goes to 0: else its difference from $s(\eta_5)$ is an element of order 2 on $h_5[1]$. So $s(\delta)$ is on $v_{28}$, perhaps plus $h_1h_4^2[1]$, and $\langle s(\delta),2,\theta_5\rangle$ has an element on $h_6v_{28}$, perhaps plus $h_1h_4^2h_6[1]$; the last point removes that term.
- *Moss's theorem for the last two.* No differential crosses, as the sphere is 0 in stem 33 below filtration 3 and $\mathbb{RP}^\infty$ in (33,0) and (33,1). The only indeterminacy of the Massey products is $h_1h_5[1]\cdot h_5^2=h_1h_4^2h_6[1]$, for $h_6v_{28}$.
- *$h_1h_4^2h_6[1]$* carries $\iota_1y$ with $y\in\pi_{94}$, and $2\iota_1=0$.

*Part 2.* Let $4c=0$ and $\tilde c=s(c)$. If $\tilde c$ is on $h_1h_6[31]$, subtract $z$. Here $\lambda(z)$ is not on $h_2g_3$ or $h_2g_3+d_1h_6$: otherwise $2\lambda(z)=\eta\cdot\eta_5\theta_5$ is on $h_0h_2g_3$ (95,6), but $h_0h_2g_3[0]$ is not 0 in $\mathrm{Ext}(C\eta)$ and nothing hits it, so no multiple of η is on $h_0h_2g_3$.
So the rest $w$ still has $4w=0$ and $\lambda(w)$ on $h_2g_3$, perhaps plus $d_1h_6$; hence $w$ is on a class of (95,4) with an odd number of the terms $v_{266}$, $e_2[15]$, $g_3[3]$. Subtract elements on $d_1[63]$, $h_6v_{28}$ and $h_1h_4^2h_6[1]$, all killed by 4. If $g_3[3]$ is a term, $4w$ is on $h_1^2g_3[1]$, not 0, as in §3. So $w$ is on $e_2[15]$ or on $v_{266}$. $\square$

*What we know about $4c$ by now* ($\eta^2u$ up to $b$; on $A$ or in $F^{16}$, in the note on the matric bracket) does not shorten the list, since the claim starts from $4c=0$.

**The two classes that are left.** Neither is decided.

- $h_0e_2[15]$, equal to $h_0v_{266}$ on $E_3$, is permanent: $s(\beta')$, with $\beta'$ on $h_0g_3$, is on $h_0v_{242}$ up to $h_0c_3[7]$, and ν times it is on $h_0e_2[15]$. LWX have it open from $d_5$. So $h_0$ sees no differential on either class.
- *$d_5(e_2[15])$ is probably 0.* $e_2[15]=h_2X$ with $X=v_{242}+c_3[7]$ over $g_3$. If $X$ survives to $E_5$, then $\lambda(d_5X)=d_5(g_3)=h_6d_0^2$, so $d_5(X)$ contains $d_0^2[63]$ or $d_0h_6v_7$, and $h_2$ times each is hit by a $d_2$. What is missing is $d_3(X)=d_4(X)=0$; the other values are $h_4^2v_{92}$ (91,6) and $h_0h_4^2v_{92}$ (91,7). Only one of the two is possible, depending on whether $d_2(v_{255})$, which LWX leave open, hits the second.
- After $d_5$ little is left. Of the classes of stem 94 with $\lambda=0$ these can be targets: $h_1x_{92,12}[1]$ ($d_9$), $v_{332}$ ($d_{10}$), $h_0^{15}h_6[31]$ ($d_{12}$), $\Delta^3h_1g[1]$ ($d_{13}$), and for $d_6$ the sum of the two classes over $h_1x_{93,10}$, which $h_1$ speaks against.
  $h_0$ excludes the rest of the tower on $h_6[31]$, and $h_2$ excludes sums with $v_{304}$ (94,10), as $h_2v_{304}$ survives and $h_2$ kills both sources.
- One step lower, in (47,4), both classes over $h_2g_2$, $[f_1][7]$ and $g_2[3]$, are permanent (LWX).

So the route needs a differential on each class: on $e_2[15]$ probably a long one, on $v_{266}$ a $d_5$ or a longer one. Nothing is seen of either. For $e_2[15]$ the evidence points to $d_5=0$; for $v_{266}$ we have none beyond $h_0$.

**What would have to be built.** Less than §7 says.

- *Skeleton.* $\pi_{95}(\mathbb{RP}^{96})=\pi_{95}(\mathbb{RP}^\infty)$, and for the stems to 98 $\mathbb{RP}^{99}$ is enough. The 63-cell is needed, as it carries $d_1[63]$; whether fewer than 96 cells would do we did not ask. LWX's finite ones stop at $\mathbb{RP}^{12}$. Their $\mathbb{RP}^{256}$ serves.
- *Ext and maps: all there*, to stem 98 in all filtrations. On $E_2$ the sequence Fphi → $\mathbb{RP}^{256}$ → $S^0$ is exact at $\mathbb{RP}^{256}$ in all 3880 degrees tested (stems 1 to 97, filtration below 40), with λ onto and Fphi injective.
- *Code.* The engine on LWX's tables exists (`scripts/stems/lwx_engine.py`). Missing: two modules, two maps, one cofibre sequence and the question in its list; and as facts the permanent classes above, since the engine has no brackets.
- *Cost, measured.* Bases to stem 98: 4.0 s for $\mathbb{RP}^{256}$ (2791 classes), 2.6 s for Fphi (1001), with 0.3 GB. The engine as it is, with $S$, $S/2$, $C\eta$ and $P$ to stem 98 and one branch: 46 s, 0.6 GB. $P$ alone has 3267 classes, so the two new ones add less than what is there. Even at ten times this cost a run takes under 10 minutes and 6 GB.

**How likely is a result.** That the engine proves $4c\ne0$ this way: a few percent at most, a judgement and not a computation. It would have to find a nonzero differential on both classes. It is silent on $S$, $S/2$, $C\eta$ and $P$, and LWX ran their own program on $\mathbb{RP}^{256}$ and Fphi too.
What $\mathbb{RP}^\infty$ really adds is the section $s$: elements of order 2 and brackets on them, which gave all of part 1. That is work on paper. The likelier outcome of more work is that $e_2[15]$ or $v_{266}$ is permanent, and then the route is finished without an answer.

### Other computations, also long ones

*What a run must deliver.* $4c$ is 0, or on $A=h_2x_{92,10}$, or in $F^{16}$ on $E$ or $g^3m$ ([`stem-95-matric-bracket.md`](stem-95-matric-bracket.md) §4). So a proof that $d_5(h_1^2g_3[2])\ne0$ in $C\eta$ settles the group, and a proof that it is 0 does **not**: two cases in $F^{16}$ stay. The chances are our judgement.

| | Computation | What it would prove | Missing | Cost | Chance to settle $4c$ |
|---|---|---|---|---|---|
| 1 | The engine on $S,S/2,C\eta,P$ to stem 142 | contradiction to $d_5=0$: $4c\ne0$, done. Contradiction to $d_5=A[0]$: only $4c\in F^{16}$. No contradiction: nothing | nothing | 10 to 60 minutes, 3 to 5 GB, no disk | 1 % |
| 2 | The same with $\mathbb{RP}^{256}$ and Fphi | both classes die: $4c\ne0$. One permanent: nothing. One way only | little code | to stem 98 minutes; to 142 some hours at most, below 15 GB | a few % at most |
| 3 | Ext, products and maps of a new complex, such as the cofibre of $\eta\theta_4$, then the engine | $A[0]$ not hit there: $4c$ not on $A$, so only $F^{16}$. $A[0]$ hit from the upper cell: points to $4c\ne0$, still to be argued | the complex in a resolver, its maps, and a reason to pick it | 10 minutes to an hour and 3 to 11 GB per complex | 1 to 2 % each |
| 4 | Massey products over $\mathbb C$ with value in (95,11) | a bracket for $4c$ of expected filtration 11 would show $A$ or not; we have none, and the one of the matric note gives 0 | a formula in homotopy, not a program | minutes to hours, 6 GB, from the stored resolution | 1 % |
| 5 | The Novikov $d_3$ of $C\eta$ or $S/2$ near stem 95, that is, homotopy mod $\tau^2$ | whether $4c$ is on $A$, as the value is $\tau A$. Both ways, but 0 leaves $F^{16}$ | the whole method; we know no program for it | a research project, no estimate | not a run |
| 6 | $d_2$ by secondary Steenrod operations | nothing on $4c$: what is open is a $d_5$ or longer. In $\mathbb{RP}^\infty$ it would give $d_2(v_{255})$, a step towards ending the route | modules in that program | not estimated | 0 |
| 7 | `algnov` or $C\tau$ further out | nothing: $\tau A$ is 0 mod τ | nothing | 30 minutes, 11 GB to stem 129 (measured) | 0 |
| 8 | $C_2$-equivariant Ext | nothing we can name; our tables end far below stem 95 | range and an argument | not estimated | 0 |

*How the costs were found.* Row 1, measured with the engine as it is: to stem 98, 106, 112, 118 it took 46 (with one branch), 65, 90 and 131 s and 0.6, 0.7, 0.8 and 1.1 GB. That is a factor 1.4 to 1.5 in time and about 1.25 in memory for 6 stems, so about 10 minutes and 3 GB at 142; the earlier run was stopped after 15 minutes without an end, hence the wide range.
Rows 2 and 3: the sizes above, and the earlier runs of `algnov` (6 minutes to stem 96 with four complexes, 30 minutes to 129). Rows 4 and 7: [`stems-push.md`](../proofs/stems-push.md) §30.

*Why row 1 is so low.* The stems beyond 98 matter only through products with a permanent class. The search of [`stem-95-matric-bracket.md`](stem-95-matric-bracket.md) §5 went through these directly, for all permanent elements of the stems 1 to 100, and found none that decides.

*Not a run, but perhaps worth a look:* a ring spectrum in which $\nu\theta_4\theta_5$ could be seen, such as the fixed points of the Real bordism spectra behind the Kervaire invariant theorem. A nonzero image would settle $4c\ne0$ at once; zero says nothing. tmf is no help ($\pi_{95}\mathrm{tmf}=0$ at 2). We have not checked what is known in stem 95 there.

**So: stop.** None of these has a real chance, and no large run is worth starting for $4c$; length is not what is missing. The cheap rows 1 and 2 would only close a door. What could decide is a new relation in homotopy, a second description of $\eta_6\theta_4$ or of $\eta u$.

**Second reading of this section.** A fresh instance of Claude answered the question of the claim before it read the draft, with the same result, and then could not refute it. It corrected a sentence on $s(\eta_5)$, and supplied $d_4(X)$, $v_{304}$ and the $d_{12}$. It did not check the costs, and the table of other computations was written after it. A third instance reread the corrected text and found no step that fails; its corrections are in. Nobody has checked the costs and the chances.

*Rests on:* LWX's rows and products in the degrees named, machine-made; the theorem of Kahn and Priddy; IWX, Table 1, Lemmas 5.65 and 5.83.
