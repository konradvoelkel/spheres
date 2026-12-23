# Differentials on τ-multiples, and what follows for the stems beyond 90

> 2026-12-23. Built and tested: rule H in `scripts/cofibre_transport.py`, the pages after $E_4$ in `scripts/ext_pages.py`, Ext of three small
> complexes in `scripts/small_complexes.py`. No value here is in the atlas. The proof in §1 is ours and nobody has refereed it. Open: §5.

## 1. Rule H

Everything at the prime 2 over $\mathbb C$, with the cofibre sequence $S^{0,-1}\xrightarrow{\tau}S\xrightarrow{i}C\tau\xrightarrow{p}S^{1,-1}$.

**Statement.** Let $d_r(x)=y$ in the sphere, $y$ a class of Ext with $\tau y=0$. Let $z$ in Ext of $C\tau$ have $p(z)=y$. Suppose $z$ survives to
$E_s(C\tau)$. For $q\le s$ let $W_q$ be the set of classes $w$ of Ext of the sphere, in the tridegree of a $d_{r+q-1}$ of $\tau x$, with
$i(w)=d_q(z)$ modulo the targets of the $d_{q'}$ of $C\tau$, $q'<q$. If $W_q=\{0\}$ for $q<s$ and $W_s=\{w\}$, then $\tau x$ survives to $E_{r+s-1}$
and $d_{r+s-1}(\tau x)=w$ there.

**Proof.** Write $\nu S$ for the synthetic sphere, λ for its Adams parameter, so that $\pi(\nu S/\lambda)$ is Ext, and $\partial$ for the boundary maps.
$d_r(x)=y$ means: there is $Y\in\pi(\nu S)$ with $Y\equiv y$ mod λ and $Y=\partial_{r-1}(\tilde x)$ for a lift $\tilde x\in\pi(\nu S/\lambda^{r-1})$ of $x$.
Since $\tau y=0$, $\tau Y=\lambda U_2$. By the 3×3 diagram of λ and τ, $U_2$ can be chosen with $i(U_2)=\partial z$ in $\pi(\nu C\tau)$.

Claim: if $W_q=0$ for $q<s$, then $\tau Y=\lambda^{s-1}U_s$ with $U_s$ mod λ in $W_s$. For $s=2$: $i(U_2)=\partial z$ reduces mod λ to $d_2(z)$. Step: if
$U_q$ mod λ is in $W_q=\{0\}$, then $U_q=\lambda U_{q+1}$. Now $\partial z=\lambda^{q-1}V$ with $V$ mod λ a value of $d_{q+1}(z)$, and
$\lambda^{q-1}(i(U_{q+1})-V)=0$; the reduction mod λ of a $\lambda^{q-1}$-torsion class is a target of a $d_{q'}$ with $q'\le q$. So $U_{q+1}$ mod λ is in $W_{q+1}$.

Hence $\partial_{r-1}(\tau\tilde x)=\lambda^{s-1}U$ with $U\equiv w$. As $\lambda^{r+s-2}U=\lambda^{r-1}\tau Y=0$, there is $v\in\pi(\nu S/\lambda^{r+s-2})$ with
$\partial v=U$. Its image in $\pi(\nu S/\lambda^{r-1})$ differs from $\tau\tilde x$ by a class with boundary zero, that is by the reduction of a class of
$\pi(\nu S)$. So $v$ mod λ is $\tau x+c$ with $c$ a permanent cycle, and $d_{r+s-1}(\tau x)=d_{r+s-1}(\tau x+c)=w$. ∎

Two limits. The value $w$ may be zero on $E_{r+s-1}$; the program claims a death only if it can show that no shorter differential hits $w$. And $y$ must be
known in Ext, not only modulo shorter differentials; the program starts from $r\ge3$ only where none can exist.

**Example.** $d_2(e_0g)=h_1^2e_0^2$. In $C\tau$ the class over $h_1^2e_0^2$ has $d_2=i(c_0d_0^2)$: so $d_3(\tau e_0g)=c_0d_0^2$. The class over $c_0d_0^2$ has
$d_2=i(Pd_0^2)$: so $d_4(\tau^2e_0g)=Pd_0^2$. Both are as published (Isaksen–Wang–Xu, arXiv 2001.04511v3, after Lemma 5.12: there the second gives the first).

**Classical meaning.** $d_4(\tau^2e_0g^3)=d_0^3e_0^2$ is a differential over $\mathbb C$, but a τ-multiple of the target is hit by a shorter differential, so
classically the target is zero and nothing follows. The column `classical` says "dies" for $r>2$ only if no τ-multiple of the target is hit
earlier (`HiddenTau.lasts`). Before, it did not ask this, and four classes were wrong there: (57,10), (66,8), (105,18), (108,13).

## 2. What it gives (measured)

Ledger to stem 112: 329 new differentials ($d_3$ and $d_4$ on τ-multiples).

- Against the published motivic charts to stem 90, by name: 166 in range, 133 of them named there as differentials, all on the same page; for 79 the target has a name
  too, and it is the same up to classes that τ kills, the freedom of our table of names.
- Every $d_3$ and $d_4$ that the ledger calls classical (97 bidegrees and pages to stem 112) has a differential of the same length in the table of Lin, Wang and Xu.

## 3. The pages after $E_4$

`ext_pages.py` applies the Leibniz rule to each page. Blind test: published differentials to stem 90, 75, 60 or 45 as input; 190 to 326 bidegrees beyond with
a decided $d_4$ compared with Lin–Wang–Xu to stem 126, none differs. Sum of the upper bounds (log₂ of the order of the 2-primary stem) over the stems 91 to 152:

| Published input | $d_3$ only | with later pages | stems 91 to 96 |
|---|---|---|---|
| all to stem 90 | 2199 | 1770 | 8, 10, 13, 11, 21, 16 |
| no $d_r$ with $r\ge3$; rule H and the ledger instead | 2434 | 2102 | 12, 14, 19, 16, 24, 21 |
| the same and $d_3$ on $d_0^2k$ and $d_0i^2$, the two that tmf sees | | 1935 | 10, 12, 16, 14, 24, 19 |
| the same and $d_3(PIj)=0$ | | 1836 | 9, 11, 13, 11, 22, 18 |
| the same and $d_3(Q_2)$ | | 1766 | 8, 10, 13, 11, 21, 16 |
| no $d_r$ of the sphere with $r\ge3$; rule H, the ledger and tmf (§4) | 2236 | 1803 | 9, 11, 13, 11, 22, 18 |
| all to stem 90, and tmf | 2180 | 1737 | 8, 10, 13, 11, 21, 16 |

With $d_3$ published to stem 60, one later differential is enough for the whole gain: $d_4(e_0g)=Pd_0^2$, which rule H proves.
So what separates our own data from the published input is four statements about $d_3$: on (57,7) $Q_2$, (57,15) $d_0^2k$, (57,18) $PIj$ (it is zero) and
(60,18) $d_0i^2$. The set is minimal, but another set may do as well.

The bounds use the published $d_2$ and products of the classical Ext (Zenodo 8021736) and the published motivic charts of Ext (Zenodo 6987157, 6987227) in any case.

## 4. Small complexes and tmf

- `small_complexes.py`: Ext of the cofibres of 2, η and ν over $\mathbb C$ to stem 112, as $\mathbb F_2$-dimensions, from the products by $h_0,h_1,h_2$. The classical
  dimensions agree with Lin–Wang–Xu in all 9,142 bidegrees compared. How τ and the $h_i$ act across the two cells is not computed, and no differential.
- tmf (`tmf_map.py`, input of `ext_pages.py --tmf`): the unit map φ is a map of spectral sequences, so $\varphi(d_rx)=d_r(\varphi x)$. And if tmf has $d_q(\varphi x)\neq0$
  with $q>r$, no class of the sphere maps to the value, and no page between is possible, then $d_r(x)\neq0$; so $d_3(d_0i^2)\neq0$, since tmf has a $d_4$. The ring Ext over $A(2)$, φ
  on generators and the differentials of tmf are published (Lin–Wang–Xu, Zenodo 14272279); their differentials of the sphere are not read. Checks (measured): the ring has
  the dimensions of our Ext over $A(2)$ in all 1,337 bidegrees of our table; $d_2$ obeys the Leibniz rule on 4,020 monomials; φ is the same however a class is written as a product,
  and it is known in 1,799 of the 1,995 bidegrees to stem 153 where both sides are nonzero. tmf speaks about 130 sources of $d_3$ and 198 of $d_4$. No contradiction with
  Isaksen–Wang–Xu to stem 90, nor with Lin–Wang–Xu to stem 126. The second is the weaker test here, since tmf is part of the same data set and they use such maps too.

## 5. Open

1. The motivic form: mmf. What is built is classical. Over $\mathbb C$ the same argument with weights, on Ext over the motivic $A(2)$ (computed, `data/ext/motivic-c-A2-2.json`, to $t\le100$), would
   say something about τ-torsion too, and enter the ledger. It needs φ over $\mathbb C$ and the differentials of mmf (Isaksen and others, arXiv 1810.11050, 2302.09123; not read for this).
2. $d_3(Q_2)$: it maps to a zero group of tmf. A small complex may decide it; that needs the differentials of the complex smashed with $C\tau$, so `algnov` for modules.
3. Products by $c_0$, $Ph_1$, $d_0$, … over $\mathbb C$ beyond stem + filtration 100. Classically they are known (Zenodo 8021736, to stem 200) and used above; a run would
   add those of the τ-torsion classes, which are 10,521 of the 11,700 generators in the stems 91 to 112.
4. A reading of §1 by someone else.
