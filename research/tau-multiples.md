# Differentials on τ-multiples, and what follows for the stems beyond 90

> 2026-12-23. Built and tested: rule H in `scripts/stems/cofibre_transport.py`, the pages after $E_4$ in `scripts/tables/ext_pages.py`, Ext of three small
> complexes in `scripts/stems/small_complexes.py`. No value here is in the atlas. The proofs are ours and nobody has refereed them. A second instance of Claude has read §1, §6, §7 and §9 on 2026-12-26: the outcome is in §10. A third has read §10 on the same day: the outcome is at its end. Open: §8.

**Two inputs used here for which we know no source over $\mathbb C$** (an argument of ours for both is in §10, unrefereed; its general ingredients have sources, named there). (1) That the map $p$ commutes with the differentials and induces $p_*$ on the associated graded groups is the geometric boundary theorem. We know it in print only
for ordinary spectra (Ravenel 2003, Theorem 2.3.4). Its proof uses only Adams resolutions and their cofibres, so it should carry over, but we have not found the motivic case stated. The notes on hidden extensions and on τ use it too. (2) Rule H needs facts about the synthetic sphere of the
$\mathbb C$-motivic Adams spectral sequence for which we know no source, so its proof is a sketch. The argument of §10 replaces the synthetic sphere by a filtered spectrum, for which only formal properties are needed.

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

Two limits. The value $w$ may be zero on $E_{r+s-1}$; the program claims a death only if it can show that no shorter differential hits $w$. And a representative $y$
in Ext with $\tau y=0$ must be known, not only a class modulo shorter differentials (any such representative will do, §10); the program starts from $r\ge3$ only where none can exist, or from a differential that this statement itself has given: there the proof finds $w$ in Ext.

**Example.** $d_2(e_0g)=h_1^2e_0^2$. In $C\tau$ the class over $h_1^2e_0^2$ has $d_2=i(c_0d_0^2)$: so $d_3(\tau e_0g)=c_0d_0^2$. The class over $c_0d_0^2$ has
$d_2=i(Pd_0^2)$: so $d_4(\tau^2e_0g)=Pd_0^2$. Both are as published (Isaksen–Wang–Xu, arXiv 2001.04511v3, after Lemma 5.12: there the second gives the first).

**Classical meaning.** $d_4(\tau^2e_0g^3)=d_0^3e_0^2$ is a differential over $\mathbb C$, but a τ-multiple of the target is hit by a shorter differential, so
classically the target is zero and nothing follows. The column `classical` says "dies" for $r>2$ only if no τ-multiple of the target is hit
earlier (`HiddenTau.lasts`). Before, it did not ask this, and four classes were wrong there: (57,10), (66,8), (105,18), (108,13).
One gap is left in `lasts` (found by a second reader, 2026-12-25): it checks the weights down to the one where the torsion of the target and of the possible sources ends, but not the torsion in the other degrees $(n,f')$, $f'<f$, that these
sources may hit. A source whose own shorter differential dies there by τ could then hit a lower τ-multiple of the target unseen. In our tables it does not happen: all 117 verdicts of the ledger that use `lasts` hold with these degrees included (replayed 2026-12-25).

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
  with $q>r$, no class of the sphere maps to the value modulo the targets of shorter differentials of tmf, and no page between is possible, then $d_r(x)\neq0$; so $d_3(d_0i^2)\neq0$, since tmf has a $d_4$. The ring Ext over $A(2)$, φ
  on generators and the differentials of tmf are published (Lin–Wang–Xu, Zenodo 14272279); their differentials of the sphere are not read. Checks (measured): the ring has
  the dimensions of our Ext over $A(2)$ in all 1,337 bidegrees of our table; $d_2$ obeys the Leibniz rule on 4,020 monomials; φ is the same however a class is written as a product,
  and it is known in 1,799 of the 1,995 bidegrees to stem 153 where both sides are nonzero. tmf speaks about 130 sources of $d_3$ and 198 of $d_4$. No contradiction with
  Isaksen–Wang–Xu to stem 90, nor with Lin–Wang–Xu to stem 126. The second is the weaker test here, since tmf is part of the same data set and they use such maps too.

## 5. Back to $\mathbb C$: targets, and classical differentials

Two rules of the ledger (`cofibre_transport.py`), and a correction.

- Rule D: a target of a differential is a permanent cycle, with its τ-multiples and the sums of targets. The ledger had not used this. It decides about 3,400 classes that were open.
- Rule C (`--classical FILE`, written by `ext_pages.py --gone`): if every class of a bidegree supports a classical differential of length at most $r$, then every τ-multiple of a τ-free
  class there supports one of length at most $r$ over $\mathbb C$; otherwise its image at τ = 1 would live longer. If only one length is possible, that is the one. So $d_r$ of tmf reaches the
  motivic ledger without a computation in mmf. The verdict rests on the published $d_2$ and products of Ext and, with `--tmf`, on tmf of Lin–Wang–Xu; the ledger marks it `+classical`.
- The length over $\mathbb C$ can be smaller than the classical one: at (95,31) $d_3(\tau^2x)$ is a class killed by τ, and $d_4(\tau^3x)$ is the classical differential. At (111,48) the target
  of $d_3(\tau x)$ is τ-free, and a $d_2$ hits its τ-multiple.
- Correction: where the table of $C\tau$ leaves a target open (`?`, four rows), beyond its last page, and for the 148 rows checked only up to page 14, the program read "nothing is hit".
  Now it reads "anything may be hit" (`Cofibre.may_be_hit`). 25 verdicts "permanent cycle" are open again; none of them contradicts a published table. Also corrected: the list of open pages
  left out a page where the image of the class in $C\tau$ is not decided; at (110,13) that made a contradiction with rule C.

Classes and τ-multiples to stem 112:

| Ledger | dies | permanent cycle | open | open classically (τ-free) |
|---|---|---|---|---|
| before | 10160 | 6223 | 6171 | 3230 |
| rule D, and the correction | 10160 | 10010 | 2640 | 2637 |
| rule C, without tmf | 10259 | 10019 | 2532 | 2530 |
| rule C, with tmf | 10293 | 10030 | 2487 | 2485 |

No contradiction with the motivic charts of Isaksen–Wang–Xu to stem 90. Every classical $d_3$ and $d_4$ of the ledger has its differential in Lin–Wang–Xu, with the change of length above in five bidegrees.
Fed back into `ext_pages.py`, the new ledger does not change the bounds of §3 (1803).

What only mmf itself can add is on the τ-torsion classes. With Ext over the motivic $A(2)$ to $t\le120$, 179 open ones have a possible nonzero image in mmf, by degree and τ-torsion, and for 161 of them mmf
has a possible target too; 28 lie beyond stem 90. This is an upper bound: the map is not computed.

## 6. Rule M: the cofibres of 2, η and ν modulo τ

`scripts/stems/complex_transport.py`; the tables of the small complexes come from `algnov` (`cofibre_tables.py` there) and are not in the repository. The proof is ours and nobody has refereed it.

Let $M$ be the cofibre of a map detected by $h\in\{h_0,h_1,h_2\}$, $j$ the bottom cell, $q$ the map to the top cell. Let $he=0$ in Ext of the sphere, $z$ in Ext of $M$ with $q(z)=e$, and
$\bar z$ its reduction in Ext of $M/\tau$. Write $B_r$ for the targets in $M/\tau$ of differentials shorter than $d_r$.

**Statement.** Suppose $z$ survives to $E_r(M)$. Then $d_r(e)$ is in $A_r=\{q(W): W \bmod \tau\in d_r(\bar z)+B_r\}$, up to targets of shorter differentials of the sphere. If moreover $d_r(\bar z)=0$,
$d_r(e)=0$, no shorter differential of the sphere hits the tridegree of $d_r(e)$, and no nonzero $j(u)$, $u$ in Ext of the sphere, reduces into $B_r$, then $z$ survives to $E_{r+1}(M)$.

**Proof.** The three maps commute with the differentials. Let $W$ represent $d_r(z)$. Its reduction represents $d_r(\bar z)$ on $E_r(M/\tau)$, and $q(W)$ represents $d_r(e)$ on $E_r(S)$: the first claim. For the
second, $q(W)$ is zero on $E_r(S)$, so zero in Ext as nothing shorter hits its degree. So $W=j(u)$, and it reduces into $B_r$. By assumption $W=0$. ∎

To compute $A_r$: $w=q(W)$ has $hw=0$ and $i(w)=\mathrm{top}(W\bmod\tau)$. If that is zero, $W\bmod\tau=j(v)$, and $w=\tau w'$ with $hw'=p(v)$. The program takes every $w$ with these properties, so perhaps too many.

- $\bar z$ can survive where $z$ does not, if $j(u)$ is a multiple of τ. So the condition on $j(u)$ is needed, and the program stops where it fails.
- $\bar z$ is known from $i(e)$ only up to $j(\mathrm{Ext}(C\tau))$, and the reductions of the lifts of $e$ are one coset of $j(i(\mathrm{Ext}(S)))$. A statement is kept only if it holds for every coset that is possible.
- The values on page $r$ are those possible if $e$ survives to $E_r$. If there is none, $e$ dies before.

Classes and τ-multiples to stem 112 that this settles, with tables of the complexes to stem 115 ($d_r$ with $r\le14$; beyond that page nothing is claimed) and of $C\tau$ to stem 115:

| Stems | open before | settled by the longer tables of $C\tau$ | settled by rule M and what follows | open now | of these with fewer pages |
|---|---|---|---|---|---|
| 1–59 | 195 | 10 | 38 | 147 | 51 |
| 60–90 | 757 | 45 | 30 | 682 | 244 |
| 91–112 | 1535 | 94 | 49 | 1392 | 395 |

The second gain has a simple cause: in the file of maps used before, 662 values of $p$ were not known; the tables of `cmot` have them (`--tables`).

- To stem 90 all 123 newly settled classes agree by position with the charts of Isaksen–Wang–Xu, which are not an input. For 16 of the permanent cycles that only means: no differential from there in print.
- On what other rules had decided there is no disagreement: 9,442 differentials (for 262 the rule leaves several values) and 288,062 pages with $d_r=0$. The program makes this comparison in each run and
  stops at the first disagreement.
- Rule M gives no classical differential $d_r$ with $r\ge3$. The bounds of §3 fall in two stems, 93 (13 to 12) and 94 (11 to 10), sum 1803 to 1801, because of one $d_3$ at (94,17). It is not from rule M but
  from the longer tables; Lin–Wang–Xu have a $d_3$ there too.
- Above stem 59 the rule mostly ends where the survival of $z$ is not proved.
- A fault found on the way, in `ext_pages.py`: it read the page of a verdict of rule C as the classical page. At (64,14) $d_3(\tau x)$ is a class killed by τ, and the classical differential is a $d_4$. Now it
  leaves these verdicts out. The bounds published in §3 are the same with the corrected program.

- Corrected on the same day: the first version excluded a page if the value *may* be hit by a shorter differential. That needs a proof that it is hit (`Sphere.proved`). Three verdicts were not proved,
  at (63,10) and (95,28), and are open again; two others came out of the correction, and 690 instead of 827 classes have fewer pages.

## 7. Rule P: products by permanent cycles

`scripts/stems/product_transport.py`, used by `complex_transport.py --products DIR`. The proof is ours and nobody has refereed it.

**Statement.** Let $a$ be a permanent cycle of the sphere over $\mathbb C$, $B_r$ the targets of differentials shorter than $d_r$.

1. Products and sums of permanent cycles are permanent cycles.
2. Let $e$ survive to $E_r$, and let $d_r(ae)=v$ be known. Then $d_r(e)$ is a class $t$ with $at\in v+B_r$. If $v\notin B_r$, then $e$ does not survive to $E_{r+1}$.
3. Let $e=ay+c$, $c$ a permanent cycle, and let $y$ and $e$ survive to $E_r$. Then $d_r(e)=a\,d_r(y)$ on $E_r$.

**Proof.** The Adams spectral sequence of the sphere is multiplicative and $d_r(a)=0$, so $d_r(ax)=\pm a\,d_r(x)$ on $E_r$ for each $x$ that survives to $E_r$; the sign does not matter mod 2. That is 3, and 1 follows with
$d_r=0$ for all $r$. For 2: $a\,d_r(e)=v$ on $E_r$ means $at-v\in B_r$ in Ext for each representative $t$ of $d_r(e)$. If $e$ survived to $E_{r+1}$, then $d_r(e)=0$, so $v=0$ on $E_r$. ∎

**What has to be proved, and what may only be possible.** $B_r$ is not known exactly. The program has two spaces: $L_r$ is what a known differential hits, $H_r$ is all that may be hit, with $L_r\subseteq B_r\subseteq H_r$.

| Used as | Needs | Where it fails |
|---|---|---|
| $a$ is a permanent cycle | a verdict of the ledger; $h_0$ is 2 | the factor is not used |
| a product is zero, or is a given class | an entry of the table | `?` is not zero, and nothing follows |
| $at\in v+B_r$ | replaced by $at\in v+H_r$ | more values stay possible |
| $v\ne0$ on $E_r$ | $v\notin H_r$ | $e$ may live longer |
| $d_r(e)=0$ on $E_r$ | the value is in $L_r$ | the page stays possible |

Each line has a test in `tests/test_product_transport.py`.

**The tables.** `spheres-ext-tables/232`, format 2, from the resolution of `cmot` (`cmot_tables`, commit 12b34b1), not in the repository: products by 30 factors of the sphere, complete to stem + filtration 232. The program
compares weight and τ-torsion of each class with the table of the atlas, which is complete to 231, and concludes nothing where a product or a target lies above 231. Of the 30 factors 17 are permanent cycles in the ledger:
$h_0,\dots,h_3$, $c_0$, $c_1$, $d_0$, $n$, $\tau g$, $h_2g$, $Ph_1$, $Ph_2$, $Pc_0$, $Pd_0$, $P^2h_1$, $P^2h_2$, $P^2c_0$. The others are not used.

**Result**, together with rule M (classes and τ-multiples to stem 112):

| Stems | open before | new permanent cycles | new sources of a differential | open now | of these with fewer pages |
|---|---|---|---|---|---|
| 1–59 | 147 | 25 | 14 | 108 | 57 |
| 60–90 | 682 | 61 | 113 | 508 | 350 |
| 91–112 | 1392 | 124 | 230 | 1038 | 504 |

- Known differentials: rule P alone is compared with 9,704 of them (for 56 it leaves several values) and with 15,454 pages with $d_r=0$; no disagreement.
- Blind test against the charts of Isaksen–Wang–Xu to stem 90, which are not an input: 434 of their differentials with a named source are forced (409 before rules M and P), 268 of their named survivors; no contradiction.
  By position: all 127 new sources have the $d_r$ in print. Of the 86 new permanent cycles 38 are on their $E_\infty$, for 44 there is no differential from there in print, and for 4 the printed one belongs to another class.
- The test first showed four contradictions, among them $h_1h_6d_0$ at (78,6). They were faults of the test: a name in print holds up to classes of the same degree, and the test left out τ-multiples. The product table gives
  $h_1h_6d_0=x+\tau T_1$, $x$ the class that had the name, and $d_2(x)=d_2(\tau T_1)$. In the other three the same happens (at (83,5) $d_2(\tau h_2e_2)$ is still open in the ledger).
- Against Lin–Wang–Xu, beyond stem 90 (τ-free source and target): 62 agree, one is open there, and for 31 $d_4$ of τ-multiples they have no $d_4$. In each such case there are classes in the degree of the target that they have hit by
  a $d_2$ or $d_3$, so nothing contradicts; for 11 of the 18 targets the ledger itself has the shorter differential, onto a τ-multiple of the target.
- The bounds for the stems 91 to 152 do not change (1801). Rule P passes no classical differential to `ext_pages.py`; as an experiment, 39 of them were added by hand, and the bounds stayed the same.
- None of the open factors 2 in the stems 94, 98, 101, 104, 105 is settled; some of the classes in question have fewer possible pages. Stem 123 is beyond the ledger.

## 8. Open

1. mmf on the τ-torsion classes (§5). It needs φ over $\mathbb C$ and the Adams differentials of mmf on τ-torsion classes. The source looked at, arXiv 2302.09123v1, computes the
   motivic Adams–Novikov spectral sequence and proves two Adams differentials (Proposition 3.19); for the others it refers to Isaksen's *Stable stems*, not read for this. Ext over the motivic $A(2)$ beyond
   $t=120$ needs a change of `ext_motivic.py`, which stops with an error at 140.
2. $d_3(Q_2)$: that $Q_2$ is not a permanent cycle follows from a hidden ν-extension (`research/hidden-extensions.md` §3; its §4 has two more rules, E and K, after which 1071 classes are open, and 906 after its §5; the 14 verdicts of the table in §7 that were taken back in §4 are proved there again); the length of its differential is open. It maps to a zero group of tmf. A small complex may decide it; that needs the differentials of the complex smashed with $C\tau$, so `algnov` for modules (§6 has it).
3. Factors that are not permanent cycles, by the full Leibniz rule: $e_0$, $f_0$, $i$, $j$, $k$, $h_4$, $h_5$, … (§7 uses only permanent ones).
4. A reading of §1, §6, §7, §9 and §10 by a person who knows the subject. Other instances of Claude have read all five (§10).

## 9. The rules of the transport from $C\tau$ to the sphere

What `scripts/stems/cofibre_transport.py` uses, beside rules H, D and C above, M and P (§6, §7), E and K (`research/hidden-extensions.md`) and F (`research/stems-procedure.md`). The arguments are short and ours; nobody has refereed them. They use the
geometric boundary theorem over $\mathbb C$, see the caveat at the top of this note.

**Degrees.** A class has (stem, Adams filtration, weight) $(n,f,w)$, and $d_r$ goes from $(n,f,w)$ to $(n-1,f+r,w)$. The bottom cell $i$ keeps $(n,f,w)$. The top cell induces the connecting map $\delta$ on Ext, from
$(n,f,w)$ to $(n-1,f+1,w+1)$. Both were compared with the tables (2026-12-22): $i$ in all 20,986 rows; $\delta$ in all 4,001 rows, where the generator $g$ of τ-order $t$ that the table names stands for $\tau^{t-1}g$, so that its weight is shifted by $t$.

**Exactness.** From the long exact sequence of Ext, $\ker i=\operatorname{im}\tau$ and $\operatorname{im}\delta=\ker\tau$.

**The boundary theorem.** Ravenel, *Complex Cobordism*, 2nd ed., Theorem 2.3.4, p. 54 (read), for $W\to X\to Y\xrightarrow{h}\Sigma W$ with $E_*(h)=0$: (b) there are maps $\delta_r$ of the pages with $\delta_rd_r=d_r\delta_r$, $\delta_2$ being the connecting
homomorphism; (c) $\delta_\infty$ is a *filtered* form of $\pi_*(h)$, so between the last page and homotopy the filtration may jump. The rules use (b) only. Its hypothesis holds here because τ is injective on the homology $\mathbb F_2[\tau]$ of a point.

"Dies" means: is not a permanent cycle. "Survives" means: is a permanent cycle; it may still be hit.

| Rule | Statement | Reason |
|---|---|---|
| B1 | $i(x)$ supports a $d_r$ in $C\tau$ ⇒ $x$ dies | naturality of $i$ |
| B1* | B1, and no $d_q$ with $q<r$ is possible ⇒ the page is $r$ | the earlier targets are zero |
| B1! | B1*, no differential shorter than $d_r$ can hit the target's degree in $C\tau$, and the target has exactly one preimage under $i$ ⇒ $d_r(x)$ is that preimage | $i(d_r(x))$ is the target in Ext, not only on $E_r$ |
| B2 | $i(x)$ is a *proved* permanent cycle, and no possible target lies in $\ker i$ plus what $i$ sends to targets of shorter differentials ⇒ $x$ survives | naturality and exactness |
| T0 | $x=\delta(y)$, $y$ a *proved* permanent cycle of $C\tau$ ⇒ $x$ survives | the boundary theorem (b) |
| T1, T3 | below | the same |
| Z | every degree that a differential out of $x$ could reach is zero ⇒ $x$ survives | the table of Ext |
| L | $h_i$ ($i\le3$) times a permanent cycle is one | Leibniz rule |
| tau | τ times a permanent cycle is one | $d_r$ is linear over τ |

A `?` or `-` after a rule in the ledger marks a class that stays open there. The span of the listed differentials is used, not only the listed pairs, and $d_r(x)=d_r(x+p)$ for a permanent cycle $p$. Rule L is not used backwards: if $h_ix$ dies, $x$ need not have the same page, and a target of $x$ may be killed by $h_i$.

**T1 and T3: the top cell at the target.** Let $x$ survive to $E_r$ and $x=\delta(z)$; such a $z$ exists exactly when $\tau x=0$. Let $R(z)$ be the first page on which $z$ supports a nonzero differential, ∞ if there is none.

- T1: $d_r(x)=0$ for every $r<R(z)$. For $R(z)=\infty$ this is T0.
- T3: if $R=R(z)$ is finite, $x$ survives to $E_R$ and $\delta(d_Rz)\neq0$ on $E_R$ of the sphere, then $d_R(x)=\delta(d_Rz)$, so $x$ dies.

*Proof.* For $r<R(z)$ the class $z$ lives on $E_r$ and $d_r(z)=0$, so $d_r(x)=d_r(\delta z)=\delta(d_rz)=0$. For $r=R$ the same identity gives $d_R(x)=\delta(d_Rz)$. Whether this is zero on $E_R$ of the sphere is a question of its own. ∎

*The lift is not unique.* Two lifts differ by some $i(u)$, and if both live on $E_r$, then $\delta(d_r(z+i(u)))=\delta(d_rz)$, because $\delta(d_r(i(u)))=d_r(\delta i(u))=0$; $u$ itself need not live on $E_r$ of the sphere. So the value in T3 does not depend on the lift, but $R(z)$ does: for each page, one lift with $d_r=0$ is enough, and all lifts have to be looked at.

**What has to be proved before a rule may speak.** Each line was once a fault of the program, and most were found by the blind test.

1. A row "no differential" of a table of $C\tau$ that was followed to page 14 is not a permanent cycle. B2, T0 and T1 need the proof (`zero_through = all`, below).
2. A degree outside the computed range is unknown, not zero.
3. A free generator has multiples by all powers of τ, also in weights below those that a table lists.
4. A statement about a sum of two classes says nothing about each of them. For $\ker i$ too, sums have to be tested, not only basis elements.
5. A forced differential over $\mathbb C$ whose target is τ-torsion says nothing classically.
6. A count needs its unit: generators, or generators with all their τ-multiples.

**When all $d_r$ vanish on a class of $C\tau$** (`zero_through = all`; `scripts/cmot_basis.py` and `NOTE.md` of `algnov`). The last computed page is 14.

1. In every degree that a longer differential could reach, nothing is left on $E_{15}$.
2. The set contains the targets of differentials and is closed under sums and under $h_0,\dots,h_3$.
3. Division: let $a$ be a power of one of $h_0,\dots,h_3$, and let all $d_q$ vanish on $ax$. Suppose $r>14$ is the first page with $d_r(x)\neq0$, represented by $v\neq0$ on $E_{15}$. Then $av$ lies in the span of targets of $d_q$ with $14<q<r$. If the
   classes that could support those are already in the set, $av=0$. So if multiplication by $a$ is injective on $E_{15}$ there, $v=0$, a contradiction. Injectivity on $E_2$ would not be enough; the program tests $E_{15}$.

   The program takes $r\le n$, $n$ the stem, as a bound for the length of a differential. That note does not argue this; §10 does.

**Checks** (measured 2026-12-22 and 2026-12-23, stems to 113). Two readers for two independent formats of the input give the same differential for all 192 classes for which both name one, in the stems to 45. T3 reaches 67 classes; the bottom cell had decided all of them, with the same page and the same
target. T1 gave 14 new permanent cycles and narrowed 255 classes. The published differentials, compared by ranks in each bidegree (`scripts/stems/cofibre_published.py`), contradict no verdict in 392 bidegrees.

## 10. A second reading, and two gaps closed

A second instance of Claude has read §1, §6, §7 and §9 on 2026-12-26, with the task to refute them. This is not a referee's report. No rule was refuted. The arguments of this section are its own, and nobody has refereed them.

| Rule | Outcome |
|---|---|
| H (§1) | holds; its two inputs are argued below |
| M (§6), P (§7) | hold as stated |
| B1, B1*, B2, T0, T1, T3, Z, L, tau (§9) | hold; the reason for the independence of the lift in T3 was incomplete and is corrected |
| B1! (§9) | a hypothesis was missing in the text; the program had it (`unique_preimage` refuses a degree that may be hit) |
| `zero_through = all` (§9) | holds; the bound $r\le n$ is argued below |

**Why B1! needs its hypothesis.** A class $i(w)$ can be hit in $C\tau$ before $w$ is hit in the sphere. Example: $d_2(d_0e_0)=h_1^2d_0^2$ and $d_3(\tau d_0e_0)=Pc_0d_0$ in the sphere (the second: Isaksen, *Stable stems*, Table 20, at (31,8,17)), but in
$C\tau$ the class of $(31,9,17)$ over $h_1^2d_0^2$ has $d_2=i(Pc_0d_0)$. So on $E_3(C\tau)$ the class $i(Pc_0d_0)$ is zero and $Pc_0d_0$ is not zero on $E_3$ of the sphere, and a value read on $E_3(C\tau)$ in this degree would determine $d_3$ only up to $Pc_0d_0$.

**A filtered spectrum in place of the synthetic sphere.** Let $H$ be the motivic spectrum of $\mathbb F_2$ over $\mathbb C$, $\mathbb M=\mathbb F_2[\tau]$ its coefficients and $A$ its dual Steenrod algebra, which is free over $\mathbb M$. Fix a weight $w$. For a finite cell object $X$ over the 2-completed sphere (τ exists only there; smashing with $H$ does not see the completion) let
$C^s(X)$ be the spectrum of maps from $S^{0,w}$ to $H^{\wedge(s+1)}\wedge X$, a cosimplicial spectrum in $s$, and let $D_k(X)=\operatorname{Tot}(\tau_{\ge k}C^\bullet(X))$, with $\lambda:D_{k+1}(X)\to D_k(X)$.

1. The cofibre of λ is $\operatorname{Tot}$ of the Eilenberg–MacLane spectra of $\pi_kC^\bullet(X)$, so its homotopy in stem $n$ is Ext of $X$ in stem $n$ and filtration $k-n$. The spectral sequence of the filtered spectrum $D(X)$ is the Adams spectral sequence from $E_2$ on, with the pages renumbered by one
   (Deligne's décalage). Two published statements give this. The tower $\operatorname{Tot}_s$ of the cobar construction is the Adams tower, in any presentable symmetric monoidal stable ∞-category: Mathew, Naumann and Noel, arXiv 1507.06869v2, Proposition 2.14, p. 10. And for a cosimplicial spectrum the
   spectral sequence of $\operatorname{Tot}(\tau_{\ge k}C^\bullet)$ is the one of the Tot tower with $E_r\cong E_{r+1}$ for $r\ge1$, differentials included: Levine, arXiv 1311.4179v3, Proposition 6.3, p. 34. The same for a filtered object of any stable ∞-category with a t-structure and sequential limits and colimits: Antieau, arXiv 2411.09115v1, Theorem 1.1, p. 2.
   The abutment: $\pi_kC^s(X)$ is zero for $k$ below a bound that does not depend on $s$, since $A$ and $\mathbb M$ live in stems $\ge0$. So $D_k(X)=\operatorname{Tot}C^\bullet(X)$, the $H$-completion of $X$, for small $k$, and $\lim_kD_k(X)=0$.
2. Let $X\to Y\to Z$ be a cofibre sequence that is short exact in $H$-homology. As $A$ is free over $\mathbb M$ (Dugger and Isaksen, *The motivic Adams spectral sequence*, Lemma 7.3, p. 20), $\pi_kC^s$ is short exact for all $k$ and $s$. Hence $\tau_{\ge k}C^s$ is a cofibre sequence, and so is $D(X)\to D(Y)\to D(Z)$. On the cofibres of λ its boundary map is the connecting map of Ext, which raises the filtration by one.
3. This applies to $S^{0,-1}\xrightarrow{\tau}S\to C\tau$, since τ is injective on $\mathbb M$ with quotient $\mathbb F_2$, and to $S\xrightarrow{j}M\xrightarrow{q}$ top cell for the cofibres $M$ of 2, η and ν.

*The boundary theorem.* By 2 and 3 the top cell $p$ is a map of filtered spectra $D(C\tau)\to\Sigma D(S^{0,-1})$. So it commutes with all differentials and is the connecting map on $E_2$. This is statement (b) of Ravenel's theorem over $\mathbb C$. Statement (c), on the elements, follows too: if $\alpha\in\pi_n(C\tau)$ is detected by $z$ in filtration $f$, it lifts to $\pi_nD_{n+f}(C\tau)$ with reduction $z$; the image of the lift in $\pi_{n-1}D_{n+f}(S^{0,-1})$
reduces to the image of $z$ under the connecting map, in filtration $f+1$. So $p(\alpha)$ has filtration at least $f+1$ and is detected there by that class, if it is not hit. ∎

*Rule H.* Read $\pi(D(S))$ for $\pi(\nu S)$ in the proof of §1. It uses the following facts, and no product on $D$.

- $\pi$ of the cofibre of λ is Ext, a class survives to $E_r$ exactly if it lifts to the cofibre of $\lambda^{r-1}$, and the reduction of the boundary of such a lift is a value of $d_r$. This is 1.
- *Each representative $y$ of $d_r(x)$ in Ext is the reduction of $\partial_{r-1}(\tilde x)$ for some lift $\tilde x$.* Write $D_k/D_{k+r-1}$ for the cofibre of $\lambda^{r-1}$, with $x$ in $\pi(D_k/D_{k+1})$. Two lifts of $x$ differ by an element of $\pi(D_{k+1}/D_{k+r-1})$, and every such element occurs. The reductions of the
  boundaries of these elements are, by definition, all targets of the $d_q$ with $q<r$ in this degree, sums of several included. So the reductions for all lifts are the whole coset $d_r(x)$.
- *$U_2$ can be chosen with $\lambda U_2=\tau Y$ and $i(U_2)=\partial z$.* Here $Y$ is an element of $\pi(D(S^{0,-1}))$. Leave $D$ out of the notation and write $S'$ for the next step of the filtration of $S$, so that $S'\xrightarrow{\lambda}S\to S/\lambda$. Let $P$ be the cofibre of the composite $S^{0,-1}\xrightarrow{\tau}S\to S/\lambda$. It is also the composite
  $S^{0,-1}\to S^{0,-1}/\lambda\xrightarrow{\tau}S/\lambda$, so $P$ is the pullback of $C\tau/\lambda$ and $\Sigma S^{0,-1}$ over $\Sigma S^{0,-1}/\lambda$. The pair $(z,Y)$ has equal images there and comes from some $u\in\pi(P)$. Let $U_2$ be the image of $u$ under $P\to\Sigma S'$. The composite $P\to\Sigma S'\xrightarrow{\lambda}\Sigma S$ is
  $P\to\Sigma S^{0,-1}\xrightarrow{\tau}\Sigma S$, so $\lambda U_2=\tau Y$. The maps $S\to C\tau$ and $S^{0,-1}\to0$ give a map from the sequence $S^{0,-1}\to S\to S/\lambda$ to $0\to C\tau\to C\tau/\lambda$; on the cofibres of the composites it is $P\to C\tau/\lambda$, $u\mapsto z$, and it commutes with the maps to $\Sigma S'\to\Sigma C\tau'$, so $i(U_2)=\partial z$.
  Both are compatibilities of one functor, so no sign has to be chosen. ∎

*A printed relative of Rule H.* Ma, arXiv 2309.14650v3, Theorem 2 (p. 5), is a theorem on a fibre sequence $X\to Y\to Z$ of filtered spectra: under a condition on lifts there are classes with $d_\alpha(y)=i_*x$, $d_{\alpha'}(x)=j_*z$ and $d_{\alpha+\alpha'}(p_*y)=z$. For $Y=D(S^{0,-1})$, $Z=D(S)$, $X=\Sigma^{-1}D(C\tau)$, with $\alpha=r-1$ and $\alpha'=s-1$, this is the pattern of Rule H,
with the same length $r+s-1$. It does not replace our proof: it says that such classes exist, while Rule H starts from a given $z$ and names the value by the sets $W_q$. It also supposes that $\pi_nD_k$ is zero for large $k$, which fails in stem 0 (the powers of $h_0$); one would have to pass to $D_k/D_K$ for a large $K$.

**The length of a differential of $C\tau$.** Claim: Ext of $C\tau$ is zero in stem $m>0$ and filtration $f\ge m+2$. So a $d_r$ from stem $n\ge2$ and filtration $f$ has $f+r\le n$, and in stem 1 the only class is $h_1$, a permanent cycle: $r\le n$ in all cases.

*Proof.* Ext of $C\tau$ is $\operatorname{Ext}_P^{s}(\mathbb F_2,Q^k)$ with $f=s+k$, where $P=\mathbb F_2[\xi_1^2,\xi_2^2,\dots]$ and $Q=\mathbb F_2[q_0,q_1,\dots]$, $q_i$ in internal degree $2^{i+1}-2$. In $Q/q_0$ the part of degree $k$ in the $q_i$ begins in internal degree $2k$, and the reduced part of $P$
begins in degree 2. So $\operatorname{Ext}_P^s(\mathbb F_2,(Q/q_0)^k)$ begins in internal degree $2s+2k$, that is in stem $s+2k\ge f$: it is zero for $f$ greater than the stem. By the long exact sequence of $0\to Q\xrightarrow{q_0}Q\to Q/q_0\to0$, multiplication by $q_0$, from filtration $f$ to $f+1$ in stem
$m$, is injective for $f\ge m+2$. But $q_0^{-1}Q$ is $\mathbb F_2[q_0^{\pm1}]\otimes P$ as a comodule, so $q_0^{-1}\operatorname{Ext}$ is zero in stems $m>0$. ∎ In the tables of `cmot` (stem + filtration to 232, 242,149 classes in positive stems) even $f\le m$ holds throughout.

**Small cases looked at.** Rule H on $d_0e_0$ (above) and on $e_0g$ (§1). Rules M and P were tried on single classes only (multiples of $h_4$, $e_0$ and $f_0$ below stem 30), not on all; no counterexample. The programs were read for the hypotheses named here and not run again.

**A reading of this section.** Another instance of Claude (not the author of this section) has read it on 2026-12-26, with the task to refute it. This is not a referee's report. No step was refuted; four were incomplete and are completed above: the category in which $X$ lives, the convergence, the second bullet for sums of several shorter differentials, and the two relations
for $U_2$. The statement on the abutment and statement (c) were missing.

- *Read at the place:* the statements quoted from Levine, from Mathew, Naumann and Noel, from Antieau and from Ma, on the pages named (statements, not the proofs; Levine in the arXiv version, not compared with the printed one), and Lemma 7.3 of Dugger and Isaksen.
- *Worked by hand:* the indices of $d_2(h_4)=h_0h_3^2$ in $D$ (from step 16 to step 17, target in stem 14 and filtration 3); the example $d_0e_0$ for B1!, whose $d_2$ on $C\tau$ is in the machine table of Isaksen, Wang and Xu at (31,9,17), and whose $d_3$ in the sphere is in *Stable stems*, Table 20; the length of the differentials of $C\tau$, with stem 1 apart.
- *Without a printed source:* the boundary theorem over $\mathbb C$ in this form and Rule H. Both rest on the arguments of this section.
