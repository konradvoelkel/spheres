# From Ext over $C_2$ to the groups

The Adams spectral sequence of the 2-completed $C_2$-equivariant sphere: differentials, last page and groups $M=\hat\pi^{C_2}_{s,w}$ in the coweights $c=s-w$ from −1 to 7 and the stems 1 to 25, in coweight 0 the stems 6 to 17. **The argument is ours, written by Claude; nobody has refereed it.** A second reader, also Claude, tried to refute it: no step fails, and §7 has another proof for the 15 cells. What it takes from others is in §1.

Programs: `scripts/tables/ext_c2_maps.py`, `ext_c2_adams.py`, `ext_c2_groups.py`. Result: `data/ext/c2-adams-2.json`. Entered from it: `c2_stems_adams` (15 cells) and, with §8, `c2_stems_on_cells` (5 cells). **GI** is Guillou–Isaksen, arXiv 2404.14627v1; **BI** is Belmont–Isaksen, arXiv 2001.03606v1.

## 1. What is taken from others

| Input | Where | Is a list used as complete? |
|---|---|---|
| $\operatorname{Ext}_{C_2}=\operatorname{Ext}_{\mathbb R}\oplus\operatorname{Ext}_{NC}$, as modules over $\operatorname{Ext}_{\mathbb R}$ | Guillou–Hill–Isaksen–Ravenel, arXiv 1708.09568v2, Proposition 2.2 | |
| $d_2$, $d_3$ over ℝ, $E_4=E_\infty$ | BI Theorem 8.6 with Table 12, Theorem 8.13 with Table 13 | yes, as in [`ext-r-groups.md`](ext-r-groups.md) |
| the spectral sequence of $C_{2+}$ is the classical one | GI Propositions 3.6, 3.7 (p. 10) | |
| two differentials, $d_2(QPh_1^4)$ and $d_2(QP^2h_1^4)$ | GI Table 11.3 (pp. 47–48), Proposition 8.1 (p. 27) | |
| where there is no other differential | GI Theorem 11.7 (p. 46: $d_2$, stems < 31), Theorem 11.10 (p. 49: $d_3$, stems < 30), Theorem 11.14 (p. 51: $d_r=0$ for $r\geq4$, stems < 27); coweights −1 to 8 | yes, for 15 bits; they are listed in the data file |
| all classes in stems < 8, coweights −9 to −2 are permanent | GI Proposition 11.4 (p. 45) | yes |
| hidden extensions by ρ, $\mathsf h$, η | GI Theorem 12.6 with Table 12.1 (pp. 54–55), Theorem 13.1 with Table 13.1 (pp. 57–58), Theorem 13.11 with Table 13.2 (p. 60); stems < 26, for η sources in stems < 25; coweights −1 to 7 | yes, each theorem says "all" |
| $\mathsf h=2+\rho\eta$, detected by $h_0$ | GI §12 (p. 52) | |
| the image of $\Phi\colon\pi^{C_2}_{n,n}\to\pi_0$ | Landweber 1969, Theorem 2.2; Guillou–Isaksen, arXiv 1907.01539v1, Corollary 1.2 | |
| convergence | Hu–Kriz, Topology 40 (2001), Corollary 6.47 | |
| orders over ℝ in coweights 8 to 11 | [`ext-r-groups.md`](ext-r-groups.md), ours | |

A hidden extension by α from $v$ to $w$ means (Isaksen–Wang–Xu, arXiv 2001.04511v3, Definition 2.10; GI p. 52 refer to §2.1.2 there): $\alpha v=0$ on the page, some lift $a$ of $v$ has $\alpha a$ in the class $w$, and no element of higher filtration than $a$ has this property.

GI's tables for the negative cone were typed from the pages into `data/ext/c2-guillou-isaksen.json`. One target in Table 12.1 is a misprint (`guillou_isaksen_table_12_1_c_0`); the corrected one is used.

## 2. The differentials

Write $E_2=\operatorname{Ext}_{C_2}$. The spectral sequence is not the sum of two: differentials lead from $\operatorname{Ext}_{NC}$ to $\operatorname{Ext}_{\mathbb R}$. So $d_r$ is one unknown linear map on all of $E_r$, and beside it the classical $d_r$ is an unknown too.

1. *$d_r$ commutes with ρ*, and on $\operatorname{Ext}_{\mathbb R}$ it is BI's. For the functor from ℝ-motivic to $C_2$-equivariant spectra maps one spectral sequence to the other, on $E_2$ by the inclusion of the summand.
2. *$d_r$ commutes with the underlying map* $U\colon E_r\to E_r^{cl}$ (ρ = 0, τ = 1, and 0 on $\operatorname{Ext}_{NC}$), and *with the transfer* $E_r^{cl}\to E_r$, $x\mapsto\frac{\gamma}{\tau^k}x$. Both come from $C_{2+}\to S^0$ and its dual, and the spectral sequence of $C_{2+}$ is the classical one.
3. *The Leibniz rule* $d_r(ax)=d_r(a)x+a\,d_r(x)$ holds for $a$ over ℝ and $x$ in $E_r$, as the spectral sequence is one of algebras. On $E_2$ it is used for all 58 algebra generators in the range, with their $d_2$; later for those with $d_2=0$, and on $E_3$ for $h_0h_4$, $(\tau h_2)^2\cdot\tau^2e_0$ and $\rho j$, which have a $d_3$ (BI Table 13).
4. All this is linear over $\mathbb F_2$. A solution exists on each page. *On $E_2$ two more values are put in, for $QPh_1^4$ and $QP^2h_1^4$.* They have a value in $\operatorname{Ext}_{\mathbb R}$, which 1 to 3 cannot see. Each fixes one bit.
5. *The bits that are still open for sources in stems ≤ 26 and coweights −1 to 8 are 0*: 5 for $d_2$, 2 for $d_3$, 8 for later pages. For $r\geq4$ this is GI's Theorem 11.14. For $d_2$ and $d_3$: the source is a module generator that their table does not have, and every other class in its degree is decomposable or has $d=0$, so the choice of the generator does not matter. Two are different.
   $d_2(QPh_1^2c_0)$ is in Table 11.3, and its value there has no term $\frac{\gamma}{\tau}P^2h_1^2$. In the degree $(15,3,1)$ on $E_3$ the class $\frac{\gamma}{\rho^6\tau}h_1^2h_3$ could be changed by $\frac{\gamma}{\tau^5}h_0^2h_4$, which has a $d_3$; that the first one survives is GI's Proposition 11.5 with Table 11.2, row (15,3,1), and Lemma 11.6 (pp. 45–46).
6. *Nothing is cut off.* The computation goes to coweights ±12, stem 33, filtration 29. A page is marked as known in a degree if the page before is, there and at both ends of $d_r$. All degrees of the range are known.

Result: $d_2$ and $d_3$ only; all other rows of Tables 11.3 and 11.4 in stems ≤ 28 come out as printed, though they were not put in.

## 3. The groups

$F^p$ is the Adams filtration of $M$, $f(v)$ the filtration of a class $v$. For each $n$ the program keeps subspaces of $E_\infty$ in each cell: $U_n\subseteq\operatorname{gr}(2^nM)\subseteq V_n$ and $L_n\subseteq\operatorname{gr}(M[2^n])$. No lifts are chosen. The *double* of $v$ is $(h_0+\rho h_1)v$.

**Step 1 (counting).** If $M$ is finite with cyclic summands of the exponents $k_i$, then $\dim\operatorname{gr}(2^nM)=\sum\max(0,k_i-n)$. It is at least $\dim U_n$, at most $\dim V_n$, and at most $\dim E_\infty-\dim L_n$, since $|M[2^n]|\cdot|2^nM|=|M|$. The group is *forced* if one list $(k_i)$ is left.

**Step 2 (coweight 0).** Here $M\cong\mathbb Z_2\oplus T$ with $T$ finite, and $\ker\Phi=T$ for the fixed point map $\Phi\colon M\to\mathbb Z_2$: rationally $M$ is $\pi_0(S^0)\otimes\mathbb Q$ by Φ for $s\geq1$. Follow a class $v$ of stem $s$ under ρ, with the rows of Table 12.1, down to stem 0. Let $m$ be the lowest filtration of a class that arrives there, at a class in filtration $k$, which is $\rho^kh_1^k$ up to classes with $\Phi=0$.
In each stem 6 to 17: each filtration $\geq m$ has exactly one class, and it arrives, one filtration after the other at $k,k+1,k+2,\dots$; and $2^k$ generates $\Phi(M)$ by Landweber's theorem. An element whose class arrives at the filtration $j$ has $\Phi=2^j$ times a unit, by induction on the stem, since $\Phi(\rho a)=\Phi(a)$. So $\Phi$ maps $F^m$ isomorphically onto $\Phi(M)$, and $M=T\oplus F^m$. The classes below $m$ are $\operatorname{gr}T$. All steps below are applied to $T$ in place of $M$.
The tables speak about lifts in $M$. If $a=t+u$, $t\in T$, $u\in F^m$, and $\alpha a$ is 0 or of a class below $m$, then the same holds for $\alpha t$, because $\alpha u$ lies in the $F^m$ of its stem ($m$ does not grow by more than 1 from one stem to the next, and does not grow under ρ).

**Rule 1 (multiples).** *(a) If $v\in U_n$ and all lifts $a$ of $v$ have $2a$ in one class $w$, then $w\in U_{n+1}$. (b) If $v\in L_n$ has double $w\neq0$, then $w\in L_{n-1}$.* We have $2a=\mathsf ha-\rho\eta a$. The class of $\mathsf ha$ is $h_0v$ if this is not 0. Otherwise the table gives a class if $v$ is a source, for a lift that can differ from $a$ by an element of $F^{f(v)+1}$; and $\operatorname{gr}(\mathsf hF^p)$ is spanned by the visible products and the targets of the table, from classes of filtration $\geq p$.
**This is where the tables have to be complete.** The same for η, then ρ. If the lowest class so found lies below all the corrections, it is the class of $2a$. If other sources are in the degree of $v$, their targets count as corrections.

**Rule 2 (subtraction).** *Let $a$ be a lift of $v$ and $(h_0+\rho h_1)^nv=0$. If each class that $V_n$ allows in $F^{f(v)+n+1}$ is a visible $2^n$-multiple of a class of filtration $>f(v)$, then $v\in L_n$.* For $2^na$ lies in $2^nM\cap F^{f(v)+n+1}$. Subtract from $a$ an element $b\in F^{f(v)+1}$ with $2^nb$ in the class of $2^na$. The class of $a$ stays, and the filtration of $2^na$ rises; this ends as $M$ is finite. For $n=1$ the bound on the filtration of $2a$ is taken from the tables as in rule 1. The condition needs to hold only from the lowest class on that can occur.

**Rule 3 (ideals).** *For a permanent class $g$ in any cell: if $v\in U_n$ then $gv\in U_n$; if $v\in L_n$ then $gv\in L_n$; if $v\in V_n$ and $gv\notin V_n$, then $v\notin\operatorname{gr}(2^nM)$.* The stable groups are a ring, and $g\cdot2^na=2^n(ga)$. Used for ρ, η and the permanent algebra generators of $\operatorname{Ext}_{\mathbb R}$.

**Rule 4 (products with negative coweights).** *Let $g$ be a class in stems < 8 and coweights −9 to −2, and let $r$ be a class over ℝ that detects an element $R$ with $2^nR=0$. If $gr\neq0$ on $E_\infty$, then $gr\in L_n$.* $g$ is permanent (GI Proposition 11.4) and $gR$ has the class $gr$. For $r$ in the coweights to 7, $n$ is taken from $L_n$ of its cell. In the coweights 8 to 11, $r$ is a permanent cycle over ℝ, and $2^n$ kills the whole group over ℝ, or $r=\tau^3c_1$ and $n=1$ (step (d) of [`ext-r-groups.md`](ext-r-groups.md)).

**Rule 5 (counting again).** *If all lists that step 1 leaves have $\dim\operatorname{gr}(2^nM)=\dim U_n$, then $V_n=U_n$; if they all have exponents $\leq n$, then $L_n$ is everything.*

**Rule 6 (cells).** *Elements on the cells of $P_{-w}$, with a known order and a known multiple by a power of ρ.* The proofs are in §8. In $(23,16)$ the element $u$ of step 14 is put in, and in $(22,15)$ and $(23,16)$ the class of $4i\bar\kappa$ (step 8).

The rules are applied until nothing changes.

**Zero in coweight 8.** The tables of hidden extensions end at coweight 7, so in coweight 8 the file has the orders only. In $(21,13)$ and $(22,14)$ the last page is empty, and so the group is 0.

## 4. Which cells rest on what

The cells of `c2_stems_adams`; a rule is named if the cell is not forced without it by the rules 1 to 5 (the argument `off` of `Bounds`). For the cells of `c2_stems_on_cells` see §8.

| Cell $(s,w)$ | Group | Needs the rules |
|---|---|---|
| (14,15) | $(\mathbb Z/2)^2$ | 2 |
| (15,16) | $\mathbb Z/16\oplus(\mathbb Z/2)^3$ | 1, 2 |
| (15,15), (16,16) | $\mathbb Z_2\oplus(\mathbb Z/2)^3$, $\mathbb Z_2\oplus(\mathbb Z/2)^5$ | step 2; 2, 3, 4, 5 |
| (16,15), (17,16) | $(\mathbb Z/2)^5$, $(\mathbb Z/2)^9$ | 1, 2, 3, 4, 5 |
| (17,15) | $\mathbb Z/8\oplus\mathbb Z/2$ | 1 |
| (18,16) | $(\mathbb Z/8)^2\oplus(\mathbb Z/2)^2$ | 1, 2, 4, 5 |
| (19,15) | $\mathbb Z/8\oplus\mathbb Z/2$ | 1 |
| (20,16) | $(\mathbb Z/8)^2\oplus\mathbb Z/2$ | 1, 2 |
| (20,15) | $(\mathbb Z/2)^4$ | 2, 3, 4, 5 |
| (21,15) | $(\mathbb Z/2)^4$ | 2, 4 |
| (22,16) | $(\mathbb Z/2)^6$ | 2, 4 |
| (21,13), (22,14) | 0 | §2 only |

Rule 4 is used with $\tau^3c_1$, so with step (d) of [`ext-r-groups.md`](ext-r-groups.md), in $(21,15)$ and $(22,16)$, and through $(21,15)$ in $(20,15)$. With the rules 1 to 5 these three cells rest on it; no other cell does. §8 E proves them without it.

## 5. Tests

- **Orders.** Every finite group of `c2_stable` in the range has the order of the last page, and in coweight 0 every torsion subgroup.
- **Groups.** Of the groups that the atlas had before, 143 are forced and equal to the known value, and in 5 cells the known value is among those left: (11,8), (12,5), (13,6), (14,7), (17,14). None is excluded, also when a rule is switched off. The values of Araki–Iriye and Iriye (stems to 13) are independent of GI's tables; those read off GI's charts are not.
- $(15,8)$, $(15,12)$, $(16,12)$ and $(17,12)$ come out as in the atlas. There they rest on K-theory and on our groups of $P_{-12}$ ([`stunted-projective-groups.md`](stunted-projective-groups.md), §6), and are not used here. So this is a second argument for them.
- **Classical stems.** The exact sequence $0\to\operatorname{coker}\rho\to\pi_s\to\ker\rho\to0$ (GI (12.1)) holds for the orders in all places with coweight 2 to 7, stem ≤ 24. This tests the last page together with Table 12.1. With Landweber's exponents it holds in coweight 0 too, stems 6 to 16. **It does not test the 15 bits of §2, step 5.** Ten have both ends on the last page in the range, and there a non-zero value would lead from the top of one ρ-tower to the bottom of another; then the changes in the sequence cancel. For the cells entered, §7 has an argument for these bits.
- **Landweber's theorem** in step 2 is a test of the page in coweight 0 and of the first family of Table 12.1.
- **Charts.** The classes in the 13 cells of coweight −1 to 6 agree in number with GI's Figure 14.5 (pp. 91–98), counted on the pages.

## 6. Open

- In coweight 8 and higher the hidden extensions on the negative cone are not known to us, in the coweights below −1 some differentials.

## 7. A second proof for the 15 cells

By the second reader, with programs of their own; it uses the last page with its products, but **none of Tables 12.1, 13.1 and 13.2**. Cells are $(s,w)$; "elementary" means killed by 2.

1. *Products.* If $2r=0$ and $gr\neq0$ on $E_\infty$, with $g$ permanent, then $gr$ has a lift killed by 2 (rule 4). Used for $r=\sigma^2$ and $\kappa$, for $r$ in the groups over ℝ in (15,7), (16,8), (17,9), (17,8), (19,11), (21,12) and (22,13), which are elementary by [`ext-r-groups.md`](ext-r-groups.md), and for $r=\tau^3c_1$, its step (d). A class with nothing above it that 2 could reach is killed by 2 as well.
2. *Elementary cells.* By 1, every class has a lift killed by 2 in $(14,15)$, $(14,14)$ (torsion), $(16,15)$, $(17,16)$, and with $\tau^3c_1$ in $(21,15)$ and $(22,16)$.
3. *Coweight 0.* Let $T$ be the torsion in $(15,15)$. As $(14,14)$ is elementary, $2T\subseteq\ker\rho$, which has order 2 by the exact sequence and the class $\frac{\gamma}{\rho\tau^5}h_0^2d_0$. Times $\tau h_1$ this is not 0 in $(16,15)$, which is elementary. So $2T=0$. In the same way in $(16,16)$: $\ker\rho$ has the classes $\frac{\gamma}{\tau^6}h_1h_4$ and $\frac{\gamma}{\tau^6}Pc_0$, and $\tau h_1$ is injective on them into $(17,16)$.
4. *Counting.* $M[2]$ has as many elements as $M/2$, so the number of classes from 1 is at most the number of cyclic summands; and the visible doubles bound $2^nM$ from below. In $(15,16)$ and $(17,15)$ this leaves one group. In $(19,15)$ and $(20,16)$ also $8M=0$, for reasons of filtration, and one group is left.
5. *$(18,16)$.* There are at least 4 summands, and $4M$ has at least 4 elements. $8M=0$: $M$ is generated by lifts $a_1$ of $\frac{\gamma}{\rho^3\tau^4}h_4$ and $a_2$ of $\frac{\gamma}{\tau^5}h_2h_4$ and by $F^9$, which is elementary. Take for $a_2$ the transfer of $\nu^*\in\pi_{18}$, so $8a_2=0$. The class of $4a_1$ has a lift $b$ with $2b=0$, and $4a_1-b\in F^4$, which is generated by $4a_2$ and $F^9$ and so is elementary. So $8a_1=0$, and the group is $(\mathbb Z/8)^2\oplus(\mathbb Z/2)^2$.
6. *$(20,15)$.* Only a lift $a$ of the lowest class can have $2a\neq0$, and then $2a$ is in filtration 4. $\rho^2$ maps to $(18,13)$, which is elementary: 1 gives all classes but $\frac{\gamma}{\tau^2}h_2h_4$, and this one has the transfer of $\nu^*$ as a lift, in $\ker\rho$, which has order 2. So $\rho^2\cdot2a=0$, which leaves only $\frac{\gamma}{\tau^2}g$ for $2a$. Times $\tau h_1$ it is not 0 in $(21,15)$, which is elementary.

**The open bits of §2, step 5, at these cells.** Five of the 15 have source or target in one of the 15 cells. In four the target is the transfer of a classical element $x$, and it survives. Let $F$ be the fibre of $\psi^3-1$ on 2-completed $KO_{C_2}$ and $L=\{(a,b):a\equiv b\bmod2\}=RO(C_2)$, values at 1 and at the involution. As $8\sigma$ is a spin representation, $\pi_{k+16\sigma}KO_{C_2}=\pi_kKO\otimes L$, and the transfer of 1 is $(2,0)$. In the first and third case below the transfer of $x$ is not 0 and no other class has its filtration or a higher one.

- $\frac{\gamma}{\tau^5}P^2h_1^2$ in $(18,16)$, $x=\eta\mu_{17}$: the transfer is $(2,0)\neq0$ in $\pi_2KO\otimes L=L/2$.
- $\frac{\gamma}{\tau^5}Ph_1c_0$ in $(17,16)$, $x=\eta^2\rho_{15}$: $\psi^3$ is the identity on $L/2=\pi_{2+16\sigma}KO_{C_2}$, so the transfer is not 0 in $\pi_{1+16\sigma}F$. It goes to 0 in $KO_{C_2}$, but the transfer of $\mu_{17}$, the one element of higher filtration, does not. So the class itself survives.
- $\frac{\gamma}{\tau^4}P^2h_1^3$ in $(19,16)$, $x=4\zeta_{19}$: $\pi_{3+16\sigma}F$ is $L/8L$, as $3^{10}-1$ and $3^2-1$ are 8 times odd numbers, and the transfer is $(8,0)\notin8L$. This is the target from $(20,16)$. It is $h_1$ times $\frac{\gamma}{\tau^4}P^2h_1^2$, the target from $(19,15)$, which survives too.

The fifth is $d_2$ on $\frac{\gamma}{\rho^5\tau^2}h_3^2$ in $(19,16)$ with a possible value in $(18,16)$. This class is permanent by GI's Proposition 11.5 with Table 11.2, row (19,2,3) (p. 45).

**A test without $C_2$-equivariant Ext.** For $c=4$ the group is $\pi_4(P_{-w}^\infty)$, as $\pi_4=\pi_5=0$. A resolution of $H^*(P_{-w})$ over the classical Steenrod algebra has 4 classes there for $w=15$ and 7 for $w=16$, the orders found here, in $h_0$-towers of the lengths 3, 1 and 3, 3, 1. With these orders the groups follow from it alone: $\mathbb Z/8\oplus\mathbb Z/2$ and $(\mathbb Z/8)^2\oplus\mathbb Z/2$.

## 8. Elements on the cells of $P_{-w}$

Our argument, by Claude; nobody has refereed it. A second reader, also Claude, derived the five groups before reading it, with other means (F), and then tried to refute the steps: none fails. It decides (18,15), (19,16), (21,16), (22,15), (23,16) and proves (20,15), (21,15), (22,16) again **without step (d) of [`ext-r-groups.md`](ext-r-groups.md)**. In the program it is rule 6.

**Setting.** $c=s-w$; $P_n$ is the stunted projective spectrum with one cell in each dimension $\geq n$. The kernel of $\Phi\colon M\to\pi_c$ is the image of $\pi_c(P_{-w})$. The map $\pi_*(P_{-w})\to M$ is linear over the classical stems, and ρ is the collapse $P_{-w}\to P_{-w+1}$ of the lowest cell. An element $x\in\pi_s$ on the lowest cell is the transfer $\operatorname{tr}(x)$, and $\operatorname{tr}(\pi_s)=\ker(\rho|M)$. The class of $\operatorname{tr}(x)$ is the transfer of the class of $x$, if that is not 0 on $E_\infty$.

**Classical input.** The groups $\pi_{14}$ to $\pi_{23}$ and the names (Isaksen–Wang–Xu, arXiv 2001.04511v3, **IWX**, Table 1, p. 5; Toda 1962 to stem 19); $\langle\eta,2,\eta\rangle\ni2\nu$ up to $4\nu$, and $h_1h_4$ detects $\langle\eta,\sigma^2,2\rangle$ and $\langle\eta,2,\sigma^2\rangle$, both modulo $\eta\rho_{15}$ (IWX Table 10, p. 116; so $\eta\sigma^2=0$); $\eta^2\bar\kappa$ has the class $Pd_0$ and $4\nu\bar\kappa=\eta^3\bar\kappa$ the class $Ph_1d_0$, both not 0 (IWX Tables 15 and 18, pp. 125 and 127). $\nu_4$ has the class $h_2h_4$, $\bar\sigma$ the class $c_1$, $\rho_{23}$ the class $h_0^2i$ up to $Ph_1d_0$.

**A. The complexes.**

1. $P_n^{n+k}$ depends only on $n$ modulo $2^{\varphi(k)}$, up to suspension; $\varphi(k)$ is the number of $1\leq j\leq k$ with $j\equiv0,1,2,4$ modulo 8 (James; the case used here, period 8 for 8 consecutive cells, is Lemma 11.6 of Beaudry et al., arXiv 2212.07858v3, pp. 54–55, for all $n$; its proof has the splitting in 3 too). So $P_{-15}^{-10}=\Sigma^{-16}P_1^6$ and $P_{-16}^{-10}=\Sigma^{-16}(S^0\vee P_1^6)$. The second one comes from a trivialization of $8\xi$ over $\mathbb{RP}^7$, and the first is its quotient by the lowest cell. So what follows for $w=15$ from $P_1^6$ holds for $w=16$ too, one cell higher: ρ takes the elements for $w=16$ to those for $w=15$.
2. Ext of $P_1$ in the stems 3 to 5 (`tests/test_stunted_projective_ext.py`): stem 5 is 0; stem 4 has one class, in filtration 1, and it is not $h_1$ times the class of stem 3 and filtration 0; stem 3 is a tower of three, whose top is $h_1^2$ times the bottom cell.
3. $\mathbb{RP}^3$ is parallelizable, so its top cell splits off: $i\in\pi_3(P_1)$ of degree 1 on the cell 3. By 2, $\pi_3(P_1)=\mathbb Z/8$ is generated by $i$, $\pi_5(P_1)=0$, $\eta i=0$ ($\eta i$ has filtration at least 2) and $4i=\eta^2i_1$, with $i_1$ the lowest cell; $2i_1=0$.
4. $2i=\tilde\eta$, a coextension of η on the cells 1 and 2: in $P_3$ the class of $2i$ is 0, so $2i$ comes from $\pi_3(P_1^2)$; its degree on the cell 2 is η, as otherwise $2i$ would be a multiple of $i_1\eta^2$ and $4i=0$.
5. $\rho^2i=\operatorname{tr}(1)$ for $w=15$, as $i$ has degree 1 on its cell and $\pi_{-13}(P_{-13})=\mathbb Z/2$.

**B. Elements in the weight 15.** For $w=16$ take one more ρ.

6. *$e=i_1x$: $2e=0$.* So all transfers have order 2 in odd weights. For $w=16$: $\rho e=\operatorname{tr}(x)$, $2e=0$.
7. *$2x=0$ and $\eta x=0$: there is $e$ with $\rho e=\operatorname{tr}(x)$ and $2e=0$.* $e$ is a coextension of $x$ on the Moore spectrum of the cells −15 and −14, whose identity has $2=i_1\eta q$, $q$ the pinch map. So $2e=i_1\eta x=0$. Used for $x=\nu\nu_4$ and $x=\bar\sigma$. $\eta\bar\sigma=0$: it is 0 or $4\bar\kappa$, and $\nu\eta\bar\sigma=0\neq4\nu\bar\kappa$.
8. *$p=i\bar\kappa$: $\rho^2p=\operatorname{tr}(\bar\kappa)$, $8p=0$, and $4p=i_1\eta^2\bar\kappa$.* From 3 and 5.
9. *$e=i\nu_4$: $\rho^2e=\operatorname{tr}(\nu_4)$ and $2e=0$.* $h_1h_2h_4=0$, so $\eta\nu_4$ has filtration at least 4 and order at most 2: it is 0 or $4\zeta_{19}=\eta\cdot\eta\mu_{17}$. Add $\eta\mu_{17}$ to $\nu_4$ if needed; now $\eta\nu_4=0$. By 4, $2e\in i_1\langle2,\eta,\nu_4\rangle$.
   For $\theta$ in the bracket, $\eta\theta\in\langle\eta,2,\eta\rangle\nu_4=\{2\nu\nu_4,6\nu\nu_4\}=0$. As $\eta\bar\kappa\neq0$, θ is an even multiple of $\bar\kappa$, and $2i_1=0$.
10. *$e=i\bar\sigma$: $\rho^2e=\operatorname{tr}(\bar\sigma)$ and $2e=0$.* In the same way $2e=i_1\theta$ with $\eta\theta\in\langle\eta,2,\eta\rangle\bar\sigma=0$, so θ is 0 or $\nu\nu_4$, as $\eta^2\bar\kappa\neq0$. The filtration of $2e=\tilde\eta\bar\sigma$ is at least 4, but $\operatorname{tr}(\nu\nu_4)$ has the class $\frac{\gamma}{\tau^2}h_2^2h_4$ in filtration 3 in (21,15). So $\theta=0$.
11. *$a\in\langle i,\eta,\sigma^2\rangle$ in (18,15): $\rho^4a=\operatorname{tr}(\sigma^2)$ and $2a=0$.*
    - $2a\in i\langle\eta,\sigma^2,2\rangle\subseteq i\pi_{16}$, and $i\pi_{16}=0$: $\pi_{16}$ is generated by $\eta\rho_{15}$ and any element of $\langle\eta,2,\sigma^2\rangle$. The first gives 0 as $\eta i=0$. For the second, $i\langle\eta,2,\sigma^2\rangle=\langle i,\eta,2\rangle\sigma^2$, and $\langle i,\eta,2\rangle\subseteq\pi_5(P_1)=0$.
    - $a$ is an extension $\bar\imath$ of $i$ over the cofibre of η, after a coextension of $\sigma^2$. $Sq^2x^{-13}=\binom{-13}2x^{-11}\neq0$, so $\bar\imath$ has odd degree on the cell −11; $\rho^4i=0$, so $\rho^4\bar\imath$ factors through this cell, and $\pi_{-11}(P_{-11})=\mathbb Z/2$.

**C. The class of such an element.** Let $\rho^ke=\operatorname{tr}(x)$ have the class $z\neq0$ in filtration $f$. If $\rho^k$ is injective on the classes below $f$, then $e$ has filtration $f$ and a class $v$ with $\rho^kv=z$. A class below $f$ with a lift $y$, $\rho^ky=0$ and $2^ny=0$, does no harm: subtract $y$. The program checks this and that the kernel of $\rho^k$ in filtration $f$ lies in $L_n$. (It knows the class of an earlier $y$, with $\rho^jy$ a transfer, $j<k$, only up to the kernel of $\rho^j$. That is enough: in one filtration there is one $y$ for each $j$, and by induction on $j$ the true classes span the same space.)

**D. The groups.** If elements have classes that together with those of their multiples are a basis of $E_\infty$, they generate $M$; if the product of their orders is $|M|$, then $M$ is their direct sum. "Top" means: twice the element has a filtration in which there is nothing.

| Cell | $\lvert M\rvert$ | Generators, their order, filtration | Group |
|---|---|---|---|
| (18,15) | $2^6$ | $a$ (11): 2, f 2. $\operatorname{tr}(\nu_4)$ (6): 2, f 2. A product $gr$, $r$ in (17,9), a group killed by 2 (rule 4): 2, f 4. Class $\frac{1}{\rho^3}Qh_1^6c_0$: 8, f 8, top | $\mathbb Z/8\oplus(\mathbb Z/2)^3$ |
| (19,16) | $2^{10}$ | $a$: 2, f 2. $i_1\nu_4$ (6): 2, f 2. $\operatorname{tr}(\bar\sigma)$: 2, f 3. $gr$ as before: 2, f 4. $\frac{1}{\rho^4}Qh_1^6c_0$: 8, f 8, top (its double is a sum of two classes, and the two terms cancel in f 11). $\operatorname{tr}(\zeta_{19})$: 8, f 9 | $(\mathbb Z/8)^2\oplus(\mathbb Z/2)^4$ |
| (21,16) | $2^6$ | $i\nu_4$ (9): f 2. $\bar\sigma$ by 7, $\operatorname{tr}(\nu\nu_4)$: f 3. Two classes in f 4 and one in f 5: top. All of order 2 | $(\mathbb Z/2)^6$ |
| (22,15) | $2^9$ | $\nu\nu_4$ by 7: 2, f 3. $p$ (8): 8, f 4. $\operatorname{tr}(\nu\bar\sigma)$: 2, f 4. The class in f 9: 16, top | $\mathbb Z/16\oplus\mathbb Z/8\oplus(\mathbb Z/2)^2$ |
| (23,16) | $2^{17}$ | steps 12 to 15 | $(\mathbb Z/16)^2\oplus(\mathbb Z/8)^2\oplus(\mathbb Z/2)^3$ |

In (22,15): $2p$ is visible (f 5), and $4p=\operatorname{tr}(\eta^2\bar\kappa)$ has the class $\frac{\gamma}{\tau^2}Pd_0$ (f 8). This is an extension by 2 that the page does not show. In (23,16) $e=4i\bar\kappa=i_1\eta^2\bar\kappa$ has filtration at least 8, as $\eta^2\bar\kappa$ has, and at most 8, as $\rho e$ has; $2e=0$, so its class is $\frac{\gamma}{\rho\tau^2}Pd_0$ and not its sum with $U$ of step 14, which has a non-zero double.

**(23,16).**

12. $|M|=2^{17}$, the group in (22,15) has order $2^9$, and $\pi_{23}=\mathbb Z/16\oplus\mathbb Z/8\oplus\mathbb Z/2$ has order $2^8$. As $\operatorname{tr}(\pi_{23})=\ker\rho$, both are used up: $\rho$ maps $M$ onto the group in (22,15), and $\operatorname{tr}\colon\pi_{23}\to M$ is injective. Let $t=\operatorname{tr}(\rho_{23})$ and $q=\operatorname{tr}(\nu\bar\kappa)$, of the orders 16 and 8. The names of the classes in f 9: $A$ is the double of the class $U$ in step 14, and $B=\frac{\gamma}{\tau^2}Ph_1d_0$ is $h_1$ times $\frac{\gamma}{\tau^2}Pd_0$, so $4q=\operatorname{tr}(\eta^3\bar\kappa)$ has the class $B$.
13. $8t$ is the element $z\neq0$ of $F^{13}=\{0,z\}$: it is in $F^{12}$ and killed by ρ, and ρ is not 0 on the class in f 12. The classes in $F^{10}$ that ρ kills are one each in f 10, 11, 13, so $8$ kills $F^{10}\cap\ker\rho$. So $t$ is not in $F^{10}$ and not in $4q+F^{10}$: its class in f 9 is $A$ or $A+B$.
14. *The element $u$.* Let $U$ in f 8 be the source of the hidden extension by ρ in Table 12.1, row (23,8,7), and $u$ a lift for which $\rho u$ has the class of the generator of $\mathbb Z/16$ in (22,15). $2u$ has the class $A$. So $y=2u-t-\varepsilon\cdot4q\in F^{10}$, with $\varepsilon$ 0 or 1, and $\rho y=2\rho u$ has the class in f 10. So the class of $y$ is one of the two in f 10 that ρ does not kill; its double, taken three times, is the class in f 13, so $8y=z$. Therefore $16u=8t+8y=2z=0$.
    *A second proof, without $A$ and $B$.* $16u$ is in $F^{12}$ and in $\ker\rho$, so by 13 it is 0 or $8t$. With $F$ and $L$ as at the end of §7, $\pi_{7+16\sigma}F$ is $L/16L$: $\pi_7KO=0$, and $\psi^3-1$ is $(3^{12}-1,3^4-1)$ on $\pi_8KO\otimes L$, which is 16 times a pair of odd numbers. The e-invariant of $\rho_{23}$ is a unit in $\mathbb Z/16$ (Adams, *On the groups $J(X)$. IV*, Theorem 1.6, p. 22), so $8t$ goes to $(16,0)\notin16L$. But 16 is 0 on $L/16L$, so $16u\neq8t$.
15. Generators: $u$ and $t$ of order 16; $i\bar\kappa$ (f 4) and $q$ (f 5) of order 8; $\nu\nu_4$ by 7 (f 3), $i_1\nu\bar\sigma$ and $\operatorname{tr}(\sigma\eta_4)$ (f 4) of order 2. The product is $2^{17}$. Their classes: f 3; three in f 4; the doubles of $i\bar\kappa$ and $q$ in f 5 and f 6; $4i\bar\kappa$ and $U$ in f 8; $A$, $B$ in f 9; $2t$ and $y$, $4t$ and $2y$, $4y$, $8y$ in f 10 to 13.

**E. The three cells that rested on step (d).** (20,15): $i\nu_4$ (f 2), $\bar\sigma$ by 7 (f 3), and f 4 is top. (21,15): $i\bar\sigma$ (10) and $\operatorname{tr}(\nu\nu_4)$ in f 3, $\operatorname{tr}(\eta\bar\kappa)$ in f 5, and f 7 is top. (22,16): $i\bar\sigma$ and $\nu\nu_4$ on the next cell (6) in f 3, $\operatorname{tr}(\nu\bar\sigma)$ in f 4, $\eta\bar\kappa$ on the next cell in f 5; f 7 has visible double 0 and nothing above f 8, and f 8 is top. All of order 2.

**F. Another way (from the second reading).** Let $Y_w$ be the spectrum with $\pi_{s-w}(Y_w)=M$, the fixed points of the 2-completed $S^{-w\sigma}$. In $P_{-w}\to Y_w\to S^0$ the boundary $S^{-1}\to P_{-w}$ has degree 1 on the cell −1, so $H^*(Y_w)\subset H^*(P_{-w})$ is spanned by the $x^i$ with $i\geq-w$, $i\neq-1$. This gives a second spectral sequence for the same groups, from Ext over the classical Steenrod algebra.
It was computed for $9\leq w\leq19$, with $Y_w/2$ beside $Y_w$; only orders were put in, and for the neighbours the number of cyclic summands. As $|\pi_c(Y_w/2)|=|M_c/2|\cdot|M_{c-1}[2]|$, it counts the summands. In (18,15) there are four, and $2M$ has order at least 4, $4M$ at least 2: $\mathbb Z/8\oplus(\mathbb Z/2)^3$. In (20,15) there are four, from (19,15) alone.
In (19,16) there are five or six, at least three of them of order 2. Let $Q$ have the class in f 8. Then $x=4Q$ has order 2, and $\rho x=\operatorname{tr}(\eta\mu_{17})$, the one non-zero element of $F^{10}$ in (18,15). From $2=\mathsf h-\rho\eta$ and $\mathsf hx=\operatorname{tr}(\operatorname{res}x)$ we get $\operatorname{tr}(\operatorname{res}x)=\eta\rho x=\operatorname{tr}(4\zeta_{19})$, so $\operatorname{res}x=4\zeta_{19}$, as tr is injective here.
So the image $(a,b)$ of $Q$ in $\pi_{3+16\sigma}F=L/8L$ has $a$ odd, and $\operatorname{tr}(\zeta_{19})$ goes to a unit times $(2,0)$: the subgroup that they generate, of order at most $2^6$, maps isomorphically to $L/8L=(\mathbb Z/8)^2$ and splits off. The rest, of order $2^4$, is $(\mathbb Z/2)^4$. For the other three cells the count gives only bounds (five or six summands in (21,16), four or five in (22,15)), and they agree.

**What it rests on.** The orders and products of the last page (§2) and the classical input. Of the tables of hidden extensions only one row of Table 12.1 is used, $(23,8,7)$, in (23,16). In (18,15) and (19,16) also rule 4 with the group over ℝ in (17,9), killed by 2 by [`ext-r-groups.md`](ext-r-groups.md) (Mahowald's table agrees there). The program leaves the same two groups with rule 4 switched off; then the rules 1 to 3 and with them Tables 13.1 and 13.2 take its place. F does not use the group over ℝ itself, but the groups in the neighbouring cells go in there, and some of them rest on it (§7).

**Tests.**

- The program applies A to C to twelve elements of the classical stems in all weights where the proofs hold. No group that the atlas had is excluded, also when any one rule is switched off, and 10 more places in the data file have one group left. Without the element $\tau^3c_1$ of step (d) the lists stay the same.
- **Mahowald 1967, Table 4.1** (p. 7, column $n\equiv-w$ modulo 16, row $k=s$) prints $\pi_c(P_{-w})$, and $M$ is its quotient by the image of $\pi_{c+1}$ wherever Φ is 0. Not used above. $(k,n)=(18,1)$: $2^3,8$, and $(19,16)$: $2^4,8^2$, are our groups; $\pi_4=0$. $(21,16)$: $2^7$, and $\pi_6=\mathbb Z/2$. $(22,1)$: $8,2^4,16$, and $(23,16)$: $16^2,8^2,2^5$; $\pi_8=(\mathbb Z/2)^2$. In the last three our group is the printed one with one, two and two summands $\mathbb Z/2$ less. The memoir warns (p. 12) that extensions are not all settled in this table, so it confirms and does not prove.
- $(17,14)$ was undecided before. $\rho a$ is an element of order 2 there, and this leaves $\mathbb Z/8\oplus\mathbb Z/4\oplus\mathbb Z/2$, the group that the atlas has from the chart of GI.
