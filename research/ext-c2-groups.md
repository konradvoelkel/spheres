# From Ext over $C_2$ to the groups

The Adams spectral sequence of the 2-completed $C_2$-equivariant sphere: differentials, last page and groups $M=\hat\pi^{C_2}_{s,w}$ in the coweights $c=s-w$ from −1 to 7 and the stems 1 to 25, in coweight 0 the stems 6 to 17. **The argument is ours, written by Claude; nobody has refereed it.** A second reader, also Claude, tried to refute it: no step fails, and §7 has another proof for the 15 cells. What it takes from others is in §1.

Programs: `scripts/tables/ext_c2_maps.py`, `ext_c2_adams.py`, `ext_c2_groups.py`. Result: `data/ext/c2-adams-2.json`. Entered from it: `c2_stems_adams` (15 cells). **GI** is Guillou–Isaksen, arXiv 2404.14627v1; **BI** is Belmont–Isaksen, arXiv 2001.03606v1.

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

The rules are applied until nothing changes.

**Zero in coweight 8.** The tables of hidden extensions end at coweight 7, so in coweight 8 the file has the orders only. In $(21,13)$ and $(22,14)$ the last page is empty, and so the group is 0.

## 4. Which cells rest on what

The cells of `c2_stems_adams`; a rule is named if the cell is not forced without it (the argument `off` of `Bounds`).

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

Rule 4 is used with $\tau^3c_1$, so with step (d) of [`ext-r-groups.md`](ext-r-groups.md), in $(21,15)$ and $(22,16)$, and through $(21,15)$ in $(20,15)$. These three cells rest on it; no other cell does.

## 5. Tests

- **Orders.** Every finite group of `c2_stable` in the range has the order of the last page, and in coweight 0 every torsion subgroup.
- **Groups.** Of the groups that the atlas had before, 143 are forced and equal to the known value, and in 5 cells the known value is among those left: (11,8), (12,5), (13,6), (14,7), (17,14). None is excluded, also when a rule is switched off. The values of Araki–Iriye and Iriye (stems to 13) are independent of GI's tables; those read off GI's charts are not.
- $(15,8)$, $(15,12)$, $(16,12)$ and $(17,12)$ come out as in the atlas. There they rest on K-theory and on a table of Mahowald, and are not used here. So this is a second argument for them.
- **Classical stems.** The exact sequence $0\to\operatorname{coker}\rho\to\pi_s\to\ker\rho\to0$ (GI (12.1)) holds for the orders in all places with coweight 2 to 7, stem ≤ 24. This tests the last page together with Table 12.1. With Landweber's exponents it holds in coweight 0 too, stems 6 to 16. **It does not test the 15 bits of §2, step 5.** Ten have both ends on the last page in the range, and there a non-zero value would lead from the top of one ρ-tower to the bottom of another; then the changes in the sequence cancel. For the cells entered, §7 has an argument for these bits.
- **Landweber's theorem** in step 2 is a test of the page in coweight 0 and of the first family of Table 12.1.
- **Charts.** The classes in the 13 cells of coweight −1 to 6 agree in number with GI's Figure 14.5 (pp. 91–98), counted on the pages.

## 6. Open

- In the window of the atlas the rules leave several groups in (18,15), (19,16), (21,16), (22,15) and (23,16); the data file has the lists. $(21,16)$ has two, $\mathbb Z/4\oplus(\mathbb Z/2)^4$ and $(\mathbb Z/2)^6$.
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
