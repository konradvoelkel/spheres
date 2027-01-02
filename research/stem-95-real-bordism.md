# Stem 95: is $4c=\nu\theta_4\theta_5$ visible in the spectra of the Kervaire invariant problem?

> 2027-01-02, by Claude. Ours, unrefereed. Notation as in [`proofs/stem-95-two-groups.md`](../proofs/stem-95-two-groups.md): $c$ on $h_2g_3$ (95,5), and the group in stem 95 depends on whether $4c=\nu\theta_4\theta_5$ is 0. Everything is 2-local.

## 1. Result

**No. It is a dead end.** Let $\Omega$ be the detecting spectrum of Hill, Hopkins and Ravenel (HHR).

> **Claim.** For every $x\in\pi_{95}(S)$ the element $4x$ maps to 0
> (a) in $\pi_{95}$ of the $G$-fixed points of $MU^{((G))}=N_{C_2}^GMU_{\mathbb R}$ for $G=C_2,C_4,C_8$, and of every localisation or quotient that is an algebra over it, so also in $\pi_{95}\Omega$;
> (b) in $\pi_{95}E_h^{hG}$ for every height $h$ and every finite subgroup $G$ of the Morava stabilizer group $\mathbb S_h$ that contains no $C_{16}$; in particular for every finite $G$ if $8\nmid h$.

So $4c\mapsto0$ there, whether or not $4c=0$. **This zero says nothing about $4c$.** It says that these spectra cannot be used to prove $4c\ne0$. Open are only groups that contain $C_{16}$, which exist at heights divisible by 8, and the norms to $C_{16}$ and larger cyclic groups (§5).

## 2. What detection means (question 1)

| Spectrum | What it sees | Source |
|---|---|---|
| $MU_{\mathbb R}^{C_2}$, $BP_{\mathbb R}^{C_2}$ | $\eta,\nu,\sigma$, all $\theta_j$ that exist, $\bar\kappa$, $\bar\kappa_2$. $\nu$ is on $\bar v_2a_\sigma^3$, $\theta_j$ on $\bar v_j^2a_\sigma^{2(2^j-1)}$, in slice filtration 3 and $2^{j+1}-2$ | Li–Shi–Wang–Xu, arXiv 1707.03438v2, Prop. 6.1, Thms. 6.3, 6.4, 6.11 |
| $(MU^{((G))})^G$, $G\supset C_2$ | at least the same, by restriction to $C_2$ | there, Cor. 6.13 |
| $E_h^{hC_2}$ | $\theta_j$ for $j\le h$ | Hahn–Shi, arXiv 1707.03413v3, Thm. 1.10 and Cor. 7.6 |
| $\Omega$, $G=C_8$ | $\theta_j$ in filtration 2: every $x$ in the Adams–Novikov $E_2$-term over $h_j^2$ has nonzero image in $H^2(C_8;\pi_{2^{j+1}}\Omega_{\mathbb O})$ | HHR, arXiv 0908.3724v4, Thm. 11.2, for $j>2$ |

Over $C_2$ and $C_4$ the detection in filtration 2 fails (HHR, Remark 11.14); over $C_2$ the filtration jumps to $2^{j+1}-2$. At height 2 all finite subgroups give a map through tmf up to localisation, and there $\theta_4$ and $\theta_5$ are 0, as $\pi_{30}$ and $\pi_{62}$ of TMF are.
That a spectrum detects $\nu$, $\theta_4$ and $\theta_5$ one by one says nothing about their product.

## 3. Proof

**Step 1: over $C_2$ the unit sees nothing in stem 95.** The unit $S\to MU_{\mathbb R}$ factors 2-locally through $BP_{\mathbb R}$, and $\pi_{95}(BP_{\mathbb R}^{C_2})=0$.

The slice spectral sequence of $BP_{\mathbb R}$ has the classes $a_\sigma^xu_{2\sigma}^y\bar v_I$ with $x,y\ge0$, $2a_\sigma=0$, and the differentials $d(u_{2\sigma}^{2^{k-1}})=a_\sigma^{2^{k+1}-1}\bar v_k$ (HHR, Thm. 9.9; 1707.03438, proof of Prop. 6.2).
If $\bar v_I$ has degree $d$, the integer stems are those with $x=d-2y$, and the stem is $n=d+2y$.
Odd stems need $x>0$. Let $m$ be the smallest index in $I$. The class survives and is not zero exactly if $x\le2^{m+1}-2$ and $2^m\mid y$. With $y=2^mt$ we have $x=n-2^{m+2}t$. So we need
$$n\equiv x\pmod{2^{m+2}},\qquad 0<x\le2^{m+1}-2 .$$

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| $95\bmod2^{m+2}$ | 7 | 15 | 31 | 31 | 95 | 95 |
| largest $x$ | 2 | 6 | 14 | 30 | 62 | 126 |

For $m=4$ it fails by 1: $a_\sigma^{31}\bar v_4=0$. Only $m=6$ passes, with $t=0$ and $d=95$; but all indices are then at least 6, and $95$ is no sum of numbers $2^i-1$ with $i\ge6$. For $m\ge7$ already $2^m-1>95$. $\square$

*Test of the rule.* It gives $\mathbb Z/2$ on the expected class in the stems 1, 3, 7, 14, 20, 30, 44, 62. In stem 92 it gives one torsion class, $\bar v_4^4u_{2\sigma}^{16}a_\sigma^{28}$, the place of $g_3$.

*A conflict with a source.* Hill (arXiv 1507.08083v1, §7) says, with reference to Hu, that ε is not zero in $\pi_8(MU_{\mathbb R}^{C_2})$. The rule gives no torsion in stem 8: $a_\sigma^8\bar v_I$ with $|I|=8$ always contains $\bar v_1$, and $a_\sigma^3\bar v_1=0$; $a_\sigma^4u_{2\sigma}\bar v_I$ supports a $d_3$. So ε, which is torsion, goes to 0. Li–Shi–Wang–Xu say the same: ε and κ are not detected by $MU_{\mathbb R}^{C_2}$ (§1). We follow them; Hu's paper we did not read.

**Step 2: the index.** Let $R=N_{C_2}^GMU_{\mathbb R}$, a commutative $G$-ring spectrum with norms, $C_2$ central in $G$. Write $[G/H]=\operatorname{tr}_H^G(1)\in\pi_0^GR$. Then $[G/C_2]=\lvert G/C_2\rvert$ for $G=C_{2^n}$ and $G=Q_8$.

- $G=C_2$: $\pi_0^{C_2}MU_{\mathbb R}=\mathbb Z$, and $[C_2/e]$ restricts to 2. So $[C_2/e]=2$.
- $G=C_{2^n}$, with $H$ of index 2 and $K$ of index 4: by induction $[H/K]=2$ in $\pi_0^HR$. Apply the norm $N_H^G$ to both sides, computed in the Burnside ring: $[G/K]=2+[G/H]$. The transfer gives $[G/K]=2[G/H]$. So $[G/H]=2$.
- $G=Q_8$, with the subgroups $I,J,K$ of order 4, $a=[G/I]$, $b=[G/J]$, $c'=[G/K]$: the norm of $[I/C_2]=2$ from $I$ gives $b+c'=2+a$, and likewise $a+c'=2+b$, $a+b=2+c'$. Subtracting and adding, $2a=2b=2c'=4$, and $[G/C_2]=\operatorname{tr}_I^G(2)=2a=4$.

The equations pass along every ring map out of $R$. For $C_{2^n}$ this also follows from $\pi_0=\underline{\mathbb Z}$, which the slice theorem gives.

**Step 3.** For $x\in\pi_{95}S$ with image $x_G$, Frobenius reciprocity gives
$$\lvert G/C_2\rvert\,x_G=[G/C_2]\,x_G=\operatorname{tr}_{C_2}^G(\operatorname{res}x_G)=\operatorname{tr}_{C_2}^G(x_{C_2})=0,$$
because $x_{C_2}$ comes from $\pi_{95}(BP_{\mathbb R}^{C_2})=0$. The index is 1, 2, 4, 4 for $C_2,C_4,C_8,Q_8$, so $4x_G=0$. Ring maps of fixed points keep this. That is (a).

**Step 4: (b).** For a finite 2-group $P\supset C_2=\{\pm1\}$ there is a $P$-equivariant ring map up to homotopy $N_{C_2}^PMU_{\mathbb R}\to E_h$ (Hahn–Shi, arXiv 1707.03413v3, end of §5), so steps 2 and 3 apply to $E_h^{hP}$.

Let $P$ be a 2-Sylow subgroup of a finite $G\subset\mathbb S_h$. It lies in the units of the division algebra of invariant $1/h$ over $\mathbb Q_2$, so it is cyclic or generalized quaternion. If $C_{2^n}\subset P$, then $[\mathbb Q_2(\zeta_{2^n}):\mathbb Q_2]=2^{n-1}$ divides $h$. A quaternion group of order 16 or more would span the algebra $(-1,-1)$ over the field $\mathbb Q_2(\zeta+\zeta^{-1})$ of even degree, where it splits; so only $Q_8$ is possible, and only for $h\equiv2$ mod 4. This agrees with Hewett's classification, as quoted in Hill, §1. If $P$ contains no $C_{16}$, which is automatic for $8\nmid h$, then $P$ is trivial, where $\pi_{95}E_h=0$, or one of the four groups. And $\pi_*E_h^{hG}\to\pi_*E_h^{hP}$ is injective, because $[G/P]$ is a unit: it is odd in $\pi_0E_h$, and the kernel of $\pi_0E_h^{hG}\to\pi_0E_h$ is nilpotent. $\square$

**Checks against known cases.** In tmf, where $Q_8$ acts: $4\bar\kappa=\operatorname{tr}(\bar\kappa_{C_2})$ may be nonzero, as $\bar\kappa$ is seen by $BP_{\mathbb R}$, and it is nonzero; $8\bar\kappa=0$. Over $C_4$ the formula gives $4\nu\mapsto0$, which agrees with Hill's theorem that $\eta^3\mapsto0$ for all cyclic 2-groups. A harder test, by the second reader: for $Q_8$ step 3 says that torsion of order 8 or more in $\pi_n\mathrm{tmf}$ needs torsion in $\pi_nE_2^{hC_2}$. In the stems 0 to 191 of the atlas's table of tmf, $\mathbb Z/8$ occurs in 3, 20, 51, 99, 147 and 150, and all six pass. $\mathbb Z/4$ occurs also where $C_2$ sees nothing (27, 40, 60, 110, 123), so the factor 4 can not be improved for $Q_8$.
In stem 95 tmf itself gives nothing, $\pi_{95}\mathrm{tmf}=0$ (`proofs/stems-push.md`, §25).

## 4. What is known, and the cheap obstructions (question 2)

- *Published Hurewicz images.* For $C_2$ the three families above. For all cyclic 2-groups, $\eta^3\mapsto0$ (Hill). $C_4$ at height 2 sees more than $C_2$, for instance ε and κ. For $C_4$ at height 4 and for $C_8$ there is no list we know of; they are asked as open questions in Hill–Shi–Wang–Xu, arXiv 1811.07960v3, Questions 1.4 to 1.8. We found no published value of the images of $\nu\theta_4$, $\theta_4\theta_5$ or $\nu\theta_4\theta_5$.
- *$\nu\theta_4$ over $C_2$ is 0.* It has slice filtration at least 33, and in $\pi_{33}(BP_{\mathbb R}^{C_2})$ everything has $x=1$. So the class $p$ does not survive there. Over $C_4$ and $C_8$ we did not decide it; it is not needed.
- *$\theta_4\theta_5$ is 0 over $C_2$ and $C_4$.* Over $C_2$ it has filtration at least 92, and the torsion of $\pi_{92}$ has only $x=28$. Over $C_4$: $\theta_4\theta_5=2\beta'$ with $\beta'$ on $h_0g_3$, so it is the transfer of $\beta'_{C_2}$, and this is 0, since $\beta'$ is torsion of Adams filtration 5, and the one torsion class of stem 92, the image of $g_3$ in Ext, has filtration 4 in the collapsing $C_2$-Adams spectral sequence (1707.03438, §1 and Prop. 6.1).
- *Period and gap.* $\pi_*\Omega$ has period 256 and is 0 in the stems $-3,-2,-1$ (HHR); 95 is not near. We do not claim that $\pi_{95}\Omega=0$.

## 5. Filtration, and what is left (question 3)

- *The algebraic image.* HHR map $H^*(C_8;\pi_*\Omega_{\mathbb O})$ to $H^*(C_8;A_*)$, $A=\mathbb Z_2[\zeta_8]$, $A_*=A[u^{\pm1}]$, $\gamma u=\zeta u$. There $H^{2i}$ in degrees $2k$ with $8\mid k$ is $A/8$ for $i>0$, and 0 in odd degrees; for $8\nmid k$ it is $A/(1-\zeta^k)$ in odd and 0 in even degrees.
  The images of $\theta_4$ and $\theta_5$ have order 2, so they lie in $4A/8$, and their product is 0; ν lies over $k=2$, where 2 is 0, so $\nu\theta_j$ is 0 too. So in filtration 5 this quotient sees nothing.
- *The jump.* This alone would prove little: $4c$ has Adams filtration at least 11, and filtration over $C_2$ can jump far, as it does for $\theta_j$. Filtration does not exclude an image; the transfer does, in all filtrations at once.
- *$C_{16}$ and larger groups* (heights divisible by 8). Here the same argument gives only $8x\mapsto0$, and $4c=\operatorname{tr}_{C_4}^{C_{16}}(c_{C_4})$, where $2c_{C_4}=0$. For a nonzero image, $c$ itself would have to be seen over $C_4$, and its transfer to $C_{16}$ would have to be nonzero in $\pi_{95}$ of a theory of height 8 or more.
  We know of no computation there; the largest complete one we know is $C_4$ at height 4. We see no finite piece of work that would settle it, and no reason to expect a nonzero image.

## 6. Verdict (question 4)

These spectra cannot decide $4c\ne0$: not $\Omega$, not any $E_h^{hG}$ with $G$ without $C_{16}$. No computation of their homotopy should be started for this purpose. For $G\supset C_{16}$, which needs $8\mid h$, it is not excluded, but out of reach.

**The general rule**, for later use: an element $4x$, $x\in\pi_nS$, can be seen over $C_8$ or $Q_8$ only if $x$ is seen in $\pi_n(BP_{\mathbb R}^{C_2})$; over $C_4$ already $2x$ only then, and $4x$ never; $8x$ never over $C_8$ or $Q_8$. Here $n>0$. (Over $C_2$ twice a torsion element is $\operatorname{tr}_e(\operatorname{res}_e)=0$, as $\pi_*BP$ is torsion-free.)

*What would refute the claim:* a class of $\pi_{95}(BP_{\mathbb R}^{C_2})$ that step 1 misses, or a mistake in the norms of step 2.

## 7. Second reading

A fresh instance of Claude first worked out $\pi_{95}(BP_{\mathbb R}^{C_2})=0$, the index formula and the conclusion before it saw this note, then tried to refute the note from the sources, and could not. It corrected one entry of the table, the remark on ε, the source for the subgroups and the wording of step 2, and added the test in tmf. A third instance recomputed steps 1 to 3 and reread the corrected text; it found no step that fails, and widened (b) from $8\nmid h$ to all $G$ without $C_{16}$.

## 8. Rests on

Read by us, in part: 1707.03438v2 (§§1, 6), 0908.3724v4 (§§9, 11), 1507.08083v1, 1811.07960v3 (§1); Hahn–Shi by the second reader. Not read at the source: Hewett, Hu, Hu–Kriz. Their first pages, where we saw them, have no notice against language models. From our own notes: $4c=\nu\theta_4\theta_5$ and its filtration. The claim itself needs neither, as it holds for 4 times any element of stem 95.
