# Stem 95 at 2: the cofibre of $\theta_5$, and $Q(3)$

Notation as in `proofs/stems-push.md` §§21 and 25: $A=h_2x_{92,10}$, $B=h_0x_{95,10}$, $E=\Delta h_2^2Mg+h_1M(\Delta^2h_1)$ (95,16), $v=4c$ and $w=2D$, and $q$ on $\Delta h_1h_3$ (32,6).
Tables are those of Lin, Wang and Xu (LWX, Zenodo 14875701).

**By itself this decides nothing.** That $\eta q\theta_5=0$, which leaves two of the four groups, is proved another way in [`stem-95-two-groups.md`](../proofs/stem-95-two-groups.md). Here: $\eta q\theta_5$ is in filtration 16 or more, so it is on neither $A$ nor $B$: one of the three ways of §25 to $2D\notin\{0,b\}$ goes, and half of another.

## 1. The two values of $\theta_5$

$\nu\theta_4$ is on $p$ (33,4) and $\eta q$ on $h_1\Delta h_1h_3$ (33,7). So $4c=\theta_5\cdot\nu\theta_4$ and $2D=\theta_5\cdot\eta q$ (up to $2F^7$ and $\{0,b\}$, §21) are two values of one map.
LWX have two tables about it, and they do not say the same amount:

| Value | `cofseq_S0__Ctheta5__S0.csv`, `iC = 2` | `Ctheta5_AdamsE2_ss.csv`, the class on the top cell |
|---|---|---|
| $\theta_5\cdot\nu\theta_4$ | nothing shorter than 5: filtration $\ge9$ | (96,4), level 9993: $d_r=0$ for $r<7$, filtration $\ge11$ |
| $\theta_5\cdot\eta q$ | nothing shorter than 4: filtration $\ge11$ | (96,7), level 9991: $d_r=0$ for $r<9$, filtration $\ge16$ |

§25 went by the first. By the second, $\eta q\theta_5\in F^{16}\pi_{95}$.

## 2. $\eta q\theta_5\in F^{16}$, by hand

Because the row (96,7) is machine-made and carries much, here are two arguments that do not use it. $E_\infty$ of the sphere is empty in stem 95 in the filtrations 12 to 15, so filtration 12 is as good as 16.

**In the cofibre $C$ of $\theta_5$** (a second instance of Claude, which had the claim about $B$ and not our argument).

- $h_5^2\cdot\Delta h_1h_3=0$, so there is a class $\hat q$ on the top cell in (95,6), and $d_2$, $d_3$ vanish on it (LWX).
- $h_1$ kills every class of $E_2(C)$ in (94,10): the three of the bottom cell and the two of the top cell, which are $h_0$-multiples.
- So $d_4(h_1\hat q)=h_1\,d_4(\hat q)=0$, and $d_2$, $d_3$ vanish too. By the boundary theorem $\theta_5\cdot\eta q$, of source filtration 7, is then in filtration at least $7+2+3=12$. $\square$

**In homotopy**, for $B$ and $A+B$ only. Suppose $w=\eta q\theta_5$ is detected by one of them.

- $\sigma w$ is then detected in filtration 12 by $h_3B=h_0^2g_2D_2$ (102,12), as $h_3A=0$. This class is not zero on $E_\infty$ (§16, step 2: $2\sigma\beta$ is detected by it).
- $\sigma w=\theta_5\cdot\sigma\eta q$. As $h_3\cdot h_1\Delta h_1h_3=0$, $\sigma\eta q\in F^9\pi_{40}$. Filtration 9 of stem 40 is empty on $E_2$, so it is $\epsilon z+F^{11}$ with $z$ on $h_1\Delta h_1d_0$ (40,10) and $\epsilon\in\{0,1\}$.
- $\theta_5F^{11}\subseteq F^{13}$, and $\theta_5z\in F^{13}$ because $h_5^2\cdot h_1\Delta h_1d_0=0$. So $\sigma w\in F^{13}$. Contradiction. $\square$

*What it changes.* In §25: case 2 goes, and of case 3 only "$\eta q\theta_5$ is on $E$" stays. As $b$ is on $B$, in filtration 11, $2D\notin\{0,b\}$ now needs $\eta q\theta_5\ne0$, on $E$ or $g^3m$. That is the $d_{10}$ of case 1, or $E$.

*On $E$* (not read by the second instance). It needs $q\theta_5$ in the filtrations 10 to 14: otherwise $\hat q$ lives to $E_9$, $d_9(h_1\hat q)=h_1\,d_9(\hat q)$, and the one class of the bottom cell in (94,15), $M(\Delta^2h_1)$, supports a $d_3$. §25 already found that weights speak against it.

*What it says nothing about.* $4c$: $h_3p\ne0$, so $\sigma$ gives no condition. We multiplied $h_1x_{94,8}$, $A$, $B$, $P^3c_0h_6$, $E$ and $g^3m$ by every permanent class of stems 1 to 31, in LWX's ring; apart from $h_3B$, no product gives a new condition.

*Assumed.* LWX's ring, their $E_\infty$ page and the $d_2$, $d_3$ of their table of $C$, all machine-made; the boundary theorem. The second argument also needs that $h_3B$ is not hit, which rests on $x_{103,7}$ and $h_3\Delta_1g_2$ being permanent (§16, ours).
We did not add $C$ to our engine: what its rules could say about a value of $\theta_5$ is what the module structure over the sphere says, and that is what was done by hand here.

*The route through $\theta_4$.* $4c=\theta_4\cdot\nu\theta_5$, with $\nu\theta_5$ in stem 65. In `cofseq_S0__Ctheta4__S0.csv` both rows (65,3) with `iC = 2` are open; we did not read their table of the cofibre of $\theta_4$.

## 3. $Q(3)$ (on paper)

Question: is $\{g^3m\}$ nonzero in $\pi_{95}Q(3)$ and not in $\eta\,\pi_{94}Q(3)$? That would exclude case 1 of $2D$. (Behrens–Ormsby, arXiv 1211.0076v5: $Q(3)$ is the totalization of $\mathrm{TMF}\Rightarrow\mathrm{TMF}_0(3)\times\mathrm{TMF}\Rrightarrow\mathrm{TMF}_0(3)$.)

- $\mathrm{TMF}$ itself sees nothing: $\pi_{95}\mathrm{tmf}=0$ at 2 (§25). So $\{g^3m\}$ could only be seen by a class of layer 1 in $\pi_{96}$ or of layer 2 in $\pi_{97}$.
- Its Adams–Novikov filtration is about 17, so such a class needs filtration about 15 or more.
- In $\mathrm{TMF}_0(3)$ there is, as far as we know, nothing above filtration 7 (the horizontal vanishing line of the $C_2$-fixed points; recalled, not read at a locator). So layer 2 and the $\mathrm{TMF}_0(3)$ part of layer 1 are out.
- What is left is torsion in $\pi_{96}\mathrm{TMF}$. In LWX's table of tmf, stem 96 and Adams filtration 15 to 59, the classes that $h_0$ kills lie in filtrations 23, 31 and 39 (with two $h_0$-multiples each for 23 and 39), and all are multiples of $w_1$, that is, $v_1$-periodic.
  We take these to have low Novikov filtration; this is read from their names, not from a chart. We did not look at higher tmf degrees that $\Delta^8$ brings to 96.
- The sentence of Behrens, Hill, Hopkins and Mahowald (arXiv 1708.06854v4, Remark 12.5) that $Q(3)$ detects $\bar\kappa^6$ is about a class of tmf type and does not help here.

**So a computation is not worthwhile:** on this reading $Q(3)$ does not see $\{g^3m\}$, and if it did, one would still have to know $\pi_{94}Q(3)$ to speak about $\eta$. The cost would be a reading of the charts of $\mathrm{TMF}$ in degree 96 and a proof of the two filtration statements, no machine run.
