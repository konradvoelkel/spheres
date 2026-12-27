# Which torsion elements of the motivic stable stems are nilpotent

A note on Hornbostel's Question 2.1 (arXiv 1511.07292v4, p. 5): for which fields $k$ and in which bidegrees is every torsion element of $\pi_{*,*}(\mathbb 1_k)$ nilpotent?
Here $\pi_{s,w}$ has stem $s$ and weight $w$, $S^{2,1}=\mathbb P^1$, and $\eta\in\pi_{1,1}$. The item is `motivic_nishida_nilpotence`.

**The theorems A, B and C are ours: put together here from cited results, refereed by nobody. A second reading within the atlas (2026-12-27, by another instance of Claude) found no gap and repaired some steps.**

- **Theorem A.** Let $k$ be a field, $p$ a prime that is not its characteristic, $n\geq1$, and $x\in\pi_{2n,n}(\mathbb 1_k)$ killed by a power of $p$. Then $x$ is nilpotent.
- **Theorem B.** Every torsion element of $\pi_{s,w}(\mathbb 1_{\mathbb C})$ with $2w\leq s$ is nilpotent.
- **Theorem C.** For every odd prime $p$ there is an element of $\pi_{2p^2-2p-2,\,p^2-p}(\mathbb 1_{\mathbb C})$ that is killed by a power of $p$ and is not nilpotent. Over $\mathbb R$ there is
  one in the same bidegree.
  Over $\mathbb C$ the existence of such an element is A. Krause's (thesis, Bonn 2018), in another bidegree on the same line through the origin; see the end of §3.

So the restriction to odd torsion, which Hornbostel suggests as a possibility (p. 5), does not save the statement over $\mathbb C$ or $\mathbb R$. By his Theorem 2.7 the unstable Kahn–Priddy
theorem of his Definition 2.2 then fails over both fields at every odd prime too. In C, $2w=s+2$: the half-plane of B cannot be replaced by $w\leq(\frac12+\varepsilon)s$ for any $\varepsilon>0$, since
$w/s\to\frac12$ for $p\to\infty$.

## 1. Theorem A: what the stable Kahn–Priddy theorem gives

Balderrama (arXiv 2604.12679v1, Theorem 3.1 and Corollary 3.2, pp. 11–12): over a base with $p$ invertible the map $\varphi_p(y)=y^p-y$ of $\Omega^\infty\mathbb 1$ lifts through the transfer
$\Omega^\infty\Sigma^\infty_+B_{\mathrm{ét}}C_p\to\Omega^\infty\mathbb 1$. The paper says nothing on nilpotence. The way from there to A follows Nishida's proof as Hornbostel presents it (Propositions 2.5
and 2.6, Theorem 2.7, pp. 8–9), with the étale classifying space in place of the simplicial one.

**Notation.** Let $V$ be the regular representation of $C_p$ over $k$, $E_j\subset jV$ the complement of the fixed subspace, $X_j=E_j/C_p$, $\pi\colon E_j\to X_j$ and $q\colon X_j\to\operatorname{Spec}k$. As $p$ is
prime, $C_p$ acts freely on $E_j$; $\pi$ is a finite étale $C_p$-torsor, $X_j$ is smooth, connected and quasi-projective, and $\operatorname{colim}_jX_j=B_{\mathrm{ét}}C_p$ (Morel–Voevodsky). Write
$t\colon\Sigma^\infty_+X_j\to\Sigma^\infty_+E_j$ for the finite étale transfer, $e\colon\Sigma^\infty_+E_j\to\mathbb 1$ and $c\colon\Sigma^\infty_+X_j\to\mathbb 1$ for the collapse maps, and $\mathcal V=\pi_*\mathcal O$, a bundle of rank $p$ on $X_j$.

1. **The transfer.** Balderrama's transfer restricted to $X_j$ is $e\circ t$. *Our step.* His transfer is the Adams isomorphism $\tau$ of Gepner–Heller followed by the restriction to the underlying spectrum. By their
   Definition 6.4 (arXiv 1910.11485v1, §6.1) $\tau$ is adjoint to a map $\hat\tau$, so the composite is the map underlying $\hat\tau$; and $\hat\tau$ is made from the map $\mathbb 1\to\Sigma^\infty_+C_p$ dual to
   the collapse (the Wirthmüller isomorphism for the diagonal). Twisted by the torsor, this is $\mathbb 1\to\pi_\sharp\mathbb 1$ over $X_j$, the finite étale transfer.
   A second way, following their introduction (p. 4): for the torsor $\pi$ the Adams isomorphism is the ambidexterity $\pi_\sharp\simeq\pi_*$, so the composite over $X_j$ is the unit $\mathbb 1\to\pi_*\mathbb 1\simeq\pi_\sharp\mathbb 1$; and
   fixed points commute with $q_\sharp$ (Corollary 6.35 there).
2. **Lifting $x$.** $S^{2n,n}=S^n\wedge\mathbb G_m^{\wedge n}$ is a suspension as $n\geq1$, so the $p$-th power, which factors through the reduced diagonal, is zero on pointed maps
   $S^{2n,n}\to\Omega^\infty\mathbb 1$, and $\varphi_p$ is $-1$ there. The theorem is about a map of motivic spaces over $k$, not only about sheaves, so it applies to $[S^{2n,n},-]$ over $k$ itself; subtract from the lift its value at the
   base point, which the transfer sends to $0$. So $x$ is in the image of the transfer. $S^{2n,n}$ is compact: there are $j$ and $\alpha\in\pi_{2n,n}(\Sigma^\infty_+X_j)$ with $e\,t\,\alpha=x$. We may
   enlarge $j$, and take $j(p-1)>n+1$.
3. **Periodicity.** $\mathcal V\otimes\mathcal V\cong\mathcal V^{\oplus p}$ because the torsor is trivial over $E_j$. So $v=[\mathcal V]-p\in K_0(X_j)$ has $v^2=-pv$. An element of rank $0$ in $K_0(X_j)$ is nilpotent; hence $Mv=0$ for a power
   $M$ of $p$. If $M\mid M'$, the class of $M'\mathcal V$ is that of the trivial bundle, and the motivic J-homomorphism $K(X_j)\to\operatorname{Pic}(\mathcal{SH}(X_j))$ (Bachmann–Hoyois, arXiv 1711.03061v5, §16.2, p. 95) gives
   an equivalence $\theta\colon S^{2pM',pM'}_{X_j}\simeq\operatorname{Th}(M'\mathcal V)$.
4. **The correction.** Over $E_j$ the bundle $\mathcal V$ is trivial in a canonical way. Comparing with $\pi^*\theta$ gives a unit $J(a)\in[\Sigma^\infty_+E_j,\mathbb 1]$. Multiply $\theta$ by a unit of $\pi_{0,0}(\mathbb 1_k)$ so that $J(a)$ is
   $1$ at a rational point of $E_j$. The fixed subspace has codimension $d=j(p-1)$, so $\Sigma^\infty_+E_j\simeq\mathbb 1\oplus S^{2d-1,d}$, and $J(a)=(1,b)$ in this splitting. The component of $t\alpha$ in $\pi_{2n,n}(S^{2d-1,d})=\pi_{2n-2d+1,\,n-d}(\mathbb 1)$
   is zero by Morel's connectivity theorem (`motivic_stable_vanishing`; over any field, perfect or not: Druzhinin, Theorem 1 and Remark 2), since $n-d+1<0$. So $J(a)\circ t\alpha=e\,t\,\alpha=x$.
5. **The norm.** Let $p^ix=0$ with $i\geq1$, choose $m\geq1$ with $M\mid nm$, and put $z=x^m\in\pi_{2M',M'}(\mathbb 1)$, $M'=nm$; then $p^iz=0$. The norm $\pi_\otimes\colon\mathcal{SH}(E_j)\to\mathcal{SH}(X_j)$ (Bachmann–Hoyois) takes the pullback of $z$ to
   $N(z)\colon\operatorname{Th}(M'\mathcal V)\to\mathbb 1_{X_j}$, and $\pi^*N(z)=z^{\wedge p}$. In $\pi_{0,0}(\mathbb 1_{X_j})$
   $$N(p^i)=p^i+u\,T,\qquad u=\frac{p^{ip}-p^i}{p}=p^{i-1}\bigl(p^{i(p-1)}-1\bigr),$$
   with $T\colon\mathbb 1\to\pi_\sharp\mathbb 1\to\mathbb 1$: the maps from a set with $p$ elements to one with $p^i$ elements are $p^i$ constant ones and $u$ free orbits. This is the distributive law, Corollary 5.13 there, p. 24, applied to $\mathbb 1\to\mathbb 1^{\oplus p^i}\to\mathbb 1$: the component of the norm of the diagonal in a summand
   $\pi_\sharp\mathbb 1=\pi_*\mathbb 1$ is adjoint to a norm of the identity, so it is the unit, and the fold map gives the counit; together they are $T$. As $N(p^i)N(z)=N(p^iz)=N(0)=0$,
   $$p^iN(z)+u\,T\,N(z)=0.$$
6. **Conclusion.** Let $\beta\in\pi_{2pM'+2n,\,pM'+n}(\Sigma^\infty_+X_j)$ be $\alpha$ followed by $q_\sharp(N(z)\circ\theta)$. Step 5 gives $p^i\beta+u\,T\beta=0$. Apply $c$. By naturality of the transfer $c(T\beta)$ is $t\alpha$, then
   $J(a)$, then $z^p$, that is $\epsilon\,x\,z^p$ (step 4), where $\epsilon\in\{\langle1\rangle,\langle-1\rangle\}$ is the unit from exchanging spheres. So $u\,x\,z^p=-\epsilon\,p^i\,c(\beta)$. Multiply by $z$: the right side is zero, since $p^iz=0$. The factor $p^{i(p-1)}-1$ is prime to $p$, so
   $$p^{i-1}\,x^{1+m(p+1)}=0.$$
   This power of $x$ is again in a bidegree $(2n',n')$ with $n'\geq1$. Induction on $i$ ends the proof. $\square$

**The rest of the line $s=2w$.** For $n<0$ the group is zero (connectivity); for $n=0$ it is $GW(k)$, and Zibrowius's Proposition A.1 (Hornbostel, p. 18) says that torsion is nilpotent there over perfect fields of characteristic $\neq2$.

**Where the proof needs $s=2w$.** In step 3. For $S^{s,w}$ with $s\neq2w$ the norm of the sphere contains a permutation sphere of the simplicial circle or of $\mathbb G_m$ with $C_p$ acting through the étale torsor. This is not the Thom space
of a bundle, and there is no reason for a multiple of it to become trivial over $X_j$. For $\eta$ some step has to fail: over a field that is not formally real $\eta$ is torsion and not nilpotent. The lift of step 2 needs $s-w\geq1$, so for $\eta$ it is missing too;
for $\mu_9\in\pi_{9,5}$ over $\mathbb C$ step 2 holds, so there it is the periodicity that fails.

**A test.** Let $k$ be an extension of $\mathbb C$, $\beta$ the element of C pulled back to $k$, and $\{a,b\}$ a symbol of units. Then $\beta\{a,b\}$ has $s=2w$, and its square is zero because $\{a,a\}=\{a,-1\}$ is 2-torsion. A sum of $r$ such elements has vanishing $(r+1)$-st power, as A demands.
Over $\mathbb R$ take $d_1\in\pi_{32,18}$ and $\rho=[-1]\in\pi_{-1,-1}$, both not nilpotent. Then $\rho^4d_1\in\pi_{28,14}$ is torsion on the line, and it is nilpotent, as A demands: after inverting $\rho$ the element $d_1$ becomes a class of the
topological stem $14$ (Bachmann, arXiv 1608.08855), so $\rho^ad_1^b=0$ for some $a,b$. The bound $n\geq1$ is needed: for $n=0$ step 2 has no suspension, and $\varphi_p(x)=x^p-x$.

## 2. Theorem B

1. Let $p$ be a prime. After $p$-completion, complex realization $\pi_{s,w}\to\pi_s$ is an isomorphism for $s>0$, $w\leq\frac12s+1$, and for $s=0$, $w\leq0$: Gheorghe–Isaksen, Theorem 4.5, for $p=2$ (`gheorghe_isaksen_tau_local_betti`); Stahn, Proposition 5.9,
   for odd $p$ (`stahn_tau_local_betti_3`). For $s<0$ and $2w\leq s$ the completed group is zero: the Adams–Novikov spectral sequence has nothing in negative stems.
2. If $p^iy=0$ and $y\mapsto0$ in the completion $\mathbb 1^\wedge_p$, then $xy=0$ for every $x$ with $p^ix=0$. The fibre of $\mathbb 1\to\mathbb 1^\wedge_p$ has uniquely $p$-divisible homotopy, so $y=p^iy'$, and $xy=\pm(p^ix)y'=0$.
3. Let $x\in\pi_{s,w}(\mathbb 1_{\mathbb C})$, $2w\leq s$, $p^ix=0$. If $s<0$, or $s=0$ (the completed group is $\mathbb Z_p$, torsion-free), then $x\mapsto0$ and $x^2=0$ by step 2. If $s>0$, a power $x^m$ realizes to $0$ by Nishida; $x^m$ is in the same
   half-plane, so it is zero in the completion, and $x^{m+1}=0$ by step 2.
4. A torsion element is a finite sum of elements of prime power order; products for different primes vanish. $\square$

## 3. Theorem C

1. **A class of Ext with no nilpotence.** Let $p$ be odd, $I=(p,v_1,v_2,\dots)$. The Hopf algebroid $BP_*BP$ maps to $BP_*BP/I=\mathbb F_p[t_1,t_2,\dots]$ and on to $\mathbb F_p[t_1]/t_1^p$ with $t_1$ primitive. The element $\beta_1\in\operatorname{Ext}^{2,2p(p-1)}$ comes from $v_2$ by two
   connecting maps: first $t_1^p-v_1^{p-1}t_1$ modulo $p$, then its cobar differential divided by $p$, which modulo $I$ is $-\sum_{0<i<p}\frac1p\binom pi\,t_1^i\otimes t_1^{p-i}$ (the second summand contributes multiples of $p$ and $v_1$ only). In
   $\operatorname{Ext}_{\mathbb F_p[t_1]/t_1^p}(\mathbb F_p,\mathbb F_p)=\Lambda(h)\otimes\mathbb F_p[b]$ this is $\pm b$. So $\beta_1^m\neq0$ in Ext for all $m$.
2. **The element over $\mathbb C$.** The $p$-completed motivic Adams–Novikov spectral sequence has $E_2=\operatorname{Ext}\otimes\mathbb Z_p[\tau]$, a class of internal degree $t$ in weight $t/2$, and a differential vanishes if its realization does (Stahn, arXiv 1606.06085v2,
   Propositions 5.3 and 5.6, pp. 13–16). $\beta_1$ is a permanent cycle in topology (Toda; the first differential starts at $\beta_{p/p}$, in the larger stem $2p^3-2p^2-2$: Stahn p. 18, from Ravenel, Theorem 4.4.22), so also here, in stem $2p^2-2p-2$ and weight $p^2-p$ (Stahn's table on p. 18). Let $\tilde\beta$ be an element that it detects.
3. **Not nilpotent.** The class $\beta_1^m$ has weight $t/2$, $t$ its internal degree. A differential $d_r$ into it comes from internal degree $t-r+1<t$, where all weights are $\leq\frac12(t-r+1)$. So nothing hits it, and $\tilde\beta^m\neq0$ for all $m$.
   A second proof of this step: the cofibre $C\tau$ is a ring spectrum with $\pi_{s,w}(C\tau)\cong\operatorname{Ext}^{2w-s,2w}_{BP_*BP}$ as rings (Gheorghe, arXiv 1701.04877v1, Proposition 1.2, for $p=2$; at all primes by the same argument, Gheorghe–Wang–Xu,
   arXiv 1809.09290v3, p. 4). The unit $\mathbb 1\to C\tau$ sends $\tilde\beta$ to $\beta_1$, whose powers are not zero by step 1.
4. **Integral lift.** In a stem $s>0$ and a fixed weight $E_2$ has finitely many finite groups, so $p^i\tilde\beta=0$ for some $i$. The cofibre of $\mathbb 1\to\mathbb 1^\wedge_p$ has homotopy on which $p$ is invertible, so $\tilde\beta$ goes to zero there and
   lifts to $\beta'\in\pi_{s,w}(\mathbb 1_{\mathbb C})$. This group is torsion, since rationally it is $H^{-s,-w}(\mathbb C;\mathbb Q)=0$ for $w>0$; a multiple $\beta$ of $\beta'$ by a number prime to $p$ has order a power of $p$. Its image is a unit multiple of
   $\tilde\beta$, so $\beta$ is not nilpotent.
5. **Over $\mathbb R$.** Let $\sigma$ be complex conjugation on $\pi_{*,*}(\mathbb 1_{\mathbb C})$. Conjugation is a homeomorphism from the complex points of $X$ to those of its conjugate, and has degree $(-1)^w$ on the realization of $S^{s,w}$. As $w=p^2-p$ is
   even, $\sigma\beta$ and $\beta$ have the same realization. On this bidegree, where $2w=s+2$, realization is injective after $p$-completion (Stahn, Proposition 5.9), and the $p$-power torsion of $\pi_{s,w}(\mathbb 1_{\mathbb C})$ embeds in the completed
   group: $\pi_{s+1,w}(\mathbb 1^\wedge_p)$ is finite, so the kernel is the uniquely $p$-divisible group $\pi_{s,w}$ of the fibre. Hence $\sigma\beta=\beta$. The transfer of $\beta$ to $\mathbb R$ is $p$-power torsion, and pulls back to
   $\beta+\sigma\beta=2\beta$, which is not nilpotent since $p$ is odd. $\square$

**Krause's theorem** (*Periodicity in motivic homotopy theory and over $BP_*BP$*, thesis, Bonn 2018, read 2026-12-27). Theorem 6.12 (p. 125): a compact $p$-complete cellular motivic ring spectrum $R$ over $\mathbb C$ has a
non-nilpotent element whose slope $w/n$ is that of the minimal vanishing line of $\pi_{n,w}(R)$. The possible slopes are $d_{ij}=p^{j+1}(p^i-1)/(2p^{j+1}(p^i-1)-2)$ for $i>j\geq0$ (p. 124), the slope being the largest $d_{ij}$ with
$K(\beta_{ij})_{**}R\neq0$ (Theorem 6.11). For the completed sphere it is the largest of all, $d_{1,0}=(p^2-p)/(2p^2-2p-2)$, the slope of the element of Theorem C (Definition 6.15 and Remark 6.17, p. 126). So for every prime $p$ he has a
non-nilpotent element of the completed sphere on this line, and up to powers it is the only one there. What the thesis does not say, and is ours: the bidegree $(2p^2-2p-2,p^2-p)$ itself and not a multiple of it,
that $\beta_1$ detects the element, the integral lift, and the case of $\mathbb R$. He does not name Hornbostel's question; he notes that Nishida's theorem has no direct motivic analogue (p. 8), with $\eta$ and an element
$\overline\kappa_2\in\pi_{44,24}$ at $2$ (Example 6.18, p. 127) as examples. Theorem 6.11 also says that no group above a line of slope $d_{1,0}$ is different from zero in the completed sphere, so the question over $\mathbb C$ is about the bidegrees between the
slopes $\frac12$ and $d_{1,0}$, up to a constant.

## 4. What remains

- Over $\mathbb C$: single bidegrees with $w>\frac12s$. Many hold for trivial reasons (the group is zero), and $\eta$, $\mu_9$, $d_1$ and the elements of C show that no larger half-plane through the origin does.
- Over other fields: everything off the lines $s=w$ (Zibrowius, for perfect fields of characteristic $\neq2$) and $s=2w$ (Theorem A); on the line $s=2w>0$ in characteristic $p$, the $p$-power torsion.
- In étale motivic homotopy theory the theorem holds without these exceptions: Mattis–Tubach (arXiv 2511.09476v2, Corollary 5.4, p. 12) prove that over an étale bounded scheme every torsion map $S^{p,q}\to\mathbb S$ is nilpotent.
