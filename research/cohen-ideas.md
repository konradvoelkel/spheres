# Ideas for the atlas from the works of Frederick R. Cohen

> 2026-12-26. The sixth of the ten mathematicians Konrad asked for, after [`toda-ideas.md`](toda-ideas.md). **All eight ideas were built on 2026-12-26** (essays `braids`, `from-unstable-to-stable`, `exponents`, `odd-primes`; six errata; two problems). What follows is the note as it was written before; where the two differ, the atlas is right. The list of works, with what was obtained and read, is [`cohen-bibliography.md`](cohen-bibliography.md).

The atlas has one theorem of F. Cohen's, with Moore and Neisendorfer: at an odd prime $p$ the sphere $S^{2n+1}$ has exponent $p^n$ (essay `exponents`). This reading looked for what lies beside it.

How sure each statement is: **theorem** (proved, with the place), **stated** (claimed at the place, proof elsewhere or not given), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the statement at the place named, not that it checked the proof.
"Helper" means that only a cheaper model read it; read the place before anything is cited. "Not in the atlas" rests on searches of the data and the essays.

## 1. The answer in short

No new value for a homotopy group of a sphere. The gain is a second description of all of them, by braids, and a clearer line between three things that are easily confused: "2 times", "composed with degree 2", and "looped degree 2".

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **The homotopy groups of $S^2$ are groups of braids**, and $\eta$ is the braid that closes to the Borromean rings | a new essay with a picture and a test | theorem, stated; the braid checked by us | read the proof (Berrick–Cohen–Wong–Wu 2006), which we lack | medium |
| 2 | **Degree 2 is not multiplication by 2**: on which odd spheres they agree | a section in `from-unstable-to-stable`, a computation with our tables | stated | find where they first differ on $S^5$ | medium |
| 3 | **Moore spaces have larger torsion than one expects**: order 8 in $\pi_7$ of a mod 4 Moore space, by hand | a section in `exponents` | theorem; the example ours | none | small |
| 4 | **The order of a bundle over configuration spaces**, where the exponent theorem and vector fields meet in one formula | a table with a test in `exponents` or `vector-bundles` | theorem | none | small |
| 5 | **$\mathbb{F}_2$ and $\mathbb{Z}$ from braids**: the Eilenberg–Mac Lane spectra as Thom spectra over $\Omega^2S^3$ | a section in the essay of idea 1, a table of the homology of $\Omega^2S^3$ | theorem | none | medium |
| 6 | **$SL_2(\mathbb{Z})$ and the odd torsion**: the cohomology of $SL_2(\mathbb{Z})$ with polynomial coefficients looks like two of Anick's spaces | a section in `odd-primes` | theorem, except one statement that is wrong as printed | none | small |
| 7 | **Six errors and misprints** | entries on the corrections page | shown by us | decide whether errors away from spheres belong there | small |
| 8 | **Open questions** on exponents and degree 2 | entries in the list of open problems | stated | search for later answers | small |

## 2. The ideas in detail

### 2.1 Homotopy groups as braids (theorem, stated)

A braid is *Brunnian* if it becomes trivial when any one strand is removed. Let $\mathrm{Brun}_n(S)$ be the group of Brunnian braids with $n$ strands on a surface $S$. Cohen–Wu, *On braid groups and homotopy groups* (Geom. Topol. Monogr. 13, 2008), Theorem 6.4, p. 184 (read), for $k\geq4$:
$$1\to\mathrm{Brun}_{k+2}(S^2)\to\mathrm{Brun}_{k+1}(\mathbb{R}^2)\to\mathrm{Brun}_{k+1}(S^2)\to\pi_k(S^2)\to1 .$$
So an element of $\pi_k(S^2)=\pi_k(S^3)$ is a Brunnian braid on the sphere, up to those that can be drawn in the plane. The proof is in Berrick–Cohen–Wong–Wu, *J. Amer. Math. Soc.* 19 (2006), not read.

- **$\eta$.** Cohen–Wu, arXiv:math/0409307v1, p. 10 (read): the commutator $[x_1,x_2]$ of two cabled braids represents the Hopf map, and its closure is the Borromean rings; "left as an exercise". Ours, by two independent computations (Artin's action on the free group; the Burau matrices): with
  $A_{12}=\sigma_1^2$, $A_{23}=\sigma_2^2$, $A_{13}=\sigma_2\sigma_1^2\sigma_2^{-1}$, $x_1=A_{13}A_{23}$, $x_2=A_{12}A_{13}$, we get $x_2x_1x_2^{-1}x_1^{-1}=(\sigma_2^{-1}\sigma_1)^3$. This can be a test.
- **A small case.** $\mathrm{Brun}_4(S^2)$ is the congruence subgroup of level 4 in $PSL_2(\mathbb{Z})$: Example 6.6, p. 184 (read); Cohen's lecture notes, Theorem 23.1(3), p. 63 (read). It lies just outside the range of the theorem.
- **What is lost modulo link homotopy.** Only $\pi_1$ and $\pi_2$ of $\Omega S^2$, so the degree and $\eta$, survive in the quotient that forgets everything but link homotopy, whose $n$-th homotopy group is $\mathbb{Z}^{(n-1)!}$: math/0409307v1, p. 10, items (2) and (3) (read).
- **Not in these texts:** Jie Wu's description of $\pi_n(S^3)$ by commutators in a free group. They only cite it (*Math. Proc. Cambridge Philos. Soc.* 130, 2001).

### 2.2 Degree 2 and multiplication by 2 (stated)

On an odd sphere, composing with a map of degree 2 sends $\alpha$ to $2\alpha$ plus a term with the Whitehead square $w=[\iota,\iota]$ and the Hopf invariant of $\alpha$. Cohen–Johnson, *On the degree 2 map for a sphere* (arXiv:math/0509533v1), p. 3 (read):

- after one loop the two maps are homotopic exactly on $S^1$, $S^3$, $S^7$, where $w=0$ (Proposition 1.6(1));
- after two loops exactly where $w$ is divisible by 2 (Proposition 1.6(2)), so on $S^1,S^3,S^7,S^{15},S^{31},S^{63}$ and on no sphere whose dimension is not $2^j-1$. This is the Kervaire invariant again. Hence on $S^{15}$, $S^{31}$, $S^{63}$ a map of degree 2 does double every homotopy class.
- On other spheres many loops are needed, if any number is enough: at least 3 on $S^5$, 7 on $S^9$, 5 on $S^{11}$, 7 on $S^{13}$, 15 on $S^{17}$ (Table 1, p. 2, read in the text layer).

The paper refers to Cohen's course of 1987 for the proof; we do not have it. **Result:** up to stem 32 there is no such class on any odd sphere (essay `from-unstable-to-stable`). The texts name no homotopy class on which the two maps differ. With the generators, Hopf invariants and $\Delta$ in our element tables one can look for the first one on $S^5$. The essay already has the even case, a map of degree $d$ on $S^4$.

### 2.3 Torsion in Moore spaces (theorem)

Let $P^m(q)=S^{m-1}\cup_qe^m$. One might expect $q$ to kill its homotopy groups. It does not.

- For $p>3$, $n>1$, $k>0$ the groups $\pi_{2p^kn-1}(P^{2n+1}(p^r))$ and $\pi_{4p^kn-2p^k-1}(P^{2n}(p^r))$ contain $\mathbb{Z}/p^{r+1}$: Cohen–Moore–Neisendorfer, *Torsion in homotopy groups*, Theorem 1.4, p. 123 (read). The first case is $\mathbb{Z}/25$ in $\pi_{19}(P^5(5))$.
- At 2: $\pi_{3+8t}(P^5(4))$ contains $\mathbb{Z}/8$, and $\pi_{7+8t}(P^9(2^r))$ contains $\mathbb{Z}/2^{r+1}$ for $r=2,3$, for all $t\geq1$: Amelotte–Cohen–Luo, arXiv:2111.03944v1, Theorem 6.6, p. 20 (read). The proof of Theorem 6.5 there gives an element of order 8 in $\pi_7(P^5(4))$. For $P^5(4)$ the proof shows an element of order at least 8, but not why it generates a direct summand (helper).
- **By hand (ours).** At 2, $\pi_7(S^4)$ is $\mathbb{Z}\nu_4\oplus\mathbb{Z}/4\,E\nu'$ with $[\iota_4,\iota_4]=2\nu_4-E\nu'$. A map of degree $d$ sends $\nu_4$ to $d^2\nu_4-\tfrac{d(d-1)}{2}E\nu'$, and in $P^5(d)$ both this and $d[\iota_4,\iota_4]$ become zero. For $d=4$ what is left of $\pi_7(S^4)$ is
  $\mathbb{Z}/8\oplus\mathbb{Z}/2$. For $d=8$ it is $\mathbb{Z}/16\oplus\mathbb{Z}/4$. So the element of order $2d$ is $\nu_4$. This uses the formula that `from-unstable-to-stable` already has.
- If $X$ is simply connected with nonzero reduced mod $p$ homology, $p>3$, then $p\,\pi_*(\Sigma^2X)$ is not finite: *Torsion in homotopy groups*, Corollary 14.4, p. 166 (read in the text layer).
- The exponent theorem holds for spaces. The $p^n$-th power map is null on $\Omega^{2n}$ of the $(2n+1)$-connected cover of $S^{2n+1}$, and no power map is null on $\Omega^{2n-2}$ (*The double suspension and exponents*, Corollary 1.6 (helper) and the note added in proof, p. 565 (read), where the second half is a result of Selick and Neisendorfer without proof).

### 2.4 The order of a bundle over configuration spaces (theorem)

Let $\xi_{n,k}$ be the $k$-plane bundle over the space of $k$ unordered points in $\mathbb{R}^n$, and $\phi_{n,k}$ the smallest number of copies whose sum is stably trivial. F. Cohen, R. Cohen, Kuhn, Neisendorfer, *Bundles over configuration spaces*, Pacific J. Math. 104 (1983), Theorem 1.1, p. 48 (read): for $n\not\equiv0$ mod 4
$$\phi_{n,k}=2^{\rho(n-1)}\prod_{3\leq p\leq k}p^{\lfloor(n-1)/2\rfloor},$$
where $\rho(m)$ counts the integers from 1 to $m$ that are 0, 1, 2 or 4 mod 8. For $n\equiv0$ mod 4 it is this number or twice it; whether that was settled later is not known to us.

For $k=2$ this is Adams's order of the line bundle on $\mathbb{RP}^{n-1}$, from the theorem on vector fields. The odd factors come from the exponent theorem: $p^{\lfloor(n-1)/2\rfloor}$ is the exponent of $S^n$ for odd $n$. So one table has both theorems in it, for example $\phi_{3,3}=12$, $\phi_{5,3}=72$, $\phi_{7,5}=27000$ (our arithmetic).

### 2.5 The spectra of $\mathbb{F}_2$ and $\mathbb{Z}$ from braids (theorem)

- The Thom spectrum of the double loop map $\Omega^2S^3\to BO$ that extends the nontrivial map $S^1\to BO$ is $H\mathbb{F}_2$, and there is a map $\Omega^2S^3\langle3\rangle\to BSF$ with Thom spectrum $H\mathbb{Z}$. Both are Mahowald's; short proofs in Cohen–May–Taylor, Illinois J. Math. 25 (1981), Theorems 1 and 2, p. 99 (read).
- Helper: $\Omega^2S^3$ has the homology of the infinite braid group, and the map to $BO$ is then the permutation of the strands (same paper, p. 104). So $H\mathbb{F}_2$ is made from braids.
- The $p$-torsion of the integral homology of $\Omega^2S^3$ all has order $p$: Cohen, *The homology of $\mathcal{C}_{n+1}$-spaces*, LNM 533, Corollary 3.13, p. 235 (read). The homotopy groups of $S^{2n+1}$ have exponent $p^n$, the homology of $\Omega^2S^{2n+1}$ only $p$.
- The mod 2 homology is polynomial on classes of degree $2^j-1$, $j\geq1$ (helper), like the dual Steenrod algebra. Its dimensions, and those of the finite braid groups, give a table with a test: $\dim H_q(B_r;\mathbb{F}_2)$ is the number of ways to write $r$ as a sum of $r-q$ powers of 2 (helper, checked for $r\leq40$).

### 2.6 $SL_2(\mathbb{Z})$ and the fibrations behind the exponent theorem (theorem, with an error)

Callegaro–Cohen–Salvetti, arXiv:1204.5390v1. Let $M=\mathbb{Z}[x,y]$ with $SL_2(\mathbb{Z})$ acting. For $p>3$ the $p$-torsion of $H^1(SL_2(\mathbb{Z});M)$ is a divided power algebra on two classes $P_p$, $Q_p$ of degrees $2(p+1)$ and $2p(p-1)$, up to a truncation (Theorem 3.7, p. 8; helper, compared by computer for $p=2,3,5,7$).
Each factor is the cohomology of a space $T_p(2n+1)$ in a fibration $S^{2n-1}\to T_p(2n+1)\to\Omega S^{2n+1}$ of Anick's (Theorem 8.1, p. 38, read), the kind of fibration that bounds the $p$-torsion of spheres. The atlas has it from Gray and Theriault. The free part of the same cohomology comes from modular forms.

That $SL_2(\mathbb{Z})$ says something about homotopy groups is a hope of the authors, not a result. Theorem 8.2 is wrong as printed (2.7).

### 2.7 Errors and misprints

All seen on the page by the main session. Preprints and notes; the printed versions were not compared.

| Where | Printed | Correct | How shown |
|---|---|---|---|
| Callegaro–Cohen–Salvetti, arXiv:1204.5390v1, Theorem 8.2, p. 38 | the $p$-torsion of $H^*(E\times_{SL_2(\mathbb{Z})}(\mathbb{CP}^\infty)^2)$ is the reduced cohomology of $\Sigma(T_p(2p+3)\times T_p(2p^2-2p+1))$ | the tensor product of the two cohomologies, shifted, without the $\mathrm{Tor}$ terms of the product | ours: for $p=5$, $\mathrm{Tor}(H^{12},H^{40})=\mathbb{Z}/5$ gives a class in degree 52, where the left side has no 5-torsion |
| the same, Theorem 3.10 a), p. 10 | $H^2(B_3;M)_{(2)}$ | misses classes in odd polynomial degree | ours, by hand: $H^2(B_3;\mathbb{Z}^2)=\mathbb{Z}/2$, the formula gives 0 |
| Callegaro–Cohen–Salvetti, arXiv:1207.5652v1, Proposition 2.10, p. 7 | $\Gamma(m)$ has rank $i(p_1(p_1^2-1)-1)+1$ | $i\,p_1(p_1^2-1)/12+1$ | $\Gamma(3)$ has rank 3, the formula gives 24 |
| Cohen, lecture notes on configuration spaces (2013), Theorem 23.1(1), p. 63 | the kernel of $B_4(S^2)\to PSL_2(\mathbb{Z})$ is $D_8$ | the quaternion group $Q_8$ | helper, in a quotient of order 48 |
| Cohen–Johnson, arXiv:math/0509533v1, Proposition 1.6(2), p. 3 | "for $n=1,3,7,15,31,63$" and "$2k+1$" | $2n+1$ in both | as printed it would settle $S^{127}$, which the paper calls unknown (helper) |
| Cohen–Wu 2008, Example 3.3(3), p. 174 | $V_r=B_{1,r}+\cdots+B_{r-1,r}$ | the sum stops at $B_{n-q+1,r}$ | the paper's own examples (1) and (2) and the line below |

The helper reports more in the same texts: a wrong generator in Lemma 23.6 of the notes, two slips on p. 13 of math/0409307, and in Cohen–Johnson, Theorem 1.7 (pp. 4–5), a number $z$ whose formula is one too large against the paper's own example. The wrong cohomology of commuting triples in $SU(2)$ in arXiv:math/0603197 was corrected by the authors (*Math. Ann.* 347, 2010).

### 2.8 Open questions (stated; later answers not searched)

- Why does no element of $\pi_*(S^3)$ at 2 have order more than 4, and at odd $p$ more than $p$? Find reasons in the braid groups. Cohen–Wu 2008, § 8 (helper).
- Are the two maps of 2.2 homotopic on the degree zero component of $\Omega^{2n+1}S^{2n+1}$ for every $n$? Cohen–Johnson, abstract, "a natural conjecture" (read).
- Do all finite simply connected complexes with finite rational homotopy have an exponent at every prime? Cohen–Moore–Neisendorfer 1979, pp. 121–122 (helper). It is known as Moore's conjecture, a name that is not in the paper. **Found while building:** two preprints of December 2026 refute it (arXiv:2612.21217, 2612.21622).
- The atlas lists the strong Kervaire invariant problem in stem 126. It is the question whether $[\iota_{127},\iota_{127}]$ is divisible by 2. Selick, *Pacific J. Math.* 108 (1983), Theorem 1.1, p. 432 (helper; the case $p=2$, stem 126).

## 3. Smaller finds, not proposed

- Commuting pairs, triples, … in $SU(2)$ split stably into copies of $S^3$ and stunted projective spaces: Adem–Cohen–Gómez, arXiv:1010.0735v1, Theorem 1.1, p. 2 (read; the case of $SU(2)$: helper). Regular, but far from the subject.
- The canonical bundle over $n$ unordered points on a graph has order 1, 2 or 4, and 4 exactly for the graphs that are not planar: Cohen–Huang, arXiv:2110.12688v1, Theorem 1 (helper).
- Polyhedral products, knots, robotics, representation theory of the symmetric groups: nothing for the atlas in what was read.

## 4. What stays open

- **Not obtained**, and wanted most: *Configurations, braids, and homotopy groups* (2006, the proof behind idea 1); *A course in some aspects of classical homotopy theory* (1987, the proof behind idea 2); *Two results on the 2-local EHP spectral sequence* (1995); *A remark on the homotopy groups of $\Sigma^n\mathbb{RP}^2$* (1995, with Wu); *Two-primary analogues of Selick's theorem* (1984). The first and the third are free at the American Mathematical Society, whose site does not admit automated readers such as Claude, so a person has to fetch them.
- Proofs were not checked. The parts on toric topology and on groups of automorphisms were looked through only for spheres.
