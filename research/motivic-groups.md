# The split groups as motivic spaces: reasons and what is open

The atlases of $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$, $\operatorname{Spin}_n$ and the split $G_2$ to $E_8$ are built (SPEC §13.54, §13.56), and so are the groups with an involution (§13.57) and the page of the real forms (§13.59). The values with their
sources are in `data/atlas.yaml`. This note keeps the reasons that are written nowhere else, and what is open. "Read" means read at the locator given, "from memory" means it must not be entered.

## 1. Which groups, and why

- **Over $\mathbb{Z}$, then pulled back.** Each group is the split (Chevalley) group scheme over $\operatorname{Spec}\mathbb{Z}$, pulled back to the base. The sources do the same: Morel–Sawant, arXiv 2007.14770v3, Remark 3 (read).
- **$E_6$ and $E_7$ are the simply connected groups.** For the others there is only one form. The adjoint $E_6$ and $E_7$ have other $\pi_0$ and $\pi_1$: for a split semisimple $G$ with simply connected cover $G_{sc}$ and kernel $\mu$ the sequence
  $1\to\pi_1(G_{sc})\to\pi_1(G)\to\mu\to1$ is exact (Morel–Sawant, Theorem 1, read), and $\pi_0(G)$ is the Nisnevich quotient of a maximal torus of $G$ by the image of the torus of $G_{sc}$ (Remark 5, read there; the proof is Theorem A.2 of
  Morel's paper on the Friedlander–Milnor conjecture, not read). So the adjoint groups are not connected.
- **$G_2$** is the automorphism group of the split octonions; that this is the Chevalley group over every commutative ring: Asok–Hoyois–Wendt, arXiv 1704.03657v1, Theorem 2.2.1 (read; they quote Conrad). For $F_4$ the automorphisms of the split Albert algebra
  need $\tfrac12$ in the form TauCeti has, so over $\mathbb{Z}$ the Chevalley construction is the definition.
- **$\operatorname{Sp}_{2n}$ is indexed by the size $2n$** of the matrices, and sheaf values are written with the symbols of the sources (Konrad, 2026-12-21).
- **The rows $\operatorname{SL}_2$ and $\operatorname{Sp}_2$ point to $S^{3,2}$** and have no copies of its values (Konrad, 2026-12-24).
- **The motivic fibrations stay out of `sequences`** (Konrad, 2026-12-21).
- **The split quadrics need no atlas:** $Q_{2n-1}\simeq S^{2n-1,n}$ and $Q_{2n}\simeq S^{2n,n}$ (Asok–Doran–Fasel, Theorem 2).

## 2. Why no value is claimed over $\operatorname{Spec}\mathbb{Z}$

The groups, the inclusions and $G_2/\operatorname{SL}_3\cong\operatorname{Spin}_7/\operatorname{Spin}_6$ exist over $\mathbb{Z}$ (Asok–Hoyois–Wendt, Theorem 2.3.5, read). Of the homotopy theory only two results that we read reach $\operatorname{Spec}\mathbb{Z}$, and
neither gives a homotopy sheaf for the Nisnevich topology, which the atlas uses:

- On smooth affine schemes, vector bundles with trivial determinant and symplectic bundles are classified by $B\operatorname{SL}_n$ and $B\operatorname{Sp}_{2n}$ (Asok–Hoyois–Wendt II, arXiv 1507.08020v4, Theorems 4.1.1 and 4.1.2: base ind-smooth over a
  Dedekind ring with perfect residue fields).
- Wendt, *A¹-homotopy of Chevalley groups* (J. K-Theory 2010), Corollary 4.11 and Proposition 5.1: over an excellent Dedekind ring, for types other than $A_1$, $\pi_n(G)(U)=KV_{n+1}(\Phi,U)$ for $U$ smooth affine. This is for the **Zariski** topology; by his Remark 4.12 the Nisnevich case is
  known over fields only.

The same holds for number rings and every other base that is not a field.

## 3. Open: values

- **Extensions.** The first unstable sheaves of $\operatorname{SL}_n$ and $\operatorname{Sp}_{2n}$ and $\pi_2(G_2)$ are extensions with a term ($\mathbf{S}$, $\mathbf{T}$, $\mathbf{T}'$, $\mathbf{S}_4/3$) that is only bounded: a quotient of a known sheaf, and an isomorphism after enough contractions. No source we
  found gives the extension class, except that the one for $\operatorname{SL}_3$ does not split (Asok–Hoyois–Wendt, Remark 3.4.7, read).
- **No source found** (search of 2026-12-23; this does not say that nobody knows them): $\pi_3$ and higher of $\operatorname{SL}_3$ and $G_2$, $\pi_4$ of $\operatorname{SL}_4$, $\pi_2$ and higher of $F_4$, $E_6$, $E_7$, $E_8$.
- **After inverting small primes** $\operatorname{SL}_n$ and $\operatorname{Sp}_{2n}$ become products of motivic spheres: Asok–Fasel–Hopkins, arXiv 1909.05185, Theorem 5.2.1 and Corollary 5.2.4. Seen, not read closely; the hypotheses are to be checked. As a localized base this would fill many cells
  from the unstable atlas.
- **Real points.** The maps exist, but there is no comparison theorem to enter: the maps $\pi_{i,j}(\operatorname{GL}_n)(\mathbb{R})\to\pi_i(\operatorname{O}(n))$ are in general neither injective nor surjective (Asok–Fasel, arXiv 1204.4538v3, §5, read). What is known is $\pi_1$ of $G(\mathbb{R})$ (Morel–Sawant,
  Remark 16, read).
- **The compact form as a motivic space** is left out. Theorem 1 of Morel–Sawant is for split groups. For isotropic groups that are not split it is their Conjecture 10 (read), and the compact form is not even isotropic.
- **Suspected misprint:** arXiv 1204.4538v3, Proposition 3.15, says "Suppose $nm\geq1$" and has no $n$; it should be $m\geq1$. Compare with the published version before it is entered.
- $J$ from the split $\operatorname{SO}(n)$ is from memory only and must not be entered.

## 4. Open: Lean

The spaces are defined: for a functor $G$ from rings to groups, `grpSpace S G` is $U\mapsto G(\Gamma(U,\mathcal{O}_U))$, so the base change is built in and no smoothness has to be proved first (`Interface/MotivicGroups.lean`). No proof of a value is in reach: each needs $\mathbb{A}^1$-fibre sequences, which neither
mathlib nor TauCeti has.

- **$F_4$, $E_6$, $E_7$, $E_8$.** TauCeti has the simply connected Chevalley group scheme over $\mathbb{Z}$ for every Dynkin type (`DynkinType.chevalleyGroupScheme`), its points over any ring as a group of matrices (`DynkinType.chevalleyGroup`), and maps along ring homomorphisms (`IntegralPointsPresentation.map`, `map_id`,
  `map_comp`). One functor with the type as a parameter would give all four. Not compiled: it pulls in about 500 files of TauCeti that the atlas does not build today, which costs build time here and in CI. So it waits until a statement needs it (Konrad, 2026-12-24).
  TauCeti names two things as missing: that these schemes are smooth over $\mathbb{Z}$, and that the automorphisms of the split octonions are its Chevalley group of type $G_2$.
- **Not there:** that $\operatorname{SL}_2$ is $S^{3,2}$ (it needs $\mathbb{A}^2\smallsetminus0$ as this sphere), the maps to the spheres, and $\operatorname{SL}_3\to G_2$ (TauCeti has it over each ring).
- **A trap:** mathlib's `spinGroup` is generated by vectors, which is not the right group over every ring. `MotivicSpin.lean` uses the even units $u$ of the Clifford algebra that preserve the vectors and have $u\bar u=1$.

## 5. To read

1. F. Morel, *On the Friedlander–Milnor conjecture for groups of small rank*, Theorem A.2: $\pi_0$ of the adjoint $E_6$ and $E_7$.
2. B. Conrad, *Non-split reductive groups over* $\mathbb{Z}$, Theorem B.14 and Corollary B.15: $G_2$ over $\mathbb{Z}$ at first hand.
3. The published versions of arXiv 1204.4538 (J. Topology 2014) and 1704.03657 (Algebra & Number Theory 13, 2019), for the numbering.
