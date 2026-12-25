# The motivic groups: SLₙ, Sp₂ₙ and the split exceptional groups

> 2026-12-23, a draft. **Decided** (Konrad, 2026-12-21): $\operatorname{Sp}_{2n}$ is indexed by the size $2n$ of the matrices; sheaf values are written
> symbolically ($\mathbf{K}^Q_{i+1}$, $\mathbf{K}^{MW}_n$, …); $\operatorname{SL}_n$ and $\operatorname{Sp}_{2n}$ come first, $\operatorname{SO}(n)$ and the split quadrics later; every entry says what
> it assumes of the field; the motivic fibrations stay out of `sequences`. **Asked for** (Konrad, 2026-12-23): $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$ and the
> exceptional groups in split form, defined over $\mathbb{Z}$. **Decided** (Konrad, 2026-12-24): all three atlases of §4. **Built** the same day (SPEC §13.54): the
> atlases, the first batch (§5), the maps of §3 that have a theorem, and the statements in Lean (§6). The other three points of §8 follow the recommendations there. **Open:** §6, "the route" and "not yet". The split quadrics need no
> atlas: $Q_{2n-1}\simeq S^{2n-1,n}$ and $Q_{2n}\simeq S^{2n,n}$ (Asok–Doran–Fasel, Theorem 2, cited in the data), so they are spheres of the unstable atlas.

"Read" below means: the statement was read at the place named, in the version named. "From memory" means it was not, and it must not be entered.

## 1. The groups

"Def/$\mathbb{Z}$" is read as: the split (Chevalley) group scheme over $\operatorname{Spec}\mathbb{Z}$, pulled back to the base of the entry. The sources use the same
reading: Morel–Sawant reduce every field to its prime field through the group over $\mathbb{Z}$ (arXiv 2007.14770v3, Remark 3, read).

| Group | Over $\mathbb{Z}$ | Simply connected? | Centre |
|---|---|---|---|
| $\operatorname{SL}_n$ | matrices of determinant 1 | yes | $\mu_n$ |
| $\operatorname{Sp}_{2n}$ | matrices of size $2n$ that preserve the standard alternating form | yes | $\mu_2$ |
| $G_2$ | automorphisms of the split octonions (Zorn's matrices) | yes, and adjoint | trivial |
| $F_4$, $E_8$ | the Chevalley group of the type | yes, and adjoint | trivial |
| $E_6$, $E_7$ | the **simply connected** Chevalley group | yes; the adjoint group is another one | $\mu_3$, $\mu_2$ |

- $\operatorname{SL}_n$ and $\operatorname{Sp}_{2n}$ are smooth and semisimple over every ring: proved in TauCeti. That $\operatorname{Aut}(\mathbb{O})$ is the Chevalley group $G_2$
  over every commutative ring, 2 invertible or not: Asok–Hoyois–Wendt, arXiv 1704.03657v1, Theorem 2.2.1, read there; they quote Conrad.
  The centres and "simply connected = adjoint" for $G_2$, $F_4$, $E_8$ are textbook facts, **from memory**.
- **Which form matters for $E_6$ and $E_7$.** Let $G$ be split semisimple with simply connected cover $G_{sc}\to G$ and kernel $\mu$. Then
  $1\to\pi_1(G_{sc})\to\pi_1(G)\to\mu\to1$ is exact (2007.14770v3, Theorem 1, read), and $\pi_0(G)$ is the Nisnevich quotient of a maximal torus of $G$ by
  the image of the torus of $G_{sc}$ (Remark 5, read there; proved in Morel's paper on the Friedlander–Milnor conjecture, Theorem A.2, not read). So the adjoint
  $E_6$ and $E_7$ are not connected. **Proposal:** the simply connected form everywhere, and the adjoint form in the text of the page. The compact
  $E_6$ and $E_7$ of the atlas are the simply connected ones too (SPEC §13.37).
- $F_4$ as the automorphisms of the split Albert algebra needs $\tfrac12$ in the form TauCeti has it, so over $\mathbb{Z}$ the Chevalley construction is the definition.

**What holds over $\mathbb{Z}$, and what only over a field.** The groups, the inclusions, and the isomorphism of schemes $G_2/\operatorname{SL}_3\cong\operatorname{Spin}_7/\operatorname{Spin}_6$
exist over $\mathbb{Z}$ (1704.03657v1, Theorem 2.3.5, read); that this quotient is the quadric $Q_6$ is stated there over a field. Of the homotopy theory only two results we read cover $\operatorname{Spec}\mathbb{Z}$:

- vector bundles with trivial determinant and symplectic bundles on smooth affine schemes are classified by $B\operatorname{SL}_n$, $B\operatorname{Sp}_{2n}$
  (Asok–Hoyois–Wendt II, arXiv 1507.08020v4, Theorems 4.1.1 and 4.1.2: base ind-smooth over a Dedekind ring with perfect residue fields);
- Wendt, *A¹-homotopy of Chevalley groups* (J. K-Theory 2010), Corollary 4.11 and Proposition 5.1: over an excellent Dedekind ring, for types other than $A_1$,
  $\pi_n(G)(U)$ is Karoubi–Villamayor K-theory $KV_{n+1}(\Phi,U)$ for $U$ smooth affine, and $\pi_0$ is trivial over local rings. This is for the **Zariski** topology; his Remark 4.12 says
  that the Nisnevich case is known over fields only. The atlas uses Nisnevich.

So **no homotopy sheaf below is claimed over $\operatorname{Spec}\mathbb{Z}$**. A page can say that the group lives there and the values do not (yet). The same holds
for number rings and every base that is not a field.

## 2. The values

All sheaves are Nisnevich sheaves on smooth schemes over a field $k$; $\pi_i$ is $\pi_i^{\mathbb{A}^1}$. The atlas's index is $\pi_{a,b}(G)=(\pi_{a-b}(G))_{-b}$, the $b$-fold
contraction; Asok–Fasel write $\pi_{i,j}$ for our $\pi_{i+j,j}$. $\mathbf{K}^Q_n$ is Quillen, $\mathbf{K}^M_n$ Milnor, $\mathbf{K}^{MW}_n$ Milnor–Witt, $\mathbf{K}^{Sp}_n$ symplectic K-theory, $\mathbf{K}^{ind}_3$ the
cokernel of $\mathbf{K}^M_3\to\mathbf{K}^Q_3$, $\mathbf{I}^n$ the powers of the fundamental ideal.

Sources: **[AFs]** Asok–Fasel, *Algebraic vector bundles on spheres*, arXiv 1204.4538v3 (standing assumption: $k$ perfect, char ≠ 2); **[AFt]** Asok–Fasel, the paper on
threefolds, arXiv 1204.0770v5; **[MS]** Morel–Sawant, arXiv 2007.14770v3; **[AHW]** Asok–Hoyois–Wendt on octonions, arXiv 1704.03657v1; **[Mo]** Morel's book, the
author's manuscript.

| # | Statement | Range | Assumes | Where | Read |
|---|---|---|---|---|---|
| 1 | $\pi_0(\operatorname{SL}_n)=*$ | $n\ge1$ | as [AFs] | [AFs] Lemma 3.1 | yes |
| 2 | $\pi_1(\operatorname{SL}_2)\cong\mathbf{K}^{MW}_2$ | | any field | [MS] Thm 1; [Mo] Thm 6.20 (Springer 7.20) | yes |
| 3 | $\pi_1(\operatorname{SL}_n)\cong\mathbf{K}^M_2$ | $n\ge3$ | any field | [MS] Thm 1; [Mo] Theorem 27 | yes |
| 4 | $\pi_i(\operatorname{SL}_n)\cong\mathbf{K}^Q_{i+1}$ | $1\le i\le n-2$ | perfect, char ≠ 2 (standing) | [AFs] Thm 3.2 | yes |
| 5 | $\pi_i(\operatorname{SL}_n)\to\pi_i(\operatorname{SL}_{n+1})$ onto for $i\le n-1$, iso for $i\le n-2$ | $n\ge1$ | a field | [AFt] Cor. 2.4; [AFs] Thm 3.2 | yes |
| 6 | $0\to\mathbf{T}_{2m+1}\to\pi_{2m-1}(\operatorname{SL}_{2m})\to\mathbf{K}^Q_{2m}\to0$ | $m\ge1$ | perfect, char ≠ 2 | [AFs] Thm 3.14 | yes |
| 7 | $0\to\mathbf{S}_{2m+2}\to\pi_{2m}(\operatorname{SL}_{2m+1})\to\mathbf{K}^Q_{2m+1}\to0$ | $m\ge1$ | perfect, char ≠ 2 | [AFs] Thm 3.14 | yes |
| 8 | the $j$-fold contractions of 6 and 7 | $j\ge0$ | perfect, char ≠ 2 | [AFs] Prop. 3.15 | yes |
| 9 | $\pi_0(\operatorname{Sp}_{2n})=*$, $\pi_i(\operatorname{Sp}_{2n})\cong\mathbf{K}^{Sp}_{i+1}$ | $1\le i\le2n-1$ | char ≠ 2 | [AFt] Thm 2.6 | yes |
| 10 | $\pi_1(\operatorname{Sp}_{2n})\cong\mathbf{K}^{MW}_2$ | $n\ge1$ | any field | [MS] Thm 1 | yes |
| 11 | $\pi_i(\operatorname{Sp}_{2n})\to\pi_i(\operatorname{Sp}_{2n+2})$ onto for $i\le2n$, iso for $i\le2n-1$ | $n\ge1$ | a field | [AFt] Cor. 2.4 | yes |
| 12 | $0\to\mathbf{T}'_{2n+2}\to\pi_{2n}(\operatorname{Sp}_{2n})\to\mathbf{K}^{Sp}_{2n+1}\to0$ | $n\ge1$ | perfect, char ≠ 2 (as in its Theorem 3) | [AFt] Thm 3.3 | yes |
| 13 | $\pi_1(G)\cong\mathbf{K}^M_2$ for $G=G_2,F_4,E_6,E_7,E_8$ (simply connected) | | any field | [MS] Thm 1 | yes |
| 14 | $0\to\mathbf{S}_4/3\to\pi_2(G_2)\to\mathbf{K}^{ind}_3\to0$ | | infinite, char ≠ 2 | [AHW] Thm 3.4.6 | yes |

The groups on the left in 6, 7, 12 and 14:

- $\mathbf{S}_n$ is the cokernel of a map $\mathbf{K}^Q_n\to\mathbf{K}^M_n$, a quotient of $\mathbf{K}^M_n/(n-1)!$; the quotient map is an isomorphism after enough contractions ([AFs] Cor. 3.11).
- $\mathbf{T}_{2m+1}$ is the fibre product of $\mathbf{I}^{2m+1}$ and $\mathbf{S}_{2m+1}$ over $\mathbf{K}^M_{2m+1}/2$. For $m=1$ it is $\mathbf{I}^3$, and 6 is the sequence $\mathbf{I}^3\to\mathbf{K}^{MW}_2\to\mathbf{K}^M_2$.
- $\mathbf{T}'_{2n+2}$ is an extension of $\mathbf{S}'_{2n+2}$, a quotient of $\mathbf{K}^M_{2n+2}/2(2n+1)!$, by a quotient of $\mathbf{I}^{2n+3}$. For $n$ odd the map onto
  $\mathbf{S}'_{2n+2}$ is an isomorphism after at least $2n+1$ contractions, so there $2(2n+1)!$ is right (Lemma 7.2, read); for $n$ even the contracted group is
  $\mathbf{K}^M/(2n+1)!$ (Lemma 7.1, read).
- $\mathbf{S}_4/3$: $\mathbf{K}^M_4/3\to\mathbf{S}_4/3$ is an isomorphism after two contractions.

So 6, 7, 12 and 14 are extensions with a term that is only bounded, not a full value. No source we found gives the extension class, except that 7 for $\operatorname{SL}_3$ does not
split ([AHW] Remark 3.4.7).

The small cases together ($\pi_0$ is trivial throughout):

| | $\pi_1$ | $\pi_2$ | $\pi_3$ | $\pi_4$ |
|---|---|---|---|---|
| $\operatorname{SL}_2=\operatorname{Sp}_2$ | $\mathbf{K}^{MW}_2$ | $\mathbf{T}'_4$ by $\mathbf{K}^{Sp}_3$ | the page of $S^{3,2}$ | the page of $S^{3,2}$ |
| $\operatorname{SL}_3$ | $\mathbf{K}^M_2$ | $\mathbf{S}_4$ by $\mathbf{K}^Q_3$ | open | open |
| $\operatorname{SL}_4$ | $\mathbf{K}^M_2$ | $\mathbf{K}^Q_3$ | $\mathbf{T}_5$ by $\mathbf{K}^Q_4$ | open |
| $\operatorname{SL}_5$ | $\mathbf{K}^M_2$ | $\mathbf{K}^Q_3$ | $\mathbf{K}^Q_4$ | $\mathbf{S}_6$ by $\mathbf{K}^Q_5$ |
| $\operatorname{Sp}_4$ | $\mathbf{K}^{MW}_2$ | $\mathbf{K}^{Sp}_3$ | $\mathbf{K}^{Sp}_4$ | $\mathbf{T}'_6$ by $\mathbf{K}^{Sp}_5$ |
| $G_2$ | $\mathbf{K}^M_2$ | $\mathbf{S}_4/3$ by $\mathbf{K}^{ind}_3$ | open | open |
| $F_4$, $E_6$, $E_7$, $E_8$ | $\mathbf{K}^M_2$ | open | open | open |

"A by B" is an extension with subsheaf A and quotient B. "Open" means: no source found, by a search of the literature cache and the web on 2026-12-23. It is not a claim that nobody knows it.

**The row $\operatorname{SL}_2$.** First column onto $\mathbb{A}^2\setminus0$ has fibre $\mathbb{A}^1$, so $\operatorname{SL}_2\simeq S^{3,2}$, and $\operatorname{Sp}_2=\operatorname{SL}_2$ (proved in Lean, §6). What the atlas has at $S^{3,2}$ agrees:
$\pi_1=\mathbf{K}^{MW}_2$, and $\pi_2$ is row 12 with $n=1$. That page knows more (Du 2026 on $\pi_2$), so the rows $\operatorname{SL}_2$ and $\operatorname{Sp}_2$ should point to it instead of repeating it.

**Other coincidences** ([AHW] §3.4): $\operatorname{Spin}_3=\operatorname{SL}_2$, $\operatorname{Spin}_4=\operatorname{SL}_2\times\operatorname{SL}_2$, $\operatorname{Spin}_5=\operatorname{Sp}_4$, $\operatorname{Spin}_6=\operatorname{SL}_4$. They belong to the later atlas of $\operatorname{SO}(n)$; there $\pi_2(\operatorname{Spin}_7)\cong\mathbf{K}^{ind}_3$ for $k$ infinite (Prop. 3.4.2, read).

**After inverting small primes** more is known: $\operatorname{SL}_n$ and $\operatorname{Sp}_{2n}$ become products of motivic spheres (Asok–Fasel–Hopkins, arXiv 1909.05185, Theorem 5.2.1 and Corollary 5.2.4). Seen,
not read closely: hypotheses to be checked. It would fill many cells from the unstable atlas, as a localized row.

## 3. Maps

| Map | What is known | Read |
|---|---|---|
| $\operatorname{SL}_n\to\operatorname{SL}_n/\operatorname{SL}_{n-1}\simeq\mathbb{A}^n\setminus0=S^{2n-1,n}$ | fibre sequence: [AFt] Thm 2.1, Prop. 2.2; [Mo] Prop. 7.12 (Springer 8.12), every $n\ge1$ | yes |
| $\operatorname{Sp}_{2n}\to\operatorname{Sp}_{2n}/\operatorname{Sp}_{2n-2}\simeq\mathbb{A}^{2n}\setminus0=S^{4n-1,2n}$ | fibre sequence: [AFt] Thm 2.1, Prop. 2.2 | yes |
| $G_2\to G_2/\operatorname{SL}_3\simeq Q_6=S^{6,3}$ | [AHW] Prop. 3.1.1, $k$ infinite | yes |
| $\operatorname{SL}_3\to G_2\to\operatorname{Spin}_7$ | [AHW] Thm 2.2.6, 2.3.5 | yes |
| stabilization | rows 5 and 11 above | yes |
| $\operatorname{SL}_n(\mathbb{C})$ to the compact $\operatorname{SU}(n)$ | [AFs] Thm 5.5, $n\ge3$: $\pi_{2n-1,n}\to\pi_{2n-1}(\operatorname{U}(n))=\mathbb{Z}$ and $\pi_{2n,n+1}\to\pi_{2n}(\operatorname{U}(n))=\mathbb{Z}/n!$ are isomorphisms | yes |
| $\operatorname{Sp}_{2n}(\mathbb{C})$ to the compact $\operatorname{Sp}(n)$ | [AFt] Thm 7.5: $\pi_{4n+2,2n+2}\to\pi_{4n+2}(\operatorname{Sp}(n))$ is an isomorphism, the target $\mathbb{Z}/(2n+1)!$ for $n$ even, $\mathbb{Z}/2(2n+1)!$ for $n$ odd | yes |
| $G_2(\mathbb{C})$ to the compact $G_2$ | [AHW] Thm 3.4.9: $\mathbb{Z}=\pi_3$ and $\mathbb{Z}/3=\pi_6$ are hit isomorphically | yes |
| $E_6,E_7,E_8,F_4$, complex points | $G(\mathbb{C})$ is homotopy equivalent to its maximal compact subgroup; $\pi_3=\mathbb{Z}$ ([MS] Cor. 5.19) | yes |
| real points | the **split** real form, not the compact one | see below |

(Indices are the atlas's, $(a,b)$ with $a=i+b$.) The four complex statements are independent checks of §2 against rows the atlas already has. For example
$\pi_2(\operatorname{SL}_3)$ contracted four times over $\mathbb{C}$ is $\mathbf{K}^M_0/3!=\mathbb{Z}/6=\pi_6(\operatorname{SU}(3))$, and for $G_2$ it is $\mathbb{Z}/3$.

**Real points.** The maps exist, but there is no comparison theorem to enter: Asok–Fasel say that the single maps $\pi_{i,j}(\operatorname{GL}_n)(\mathbb{R})\to\pi_i(\operatorname{O}(n))$ are in general neither
injective nor surjective ([AFs] §5, read). The one statement at hand is $\pi_1$: $G(\mathbb{R})$ is connected with $\pi_1=\mathbb{Z}/2$, or $\mathbb{Z}$ for symplectic type ([MS] Remark 16, read). The target
for the exceptional groups would be a **new** set of rows: the split real $G_2$ has the maximal compact subgroup $\operatorname{SO}(4)$ (from memory), nothing the page of the compact $G_2$ shows. For $\operatorname{SL}_n$ the
target is $\operatorname{SO}(n)$, which the atlas has; for $\operatorname{Sp}_{2n}$ it is $\operatorname{U}(n)$ (from memory), so $\operatorname{SU}(n)$ in degrees at least 2.

J from the split $\operatorname{SO}(n)$ stays out: from memory only.

## 4. The proposal: three atlases

| | `motivic_sl` | `motivic_sp` | `motivic_exceptional` |
|---|---|---|---|
| Rows | $n=2,3,\dots$ and the stable row $\operatorname{SL}$ | $2n=2,4,\dots$ (the size) and the stable row $\operatorname{Sp}$ | $G_2,F_4,E_6,E_7,E_8$ |
| Columns | $(a,b)$ as in the unstable motivic atlas, shown as $\pi_i$ with weight $b$ | the same | the same |
| Bases | the fields of `motivic_unstable` | the same | the same |
| Pattern | `classical_su` for the rows, `motivic_unstable` for the columns | | `exceptional` for the rows |
| Stable row | $\mathbf{K}^Q_{i+1}$ | $\mathbf{K}^{Sp}_{i+1}$ | none |

**New atlases, not new rows of an old one.** The target of a motivic row is a sphere $(p,q)$; a group has a size and no weight. The page of $S^{3,2}$ stays as it is and gets an isomorphism from the rows $\operatorname{SL}_2$ and $\operatorname{Sp}_2$.
The three share all code; the exceptional one is small (6 statements), but it costs almost nothing beside the other two, and it is where the atlas can show what is *not* known.

What has to change:

1. **Schema:** the three kinds, their targets (`n`; the size; the rank as in `exceptional`). The assumptions on the field (`perfect`, `infinite`, `char_ne_2`) have words already.
2. **`scripts/atlas/`:** `kinds.py` (rows, covering, grid), `model.py`, `checks_*.py`, `lean_terms.py`, `lean.py`, `lean_maps.py`, `progress.py`; then `scripts/build_browser_data.py`, `frontier.py`, `status_numbers.py`.
3. **Site:** `web/build.mjs`, `web/lib/signs.mjs`, the browser tests, a backdrop.
4. **Values:** the symbols $\mathbf{K}^Q_n$, $\mathbf{K}^{Sp}_n$, $\mathbf{K}^{ind}_3$ as sheaf values, and an extension whose subsheaf is only named ($\mathbf{S}_n$, $\mathbf{T}_n$, $\mathbf{T}'_n$). The pages of $S^{3,2}$ already do this for $\mathbf{T}'_4$.
5. **SPEC:** a new section at the end of §13, and rows in the tables of kinds and maps.
6. **Maps:** evaluation, stabilization, the isomorphism with $S^{3,2}$, complex realization (three theorems, §3). The exact sequences stay out of `sequences` (decided).

## 5. The first batch

Twelve entries for $\operatorname{SL}_n$ and $\operatorname{Sp}_{2n}$ (rows 1–12 of §2; rows 5 and 11 as rules, 8 as a family) and two for the exceptional groups (13 as a family over the five rows, 14). All were read at the place named, so they
can be entered as `citation_checked`, each with its line in `docs/VERIFICATION.md` in the same commit. New in the bibliography: arXiv 1204.4538, 1704.03657, 2007.14770, 1507.08020 and
Wendt 2010. In it already: Morel 2012 and arXiv 1204.0770.

Corrections to enter with it: 1204.4538v3, Proposition 3.15 says "Suppose $nm\geq1$" and has no $n$ (a misprint for $m\geq1$; compare with the published version first).

To settle while entering: rows 4 and 5 lean on the paper's standing assumption (perfect, char ≠ 2); [AFt] Cor. 2.4 needs only a field. Each entry gets the assumption of the source it cites, not the weakest one we believe.

## 6. Lean

`lean/AtlasOfSpheres/Theory/Motivic/MotivicGroups.lean` (no `sorry`, the three standard axioms), and `Interface/MotivicGroups.lean` with the spaces the statements name (`MotSL`, `MotSp`, `MotSpin`, `MotG2`):

- **One construction for every affine group:** `grpSpace S G` (`AsokFaselSheaves.lean`, there before this work) is the pointed motivic space $U\mapsto G(\Gamma(U,\mathcal{O}_U))$ on the smooth $S$-schemes, for a functor $G$ from rings to groups. For an
  affine group scheme over $\mathbb{Z}$ this is the space of its pullback to $S$, so the base change is built in and no smoothness has to be proved first.
- **`slFunctor`, `spFunctor`** (there too), **`g2Functor`** (automorphisms of the split octonions, with extension of scalars along any ring homomorphism).
- **`spinFunctor`** (`MotivicSpin.lean`, 2026-12-25): $\operatorname{Spin}_n$ of the split form, the even units $u$ of the Clifford algebra that preserve the vectors and have $u\bar u=1$. Mathlib's `spinGroup` is generated by vectors, which
  is not the right group over every ring.
- **`spTwoIso`, `spTwoSpaceIso`:** $\operatorname{Sp}_2=\operatorname{SL}_2$, over every ring and as motivic spaces over every base.

With this, *statements* about $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$ and $G_2$ can be written where the value has a Lean form: $\mathbf{K}^{MW}_n$ and $\mathbf{K}^M_n$ have one (rows 2, 3, 10, 13 for $G_2$, and the maps 5 and 11).
$\mathbf{K}^Q_n$ has one too (`KQSheaf`, 2026-12-25), and $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$ with their involution are $C_2$-spaces (`EquivariantGroups.lean`). The terms $\mathbf{S}$, $\mathbf{T}$ of $\operatorname{SL}_n$ have none here. No proof of a value is in reach: each rests on $\mathbb{A}^1$-fibre sequences, which neither library has.

**$F_4$, $E_6$, $E_7$, $E_8$: the route.** TauCeti (at our pin) has the simply connected Chevalley group scheme over $\mathbb{Z}$ for every Dynkin type (`DynkinType.chevalleyGroupScheme`) and its points over any ring as a group of
matrices (`DynkinType.chevalleyGroup`), with maps along ring homomorphisms that respect identity and composition (`IntegralPointsPresentation.map`, `map_id`, `map_comp`). So one more functor, with the type as a
parameter, gives all five at once. This was not compiled: it pulls in about 500 files of TauCeti that the atlas does not build today, which costs build time here and in CI. TauCeti states itself what is missing: that these schemes are smooth
over $\mathbb{Z}$, and that $\operatorname{Aut}(\mathbb{O})$ is its Chevalley group of type $G_2$.

**Not yet:** that $\operatorname{SL}_2$ is $S^{3,2}$ (needs $\mathbb{A}^2\setminus0$ as this sphere), the maps to the spheres, the map $\operatorname{SL}_3\to G_2$ (TauCeti has it over each ring).

## 7. Papers

Nothing is missing for the first batch. For later, in this order:

1. F. Morel, *On the Friedlander–Milnor conjecture for groups of small rank*: Theorem A.2, for $\pi_0$ of the adjoint $E_6$, $E_7$.
2. B. Conrad, *Non-split reductive groups over* $\mathbb{Z}$: Theorem B.14, Corollary B.15, for $G_2$ over $\mathbb{Z}$ at first hand.
3. The published versions of arXiv 1204.4538 (J. Topology 2014) and 1704.03657 (Algebra & Number Theory 13, 2019), to compare the numbering.

## 8. What Konrad decided

Point 1: yes, all three (2026-12-24). Points 2 to 4 were built as recommended here.

1. **Build the three atlases of §4?** Everything else waits for this. Recommended: yes, all three in one step, since they share their code.
2. $E_6$ and $E_7$ simply connected, as proposed in §1?
3. The rows $\operatorname{SL}_2$ and $\operatorname{Sp}_2$ as pointers to $S^{3,2}$, or with their own copies of the values? Recommended: pointers.
4. Lean for $F_4$ to $E_8$ now, at the price of the longer build, or when a statement needs it? Recommended: later.

## 9. Forms of the groups, and the empty places on the C₂ floor (2026-12-24)

Konrad asked for the compact form beside the split one, or the real forms of the exceptional and the orthogonal groups, and why no group is on the $C_2$ floor of the picture (SPEC §13.55). It is one question. **From memory where no source is named; each statement needs one before it enters the data.**

**Why the places were empty.** Only because nobody had built the atlas; the four are built since 2026-12-24 (SPEC §13.57). The complex points of a group over $\mathbb{R}$ with complex conjugation are a $C_2$-space; forgetting the action gives the compact group, the fixed points are the real points.

**A real form is an involution.** For every real form of one complex group the $C_2$-space is, up to equivalence, the same compact group $U$, with the Cartan involution of the form; its fixed points are the maximal compact subgroup $K$ of $G(\mathbb{R})$. The compact form has the trivial involution. So the forms differ on the $C_2$ floor and agree on the classical one.

| Split group | $U$ | $K$, the fixed points |
|---|---|---|
| $\operatorname{SL}_n$ | $\operatorname{SU}(n)$ | $\operatorname{SO}(n)$ |
| $\operatorname{Sp}_{2n}$ | $\operatorname{Sp}(n)$ | $\operatorname{U}(n)$ |
| $G_2$ | $G_2$ | $\operatorname{SO}(4)$ |
| $F_4$ | $F_4$ | $(\operatorname{Sp}(3)\times\operatorname{SU}(2))/\pm1$ |
| $E_6$ | $E_6$ | $\operatorname{Sp}(4)/\pm1$ |
| $E_7$ | $E_7$ | $\operatorname{SU}(8)/\pm1$ |
| $E_8$ | $E_8$ | $\operatorname{Spin}(16)/(\mathbb{Z}/2)$, not $\operatorname{SO}(16)$ |

In all rows but $\operatorname{Sp}_{2n}$, $\pi_1(K)=\mathbb{Z}/2$ ($n\ge3$ for $\operatorname{SL}_n$), as [MS] Remark 16 says.

**What each step would give.**

1. **The groups with their involution, a $C_2$ atlas.** $\operatorname{SU}(n)$, $\operatorname{Sp}(n)$ and $G_2$ with the split involution fill the three places. In weight $0$ the values are $\pi_a(K)$, which the atlas mostly has; the other weights need the fibre sequences over representation spheres. Built 2026-12-24 for $\operatorname{SU}(n)$, $\operatorname{Spin}(n)$, $\operatorname{Sp}(n)$ and $G_2$ to $E_8$. In positive weight the stable range of $\operatorname{SU}(n)$ is known, by K-theory with Reality.
2. **The real forms as a table, not an atlas.** The exceptional types have 17 real forms (12 of them not compact). In degrees at least $2$ the homotopy of $G(\mathbb{R})$ is that of $K$, and $K$ is a quotient by a finite group of products of $\operatorname{SU}$, $\operatorname{Spin}$, $\operatorname{Sp}$, exceptional groups and circles. The same holds for $\operatorname{SO}(p,q)$, with $K$ up to components $\operatorname{SO}(p)\times\operatorname{SO}(q)$. No new homotopy, only a page that reads it off. Built 2026-12-25 as `/real-forms/` (SPEC §13.58).
3. **The split $\operatorname{Spin}_n$ as a fourth motivic atlas** (built 2026-12-24, SPEC §13.56), above $\operatorname{SO}(n)$. §2 has the coincidences up to $\operatorname{Spin}_6$ and $\pi_2(\operatorname{Spin}_7)$.
4. **The compact form as a motivic space.** Left out for now. [MS] Theorem 1 is for split groups; for non-split isotropic ones the same is a conjecture ([MS] Conjecture 10, read), and the compact form is not even isotropic.

Recommended order: 3, then 1, then 2. Konrad, 2026-12-24: 3, then 1; 2026-12-25: 2. Only 4 is left.
