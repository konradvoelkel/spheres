# The K-theory sheaves in Lean: which definition (open)

> **Note, 2026-12-11. Nothing here is decided, and nothing is built.** The placeholders `KM`, `KMW`, `GW`,
> `WittSheaf` and `GWSheaf` of `lean/AtlasOfSpheres/Core.lean` are still axioms. This note says what the atlas's
> statements need from them, what TauCeti has, what the candidate definitions are and what was read about each. The
> choice at the end is Konrad's. The one finding that should not get lost: **sheafifying the presentation by symbols
> is the wrong sheaf over $\mathbb{F}_2$** (§3), although it is the definition of the literature over infinite fields.

## 1. What the statements need

After the set level of $\pi_{a,b}$ became a definition (2026-12-11), 53 of the 2155 generated statements still
mention a placeholder; 31 of them one of these five sheaves (some two of them, so the rows below add up to 37).

| Placeholder | Statements | Bases in the statements |
|---|---|---|
| `KM k n` ($\mathbf{K}^M_n$, $n\in\mathbb{Z}$) | 13 | 11 over infinite fields (characteristic 0, finite extensions of $\mathbb{Q}_p$, or `[Infinite k]`); 2 over every perfect field of characteristic $\neq2,3$ (`aww_first_stem_s_j_3`, `afw_pi_4_0_of_s_6_3`, both with $\mathbf{K}^M_5/24$) |
| `KMW k n` ($\mathbf{K}^{MW}_n$) | 6 | every perfect field (`morel_line`, `morel_stable_zero_line`, `morel_stable_zero_line_sheaf`, `a2_minus_0_line`, `pi_2_1_of_s_2_1_sheaf`), and characteristic 2 alone (`rondigs_char2_zero_line`) |
| `WittSheaf k` ($\mathbf{W}$) | 6 | perfect fields, some of characteristic $\neq2$, characteristic 0, and $\mathbb{Z}_{(r)}$ (`rondigs_z_p_witt_line`) |
| `GW k` ($\mathbf{GW}$) | 4 | every perfect field, $\mathbb{R}$, and $\mathbb{Z}_{(r)}$ |
| `GWSheaf k j n` ($\mathbf{GW}^j_n$) | 8 | characteristic 0 and perfect fields of characteristic $\neq2$ |

Two kinds of statement: isomorphisms and extensions of sheaves (`AbSheaf.Iso`, `AbSheaf.IsExtension`), which need
the right sheaf, and bijections on the sections over $\operatorname{Spec}k$ (`.sections`), which need only the
right group over the base. So a definition must be right as a sheaf on $\mathrm{Sm}/k$ for every perfect field $k$,
finite ones and characteristic 2 included, and must make sense over $\mathbb{Z}_{(r)}$ for $\mathbf{W}$ and
$\mathbf{GW}$.

## 2. What TauCeti and mathlib have

Read in the atlas's TauCeti checkout (`lean/.lake/packages/TauCeti`), headers and declaration lists only.

- `TauCeti.MilnorK R` (`RingTheory/MilnorK/Basic.lean`): the Milnor K-ring of **any commutative ring**, the tensor
  algebra of $R^\times$ modulo the Steinberg products $\ell(a)\otimes\ell(b)$, $a+b=1$. Graded pieces
  `MilnorK.degree R n`, functorial in the ring (`MilnorK.map`, `MilnorK.degreeMap`, `Grading.lean`),
  $K^M_0=\mathbb{Z}$, $K^M_1=R^\times$. Its header says: for a field this is Milnor's ring; for a general ring "the
  naive Milnor K-theory".
- Residues and specializations of Milnor K-theory at a discrete valuation (`Residue.lean`: Serre's map,
  `Valuation.milnorResidue`, `Valuation.milnorSpecialization`), the total residue of a family of valuations of
  finite character (`TotalResidue.lean`), the ramification formula (`Ramification.lean`), vanishing over finite
  fields (`FieldTheory/MilnorK/FiniteField.lean`).
- `TauCeti.WittGrothendieckRing K`, `TauCeti.WittRing K` (`LinearAlgebra/QuadraticForm/Witt/Ring.lean`): **fields
  in which 2 is invertible** only; quadratic forms, not inner product spaces over a ring.
- Nothing on Milnor–Witt K-theory, on the Witt group of a ring or scheme, or on hermitian K-theory. mathlib: none
  of these.

## 3. The candidate definitions, and what was read

### 3.1 Milnor K-theory

**(M1) Sheafified symbols.** $\mathbf{K}^M_n$ := the Nisnevich sheaf of $U\mapsto K^M_n(\Gamma(U,\mathcal{O}))$,
with TauCeti's `MilnorK.degree`.

- This is the definition of the literature over infinite fields: Kerz, *The Gersten conjecture for Milnor
  K-theory*, Invent. Math. 175 (2009), Definition 2.1 (p. 3): "the associated Zariski sheaf of the presheaf
  $U\mapsto K^M_*(\Gamma(U))$". Theorem 1.3 (p. 3): for a regular connected semi-local ring $A$ containing a field,
  with quotient field $F$ and **all residue fields infinite**, $K^M_n(A)\to K^M_n(F)$ is universally injective. The
  introduction (p. 2) states the exactness of the Gersten complex for a regular excellent scheme over an infinite
  field, which makes this sheaf the unramified one there. Read in the library copy (SHA-256 `951052ff0cca5f97`),
  pp. 1–4 and the passage around Theorems 7.5 and 7.6; the proofs not.
- **Over $\mathbb{F}_2$ it is the wrong sheaf.** The argument is this note's, elementary, not from a source: in a
  local ring $A$ with residue field $\mathbb{F}_2$ no $a$ has both $a$ and $1-a$ a unit (one of them reduces to
  $0$), so there are no Steinberg products and $K^M_*(A)$ is the whole tensor algebra of $A^\times$. For the
  henselization $A$ of $\mathbb{F}_2[t]$ at $0$, a stalk of the sheaf, and $a=1+t$ (of infinite order in
  $A^\times$), the class of $a\otimes a$ is not zero in $K^M_2(A)=A^\times\otimes A^\times$, while
  $\{a,a\}=\{a,-1\}=0$ in $K^M_2$ of the fraction field. So the stalk does not inject into the generic point, as a
  stalk of the unramified sheaf does. Not checked in Lean.
- For other small finite fields the same doubt holds. Dahlhausen (arXiv 1509.01087, §2, read on ar5iv, the first
  half verbatim) says of this Milnor K-theory that it "behaves well if $A$ is a field or a local ring with infinite
  residue field [Ke09]" and that "some nice properties do not hold for arbitrary commutative rings". How many
  elements the residue field needs in degree $n$ was not read (Kerz 2010 gives a bound, by Dahlhausen's citations).
- Effort: about one session; TauCeti has every piece.

**(M2) Sheafified improved Milnor K-theory** (Gabber; Kerz, *Milnor K-theory of local rings with finite residue
fields*, J. Algebraic Geom. 19 (2010), 173–191). For a local ring $A$ let $A(t_1,\dots,t_m)$ be the localization of
$A[t_1,\dots,t_m]$ at the polynomials whose coefficients generate the unit ideal, and
$$\hat K^M_n(A):=\ker\bigl(K^M_n(A(t))\xrightarrow{\ \iota_1-\iota_2\ }K^M_n(A(t_1,t_2))\bigr).$$
$\mathbf{K}^M_n$ := the Nisnevich sheaf of $U\mapsto\hat K^M_n(\Gamma(U,\mathcal{O}))$.

- **Kerz 2010 itself was not read**: the AMS copy refuses automated access and the K-theory preprint archive did
  not answer. What follows is Dahlhausen's account of it (arXiv 1509.01087, Definition 2.2, Proposition 2.3,
  Theorem 2.4, with his citations): $K^M_n(A)\to\hat K^M_n(A)$ is onto, and an isomorphism when the residue field is
  infinite (Theorem 2.4, citing Kerz, Theorems A and B); $\hat K^M_1(A)=A^\times$; $\hat K^M_2(A)\cong K_2(A)$;
  $\hat K^M_*(F)=K^M_*(F)$ for a field (Proposition 2.3 (v), citing Kerz, Proposition 10 (4)); and for a discrete
  valuation ring the Gersten sequence is exact on the left "in the equicharacteristic case" (citing Kerz,
  Proposition 10 (8)).
- So, by this account, (M2) is (M1) over infinite fields and repairs it over finite ones. Before it is built, Kerz
  2010 should be read at the locator for the Gersten statement over regular local rings containing a field: the
  paper to fetch.
- A point of the formalization, not of the literature: the definition is made for local rings; on the presheaf
  $U\mapsto\hat K^M_n(\Gamma(U))$ the stalks are $\hat K^M_n$ of the local rings because $A\mapsto A(t)$, Milnor
  K-theory and kernels commute with filtered colimits. Not formalized, and not needed for the definition.
- Effort: two to three sessions. New: the rings $A(t)$ and $A(t_1,t_2)$ for a commutative ring (that the polynomials
  with unit content form a submonoid, by reduction modulo the maximal ideals), their functoriality, the kernel as a
  functor to abelian groups. It contains (M1)'s presheaf, so nothing of (M1) would be thrown away.

**(M3) The unramified sheaf by residues** (Morel, *$\mathbb{A}^1$-algebraic topology over a field*, §2.2, on the
unramified $\mathcal{F}_k$-data of §1.1, Theorem 1.11): sections over an irreducible $X$ are the classes of
$K^M_n(k(X))$ with zero residue at every point of codimension 1. Read in the library copy (SHA-256
`e9b7ffedf4237f64`): the introduction, the start of §1.1 and of §2.2, the passage around Lemma 2.36.

- It is the definition the atlas's sources use, over a perfect field. TauCeti has the residues and the
  specializations.
- The cost is the functoriality: restriction along a morphism that is not dominant goes through specialization
  maps, and that these give a sheaf on $\mathrm{Sm}/k$ is Morel's Theorem 1.11 with its axioms (A1)–(A4), the last
  about local schemes of dimension 2 (Theorem 2.30 for $\mathbf{K}^{MW}$). So the definition has a proof
  obligation of many sessions, and it does not cover the base $\mathbb{Z}_{(r)}$.

### 3.2 Milnor–Witt K-theory, $\mathbf{GW}$ and $\mathbf{W}$

- **(W1) Sheafified presentation.** Gille–Scully–Zhong, *Milnor–Witt K-groups of local rings* (arXiv 1501.07631v2,
  read on the arXiv HTML up to §5; §6 only in a summary) define $K^{MW}_*(R)$ of a local ring by Morel's generators
  $\{a\}$, $\hat\eta$ and relations (Definition 5.1; the Steinberg relation for $a$, $1-a$ both units). Their
  conventions: $2$ invertible (Convention 1.1), residue field of at least 5 elements unless $R$ is a field
  (Convention 3.1). Theorem 5.4: $K^{MW}_n(R)$ is the pull-back of $I^n(R)\to I^n/I^{n+1}\leftarrow K^M_n(R)$, for
  $n\le1$ under those conventions and for all $n$ when $R$ is a field or contains an infinite field; then
  $K^{MW}_0(R)\cong GW(R)$ and $K^{MW}_n(R)\cong W(R)$ for $n<0$. The introduction states that for a regular local
  ring containing an infinite field of characteristic $\neq2$ it is the kernel of the residues on $K^{MW}_n$ of the
  fraction field, so the unramified group. Sheafified, this has (M1)'s defect over small fields for the same
  reason, and the source excludes characteristic 2: one of the atlas's six statements is about characteristic 2
  alone, and the five over every perfect field include it.
- **(W2) The improved construction applied to $K^{MW}$**: the kernel of $K^{MW}_n(A(t))\to K^{MW}_n(A(t_1,t_2))$.
  No source was found for it (one search); as a definition it would be this atlas's own.
- **(W3) The pull-back of sheaves** $\mathbf{I}^n\times_{\mathbf{I}^n/\mathbf{I}^{n+1}}\mathbf{K}^M_n$, with
  $\mathbf{K}^M$ from (M2) and $\mathbf{W}$, $\mathbf{I}^n$ from the Witt groups of inner product spaces over the
  rings of sections. Morel's introduction: $\mathbf{W}$ is "the associated sheaf to the presheaf of Witt groups
  $X\mapsto W(X)$" in characteristic $\neq2$, and in characteristic 2 he uses inner product spaces. Needs the Witt
  ring of a commutative ring (finitely generated projective modules with a unimodular symmetric bilinear form),
  which neither library has.
- **(W4) The unramified sheaves by residues** (Morel §2.2, Theorem 2.15 for the residues of $K^{MW}$): as (M3),
  with more to build, since TauCeti has no $K^{MW}$.
- $\mathbf{GW}$ and $\mathbf{W}$ can either be defined from forms over rings (as in (W3)), or as
  $\mathbf{K}^{MW}_0$ and $\mathbf{K}^{MW}_{-1}$. The second makes "$\mathbf{K}^{MW}_0=\mathbf{GW}$" true by
  definition and moves Morel's theorem into the name.
- `GWSheaf k j n` (the higher Grothendieck–Witt sheaves) needs hermitian K-theory and stays a placeholder under
  every option.

## 4. Suggestion

1. **`KM`: (M2)**, built in two steps (the presheaf of symbols, then the kernel), and `KM` stays an axiom until
   the second step is there. Before the second step, Kerz 2010 read at the locator. This would put 13 statements
   on a real definition.
2. **`KMW`, `GW`, `WittSheaf`: not yet.** Every short definition found is either wrong over small fields or
   outside what a source states, and characteristic 2 is uncovered. What to read first: Gille–Scully–Zhong §6,
   Morel §§2.1–2.3 for characteristic 2 and finite fields, and whether (W2) or a pull-back over a general base is in
   the literature. This is also a question an expert answers in one line.
3. The alternative that takes (M1) now and accepts a sheaf known to be wrong over $\mathbb{F}_2$ is not suggested:
   two of the 13 `KM` statements and all of the `KMW` statements quantify over finite fields.

## 5. What was read, in one place

| Source | Where | What |
|---|---|---|
| Kerz 2009, Invent. Math. 175 | Konrad's library (SHA-256 `951052ff0cca5f97`) | pp. 1–4 (Theorems 1.1–1.3, Definition 2.1), the passage around Theorems 7.5, 7.6 |
| Morel 2012, *$\mathbb{A}^1$-algebraic topology over a field* | Konrad's library (SHA-256 `e9b7ffedf4237f64`, the preprint form) | introduction; Definition 1.1 and the remarks after it; start of §2.2 with Theorem 2.15; Lemma 2.36 |
| Dahlhausen, arXiv 1509.01087 | ar5iv HTML | introduction, §2 (Definition 2.2, Proposition 2.3, Theorem 2.4), verbatim; the rest not |
| Gille–Scully–Zhong, arXiv 1501.07631v2 | arXiv HTML | introduction to §5.2, Definition 5.1, Theorem 5.4 and the paragraph after it, verbatim; §6 not |
| Kerz 2010, J. Algebraic Geom. 19 | not read | refused by the publisher's site; only through Dahlhausen's citations |
| TauCeti | `lean/.lake/packages/TauCeti` | the headers of `RingTheory/MilnorK/{Basic,Grading,Residue,TotalResidue,Ramification}.lean`, `FieldTheory/MilnorK/FiniteField.lean`, `LinearAlgebra/QuadraticForm/Witt/Ring.lean` |
