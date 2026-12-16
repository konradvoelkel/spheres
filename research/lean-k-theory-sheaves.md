# The K-theory sheaves in Lean: which definition

> **Note, 2026-12-11. `KM` is a definition (Konrad, 2026-12-11, §4.1): Morel's unramified sheaf on the smooth
> schemes with flat morphisms, his Proposition 1.8, with sections $K^M_n(k)$ over the field
> (`lean/AtlasOfSpheres/MilnorKM.lean`). Its extension to all morphisms (his Theorem 1.11) is the placeholder
> `KMSm`; that track (the closed immersions, his axiom (A4), Gabber's lemma) rests. The comparison from the
> sheaf of symbols is built, with the Gersten theorem as a statement (`MilnorComparison.lean`). `KMW` is a
> definition by the same pattern since 2026-12-11 (`MilnorWittSheaf.lean`), with the placeholder `KMWSm`. `GW` and
> `WittSheaf` are `KMW` in degrees 0 and −1 (§4.2; decided, Konrad 2026-12-11), with Morel's Lemma 2.10 proved for
> 2 invertible. Kerz's improved Milnor K-theory is built as its own object with the comparison as a statement
> (`MilnorImproved.lean`, `KMImproved`, `ImprovedIsUnramified`; 2026-12-11). With it the order of 2026-12-11 is
> through. `KM` stays Morel's sheaf:
> the sheaf (M4) of §3.1 is its own object and is not the definition (Konrad, 2026-12-11).** The placeholders
> `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm` (2026-12-14) and `GWSheaf` (2026-12-15) are definitions since.
> Since 2026-12-16 Milnor K-theory is an instance of the general theory: `MilnorSections`,
> `MilnorNisnevich`, `MilnorSheaf` and `MilnorSpecialization` are gone; what they had is in `CodimOnePoints`, `SmFlatSite`, `UnramifiedSheaf` and
> `MorelSpecializationSections`, and `KM k n` is `(milnorTheory n).sheaf k`, the same sheaf.
>
> This note says what the atlas's statements need, what TauCeti has, what the candidate definitions are and what
> was read about each. The one finding that should not get lost: **sheafifying the presentation by symbols is the
> wrong sheaf over $\mathbb{F}_2$** (§3), although it is the definition of the literature over infinite fields.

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
- **Over $\mathbb{F}_2$ it is the wrong sheaf.** The failure is in the literature (Kerz 2010, Remark 11, below);
  the argument here is this note's own, elementary: in a
  local ring $A$ with residue field $\mathbb{F}_2$ no $a$ has both $a$ and $1-a$ a unit (one of them reduces to
  $0$), so there are no Steinberg products and $K^M_*(A)$ is the whole tensor algebra of $A^\times$. For the
  henselization $A$ of $\mathbb{F}_2[t]$ at $0$, a stalk of the sheaf, and $a=1+t$ (of infinite order in
  $A^\times$), the class of $a\otimes a$ is not zero in $K^M_2(A)=A^\times\otimes A^\times$, while
  $\{a,a\}=\{a,-1\}=0$ in $K^M_2$ of the fraction field. So the stalk does not inject into the generic point, as a
  stalk of the unramified sheaf does. In Lean since 2026-12-11 (`MilnorSymbols.lean`), in the form of §4, step 1:
  for every ring with a tangent vector at an $\mathbb{F}_2$-point along which $a$ has non-zero derivative, which
  covers this $A$; that $A$ is a stalk of the sheaf is not in Lean.
- For other small finite fields the same doubt holds. Dahlhausen (arXiv 1509.01087, §2, read on ar5iv, the first
  half verbatim) says of this Milnor K-theory that it "behaves well if $A$ is a field or a local ring with infinite
  residue field [Ke09]" and that "some nice properties do not hold for arbitrary commutative rings". How many
  elements the residue field needs in degree $n$: Kerz 2010, Proposition 10 (5), says a bound $M_n$ exists and
  does not give it.
- Built as `KMSymbols` (§4, step 1); TauCeti had every piece.

**(M2) Sheafified improved Milnor K-theory** (Gabber; Kerz, *Milnor K-theory of local rings with finite residue
fields*, J. Algebraic Geom. 19 (2010), 173–191). For a local ring $A$ let $A(t_1,\dots,t_m)$ be the localization of
$A[t_1,\dots,t_m]$ at the polynomials whose coefficients generate the unit ideal, and
$$\hat K^M_n(A):=\ker\bigl(K^M_n(A(t))\xrightarrow{\ \iota_1-\iota_2\ }K^M_n(A(t_1,t_2))\bigr).$$
$\mathbf{K}^M_n$ := the Nisnevich sheaf of $U\mapsto\hat K^M_n(\Gamma(U,\mathcal{O}))$.

- Read 2026-12-11 in Konrad's copy of the published paper (SHA-256 `7420535906f68f27`): the introduction, §1
  up to Remark 11, the statements of §2; not the proof of Theorem 13. Definition 1 (p. 175) is the naive ring
  $K^{\mathrm{preM}}_*(A)$ and its Zariski sheaf $\mathcal{K}^M_*$, "usually called naive K-theory". The rings
  $A(t_1,\dots,t_n)$ are defined before Lemma 8 (p. 178), and the proof of Theorem 7 (p. 179) defines $\hat G$ for
  a Zariski sheaf $G$ as the Zariski sheafification of
  $\operatorname{Spec}A\mapsto\ker[G(A(t))\to G(A(t_1,t_2))]$; $\hat{\mathcal{K}}^M_*$ is this for
  $G=\mathcal{K}^M_*$. For a local ring with infinite residue field nothing changes (Theorem 7; Theorem A of the
  introduction).
- Proposition 10 (pp. 181–182, for a local ring $A$; "We will only sketch the proofs"): (1)
  $\hat K^M_1(A)=A^\times$; (3) the standard facts hold for it, among them $\hat K^M_2(A)=K_2(A)$; (4)
  $K^M_n(F)=\hat K^M_n(F)$ for a field; (5) there is a number $M_n$ such that
  $K^M_n(A)\to\hat K^M_n(A)$ is an isomorphism when the residue field has more than $M_n$ elements (its value
  is not given); **(8) for $A$ regular and equicharacteristic the Gersten complex
  $0\to\hat K^M_n(A)\to K^M_n(F)\to\bigoplus_{x\in X^{(1)}}K^M_{n-1}(k(x))\to\cdots$ is exact** (proof: Kerz
  2009 for large residue fields, a norm argument otherwise); (11) $\hat K^M_n(A)$ is the motivic cohomology
  $H^n(\operatorname{Spec}A,\mathbb{Z}(n))$ for such $A$. Theorem 13 (p. 185, Theorem B of the introduction):
  $K^M_*(A)\to\hat K^M_*(A)$ is onto for every local ring.
- **The source for the failure of (M1):** the introduction (p. 174) says the naive functor "does not satisfy the
  Gersten conjecture; compare Remark 11", and Remark 11 (p. 184): for $A=\mathbb{F}_2[t]_{(t)}$ the groups
  $K^M_2(A)$ and $K_2(A)=\hat K^M_2(A)$ are not isomorphic, by the appendix to Kahn, *Deux théorèmes de
  comparaison en cohomologie étale*, Duke Math. J. 69 (1993) (not read). Also p. 184: $K^M_2(A)\to K_2(A)$ is
  injective when the residue field has more than 3 elements.
- So (M2) is (M1) over infinite fields, and by Proposition 10 (8) its stalks on a smooth scheme over any field are
  the unramified groups. That is the statement of step 3 of §4.
- A point of the formalization, not of the literature: Kerz applies the kernel to the sheaf $\mathcal{K}^M_*$
  and sheafifies for the Zariski topology; in Lean it would be the Nisnevich sheafification of the kernel on the
  naive presheaf, $U\mapsto\ker[K^M_n(\Gamma(U)(t))\to K^M_n(\Gamma(U)(t_1,t_2))]$. The two have the same stalks
  at local rings ($A(t)$ is local for local $A$, and $A\mapsto A(t)$, Milnor K-theory and kernels commute with
  filtered colimits). Not formalized, and not needed for the definition.
- Built 2026-12-11 as `KMImproved` (`lean/AtlasOfSpheres/MilnorImproved.lean`): the rings
  $A(t_i,i\in\sigma)$ for a commutative ring (the polynomials with unit content form a submonoid, by reduction
  modulo the maximal ideals), functorial in the ring and in the variables; the kernel as a functor to abelian
  groups; its Nisnevich sheaf on all morphisms, with the map from `KMSymbols`. The comparison with `KM` is the
  statement `ImprovedIsUnramified k n` (Proposition 10 (8) with (4)), neither proved nor assumed; the map to
  `KM` is not constructed, since its definition already needs (4).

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

**(M4) Symbols up to pointwise vanishing** (my suggestion, 2026-12-11; found in no source. Konrad, the same
day: not the definition of `KM`, which stays Morel's sheaf; (M4) remains its own object `KMPointwise`).
$\mathbf{K}^M_n$ := the Nisnevich sheaf of $U\mapsto K^M_n(\Gamma(U,\mathcal{O}))/N(U)$, where $N(U)$ is the group
of the classes with image zero in $K^M_n(\kappa(x))$ for every point $x$ of $U$. Equivalently the image of the
sheaf of symbols (M1) in the product of the Milnor K-groups of all residue fields.

- **Functoriality costs nothing.** A morphism sends a point to a point and pulls back along the map of residue
  fields, so $N$ is preserved by every morphism, closed immersions included. Built:
  `lean/AtlasOfSpheres/MilnorPointwise.lean` (`KMPointwise k n`, no `sorry`, standard axioms), with the
  epimorphism from `KMSymbols` and, on integral schemes, the map to the unramified groups of (M3), compatible with
  restriction.
- **Why it should be (M3).** Two steps, neither formalized.
  1. *My argument, not from a source.* For a regular local ring $A$ with fraction field $F$:
     $N(A)=\ker(K^M_n(A)\to K^M_n(F))$. Localizing, it is enough that a class $x$ that is zero in $K^M_n(F)$ is
     zero in $K^M_n$ of the residue field of $A$. Induction on $\dim A$: for $\pi\in\mathfrak{m}\smallsetminus
     \mathfrak{m}^2$, $A/\pi$ is regular local of smaller dimension and $A_{(\pi)}$ is a discrete valuation ring
     with residue field $E=\operatorname{Frac}(A/\pi)$; the specialization $s_\pi\colon K^M_n(F)\to K^M_n(E)$ is
     the reduction on symbols of units of $A_{(\pi)}$, so the image of $x$ in $K^M_n(A/\pi)$ is zero in
     $K^M_n(E)$, and the induction applies to $A/\pi$. No choice has to be shown independent, because a vanishing
     is proved and no map is constructed: this is what replaces Morel's axiom (A4). In Lean so far: the step at
     one discrete valuation (`map_residue_comp_eq_zero`), not the induction.
  2. *From the literature.* For $A$ regular local containing a field, the image of $K^M_n(A)$ in $K^M_n(F)$ is
     the group of unramified classes: Kerz 2010, Theorem 13 ($K^M_*(A)\to\hat K^M_*(A)$ is surjective for every
     local ring) with Proposition 10 (8) (the Gersten complex of $\hat K^M_n$ is exact for regular
     equicharacteristic $A$); both read at the locators, the proof of (8) there is a sketch. That the composite
     $K^M_n(A)\to\hat K^M_n(A)\to K^M_n(F)$ is the natural map uses that $\hat K^M$ is natural and agrees with
     $K^M$ on fields (Proposition 10 (4)).
  So the stalks of (M4) at the local rings of a smooth scheme over any field are the unramified classes; over
  $\mathbb{F}_2$ the class $\{a,a\}$ of §3.1 (M1) is in $N$ (proved: `ofUnit_mul_self_mem_milnorVanishing`).
  That the sections over a smooth scheme are then the unramified classes needs that these form a sheaf, which
  is Morel's Proposition 1.8 once his axioms (A1), (A2) are checked for Milnor K-theory.
- **What it is not.** It is not Morel's definition, so `KM` by (M4) would join (M3) by a theorem, stated with the
  citations of step 2; the proofs of the atlas's sources that argue with residues would need that theorem. It
  says nothing about $\mathbf{K}^{MW}$, $\mathbf{GW}$, $\mathbf{W}$: the same quotient can be written down for
  them, but the two steps were not checked there.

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

### 3.3 Presentations of $GW$ and $K^{MW}$ of rings (Hoyois; added 2026-12-11 on Konrad's question)

M. Hoyois, *Remarks on the motivic sphere without $\mathbb{A}^1$-invariance* (arXiv 2410.16757v1), read on the
arXiv HTML, §§1–6 verbatim, §7 not; the HTML doubles some digits, so the three bounds below ("at least 4", "3",
"7") are to be checked against the PDF. The papers it cites were not read.

- What it is about: the sphere in the category of motivic spectra without $\mathbb{A}^1$-invariance, over any
  derived scheme $S$. Theorem 1.1 (Theorems 3.4, 4.1): the Milnor–Witt relations hold in
  $\pi_0\operatorname{Map}(\mathbf{1},(\Sigma^{-1}\mathbb{P}^1)^{\otimes*})$, the Steinberg relation for $a$,
  $1-a$ both units. It defines no sheaf on smooth schemes and does not mention unramified sheaves.
- Remark 5.8: $K^{MW}_*(S)$ is the ring presented by $\eta$ and $[a]$, $a$ a unit of $\pi_0\mathcal{O}(S)$, with
  these relations: the presentation of (W1), so with (M1)'s defect in positive degrees. $K^{MW}_0(S)$ is
  $\mathbb{Z}[\pi_0\mathcal{O}(S)^\times]/I$ (citing Schlichting 2017).
- Remark 5.9: the map from this degree-0 ring (with $\eta[a^2]=0$ added) to $\pi_0GW(S)$,
  $\langle a\rangle\mapsto(\mathcal{O}_S,(x,y)\mapsto axy)$, is an isomorphism for a field and for a local ring
  whose residue field has at least 3 elements (citing Rogers–Schlichting 2024, Theorem 1.3); and $\pi_0$ of the
  $\mathbb{A}^1$-invariant sphere is $GW(S)$ for a field or a regular semilocal ring over a field of
  characteristic $\neq2$ (citing Bachmann–Hoyois, *Norms*, Theorem 10.12).
- From a search only (abstract and a summary, not read): Hoyois–Land, *Grothendieck–Witt theory of derived
  schemes* (arXiv 2508.08905), represent the Grothendieck–Witt theory of classical symmetric forms by a ring
  spectrum over $\operatorname{Spec}\mathbb{Z}$ in that category, and recall that with $2$ not invertible only
  the symmetric theory is $\mathbb{A}^1$-invariant on regular schemes (Calmès–Harpaz–Nardin), not the quadratic
  or the genuine one.

What this could give the atlas, as a lead and not a decision:

- **(W5) $\mathbf{GW}$ and $\mathbf{W}$ from the rings of sections**: the Nisnevich sheaves of
  $U\mapsto GW(\Gamma(U))$ and $U\mapsto W(\Gamma(U))$, with symmetric bilinear forms (inner product spaces),
  which is also Morel's convention in characteristic 2. It is functorial for free, makes sense over
  $\mathbb{Z}_{(r)}$ and in characteristic 2, and the comparison with the unramified sheaf is again a theorem of
  the literature in characteristic $\neq2$. In Lean it needs the Grothendieck–Witt ring of a commutative ring;
  or, cheaper, the presentation $\mathbb{Z}[R^\times]/I$, which is right for local rings with at least 3
  elements in the residue field, so on $\mathrm{Sm}/k$ for every field $k\neq\mathbb{F}_2$ (the residue fields
  contain $k$).
- The same remark about residue fields applies to (M1): the sheaf of symbols is wrong only over small finite
  base fields. For $n=2$, Kerz 2010 (p. 184) has $K^M_2(A)\to K_2(A)$ injective for more than 3 elements in the
  residue field; in general the bound $M_n$ is not given.
- Nothing here gives a shorter definition of $\mathbf{K}^{MW}_n$, $n\ge1$, or of $\mathbf{K}^M_n$: those stay
  with step 2 of §4.

## 4. The order (Konrad, 2026-12-11)

Konrad's two points: the easier definitions are no steps towards Morel's sheaf, so they are not worth building as
a stopgap for `KM`; but the connection between Morel's sheaf and the easier definition over a perfect field should
be stated as a theorem. Agreed order:

1. **The sheaf of symbols as its own object, and the lemma over $\mathbb{F}_2$.** Built, 2026-12-11:
   `lean/AtlasOfSpheres/MilnorSymbols.lean` (no `sorry`, standard axioms). `KMSymbols k n` is (M1), not `KM`; in
   degree 0 it is the constant sheaf $\mathbb{Z}$ and in degree 1 it is $\mathbb{G}_m$, both proved. Proved on
   rings: no Steinberg pairs in a local ring with residue field $\mathbb{F}_2$; without Steinberg pairs Milnor
   K-theory is the tensor algebra of the units; and for a ring $R$ with a homomorphism to the dual numbers
   $\mathbb{F}_2[\varepsilon]$ and a unit $a$ with non-zero $\varepsilon$-part, $\{a,a\}\neq0$ in $K^M_2(R)$ while
   it is zero in $K^M_2$ of every field of characteristic 2 that $R$ maps to; the instance
   $R=\mathbb{F}_2[t,(1+t)^{-1}]$, $a=1+t$, $\mathbb{F}_2(t)$. Not in Lean: the passage to the stalk of the sheaf.
2. **Morel's unramified sheaves** (§1.1 of his book, Theorem 1.11), formalized once and generically; then `KM` is
   the unramified sheaf of Milnor K-theory, and the comparison map from `KMSymbols` with the theorem that it is an
   isomorphism over an infinite perfect field, as a statement citing Kerz 2009, proof open. `KM` stays an axiom
   until this step carries a sheaf: a Lean definition needs the restriction maps to be well defined, which is the
   content of Theorem 1.11. Read for it, 2026-12-11: Definitions 1.1, 1.6, 1.9 with the axioms (A1)–(A4),
   Proposition 1.8, Theorem 1.11 and the start of Lemma 1.12; not the proofs of Lemmas 1.12–1.16. The layers:

   1. *The sections* (built, 2026-12-11, `lean/AtlasOfSpheres/MilnorUnramified.lean`, no `sorry`, standard
      axioms). The data (D1), (D2) for Milnor K-theory: the classes of $K^M_n(F)$ with residue zero at a
      valuation, and for an integral scheme $X$ the classes of $K^M_n(k(X))$ unramified at every point whose local
      ring is a discrete valuation ring. Proved: everything is unramified in degree 0 and on a one-point scheme;
      in degree 1 the unramified classes are the functions without zeros and poles at these points; symbols of
      global units are unramified, which is the comparison map on sections; unramified classes stay unramified
      along an extension of valuations; their specialization to the residue field is well defined ((D3)). TauCeti had the residue, its independence of the uniformizer, the
      specialization and the ramification formula, so this layer is short. It is built for Milnor K-theory
      directly, not generically: the generic structure is worth its cost only together with the axioms, which
      need the restriction maps.
   2. *Restriction along smooth morphisms* (built in part, 2026-12-11, same file). For a dominant morphism
      $f\colon X\to Y$ of integral schemes that *keeps codimension at most one* (`KeepsCodimLEOne`: a point of $X$
      with a discrete valuation ring goes to a point whose local ring is a field or a discrete valuation ring),
      the pullback of rational functions restricts to the unramified groups (`unramifiedMilnorKMap`): over the
      generic point the residue of a class from $k(Y)$ is zero (TauCeti's
      `milnorResidue_map_of_forall_ord_eq_zero`); over a discrete valuation ring the valuation of $x$ extends that
      of $f(x)$ and the ramification formula applies. The ramification index need not be 1: the formula
      $\partial_w(\operatorname{res}\alpha)=e\cdot\iota(\partial_v\alpha)$ gives zero for every $e$. That is
      special to Milnor K-theory with these residues; Morel's axiom (A1) asks for $e=1$. Proved: functoriality,
      naturality of the map from the symbols, that open immersions keep codimension at most one, and that flat
      morphisms to a scheme with regular local rings do (`keepsCodimLEOne_of_flat`; TauCeti has that flat
      morphisms do not raise the codimension of a point, that smooth schemes over a field have regular local
      rings, and that a regular local ring of dimension one is a discrete valuation ring). So the restriction
      exists along smooth dominant morphisms of integral smooth $k$-schemes (`unramifiedMilnorKMapOfSmooth`).
      Schemes with several components (built, 2026-12-11, `lean/AtlasOfSpheres/MilnorSections.lean`, no `sorry`,
      standard axioms; Morel's (0), the product over the components, without cutting the scheme into them):
      the sections of any scheme are the families of classes in $K^M_n(\kappa(\eta))$ over the points $\eta$
      without proper generization (the generic points of the components), unramified at every point $y$ below
      $\eta$ whose local ring is a discrete valuation ring, for the valuation of $\kappa(\eta)=\operatorname{Frac}
      \mathcal{O}_{X,y}$ (`unramifiedMilnorSections`; TauCeti had that fraction field). The restriction is the
      pullback along the maps of residue fields at the generic points (`unramifiedMilnorSectionsMap`), for a
      morphism that sends generic points of components to such points and a point with a discrete valuation ring
      to one of the two kinds (`KeepsCodimLEOnePoints`); no dominance is asked, and a point with the same image
      as its generization needs no local ring of the image to be a field. Flat morphisms to a scheme with
      regular local rings are such morphisms, so the groups are a presheaf on the smooth $k$-schemes with the
      flat $k$-morphisms (`unramifiedMilnorPresheaf`, on `SmFlat`), which contain the smooth morphisms of
      Morel's Proposition 1.8; the symbols map to it naturally (`milnorSymbolsToUnramified`). On an integral
      scheme the sections are the groups of layer 1 (`unramifiedMilnorSectionsEquiv`).
      The sheaf condition for Nisnevich coverings (built, 2026-12-11, `lean/AtlasOfSpheres/MilnorNisnevich.lean`,
      no `sorry`, standard axioms; the second half of Proposition 1.8, as a statement about coverings): for a
      Nisnevich covering $U_i\to X$ of schemes with regular local rings, a section over $X$ is determined by
      its restrictions (`unramifiedMilnorSections_ext_of_isNisnevichCovering`), and sections over the $U_i$
      that agree on the $U_i\times_X U_j$ come from one over $X$
      (`exists_unramifiedMilnorSections_of_isNisnevichCovering`). The argument (mine in this form; compared
      with Morel's proof below): the class at a generic point is read off at a point over it
      with the same residue field; a fibre product has a point over two given points, with the residue field
      of the second if the first has that of the base (TauCeti), so the glued family restricts to the given
      sections; along an étale morphism the maximal ideal generates the maximal ideal (TauCeti), so points
      over generic points are generic, points over a discrete valuation ring have one with index one, and the
      glued family is unramified by the descent along an extension of index one with the same residue field
      (`mem_milnorUnramified_of_etale`, Morel's (A1), second half).
      The sheaf (built, 2026-12-11, `lean/AtlasOfSpheres/MilnorSheaf.lean`, no `sorry`, standard axioms):
      `smFlatNisnevichTopology`, the topology on `SmFlat` of the coverage of the families whose underlying
      morphisms form a Nisnevich covering (the fibre product of a member with a flat morphism stays in the
      category; the forgetful functor to `Sm/k` with all morphisms is not locally full, so the topology is
      not restricted from there), and `isSheaf_unramifiedMilnorPresheaf`: the presheaf is a sheaf for it,
      `unramifiedMilnorSheaf k n`. This is Morel's Proposition 1.8 for Milnor K-theory, on a category that
      contains his.
      Compared with Morel's proof (Definition 1.6, Remark 1.7, Proposition 1.8 and its proof read 2026-12-11;
      the proof is five sentences):
      - *What is proved.* Morel: an equivalence of categories between the unramified sheaves of sets on the
        smooth schemes with smooth morphisms and the unramified data (D1), (D2), (A1), (A2). Here: for the one
        datum of Milnor K-theory, that the presheaf built from it is a Nisnevich sheaf. There is no structure
        for a datum, no inverse functor and no equivalence. Not stated here: that the sheaf is unramified in
        the sense of Definition 1.1 ((0) and (2) hold by construction; (1), injectivity on dense open
        subschemes, is not a theorem here), continuity (D1), and (A2), which Morel uses for the inverse.
      - *Sections.* Morel: for irreducible $X$ the intersection of the $S(\mathcal{O}_x)$, $x\in X^{(1)}$, in
        $S(F)$, extended by the product over the components. Here: families over all generic points of any
        scheme, as above; the same groups on smooth schemes.
      - *Restriction.* Morel: along smooth morphisms, by (A1), first half (separable extensions, ramification
        index 1). Here: along flat morphisms, by the ramification formula for every index, without
        separability; in Morel's terms that is the first half of (A3)(i), which belongs to Definition 1.9.
      - *The sheaf condition.* Morel: "using Axiom (A1) and the characterization of Nisnevich sheaves from"
        Morel–Voevodsky, without saying which; my reading is the one by elementary distinguished squares.
        Here: for arbitrary Nisnevich covering families, point by point, without distinguished squares and
        without a Noetherian or finite-dimension hypothesis. The local input is the same: the cartesian square
        of (A1), proved for Milnor K-theory as `mem_milnorUnramified_of_etale`.
      - *Not understood in Morel's sketch.* For a smooth dominant $Y\to X$ a point $y\in Y^{(1)}$ can lie over
        the generic point of $X$ (the zero section of $\mathbb{A}^1_X$); its valuation is trivial on the
        function field $E$ of $X$, and the restriction needs $S(E)\subset S(\mathcal{O}_y)$. (A1) speaks only
        of valuations that restrict to a discrete valuation, and the proof names only the points over
        $X^{(1)}$. In Definition 1.9 the inclusion is part of (A3)(ii). I do not see how it follows from
        Definition 1.6. Here it is its own case: the elements of $E$ are units at $y$, so the residue is zero
        (`ord_eq_zero_of_forall_le_one`).
   3. *Restriction along closed immersions* (the hard layer; its first step built, (A4) open): by the
      specializations $s_v$ in codimension one (Lemma 1.12), factoring a closed immersion into such steps
      (Lemma 1.13), with independence of the factorization from axiom (A4) on local schemes of dimension 2,
      which Morel calls the hardest. The specialization of TauCeti depends on the uniformizer in general; on
      unramified classes it does not (proved with layer 1: `milnorSpecialization_eq_of_mem_milnorUnramified`).
      Specialization in codimension one (built, 2026-12-11, `lean/AtlasOfSpheres/MilnorSpecialization.lean`,
      no `sorry`, standard axioms; Definition 1.9 to Lemma 1.13 with proofs read): the datum (D3),
      `milnorUnramifiedSpecialization`; axiom (A3)(i) for every ramification index (TauCeti's formula for
      the specialization along an extension, whose correction is a multiple of the residue) and (A3)(ii) in
      the form "on the classes of a ring of integral elements the specialization is the reduction". At a
      point $y$ of a scheme with a discrete valuation ring: `specializationAt`, with values in
      $K^M_n(\kappa(y))$ (the residue field of the valuation is $\kappa(y)$), and (A3) along a morphism of
      schemes. On sections: the value at a point of codimension at most one (`valueAt`), equal to the
      evaluation on symbols and compatible with the restriction along flat morphisms; and for any morphism
      $i\colon Z\to X$ that sends generic points to such points, the family of pulled back values over the
      generic points of $Z$ (`restrictionToGenericPoints`), compatible with symbols and with flat morphisms
      of $X$ (the square in the proof of Lemma 1.12). For a closed immersion of codimension one this family
      is Morel's $s(i)$, as a family of classes.
      Open, in this order: (a) that this family is unramified, that is a section over $Z$: axiom (A4)(i);
      (b) the independence of the flag, (A4)(ii) and Lemma 1.13 (the lemma itself is elementary from (A4):
      regular sequences, $SL_d=E_d$ over a local ring); (c) the gluing over open subschemes, the graph
      factorization and functoriality (the end of the proof of Lemma 1.12). How Morel gets (A4) for a
      graded datum (Theorem 1.46; (HA), (B4), (B5), Lemmas 1.43 and 1.45 and the first part of the proof
      read): from the exact sequence $0\to M_*(F)\to M_*(F(T))\to\bigoplus_P M_{*-1}(F[T]/P)\to 0$ (his (HA),
      Milnor's theorem for $K^M$), the residues on $\mathbb{A}^1$ over a discrete valuation ring ((B4)),
      the identification of the kernel in dimension 2 ((B5)) and Gabber's presentation lemma to reduce a
      local scheme of dimension 2 to $\mathbb{A}^1$ over a discrete valuation ring. TauCeti has the
      polynomial filtration of $K^M_n(F(T))$ with its graded pieces and the residues at the monic
      irreducible polynomials; I did not find the exact sequence as a statement, nor Gabber's lemma. The
      other route to (A4)(i), that every unramified class on a regular local ring of dimension 2 is a
      sum of symbols of units, is Kerz's Gersten theorem and no easier.
   4. *The sheaf on all morphisms and the comparison* (open, rests): Morel's axioms as a structure with
      Theorem 1.11, `KMSm` as its instance, the map from `KMSymbols`, and the isomorphism over infinite perfect
      fields as a statement.
3. **The improved version (M2) and its comparison** with the unramified sheaf over every perfect field, as a
   statement citing Kerz 2010, Proposition 10 (8) (read 2026-12-11; its proof there is a sketch).

### 4.1 `KM` on flat morphisms, `KMSm` on all (Konrad, 2026-12-11)

Decided after the specialization layer, when it was clear that Morel's sheaf on all morphisms needs his axiom
(A4) inside its definition and that (A4) needs Gabber's presentation lemma:

- `KM k n` is `unramifiedMilnorSheaf k n` for $n\ge 0$ and zero for $n<0$: a sheaf on the smooth $k$-schemes
  with flat morphisms (`FlatAbSheaf k`), for a field $k$. `KM.sectionsEquiv`: its sections over $\operatorname{Spec}
  k$ are TauCeti's $K^M_n(k)$ (proved).
- What the atlas uses, 13 statements, all over fields: 6 need the sections over the field only (the stable
  values of Röndigs, Ormsby and the three table entries); they are stated with `(KM k n).sections` and mention
  no placeholder. 7 are extensions of sheaves on all morphisms, beside `UnstablePi` or `StablePi` (six unstable
  ones and `rso_first_stem`); they are stated with the placeholder `KMSm k n : AbSheaf k`, "the extension of
  `KM` to all morphisms, Morel's Theorem 1.11". They depend on `GWSheaf` or `PiF0KQ` as well. The generator
  renders the atlas's sheaf `KM` as `KMSm` at the sheaf level and as `KM` under `.sections`
  (`scripts/atlas/lean.py`, `SHEAF_SECTIONS_LEAN`).
- No link between `KMSm` and `KM` is stated (it would be a second placeholder: that `KMSm` restricted to the
  flat morphisms is `KM`). Not chosen: stating the 7 extensions on the flat site, which would need quotients
  and exactness for sheaves there and would be weaker than the sources' statements.
- The comparison from the sheaf of symbols (built, `MilnorComparison.lean`): `AbSheaf.restrictFlat k`
  restricts a sheaf on all morphisms to the flat ones, and `kmSymbolsToKM k n` maps the restricted `KMSymbols k n`
  to `KM k n`; it is the only map of sheaves that sends the class of a symbol of global units to its unramified
  class. The Gersten theorem enters as the statement `SymbolsLocallyBijective k n` (a `Prop`, neither proved nor
  assumed): the symbols of global units map locally injectively and locally surjectively to the unramified
  classes, for the Nisnevich topology on the flat morphisms. Proved: the comparison is an isomorphism exactly
  when it holds (`isIso_kmSymbolsToKM_iff`). Over an infinite field the statement is Kerz 2009 (Theorem 1.3 and
  the exactness of the Gersten complex of the introduction; statements read, proofs not; the passage from local
  rings to coverings is not written out, and uses that Milnor K-theory commutes with filtered colimits of
  rings, mine). What the construction needed, mine, not from a source: that a locally bijective map of
  presheaves has the universal property of the sheafification towards sheaves on a site without
  sheafification (`extension`; the flat site is large); that sheafification on the smooth site is locally
  bijective (mathlib's method for the small étale site, through the affine smooth schemes); and that the
  functor from the flat to all morphisms lifts coverings.
- After it (Konrad, 2026-12-11): `KMW`, then `GW` and the Witt sheaf, each by the same pattern, then Kerz's
  improved Milnor K-theory.
- The track to (A4) rests. When it is taken up: Konrad's suggestion is to state Gabber's lemma (Morel's
  Lemma 15) as a hypothesis, a `Prop`, not an axiom, and not to prove it; then `KMSm` would be a definition
  with that hypothesis as an argument. The statement should be compared with Colliot-Thélène–Hoobler–Kahn
  before it is used (not read), and Morel's footnote says the cited proofs need an infinite field.


The comparisons are Lean theorems next to the definitions, not atlas entries: they are about the coefficient
sheaves, not about a homotopy group.

Why not (M1) or (M2) as the definition of `KM`: they share no code with (M3) beyond the symbol map; the proofs of
the atlas's sources argue with the unramified structure; and no (M2)-style definition of $\mathbf{K}^{MW}$ was
found, so residues and specializations are needed for `KMW` in any case, and `KM` is then the easy case of the same
construction.

Still open after this order:

- Decided, not open: `KM` is not defined by (M4) (Konrad, 2026-12-11: stay with Morel). `KMPointwise` stays as
  a third object beside `KMSymbols` and the unramified groups; its comparison with Morel's sheaf (§3.1 (M4),
  steps 1 and 2) can be stated once `KM` is a sheaf.

- `KMW`, `GW`, `WittSheaf` in characteristic 2 and over small finite fields: Gille–Scully–Zhong §6 and Morel
  §§2.1–2.3 to read; possibly one question to an expert.
- Whether `GW` and `WittSheaf` should be the sheaves of §3.3 (W5), from the forms over the rings of sections,
  instead of unramified sheaves: to decide after reading Rogers–Schlichting 2024, Schlichting 2017 and
  Bachmann–Hoyois Theorem 10.12 at the locators.
- The base $\mathbb{Z}_{(r)}$ (`rondigs_z_p_witt_line` and one `GW` statement): Morel works over a field, so these
  need another definition or stay placeholders.
- `GWSheaf k j n` stayed a placeholder until 2026-12-15 (`GrothendieckWittHigher.lean`).

### 4.2 `GW` and `WittSheaf` (2026-12-11; decided)

Decided (Konrad, 2026-12-11): the definitions below stay. They were Claude's reading of "the same pattern", put
to him with the suggestion to keep them and to say so if he wants the sheaf built on the rings of forms as a
second object; his answer was to do as suggested. That second object is not asked for.

Built: `GW k := KMW k 0` and `WittSheaf k := KMW k (-1)` (`lean/AtlasOfSpheres/WittSheaves.lean`), on the flat
morphisms, with the placeholders `GWSm` and `WittSheafSm` for all morphisms and for bases that are not fields.

- Why this reading of "the same pattern". The other reading is the unramified sheaf of the theory
  $F\mapsto GW(F)$ with the rings of forms. TauCeti has these rings only with 2 invertible, and a theory of
  unramified classes (`UnramifiedTheory`) needs a group for every field; one of the atlas's statements is about
  characteristic 2 alone. Morel has $\mathbf{GW}$ and $\mathbf{W}$ as $\mathbf{K}^{MW}_0$ and
  $\mathbf{K}^{MW}_{-1}$ (his Lemma 2.10 on fields), and the atlas's vocabulary already reads
  $\mathbf{K}^{MW}_0$ as $\mathbf{GW}$ and $\mathbf{K}^{MW}_n$, $n<0$, as $\mathbf{W}$ (`data/atlas.yaml`,
  `normalize` of `KMW`, with Morel's introduction as the locator).
- What makes the two readings the same where both exist: Lemma 2.10 is proved for 2 invertible
  (`MilnorWittForms.lean`), $GW(F)\cong K^{MW}_0(F)$ and $W(F)\cong K^{MW}_n(F)$ for $n<0$. The proof is not
  Morel's (his goes through $J^n(F)=I^n(F)\times_{i^n(F)}K^M_n(F)$): injectivity by the two ring homomorphisms
  $K^{MW}_*(F)\to W(F)$ ($\eta\mapsto1$, $[a]\mapsto\langle a\rangle-1$) and $K^{MW}_*(F)\to\mathbb{Z}$
  ($\eta,[a]\mapsto0$), mine, not from a source; existence of the map by Witt's chain theorem.
- What the names contain beyond what is proved (said at once, as agreed): in characteristic 2, Lemma 2.10
  itself (Morel's $GW(F)$ is that of symmetric bilinear forms there; neither library has it); in every
  characteristic, that the classes unramified at $v$ are those with zero second residue
  $W(F)\to W(\kappa(v))$ (not in TauCeti; Morel's Theorem 2.15 defines the residue on $K^{MW}$ only), and that
  the comparison is one of rings (`gwToMW` is additive and multiplicative on the $\langle a\rangle$; the ring
  statement is not written).
- A misprint in the source, found on the way and entered under Dissent on Konrad's word (2026-12-11, erratum
  `morel_2012_lemma_2_9_second_third`): the two sentences after Lemma 2.9 have "second" and "third" exchanged.
  As printed, in characteristic $\neq2$ "the first two relations imply the third one"; they do not over
  $\mathbb{F}_3$, where (i), (ii) alone give $\mathbb{Z}^2$ and the three relations
  $\mathbb{Z}\oplus\mathbb{Z}/2$ (relation (iii) for $u=v=1$ gives $2\langle1\rangle=2\langle-1\rangle$), while
  (i) and (iii) do imply (ii). And in characteristic 2 it is (ii), not (iii), that becomes
  $2(\langle u\rangle-1)=0$. The computations are mine, not from a source.

### 4.3 `KMW` to `KM` (2026-12-14)

Built on Konrad's word of 2026-12-14 ("KMW to KM map"), in three files.

- `MilnorWittGrading.lean`: the degrees multiply, and $K^{MW}_*(R)=\bigoplus_nK^{MW}_n(R)$ for every commutative
  ring. The proof (mine; Morel takes the grading as part of Definition 2.1): the relations are homogeneous, so
  $[a]\mapsto[a]T$, $\eta\mapsto\eta T^{-1}$ is a ring homomorphism to $K^{MW}_*(R)[T,T^{-1}]$, and it is
  $x\mapsto xT^n$ on the subgroup generated by the monomials of degree $n$. With it: the residue of a class of
  degree $n$ has degree $n-1$ (Serre's map is homogeneous when $\xi$ has degree 1).
- `MilnorWittToMilnor.lean`: Morel's Remark 2.2, read in the manuscript (p. 61): "The quotient ring
  $K^{MW}_*(F)/\eta$ is the Milnor K-theory $K^M_*(F)$ of $F$ [...]: indeed if $\eta$ is killed, the symbol
  $[u]$ becomes additive." Formalized as: `toMilnor` is surjective and its kernel is the set of multiples of
  $\eta$ ($\eta$ is central), for every commutative ring; in degree $n\ge0$ the kernel is
  $\eta K^{MW}_{n+1}$. Not in Morel's text in this form, and proved here: `toMilnor` carries $\partial^\pi_v$ to
  the residue of Milnor K-theory (under it $n_\epsilon\mapsto n$ and $\langle u\rangle\mapsto1$, so Serre's
  maps correspond).
- `MilnorWittComparison.lean`: `kmwToKM k n : KMW k n ⟶ KM k n`, by `degreeToMilnor` at the generic points; zero
  for $n<0$. Over $\operatorname{Spec}k$ it is the map of the field.

Open: the exact sequence of sheaves $\mathbf{K}^{MW}_{n+1}\xrightarrow{\eta}\mathbf{K}^{MW}_n\to\mathbf{K}^M_n\to0$.
On the sections over a smooth scheme, the surjectivity asks for unramified lifts of unramified classes and the
kernel for an unramified $y$ with $x=\eta y$; neither follows from the statements about fields, and I have not
looked for where Morel proves it.

### 4.4 Toward `GWSheaf`: Quillen's K-groups (2026-12-14)

`GWSheaf k j n` is $\mathbf{GW}^j_n$, the Nisnevich sheaf of $X\mapsto GW^j_n(X)$, the higher Grothendieck–Witt
groups of vector bundles with forms. The eight statements use $\mathbf{GW}^m_{m+1}$ for every integer $m$, so
all four shifts and the negative degrees are needed. Pullback of vector bundles is defined along every
morphism, so the presheaf lives on all morphisms and no lemma of Gabber's kind is needed; the definition
contains no hard theorem. Of the eight statements one (`abh_first_stem_punctured_high`) has no other
placeholder; six have `KMSm`, one has `FSheaf`.

Decided with Konrad (2026-12-14): the Q-construction and hermitian K-theory are defined, not assumed as axioms.
A data axiom would only move the placeholder one level down, and property axioms could contradict a later
definition.

What TauCeti has: exact structures (`ExactStructure`), Quillen's category `Q(E)` with the functor of an exact
functor and of a natural isomorphism (`CategoryTheory/Exact/QConstruction`), the classifying space of a
category with the homotopy of a natural transformation, the homotopy groups with their maps and the change of
base point, the exact category of finitely generated projective modules with extension of scalars. What it
has not: the K-groups on `Q(E)`, categories with duality, hermitian K-theory.

Built: `QuillenK.lean`, $K_n(E)=\pi_{n+1}(BQ(E),[0])$ with `map`, `map_id`, `map_comp`, `map_congr`, `mapEquiv`.
`KRing.lean`, $K_n(R)$ of a ring with the map of a ring homomorphism, and for commutative rings the functor
`KRing.functor n`; it shows the pattern for schemes, a pseudofunctor made strict by `map_congr`.

Built 2026-12-15 (`VectorBundleExact.lean`, `VectorBundleSheaf.lean`): step 1. The exact category is TauCeti's finite locally
free sheaves, closed under extensions; pullback keeps an extension exact because it splits on stalks;
The category is essentially small (`VectorBundleSheaf.lean`: a bundle is a subobject of a product of pushforwards
of free modules on a trivializing cover), and `vectorBundleKSheaf S n` is the sheaf of `K_{n+1}`. So step 1 is
done.

Open, in order (steps 2 to 5 are replaced since 2026-12-15 by `lean-milestone-3-work-packages.md`):

1. the K-groups of a scheme: the exact category of vector bundles on $X$, pullback as an exact functor, and
   with `map_congr` the presheaf $X\mapsto K_n(X)$;
2. exact categories with duality, the hermitian Q-construction, $GW^0_n$ and $GW^2_n$ for $n\ge0$;
3. the shifts 1 and 3: complexes of vector bundles with shifted duality;
4. the negative degrees;
5. the sheafification, and `GWSheaf` as a definition once 2 to 4 cover every $(j,n)$.

From memory, not read for this note: for $n<0$ the group $GW^j_n$ is a shifted Witt group, and the sheaf of
$W^3$ vanishes, so the statement `abh_first_stem_punctured_high` would say that the homotopy sheaf is zero.

## 5. What was read, in one place

| Source | Where | What |
|---|---|---|
| Kerz 2009, Invent. Math. 175 | Konrad's library (SHA-256 `951052ff0cca5f97`) | pp. 1–4 (Theorems 1.1–1.3, Definition 2.1), the passage around Theorems 7.5, 7.6 |
| Morel 2012, *$\mathbb{A}^1$-algebraic topology over a field* | Konrad's library (SHA-256 `e9b7ffedf4237f64`, the preprint form) | introduction; Definition 1.1 and the remarks after it; Definition 1.6, Remark 1.7, Proposition 1.8 with its proof; Definition 1.9 to Lemma 1.13 with proofs; in §1.3 the axioms (HA), (B4), (B5), Lemmas 1.43 and 1.45, Theorem 1.46 and the first part of its proof of (A4); start of §2.2 with Theorem 2.15; Lemma 2.36 |
| Dahlhausen, arXiv 1509.01087 | ar5iv HTML | introduction, §2 (Definition 2.2, Proposition 2.3, Theorem 2.4), verbatim; the rest not |
| Gille–Scully–Zhong, arXiv 1501.07631v2 | arXiv HTML | introduction to §5.2, Definition 5.1, Theorem 5.4 and the paragraph after it, verbatim; §6 not |
| Kerz 2010, J. Algebraic Geom. 19 | Konrad's library (SHA-256 `7420535906f68f27`, the published version) | pp. 173–185: introduction, §1 with Theorem 7, Propositions 9 and 10 and their proofs, Remark 11; in §2 the statements of Conjecture 12, Theorem 13, Propositions 14 and 16; the proof of Theorem 13 not |
| Hoyois, arXiv 2410.16757v1 | arXiv HTML | §§1–6 verbatim (Theorems 1.1, 3.4, 4.1, Remarks 5.7–5.9), §7 not; digits in the HTML unreliable |
| TauCeti | `lean/.lake/packages/TauCeti` | the headers of `RingTheory/MilnorK/{Basic,Grading,Residue,TotalResidue,Ramification}.lean`, `FieldTheory/MilnorK/FiniteField.lean`, `LinearAlgebra/QuadraticForm/Witt/Ring.lean` |
