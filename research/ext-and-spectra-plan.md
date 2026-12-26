# Ext, spectra and elements: what is decided and what is open

The atlas records groups. Beside them it has three things that explain the groups: tables of **Ext** (the $E_2$ pages), named **elements** with their relations, and an atlas of a few other
**spectra** ($ko$, $ku$, $tmf$, the $K(1)$-local sphere; $kgl$ and $kq$ are planned). The rules are in `SPEC.md` §13.38 (the steps of a computation), §13.39 (elements) and §13.40 (spectra). This note keeps the reasons and the open work.
The numbers W, P, K and D are cited elsewhere. "Read" means read at the locator given; "from memory" has to be looked up before it enters the data; "ours" is an argument without a source.

## 1. Four layers

Ext → differentials, hence $E_\infty$ → extensions → homotopy groups. The first can be proved in Lean by a finite computation, the others rest on the literature or on arguments.

**An Ext table in Lean proves no stable stem.** For that the Adams spectral sequence of the sphere would have to be in Lean. Spectral sequences are in mathlib, convergence theorems for spectral objects in TauCeti. The Adams tower
of the sphere, the homology of $H\mathbb{F}_2$ as the dual Steenrod algebra and the identification of the $E_2$ page with Ext were found in neither. The pages say so.

The three parts meet in the elements: an element of a stem is detected by a class of Ext, it maps to an element of $\pi_*(ko)$ or $\pi_*(tmf)$ under the unit map, and the Ext of the sphere restricts to the Ext
of these spectra, which is their own $E_2$ page (over $A(1)$ for $ko$, over $A(2)$ for $tmf$).

## 2. The Ext pages and the maps between them

| Page | What ties it to the others | Read at |
|---|---|---|
| classical | bounds the 2-primary stems | |
| over ℂ | τ = 1 gives the classical page; the classes with $s+f=2w$ are a second copy of it | Isaksen, arXiv 1407.8418v2, Prop. 3.0.2; convergence: Dugger–Isaksen, arXiv 0901.1632, Cor. 7.15; the copy: Isaksen–Wang–Xu, arXiv 2001.04511v3, Thm 2.13 |
| over ℝ | from ℂ by the ρ-Bockstein spectral sequence; with ρ inverted the classical page, $(s,f)\mapsto(2s+f,f,s+f)$ | Belmont–Isaksen, arXiv 2001.03606v1, §1.1; Dugger–Isaksen, arXiv 1502.01007v1, Thm 4.1 |
| $C_2$ | $\operatorname{Ext}_{C_2}=\operatorname{Ext}_{\mathbb R}\oplus\operatorname{Ext}_{NC}$: only the part of the negative cone is new | Guillou–Isaksen, arXiv 2404.14627v1, §4; Guillou–Hill–Isaksen–Ravenel, arXiv 1708.09568v2, Prop. 2.2 |
| over $BP_*BP$ | is $\pi_{*,*}(S/\tau)$ over ℂ after completion, so it stands in a long exact sequence with the stems over ℂ: $\pi_{s,w+1}(S)\xrightarrow{\tau}\pi_{s,w}(S)\to\operatorname{Ext}^{2w-s,2w}\to\pi_{s-1,w+1}(S)$ (the indices are ours) | Gheorghe–Wang–Xu, arXiv 1809.09290v3, Thm 1.18 |

No page of their own, because a rule between atlases says it all or an input is missing:

- fields with all $\ell^n$-th roots of unity: after completion at $\ell$ and η the stems are the synthetic ones tensored with $K^{MW}(k)$ (Bachmann–Burklund–Xu, arXiv 2503.12060v1, Thm 1.1, read);
- $\mathbb{Z}[1/2]$: the 2-completed value of a cellular spectrum is glued from ℝ, ℂ and $\mathbb{F}_3$ (Bachmann–Østvær, arXiv 2102.01618v2, Thm 1.2, read). The atlas has no such base;
- a general field $k$: Bachmann–Kong–Wang–Xu (arXiv 2012.02687v3, Thm 1.1, read) need $MGL_{*,*}(k)$ as input;
- finite fields: Wilson–Østvær (arXiv 1601.06398v2) have Ext over $\mathbb{F}_q$; possible later.

## 3. Why the ℂ-motivic resolution is the classical one with weights (ours, tested)

`scripts/tables/ext_motivic.py` rests on this argument.

The dual Steenrod algebra over ℂ is the subring $\mathbb{F}_2[\tau][\zeta_i,\tau^{-1}\zeta_i^2]$ of $\mathbb{F}_2[\tau,\tau^{-1}][\zeta_1,\zeta_2,\dots]$ (Dugger–Isaksen, arXiv 0901.1632, §2, read). With τ = 1 it is the classical dual algebra.
Give $\zeta_i^{2b+e}$, $e\in\{0,1\}$, the weight $b(2^i-1)+e(2^{i-1}-1)$. Then the classical monomials, each with the power of τ that its weight fixes, are a basis over $\mathbb{F}_2[\tau]$. So a map of graded free modules is a classical map that respects the
weights, and the power of τ at each place is the difference of two weights. That $\mathbb{F}_2[\tau]$ is not a field is no obstacle: a certificate for a resolution over ℂ is a classical certificate with one more condition,
that **no exponent of τ is negative**, in the differentials and in the contraction.

Tested: such a contraction exists for $t\leq60$; at τ = 1 the table is the classical one computed without weights (`tests/`). In Lean the statement for $t\leq30$ is proved from such a certificate (`research/verified-programs.md`).

**Over ℝ this fails**: τ is not central there ($\eta_R(\tau)=\tau+\rho\tau_0$, from memory). So `scripts/tables/ext_motivic_r.py` computes a resolution over $\mathbb{F}_2[\tau,\rho]$ directly, with the motivic Adem relations.

## 4. Decisions in force

Konrad, 2026-12-21, all as proposed:

| | Decision |
|---|---|
| D3 | The atlas computes the Ext tables itself and compares them with published ones, instead of copying. Printed are lists of generators, not all classes |
| D4 | The Ext pages are a section of their own, "How the groups are computed", and are not counted as atlases |
| D5 | ℝ before $BP_*BP$: over ℝ more than 1,000 cells of the window were empty, over ℂ seven. The condition was that the data over ℝ is found outside charts. Since 2026-12-25 Ext over ℝ is computed here (SPEC §13.58) |
| D6 | Differentials and extensions first to stem 22 |
| D8, K7 | The rule of 2026-12-08 stays, for the spectra too: tables are transcribed, charts are not read. For $tmf$ take the tables of Bruner–Rognes |
| K1 | Elements are rows of element tables; products, brackets and hidden extensions are items with status, verification and locator |
| K2 | The spectra are atlases under a heading "Spectra", not counted among the atlases of spheres |
| K3 | Covers of $KQ$: see W8. Open by its own terms until the sources are read |
| K4 | The $K(1)$-local sphere is one row per prime of `classical_spectra`, not a page of its own |
| K8 | Order: elements and Ext first, then W5 to W8, then W9 and W10 |

## 5. Open: Ext, differentials, extensions

- **P6, over ℂ.** Differentials and hidden extensions to stem 30 are on `/ext/motivic-c/`, and give the values the atlas has (SPEC §13.38). Open: the stems from 31 on, with the same two sources; the hidden extensions as items with
  relations between elements over ℂ; a few are in. Classically this is done at 2 by another way: `scripts/tables/low_stems.py` derives the
  groups to stem 29 (SPEC §13.52).
- **P7, over ℝ.** Ext, the printed tables of differentials and hidden extensions, and the groups they give in part are in (SPEC §13.58). Open: whether Tables 5, 7 and 8 of Belmont–Isaksen are complete, and the
  groups in coweights 9 and 11 where two stay possible.
- **P8, over $BP_*BP$ at 2.** The Adams spectral sequence of the cofibre of τ is on `/ext/mod-tau/`. Not built: the exact sequence of §2 as a check of the atlas's stems over ℂ (SPEC §13.33).
- **P9, over $C_2$.** Ext with the negative cone is on `/ext/c2/` (SPEC §13.58). The Adams spectral sequence and the groups in coweights −1 to 7, stems to 25, are there too ([`ext-c2-groups.md`](ext-c2-groups.md)). Open: the groups in (18,15), (19,16), (21,16), (22,15) and (23,16); hidden extensions from coweight 8 on.
- **Restriction** from $A$ to $A(1)$ and $A(2)$ as a check on the names on both sides. The tables of both are there.
- **Unstable, later.** The Λ-algebra gives an unstable $E_2$ page for each $S^n$, with an algebraic EHP sequence and the classical page as the limit (from memory). It would fit the sequences of SPEC §13.33.

A trap in the published data: the classical $E_2$ file of Isaksen–Wang–Xu lists four classes twice, with names ending in "again", in the places $(28,8)$, $(28,9)$, $(32,7)$, $(32,8)$. This is a drawing aid, not an erratum.

## 6. Open: elements

In: the stable stems 0 to 60, the stems 0 to 30 over ℂ with their complex realization (SPEC §13.39), and the unstable groups at 2 and at odd primes as SPEC §13.52 and §13.53 say.

- **W9.** Elements over ℂ from stem 31 on, from Isaksen's *Stable stems* and Isaksen–Wang–Xu; an element that realizes to 0 and that τ does not kill has the field `tau_torsion`, and from stem 40 on there are classes killed by $\tau^2$ and not by τ.
- **W10.** The stems 61 to 90 with their hidden extensions, after Isaksen–Wang–Xu.
- **Relations of Oguchi.** Oguchi 1964 (`Oguchi1964`), §2 and Table I, proves relations among Toda's 2-primary generators of $\pi_{n+k}(S^n)$, $10\leq k\leq19$, that are not in Toda's book. They were transcribed once from the page images. Before any
  enters, the decorations of the Greek letters in (2.17) and (2.20) have to be read again.
- A page of elements and one of relations for each atlas, both also in `/data/`.

## 7. Open: spectra

What holds for the atlas that is built, `classical_spectra` with ko, ku, tmf and the $K(1)$-local sphere at 2, 3, 5 and 7, is in `SPEC.md` §13.40. What was read, with locators, is in `research/spectra-reading.md`.

- **W6, what is left.** Undecided: whether the page of a stem names its $v_1$-periodic part, the target of the unit map to the $K(1)$-local sphere.
- **W7.** `motivic_kgl` and `motivic_kq` over fields. Their values are symbols of the base ($K$-groups, Grothendieck–Witt and Witt groups), concrete over ℂ, ℝ and finite fields. What the sources read so far give (`research/spectra-reading.md` §4 and §5):
  - *kgl, with a source*: $\pi_{s,w}=K_{s-2w}(k)$ for $w\geq0$ and $0$ for $s<w$; over $\mathbb{F}_q$ the groups of Quillen; over ℂ and ℝ only completed or with finite coefficients.
  - *kgl, missing*: weights $w<0$ with $s\geq w$, that is, half of the grid.
  - *kq, with a source*: $0$ for $s<w$, the 0-line, the 1-line up to one extension; over ℂ, completed at 2, the whole ring (Belmont–Isaksen–Kong); over $\mathbb{F}_q$ with $q\equiv1\bmod4$ the even weights (Morris).
  - *kq, missing*: a source for $\pi_{s,w}=GW^{[-w]}_{s-2w}$ in weights $w\geq0$, which would give the symbols; ℝ, where only charts were found; $q\equiv3\bmod4$, where Kylling's computation is about the effective cover and leaves the convergence open.
  - *To decide*: whether to build with these gaps shown as open cells, and whether ℂ and ℝ show completed groups under the integral symbol of a general field.
- **W8.** The covers. Those of $KGL$ are shifts of $kgl$, $f_qKGL\simeq\Sigma^{2q,q}kgl$ (from Bachmann, arXiv 1610.01346v3, Lemma 8), so a rule of `motivic_kgl`, and it waits for that atlas. The very effective covers of $KQ$ come in three kinds up to periodicity, $\tilde f_{n+4}\simeq\Sigma^{8,4}\tilde f_n$ and $\tilde f_3=\tilde f_4$: $kq$,
  $\tilde f_1KQ$ and $\Sigma^{4,2}ksp$ (Bachmann, arXiv 1610.01346v3, Thm 16; Morris, arXiv 2506.16672v3, §3.2; both read). Proposal K3: rows for $kq$ and $ksp$, $\tilde f_1KQ$ open with a reason (no computation of it was found), and the rule.
- **Later:** $kR$, $ko_{C_2}$ and their like beside the $C_2$-equivariant stems.
