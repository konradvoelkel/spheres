# Pages for the steps of a computation: Ext, differentials, extensions

> **Plan, 2026-12-17. Decided 2026-12-21 (by K5 of `elements-spectra-ext-plan.md`): D1–D4 and D6–D8 as proposed; D5 yes (`interim-plan.md` §8, question 14: the ℝ page needs data that is not only in charts). P1–P5 are built (§6; P2 and P3 on 2026-12-22).** Konrad asked for it after Ext over the Steenrod algebra was proved in Lean
> for t ≤ 18 (`new-atlases-plan.md` §4.7): could the atlas have pages "Adams E₂", classical, motivic and C₂-equivariant, and one for Ext over
> BP_*BP, because a proof needs these tables anyway? The decisions are in §8, the proposed change of `SPEC.md` in §7.
> How sure each statement is: **read** = read at the locator given; **tested** = run in a script on 2026-12-17 (not in Lean, the script is
> not in the repository); **from memory** = standard, to be looked up before it enters the data; **ours** = an argument of this plan.

## 1. The idea: four layers

Today the atlas has the last layer only, and a citation stands for everything before it.

| | Layer | What a cell holds | Where it can be proved |
|---|---|---|---|
| 1 | **Ext** (the E₂ page) | a vector space over 𝔽₂, over ℂ a module over 𝔽₂[τ] | in Lean, by a finite computation |
| 2 | **Differentials**, hence E∞ | d_r(x) = y, one item each, with source and argument | in the literature |
| 3 | **Extensions** | how the pieces of E∞ form a group | in the literature |
| 4 | **Homotopy groups** | today's atlases | in the literature, a few in Lean |

Each stable stem can then say what it rests on: which classes, which differentials, which extensions, and for each whether it is read, or
proved in Lean, or missing. That is the use of the pages as intermediate results.

**The gap.** The step from layer 1 to layer 4 needs the Adams spectral sequence and its convergence. The general part exists: spectral sequences in mathlib, and in TauCeti
the spectral sequence of a spectral object with convergence theorems (`TauCeti/Algebra/Homology/SpectralObject/`, file headers **read**). The Adams tower of the
sphere and the identification of its E₂ page with Ext were not found in either. Until they exist, an Ext table in Lean proves no stem. The pages must say so.

## 2. The pages and the maps between them

| Page | Maps | Reference |
|---|---|---|
| **Classical** | bounds the 2-primary classical stems | Lean for t ≤ 20 |
| **ℂ-motivic** | τ = 1 gives the classical page; bounds the stems over ℂ, completed at 2 | Isaksen, *Stable stems*, arXiv 1407.8418v2, Prop. 3.0.2 (**read**); convergence: Dugger–Isaksen, arXiv 0901.1632, Cor. 7.15 (**read**) |
| **ℝ-motivic** | from ℂ by the ρ-Bockstein spectral sequence Ext_ℂ[ρ] ⇒ Ext_ℝ; with ρ inverted it is the classical page with doubled degrees, (s, f) ↦ (2s+f, f, s+f) | Belmont–Isaksen, arXiv 2001.03606v1, §1.1; Dugger–Isaksen, arXiv 1502.01007v1, Thm 4.1 (both **read**) |
| **C₂** | Ext_{C₂} = Ext_ℝ ⊕ Ext_{NC}: only the part of the negative cone is new | Guillou–Isaksen, arXiv 2404.14627v1, §4, after Guillou–Hill–Isaksen–Ravenel, arXiv 1708.09568v2, Prop. 2.2 (both **read**) |
| **Ext over BP_*BP** | is π_{*,*}(S/τ) over ℂ after completion, so it stands in a long exact sequence with the stems over ℂ | Gheorghe–Wang–Xu, arXiv 1809.09290v3, Thm 1.18 (**read**) |

The maps repeat those between today's stable atlases (complex points, real points, fixed points), one layer lower. The ℂ page has a second copy of the
classical page inside: the classes with s + f = 2w (Isaksen–Wang–Xu, arXiv 2001.04511v3, Thm 2.13, **read**).

**No page of their own:**

- **Fields k containing all ℓⁿ-th roots of unity**, ℓ not the characteristic: π_{*,*} of the sphere completed at ℓ and η is the synthetic stems tensored with K^MW(k),
  completed at ℓ (Bachmann–Burklund–Xu, arXiv 2503.12060v1, Thm 1.1, **read**). That is a rule between atlases, not a table.
- **ℤ[1/2]:** for a cellular spectrum the 2-completed value is glued from those of ℝ, ℂ and 𝔽₃ (Bachmann–Østvær, arXiv 2102.01618v2, Thm 1.2,
  **read**): a rule again. The atlas has no base ℤ[1/2] yet; for ℤ itself nothing was found.
- **Finite fields:** Wilson–Østvær (arXiv 1601.06398v2) have Ext over 𝔽_q; possible later. Over a general k, Bachmann–Kong–Wang–Xu (arXiv 2012.02687v3,
  Thm 1.1, **read**) give Ext over MU_*MU for the Chow pieces of any spectrum, but with MGL_{*,*}(k) as input.

**Unstable, later:** the Λ-algebra gives an unstable E₂ page for each Sⁿ, with an algebraic EHP sequence and the classical page as the limit (**from
memory**). It would fit the sequences of SPEC §13.33.

## 3. What was tested

**Over ℂ the algebra is the classical one with weights (ours, tested).** The dual algebra over ℂ is the subring 𝔽₂[τ][ζᵢ, τ⁻¹ζᵢ²] of
𝔽₂[τ, τ⁻¹][ζ₁, ζ₂, …] (Dugger–Isaksen, arXiv 0901.1632, §2, **read**), so with τ = 1 it is the classical one. Give ζᵢ^{2b+e} (e ∈ {0, 1}) the weight b(2ⁱ − 1) + e(2^{i−1} − 1). Then a map of graded free modules is a classical map
that respects the weights, and the power of τ at each place is a difference of weights. So 𝔽₂[τ] not being a field is no
obstacle: the certificate has the same form as the classical one, plus the condition that **no exponent of τ is negative**, also in the contraction.

A program of about 120 lines computes a minimal resolution this way. Results:

| t ≤ | 18 | 30 | 50 | 60 |
|---|---|---|---|---|
| seconds | < 0.1 | 0.1 | 6 | 34 |
| classes free over 𝔽₂[τ] (with the h₀-tower) | 45 | 96 | 266 | 360 |
| classes killed by a power of τ | 8 | 35 | 193 | 372 |

1. With τ = 1 the table is the classical one, computed by the existing `scripts/ext_certificate.py` (t ≤ 50).
2. The classes with s + f = 2w are the classical table with doubled degrees, as Theorem 2.13 says (t ≤ 50).
3. All 76 generators that Table 8 of *Stable stems* lists for t ≤ 60 have a class in their degree (s, f, w).
4. A contraction without negative exponents exists in the whole range t ≤ 60.
5. Up to t = 18 the certificate is hardly larger than the classical one: 1445 entries in the contraction against 1313, 192 terms in the differentials against 146. The
   classical check takes 27 s in Lean. **Not tested:** the check over 𝔽₂[τ] in Lean.

**Against the atlas's values (tested), stems 1 to 22.** The number of classes bounds the length of the 2-primary group.

- Over ℂ: 257 cells have a concrete value. None contradicts the bound; 181 reach it.
- Classical: the bound is reached in 16 of 22 stems, in all of 1 to 13. Differentials are needed in 14–18 and 22. The first is d₂(h₄) = h₀h₃², from stem 15 to
  stem 14 (*Stable stems*, Table 8, **read**).

## 4. What the pages would and would not add

Cells without any value in the present windows (**tested**; the five empty ones in negative stems are left out):

| | empty cells | of |
|---|---|---|
| over ℂ | 7: (9,5), (18,11), (19,11), (22,13), (23,14), (26,16), (29,18) | 1579 |
| over ℝ | 1032, of them 91 with s − w ≤ 11 | 1579 |
| C₂ | 26 | 312 |

- **The ℂ page brings almost no new values.** This corrects `new-atlases-plan.md` §4.7, which recommended it because it "would bear on cells". For the seven cells it gives the
  bounds 2³, 2³, 2², 2², 2³, 2⁴, 2³ on the order. Its worth is different: it is the input of every other page, its maps are the clearest, and it can be proved.
- **The ℝ page is where values are missing.** Belmont–Isaksen computed the stems over ℝ for s − w ≤ 11, but the groups are only in their charts, not in the paper. A page with Ext, differentials and
  extensions is the form in which that could be entered. **But:** the atlas does not read charts (Konrad, 2026-12-08, `TODO.md`, "Not doing"). So this page needs either the data behind the charts as
  a file, or the steps worked out from the tables and arguments printed in the paper, or a new decision (D8).
  **Entered 2026-12-25:** the printed tables of differentials and hidden extensions (SPEC §13.58), not Ext over ℝ. To compute Ext over ℝ from our table over ℂ and to replay Tables 4, 5, 7 and 8 against it is open.
- **The BP_*BP page explains differentials.** Isaksen–Wang–Xu get most differentials over ℂ by comparison with S/τ (arXiv 2001.04247v1, §6, steps 1–7, **read**). It belongs
  to layer 2 more than to layer 1.

So the order in §6 puts ℝ before BP_*BP. The order first discussed was the other way round (D5).

## 5. Data and sources

**One table per page, as a generated file**, not as entries: t ≤ 60 over ℂ has 732 classes, and `data/atlas.yaml` should not grow by a program's output. A class has a degree (s, f, w), the power of τ that
kills it or none, a name if the literature has one, and its products with h₀, h₁, h₂. In `data/atlas.yaml` the table is one item, with range, program, sources and verification.

**The range.** Konrad's first idea was to take the ℂ values from published tables. What is printed is the list of the multiplicative generators (*Stable stems*, Table 8), not all classes. The complete data of Isaksen–Wang–Xu
are charts and files outside arXiv (Zenodo 6987156 and 6987226; CC BY 4.0, read in the records' metadata on 2026-12-21). Complete
class lists for the comparison, also CC BY 4.0: Lin's Ext to $t\leq261$ (Zenodo 7865526, `S0_AdamsE2_csv.zip`, 1 MB), Beauvais-Feisthauer–Chatham–Chua
to stem 256 (Zenodo 8021736, `rank.csv`, `products.csv`), Bruner–Rognes to $t\leq200$ (NIRD 10.11582/2022.00015). Proposal: **our program computes the table; a test compares it with
the published generators and with both copies of the classical table**, and names come from the papers.

**Done 2026-12-21** (D7): `tests/test_ext_reference.py` compares the tables for $t\leq60$ with Lin and with Beauvais-Feisthauer–Chatham–Chua
(the dimension in every bidegree, 360 classes) and with Isaksen–Wang–Xu (every classical class and the rank of $h_0$, $h_1$, $h_2$ out of every
bidegree, 888 maps; every class over ℂ with its weight and τ-torsion). Everything agrees. Their classical E₂ file lists four classes twice
(names ending in "again", in $(28,8)$, $(28,9)$, $(32,7)$, $(32,8)$), which the other two sources and their own ℂ file do not; a drawing aid, not an
erratum. The products over ℂ agree too: the rank of $h_0$, $h_1$, $h_2$ in every tri-degree (stem, filtration, weight $\geq-3$), 32 759 maps of which
6 251 are nonzero, each product landing in the weight its power of τ says. The files are cut by `scripts/ext_reference.py` from downloads kept outside the
repository. Not yet compared: A(1) and A(2), and the differentials (`d2.csv` of Zenodo 8021736 is downloaded; so are Isaksen–Wang–Xu's algebraic
Novikov files, Zenodo 6987227, CC BY 4.0).

**Verification.** A computed table is neither "read in a source" nor "proved in Lean". Proposal: it says so ("computed by the atlas, agrees with …"); the part that Lean checks is "proved in Lean"; a class
whose degree and name were read in a table gets that locator. The levels of `verification` stay as they are.

**On the page:** the usual chart, stem across and filtration up, lines for h₀, h₁ and h₂. Over ℂ one chart for all weights: a class killed by τᵏ is marked, and the drawer
shows its weights. The drawer of a stem links to its classes, and back.

## 6. Packages

| | Package | Size | Needs | Done when |
|---|---|---|---|---|
| P1 | Program and tables: classical and ℂ, t ≤ 60; products with h₀, h₁, h₂ and names | M | – | the comparisons of §3 are tests |
| P2 | The two pages, the map τ = 1, links to and from the stems | L | P1 | each class and each stem finds the other |
| P3 | The bound as a check: the order of every 2-primary stem against E₂ | S | P1 | the validator reports a value that is too large |
| P4 | **Trial in Lean:** the algebra over ℂ, and a certificate for t ≤ 8, which contains the first class killed by τ, h₁⁴ in (4, 4, 4) | M | – | Ext over ℂ for t ≤ 8 is a theorem, or it is clear why not |
| P5 | (built to t ≤ 16 on 2026-12-23) Lean over ℂ for t ≤ 18 (complete for stems 1 to 9; the classical table for 1 to 13), and the map τ = 1 | M | P4 | as for the classical table |
| P6 | Layer 2 and 3: differentials and extensions, classical and over ℂ, first to stem 22 | L | P2 | E∞ and the extensions give exactly the values the atlas has |
| P7 | ℝ: Ext_ℝ for s − w ≤ 11, then differentials and the 91 cells | L | P6, D8 | each new value has its source |
| P8 | Ext over BP_*BP, and the exact sequence with the stems over ℂ | L | P2 | SPEC §13.33 checks it against the atlas |
| P9 | C₂: the negative cone, after Guillou–Isaksen | L | P7 | the splitting is a rule |

P1 and P4 are independent and come first. Notes:

- **P4.** The general theorem `TruncatedResolution.extEquiv` holds over any commutative ring, so it applies with 𝔽₂[τ] in degree 0. New are the dual algebra over 𝔽₂[τ] with its coproduct,
  and reading Ext off a complex whose maps are powers of τ; classically those maps are 0. **If the definition of the algebra does not go through in reasonable size, stop there and report.**
- **P6** is the real test of the idea of layers. Stem 22 is the proposal because the range up to t = 60 covers it, and it contains the first six stems with differentials.
- **P7.** Over ℝ the trick with the weights fails: τ is not central (η_R(τ) = τ + ρτ₀, **from memory**). The ρ-Bockstein spectral sequence would be taken from the papers.
- **Not in the plan:** the Adams spectral sequence in Lean. On top of TauCeti's spectral objects it needs the mod 2 homology of spectra, the homology of H𝔽₂ as the dual Steenrod algebra, and
  the hypotheses of a convergence theorem for the Adams tower: a project of its own, to be judged after P5.

## 7. The proposed change of `SPEC.md`

**§0, Non-goals.** Replace

> The atlas records groups with sources at locators, not Adams charts; where a group is read off a published chart, the item's sketch says how.

by

> The atlas records groups with sources at locators. Since 2026-12 it also records the steps by which stable groups are computed, as far as they connect its
> atlases: Ext tables, differentials and extensions (§13.38). It does not redraw published charts: an Ext table is computed here and compared with the
> literature, and a differential is an item with a source.

and in the first non-goal, "Not a computation engine: no spectral sequence solver", add

> (one exception: the programs that compute Ext tables, whose output is checked against the literature or by Lean; differentials are never derived by a program)

**New §13.38, "The steps of a computation".**

> - **Layers.** Ext table → differentials → E∞ → extensions → group. The first three are no atlases of homotopy groups: they have pages of their own under the heading
>   "How the groups are computed" and are not counted among the atlases.
> - **Ext table.** One item per table: base, prime, range, program, sources, verification. Its classes are in a generated file, each with degree (s, f, w), the power of τ that kills it, name,
>   and products. Outside the range nothing is claimed.
> - **Maps.** τ = 1 from ℂ to classical; the copy of the classical table in s + f = 2w; later ρ inverted from ℝ to classical, and the splitting for C₂. The build checks each on the whole common range.
> - **Bound.** At the prime 2 the order of a stem is at most 2 to the number of its classes, where the spectral sequence converges (cited). A value that is larger is an
>   error. The bound is shown on cells without a value.
> - **Differentials and extensions** are items with `status`, `verification` and a locator, like every other item. The page of a stem lists the ones it rests on.
> - **Wording.** "Proved in Lean" on an Ext table speaks about Ext, not about homotopy groups; the page says so at the top.

## 8. Decisions

| | Decision (Konrad) | Proposal |
|---|---|---|
| D1 | Change the specification as in §7? | yes |
| D2 | Start with P1 and P4? | yes; P4 is small and shows early whether the ℂ table can be proved |
| D3 | Are the ℂ classes computed by us and compared with the published generators, instead of copied? | yes (§5) |
| D4 | Are these pages atlases, or a section of their own? | a section of their own, "How the groups are computed" |
| D5 | ℝ before BP_*BP? | yes: over ℝ more than 1000 cells are empty, over ℂ seven (§4). **Decided 2026-12-21: yes, once the ℝ data is found outside charts** |
| D6 | How far do layers 2 and 3 go at first? | stem 22 (P6) |
| D7 | May the files of Isaksen–Wang–Xu be downloaded from Zenodo, for comparison? | yes, after a look at the licence (done 2026-12-21, §5) |
| D8 | The stems over ℝ are in charts only: does the rule of 2026-12-08 (tables, no charts) stay? | yes; look first for the data behind the charts, and decide again before P7 |
