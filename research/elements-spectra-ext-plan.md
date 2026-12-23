# Elements, spectra and Ext: widening the atlas

> **Plan, 2026-12-21. Decided the same day: K1–K8 as proposed (§8). Built: W1 (SPEC §13.38–13.40, the format and checks E098–E102). The reading for W5–W8 is in `spectra-reading.md`.** Konrad, 2026-12-21: widen the atlas to (1) elements, not just groups;
> (6) the spectra tmf, ko, kq, kgl, possibly their (very) effective covers in the motivic setting, and maybe the K(1)-local sphere; (7) the
> Ext tables that are the input to the Adams spectral sequence. This note proposes how, in what order, and what needs his word (§8).
> It builds on `ext-pages-plan.md` (the Ext layer; its §6 P1–P5 are built, the pages since 2026-12-22) and on `k1-local-page.md` (parked
> until now). How sure each statement is: **read** = read at the locator given; **measured** = counted in the repository on 2026-12-21;
> **from memory** = standard, to be read at a locator before it enters the data; **ours** = a proposal of this note.

## 1. One structure, three parts

The three wishes are one structure seen from three sides. An element of a stable stem is **detected** by a class of Ext (its name and its
Adams filtration come from there), it **maps** to an element of π\*(ko), π\*(tmf), π\*\*(kq) or π\*\*(kgl) under the unit map, and the Ext of the
sphere **restricts** to the Ext of those spectra, which is the E₂ page of their own Adams spectral sequence (Ext over A(1) for ko, over A(2)
for tmf; over the motivic A(1) and A(2) for kq and the motivic tmf; from memory).

| | Elements (1) | Spectra (6) | Ext (7) |
|---|---|---|---|
| What a cell holds | named generators of a group, with order and filtration | the groups π\*(E) of a spectrum E | the classes of an Ext table |
| Ties to the others | detected by an Ext class; image in π\*(E) | unit map S → E on groups and on elements | names for elements; the E₂ page of S and of E |
| Where the data comes from | tables in the literature (transcribed) | tables in the literature (transcribed) | computed by the atlas's program, compared with the literature |
| What the atlas can check | the orders of the generators give the group | the unit map is consistent with the stems | the order of a stem is at most 2^(number of classes) |

So the plan builds them together: the element names are the glue, and every check in the last row uses two of the three parts.

## 2. Where the atlas stands (measured)

- **Elements.** `value.generators` exists in the schema (a list of LaTeX with a note) and is used 30 times: in 11 entries, 3 families and
  16 table cells (for example Σ^{j-2+α}ν, the generators of GW(F) for p-adic F). There are no element names shared between cells, no
  filtrations, no products, no Toda brackets as data. Toda's own papers are references already (`Toda1962` and a dozen more), and so are
  two recent ones on Toda brackets (`Dong2024TodaBrackets`, `Dong2025TodaBracketsII`).
- **Ext.** `data/ext/classical-2.json` and `data/ext/motivic-c-2.json` hold the classical and the ℂ-motivic Ext over the Steenrod algebra
  for t ≤ 60, computed by `scripts/ext_motivic.py`, each class with its products by h₀, h₁, h₂ and the names of Isaksen's Table 8; tests
  compare them. Ext over ℂ is proved in Lean for t ≤ 16 and the classical table for t ≤ 20. No page shows them yet.
- **Spectra.** None has cells. tmf appears 71 times in the data, slices 89 times, KGL and KQ a few times, all in notes and statements of
  the sphere's entries. References already in the data that bear on the spectra include `Mahowald1981bo`, `CulverQuigley2020kq`,
  `AnanyevskiyElmantoRondigsYakerson2023`, `BalderramaOrmsbyQuigley2023`, `Hopkins2002ICM`, `RondigsSpitzweckOstvaer2019`, `Ravenel1984`
  (what each says about π\*\* of a spectrum was not read for this note).

## 3. Elements (part 1)

### 3.1 What an element is in the data (ours)

- **Element tables, like the present tables** (SPEC §13.10): one item per source table, one verification, many rows. A row is an element:
  `name` (LaTeX, e.g. `\bar\mu`, `\nu_4`, `\eta^2\sigma`), its cell (atlas, indices, base, localization), its order, its Adams filtration where
  the source gives it, and `detected_by` (an Ext table and a class name there, or a spectrum and an element there). Elements transcribed from
  one table share its locator; a row may add its own.
- **Names are per atlas, with aliases.** Toda's names for the unstable stems (η_n, ν_n, ν', σ''' …), Isaksen's names over ℂ and for the
  classical Ext, Ravenel's where they differ. Where two sources name the same element differently, both are kept and one is shown, as for
  disagreeing values (the later source wins, the other is recorded; memory "disagreeing sources").
- **The group from its generators.** A row may say that its elements generate the cell. Then the build checks that the orders of the generators
  give the value's normal form (SPEC §15.2), and that the filtrations fit the Ext table: the element named by an Ext class sits in the stem
  and filtration of that class. That is the first check that uses parts 1 and 3 together.
- **Relations are items**, each with `status`, `verification` and a locator, like everything else: a product (composition, or the product in
  the ring π\*S) `a·b = c`; a Toda bracket `⟨a, b, c⟩ ∋ d` with its indeterminacy; a hidden extension (`2·a = b` not seen in Ext); and later
  the images under maps (§5). These are what researchers look up Toda's tables for.
- **`value.generators`** then points at element names instead of free LaTeX; the 30 present uses move by script.

### 3.2 Where the first elements come from (from memory; to be read)

| Atlas | Range | Source |
|---|---|---|
| classical stable | stems 0–20, then to 90 | Toda 1962, Ch. XIV; Ravenel 2003, Table A3.3; Isaksen–Wang–Xu (`IsaksenWangXu2023`) tables of generators with their detecting classes |
| classical unstable | π_{n+k}(Sⁿ), k ≤ 19 | Toda 1962, the tables of Ch. XIV, with E-suspension and the EHP sequence |
| motivic over ℂ | stems 0–20 first | Isaksen, *Stable stems* (`Isaksen2019StableStems`), the tables of generators and of hidden extensions |
| motivic over ℝ, C₂ | later | Belmont–Isaksen, Guillou–Isaksen; only where printed as tables (rule of 2026-12-08) |

The products and Toda brackets of the first slice come from the same sources: Toda's Ch. XIV for the classical stems to 19, Isaksen's tables
of hidden extensions over ℂ.

### 3.3 On the site (ours)

- The drawer of a cell lists its generators with order, filtration and what detects them, each linking to its Ext class and to its image in
  the spectra.
- A page of elements per atlas: one row per element, sortable by stem and filtration.
- A page of relations per atlas: products, Toda brackets and hidden extensions, each with its source.
- In `/data/`, the elements and relations as JSON beside the cells (schema `page.schema.json`, new kinds).

## 4. Spectra (part 6)

### 4.1 Atlases under a heading of their own (ours)

As with the groups acting on spheres (SPEC §13.34), the spectra get atlases under their own heading, here "Spectra", not counted among the
atlases of spheres, and the site's title stays.

| Atlas | Cells | Rows and indices | Base |
|---|---|---|---|
| `classical_spectra` | π_n(E) | one row per spectrum (ko, ku, tmf; the K(1)-local sphere at each prime, §4.3); degree n | integral, p-local, p-complete |
| `motivic_kgl` | π_{s,w}(kgl), π_{s,w}(KGL) | stem s, weight w, as `motivic_stable` | field, then scheme |
| `motivic_kq` | π_{s,w}(kq), π_{s,w}(KQ) | stem s, weight w | field of characteristic ≠ 2 |
| later | C₂: kR, ko_{C₂}, tmf_1(3)… | as `c2_stable` | – |

- **Values over a general base are symbols.** π_{s,w}(KGL) over k is a K-group of k, K_{s−2w}(k) (from memory), so its cells hold a symbol of
  the base, as the motivic atlases hold Milnor–Witt K-theory today (SPEC §15.2, `role: sheaf`). Over ℂ, ℝ and finite fields they become
  concrete groups. kq is the same with Grothendieck–Witt and Witt groups (from memory; to be read in `AnanyevskiyElmantoRondigsYakerson2023`
  and `CulverQuigley2020kq`).
- **The covers.** For KGL, the effective covers are shifts of kgl by Bott periodicity, f_q KGL ≃ Σ^{2q,q} kgl (from memory), so they need no
  cells: a rule says so. For KQ, the very effective covers come in **three** kinds up to (8,4)-periodicity, not four: kq, f̃₁KQ and
  f̃₂KQ ≃ Σ^{4,2}ksp, with f̃₃ = f̃₄ ≃ Σ^{8,4}kq (**read** 2026-12-21: Bachmann, arXiv 1610.01346v3, Thm 16; Morris, arXiv 2506.16672v3,
  §3.2; `spectra-reading.md` §5). f̃₁KQ is computed nowhere that was read. Proposal: rows for kq and ksp, f̃₁KQ open with a reason, and a
  periodicity rule with f̃₃ = f̃₄ (§8, K3).
- **tmf.** π\*(tmf) at 2 and at 3, periodic of period 192 at 2 and 72 at 3 (from memory). The groups in a range of a few hundred degrees are
  in Bruner–Rognes, *The Adams spectral sequence for topological modular forms* (AMS, 2021; not on arXiv, a book to fetch, §8 K6); most other
  sources draw charts.

### 4.2 Maps (ours; each to be read before it enters)

- **Unit maps** S → ko, S → tmf, 𝟙 → kq, 𝟙 → kgl: on groups and, with part 1, on elements ("η is detected by ko", "κ̄ maps to a non-zero
  element of π₂₀(tmf)"). These are the maps that make the spectra useful to the atlas of spheres: an element of the stems whose image is
  non-zero is non-zero.
- **Between the spectra:** ko → ku (complexification), tmf → ko (from memory: at 2, through the cusp), kq → kgl (forgetting the form).
- **Between theories:** complex realization kgl → ku, kq → ko; real realization of kq; C₂-realization of kq to kR (each to be read: which of
  them is a statement in a source, and on which range).
- **Covers:** f_{q+1} E → f_q E, and the slices as cofibres; the slice spectral sequence of the sphere is already present in notes (89 times).

### 4.3 The K(1)-local sphere (reverses "parked")

`k1-local-page.md` argued for one page rather than an atlas, because π\*(L_{K(1)}S) is known and periodic. With a `classical_spectra` atlas
there is a cheaper third way: **one row per prime** in that atlas, filled by a family per prime, with the map S → L_{K(1)}S, whose image is
the v₁-periodic part of each stem (the image of J and the μ family). That shows at once which part of a stem the K(1)-local sphere sees.
The open points of `k1-local-page.md` stay: a source at a locator for π\*L_{K(1)}S at 2 and at odd primes, and L_{K(1)} kept apart from L_{E(1)}.

## 5. Ext (part 7)

`ext-pages-plan.md` is the plan; its packages P2 (pages), P3 (the bound as a check) and P6 (differentials and extensions to stem 22) are the
next ones there. This note adds two things.

- **Ext over A(1) and A(2), classical and over ℂ** (ours). The present program computes minimal resolutions over the Steenrod algebra; over a
  finite sub-Hopf algebra such as A(1) or A(2) the same program terminates faster. These tables are the E₂ pages of ko, tmf, kq and the motivic
  tmf, and the restriction from A to A(1) or A(2) is the E₂ form of the unit map. They are compared with the literature: for the classical
  A(1) and A(2), Bruner–Rognes and Shimada–Iwai (Davis–Mahowald give Ext over A(2) only as charts; not used); over ℂ, Isaksen's computations of the motivic A(1) and A(2) (from memory; to be read).
- **Names link to elements.** Every Ext class with a name links to the element it detects (part 1), and the element links back. A class that
  dies under a differential says which differential (P6).

## 6. Checks the build can make

| Check | Uses | Report |
|---|---|---|
| The orders of the named generators give the cell's value | 1 | error when they do not |
| An element named by an Ext class sits in that class's stem and filtration | 1, 7 | error |
| The order of a 2-primary stem is at most 2^(classes in Ext) (P3 of `ext-pages-plan.md`) | 7 | error when larger; a bound on cells without a value |
| A product or bracket stays in the right stem; a product's filtration is at least the sum | 1, 7 | error |
| The unit map: an element with non-zero image in π\*(E) is non-zero, and so is its cell | 1, 6 | a derived constraint (SPEC §13.3), never a value |
| Restriction Ext_A → Ext_{A(1)}, Ext_{A(2)} agrees with the names on both sides | 6, 7 | error |

## 7. Packages

Sizes as in the Lean track: S one or two files, M several files and some hundred lines, L a theory of its own.

| | Package | Size | Needs | Done when |
|---|---|---|---|---|
| W1 | SPEC section for elements and spectra; schema for element tables and relations; validator for the first two checks of §6 | M | – | the validator reads an element table and checks its orders |
| W2 | Elements of the classical stable stems 0–20 with filtrations, detecting classes, products and Toda brackets from Toda Ch. XIV and Ravenel A3.3 | M | W1 | every stable stem to 20 lists its generators, and the checks pass |
| W3 | The Ext pages and the bound (P2, P3 of `ext-pages-plan.md`), with links to elements | L | W1 | each class and each element finds the other |
| W4 | Ext over A(1) and A(2), classical and over ℂ, computed and compared with the literature | S–M | – | tests compare with the printed tables |
| W5 | `classical_spectra`: ko, ku, tmf to a first range, the unit maps on groups | M | W1 | the rows have values with sources; the unit maps are map rules |
| W6 | The K(1)-local sphere as rows of W5, with the map from the sphere | S–M | W5, a source | the v₁-periodic part of each stem is shown |
| W7 | `motivic_kgl` and `motivic_kq` over fields, values as symbols of the base, concrete over ℂ, ℝ, 𝔽_q | L | W1, reading | every cell has a value or is open with a reason |
| W8 | The covers of KQ (and the rule for KGL) | M | W7, K3 | as decided in K3 |
| W9 | Elements over ℂ (stems 0–20) and in the unstable stems (Toda), with the maps on elements | L | W2 | complex realization sends each element over ℂ where a source says |
| W10 | Elements of the stems 21–90 (Isaksen–Wang–Xu), hidden extensions | L | W2, W3 | the stems to 90 list their generators |

For W9: Oguchi 1964 (`Oguchi1964`, cited for the unitary groups), §2 and Table I, proves relations among Toda's 2-primary
generators of $\pi_{n+k}(S^n)$, $10\leq k\leq19$, that are not in Toda's book; a campaign reading (2026-12-09) transcribed them
from the page images, and a verifier rereads the decorations of the Greek letters in (2.17) and (2.20) before entering any.

W1, W4 and the reading for W5 and W7 are independent and can start together. W2 is the slice that shows researchers what the widening is for;
W3 then makes the Ext layer visible.

**Lean.** Nothing here needs Lean first. Two later steps fit the present Lean work: Ext over A(1) as a finite certificate (as for the Steenrod
algebra, t ≤ 20), and statements of the form "the generator of order n" for the cells already proved. The Adams spectral sequence itself stays
out of reach (`ext-pages-plan.md` §6, last note).

## 8. Decisions

Konrad, 2026-12-21: all eight as proposed. K3 stays open by its own proposal until the sources for W8 are read. K5 does not name
D5 of `ext-pages-plan.md` (ℝ before BP\_\*BP), so D5 stays open.

| | Decision (Konrad) | Proposal |
|---|---|---|
| K1 | Elements as element tables and relations as items (§3.1)? | yes |
| K2 | Spectra as atlases under a heading "Spectra", not counted among the atlases of spheres (§4.1)? | yes |
| K3 | Covers of KQ as rows with a periodicity rule, or a page each? | rows: kq, ksp, f̃₁KQ open with a reason; the rule f̃ₙ₊₄ ≃ Σ^{8,4}f̃ₙ and f̃₃ = f̃₄ (proposal after the reading of 2026-12-21, §4.1) |
| K4 | The K(1)-local sphere as rows of `classical_spectra` instead of a page (§4.3)? | yes |
| K5 | The decisions of `ext-pages-plan.md` §8 (D1–D8), now that the Ext layer is wanted | D1, D2, D3, D4, D6 yes as proposed there; D7 and D8 as there |
| K6 | Sources not on arXiv: Toda 1962 (a reference already; whether a copy is at hand to read Ch. XIV at locators is to check), Bruner–Rognes 2021 (tmf), possibly Davis–Mahowald on A(1) and A(2) | to fetch, via `research/literature/for-konrad-pdfs.md` |
| K7 | tmf is mostly drawn in charts: does the rule of 2026-12-08 (tables, no charts) stay for the spectra? | yes; take the tables of Bruner–Rognes |
| K8 | Order: W1, W2, W4 first, W3 next, then W5–W8, W9–W10 last? | yes; **revised 2026-12-21 (Konrad): W3 before W2**, the links to elements follow when W2 lands |
