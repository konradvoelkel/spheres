# Verification

`status` says what mathematics knows; `verification.level` says what this atlas has checked
(SPEC §2.2). This file says how an item gets checked and keeps the log of what was read.

## The bar

| level | meaning |
|---|---|
| `unverified` | Not yet checked against a source, or checked and not confirmed. The `note` says which. |
| `citation_checked` | The cited statement was read **at the stated locator**, in the source version named below, and it says what the item says. A consequence the atlas draws itself is allowed only if the item says so in its `sketch` or `verification.note`. |

There is no third level (Konrad, 2026-12-07): no expert review. The step after `citation_checked` is a Lean proof;
the site marks an item *proved in Lean* when the proof audit (SPEC §5.3) finds every Lean statement of it proved on
mathlib and TauCeti, with the standard axioms only (no `sorry`, no placeholder).

Rules:

1. Record the source version that was read (arXiv version, author manuscript, edition).
2. Quote, don't interpret, when a statement is ambiguous; flag it in `verification.note`.
3. Never copy a locator from a secondary source as if it had been read. A citation taken from a citing
   paper is marked `second_hand: true`, and its `locator` or `note` names the citing paper; it supports no
   verification level (E088, E089). An item cited **only** second-hand stays `unverified`. An item may be
   `citation_checked` with a second-hand citation beside a citation that was read (an original attributed
   by the source that was read); what rests on the second-hand citation alone, such as a dated event in a
   problem's history, is named in `verification.note`.
4. A derived item (contraction, specialization, fiber sequence) cites every statement it uses.

## Morel 2012: which numbering

The Springer edition (LNM 2052) was not available; the author's manuscript
`https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf` was read. Locators are therefore
written "ms …". Evidence for the offset to the printed book: Asok–Fasel (JAMS 2015) and
Asok–Bachmann–Hopkins cite **[Mor12, Theorem 6.13]** for the G_m-loop-space statement, **6.38** for
unstable connectivity, **6.40** for π_{n−1}(A^n∖0) ≅ K^MW_n and **Theorem 8.1** for the classification
of vector bundles; these are manuscript **5.13, 5.38, 5.40, 7.1**. So manuscript chapters 5–7 are book
chapters 6–8. The Introduction's numbered statements (Theorem 18, 23, Corollary 24, 25, Remark 19,
20) are cited by manuscript number only.

## Log, 2026-12-04 (Claude, first seed)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Morel ms | Intro, Thm 18; Thm 5.38 | simplicially n-connected ⇒ A¹-n-connected | `morel_vanishing` |
| Morel ms | Intro, Remark 19 | false over bases of dim ≥ 2 (Ayoub); "could be" true over Dedekind rings | `Spec_Z` entries |
| Morel ms | Intro, Remark 20 | G_m^{∧n} is not A¹-connected, a "twisted 0-sphere" | SPEC §12 decision on the v0.1 seeds |
| Morel ms | Intro, after Def. 21 | K_0^MW(F) = GW(F); W(F) ≅ K_{−n}^MW(F), n > 0 | sheaf normalization, `st_pi_1_1` |
| Morel ms | Intro, Cor. 24 | degree [A^n∖0, A^n∖0] ≅ GW(k), n ≥ 2; for n = 1 only an epimorphism | `pi_3_2_of_s_3_2_sections`, `pi_2_1_of_s_2_1_sections` |
| Morel ms | Intro, Cor. 25 | [S⁰, G_m^{∧n}]_{SH(k)} ≅ K_n^MW(k), n ∈ Z | `st_pi_0_0`, `st_pi_1_1` |
| Morel ms | Lemma 1.48 | (M_n)_{−1} ≅ M_{n−1}, applied to K^MW in Cor. 6.34's proof | families |
| Morel ms | Thm 5.13 | π_n(RHom•(G_m, B)) ≅ π_n(B)_{−1}; [S^n ∧ G_m^{∧i}, B] ≅ π_n(B)_{−i}(k), n > 0 | contractions everywhere |
| Morel ms | Thm 5.40, Rem. 5.41 | π_{n−1}(A^n∖0) ≅ π_n((P¹)^{∧n}) ≅ K^MW_n, n ≥ 2; π_1(A²∖0) abelian, SL₂ ≃ A²∖0 | `a2_minus_0_line`, `pi_2_0_of_s_3_2` |
| Morel ms | Rem. 5.42 | π_n(S^n ∧ G_m^{∧i}) ≅ K^MW_i (n ≥ 2, i ≥ 1), π_n(S^n) = Z; for n = 1 only an epimorphism, iso for i = 2, unknown for i > 2 | `morel_line`, `simplicial_sphere_degree`, `pi1_s1_gm_open` |
| Morel ms | Cor. 5.43 | Hom(S^m ∧ G_m^j, S^n ∧ G_m^i) for n ≥ 2: 0 (m < n), K^MW_{i−j}(k) (m = n, i > 0), 0 (m = n, j > 0, i = 0), Z (m = n, i = j = 0) | `morel_line`, `simplicial_sphere_contracted` |
| Morel ms | Lemma 6.5; §6.3, (6.3)–(6.4) | G-torsors for strongly A¹-invariant G are A¹-coverings, BG is A¹-local; A²∖0 → P¹ → P^∞ | `hopf_iso`, `pi_1_0_of_s_2_1` |
| Morel ms | Thm 6.29(2), Rem. 6.31 | 1 → K^MW_2 → F^{A¹}(1) → G_m → 1 central; F^{A¹}(1) never abelian | `pi_1_0_of_s_2_1` |
| Morel ms | Cor. 6.34 | (F^{A¹}(1))_{−1} abelian, ≅ Z ⊕ K^MW_1 | `pi_2_1_of_s_2_1_sheaf`, `pi_3_2_of_s_2_1` |
| Morel ms | Thm 6.35, 6.36, Rem. 6.37 | [P¹,P¹] commutative ring; 0 → k^×/±1 → [P¹,P¹] → GW(k) → 0; Lannes' fiber product | `pi_2_1_of_s_2_1_sections` |
| Asok–Fasel, Duke 2014 (arXiv 1204.0770) | Theorem 3 | 0 → T′₄ → π₂(SL₂) → K^Sp_3 → 0 (perfect, char ≠ 2); I⁵ → T′₄ → S′₄ → 0 | `pi_2_0_of_s_3_2` |
| Asok–Fasel, Duke 2014 | Thm 7.4 | complex realization π_{2,3}(SL₂)(C) → π₅(SU(2)) = Z/2 and π_{2,4}(SL₂)(C) → π₆(SU(2)) = Z/12 are isomorphisms | `pi_5_3_of_s_3_2_c`, `pi_6_4_of_s_3_2_c`, `cl_pi5_s3`, `cl_pi6_s3` |
| Asok–Fasel, Duke 2014 | §7 before Thm 7.5; proof of Thm 7.5 | complex realization of η is the Hopf map; GW(C) = Z, W(C) = Z/2; the degree generator maps to the generator of π_{4n+3}(S^{4n+3}) | Hopf and degree implications, GW/W evaluations at C |
| Asok–Fasel, JAMS 2015 (arXiv 1209.5631v4) | Theorem 3 (= 4.4.1, 5.1.1) | 0 → F₅ → π₃(A³∖0) → GW³₄ → 0 (infinite perfect, char ≠ 2) | `pi_3_0_of_s_5_3` |
| Asok–Fasel, ICM survey (arXiv 2111.03107v1) | Thm 4.3.1; Conj. 4.3.2; Rem. 4.3.3 | U₄ = 0; conjecture U_{n+1} = 0 for n ≥ 4; would follow from a P¹-Freudenthal theorem; §4.3 assumes 2 invertible | `pi_4_0_of_s_6_3`, `af_p1_smash_stable_conjecture` |
| Asok–Bachmann–Hopkins (arXiv 2306.04631v3) | Thm 1 / 6.3.1; Rem. 2 | P¹-stabilization estimate (char 0; char p after inverting p) | technique `p1_freudenthal`; map rules `abh_p1_freudenthal_iso`, `abh_p1_freudenthal_edge` (log of 2026-12-04, lane E) |
| ABH v3 | Thm 7.2.1 and the paragraph before it | 0 → K^M_{d+2−j}/24 → π_{d+j,j}(S^{2d−1,d}) → GW^{d−j}_{d+1−j}, d ≥ 4, char 0, "which is an isomorphism if j ≥ d − 3"; "establishes [AF21, Conjecture 4.3.2]" | `abh_first_stem_punctured`, `abh_p1_smash_stable` |
| ABH v3 | Thm 7.2.2(3) | 0 → K^M_{d+2−r}/24 → π_{4+r,r}(S^{3+d,d}) → GW^{d−r}_{d+1−r}, d ≥ 2, char 0, right map surjective for r ≥ d − 3 | `abh_first_stem_s3` |
| Hatcher (online edition) | Thm 1.7; Cor. 4.9; Cor. 4.25; Ex. 4.51 | π₁(S¹) = Z; π_n(S^k) = 0, n < k; π_n(S^n) = Z; π₃(S²) = Z generated by the Hopf map | classical external targets |

Not used although read: ABH Thm 7.2.2(1)–(2), whose indices did not survive text extraction
cleanly; Kass–Wickelgren (arXiv 1608.05669v3), which relates rank/signature to *local* degrees and
so does not source the realization maps of the global degree.

## Open items for review (Konrad)

- ABH Thm 7.2.1: the clause "which is an isomorphism if j ≥ d − 3" is quoted verbatim.
- `pi_3_2_of_s_2_1` and `hopf_iso` are consequences drawn by the atlas, not quoted theorems.
- `pi1_s1_gm_open` and the `Spec_Z` cells are "open" as of the sources read; the follow-up
  literature (Asok–Wickelgren–Williams 2017 and later; Schmidt–Strunk 2018 for the stable Dedekind
  case) has not been read.
- GW and W of R and F_q are textbook facts not yet checked at a locator.

## Log, 2026-12-04 (Claude, the family of atlases)

Table values were read off the rendered PDF pages (pdftoppm, 120–130 dpi), because text extraction
drops superscripts: in Dugger–Isaksen's Table 1 "2²" and "22" are indistinguishable as text.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hatcher (online edition) | §4.1, table on p. 339 | $\pi_i(S^n)$ for $n\le8$, $i\le12$, "extracted from [Toda 1962]" | `toda_unstable_table` |
| Hatcher | §4.2, table on p. 384 | $\pi^s_i$ for $i\le19$, "taken from [Toda 1962]" | `toda_stable_stems` |
| Hatcher | Corollary 4.24 | suspension $\pi_i(S^n)\to\pi_{i+1}(S^{n+1})$ iso for $i<2n-1$, onto for $i=2n-1$ | `freudenthal_iso`, `freudenthal_edge` |
| Hatcher | Corollary 4.9; Example 4.51 | $\pi_i(S^n)=0$ for $i<n$; $\pi_i(S^3)\cong\pi_i(S^2)$, $i\ge3$ | `classical_vanishing`, `classical_hopf_iso` |
| Röndigs–Spitzweck–Østvær (arXiv v2) | Theorem 5.5 | $0\to K^M_{2-n}\otimes\Lambda/24\to\pi_{n+1,n}\mathbb{1}_\Lambda\to\pi_{n+1,n}f_0\mathbf{KQ}_\Lambda$, onto for $n\ge-4$; $\pi_{3,2}\mathbb{1}_\Lambda\cong\Lambda/24$; zero for $n\ge3$; char $\ne2$ | `rso_first_stem`, `rso_first_stem_vanishing`, `motivic_stable_pi_3_2` |
| RSØ | §1.2, first paragraph | "By work of Morel, $\pi_{p,q}\mathbb{1}=0$ if $p<q$" (stated for char 0) | `motivic_stable_vanishing` (secondary) |
| Dugger–Isaksen (arXiv v1) | Theorem 1.5; 4.1; 4.2 | 2-completed $\hat\pi^{\mathbb R}_{s,w}\to\hat\pi^{C_2}_{s,w}$ iso for $s\ge3w-5$ or $s\le-1$, injective for $s=3w-6$ | `dugger_isaksen_iso`, `dugger_isaksen_inj` |
| Dugger–Isaksen | §1 (before (1.1)); §1.2 | the equivariant realization functor; $\phi\colon\pi^{C_2}_{s,w}\to\pi_{s-w}$ split for $s\ge2w$ (Bredon), iso for $s<0$ (Araki–Iriye Prop. 7.0) | maps `c2_*_realization`, `fixed_points_*` (secondary for the two facts) |
| Dugger–Isaksen | Table 1 | $C_2$ stable stems for $-2\le s\le13$, Milnor–Witt degree $-3\le s-w\le7$, after Araki–Iriye; seeded rows $-3..3$, columns $-2..6$ | `araki_iriye_low_stems` |
| Quick (arXiv math/0608313v3) | §3, Examples 1 (2)–(3), p. 14 | over separably closed $k$, char $\ne\ell$: $\hat{\mathrm{Et}}\,\mathbb{G}_m\cong K(\mathbb{Z}_\ell,1)$, $\hat{\mathrm{Et}}\,\mathbb{P}^1\cong S^2$ | map `etale_unstable` |
| Asok–Fasel, Duke 2014 | §7, first paragraph | complex realization $H_\bullet(k)\to H_\bullet$ for $k$ with a complex embedding (citing MV99) | map `complex_unstable` |
| Morel ms | Introduction, Corollary 25 | $[S^0,(\mathbb{G}_m)^{\wedge n}]_{SH(k)}\cong K^{MW}_n(k)$ | `morel_stable_zero_line` |

Not read, and marked so: Isaksen's étale realization paper (math/0106158v2) has no statement about
spheres; the $\ell$-completion values and the real, complex-stable and fixed-point maps on the
unstable side rest on standard facts not yet read at a locator (`unverified` with a note).

## Log, 2026-12-04 (Claude, first entries from the literature campaign)

The campaign's Sonnet reader proposed both values (`research/literature/README.md`); the statements were then read
here in the PDF itself (pages rendered at 130 dpi), not in the reader's findings.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Röndigs–Spitzweck–Østvær 2024 (arXiv 2103.17116v1) | p. 5, notation | $S^{s,t}=S^{s-t+(t)}$, so their $\pi_{2+(n)}$ is $\pi_{n+2,n}$; $\mathbf{P}^1\simeq S^{2,1}$ as in the atlas | all three |
| RSØ 2024 | Theorem 1.2 | char 0: $0\to H^{1-n,2-n}/24\oplus K^M_{4-n}/2\to\pi_{n+2,n}\mathbb{1}\to\pi_{n+2,n}\mathbf{kq}$; "in particular" $\pi_{n+2,n}\mathbb{1}=0$ for $n\ge5$ and $\pi_{6,4}\mathbb{1}\cong\mathbb{Z}/2$ | `motivic_stable_pi_6_4` |
| RSØ 2024 | Theorem 5.8 | kernel of $\pi_{2+(\star)}\mathbb{1}\to\pi_{2+(\star)}\mathbf{kq}$ is $k^M(4)\oplus(\pi_1\Sigma^{(2)}M\mathbb{Z})/24$; generator of $k^M(4)$ is $\nu^2$ | `motivic_stable_pi_6_4` (generator) |
| RSØ 2024 | §1, paragraph after Theorem 1.2 | $n=1$: split $0\to K^M_3(F)/2\to\pi_{3,1}\mathbb{1}\to\mu_{24}(F)\to0$, the right map the inclusion of $\mu_{24}$ into $\pi_{3,1}\mathbf{kq}=H^{1,1}=F^\times$ | `motivic_stable_pi_3_1` |
| RSØ 2024 | Lemma 5.9 | complex realization $\pi_{2+(1)}\mathbb{1}_{\mathbb{C}}\to\pi_3S$ is an isomorphism | `motivic_stable_pi_3_1_c` |

Open item for Konrad: Theorem 1.2 says "short exact sequence", but the displayed sequence has no "→ 0" at
the right, and the paper says the right map is not surjective for $n=2$. Only the left two places of the
sequence are used here. The 2-line as a family over $n$, the vanishing for $n\ge5$ and the 1-line refinement
of `rso_first_stem` (Theorem 1.1, target $\mathbf{kq}$) are still in the reader's findings, not in the atlas.

## Log, 2026-12-04 (Claude, technique summaries)

Each technique's `summary` was written from the passages at its citations' locators, read in these
versions: Morel's manuscript (A1TopologyLNM.pdf), Asok–Fasel arXiv 1204.0770v5 and 1209.5631v4,
Asok–Bachmann–Hopkins arXiv 2306.04631v3, Röndigs–Spitzweck–Østvær arXiv 1604.00365v2 and
2103.17116v1, Dugger–Isaksen arXiv 1603.09305v1. Quotations are two short phrases (Morel's "twisted
0-dimensional sphere", Asok–Fasel's "same" 24); everything else is paraphrase.

| Technique | Passages read |
|---|---|
| `unstable_connectivity` | Morel ms Intro Thm 18, Rem. 19; Thm 5.38 |
| `a1_hurewicz` | Morel ms Thms 5.35, 5.37; Intro pp. 13–14 |
| `contractions` | Morel ms Thm 5.13; Preliminaries after Thm 2.39 (definition of $M_{-1}$) |
| `milnor_witt_k_theory` | Morel ms Intro Def. 21 and the text around it |
| `a1_coverings` | Morel ms Intro Thm 27 and the paragraph before it |
| `hopf_fiber_sequences` | Morel ms Intro p. 18; Thm 6.29(2), Rem. 6.31 |
| `symplectic_fiber_sequences` | Asok–Fasel Duke Thm 2.1, Prop. 2.2, Thm 3.3 |
| `hermitian_k_theory` | Asok–Fasel Duke §4 (Def. 4.1, Karoubi periodicity, representability); RSØ 2019 §1.2; RSØ 2024 Thm 1.2 |
| `obstruction_theory` | Asok–Fasel JAMS §6 introduction, §6.1, Thm 6.1.1 |
| `p1_freudenthal` | ABH Thm 1, Rem. 2 |
| `motivic_ehp` | ABH proof of Thm 7.2.2 (p. 71), James model (p. 39); the EHP sequence itself is AWW 2017, not read |
| `slice_spectral_sequence` | RSØ 2019 §1.2 (pp. 2–3); RSØ 2024 Thm 5.7 |
| `motivic_j_homomorphism` | RSØ 2019 §1.2 (p. 2); Asok–Fasel JAMS Intro p. 4, §5 pp. 23–24 |
| `complex_realization` | Asok–Fasel Duke §7 first paragraph, Thm 7.4 |
| `real_realization` | Morel ms Intro Rem. 20; Dugger–Isaksen §1, §1.3. The functor $X\mapsto X(\mathbb{R})$ itself is not read at a locator (noted in the item). |

## Log, 2026-12-04 (Claude, numerology notes)

Notes (SPEC §13.7) written from these passages:

| Note | Passages read | Level |
|---|---|---|
| `image_of_j_orders` | Hatcher, *Vector Bundles and K-Theory* v2.2 (Nov 2017), Chapter 4 introduction (printed p. 107): the table of $a_n$, the two rules for its prime powers; Hatcher, *Algebraic Topology*, §4.2 pp. 386–387 (the rulers, Im J) | `citation_checked` |
| `bernoulli_denominators` | VBKT Theorem 4.7 (p. 112), Theorem 4.9 (p. 115), §4.1 first paragraph (p. 108: $a_n/2$ from the Chern character, $a_n$ with real K-theory) | `citation_checked` |
| `zeta_values_and_j` | Baez, *My favorite numbers: 24* (Rankin Lectures 2008), slides 3, 9, 14 | `unverified`: Euler's formula $\zeta(1-2n)=-\beta_{2n}/2n$ for all $n$ not read at a locator |

The atlas's own arithmetic, not in the sources: $264=2^3\cdot3\cdot11$; $|\pi^s_{15}|=960$ and $|\pi^s_{19}|=528$
are twice $a_4$, $a_5$; $a_n=2\cdot\mathrm{den}(\beta_{2n}/2n)$ checked against Hatcher's table for $n\le6$ (in Python).
Not used: This Week's Finds 197 (tmf and 24), whose statements Baez marks as recollection.

## Log, 2026-12-04 (Claude, interpretation notes)

Sources fetched with Konrad's consent the same day and read as text: Freed, *Bordism: Old and New*,
Lecture 5 (2012 course notes, 9 pp.); Mondal, arXiv 2503.11211v1; Isaksen–Wang–Xu arXiv 2001.04511v3
(already local). Hatcher's *Pictures of stable homotopy groups of spheres* was fetched too but says nothing
about framings, so it is not cited.

| Note | Passages read | Level |
|---|---|---|
| `framed_manifolds_and_lie_groups` | Freed L5 (5.23)–(5.24) p. 4; Prop. 5.55 p. 7; (5.56)–(5.59) p. 8 | `citation_checked` |
| `k3_and_twenty_four` | Freed L5 (5.60)–(5.63) pp. 8–9 | `citation_checked`; the pointer to the e-invariant is the atlas's |
| `arf_invariant_stems_1_2` | Mondal §4 pp. 17–18, §5 Thms 5.1–5.2 pp. 21–23; IWX Thm 1.5(3) p. 10, p. 2 (dimension 126) | `citation_checked`; Mondal's Thm 5.2 is misstated ("null cobordant"), its proof gives Arf = 1 |
| `exotic_spheres_and_zeta` | IWX Thm 1.5 and the values of $b_k$, pp. 9–10; Freed L5 p. 8 (J onto in stem 7) | `citation_checked` |

The atlas's own arithmetic: $b_2, b_3, b_4 = 28, 992, 8128$ recomputed from $\zeta(-3)=1/120$, $\zeta(-5)=-1/252$,
$\zeta(-7)=1/240$; $|\Theta_7|=28$ from Theorem 1.5(2) with $\pi^s_7=\operatorname{im}J$. Pontryagin's own papers and
Kervaire–Milnor's were not read; the notes rest on the expositions cited.

## Log, 2026-12-04 (Claude, new references, late night)

Each statement was read on the rendered PDF page at its locator, in the version named; the index translation was
checked against the conventions.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Belmont–Guillou–Isaksen (arXiv 2001.02251v1) | p. 1, §1 | $\pi^{\mathbb{R}}_{*,*}$ completed at 2 and $\eta$, $\pi^{C_2}_{*,*}$ the corresponding 2-complete groups; the map is equivariant Betti realization; indices $(s,w)$ as in Dugger–Isaksen | `bgi_iso`, `bgi_inj` |
| BGI v1 | Theorem 1.1 (p. 2) | realization $\pi^{\mathbb{R}}_{s,w}\to\pi^{C_2}_{s,w}$ iso for $2w-s<5$, $(s,w)\neq(0,2)$; injective for $2w-s=5$; supersedes Dugger–Isaksen | `bgi_iso`, `bgi_inj` |
| BGI v1 | Example 4.3 (pp. 8–9) | not an isomorphism at $(8k+1,4k+3)$, $k\ge1$: the range of Theorem 1.1(1) is sharp | `bgi_iso` (statement) |
| Röndigs, zeroth stems over the integers (arXiv 2610.03069v2) | p. 2, Notation; introduction | $\pi_{s+(w)}=\pi_{s+w,w}$, so its Milnor–Witt stem $s$ is the atlas's $m$; the picture of $\pi_{0+(\star)}\mathbb{1}_{\mathbb{Z}}$: $\mathbb{Z}\{[-1]^n\}$, $\mathbb{Z}\{1\}\oplus\mathbb{Z}\{h\}$, $\mathbb{Z}\{\eta^n\}$; $\pi_{s+(\star)}\mathbb{1}_{\mathbb{Z}}=0$ for $s<0$ | all `rondigs_*`, `motivic_stable_pi_0_0_spec_z` |
| Röndigs 2026 v2 | Example 2.3 (p. 4) | $K^{MW}_n(\mathbb{Z})$ infinite cyclic for $n\neq0$, generated by $[-1]^n$ ($n>0$), $\eta^{-n}$ ($n<0$); $K^{MW}_0(\mathbb{Z})\cong\mathrm{GW}(\mathbb{Z})\cong\mathbb{Z}\{1\}\oplus\mathbb{Z}\{\eta[-1]\}$ | `rondigs_spec_z_zero_line`, `motivic_stable_pi_0_0_spec_z` |
| Röndigs 2026 v2 | Theorem 5.1 and its proof (p. 17) | cofiber of $\mathbb{1}_S\to\mathbf{kq}_S$ 1-very effective and 2-connective over Dedekind bases; in the proof, Morel's theorem on the zeroth stem "also holds for fields of characteristic two" and $K^{MW}(F)\to\pi_0\mathbb{1}_F\to\pi_0\mathbf{kq}_F$ are isomorphisms | `rondigs_spec_z_vanishing`, `rondigs_char2_zero_line` (secondary for Morel) |
| Röndigs 2026 v2 | Theorem 5.2, Remark 5.3 (p. 18); Remark 5.4 (p. 19) | $R\in\{\mathbb{Z},\mathbb{Z}_{(p)}\}$: unit to $\mathbf{kq}_R$ iso on stems $s\le0$, onto for $s=1$; $\pi_{s+(\star)}\mathbb{1}_R=0$ for $s<0$; $\pi_{0+(\star)}\mathbb{1}_{\mathbb{Z}}$ is naive $K^{MW}(\mathbb{Z})$; the kernel on $s=1$ "requires more work"; $\pi_{0+(0)}\mathbb{1}_{\mathbb{Z}}\cong\mathbb{Z}\oplus\mathbb{Z}$ on $\langle1\rangle$, $h$ | `rondigs_spec_z_vanishing`, `rondigs_spec_z_zero_line`, `rondigs_spec_z_first_stem`, `motivic_stable_pi_0_0_spec_z` |
| Röndigs 2026 v2 | Theorem 5.8 and its proof (p. 20) | char 2: $\pi_1\mathbb{1}_F\to\pi_1\mathbf{kq}_F$ onto, kernel $K^M_{\star+2}/12$ generated by $\nu$ after inverting 2; the proof gives $\pi_{0+(\star-2)}H\mathbb{Z}_F/3$, i.e. $K^M_{2-n}/3$ in weight $n$ | `rondigs_char2_first_stem` |
| Ormsby–Röndigs–Østvær (arXiv 1704.04744v1) | p. 1, §1 | $\pi_{m+n\alpha}$ is $[\Sigma^{m+n\alpha}U_+,-]$ with $\Sigma^{m+n\alpha}=(S^1)^{\wedge m}\wedge(\mathbb{A}^1\smallsetminus0)^{\wedge n}$, so the atlas's $\pi_{m+n,n}$ | `oro_vanishing_nonreal`, `oro_vanishing_real` |
| ORØ v1 | Theorems 1.1, 1.3, 1.4 (pp. 2–3) | $\eta$-complete sphere: $\pi_{m+n\alpha}\hat{\mathbb{1}}[1/q]=0$ for $m<0$ or $m>0$, $m\equiv1,2\ (4)$, $2n>\max\{3m+5,4m\}$; for $F$ nonreal ($q>2$: perfect, finite cd) the same for $\pi_{m+n\alpha}\mathbb{1}[1/q]$ | `oro_vanishing_nonreal` |
| ORØ v1 | Theorem 1.5, Example 1.6 (p. 3); proof of 1.5 (pp. 10–11) | $F$ formally real, $m>0$: $\pi_{m+n\alpha}\mathbb{1}=0$ where $\pi_{m+n\alpha}\hat{\mathbb{1}}=0$ and $\pi^{top}_m\mathbb{1}[1/2]=0$; $\pi_{18+37\alpha}\mathbb{1}=0$ (Toda), $\pi_{61+123\alpha}\mathbb{1}=0$ (Ravenel) | `oro_vanishing_real` |
| Ormsby–Röndigs (arXiv 1906.11670v2) | Main Theorem (p. 2) | $k$ of finite cd, char $\neq2$, $-1$ a sum of four squares: $\pi_\star\eta^{-1}S\cong W(k)[\eta^{\pm1},\sigma,\mu]/(\sigma^2)$, so $W(k)$ for $m\ge0$, $m\equiv0,3\ (4)$, else $0$; intro: comparison with $S$ "for $2n\ge\max\{3m+5,4m\}$" | `or_eta_periodic_witt` |
| Ormsby–Röndigs v2 | Theorem 4.8, Corollary 4.9 (p. 12) | cd $k<\infty$ and $n\ge\max\{3m+5,4m\}$: $\pi_{m+n\alpha}S\cong\pi_{m+n\alpha}\eta^{-1}S$; with the other hypotheses $0$ for $m\equiv1,2$, $W(k)$ for $m\equiv0,3\ (4)$ | `or_eta_periodic_witt` |
| Röndigs, Moore spectra (arXiv 1910.00834v1) | §2 (p. 2) | $\pi_{s+(w)}=\pi_{s+w,w}$, $\pi_{s-(\star)}=\pi_{s+(-\star)}$; $K^M_\star=K^{MW}_\star/(\eta)$, $k^M=K^M/2$ | all `rondigs_second_stem*`, `motivic_stable_pi_1_0`, `motivic_stable_pi_2_1` |
| Röndigs 2019 v1 | Theorem 2.5 (p. 4); (2.3) and the paragraph around it (p. 5) | $\pi_{1-(\star)}f_1\mathbb{1}\cong K^{MW}_{2+\star}\{\nu\}\oplus K^{MW}\{\eta_{top}\}/(\eta\nu,2\eta_{top},\eta^2\eta_{top}-12\nu)$ ($e$ inverted); $\pi_{1+w,w}f_1\mathbb{1}\to\pi_{1+w,w}\mathbb{1}$ iso for $w>-2$; $0\to K^M_2/24\to\pi_{1,0}\mathbb{1}\to\mathbb{Z}/2\oplus K^M_1/2\to0$, split as abelian groups, not as $K^{MW}_0$-modules | `motivic_stable_pi_1_0` |
| Röndigs 2019 v1 | Theorem 2.7 (p. 5) | $K^{MW}_{4+\star}\{\nu^2\}/(\eta\nu^2,2\nu^2)\to\pi_{2-(\star)}\mathbb{1}$ injective, iso for $\star<-1$; $\pi_{2+w,w}\mathbb{1}=0$ for $w>4$; proof sketched, details deferred to RSØ | `rondigs_second_stem`, `rondigs_second_stem_vanishing`, `motivic_stable_pi_6_4` (added citation) |
| Röndigs 2019 v1 | Proposition 4.1 and its proof, Examples 4.3, 4.4 (p. 7) | $\pi_{2,1}\mathbb{1}\cong K^M_0\{\eta\eta_{top}\}/2\oplus K^M_1\{\nu\}/24$; $\pi_{4,2}\cong K^M_2\{\nu^2\}/2$; $\pi_{5,3}=h^{1,1}\{\nu^2\}$; $\pi_{6,4}=\mathbb{Z}/2$; over $\mathbb{R}$, $\pi_{4,2}\mathbb{1}_{\mathbb{R}}=h^{2,2}\{\nu^2\}$ with unique nonzero element $\rho^2\nu^2$ | `motivic_stable_pi_2_1`, `rondigs_second_stem` |
| Toda, *Composition Methods* (Annals of Math. Studies 49, 1962; scan of the reprint) | Ch. XIV, p. 186: notation and Table I | an integer $n$ is $\mathbb{Z}/n$, $\infty$ is $\mathbb{Z}$, $+$ the direct sum, $(2)^j$ is $(\mathbb{Z}/2)^j$; $\pi_{n+k}(S^n)$ for $k\le10$, $n=2..11$ and $n>k+1$; atlas cell $\pi_i(S^n)$ with $i=n+k$; "…" read as the row's stable value | `toda_1962_unstable_tables`; `toda_unstable_table` (all 49 cells with $n\ge2$ agree with Hatcher) |
| Toda 1962 | Ch. XIV, p. 187: Table II | $\pi_{n+k}(S^n)$ for $k=11..19$, $n=2..11$; the column $n=2$ agrees with $n=3$, $k-1$ (Hopf) | `toda_1962_unstable_tables` |
| Toda 1962 | Ch. XIV, p. 188: Table III | $\pi_{n+k}(S^n)$ for $k=11..19$, $n=12..20$ and $n>k+1$; the $\mathbb{Z}$ summand sits at $n=k+1$, $k$ odd | `toda_1962_unstable_tables` |
| Toda 1962 | Ch. XIV, p. 189: $G_k$ with generators | $G_k$ for $k\le19$, $k\ne4,5,12$, as sums of cyclic groups of prime-power order, with generators $\iota,\eta,\eta^2,\nu,\alpha_1,\dots$; agrees with Hatcher's table on every $k$ | `toda_stable_stems` (citation, cell notes) |
| Morel, *On the motivic $\pi_0$ of the sphere spectrum* (Kluwer 2004; scan) | Theorem 1.1.3 (p. 221) | $\pi_0(S^0)\cong\mathrm{GW}(k)$ for $k$ of characteristic $\neq2$ | `morel_stable_zero_line` (citation) |
| Morel 2004 | Theorems 6.2.1, 6.2.2 (p. 254) | $k$ perfect, char $\neq2$: $K^{MW}_*(k)\to[S^0,\mathbb{G}_m^{\wedge*}]$ iso of graded rings, $\mathrm{GW}(k)\to[S^0,S^0]$ iso of rings; $[S^0,\mathbb{G}_m^{\wedge n}]=\pi_{-n,-n}$ | `morel_stable_zero_line` (citation) |
| Morel 2004 | Corollary 6.4.1 (p. 257) | in $\Pi_*(k)$: $\underline{\pi}^{\mathbb{A}^1}_0(S^0)_*=\underline{K}^{MW}_*$ | `morel_stable_zero_line_sheaf` |

Not entered from Röndigs 2026: the results over $\mathbb{Z}_{(p)}$, $p>5$ (no such base), the $\eta$-inverted sphere
(Theorem 5.7, Corollary 5.5, Lemma 5.6; no $\eta$-periodic atlas), purity (Corollary 5.10), the statements about $\mathbf{kq}$
and $\mathbf{kw}$ alone (§4), and Remark 5.9 (an indication, not a theorem).

Not entered from ORØ: the $p$-local statements (Theorems 1.2, 1.4 second half, 1.5 second half: groups of $\mathbb{1}_{(p)}$,
not cells), the $\eta$-complete and $\eta$-periodic spheres (Theorems 1.1, 1.3 as such, Theorem 5.5 with its sketched
proof; no atlas for them), the positive-characteristic case of Theorem 1.4 (only after inverting $q$), and Questions
5.1, 5.3, 5.7 (questions, not conjectures). Remark 5.2 quotes RSØ's $\pi_{4,3}\mathbb{1}=0$, already in the atlas.

Not entered from Ormsby–Röndigs: the $\eta$-periodic sphere as such (Main Theorem, Theorems 2.x–4.7, Conjectures 4.10,
4.11: no $\eta$-periodic atlas), positive characteristic (the comparison inverts the characteristic), and the vanishing
for $m\equiv1,2$ as a separate rule (it lies inside `oro_vanishing_nonreal` on every base the atlas has).

Not entered from Röndigs 2019: Toda brackets (Proposition 4.1), the $\mathrm{GW}$-action (Lemma 2.6), $\pi_{1,0}\mathbf{KQ}$
(Proposition 2.4) and the Moore spectra themselves (§§3, 5, 6); $\pi_{4,2}\mathbb{1}_{\mathbb{R}}=\mathbb{Z}/2$ sits in the statement of
`rondigs_second_stem`, because an entry over ℝ cannot yet be compared with the family's $\KM_2/2$ (W066).

Not entered from Toda: the relations in secondary compositions defining $\bar\nu,\varepsilon,\mu,\dots$ (p. 189) and the
multiplicative structure of $G=\bigoplus G_k$ (the theorem after p. 189, not read), the generators of the unstable groups
(Chapters V–XIII, not read), and the cells $n=1$ or $k=0$, which Toda's tables do not contain. The cells beyond the printed
columns follow from Freudenthal (`freudenthal_iso`) and are not repeated.

Not entered from Morel 2004: the rational statement (Theorem 1.1.5, Theorem 5.2.2: rational stems are rational motivic
cohomology when $-1$ is a sum of squares; the atlas has no rational cells), Corollary 6.4.2 and Remark 6.4.4
($S^1$-spectra), Corollary 6.4.5 (cofibers of $\eta$ and $h$, and $\eta$ inverted; not read on the page image),
and Conjectures 1.1.4, 4.3.4, 6.4.3.

## Log, 2026-12-04 (Claude, Asok–Fasel–Williams, lane D)

Read as arXiv 1804.05030v2 (4 Jul 2019), on the rendered PDF pages 2–3 and 13–23. $S^{i+j\alpha}=S^i_s\wedge\mathbb{G}_m^{\wedge j}$ is the
atlas's $S^{i+j,j}$ and $\pi^{\mathbb{A}^1}_{i+j\alpha}$ its $\pi_{i+j,j}$ (checked against $S^{2+3\alpha}\simeq\mathbb{A}^3\smallsetminus0$, p. 16,
and Morel's $\pi_{5+j\alpha}(S^{5+6\alpha})\cong\KMW_{6-j}$, p. 18).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Fasel–Williams (arXiv 1804.05030v2) | Theorem 4 (p. 3) = Theorem 3.3.10(1) (p. 22) | char $\neq2,3$: $0\to\KM_5/24\xrightarrow{\nu_{3*}}\pi_4((\mathbb{P}^1)^{\wedge3})\to\GWsh^3_4\to0$ | `afw_pi_4_0_of_s_6_3` |
| AFW v2 | proof of Theorem 3.3.10, diagram (3.3.7) (p. 23) | after five contractions $\mathbb{Z}/24\to\pi_{4+5\alpha}(S^{3+3\alpha})\to0$, with $0$ in the place of $\GWsh^3_4$; the $\mathbb{Z}/24$ is generated by $\nu_3$ | `afw_pi_9_5_of_s_6_3` |
| AFW v2 | Theorem 3.3.10(2) and the last paragraph of its proof (pp. 22–23) | $n\geq4$: $\nu_{n*}$ factors through an injection $\KM_{n+2}/24\to\pi_{n+1}(S^{n+n\alpha})$; proof "left to the reader" | `afw_nu_kernel` |
| AFW v2 | Proposition 3.3.3 (p. 19); (3.3.2), Lemmas 3.3.1–3.3.5 (pp. 18–20) | char $\neq2$: $\pi_{4+6\alpha}(S^{3+3\alpha})=0$ | `afw_pi_10_6_of_s_6_3` |
| AFW v2 | Propositions 3.1.3, 3.1.4 (p. 15) | real realization: $[a]\mapsto0$ or $1$, $\langle a\rangle\mapsto\pm1$, $\eta\mapsto-2$; image of $\pi_{n-1+j\alpha}(S^{n-1+n\alpha})(\mathbb{R})\to\pi_{n-1}(S^{n-1})$ is everything for $0<j\leq n$ (for $j=n$ via the signature), $2^{j-n}\mathbb{Z}$ for $j>n$ (printed "$2^{n-j}$") | `afw_real_mw_line`, `pi_3_2_of_s_3_2_sections`, `pi_3_2_of_s_2_1` (implications) |
| AFW v2 | Proposition 3.2.1 (p. 17) | image of $\pi_{3+j\alpha}(S^{2+3\alpha})(\mathbb{R})\to\pi_3(S^2)$ is everything for $j<5$, $2^{j-5}\mathbb{Z}$ for $j\geq5$ (corrects AF15 Cor. 5.4.1) | `afw_real_a3_minus_0` |
| AFW v2 | p. 14, "Real realization of endomorphism rings"; Lemma 3.1.5 (p. 16) | the real realization functor (citing MV99 §3, DI04 §5.3), $\mathfrak{R}(S^{p+q\alpha})=S^p$; over separably closed $k$, $\ell\neq\operatorname{char}k$: $\mathrm{\acute Et}(S^{i+j\alpha})\cong(S^{i+j})^\wedge_\ell$ | maps `real_unstable`, `etale_unstable` (citations, see code requests) |

Not entered from Asok–Fasel–Williams: Theorems 3 / 3.3.11 and 2.3.8 and §2 (Suslin's conjecture in degree 5, the Suslin–Hurewicz
map and the sheaves $\mathbf{S}_n$ of $BGL_n$: not homotopy of spheres); Proposition 3.3.8 (superseded by Theorem 3.3.10(1));
the contractions $\pi_{4+j,j}(S^{6,3})$ for $1\le j\le4$ (would need the contraction of $\GWsh^3_4$, AF15 Proposition 3.4.3, not read;
in characteristic $0$ they are in `abh_first_stem_s3`); Remark 3.2.2 and the description of $\pi_3(\mathbb{A}^3\smallsetminus0)$ on
p. 17 (quoted from Asok–Fasel 2015, already in the atlas); Lemma 3.1.1 (Morel's Corollary 6.43, already in `morel_line`);
the images $2^{j-n}\mathbb{Z}$ and $2^{j-5}\mathbb{Z}$ for large $j$ (no map-rule property for "image of index $2^r$"; stated in the
rules' text); Remark 3.3.12 (degree 3, details left to the reader).

## Log, 2026-12-04 (Claude, the circle)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hatcher, *Algebraic Topology* (2002) | Proposition 4.1 and the paragraph after it (p. 342) | a covering projection induces isomorphisms on $\pi_n$ for $n\geq2$; hence $\pi_n(X)=0$ for $n\geq2$ when the universal cover is contractible, for example $X=S^1$ | `pi_i_s1_vanishing` |

## Log, 2026-12-04 (Claude, 𝔾ₘ and the simplicial circle)

Read in Morel's manuscript, the version with the atlas's "ms" numbering (Theorem 5.13, Remark 5.42, Corollary 5.43 as cited elsewhere), on the page images.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Morel, *A¹-algebraic topology over a field*, manuscript | Introduction, Remark 8 (p. 9) | (1) a sheaf of sets is A¹-invariant iff it is A¹-local as a space; (2) a sheaf of groups is strongly A¹-invariant iff its classifying space is A¹-local; (3) a sheaf of abelian groups is strictly A¹-invariant iff every K(M, n) is A¹-local | `a1_invariant_sheaves_are_local`, `simplicial_circle_higher_vanishing`, `simplicial_circle_contracted`, `gm_pi_0_0`, `gm_pi_1_1`, `gm_discrete_vanishing` |
| the same | §2.3, sequence (2.8) (p. 94) | for an abelian sheaf M and X smooth, M_{-1}(X) is the cokernel of the split injection M(X) → M(𝔾ₘ × X) | `simplicial_circle_contracted`, `gm_pi_1_1`, `gm_higher_contractions` |

The atlas's own steps, recorded in each item's verification note: S¹ₛ ≃ K(ℤ, 1) and ℤ is strictly A¹-invariant; 𝔾ₘ is A¹-invariant on smooth schemes; the units of 𝒪(X)[t, t⁻¹] for X smooth connected are u·tⁿ, so (𝔾ₘ)₋₁ = ℤ; the contraction of a constant sheaf is zero; a pointed map from a simplicially connected space to a discrete one is constant. The contraction isomorphism π_{s+b,b}(B) ≅ π_s(B)_{-b} is ms Theorem 5.13, already in the log.

## Log, 2026-12-04 (Claude, stable stems 20 and 21)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Isaksen–Wang–Xu, *Stable homotopy groups of spheres*, PNAS 117 (2020), arXiv 2001.04247v1 | Theorem 2.1 and Table 1, p. 3 | Table 1 gives π_k for k ≤ 90 in three columns; row 20: 8, 3, 0; row 21: 2², 0, 0 | `iwx_stable_stems_20_21` |

Bibliographic data checked against Crossref (DOI 10.1073/pnas.2012335117) on 2026-12-04. The first computations, Mimura–Toda 1963 (stem 20) and Mimura 1965 (stem 21), are named in the table's statement as original attributions and were not read.

## Log, 2026-12-04 (Claude, Cazanave, lane D)

Read as arXiv 0912.2227v2 (23 Dec 2009), rendered PDF pages 2, 9–10, 14–15.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Cazanave (arXiv 0912.2227v2) | Theorem 1.2 (p. 2) = Theorem 3.24 (p. 14); Proposition 3.25 (p. 15) | pointed naive homotopy classes $[\mathbb{P}^1,\mathbb{P}^1]^N$ form a monoid, and the canonical map to $[\mathbb{P}^1,\mathbb{P}^1]^{\mathbb{A}^1}$ is a group completion (a monoid morphism, proof in App. B) | `pi_2_1_of_s_2_1_sections` (citation), `pi_2_1_of_s_2_1_alg_closed` |
| Cazanave v2 | Theorem 3.7, Corollary 3.11 (pp. 9–10) | the Bézout invariants classify naive classes: $[\mathbb{P}^1,\mathbb{P}^1]^N\cong\coprod_n\mathrm{MW}^s_n(k)\times_{k^\times/k^{\times2}}k^\times$ | `pi_2_1_of_s_2_1_sections` (citation) |
| Cazanave v2 | Example 3.12(1) (p. 10) | $k$ algebraically closed: $[\mathbb{P}^1,\mathbb{P}^1]^N\cong\mathbb{N}\times k^\times$ by degree and resultant | `pi_2_1_of_s_2_1_alg_closed` |
| Cazanave v2 | Theorem 3.23 (p. 14) | quoting Morel: $[\mathbb{P}^1,\mathbb{P}^1]^{\mathbb{A}^1}\cong\mathrm{GW}(k)\times_{k^\times/k^{\times2}}k^\times$ (secondary; the atlas's value rests on Morel ms Thms 6.35, 6.36) | `pi_2_1_of_s_2_1_sections` (citation note) |

The atlas's own step: the group completion of $\mathbb{N}\times k^\times$ is $\mathbb{Z}\times k^\times$.

Not entered from Cazanave: Example 3.12(2) over $\mathbb{R}$ (the monoid $(\mathbb{N}\times\mathbb{N})\times\mathbb{R}^\times$ as printed ignores
the fibre-product condition of Corollary 3.11, so its group completion was not taken as the value); §4.1 (unpointed classes),
§4.2 (composition), §4.3 and Theorems 4.12, 4.14, Corollary 4.15 ($\mathbb{P}^1\to\mathbb{P}^d$, not a sphere), the appendices
(Hermite inequality, Hankel matrices), and Remark 3.26 (a question).

## Log, 2026-12-04 (Claude, Asok–Wickelgren–Williams, lane D)

Read as arXiv 1507.05152v2 (20 Aug 2016), on the rendered PDF pages 3, 23–24 and 45–52. Indexing as for Asok–Fasel–Williams:
$S^{i+j\alpha}$ is the atlas's $S^{i+j,j}$, $\pi_{i+j\alpha}$ its $\pi_{i+j,j}$ (checked on p. 46, $S^{2+3\alpha}$ for $\mathbb{A}^3\smallsetminus0$,
and p. 52, Morel's $\pi_{2n-1+j\alpha}S^{2n-1+2q\alpha}\cong(\KMW_{2q})_{-j}$).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Wickelgren–Williams (arXiv 1507.05152v2) | §5.2 opening (p. 46) | throughout §5.2, $k$ infinite perfect of characteristic $\neq2$ | all §5.2 items |
| AWW v2 | Lemma 5.2.2(1) and proof (p. 46) | $\pi_{3+j\alpha}(S^{2+3\alpha})\cong\W$ for $j\geq6$ | `aww_a3_witt_line` |
| AWW v2 | Theorem 3.2.1, Remark 3.2.3 (pp. 23–24) | EHP exact sequence $\pi_q(X)\to\pi_{q+1}(\Sigma X)\to\pi_{q+1}(\Sigma X^{\wedge2})\to\pi_{q-1}(X)$ for $X$ $\mathbb{A}^1$-$(n-1)$-connected, $n\geq2$; $J(X^{\wedge2})$ is $\mathbb{A}^1$-$(2n-1)$-connected | `aww_first_stem_s_j_3` |
| AWW v2 | Theorem 5.2.5 and proof (pp. 48–50) | char $0$, quadratically closed subfield, $j\geq3$: $0\to\mathbf{F}'_5\to\pi_{j+1}(S^{j+3\alpha})\to\GWsh^3_4\to0$, $\KM_5/24\twoheadrightarrow\mathbf{F}'_5$ (iso after 4 contractions), $\mathbb{Z}/24\cong\pi_{4+5\alpha}(S^{3+3\alpha})$; "the case $j\ge4$ will follow … [from] the $\mathbb{A}^1$-simplicial suspension theorem" | `aww_first_stem_s_j_3`, `aww_z24_line` |
| AWW v2 | Corollary 5.2.7 (p. 50); Theorem 4 (p. 3) | $\pi_{j+1+5\alpha}(S^{j+3\alpha})\cong\mathbb{Z}/24$ generated by $\Sigma^{j-2+\alpha}\nu$, $j\geq3$ (intro: "algebraically closed subfield", $i=j-3\geq0$) | `aww_z24_line` |
| AWW v2 | Conjecture 5.2.10, Remark 5.2.11 (p. 51) | conjectured exact $\KM_{n+2}/24\to\pi_n(S^{(n-1+i)+n\alpha})\to\GWsh^n_{n+1}$, $n\geq4$, $i\geq0$, onto after $(n-3)$, short exact after $n$ contractions | `aww_punctured_first_stem_conjecture` |
| AWW v2 | Theorem 5.3.1 (p. 52); Corollary 5.1.10 (p. 45) | $n>2$, $q\geq2$ even: $\pi_{2n-1+j\alpha}S^{n+q\alpha}\otimes\mathbb{Q}\twoheadrightarrow\KMW_{2q-j}\otimes\mathbb{Q}$, non-zero for $0\le j\le2q$ (not formally real) and all $j\geq0$ (formally real); the introduction's Theorem 3 prints "$j\le2n-1$" and "$n,q\ge2$" | `aww_rational_hopf`, `aww_rational_hopf_real` |

The atlas's own step: `aww_first_stem_s_j_3` combines the suspension isomorphism for $j\geq3$ (Theorem 3.2.1 with Remark 3.2.3, as in
the proof of Theorem 5.2.5) with Asok–Fasel–Williams' Theorem 3.3.10(1) at $j=3$, under AFW's hypotheses.

Not entered from Asok–Wickelgren–Williams: Proposition 5.2.3 ($\pi_{4+6\alpha}(S^{3+3\alpha})=0$ in characteristic $0$) and Theorem 5.2.9
($\nu_{n*}$ non-trivial), both subsumed by Asok–Fasel–Williams Proposition 3.3.3 and Theorem 3.3.10(2) (`afw_pi_10_6_of_s_6_3`,
`afw_nu_kernel`); the sequence (5.2.4) with $\mathbf{F}'_5$ itself (superseded at $j=3$ by AFW, so the atlas records $\KM_5/24$);
Theorem 4.4.1 / Theorem 2 (the class of $HP$ in $\mathrm{GW}(k)$: a map, not a cell); Theorems 1, 2.x, 3.2.1, 3.3.13, 4.2.1 as such
(the EHP sequence and its low-degree analysis: technique, no cell); Remark 5.2.8 (relations $\nu\eta=0$, $\eta^3\eta_s=0$); Lemma
5.2.2(2) (lifting of maps); Theorem 5.3.3 (motivic Eilenberg–MacLane spaces, not spheres); §5.1 (algebra of Milnor–Witt sheaves).

## Log, 2026-12-04 (Claude, Zargar, lane D)

Read as arXiv 1705.03575v3 (24 Aug 2017), on the rendered PDF pages 2–4, 9 and 13–14. Zargar's $S^{p,q}$ is
$(S^1)^{\wedge p}\wedge\mathbb{G}_m^{\wedge q}$ (p. 4), so his $\underline{\pi}_{p,q}$ is the atlas's $\pi_{p+q,q}$; in weight $0$ they agree.
His $p$ is the exponential characteristic.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Zargar (arXiv 1705.03575v3) | p. 4, notation | $S^{p,q}=(S^1)^{\wedge p}\wedge\mathbb{G}_m^{\wedge q}$ "instead of" the usual $(S^1)^{\wedge(p-q)}\wedge\mathbb{G}_m^{\wedge q}$; $\underline{\pi}_{p,q}(E)$ the sheaf of $[\Sigma^{p,q}\Sigma^\infty X_+,E]$ | `zargar_weight_zero_away_from_p` |
| Zargar v3 | Theorem 1.1 (p. 2) = Theorem 6.1 (p. 13) | $k$ algebraically closed of exponential characteristic $p$: $c[1/p]\colon\mathrm{SH}[1/p]\to\mathrm{SH}(k)[1/p]$ fully faithful | `zargar_weight_zero_away_from_p` |
| Zargar v3 | Theorem 6.2 (p. 13); proof of Theorem 6.1 (pp. 13–14) | for $\ell\neq p$, $\underline{\pi}_{*,0}(\mathbb{1}_k)(k)\otimes\mathbb{Z}_\ell\to\pi_*(\mathbb{S})\otimes\mathbb{Z}_\ell$ an isomorphism; hence $c[1/p]_*\colon[\Sigma^n\mathbb{S},\mathbb{S}][1/p]\to[\Sigma^n\mathbb{1}_k,\mathbb{1}_k][1/p]$ an isomorphism for every $n$ | `zargar_weight_zero_away_from_p` |
| Zargar v3 | Corollary 6.3 (p. 14) | $k$ algebraically closed, $n>0$: $\underline{\pi}_{n,0}(\mathbb{1}_k)(k)\otimes\mathbb{Q}=0$ | `zargar_weight_zero_away_from_p` (torsion, so the prime-to-$p$ part splits off) |
| Zargar v3 | Introduction (p. 2) | the isomorphism $\pi_n(\mathbb{S})[1/p]\to\underline{\pi}_{n,0}(\mathbb{1}_k)(k)[1/p]$ was first proved by Østvær–Wilson (his [24]; secondary, not read) | `zargar_weight_zero_away_from_p` (citation note) |
| Zargar v3 | Lemma 4.3 (p. 9) | $\mathrm{\acute Et}_\ell S^{p,q}\simeq K(\mathbb{Z}_\ell,1)^{\wedge p}\wedge K(T\mu_\ell,1)^{\wedge q}$, i.e. $(S^{p+q})^\wedge_\ell$ in his indexing; proof cited from Isaksen's Prop. 6.2 (secondary) | map `etale_unstable` (citation, see notes) |

The atlas's own step: a torsion abelian group $A$ with $A[1/p]\cong\pi^s_n[1/p]$ is $\pi^s_n[1/p]\oplus A_{(p)}$, so the prime-to-$p$
part of the classical stem is a direct summand of $\pi_{n,0}(\mathbb{1}_k)(k)$ for $n\geq1$.

Not entered from Zargar: Theorem 1.2 / 7.1 (generalized Suslin–Voevodsky, for effective torsion spectra: not the sphere), the
construction of the stable étale realization (§§3–4), the spectral-sequence comparisons of §§5–6 (Proposition 5.2, Lemmas 6.5–6.8:
tools), and full faithfulness on other spectra than the sphere (not a cell). Over a characteristic-$0$ algebraically closed field the
theorem is Levine's (`levine_weight_zero`), so no second entry was made there.

## Log, 2026-12-04 (Claude, Asok–Bachmann–Hopkins, Whitehead theorem, lane D)

Read as arXiv 2210.05933v3 (2 Apr 2024), on the rendered PDF pages 2–3 and 21–24. $S^{p,q}=S^{p-q}\wedge\mathbb{G}_m^{\wedge q}$ as in the
atlas (p. 3); $\Omega^{1,0}$ and $\Omega^{1,1}$ are $S^1$- and $\mathbb{G}_m$-loops (read off $\Sigma^{1,1}S^{2,1}=S^{3,2}$ and Theorem 6.4), so
$\pi_{a,b}(\Omega^{1,0}X)=\pi_{a+1,b}(X)$ and $\pi_{a,b}(\Omega^{1,1}X)=\pi_{a+1,b+1}(X)$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Bachmann–Hopkins, Whitehead (arXiv 2210.05933v3) | p. 3, Notation | $S^{p,q}:=S^{p-q}\wedge\mathbb{G}_m^{\wedge q}$ | all |
| ABH Whitehead v3 | Theorem 1 = Theorem 5.2 (p. 2) | $k$ perfect: a morphism of nilpotent motivic spaces that is an $S^1$-stable equivalence is an equivalence | technique `affine_grassmannians` |
| ABH Whitehead v3 | Theorem 6.4 (p. 21, quoting Bachmann 2019, Theorem 15); Theorem 6.5 (Mitchell, p. 21) | $\Omega^{1,1}G\cong\mathrm{Gr}_G$ for split reductive $G$; Schubert filtration $F_{2,r}$ of $\mathrm{Gr}_{\mathrm{SL}_2}$ with $F_{2,1}\cong\mathbb{P}^1$ and $F_{2,r}/F_{2,r-1}\simeq S^{2r,r}$ (characteristic $0$) | technique `affine_grassmannians` |
| ABH Whitehead v3 | Theorem 6.7 and its proof (p. 22) = Theorem 2 (p. 3) | characteristic $0$: (1) $\Sigma^\infty_{S^1}\psi$ an equivalence; (2) $\psi\colon\Omega^{1,0}\Sigma^{1,0}S^{2,1}\to\Omega^{1,1}\Sigma^{1,1}S^{2,1}$ an equivalence; (3) $S^{3,1}\to\Omega^{1,1}\mathrm{HP}^\infty$ an equivalence | `abh_pi_5_2_of_s_3_1_c`, `abh_pi_6_3_of_s_3_1_c`, technique `affine_grassmannians` |

The atlas's own step: applying $\pi_{4,2}$ and $\pi_{5,3}$ to the equivalence of Theorem 6.7(2) gives
$\pi_{5,2}(S^{3,1})\cong\pi_{5,3}(S^{3,2})$ and $\pi_{6,3}(S^{3,1})\cong\pi_{6,4}(S^{3,2})$; the values over $\mathbb{C}$ are those of
`pi_5_3_of_s_3_2_c`, `pi_6_4_of_s_3_2_c` (Asok–Fasel, Duke 2014, Thm 7.4, logged in the first seed).

Not entered from Asok–Bachmann–Hopkins (Whitehead): the weight-shifting isomorphism $\pi_{i,j}(S^{3,1})\cong\pi_{i,j+1}(S^{3,2})$,
$i-1\geq j\geq0$, as a rule (the rule kind `isomorphism` cannot shift indices; see notes); Proposition 6.8 and Corollary 6.10 (2-local
EHP-type fiber sequences $S^{2,1}\to\Omega^{1,0}S^{3,1}\to\Omega^{1,0}S^{5,2}$ and with $S^{3,i}\langle3\rangle$: no value); Proposition 6.2
($S^1$-stable equivalences via cdh descent, a tool); §§2–5 (connectivity, relative Hurewicz, central series, Moore–Postnikov factorizations:
foundations); Theorem 6.7(1) as such (an $S^1$-stable statement about $J(\mathbb{P}^1)$, not a cell).

| Levine, comparison of motivic and classical stable homotopy (arXiv 1201.0283v4) | Introduction, p. 2 (indexing) | $\Pi_{a,b}\mathcal{E}$ is $[\Sigma^a_{S^1}\Sigma^b_{\mathbb{G}_m}\Sigma^\infty_TU_+,\mathcal{E}]$, so $\Pi_{n,0}$ is the atlas's $\pi_{n,0}$ | all `levine_*` |
| Levine v4 | Theorem 1, Corollary 2 (p. 2) | $k$ algebraically closed, char 0: $c\colon\mathcal{SH}\to\mathcal{SH}(k)$ fully faithful; $c\colon\pi_n(\mathbb{S})\to\Pi_{n,0}\mathbb{S}_k(k)$ iso for all $n\in\mathbb{Z}$ | `levine_weight_zero`, `motivic_stable_pi_1_0_c` ($n=1$) |
| Levine v4 | Introduction p. 2 with footnote 1; Remark 2 (p. 2) | $c$ faithful for every field of characteristic 0 ("not hard to show"; footnote: Betti realization a left splitting if $k\subset\mathbb{C}$, else a limit argument); $c$ not full: $\pi_0(\mathbb{S})\to\Pi_{0,0}\mathbb{S}_k(k)=\mathrm{GW}(k)$ not onto unless every element is a square | `levine_weight_zero_faithful` |
| Levine v4 | Lemmas 6.5, 6.6, Theorem 6.7 and its proof (pp. 20–22) | $k$ algebraically closed, char 0, $\sigma\colon k\hookrightarrow\mathbb{C}$: $Re_*\colon\Pi_{n,0}(\mathbb{S}_k)(k)\to\pi_n(\mathbb{S})$ iso for all $n$; Theorem 1 follows by density and a limit over subfields | `levine_betti_weight_zero`, `levine_weight_zero` (proof), `motivic_stable_pi_1_0_c` |

Not entered from Levine: Theorem 3, Theorem 7.1 and Corollaries 5.12, 7.2 (Betti realization of torsion effective
spectra and mod-$N$ homotopy of suspension spectra: no cells of the sphere), Theorem 4 = Theorem 8.3 (the slice
spectral sequence's $E_2$ for $\Pi_{*,0}\mathbb{S}_k$ is the Adams–Novikov $E_2$ tensored with $\hat{\mathbb{Z}}(q)$; a statement
about spectral sequences, not values), the sketched proof of Voevodsky's Conjecture 8.1 on the slices of the sphere
(the paper calls it a sketch), and the connectivity statements of §4 (Morel's $\Pi_{a,b}\mathbb{S}_k=0$ for $a<0$, quoted;
already `motivic_stable_vanishing`).

| Burklund–Hahn–Senger, Galois reconstruction of Artin–Tate ℝ-motivic spectra (arXiv 2010.10325v2) | Notation 1.13, Example 1.14 (p. 6); Recollection 1.17 (p. 7); Summary 1.25(4) (p. 9) | $\mathbb{S}^{p,q,w}=(S^1)^{\otimes p-w}\otimes(S^{\mathbb{C}})^{\otimes q-w}\otimes(\mathbb{P}^1_{\mathbb{R}})^{\otimes w}$, $\mathbb{S}^{1,0,0}=S^1$, $\mathbb{S}^{0,1,1}=\mathbb{G}_m$; $\mathrm{Be}(\mathbb{S}^{p,q,w})=\mathbb{S}^{p+q\sigma}$; so $\pi^{\mathbb{R}}_{p,0,0}$ is the atlas's $\pi_{p,0}(\mathbb{1}_{\mathbb{R}})$ | `bhs_c2_weight_zero`, `motivic_stable_pi_0_0_r` |
| BHS v2 | Recollection 1.19, Theorem 1.20, Corollary 1.21 (pp. 7–8) | $\mathrm{Be}\circ c_{\mathbb{C}/\mathbb{R}}\simeq\mathrm{id}$; $c\colon\mathrm{Sp}\to\mathcal{SH}(\mathbb{C})^{\mathrm{A}}$ and $c_{\mathbb{C}/\mathbb{R}}\colon\mathrm{Sp}_{C_2}\to\mathcal{SH}(\mathbb{R})^{\mathrm{A}}$ equivalences ([Lev14, HO16, HO18]); $\pi_p\mathbb{S}\to\pi^{\mathbb{C}}_{p,0}\mathbb{S}\to\pi_p\mathbb{S}$ and $\pi^{C_2}_{p+q\sigma}\mathbb{S}\to\pi^{\mathbb{R}}_{p,q,0}\mathbb{S}\to\pi^{C_2}_{p+q\sigma}\mathbb{S}$ isomorphisms for all $p,q$ | `bhs_c2_weight_zero`, `motivic_stable_pi_1_0_r` (with Dugger–Isaksen Table 1, $(1,0)$) |
| BHS v2 | Remark 1.22 (p. 8) | $\pi^{\mathbb{R}}_{0,0,0}\mathbb{S}$ is the Burnside ring of $C_2$, $\mathbb{Z}\oplus\mathbb{Z}$ on $1$, $[C_2]$, $[C_2]^2=2[C_2]$; in Morel's terms generated by $1$, $\eta[-1]$ with $(\eta[-1])^2=-2\eta[-1]$; $\rho=-[-1]$, $\eta\rho=2-[C_2]$ | `motivic_stable_pi_0_0_r` |

Not entered from Burklund–Hahn–Senger: the complex half of Corollary 1.21 (Levine's theorem, entered from Levine 2014 itself,
package C-01); the groups $\pi^{\mathbb{R}}_{p,q,0}$ with $q\neq0$ (Artin spheres $S^{\mathbb{C}}$, not cells of the atlas); the
Galois reconstruction and deformation statements (Theorems 1.4, 4.3, 5.1, 6.3, 6.4, 8.1, 10.1, Corollaries 5.37, 7.1:
equivalences of categories, $p$-complete, Artin–Tate); the homotopy of $Ca$, $C\overline{\tau}$ and their localizations
(Corollary 1.27: not the sphere); the $\mathbb{R}$-motivic dual Steenrod algebra (Theorem 3.7); Theorem 1.1 (a summary of
cited results over $\mathbb{C}$ about $C\tau$, not read in their sources).

| Heller–Ormsby, the stable Galois correspondence for real closed fields (arXiv 1701.09099v1) | Notation (p. 2) | $S^{m+n\alpha}=(S^1)^{\wedge m}\wedge(\mathbb{A}^1\smallsetminus0)^{\wedge n}$, $S^{m+n\sigma}=(S^1)^{\wedge m}\wedge(S^\sigma)^{\wedge n}$, $\pi_{m+n\alpha}=[S^{m+n\alpha},-]$; so both are the atlas's cell $(s,w)=(m+n,n)$; $\mathrm{Re}^{C_2}_B$ extends $X\mapsto X(\mathbb{C})$ with conjugation | `heller_ormsby_iso`, `heller_ormsby_inj` |
| Heller–Ormsby v1 | Theorem 1.2 (p. 2) = Theorem 3.11 and its proof (pp. 6–7) | the integral map $\pi^{\mathbb{R}}_{m+n\alpha}(\mathbb{S}_{\mathbb{R}})\to\pi^{C_2}_{m+n\sigma}(\mathbb{S}_{C_2})$ is injective for $m=2n-6$, $n\ge0$, an isomorphism for $m\ge2n-5$, $n\ge0$ (arithmetic fracture square; Dugger–Isaksen at 2, odd-primary cobar comparison and Bachmann's $\eta$-periodic equivalence at odd $p$, rational plus part vanishes for $j>0$) | `heller_ormsby_iso`, `heller_ormsby_inj`, `motivic_stable_pi_2_1_r`, `motivic_stable_pi_3_1_r` (with Dugger–Isaksen Table 1) |
| Heller–Ormsby v1 | Remark 3.9 (p. 6) | Dugger–Isaksen's second range $m+n\le-1$ (2-complete) "doesn't extend to integral stems" | `heller_ormsby_iso` (statement) |
| Heller–Ormsby v1 | Theorem 1.1 (p. 1) = Corollary 4.2 with Proposition 4.1 and its proof (pp. 7–8) | $k$ real closed, $L=k[i]$: $c^*_{L/k}\colon\mathrm{SH}^{C_2}\to\mathrm{SH}_k$ fully faithful; the proof uses $\mathrm{Re}^{C_2}_B\colon[S^n,\mathbb{S}_{\mathbb{R}}]\to[S^n,\mathbb{S}_{C_2}]$ an isomorphism for all $n$ ($n<0$ both zero, $n\ge0$ Theorem 3.11) | not entered as a separate item (weight 0 is `bhs_c2_weight_zero`; notes) |

Not entered from Heller–Ormsby: the (2,η)-periodic equivalence (Theorem 2.1, Bachmann's) and the η-completed equivalence
(Proposition 2.3; no completed or periodic cells); Morel's ± splitting (Lemma 2.2); the $(p,\eta)$-complete and $p$-complete
ranges for odd $p$ (Theorem 3.8, Proposition 3.10: qualified by completion at a prime the condition depends on, and contained in
the integral range of Theorem 3.11 where it matters); the full faithfulness of $c^*_{L/k}$ for every real closed field
(Theorem 1.1: the atlas has no base "real closed field"; over ℝ in weight 0 it is `bhs_c2_weight_zero`, and the Artin-sphere
gradings $S^{m+nL}$ are not cells). The cells $(4,2)$ and $(5,3)$ of Theorem 3.11 are kept in the statement of
`heller_ormsby_iso` only (notes).

| Röndigs–Spitzweck–Østvær, the second stable homotopy groups of motivic spheres (arXiv 2103.17116v1) | Notation (p. 5) | $\pi_{s,w}\mathsf{E}=[\Sigma^{s,w}\mathbb{1},\mathsf{E}]$, $S^{s,t}=S^{s-t+(t)}$, $\mathbf{P}^1\simeq S^{2,1}$, $\mathbf{A}^1\smallsetminus0\simeq S^{1,1}$, $\pi_{s+(w)}:=\pi_{s+w,w}$; so $\pi_{2+(n)}$ is the atlas's $\pi_{n+2,n}$ | all items of this package |
| RSØ 2024 v1 | Theorem 1.2 and the paragraph after it (p. 4) | char 0, every $n$: $0\to H^{1-n,2-n}(F)/24\oplus K^M_{4-n}(F)/2\to\pi_{n+2,n}\mathbb{1}\to\pi_{n+2,n}\mathbf{kq}$ ($H$ integral motivic cohomology); $\pi_{n+2,n}\mathbb{1}=0$ for $n\ge5$, $\pi_{6,4}\mathbb{1}\cong\mathbb{Z}/2$; holds with $\mathbb{Z}[1/c]$-coefficients for $c\neq2$; $K^M_{4-n}/2$ generated by $\nu^2$; for $n=2$ the right map is not onto ($\pi_{4,2}\mathbb{1}$ torsion, $\pi_{4,2}\mathbf{kq}\cong\mathrm{KSp}_0=2\mathbb{Z}$) | `rso_second_stem_kernel`, `rondigs_second_stem` (added citation), `rondigs_second_stem_vanishing` (added citation) |
| RSØ 2024 v1 | Theorem 5.7 (p. 38) | char $\neq2$: $\pi_{n+2,n}\mathbb{1}\to\pi_{n+2,n}\mathbb{1}^\wedge_\eta$ an isomorphism for all $n$ | `rso_second_stem_kernel` (sketch) |
| RSØ 2024 v1 | Theorem 5.8 and its proof (pp. 38–39) | exp. char $c\neq2$: the kernel of $\pi_{2+(\star)}\mathbb{1}\to\pi_{2+(\star)}\mathbf{kq}$ is the $K^M$-module $k^M(4)\oplus(\pi_1\Sigma^{(2)}M\mathbb{Z})/24$ after inverting $c$, $k^M(4)$ generated by $\nu^2\in\pi_{2+(4)}\mathbb{1}$ | `rso_second_stem_kernel` |
| RSØ 2024 v1 | Lemma 5.9 and Remark 5.10 (pp. 39–40), with diagram (5.2) | over $\mathbb{C}$, complex Betti realization $\pi_{2+(n)}\mathbb{1}_{\mathbb{C}}\to\pi_{2+n}\mathbb{S}$ is an isomorphism for $-1\le n\le4$; $\nu^2\mapsto\nu_{\mathrm{top}}^2$; $\pi_{2+(2)}\mathbb{1}_{\mathbb{C}}=\pi_{2+(3)}\mathbb{1}_{\mathbb{C}}=0$; $\pi_{2+(3)}\mathbf{kq}=0$; $n=0$: injective into $\pi_{2+(0)}\mathbf{kq}_{\mathbb{C}}$ with image $h^{0,2}$; $n=-1$: one nonzero element $\eta_{\mathrm{top}}^2/\eta$ on the $E^1$-column, realization onto $\pi_1\mathbb{S}$ | `rso_betti_second_stem`, `motivic_stable_pi_1_m1_c`, `rondigs_second_stem` (statement), `rso_second_stem_kernel` (statement) |

Not entered from Röndigs–Spitzweck–Østvær 2024: Theorem 1.2 in positive characteristic (it holds with the characteristic
inverted; a family on perfect fields would generate a Lean statement without that hypothesis, and the cells it would fill
already hold Ormsby–Østvær's values); the weights $w\geq1$ of Theorem 1.2 as part of the new family (the atlas has the full
groups there, now with this paper as an added citation); the image of $\pi_{w+2,w}\mathbb{1}$ in $\pi_{w+2,w}\mathbf{kq}$ for
$w\le0$ (not determined in the paper); $\pi_{2,0}\mathbb{1}_{\mathbb{C}}$ as an entry (it is Levine's `levine_weight_zero`);
the cells $(4,2)$, $(5,3)$ over $\mathbb{C}$ (both $0$; kept in statements, see notes); Theorem 1.1 and Theorem 4.1 (the 1-line,
already in the atlas from RSØ 2019); the relations $\rho^2\nu^2=\eta_{\mathrm{top}}\nu$, $2\nu^2=0$, $\eta^2\eta_{\mathrm{top}}^2=0$
(Lemma 5.1, (5.1); relations, not values) and the $\mathbb{R}$-statements about $\pi_{-1,-2}$, $\pi_{-2,-3}$ (p. 3; first stem);
Lemmas 5.2–5.6 (the third stem of the $\eta$-completed sphere, not of $\mathbb{1}$); the slices of $\mathbf{kq}$ and of
$\mathbb{1}$ (§§2–3); the sentence on p. 4 that the product from the 1-line to the 2-line is not onto over $\mathbb{C}$, whose
"$\pi_{0,1}\mathbb{1}_{\mathbb{C}}=\mathbb{Z}/2$" reads as a misprint (as printed it is a group of negative Milnor–Witt stem, hence $0$).

## Log, 2026-12-04 (Claude, the base Spec ℤ_(p))

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Röndigs 2026 (arXiv 2610.03069v2) | Theorem 4.5 (p. 8) | $K^{MW}_\star(\mathbb{Z})\cong\pi_{0-(\star)}\mathbf{kq}_{\mathbb{Z}}$ as graded rings and $\pi_n\mathbf{kq}=0$ for $n<0$; the same for $\mathbb{Z}_{(p)}$, $p>5$ | `rondigs_z_p_vanishing` |
| the same | proof of Theorem 4.5 (p. 9) | for $w\le0$, $\pi_{0-(w)}\mathbf{kq}_R\cong\pi_{0-(w)}\mathbf{KQ}_R$, the Witt group for $w<0$ and the Grothendieck–Witt group for $w=0$; $K^{MW}_w(\mathbb{Z}_{(p)})$ represents the same group for $p>3$ (GSZ16, Theorem 5.4) | `rondigs_z_p_witt_line`, `motivic_stable_pi_0_0_spec_z_p` |
| the same | Theorem 5.2 (p. 18) | for $R=\mathbb{Z},\mathbb{Z}_{(p)}$ the unit $\mathbb{1}_R\to\mathbf{kq}_R$ is an isomorphism on $\pi_{s+(\star)}$ for $s\le0$ and surjective for $s=1$; $\pi_{s+(\star)}\mathbb{1}_R=0$ for $s<0$; $\pi_{0+(\star)}\mathbb{1}_{\mathbb{Z}_{(p)}}$ is the naive Milnor–Witt K-theory for $p>5$ | all items over `Spec_Z_p` |

The base is restricted to $p>5$ although Theorem 5.2 is stated for every $\mathbb{Z}_{(p)}$: its proof uses Theorem 4.5, proved for $p>5$. Index translation as for Spec ℤ: $\pi_{0+(w)}=\pi_{w,w}$ and $\pi_{0-(w)}=\pi_{-w,-w}$ (p. 2).

## Log, 2026-12-04 (Claude, Błaszczyk–Marzantowicz–Singh, lane D)

Read as arXiv 1704.01656v2 (5 Dec 2017), on the rendered PDF pages 1–5. Its homotopies are free (unbased); $d_H(X)$ is the
cellular dimension of $X^{(H)}$, equal to $\dim X^H/WH$. For the atlas's $S^V$, $V=(a-b)+b\sigma$: $d_{C_2}=a-b$ (the fixed
sphere $S^{a-b}$) and $d_e=a$ (the orbit space $S^V/C_2$); the target's fixed points are $S^{p-q}$, its underlying sphere $S^p$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Błaszczyk–Marzantowicz–Singh (arXiv 1704.01656v2) | §2.1 (p. 2) | finite $G$-complexes; $d_H(X)$ the cellular dimension of the $G$-complex $X^{(H)}$, equal to that of $X^H$ as a $WH$-complex | `c2_unstable_vanishing`, technique `equivariant_obstruction_theory` |
| BMS v2 | Theorem 3.1 (p. 3) | quoting tom Dieck II Prop. 3.15: $(X,A)$ relative $G$-complex, free on $X\smallsetminus A$, $Y$ $(n-1)$-connected and $n$-simple: maps from $A$ extend over the $n$-skeleton, homotopies over the $(n-1)$-skeleton | `c2_unstable_vanishing` |
| BMS v2 | Theorem 3.2(2) and its proof (pp. 3–4) | $X$ a finite $G$-complex, $Y^{(H)}\neq\emptyset$ for minimal orbit types, $Y^H$ $d_H(X)$-connected and $(d_H(X)+1)$-simple for every isotropy group $H$ of $X$: any two $G$-maps $X\to Y$ are $G$-homotopic; also formulated in tom Dieck, Chapter II | `c2_unstable_vanishing` |
| BMS v2 | Corollary 3.3 and its proof (p. 5) | the cellular dimension of $S(V)^{(H)}$ is $\dim S(V)^H/WH$; used there for unit spheres with $V^G=W^G=0$ | `c2_unstable_vanishing` (the computation of $d_H$) |

The atlas's own steps: the $C_2$-cell structure of $S^{(a-b)+b\sigma}$ ($d_{C_2}=a-b$, $d_e=a$), so the hypotheses of Theorem 3.2(2)
read $a-b\leq p-q-1$ and $a\leq p-1$, i.e. $m<0$ and $k<0$; and the passage from free to based classes (the base point's track is a
loop in $(S^W)^{C_2}$, which fixes the class of the constant map).

Not entered from Błaszczyk–Marzantowicz–Singh: Theorem 3.2(1) and Corollary 3.3(1) (existence of maps between unit spheres $S(V)\to S(W)$,
not a homotopy group), Corollary 3.3(2) (connected $G$), Theorem 1.1 (Borsuk–Ulam type necessity, quoted) and §4 (tori, Euler classes).

## Log, 2026-12-04 (Claude, Guillou–Isaksen, Bredon–Landweber region, lane D)

Read as arXiv 1907.01539v1 (2 Jul 2019), all 13 rendered PDF pages. $S^{n,k}$ has $k$ sign coordinates, so $\pi^{C_2}_{n,k}$ is the atlas's
$\pi^{C_2}_{s,w}$ with $(s,w)=(n,k)$, and coweight $s-w$ is the Milnor–Witt degree; all groups are 2-completed (§2 (5)).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Guillou–Isaksen (arXiv 1907.01539v1) | §1 (p. 1); §2 (pp. 2–3) | indexing $S^{n,k}$; $\phi\colon\pi^{C_2}_{k,k}\to\pi_0$; $\phi(\eta^5)=-32$ but $\phi(\pi^{C_2}_{5,5})=16\mathbb{Z}$; groups 2-completed; coweight $=s-w$ | note `bredon_landweber_coweight_zero` |
| GI v1 | Theorem 1.1 (p. 2) | $k=4j+\varepsilon\geq1$, $0\le\varepsilon\le3$: $\eta^k$ divisible by $\rho^{k-1}$ if $\varepsilon=0$, else by $\rho^{4j}$, and by no higher power | note |
| GI v1 | Corollary 1.2 (p. 2) | $k=8j+\varepsilon$: image of $\phi$ on $\pi^{C_2}_{k,k}$ generated by $2^{4j+1}$ ($\varepsilon=0$), $2^{4j+\varepsilon}$ ($1\le\varepsilon\le4$), $2^{4j+4}$ ($5\le\varepsilon\le7$); "a theorem of Landweber [L, Theorem 2.2], which was originally conjectured by Bredon [Br]" | note |
| GI v1 | proofs of Theorem 1.1 and Corollary 1.2 (p. 9) | $\phi(\rho)=1$, $\phi(\eta)=-2$; $\phi(\alpha)=0$ for $\alpha$ detected below the region | note |

The atlas's own steps: a nonzero subgroup of $\pi_0$ splits off, so each $\pi^{C_2}_{n,n}$, $n\geq1$, has a $\mathbb{Z}$ (2-completed:
$\mathbb{Z}_2^\wedge$) summand; $\eta^k=\rho^i\alpha$ places $\alpha$ in stem $k+i$ with $\phi(\alpha)=(-2)^k$. Both agree with Araki–Iriye's
values in coweight $0$ for $1\le n\le11$ (a $\mathbb{Z}$ in every column of Dugger–Isaksen's Table 1, row $0$).

Not entered from Guillou–Isaksen: the groups $\pi^{C_2}_{n,n}$ themselves beyond Araki–Iriye's range (only the Bredon–Landweber region is
determined; the classes below it, Figure 2, are left to future work, so a cell would be `?` with a bound, outside the atlas's grid
for $n\geq12$); Corollary 1.3 (2-divisibility of $\eta^k$), Proposition 6.2 (kernel of the underlying map is the image of $\rho$), Theorem 7.1 /
Table 3 (underlying images of single classes) and Theorem 7.2 (Mahowald invariants of $2^k$): statements about elements and maps, not
cells; Lemmas 3.x–4.x, Proposition 5.1 and Tables 1–2 (Bockstein and Adams spectral sequence data).

## Log, 2026-12-04 (Claude, Dugger–Isaksen Table 1 continued, lane D)

Read as arXiv 1603.09305v1 (30 Mar 2016), on the rendered PDF pages 1–3 and 9–10; Table 1 at 450 dpi (pdftoppm), column by column.
Indices as the atlas's: Table 1's columns are the stem $s$, its rows the Milnor–Witt degree $s-w$, so the entry in column $s$, row $m$
is the atlas's $\pi^{C_2}_{s,s-m}$. Check of the reading: every entry of rows $-3\ldots3$ in columns $-2\ldots6$ agrees with the
atlas's `araki_iriye_low_stems`.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Dugger–Isaksen (arXiv 1603.09305v1) | §1.2 (pp. 1–2) | $\pi_{p,q}=[S^{p,q},S^{0,0}]$, $S^{p,q}$ with $p-q$ trivial and $q$ sign coordinates; computed by Araki–Iriye for $p\le13$, "the calculations for $p=12$ and $p=13$ were announced without proof"; $\phi\colon\pi_{s,w}\to\pi_{s-w}$ split for $s\geq2w$ (Bredon) and "an isomorphism for $s<0$" (Araki–Iriye, Proposition 7.0) | `araki_iriye_more_stems`, `c2_stable_negative_vanishing` |
| DI v1 | §5 (p. 9) | Table 1 summarizes Araki–Iriye; $\infty=\mathbb{Z}$, $n=\mathbb{Z}/n$, $n\cdot m=\mathbb{Z}/n\oplus\mathbb{Z}/m$, $n^k=(\mathbb{Z}/n)^k$; $\pi_k$ a classical summand split by the fixed point map; red entries exceptions to periodicity, shading the range of Theorem 1.5 | `araki_iriye_more_stems` |
| DI v1 | Table 1 (p. 10), columns $7$–$11$, rows $-3$–$4$ (weight $\le10$), and columns $-2$–$6$, row $4$ | the 39 values of `araki_iriye_more_stems`; the zeros of rows $-1,-2,-3$ in columns $-1,-2$ | `araki_iriye_more_stems`, `c2_stable_negative_vanishing` |
| Hatcher, *Algebraic Topology* | Corollary 4.9 | $\pi_i(S^n)=0$ for $i<n$ (already logged) | `c2_stable_negative_vanishing` |

The atlas's own step: `c2_stable_negative_vanishing` composes the isomorphism $\phi$ for $s<0$ with $\pi^s_k=0$ for $k<0$.

Not entered from Dugger–Isaksen: the columns $s=12,13$ of Table 1 (announced without proof by Araki–Iriye); the entries outside the atlas's
grid ($s-w=5,6,7$, and weight $w>10$ in columns $8$–$11$: 52 cells, kept in the package notes for a wider grid); the periodicity and its
exceptions (§1.2, the red entries; Iriye's Table 2 not read); Corollary 1.7 and Example 1.6 (ℝ-motivic statements).

## Log, 2026-12-04 (Claude, the equivariant Freudenthal theorem, lane F)

Read: Yavuz's thesis as arXiv 2408.15891v1 (28 Aug 2024), rendered PDF pages 19 and 27–29 (printed pp. 14, 22–24); Szymik as
arXiv 2002.04880v1 (manuscript dated March 2007), rendered PDF pages 2–7. Indices: the atlas's $S^{p,q}$ is $S^{(p-q)+q\sigma}$, so
for $Y=S^{p,q}$ the source's $c^e(Y)=p-1$ and $c^{C_2}(Y)=p-q-1$ ($-1$ for $p=q$, as the source's convention for a non-connected
fixed set), and for $X=S^{a,b}$, $\dim X^e=a$, $\dim X^{C_2}=a-b$. Check of the translation: on 40 cells
both `c2_freudenthal_iso` (into `c2_stable`) and `c2_fixed_points_trivial_source` (into `classical_unstable`) are isomorphisms, and
the stable and classical values agree on all of them (W065 silent; nine are $\pi^s_0=\mathbb{Z}$, $\pi^s_1=\pi^s_2=\mathbb{Z}/2$
against Toda's $\pi_i(S^n)$, the rest identical, mostly zeros); on the diagonal cells $\pi^{C_2}_{p,q}(S^{p,q})$ the rule's range is $p-q\geq2$, $q\geq2$, which is Szymik's gap
hypothesis (fixed set of dimension $\geq2$, codimension $\geq2$) for $M=S^W$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Yavuz (arXiv 2408.15891v1) | Theorem 2.1.28 (p. 23) | quoting May 1996, Theorem IX.1.4: the unit $Y\to\Omega^V\Sigma^VY$ is $v$-connected if $v(H)\le2c^H(Y)+1$ for $V^H\ne0$ and $v(H)\le c^K(Y)$ for $K<H$, $V^K\ne V^H$; then $\Sigma^V\colon[X,Y]_G\to[\Sigma^VX,\Sigma^VY]_G$ (based classes) is onto if $\dim X^H\le v(H)$, bijective if $\dim X^H\le v(H)-1$, for all $H$ | `c2_freudenthal_iso`, `c2_freudenthal_edge`, technique `equivariant_freudenthal` |
| Yavuz v1 | Theorem 2.1.29 (pp. 23–24) | for $G=C_2$: $v(e)\le2c^e(Y)+1$ if $V\ne0$; $v(C_2)\le2c^{C_2}(Y)+1$ if $V^{C_2}\ne0$; $v(C_2)\le c^e(Y)$ if $V\ne V^{C_2}$ | same |
| Yavuz v1 | Definition 2.1.25, Examples 2.1.26 (p. 22) | dimension functions; $c^H(X)$ the connectivity of $X^H$, $-1$ if $X^H$ is non-empty and not path connected | same |
| Yavuz v1 | example after Theorem 2.1.29 (p. 24) | after May §11.2: for $V$ the sign representation and $n\ge3$, $[S^n,S^n]_G=\mathbb{Z}$ and $[\Sigma^VS^n,\Sigma^VS^n]_G=\mathbb{Z}^2$ (superscript 2 on the rendered page) | `c2_sign_suspended_self_maps` |
| Yavuz v1 | after Definition 2.1.4 (p. 14) | quoting Mandell–May 2002, Result 3.1.4: $(-)^G$ is right adjoint to the trivial action, $G\mathrm{Top}_*(\varepsilon^*K,X)\cong\mathrm{Top}_*(K,X^G)$ | `c2_fixed_points_trivial_source` |
| Szymik (arXiv 2002.04880v1) | §1, pp. 6–7 | after Hauschild: $[X,Y]^G\to[\Sigma^VX,\Sigma^VY]^G$ bijective for finite based $G$-CW-complexes if $\mathrm{conn}\,Y^H\ge\dim X^H/2$ when $V^H\ne0$ and $\mathrm{conn}\,Y^K\ge\dim X^H+1$ when $K<H$, $V^H\ne V^K$ (the same range as Yavuz's) | `c2_freudenthal_iso` (confirmation) |

The atlas's own steps: the connectivities and dimensions above; suspension by $\rho=1+\sigma$, $(a,b,p,q)\mapsto(a+2,b+1,p+2,q+1)$, keeps
the three inequalities, so every further $\rho$-suspension is bijective, and the stable group is the colimit along them (the multiples
of $\rho$ exhaust a complete universe); on the edge the first suspension is onto and the next ones bijective. The fixed point rule:
the adjunction applied to $K=S^a$ and $K=S^a\wedge[0,1]_+$.

Not entered from Yavuz: the rest of the thesis (orthogonal calculus for $C_2$, functors from representations to $C_2$-spaces; no
homotopy group of a sphere). Not entered from Szymik: Theorems 1–3 and Example 3 (maps from semi-free $W$-dimensional manifolds $M$ into
$S^W$, a stable problem; for $M=S^W$ they give $[S^W,S^W]^{G}$ free of rank 2 under the gap hypothesis, which the Freudenthal rule
already carries over from $\pi^{C_2}_{0,0}$; the passage from Szymik's unbased classes to based ones was not checked), §§2–8.

## Log, 2026-12-04 (Claude, fixed points below the underlying dimension, lane F)

Read: Błaszczyk–Marzantowicz–Singh as arXiv 1704.01656v2 (5 Dec 2017), rendered PDF pages 2–4 (the reference is D-06's); Yavuz as in
F-01 (p. 14). Indices: $X=S^{a,b}=S^{(a-b)+b\sigma}$ is the relative $C_2$-complex $(X,X^{C_2})=(S^{a,b},S^{a-b})$, free away from the
fixed sphere, with free cells of dimension at most $a$; the target $Y=S^{p,q}$ is $(p-1)$-connected and $p$-simple as a space, with
$Y^{C_2}=S^{p-q}$. Check of the translation: on 120 cells (80 with $b\geq1$) the new rule and F-01's `c2_freudenthal_iso` are both
isomorphisms, and the classical and stable values agree on all of them (W065 silent; compared cell by cell in the bundle); on the column $m=-1$ the rule gives the zeros of D-06's `c2_unstable_vanishing`.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Błaszczyk–Marzantowicz–Singh (arXiv 1704.01656v2) | Theorem 3.1 (p. 3) | quoting tom Dieck II Prop. 3.15: $n\ge1$, $(X,A)$ a relative $G$-complex with free action on $X\smallsetminus A$, $Y$ $(n-1)$-connected and $n$-simple: (1) every $G$-map $A\to Y$ extends over the $n$-skeleton; (2) if two $G$-maps on $A$ are $G$-homotopic, their extensions are $G$-homotopic on the $(n-1)$-skeleton by a homotopy extending the given one | `c2_fixed_points_below_underlying`, `c2_fixed_points_underlying_edge`, `c2_unstable_sign_target_vanishing` |
| BMS v2 | §2.1 (p. 2) | $G$-complexes, $k$-skeleta, cellular dimension | same |
| Yavuz (arXiv 2408.15891v1) | after Definition 2.1.4 (p. 14) | $G\mathrm{Top}_*(\varepsilon^*K,X)\cong\mathrm{Top}_*(K,X^G)$ (already logged under F-01) | `c2_unstable_sign_target_vanishing` |

The atlas's own steps: the relative cell structure of $(S^{a,b},S^{a-b})$; with $n=p$, Theorem 3.1(1) needs $a\le p$ (onto), and
3.1(2) needs $a\le p-1$ (one-to-one, based homotopies on $S^{a-b}$ extend because the base point lies in it); restriction to the
fixed sphere is the fixed point map; for $p=q$, $\pi_{a-b}(S^0)=0$ when $a-b\ge1$.

Nothing further entered from Błaszczyk–Marzantowicz–Singh beyond D-06's list.

## Log, 2026-12-04 (Claude, Asok–Bachmann–Hopkins: the P¹-Freudenthal range, lane E)

Read as arXiv 2306.04631v3 (23 Jan 2026), on the rendered PDF pages 3, 5, 8, 30–31, 67–68 and 70 (printed and PDF page
numbers agree). $S^{p,q}:=S^{p-q}\wedge\mathbb{G}_m^{\wedge q}$ as in the atlas (p. 5); $\Sigma^{p,q}$ is $S^{p,q}\wedge-$,
$\Omega^{p,q}=\underline{\mathrm{Map}}_*(S^{p,q},-)$, and $\mathrm{SH}(k)$ is $\mathrm{Spc}(k)_*$ with $S^{2,1}$ inverted, with
$\Sigma^\infty\dashv\Omega^\infty$ (p. 5).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Bachmann–Hopkins (arXiv 2306.04631v3) | Theorem 1 and Remark 2 (p. 3) | char $0$: for $\mathcal{X}\in O(S^{p,q})$, $p-q\geq2$, $q\geq2$, the fibre of $\mathcal{X}\to\Omega^{2,1}\Sigma^{2,1}\mathcal{X}$ lies in $O(S^{a,2q})$, $a=\min(2p-1,p+2q-1)$; char $p>0$ only after inverting $p$; $q\geq1$ would follow from unpublished results of Morel | `abh_p1_freudenthal_iso`, `abh_p1_freudenthal_edge` |
| ABH v3 | Theorem 6.3.1 (p. 67) | $k$ perfect of characteristic exponent $p$, $\mathcal{X}\in O(S^{m,n})$, $m-n\geq2$, $n\geq2$, $\pi_*(\mathcal{X})$ uniquely $p$-divisible: $\mathrm{fib}(s_{\mathcal{X}})\in O(S^{a,2n})$, $a=\min(2m-1,m+2n-1)$ | both rules (hypotheses) |
| ABH v3 | Theorem 6.3.3 (p. 67) and its proof (p. 68) | $\mathcal{X}\in O(S^{p,q})$, $p\geq q\geq2$, $p-q\geq2$: $\mathrm{fib}(\mathcal{X}\to\Omega^{2i,i}\Sigma^{2i,i}\mathcal{X})$ and $\mathrm{fib}(\mathcal{X}\to Q\mathcal{X})$ lie in $O(S^{a,2q})$, same $a$; "the second statement follows from the first" | both rules |
| ABH v3 | Remark 6.3.2 (p. 67) | without a hypothesis on the weight the theorem is false: $\pi_n(S^n)\to\pi_n(S^{n+1,1})$ is $\mathbb{Z}\to\GW$ | `abh_p1_freudenthal_iso` (statement) |
| ABH v3 | Lemma 3.1.19 (p. 30); Corollary 3.1.21 (p. 31) | a pointed connected $\mathcal{X}\in O(S^{p,q})$ is $(p-q-1)$-connected; $S^{p,q}$-null iff $\pi_i(\mathcal{X})_{-q}=0$ for $i\geq p-q$ | both rules |
| ABH v3 | 2.1.10 (p. 8) | for $\mathcal{X}$ pointed connected, $\pi_i(\Omega^{1,1}\mathcal{X})\cong\pi_i(\mathcal{X})_{-1}$ (quoting Morel's Theorem 6.13); contraction preserves exact sequences | both rules |
| ABH v3 | p. 3, before Theorem 1 | $O(A)$ contains $A\wedge X_+$ for $X$ smooth (so $S^{p,q}\in O(S^{p,q})$); $O(S^{n+1,0})$ is the class of $n$-connected spaces | both rules |
| ABH v3 | Theorem 7.2.1 (p. 70) | char $0$, $d\geq4$: $0\to\KM_{d+2-j}/24\to\pi_{d+j,j}(S^{2d-1,d})\to\GWsh^{d-j}_{d+1-j}$, proof "combine Theorem 6.2.1 with [RSØ19, Theorem 5.5]" | cross-check of the range: $m=1$ on $S^{2d-1,d}$ is inside it exactly for $d\geq4$ |

The atlas's own steps (in both rules' verification notes): for $X=S^{p,q}$, $s=p-q\geq2$, $q\geq2$, the fibre $F$ of
$X\to QX$ is connected ($X$ and $QX=\mathrm{colim}_i\,\Omega^{2i,i}\Sigma^{2i,i}X$ are simply connected) and lies in
$O(S^{c,2q})$, $c=\min(2p-1,p+2q-1)$, so it is $(c-2q-1)$-connected, $c-2q-1=\min(2s-2,\,p-2)$; by 2.1.10 so is every
$\Omega^{b,b}F$. The long exact sequence of $\Omega^{b,b}F\to\Omega^{b,b}X\to\Omega^{b,b}QX$ gives an isomorphism on
$\pi_{a,b}$ for $a-b\leq\min(2s-2,p-2)$ and an epimorphism one degree higher, and
$\pi_{a,b}(\Omega^\infty\Sigma^\infty S^{p,q})=\pi_{a-p,b-q}(\mathbb{1})$ by adjunction. In the atlas's coordinates
($s=p-q$, $w=q$, Milnor–Witt stem $m=(a-b)-s$): iso for $m\leq\min(s,w)-2$, onto for $m=\min(s,w)-1$. $Q$ is not
defined on the pages read; it is read as $\Omega^\infty\Sigma^\infty$. Theorem 6.3.3 does not repeat the field hypotheses
of Theorem 6.3.1; the rules take them from there (characteristic $0$, since the homotopy of a sphere is not uniquely
$p$-divisible).

Checked on the scratch bundle by hand (the validator's W065 compares only concrete sections): every cell in the new range
that already held a value agrees with its stable cell at sheaf level. On the edge, `aww_a3_witt_line` ($\W$ at
$\pi_{9,6}$, $\pi_{10,7}$ of $\mathbb{A}^3\smallsetminus0$) maps onto the stable $0$ of `rso_first_stem_vanishing`, and the
rational classes of `aww_rational_hopf` on $S^{8,4}$, $S^{10,6}$ sit exactly at the edge $m=3$, as Hopf's classes do
classically; neither is a conflict.

Not entered from Asok–Bachmann–Hopkins (P¹-stabilization): the positive-characteristic form of Theorems 1 and 6.3.1 (only
for uniquely $p$-divisible homotopy; spheres are not, and the atlas has no $p$-inverted cells); the weight $q=1$ (Remarks 2,
2.2.33, 6.3.2: conditional on unpublished results of Morel); the first statement of Theorem 6.3.3 as a rule between unstable
spheres ($\pi_{a,b}(S^{p,q})\cong\pi_{a+2i,b+i}(S^{p+2i,q+i})$: an isomorphism with shifted indices, which no rule kind can
hold; inside the range it follows from the stable rule); Proposition 4.3.3 (the weak-cellular form of Morel's
$S^1$-Freudenthal theorem, likewise shifted); Theorem 7.2.2(1) (an isomorphism between cells of two spheres; printed for
$d\geq0$ although $S^{2d-1,d}$ needs $d\geq1$) and (2) (the cokernel "$/h^{(1+(-1)^{d+1})/2}$" is ambiguous for $d$ even);
Theorems 3 / 7.1.1 (Murthy's conjecture: vector bundles, not cells); §§2–5 (foundations and tools).

## Log, 2026-12-04 (Claude, Morel: the twisted spheres $\mathbb{G}_m^{\wedge q}$, lane E)

Read in Morel, *$\mathbb{A}^1$-algebraic topology over a field* (the ms numbering of the local copy, printed page = PDF page), pages
9, 13, 85–86 and 195–196. $(\mathbb{G}_m)^{\wedge n}$ is the atlas's $S^{n,n}$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Morel 2012 (ms) | §2.3, the sentence before Lemma 2.36, and Lemma 2.36 (p. 85) | $(\mathbb{G}_m)^{\wedge n}$ is a priori the sheaf associated with $\Theta_n\colon X\mapsto(\mathcal{O}(X)^\times)^{\wedge n}$; $\Theta_n$ is already an unramified sheaf of pointed sets | both families |
| Morel 2012 (ms) | Remark 5.42 (p. 196) | for $n=0$, $S^n\wedge(\mathbb{G}_m)^{\wedge i}$ is just a smash power of $\mathbb{G}_m$, which is $\mathbb{A}^1$-invariant | both families |
| Morel 2012 (ms) | Introduction, Remark 8(1) (p. 9) | a sheaf of sets is $\mathbb{A}^1$-invariant if and only if it is $\mathbb{A}^1$-local as a space | both families |
| Morel 2012 (ms) | Introduction, Remark 20 (p. 13) | $(\mathbb{G}_m)^{\wedge n}$ is not $\mathbb{A}^1$-connected; a "twisted $0$-dimensional sphere" | `gm_smash_discrete_vanishing` (context) |

The atlas's own steps (stated in both families): $\Theta_q$ is $\mathbb{A}^1$-invariant (Morel says so in Remark 5.42), hence
$\mathbb{A}^1$-local and discrete as a space (Remark 8(1)); a pointed map from a simplicially connected
$S^s\wedge\mathbb{G}_m^{\wedge b}\wedge U_+$, $s\geq1$, into a discrete space is constant, so $\pi_{s+b,b}(S^{q,q})=0$; and over a
henselian local $U$ a pointed map $\mathbb{G}_m^{\wedge b}\wedge U_+\to\Theta_q$ is a $q$-tuple of units $u_i t^{n_i}$ of
$\mathcal{O}(U)[t_1^{\pm1},\dots,t_b^{\pm1}]$ that is the base point on every face $t_j=1$; a coordinate equal to $1$ on the face
$t_j=1$ is a power of $t_j$ alone, so a non-trivial class needs $b$ different coordinates, and $\pi_{b,b}(S^{q,q})$ is the
point for $b>q$. This is the argument the atlas already uses for $q=1$ (`gm_discrete_vanishing`, `gm_higher_contractions`).
Index check: $\pi_{a,b}(S^{q,q})$ with $s=a-b\geq1$ is the simplicial degree, so the vanishing family is
`source {a: s + b, b: b}`, target `{p: q, q: q}`; the cells with $a=b>q$ are the second family.

Not entered from Morel (twisted spheres): $\pi_{b,b}(\mathbb{G}_m^{\wedge q})$ for $0\leq b\leq q$. These are non-trivial sheaves of
pointed sets ($b=0$: $\mathbb{G}_m^{\wedge q}$ itself; $b=q$: they contain $\pm$ the class of the identity), and the atlas has no
symbol for them; `\GmSheaf` is an abelian sheaf, and the smash power is not a group for $q\geq2$.
## Log, 2026-12-04 (late night, Claude, ℓ-completion and the étale atlas)

Bousfield–Kan read as a DjVu scan of LNM 304 (1972 printing), text layer and page images; page numbers are the printed
ones. They write $\mathbb{Z}_p$ for $\mathbb{Z}/p$ and a doubly underlined $\mathbb{Z}_p$ for the $p$-adic integers;
$R_\infty X$ with $R=\mathbb{Z}/p$ is their $p$-completion. Asok–Fasel–Williams and Hatcher re-read at the locators below.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Bousfield–Kan, LNM 304 (scan) | Ch. VI, 5.1 Proposition, p. 183 | for $X$ pointed, connected, nilpotent and $R=\mathbb{Z}/p$: $R_\infty X$ is again so, and a split sequence $\mathrm{Ext}(\mathbb{Z}/p^\infty,\pi_nX)\to\pi_nR_\infty X\to\mathrm{Hom}(\mathbb{Z}/p^\infty,\pi_{n-1}X)$, $n\geq1$ | `bousfield_kan_completion` |
| Bousfield–Kan | Ch. VI, 5.2 Example, p. 183 | if moreover all $\pi_nX$ are finitely generated abelian: $\pi_nR_\infty X\cong\mathbb{Z}_p\otimes\pi_nX$; $\mathbb{Z}_p\otimes\mathbb{Z}=\mathbb{Z}_p$, $\mathbb{Z}_p\otimes\mathbb{Z}/p^j=\mathbb{Z}/p^j$, $\mathbb{Z}_p\otimes\mathbb{Z}/q^j=0$ for $q\neq p$ | `bousfield_kan_completion`, `etale_s1_aspherical` |
| Bousfield–Kan | Part I, §0, p. 3 | their $\mathbb{Z}/p$-completion and the $p$-profinite completion (Quillen, Sullivan) agree up to homotopy for spaces with $\mathbb{Z}/p$-homology of finite type, not in general | map `completion`, `bousfield_kan_completion` |
| AFW (arXiv 1804.05030v2) | Lemma 3.1.5 and its proof, p. 16 | over separably closed $k$ of characteristic $p\neq\ell$: $\mathrm{\acute Et}(S^{i+j\alpha})\cong(S^{i+j})^\wedge_\ell$; in the proof $\mathrm{\acute Et}(\mathbb{G}_m)\cong(S^1)^\wedge_\ell$, and the same for the simplicial circle | map `completion`, `bousfield_kan_completion`, `etale_s1_aspherical` |
| Hatcher (online edition) | Proposition 4.1 and the paragraph after it, pp. 342–343 | a covering induces isomorphisms on $\pi_n$ for $n\geq2$; hence $\pi_n(S^1)=0$ for $n\geq2$ | `etale_s1_aspherical` |

Drawn by the atlas (said in the items' sketches): spheres $S^n$, $n\geq1$, are connected, nilpotent ($S^1=K(\mathbb{Z},1)$
has abelian $\pi_1$; $S^n$ is simply connected for $n\geq2$) and have finitely generated homotopy groups and homology of
finite type, so 5.2 applies, and by §0 their completion is the $\ell$-profinite one there (which completion AFW use was
not checked beyond the notation $(-)^\wedge_\ell$). $\pi_0$ of the completion is trivial by 5.1.

## Log, 2026-12-04 (Claude, mistakes in the literature: the first erratum)

The erratum `aww_conjecture_5_2_10_subscript` (SPEC §13.14) rests on readings logged above; nothing new was read for it.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| AWW v2 | Conjecture 5.2.10 (p. 51), re-read on the page image (200 dpi) when the family was restricted to $i=0$ | the subscript is $\pi_n$ for all $i\geq0$, not $\pi_{n+i}$ | `aww_conjecture_5_2_10_subscript` |
| Morel ms | Intro, Thm 18; Thm 5.38 (as logged for `morel_vanishing`) | simplicially $n$-connected ⇒ $\mathbb{A}^1$-$n$-connected | `aww_conjecture_5_2_10_subscript` |
| Morel ms | Rem. 5.42 (as logged for `morel_line`) | $\pi_n(S^n\wedge\mathbb{G}_m^{\wedge i})\cong\KMW_i$ for $n\geq2$, $i\geq1$ | `aww_conjecture_5_2_10_subscript` |

The atlas's step: $S^{(n-1+i)+n\alpha}$ is $\mathbb{A}^1$-$(n-2+i)$-connected, so its $\pi_n$ is $\KMW_n$ for $i=1$ and $0$ for
$i\geq2$, and the conjecture read literally does not fit these groups (the incompatibility is the atlas's argument, worth an
expert's look); the two cells named are $\pi_{4,0}(S^{8,4})$ and $\pi_{4,0}(S^{9,4})$. That $\pi_{n+i}$ was meant is the
atlas's reading.

## Log, 2026-12-04 (Claude, Morel: contractions of $\pi_1(S^1\wedge\mathbb{G}_m^{\wedge i})$, lane E)

Read in Morel 2012 (ms numbering, local copy), pages 195–196, and in Asok–Bachmann–Hopkins (arXiv 2306.04631v3), page 8.
$S^1\wedge\mathbb{G}_m^{\wedge i}$ is the atlas's $S^{1+i,i}$; $\pi_{1+b,b}$ of it is the $b$-th contraction of its fundamental sheaf.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Morel 2012 (ms) | Theorem 5.40, Remarks 5.41–5.42 (pp. 195–196) | for $n=1$ there is only a canonical epimorphism $\pi^{\mathbb{A}^1}_1(S^1\wedge\mathbb{G}_m^{\wedge i})\to\KMW_i$, an isomorphism for $i\leq2$ (the cases treated earlier); for $i>2$ Morel does not know whether it is one | `pi1_s1_gm_contractions_open` |
| Morel 2012 (ms) | Theorem 5.13 (as quoted in the atlas's Morel entries) | $[S^n\wedge\mathbb{G}_m^{\wedge i},B]\cong\pi_n(B)_{-i}(k)$ | `pi1_s1_gm_contractions_open` (index) |
| ABH v3 | 2.1.10 (p. 8) | contraction is an exact endofunctor of strongly $\mathbb{A}^1$-invariant sheaves of groups (quoting Morel's Lemmas 2.32 and 7.33); $\pi_i(\Omega^{1,1}\mathcal{X})\cong\pi_i(\mathcal{X})_{-1}$ | `pi1_s1_gm_contractions_open` |

The atlas's own step: contracting the epimorphism $b$ times gives an epimorphism $\pi_{1+b,b}(S^{1+i,i})\twoheadrightarrow\KMW_{i-b}$
(with $\KMW_{i-b}=\W$ for $b>i$), so each cell is non-zero but not determined. Recorded as `open_unknown` with a
`surjects_onto` bound, beside the existing `pi1_s1_gm_open` at $b=0$. Morel's Lemma 7.33 itself was not read; the exactness is
taken from ABH 2.1.10, which states it.

Not entered from Morel (Remark 5.42): the cases $i\leq2$ (already in the atlas through the Morel line); the general statement
for $n\geq2$ (Theorem 5.40, already `morel_line`). No later value for $i\geq3$ was found in the sources read for this package.

## Log, 2026-12-04 (Claude, Asok–Bachmann–Hopkins with Asok–Wickelgren–Williams: the first stem of $S^{s+d,d}$, $s\geq4$, lane E)

Read as ABH arXiv 2306.04631v3 (23 Jan 2026), page 70, and AWW arXiv 1507.05152v2 (20 Aug 2016), pages 23–24. ABH write
$S^{p,q}$ as the atlas does; $\pi_{4+r,r}(S^{3+d,d})$ is the first Milnor–Witt stem ($m=1$) of $S^{3+d,d}$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Bachmann–Hopkins (arXiv 2306.04631v3) | Theorem 7.2.2(3) (p. 70) | $k$ of characteristic $0$, $d\geq2$: exact $0\to\KM_{d+2-r}/24\to\pi_{4+r,r}(S^{3+d,d})\to\GWsh^{d-r}_{d+1-r}$, the right map onto for $r\geq d-3$ | `abh_first_stem_suspended` |
| Asok–Wickelgren–Williams (arXiv 1507.05152v2) | Theorem 3.2.1 and Remark 3.2.3 (pp. 23–24) | for $X$ $\mathbb{A}^1$-$(n-1)$-connected, $n\geq2$, the simplicial EHP sequence $\pi_q(X)\to\pi_{q+1}(\Sigma X)\to\pi_{q+1}(\Sigma X^{\wedge2})\to\pi_{q-1}(X)$; $J(X^{\wedge2})$ is $\mathbb{A}^1$-$(2n-1)$-connected | `abh_first_stem_suspended` |

The atlas's own steps: $X=S^{n+d,d}$ is $\mathbb{A}^1$-$(n-1)$-connected, so by the EHP sequence the simplicial suspension
$\pi_i(X)\to\pi_{i+1}(\Sigma X)$ is an isomorphism for $i\leq2n-2$; the first stem is $i=n+1$, inside for $n\geq3$; contracting
$r$ times keeps it an isomorphism (exactness of contraction, ABH 2.1.10). Iterating from $n=3$ carries Theorem 7.2.2(3) to every
$s\geq4$, as AWW do for $d=3$ in the proof of their Theorem 5.2.5. Index check: $S^{3+d,d}$ suspended $s-3$ times is $S^{s+d,d}$,
the cell $\pi_{4+r,r}$ becomes $\pi_{s+1+r,r}$, $m=(s+1)-s=1$. Only $r\geq d-3$ (onto, so short exact) and $r\leq d+2$ (where
$\KM_{d+2-r}$ has non-negative weight) are entered.

Cross-checks on the scratch bundle (all cells where another candidate exists, 88): the family agrees with
`aww_first_stem_s_j_3` ($d=3$, $r=0$) and with `abh_first_stem_punctured` on $S^{2d-1,d}$ ($s=d-1\geq4$) verbatim. At $r=d+2$
it gives $\KM_0/24\mathbin{.}\GWsh^{-2}_{-1}$ against $\mathbb{Z}/24$ of `aww_z24_line`, consistent since
$\GWsh^{-2}_{-1}=\W^{-1}=0$. Where E-01 transports the stable first stem it gives
$\KM_1/24\mathbin{.}\GWsh^{-1}_0$ against $\mathbb{Z}/2\oplus\KM_1/24$ ($\mathrm{GW}^{[3]}_0(k)=\mathbb{Z}/2$) and
$\KM_2/24\mathbin{.}\GWsh^{0}_1$ against $\KM_2/24\oplus\mathbb{Z}/2\oplus\KM_1/2$ ($\mathrm{KO}_1(k)=\mathbb{Z}/2\oplus k^\times/2$):
consistent, the stable side also shows the extension splitting on sections. These identifications of Grothendieck–Witt groups
of a field are the atlas's (standard) steps; no disagreement found.

Not entered from Asok–Bachmann–Hopkins §7.2: the cells $r<d-3$ (the right map is not known to be onto there); Theorem 7.2.2(1)
and (2) (see E-01); Theorem 7.2.1 (already in the atlas as `abh_first_stem_punctured`).


## Log, 2026-12-04 (Claude, a correction to Asok–Wickelgren–Williams's conjecture)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| AWW (arXiv 1507.05152v2) | Conjecture 5.2.10, p. 51 (re-read on the page image, 200 dpi) | for $n\geq4$ and $i\geq0$ an exact sequence $\KM_{n+2}/24\to\pi_n(S^{(n-1+i)+n\alpha})\to\GWsh^n_{n+1}$; the subscript is $n$, not $n+i$ | `aww_punctured_first_stem_conjecture` |

The atlas's step: $S^{(n-1+i)+n\alpha}$ is $(n-2+i)$-connected, so for $i=1$ its $\pi_n$ is $\KMW_{n}$ (`morel_line`) and for
$i\geq2$ it is $0$ (`morel_vanishing`); read literally the conjecture is false there. The family now covers $i=0$ only; that
$\pi_{n+i}$ was meant is the atlas's guess, stated as such in the item.

## Log, 2026-12-04 (Claude, lane G: Ananyevskiy–Levine–Panin, the η-inverted sphere rationally)

Read in arXiv 1504.04860v1 (19 Apr 2015, the only version); pp. 2 and 10 on page images (130 dpi), p. 9 in the text
layer (LaTeX, clean).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Ananyevskiy–Levine–Panin (v1) | Introduction, Theorem and Remark, p. 2 | $\pi_n(\mathbb{S}^-_k)_*$ torsion for $n>0$; with Cisinski–Déglise, $\pi_n(\mathbb{S}_k)_q:=\pi_{n+q,q}(\mathbb{S}_k)$ torsion for $n>0$, $q\ge0$; $\mathbb{S}_k[1/2]=\mathbb{S}^+\oplus\mathbb{S}^-$, $\mathbb{S}^-=\mathbb{S}_k[1/2,\eta^{-1}]$, $\mathbb{S}^+_{\mathbb{Q}}$ rational motivic cohomology | note `motivic_serre_finiteness` |
| ALP (v1) | Theorem 5, p. 9 | $\mathbb{S}[\eta^{-1}]_{\mathbb{Q}}\to EM(W_{\mathbb{Q}})$ is an isomorphism | same |
| ALP (v1) | Theorem 6 and proof, Remark 5, pp. 9–10 | $\pi_{a,b}(\mathbb{S}^-_k)$ torsion for $a\ne b$; $\pi_n(\mathbb{S}_k)_q$ torsion for $n\ne0$, $q\ge0$; for $0>a>b$, $\pi_{a,b}(\mathbb{S}_k)_{\mathbb{Q}}=H^{-a}(-,\mathbb{Q}(-b))$, nonzero for $k$ of characteristic $0$; $\pi_{a,b}(\mathbb{S}_k)=0$ for $a<b$ (Morel) | same |

Not entered: the rational η-inverted values themselves ($\pi_{a,b}(\mathbb{1}[\eta^{-1}])_{\mathbb{Q}}=0$ for $a\ne b$,
$W_{\mathbb{Q}}$ for $a=b$): no localization marker for η-inversion or rationalization exists (see notes.md).

## Log, 2026-12-04 (Claude, lane G: Röndigs, the η-inverted sphere)

Read in arXiv 1602.08798v3 (9 Jan 2018), pp. 1–2 on page images (130 dpi); bibliography in the text layer.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Röndigs (arXiv 1602.08798v3) | Theorem 1.1, p. 1 | $F$ a field of characteristic $\neq2$: $\pi_{n+1,n}\mathbb{1}[1/\eta]=\pi_{n+2,n}\mathbb{1}[1/\eta]=0$ for every integer $n$ | note `eta_inverted_sphere` |
| Röndigs (v3) | Introduction, pp. 1–2 | the vanishing enters the first-line computation of [31] = Röndigs–Spitzweck–Østvær, arXiv 1604.00365; Morel's zero line implies $\pi_{n,n}\mathbb{1}[1/\eta]\cong W(F)$ for every $n$; Guillou–Isaksen [10], [11] compute $\pi_{n+k,n}\mathbb{1}^\wedge_2[1/\eta]$ over $\mathbb{C}$, $\mathbb{R}$, which implies "$\pi_{n+3,n}\mathbb{1}^\wedge_2$" nontrivial there (printed without $[1/\eta]$) | same |

Not entered: the η-inverted groups as cell values (no marker for η-inversion; see notes.md).

## Log, 2026-12-04 (Claude, lane G: Asok–Fasel, Oberwolfach report 2013)

Read in the authors' four-page manuscript "Oberwolfach Report: June 2013" (local copy from the papers folder; pdfTeX);
pp. 2–3 on the 300 dpi page images, p. 1 (setting) in the text layer.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Fasel OWR 2013 | p. 1, first paragraph | $k$ perfect, characteristic $\neq2$; aim: a conjectural description of $\pi_n(\mathbb{A}^n\smallsetminus0)$, $n\ge4$ | `aww_punctured_first_stem_conjecture` (statement) |
| Asok–Fasel OWR 2013 | Proposition 2 and Theorem 3, p. 2 | the degree map $s_{n*}\colon\pi_n(\mathbb{A}^n\smallsetminus0)\to\mathbf{GW}^n_{n+1}$ (Suslin matrices) is not onto for $n\ge4$, onto after $(n-3)$-fold and split onto after $n$-fold contraction (announced, no proof) | same (citation, "announced without proof") |
| Asok–Fasel OWR 2013 | Proposition 6, Conjecture 7, p. 3 | $\mathbf{K}^{MW}_{n+2}\to\pi_n(\mathbb{A}^n\smallsetminus0)\to\mathbf{GW}^n_{n+1}$ is zero ($n\ge4$); conjecture: $\mathbf{K}^M_{n+2}/24\to\pi_n(\mathbb{A}^n\smallsetminus0)\to\mathbf{GW}^n_{n+1}$ exact, short exact after $n$-fold contraction | same (citation: the original conjecture for $i=0$) |
| Asok–Fasel OWR 2013 | Remark 8, p. 3 | the conjecture stabilizes to Morel's conjecture on the stable $\pi_1$; the stable one does not imply the unstable one | not used (context) |

$\mathbf{K}^M$ (not $\mathbf{K}^{MW}$) in Conjecture 7 checked on the page image.

## Log, 2026-12-04 (Claude, stable connectivity over finite fields)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Druzhinin 2019 (arXiv 1911.05014v3) | Theorem 1, Remark 2 (p. 2) | Morel's Theorem 6.1.8 (K-Theory 2005) over an arbitrary base field: connective $S^1$-spectra stay connective after $\mathbb{A}^1$-localization; hence the sheaves $\pi^{\mathbb{P}^1}_{i+j,j}(X)$ vanish for $i<0$, $X$ smooth | `motivic_stable_vanishing` |
| the same | §1.1 (p. 1), §1.4 (p. 3) | Morel's Trieste notes give an argument over perfect fields, Morel 2005 one over infinite fields via Gabber's presentation lemma; Hogadi–Kulkarni's lemma over finite fields makes the second cover every field | `motivic_stable_vanishing` |
| the same | Theorem 7 (p. 8) | for $S$ of Krull dimension $d$, $U$ essentially smooth henselian local, $F$ connective: $[U,F\wedge S^i]=0$ in $\mathcal{SH}^{S^1}(S)$ and $\mathcal{SH}(S)$ for $i>d$; no hypothesis on residue fields ($d=0$: any field) | `motivic_stable_vanishing` |
| Hogadi–Kulkarni (arXiv 1612.09393v3) | Theorem 1.1 (p. 1); Introduction (p. 1) | Gabber's presentation lemma for a smooth variety over a finite field; the published proof had covered infinite fields only. The paper states no connectivity consequence | `motivic_stable_vanishing` |
| Wilson–Østvær (arXiv 1601.06398v2) | Remark 1.4 (p. 3); §2.4 (p. 8) | the published proof (they cite Morel 2012) holds for infinite fields; Panin's finite-field argument is private, so they assume connectivity over $\mathbb{F}_q$ (2017; predates Druzhinin, does not cite Hogadi–Kulkarni) | context only |

Not read: Morel 2005 (K-Theory 35, Theorem 6.1.8) and Morel 2004 (ICTP Trieste notes, Theorems 4.2.10, 5.2.3); neither is on
arXiv. Their hypotheses are taken from Druzhinin's account (and Schmidt–Strunk, arXiv 1602.08356v3, Theorem 4.2, p. 17, which
quotes Theorem 6.1.8 for "the spectrum of a field"). Morel 2012 (manuscript, read from the project's cached copy), footnote 2
(ms p. 10): the presentation lemma was proven in the literature only for $k$ infinite; Gabber's finite-field proof was a
private communication.

## Log, 2026-12-04 (Claude, display windows widened)

Nothing read: the display windows of the classical stable, classical unstable and motivic stable atlases were widened
(Konrad's decision of 2026-12-04), so that the values of the next literature packages lie inside them. No value changed.

## Log, 2026-12-04 (Claude, Hu–Kriz–Ormsby, convergence of the motivic Adams spectral sequence, lane C)

Read as the published version, J. K-Theory 7 (2011) 573–596, doi 10.1017/is011003012jkt150 (24 pages; local PDF of the
literature cache), pp. 573–578 in full and the proofs of Lemmas 20–21 and Theorem 1 (pp. 592–594). Indexing: $S^1=S^{(1,0)}$,
$S^\alpha=S^{(1,1)}$, $\pi_{k+\ell\alpha}=\pi_{(k+\ell,\ell)}$ (pp. 573–574), the atlas's $\pi_{s,w}$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hu–Kriz–Ormsby, J. K-Theory 7 (2011) | §1, p. 573 | their earlier paper [9] proved convergence over an algebraically closed field of characteristic 0 "to the homotopy groups of the 2-completion of X" | `HuKrizOrmsby2011` (note); C-06/C-07 table (merger) |
| HKO 2011 | p. 574, before Theorem 1 | $X^{Ad}$ = realization of $X\wedge H\mathbb{Z}/p^{\wedge n}$, Bousfield's $H\mathbb{Z}/p$-nilpotent completion; $X^\wedge_p=L_{M\mathbb{Z}/p}X\simeq\operatorname{holim}X/p^n$ with $0\to\mathrm{Ext}^1(\mathbb{Z}/p^\infty,\pi_*X)\to\pi_*(X^\wedge_p)\to\mathrm{Hom}(\mathbb{Z}/p^\infty,\pi_{*-1}X)\to0$ (2); $X^\wedge_{p,\eta}=\operatorname{holim}X/(p^n,\eta^n)$ | `HuKrizOrmsby2011` (note) |
| HKO 2011 | Theorem 1, p. 574 | $F$ of characteristic 0, $X$ a cell spectrum of finite type: $X\to X^{Ad}$ is a completion at $p,\eta$; it is a completion at $p$ when $p>2$, $\mathrm{cd}_p(F)<\infty$ and $-1$ a sum of squares, or $p=2$ and $\mathrm{cd}_2(F[i])<\infty$ | `HuKrizOrmsby2011`, `bgi_iso`, `bgi_inj`; C-06/C-07 table and technique (merger) |
| HKO 2011 | Proposition 2 and the paragraph after it, p. 575 | $\mathrm{cd}_2(F[i])<\infty$ iff multiplication by $[-1]$ on $H^n(F;\mathbb{Z}/2)$ is eventually an isomorphism; fields of finite transcendence degree, local fields, number fields and $\mathbb{R}$ are covered for $p=2$ | `bgi_iso`, `bgi_inj` |
| HKO 2011 | Corollary 3 and proof, p. 575 | the motivic Adams spectral sequence, $E_2=\mathrm{Cotor}$ over the dual Steenrod algebra, converges strongly to the homotopy groups of the respective completion | technique `motivic_adams_spectral_sequence` (merger) |
| HKO 2011 | Comments 1–2, pp. 575–576 | in degrees $n\alpha$, $n>0$, $\pi_{n\alpha}(S)=W$ and completion at $2,\eta$ completes $W$ at its augmentation ideal, which in general differs from completion at 2 (example $\mathbb{Q}(x_1,x_2,\dots)[i]$), so Theorem 1's second statement needs (4); for $p>2$ completion at $\eta$ is needed whenever $F$ has a real ordering; the Adams spectral sequence always converges to $\pi_*X^{Ad}$ | notes (marker) |
| HKO 2011 | §2, Definition, p. 578 | cell spectrum of finite type: no cells below some dimension $k$ in $m$, finitely many cells in each $m+\ell\alpha$ | the sphere is one (one cell; the atlas's application) |
| HKO 2011 | Lemmas 20, 21 and proof of Theorem 1, pp. 592–594 | the first statement from Lemma 15, the second from Lemma 21 ($X/p^k\to\operatorname{holim}_nX/(p^k,\eta^n)$ a very weak equivalence under the hypotheses) | (proof structure only) |

The application to $\mathbb{C}$ is the atlas's: $\mathbb{C}[i]=\mathbb{C}$ has $\mathrm{cd}_2=0$ (and p. 573 states the
algebraically closed case outright); to $\mathbb{R}$: $\mathbb{R}[i]=\mathbb{C}$, and p. 575 names $\mathbb{R}$. Nothing in the
paper concerns $C_2$-equivariant homotopy (the realization side of `bgi_iso`).

## Log, 2026-12-04 (Claude, lane K: beyond the atlas — notes on neighbouring theories)

Six notes record what is computed for the motivic sphere in theories the atlas does not hold (Konrad, 2026-12-04). No
value enters. Sources read as below; "page image" means the rendered PDF page, "text layer" the extracted text of a clean
LaTeX PDF.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hu–Kriz–Ormsby, J. K-Theory 7 (2011), published version | Theorem 1, p. 574 (page image) | char 0, $X$ a cell spectrum of finite type: $X\to X^{Ad}$ is the completion at $p,\eta$; it is the completion at $p$ when $p=2$ and $\mathrm{cd}_2(F[i])<\infty$, or $p>2$, $\mathrm{cd}_p(F)<\infty$ and $-1$ a sum of squares | backs `beyond_eta_completed_stems`, `beyond_real_closed_fields` (cited via KW, Wilson, HO until C-08 adds the reference; see notes.md) |
| HKO (published) | Proposition 2 and Comment 1, pp. 575–576 (page images) | finite transcendence degree, local, number fields and $\mathbb{R}$ covered at 2; in degrees $n\alpha$, $n>0$, $\pi=W$ and completing at $2,\eta$ completes $W$ at $I$, in general not the 2-completion; at $p>2$, $\eta$-completion is needed over any field with an ordering | backs `beyond_eta_completed_stems` (as above) |
| Kylling–Wilson (arXiv 1901.03399v1) | Introduction, p. 1 (text layer) | the abutment of the motivic Adams spectral sequence is the $H$-completion, identified with the $(\ell,\eta)$-completion by HKO and by Mantovani | `beyond_eta_completed_stems` |
| Kylling–Wilson (v1) | Corollaries 8.1, 8.2, p. 24 (page image) | exponent of $\pi_{t,w}(\mathbb{S}^\wedge_{2,\eta})$ bounded by $2^{\max\{\lceil(t-w+1)/2\rceil,t+\mathrm{vcd}(F)\}}$ for $t>1$, $t-w>0$, $F$ perfect, char $\neq2$, finite vcd; at odd $\ell$ bounded by $\ell^{\lceil(t-w)/(\ell-2)\rceil}$ for $t>0$, $t-w>0$ | `beyond_eta_completed_stems` |
| Kylling–Wilson (v1) | Theorem 9.1, p. 25; proof end, p. 26 (page images) | $F$ perfect, char $\neq2$: $\lim_sK^{MW}_n/(2^s,I^s)\cong\pi_{-n,-n}(\mathbb{S}^\wedge_{2,\eta})$; with finite vcd the filtration completion of $K^{MW}_n$ is its 2-completion | same |
| Kylling–Wilson (v1) | Remark 9.3, p. 26 (page image) | at odd $\ell$, $\pi_{-n,-n}(\mathbb{S}^\wedge_{\ell,\eta})=\lim_kW(F)/(\ell^k,I^k)=0$ for $n<0$, although $\pi_{-n,-n}(\mathbb{S})=W(F)$ | same |
| Bachmann–Burklund–Xu (arXiv 2503.12060v1) | Theorem 1.1 and Remark 1.2, p. 2 (page image); §1.1, p. 1 (text layer) | $k$ of characteristic $\neq\ell$ containing all $\ell^n$-th roots of unity: $\pi_{**}(\mathbb{1}^\wedge_{\ell,\eta})(k)\cong(\pi^{syn}_{**}\otimes K^{MW}_*(k))^\wedge_\ell$; the split into $\eta$-complete at $\ell$, rational and $\eta$-periodic parts | same |
| BBX (v1) | Theorem 8.3, p. 50 (text layer) | the same for Tate-orientable fields of characteristic $\neq p$, as $K^{MW}_*(k)^\wedge_{p,\eta}\hat\otimes\pi_{**}(\mathbb{1}^\wedge_{p,\eta})(\mathbb{C})$ | same |
| Bachmann–Hopkins (arXiv 2005.06778v4) | Theorem 1.1 (= 7.8), pp. 3, 48; Corollary 1.3, p. 3 (text layer) | char $\neq2$: fibre sequence $\mathbb{1}[\eta^{-1}]_{(2)}\to\mathrm{kw}_{(2)}\xrightarrow{\varphi}\Sigma^4\mathrm{kw}_{(2)}$, $\varphi$ lifting $\psi^3-1$ through the Bott element; similar to the K(1)-local sphere | `beyond_eta_periodic_stems` |
| Bachmann–Hopkins (v4) | §8.1 and Theorem 8.1 with proof, pp. 48–49 (text layer) | earlier work: Guillou–Isaksen ($\mathbb{C}$), Andrews–Miller, Guillou–Isaksen ($\mathbb{R}$) and Wilson ($\mathbb{Q}$) up to 2-adic completion; Ormsby–Röndigs for finite cd and $-1$ a sum of four squares. Theorem 8.1: $W$ in stem 0; $W[1/2]\otimes\pi^s_*\oplus\operatorname{coker}(8n)$ in stem $4n-1>0$, $\oplus\ker(8n)$ on $W_{(2)}$ in stem $4n>0$, $W[1/2]\otimes\pi^s_*$ otherwise | same |
| Wilson (arXiv 1708.06523v2) | Abstract and Introduction, pp. 1–3 (text layer) | $\pi_{**}(\mathbb{1}^\wedge_2)[\eta^{-1}]$; Guillou–Isaksen with Andrews–Miller over $\mathbb{C}$, Guillou–Isaksen over $\mathbb{R}$; contrast with ALP's integral and rational results; HKO Theorem 1 quoted: $\mathbb{1}^\wedge_H\simeq\mathbb{1}^\wedge_2$ in characteristic 0 when $\mathrm{cd}_2(F[\sqrt{-1}])<\infty$ | same, and `beyond_eta_completed_stems` |
| Wilson (v2) | Theorem 9, p. 9; Theorem 19, p. 14 (text layer) | $\mathrm{cd}_2(F)\le2$, char $\neq2$: $W(F)^\wedge_2[\eta^{\pm1}]$ in Milnor–Witt stems $t\ge0$, $t\equiv0,3\pmod4$, else 0; over $\mathbb{Q}$: stem 0, $\Pi_0/2^{n+1}$ for $t\equiv3$, a module $M$ for $t\equiv0$, $t\ge4$, else 0 | same |
| Balderrama–Ormsby–Quigley (arXiv 2307.13512v3) | Introduction and Theorem A, pp. 1–2 (text layer) | classical $L_{K(1)}X=(X\otimes J)^\wedge_2$, $J=\mathrm{fib}(\psi^3-1)$ on $KO^\wedge_2$, related to the image of J; over $S\ni1/2$: $L_{\mathrm{KGL}/2}X\simeq(X\otimes\mathrm{JQ})^\wedge_{(2,\eta)}$; recalls Bachmann–Hopkins's $\eta$-periodic resolution (p. 1) | `beyond_k1_local_sphere` |
| BOQ (v3) | Remarks 1.1, 1.2, p. 3 (text layer) | connective analogue computed by Belmont–Isaksen–Kong and Kong–Quigley, relation left to a revision of Kong–Quigley; $C_2$-Betti realization sends the $\mathbb{R}$-motivic one to the $\mathrm{KR}/2$-local $C_2$-sphere (Balderrama) | same |
| Bachmann–Østvær (arXiv 2102.01618v2) | Theorems 1.2, 1.4, p. 2 (text layer) | pullback square of 2-completed sections over $\mathbb{Z}[1/2]$, $\mathbb{R}$, $\mathbb{F}_3$, $\mathbb{C}$ for cellular $E$; $\pi_{0,0}(\mathbb{1}_{\mathbb{Z}[1/2]})\otimes\mathbb{Z}_{(2)}\cong\mathrm{GW}(\mathbb{Z}[1/2])\otimes\mathbb{Z}_{(2)}$ | `beyond_number_rings_localized` |
| B–Ø (v2) | Theorem 5.3 and proof, p. 18; Theorem 5.4, p. 19 (text layer) | $F$ 2-regular, $r$ real, $c$ pairs of complex embeddings, $\mathcal{O}_F'=\mathcal{O}_F[1/2]$: $\pi_{0,0}\otimes\mathbb{Z}_{(2)}\cong\mathrm{GW}(\mathcal{O}_F')\otimes\mathbb{Z}_{(2)}$, $\mathrm{GW}(\mathcal{O}_F')\cong\mathbb{Z}^{1+r}\oplus(\mathbb{Z}/2)^{1+c}$, $\pi_{*,0}\otimes\mathbb{Z}_{(2)}=0$ for $*<0$; odd $\ell$ with $F$ $\ell$-regular, $\mu_\ell\subset F$, or $\mathbb{Z}[1/\ell]$, $\ell$ regular | same |
| Bachmann–Hopkins (arXiv 2611.02320v1) | §1.1–1.2, Theorems 1.2–1.5, pp. 2–3 (text layer) | Voevodsky's Steenrod operations need characteristic $\neq p$; characteristic $p$ resisted; dual Steenrod algebra and Hopkins–Morel over any base; $p$-completed stems of fields of characteristic $p$ | `beyond_characteristic_p_at_p` |
| Bachmann–Hopkins (2026, v1) | Theorems 7.7, 7.8 with proofs, p. 58 (text layer) | $\pi_{**}\mathrm{MGL}^\wedge_p\cong K^M_*(k)^\wedge_p\otimes L_*$; $\pi_{**}\mathbb{1}^\wedge_p\cong\mathrm{Ext}(BP_{2*}BP)\otimes_{\mathbb{Z}[\eta]}K^{MW}_*(k)^\wedge_p$, from convergence of the motivic Adams–Novikov spectral sequence | same |
| Heller–Ormsby (arXiv 1401.4728v3) | Theorem 1.1 and the paragraph after it, p. 2 (page image) | $k$ real closed, $L=k[i]$: $c^*_{L/k}\colon\mathrm{SH}_{C_2}\to\mathrm{SH}_k$ fully faithful after $(p,\eta)$-completion; by [28] (HKO, Theorem 1) after 2-completion at $p=2$ | `beyond_real_closed_fields` |
| Heller–Ormsby (v3) | §1.1 and Corollary 1.3, pp. 2–3 (page image; the table read from the image) | $c^*_{L/k}S^{m+n\sigma}\simeq S^m\wedge(S^L)^{\wedge n}$, not the standard bigrading; $\pi_m(\mathbb{S}_k)^\wedge_2$, $0\le m\le8$, is the 2-completion of $\mathbb{Z}^2$, $(\mathbb{Z}/2)^3$, $(\mathbb{Z}/2)^3$, $(\mathbb{Z}/24)^2\oplus\mathbb{Z}/8$, $\mathbb{Z}/2$, $0$, $(\mathbb{Z}/2)^3$, $(\mathbb{Z}/240)^2\oplus\mathbb{Z}/16\oplus\mathbb{Z}/2$, $(\mathbb{Z}/2)^7$ (Araki–Iriye) | same |

Not read, named only as the papers above review them: Guillou–Isaksen 2015 and 2016, Andrews–Miller 2017,
Ormsby–Röndigs (in the atlas), Belmont–Isaksen–Kong, Kong–Quigley, Balderrama 2021, Mantovani. Not entered: any value;
all six notes are `interpretation` notes with no cell statement.

| Dugger–Isaksen, The motivic Adams spectral sequence (arXiv 0901.1632v1) | §1, pp. 1–2; §1.3 (5), p. 3 (indexing) | $\pi_{s,t}=[S^{s,t},S^{0,0}]$ with $S^{1,0}$ simplicial and $S^{1,1}=\mathbb{A}^1\smallsetminus0$; $\mathrm{Ext}^{s,(t+s,u)}$ abuts to $\pi_{t,u}$, $t$ the stem, $u$ the weight: the atlas's $\pi_{s,w}$ with $s=t$, $w=u$, Milnor–Witt stem $t-u$; ground field algebraically closed of characteristic 0 | `dugger_isaksen_c_motivic_mw_stems_3_4`, technique `motivic_adams_spectral_sequence` |
| DI v1 | Proposition 3.5 (p. 9); §4 and §4.1 (pp. 9–10) | $\mathrm{Ext}^{0,*}=\mathbb{F}_2[\tau]$, $\tau$ in $(0,-1)$; Ext is a sum of copies of $\mathbb{F}_2[\tau]$ and $\mathbb{F}_2[\tau]/\tau^k$, only $k=1$ for $t-s\le34$; black dots $\mathbb{F}_2[\tau]$, red dots $\mathbb{F}_2[\tau]/\tau$, printed numbers the weights of generators; $h_0^2h_2=\tau h_1^3$; $\tau h_1^4=0$ but $h_1$ is not nilpotent; inverting $\tau$ gives classical Ext | `dugger_isaksen_c_motivic_mw_stems_3_4`, technique |
| DI v1 | Appendix A, chart of the $E_2$-term (p. 30), stems 0–10 read on the page rendered at 300 dpi | stem 0: $h_0$-tower, weight 0; $h_1$ (w 1), $h_1^2$ (w 2); $h_2$, $h_0h_2$ (w 2) and $h_1^3$ (w 3) with $h_0\cdot h_0h_2=\tau h_1^3$ (blue line); $h_1^k$, $k\ge4$, red (w $k$); $h_2^2$ (w 4); $h_3,\dots,h_0^3h_3$ (w 4); $h_1h_3$, $c_0$ (w 5); $h_1^2h_3$, $h_1c_0$ (w 6), $Ph_1$ (w 5); $h_1Ph_1$ (w 6); nothing else of weight $\le6$ in these stems | `dugger_isaksen_c_motivic_mw_stems_3_4` (all 19 cells) |
| DI v1 | §6, first display (p. 17) | "Through the 18-stem these are the only non-zero differentials": $d_2(h_4)=h_0h_3^2$, $d_3(h_0h_4)$, $d_3(h_0^2h_4)$, $d_2(e_0)$, $d_2(f_0)$, $d_2(h_1e_0)$, all in stems 14–18 | `dugger_isaksen_c_motivic_mw_stems_3_4` ($E_\infty=E_2$ through stem 11) |
| DI v1 | Corollary 7.15 (p. 24) | the motivic Adams spectral sequence for $S$ converges strongly to the bigraded homotopy groups of the $H$-nilpotent completion $S^\wedge_H$ | `dugger_isaksen_c_motivic_mw_stems_3_4` (the completion), technique |

The index translation was checked on cells the atlas already has over $\mathbb{C}$: $h_1$ in $(1,1)$ is $\eta$, Milnor–Witt stem 0, where the atlas has $\mathrm{W}(\mathbb{C})=\mathbb{Z}/2$; $h_2$ of weight 2 gives $\pi_{3,2}$, whose $2$-part $\mathbb{Z}/8$ is that of Röndigs–Spitzweck–Østvær's $\mathbb{Z}/24$; in weight 0 the chart gives $\mathbb{Z}/8$ and $0$ in stems 3 and 4, the $2$-parts of Levine's $\pi^s_3$, $\pi^s_4$. Group extensions (the table's sketch) are the atlas's: $h_0$ detects $2$, $2\eta=0$, and no class lies above the others in the same stem and weight.

Not entered from Dugger–Isaksen 2010: the three cells of Milnor–Witt stems 3 and 4 in the display window with negative stem, $\pi_{-2,-5}$, $\pi_{-1,-4}$, $\pi_{-1,-5}$ (the chart has no negative stems, and no sentence of the paper states their vanishing); the completed groups at cells that already hold integral values over $\mathbb{C}$ (Milnor–Witt stems $\le2$ and weight 0; they agree with the $2$-parts there); stems 11–34 (outside the display window in these Milnor–Witt stems); the exotic $h_1$-local classes of Remark 7.16 ($h_1^n$ in Milnor–Witt stem 0, where the atlas has $\mathrm{W}(\mathbb{C})=\mathbb{Z}/2$; $h_1^nc_0$ and $h_1^nPh_1$, $n\ge2$ resp. $n\ge4$, in Milnor–Witt stems 3 and 4 but weights $\ge7$, outside the display window); the motivic May spectral sequence (§5), Remark 6.1 (fields containing $\sqrt{-1}$, no computation), the classical applications (Propositions 6.3, 8.9) and the motivic Adams–Novikov spectral sequence (§8).

| Isaksen, *Stable stems* (arXiv 1407.8418v2) | §1.2 (p. 3); §1.7 (p. 7) | $S^{1,0}$ simplicial, $S^{1,1}=\mathbb{A}^1\smallsetminus0$; degrees $(s,f,w)$, stem, Adams filtration, weight; "$\pi_{*,*}$ is the 2-complete motivic stable homotopy ring over $\mathbb{C}$"; $\tau\in\pi_{0,-1}$; so the atlas's $\pi_{s,w}$, of the 2-completed sphere | `dugger_isaksen_c_motivic_mw_stems_3_4` (statement, every cell note) |
| Isaksen v2 | Theorem 3.0.1 (p. 27) | the motivic Adams spectral sequence $\mathrm{Ext}^{s,f,w}_A(\mathbb{M}_2,\mathbb{M}_2)\Rightarrow\pi_{s,w}$ (citing Dugger–Isaksen, Hu–Kriz–Ormsby, Morel) | `dugger_isaksen_c_motivic_mw_stems_3_4` |
| Isaksen v2 | Table 1 (p. 95); Table 8 (p. 99), read on the rendered pages | $\tau$ $(0,-1)$, $\eta$ $(1,1)$, $\nu$ $(3,2)$, $\sigma$ $(7,4)$, $\epsilon$ $(8,5)$, $\mu_9$ $(9,5)$, detected by $\tau,h_1,h_2,h_3,c_0,Ph_1$; generators $h_0,h_1,h_2,h_3,c_0,Ph_1$ with weights $0,1,2,4,5,5$, no $d_2$ below $h_4$ (stem 15) | `dugger_isaksen_c_motivic_mw_stems_3_4` (generators; the weights agree with Dugger–Isaksen's chart) |
| Isaksen v2 | Tables 20–22 (pp. 115–116) | the lowest $d_3$ is on $h_0h_4$ (stem 15), $d_4$ and $d_5$ start in stems 31 and 56 | `dugger_isaksen_c_motivic_mw_stems_3_4` ($E_\infty=E_2$ through stem 11) |
| Isaksen v2 | Tables 25, 27, 29, 31, 33, 34 (pp. 120–124), read on the rendered pages | hidden extensions by $\tau$ (from stem 22), $2$ (23), $\eta$ (15), $\nu$ (20), $\sigma$, $\epsilon$ (16): none in stems $\le10$; compound relation $\nu^3+\eta^2\sigma=\eta\epsilon$ in $(9,6)$, after Toda | `dugger_isaksen_c_motivic_mw_stems_3_4` (group structure; generator note at $(9,6)$) |

The index translation was checked as for Dugger–Isaksen (C-06): Table 1 puts $\eta$ in $(1,1)$ and $\nu$ in $(3,2)$, the atlas's cells of $\mathrm{W}(\mathbb{C})$ and $\mathbb{Z}/24$.

Not entered from Isaksen, *Stable stems*: stems 11–59 (outside the display window in Milnor–Witt stems 3 and 4; the atlas's other cells over $\mathbb{C}$ in the window already hold integral values); the $E_\infty$ charts themselves, which are in the companion paper [19] (arXiv 1401.4983) and were not read; the cofiber of $\tau$ (Chapter 5, not the sphere); the motivic and classical Adams–Novikov spectral sequences (Chapter 6); the classical stems (entered from other sources); the tentative hidden extensions (Tables 26, 28, 30, 32); Massey products and Toda brackets (Tables 16, 17, 19, 23).

| Dugger–Isaksen, Low dimensional Milnor–Witt stems over ℝ (arXiv 1502.01007v1, the only version; SHA-256 f7bf36fe…8d90) | §1 and §1.7 (pp. 1–4); §2 (p. 5) | $\hat\pi_{s,w}$ with $s$ the topological stem $p-f$ and $w$ the weight, $\mathrm{Ext}^{s,f,w}\Rightarrow\hat\pi_{s,w}$; Milnor–Witt degree $s-w$; $\Pi_k=\bigoplus_n\hat\pi_{n+k,n}$; $\Pi_0=\mathbb{Z}_2[\rho,\eta]/(\eta^2\rho+2\eta,\rho^2\eta+2\rho)$, $\eta$ in $(1,1)$, $\rho$ in $(-1,-1)$, the 2-completion of Morel's Milnor–Witt ring of ℝ; $\hat\pi$ the homotopy of the $H\mathbb{F}_2$-completion, "also the 2-completion" citing Hu–Kriz–Ormsby: the atlas's $\pi_{s,w}$, stem $m=s-w$ | reference `DuggerIsaksen2017MW`, both tables |
| DI v1 | §1.1 and (1.2) (pp. 2–3); Tables 2, 6, 7 (pp. 22–23) | the ρ-Bockstein spectral sequence $\mathrm{Ext}_{\mathbb{C}}[\rho]\Rightarrow\mathrm{Ext}_{\mathbb{R}}$ (Hill); ρ-localization gives classical Ext with $\rho^{\pm1}$, $h_i\mapsto h_{i+1}$; Table 7: $\mathbb{F}_2[\rho]$-module generators of $\mathrm{Ext}_{\mathbb{R}}$ in Milnor–Witt degrees 0–4, ρ-local ones $h_1^k$; $h_2$; $h_2^2$; $h_3,h_1h_3,h_1^2h_3$ | technique `rho_bockstein_spectral_sequence`, `dugger_isaksen_r_motivic_negative_stems` |
| DI v1 | Proposition 7.1 (p. 16) | no differentials in the motivic Adams spectral sequence up through Milnor–Witt degree four | both tables |
| DI v1 | §8, Definition 8.1 and §§8.2–8.7 (pp. 18–21); Table 11 (p. 25) | $\omega=1-\epsilon$; $2=\omega-\rho\eta$ detected by $h_0+\rho h_1$; $\Pi_0$: one $\mathbb{Z}_2$ per stem, two in stem 0 (1, ρη); $\Pi_1$: ν generates $\mathbb{Z}/8$, τh₁ and ρτh₁² no $\mathbb{Z}/4$, $\tau\eta=\eta_{top}+\rho^2\nu$; $\Pi_2$ presentation, $\tau^2\omega\in\hat\pi_{0,-2}$ realizing to 2; $\Pi_3$: in stem 3, τ²ν, ρ³τν², ρ⁴σ each $\mathbb{Z}/8$; in stem 7, σ $\mathbb{Z}/32$, ρησ and ρε̄−4σ each $\mathbb{Z}/4$, with their detecting classes; the only hidden extension $\eta\cdot\eta^2\sigma=\eta^2\bar\epsilon$ | both tables |
| DI v1 | §10, key to Figure 4 (p. 26); Figure 4 (p. 31), rendered at 600 dpi | open circle $\mathbb{Z}_2$, dot $\mathbb{Z}/2$, circled $n$ $\mathbb{Z}/n$, one topological stem per column; read per cell: $\Pi_0$ $\mathbb{Z}_2$ in stems $\le-1$; $\Pi_1$ $(0,-1)$ two dots; $\Pi_2$ $(0,-2)$ circle + dot, $(1,-1)$ two dots, $(2,0)$ three dots, $(4,2)$, $(5,3)$ one dot; $\Pi_3$ $(0,-3)$ dot + 8, $(1,-2)$ 4 + 8, $(2,-1)$ 8 + 8, $(3,0)$ 8 + 8 + 8, $(7,4)$ 32 + 4 + 4, $(8,5)$ 8 + 4, $(9,6)$ 8 + dot; arrows to the left from ρ³ν, ρ⁶ν², ρ⁷σ | `dugger_isaksen_r_motivic_mw_stems_0_3` (18 cells, citation_checked); `dugger_isaksen_r_motivic_negative_stems` (9 cells, unverified: the arrows give no group, the values are deduced from Table 7, Proposition 7.1 and §8.7) |

Cross-checks. In Milnor–Witt stems 0–3, every group of Figure 4 in the display window agrees with the 2-part of Araki–Iriye's
$C_2$-equivariant group the atlas has at the same $(s,w)$ (all these cells lie in the range $2w-s<5$ of `bgi_iso`), for
example $\hat\pi_{7,4}=\mathbb{Z}/32\oplus(\mathbb{Z}/4)^2$ against $\mathbb{Z}/480\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$, and
$\hat\pi_{3,0}=(\mathbb{Z}/8)^3$ against $\mathbb{Z}/24\oplus\mathbb{Z}/8\oplus\pi^s_3$. Where the atlas has integral values over ℝ
($\mathbb{Z}\oplus\mathbb{Z}$, $\mathbb{Z}$ on Milnor–Witt stem 0 for $s\ge0$; $(\mathbb{Z}/2)^3$, $(\mathbb{Z}/2)^2$, $\mathbb{Z}/24$, $0$ on stem 1;
$(\mathbb{Z}/2)^2$, $\mathbb{Z}/2$, $0$ on stem 2; $\mathbb{Z}/8\oplus\pi^s_3$ at $(4,1),(5,2),(6,3)$), Figure 4 agrees with their 2-parts;
on a trial copy with the 14 cells of stems 1–3 added the validator gave no W068 (and gave W068 for a deliberately wrong one).

Not entered: the completed groups at cells with integral values over ℝ (above); $\Pi_3$ in stems $\ge10$ and $\Pi_0$ in
stems $\ge7$ (outside the display window); the presentations of $\Pi_1$, $\Pi_2$ and the ring $\Pi_0$ as such (no place in the
schema; quoted in the table's statement and citations); the Ext computations of §§3–6 and Figures 1–3; Remark 8.10; Morel's
vanishing $\hat\pi_{s,w}=0$ for $s<w$ quoted in §1 (already the rule `motivic_stable_vanishing`).

| Ormsby–Østvær, stable motivic $\pi_1$ of low-dimensional fields (arXiv 1310.2970v2) | pp. 2, 5–6 (notation); Definition 1.1 (p. 3) | $\pi_{m+n\alpha}=[S^{m+n\alpha},-]$, $S^{m+n\alpha}=(S^1)^{\wedge m}\wedge(\mathbb{A}^1\smallsetminus0)^{\wedge n}$, so the atlas's $\pi_{m+n,n}$; low-dimensional means $\operatorname{cd}k\le2$; $p$ the exponential characteristic, $\mathbb{S}[1/p]$ | all `*_low_dim`, `oo_*`, `ormsby_ostvaer_*` |
| OØ v2 | Main Theorem (p. 3); Theorem 7.1 (p. 23) | $\operatorname{cd}k\le2$, $p\ne2,3$: $0\to K^M_2/24\to\pi_1\mathbb{S}[1/p]\to K^M_1/2\oplus\mathbb{Z}/2\to0$, kernel the $K^{MW}_2$-multiples of $\nu$, $\langle u\rangle\eta_s\mapsto([u],1)$; "in general, the sequence does not split"; $p=3$: $K^M_2/8$; $p=2$: $\pi_1\mathbb{S}[1/2]\cong K^M_2/3$ | `motivic_stable_pi_1_0_low_dim` |
| OØ v2 | Example 1.2, first and second items (p. 4) | algebraically closed, $p\ne2$: $\pi_1\mathbb{S}[1/p]\cong\mathbb{Z}/2\{\eta_s\}$; finite field, $p\ne2$: $\mathbb{Z}/2\oplus\mathbb{Z}/2$ | `motivic_stable_pi_1_0_alg_closed`, `ormsby_ostvaer_finite_field_first_stem` |
| OØ v2 | §8 introduction (p. 24) | §8 has "much less detail" and is "a roadmap for verifying these calculations" | every §8 item (noted) |
| OØ v2 | §8.1 (pp. 24–25); §8.9 (p. 27) | $\pi_{1+n\alpha}\mathbb{S}[1/p]=0$ for $n\ge3$ and for $n<-4$ | `oo_low_dim_first_stem_vanishing` |
| OØ v2 | Remark 8.1, (10) (p. 25) | $\pi_{2+n\alpha}\mathbb{S}[1/p]=0$ for $n\ge5$ over a low-dimensional field | `oo_low_dim_second_stem_vanishing` |
| OØ v2 | §8.2, §8.3, §8.4 (p. 25) | $\pi_{1+2\alpha}\mathbb{S}[1/p]\cong\mathbb{Z}/24\{\nu\}$; $\pi_{1+\alpha}\mathbb{S}[1/p]\cong K^M_1/24\{\nu\}\oplus\mathbb{Z}/2\{\eta\eta_s\}$; $\pi_{1-\alpha}\mathbb{S}[1/p]\cong K^M_2/2\oplus K^M_1/2$ | `motivic_stable_pi_3_2_low_dim`, `motivic_stable_pi_2_1_low_dim`, `motivic_stable_pi_0_m1_low_dim` |
| OØ v2 | §8.10 (p. 27), display | finite field, $p\ne2$: $\pi_{1+n\alpha}\mathbb{S}[1/p]$ is $0$ ($n\ge3$), $\mathbb{Z}/24$ ($n=2$), $k^\times/24\oplus\mathbb{Z}/2$ ($n=1$), $\mathbb{Z}/2\oplus\mathbb{Z}/2$ ($n=0$), $k^\times/2$ ($n=-1$), $0$ ($n\le-2$) | `ormsby_ostvaer_finite_field_first_stem` |

Not entered from Ormsby–Østvær: the case $p=2$ of Theorem 7.1 ($\pi_{1,0}\mathbb{1}[1/2]\cong K^M_2/3$; the atlas cannot mark a
value as "2 inverted", and `rondigs_char2_first_stem` already records the odd part $K^M_{2-n}/3$ in characteristic 2);
the extension formula $[u]\eta\eta_s+[v]\eta\eta_s=[uv]\eta\eta_s-12[u,v]\nu$ and Proposition 5.5 ($12\nu=\eta^2\eta_s$
2-adically; relations, kept in the statement only); the $\ell$-complete groups (Theorems 4.1, 4.2, 5.13; no completed cells);
the motivic Adams–Novikov $E_2$-term and $BP$ coefficients (Theorems 3.1, 3.4, Corollaries 2.5, 2.6); the rational groups
(Theorem 6.2, Propositions 6.5, 6.6; no rational cells); the exact sequences in weights $-2,-3,-4$ (§§8.5–8.8: not values);
the local fields, $\mathbb{F}(T)$ and nonreal number fields of Example 1.2 (no such bases; the general entry
`motivic_stable_pi_1_0_low_dim` covers them in its statement).

## Log, 2026-12-04 (Claude, Wilson–Østvær, two-complete stable motivic stems over finite fields, lane C)

Read as arXiv 1601.06398v2 (20 Mar 2017; local PDF of the literature cache), rendered pages 1–3, 8, 14–18 and 25–29.
Indexing: $\pi_{s,w}(k)=\mathcal{SH}_k(\Sigma^{s,w}\mathbb{1},\mathbb{1})$ (p. 1), the atlas's $\pi_{s,w}$; $\pi_{n,0}$ is the
weight-$0$ cell $s=n$. $G^\wedge_\ell$ is the $\ell$-completion (p. 2), $\hat G$ the $2$-completion (§7.4, p. 25), $[p^{-1}]$
inverts the characteristic, $q=p^\nu$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Wilson–Østvær (arXiv 1601.06398v2) | Theorem 1.3 and its proof (p. 3) | if Morel's connectivity theorem holds for $\mathbb{F}_q$: $\pi_{n,0}(\mathbb{F}_q)[p^{-1}]\cong(\pi^s_n\oplus\pi^s_{n+1})[p^{-1}]$ for $0\le n\le18$; $\pi_{4,0}(\mathbb{F}_q)[p^{-1}]=0$; $\ell=2$ by Props 7.15, 7.18, odd $\ell$ in Wilson's thesis [52]; $n=0$ by Morel and $\mathrm{GW}(\mathbb{F}_q)\cong\mathbb{Z}\oplus\mathbb{Z}/2$ (Scharlau) | `wilson_ostvaer_fq_weight_zero` |
| WØ v2 | Remark 1.4 (p. 3); p. 8 before Corollary 2.14 | Morel's published proof of connectivity holds for infinite fields; Panin's argument for finite fields is private; the results over $\mathbb{F}_q$ are stated under the assumption (or hold for $\widetilde{\mathbb{F}}_q$) | why `wilson_ostvaer_fq_weight_zero` cites Hogadi–Kulkarni and Druzhinin (K-07) for the assumption over $\mathbb{F}_q$ |
| WØ v2 | Corollary 2.14 (p. 8) | where connectivity holds, $\mathbb{1}$ is $(-1)$-connected: $\pi_{s,w}(F)=0$ for $s-w<0$ | the assumption behind `wilson_ostvaer_fq_weight_zero` (the atlas's rule `motivic_stable_vanishing`) |
| WØ v2 | Proposition 5.14 (pp. 15–16) | $F$ of characteristic $p$, finite mod-$\ell$ cohomological dimension, finite-dimensional $H^{s,w}(F;\mathbb{Z}/\ell)$, a vanishing line (finite or algebraically closed $F$): the $\ell$-primary part of $\pi_{s,w}(F)$ is finite for $s>w\ge0$, $\ell\neq p$ (uses connectivity) | `wilson_ostvaer_fq_weight_zero` (sketch) |
| WØ v2 | Lemma 7.14 (p. 25) | $q$ odd: $\pi_{0,0}(\mathbb{F}_q)\cong\pi^s_0\oplus\pi^s_1$, from Morel's $\pi_{0,0}=\mathrm{GW}$ and Scharlau's $\mathrm{GW}(\mathbb{F}_q)\cong\mathbb{Z}\oplus\mathbb{Z}/2$ | statement of `wilson_ostvaer_fq_weight_zero` ($n=0$ excluded); a locator for the GW evaluation at $\mathbb{F}_q$ (notes) |
| WØ v2 | Proposition 7.15 and proof (pp. 25–26) | $q\equiv1\bmod4$, $0\le n\le18$: $\hat\pi_{n,0}(\mathbb{F}_q)\cong\hat\pi^s_n\oplus\hat\pi^s_{n+1}$; no hidden $2$-extensions for $0<n\le18$ | `wilson_ostvaer_fq_weight_zero` |
| WØ v2 | Proposition 7.18 and proof (p. 28) | $q\equiv3\bmod4$, $0\le n\le18$: the same | `wilson_ostvaer_fq_weight_zero` |
| WØ v2 | Proposition 7.16 and proof (pp. 26–27); Introduction (p. 3) | $q\equiv1\bmod4$: $\hat\pi_{19,0}(\mathbb{F}_q)\cong(\mathbb{Z}/8\oplus\mathbb{Z}/2)\oplus\mathbb{Z}/4$, $\hat\pi_{20,0}(\mathbb{F}_q)\cong\mathbb{Z}/8\oplus\mathbb{Z}/2$; $d_2([\tau g])=0$ for $q\equiv1\bmod8$, $=uh_0h_2e_0$ for $q\equiv5\bmod8$; hidden extension in stem 20; the pattern of Theorem 1.3 "does not hold in general" | statement of `wilson_ostvaer_fq_weight_zero`; entries `wo_pi_19_0_fq_1mod4`, `wo_pi_20_0_fq_1mod4` |
| WØ v2 | Remark 7.19 (p. 28); Introduction (p. 3) | $q\equiv3\bmod4$: whether $d_2([\tau^2g])=[\rho\tau g]$ or $0$ is unclear, and this alone obstructs $\hat\pi_{19,0}$, $\hat\pi_{20,0}$; left open | statements (stems 19, 20 open for $q\equiv3\bmod4$) |
| WØ v2 | Corollary 6.8 (p. 18) | $(\pi^s_n)^\wedge_\ell$ is a summand of $\pi_{n,0}(\mathbb{F}_q)^\wedge_\ell$ for $n\ge0$, $\ell\neq p$ | entries `wo_pi_19_0_fq_1mod4`, `wo_pi_20_0_fq_1mod4` (statements) |
| WØ v2 | Theorem 1.1, its proof, Corollary 1.2 (p. 2); Theorem 6.6, Corollary 6.7 (pp. 17–18) | $\overline{F}$ algebraically closed of characteristic $p$: $\pi_{s,w}(\overline{F})[p^{-1}]\cong\pi_{s,w}(\mathbb{C})[p^{-1}]$ for $s\ge w\ge0$ or $s<w$; $\mathbb{L}c\colon\pi^s_n[p^{-1}]\to\pi_{n,0}(\overline{F})[p^{-1}]$ an isomorphism for $n\ge0$; $\ell$-complete versions for $\ell\neq p$. The printed proof of Theorem 1.1 refers to "theorem 1.3" for $s>w\ge0$; the argument covering all such $(s,w)$ is Theorem 6.6 with Proposition 5.14 | `wo_weight_zero_alg_closed_char_p` |

The values $\pi^s_n\oplus\pi^s_{n+1}$ and the $2$-completions $\hat\pi^s_{19}=\mathbb{Z}/8\oplus\mathbb{Z}/2$, $\hat\pi^s_{20}=\mathbb{Z}/8$,
$\hat\pi^s_{21}=(\mathbb{Z}/2)^2$ named in the statements are the atlas's (`toda_stable_stems`, `iwx_stable_stems_20_21`),
not read in this paper. Not read: Wilson's thesis (the odd-primary half of Theorem 1.3), Scharlau, Morel's connectivity paper,
the Ext charts (§7.1–7.3, §8).

| Ormsby–Röndigs–Østvær, vanishing in stable motivic homotopy sheaves (arXiv 1704.04744v1) | Theorem 1.4 (p. 3), range of Theorem 1.1 (p. 2), Theorem 1.3 (p. 3), Convention 1.7 (p. 3) | F nonreal, exponential characteristic q > 2, perfect, cd F < ∞: the homotopy sheaves of 𝟙[1/q] vanish for m > 0, m ≡ 1, 2 (mod 4), 2n > max{3m+5, 4m}; the paper inverts q throughout; recorded over 𝔽_q (q odd: nonreal, cd 1; the atlas's reading) with the characteristic inverted | `oro_vanishing_fq` |

| Ormsby–Röndigs, the η-periodic motivic sphere (arXiv 1906.11670v2) | Corollary 4.9, Theorem 4.8 (p. 12) | cd k < ∞, n ≥ max{3m+5, 4m}: π_{m+nα}S ≅ π_{m+nα}η⁻¹S; char k ≠ 2 and −1 a sum of four squares: 0 for m ≡ 1, 2 and W(k) for m ≡ 0, 3 (mod 4); the proof cites ORØ Theorem 5.5 | `or_eta_periodic_witt_fq` |
| Ormsby–Röndigs–Østvær (arXiv 1704.04744v1) | Theorem 5.5 (p. 12, proof sketched), Convention 1.7 (p. 3) | 𝟙 → η⁻¹𝟙 iso on π_{m+nα} for m < 0 or m ≥ 0, 2n > max{3m+5, 4m}; the exponential characteristic is inverted throughout the paper | `or_eta_periodic_witt_fq` (why the characteristic is inverted) |

| Röndigs–Spitzweck–Østvær 2024 (arXiv 2103.17116v1) | (1.5) and the sentence before it (p. 3); Theorem 4.1 (p. 35) | exponential characteristic c ≠ 2, Λ = Z[1/c]: 0 → K^M_{2−n}⊗Λ/24 → π_{n+1,n}𝟙_Λ → π_{n+1,n}kq_Λ → 0; Theorem 4.1: π_{1+(2)}𝟙_Λ ≅ Λ/24, π_{1+(n)}𝟙_Λ = 0 for n ≥ 3 | `rso_first_stem_char_p`, `motivic_stable_pi_3_2_char_p` |
| RSØ 2024 v1 | Theorem 1.2 and the paragraph after it (p. 4) | "Theorem 1.2 holds more generally" with Λ = Z[1/c], c ≠ 2; the theorem includes π_{n+2,n}𝟙 = 0 for n ≥ 5 and π_{6,4}𝟙 ≅ Z/2 (that the extension covers this clause is the atlas's reading) | `motivic_stable_pi_6_4_char_p`, `rso_second_stem_vanishing_char_p` |

## Log, 2026-12-04 (Claude, Guillou–Isaksen, $C_2$-equivariant stable stems, lane D)

Read as arXiv 2404.14627v1 (22 Apr 2024, 109 pages, the only version): §§1–3 and 12–14 in the text, Tables 12.1, 13.1, 13.2,
and Figure 14.5 (pp. 91–99) from the PDF's vector data (dots, lines, dashes and arrows extracted with `pdftocairo -svg`, placed
on the axes by the labels' positions) and on the pages rendered at 200 and 300 dpi.

Indices: the paper writes $\pi^{C_2}_{s,c}$ with stem $s$ and coweight $c$, the number of trivial representations, and
"$p+q\sigma$ is expressed in our convention as $(p+q,p)$" (§2, p. 6), so its $(s,c)$ is the atlas's $(s,w)$ with $w=s-c$ and
$c$ the Milnor–Witt degree $m$. Check: read this way, its charts give in stems $0\le s\le11$ and coweights $-1\le c\le7$ the
2-primary part of every value of Araki–Iriye in Dugger–Isaksen's Table 1 (orders at all 108 cells, group structure wherever
Araki–Iriye's value is written out), with the classical summand $\pi^s_c$ supplied by the ρ-periodic arrows.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Guillou–Isaksen (arXiv 2404.14627v1) | Abstract; §1 (pp. 2–3) | the 2-primary groups $\pi^{C_2}_{s,c}$ for $0\le s\le25$, $-1\le c\le7$; "we are computing the homotopy groups of the 2-completed $C_2$-equivariant sphere spectrum" | `gi_c2_stable_stems` |
| GI v1 | §1.3 (p. 5); §14.5 and Figure 14.5 (pp. 64, 91–99) | the $E_\infty$-page by coweight; the groups "can be read from these charts in the usual way"; key: dots $\mathbb{F}_2$, vertical $h_0$, slope 1 $h_1$, horizontal ρ, arrows infinite ρ-multiplication, dashed lines hidden ρ-, $h$-, η-extensions | `gi_c2_stable_stems` |
| GI v1 | §2 (pp. 6–7), items (20), (23) | indexing $(s,c)$, $p+q\sigma\mapsto(p+q,p)$; equivariant and classical groups completed at 2 | `GuillouIsaksen2024`, `gi_c2_stable_stems` |
| GI v1 | §12 (p. 52); Theorem 12.6, Table 12.1 (pp. 54–55) | $h=2+\rho\eta$, detected by $h_0$; all hidden ρ-extensions in stems $<26$, coweights $-1$ to $7$ | `gi_c2_stable_stems` (sketch) |
| GI v1 | Theorem 13.1, Table 13.1 and proof (p. 57); Theorem 13.11, Table 13.2 (p. 58) | all hidden $h$-extensions (stems $<26$) and η-extensions (sources in stems $<25$); $\rho\cdot h=0$, $h\cdot\eta=0$ | `gi_c2_stable_stems` (sketch) |

The six cells: coweight 4, stems 12, 13 and coweight 2, stems 12, 13 have no dots ($0$); coweight 3, stem 12 has dots in
filtration 5, 7, 8 with $2x=-\rho\eta x$ along the hidden ρ-extension $(13,6,3)\to(12,7,3)$ of Table 12.1 and the ρ-line from
$(13,8,3)$ ($\mathbb{Z}/8$); coweight 3, stem 13 has dots in filtration 5, 6, 8 ($\mathbb{Z}/8$); coweight 4, stem 14 has two dots, filtration 2 and 4,
with no $h$-, η- or ρη-extension between them ($(\mathbb{Z}/2)^2$). The atlas's own step is the reading of the groups (2 from
$h-\rho\eta$), stated in the table's sketch.

Not entered from Guillou–Isaksen here: the cells outside the atlas's current grid (package D-10 widens it); the underlying map
$\pi^{C_2}_{s,c}\to\pi^{\mathrm{cl}}_s$ (§12, Figure 14.6: values on elements, no cell-wise property stated); the periodicity of
Bredon and Landweber (Theorems 3.9, 3.10, Proposition 3.11, quoted, not proved there; no rule kind for a periodicity); the
η-periodic groups (Proposition 8.1; no η-periodic atlas); the Mahowald invariant of $8\sigma$ (§1, an element); Conjecture 7.14
(about Bockstein differentials); the computations in coweights $-9$ to $-2$ (Figure 14.4), which repeat Araki–Iriye's values
already in the atlas.

## Log, 2026-12-04 (Claude, the wider $C_2$ stable grid, lane D)

Dugger–Isaksen read as arXiv 1603.09305v1, Table 1 (p. 10) rendered at 600 dpi and read column by column; Guillou–Isaksen as
arXiv 2404.14627v1, as in the previous log section (Figure 14.5 from the PDF's vector data and at 300 dpi). Indices: Table 1's
column is the stem $s$, its row the Milnor–Witt degree $s-w$, so column $s$, row $m$ is $\pi^{C_2}_{s,s-m}$; Guillou–Isaksen's
coweight $c$ is $s-w$, so their $(s,c)$ is the atlas's $(s,s-c)$. The two readings agree wherever they overlap ($0\le s\le11$,
$-1\le s-w\le7$: Guillou–Isaksen's 2-completed group is the 2-primary part of Araki–Iriye's integral one at every cell).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Dugger–Isaksen (arXiv 1603.09305v1) | Table 1 (p. 10), rows $5$–$7$, columns $-2$–$11$; columns $8$–$11$, rows $-3$–$0$ (weight $11$–$14$) | the 52 values of `araki_iriye_wide_stems` (notation as in §5, p. 9) | `araki_iriye_wide_stems` |
| Guillou–Isaksen (arXiv 2404.14627v1) | Figure 14.5 (pp. 91–99), coweights $-1$–$7$, stems $12$–$21$ | the dots, lines and arrows from which the 50 values of `gi_c2_stable_stems` are read (method in the table's sketch) | `gi_c2_stable_stems` |
| GI v1 | §14.5, item (7) (p. 64) | "Horizontal arrows indicate infinite sequences of multiplications by ρ": a ρ-periodic class contributes its ρ-multiples in the lower stems of the same coweight | `gi_c2_stable_stems` (coweights 0, 6, 7) |
| Dugger–Isaksen | §1.2 (v1, p. 2) | the fixed point map $\pi_{s,w}\to\pi_{s-w}$ is split for $s\ge2w$ (Bredon) | cell notes of $(12,6),(12,5),(13,6),(14,7)$ |

The atlas's own steps (recorded in the table's sketch and cell notes): the reading of each group from the chart with
$2=h-\rho\eta$; in coweight $0$ the ρ-multiples of the classes $\eta^k$ (arrows at every $(k,k)$) continue each chain of
2-multiplications without end, which gives $\mathbb{Z}^\wedge_2$ at $(12,12),(13,13),(14,14)$; in coweight $7$ the four
ρ-periodic families starting in stems $14$–$17$ give the 2-completed $\pi^s_7=\mathbb{Z}/16$ below stem $14$ and one class each
above. Where $h x$ and $\rho\eta x$ are detected by the same dot and a dot of higher filtration exists, the extension is left
undecided and the cell open: $(15,12)$, $(16,12)$, $(17,12)$, $(15,8)$; where no dot of higher filtration exists ($(14,8)$, $(18,12)$)
$2x=0$.

Not entered from Dugger–Isaksen: the columns $s=12,13$ of Table 1 (announced without proof by Araki–Iriye), including $(12,14)$,
which stays open. Not entered from Guillou–Isaksen: the cells of weight $w>14$ (outside the widened grid; stems up to 25,
coweight up to 7), the four undecided cells above, and the items listed under the previous log section.

## Log, 2026-12-04 (Claude, Asok–Fasel–Hopkins, p-local A¹-homotopy and vector bundles, lane D)

Read as arXiv 2008.03363v3 (9 Apr 2025), on the rendered PDF pages 4–5 and 14–17; Asok–Fasel 2014 (Duke) re-read as arXiv
1204.0770v5 on the rendered page 29. AFH write $S^{a,b}=S^a\wedge\mathbb{G}_m^{\wedge b}$ ("not consistent with Voevodsky's notation",
p. 5), so their $\pi^{\mathbb{A}^1}_{a,b}$ is the atlas's $\pi_{a+b,b}$ and $\mathbb{A}^2\smallsetminus0=S^{1,2}$ is the atlas's $S^{3,2}$;
Asok–Fasel 2014 use the same indexing ($\pi_{2,3}(\mathrm{SL}_2)$ = the atlas's $\pi_{5,3}(S^{3,2})$).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Fasel–Hopkins (arXiv 2008.03363v3) | Conventions (p. 5); Introduction before Theorem 7 (p. 4) | $S^{a,b}=S^a\wedge\mathbb{G}_m^{\wedge b}$; $Q_{2n-1}\subset\mathbb{A}^{2n}$, $Q_{2n}\subset\mathbb{A}^{2n+1}$ the split quadrics, which have the $\mathbb{A}^1$-homotopy types of motivic spheres | `AsokFaselHopkins2025` (note), `afh_hopf_quadrics_complex` |
| AFH v3 | Proposition 2.2.1 and its proof (p. 14) | over $\mathbb{C}$, for every $i\ge0$, morphisms $Q_{4+2i}\to Q_{3+2i}$, $Q_{5+2i}\to Q_{3+2i}$ representing the $(2i+1)$-fold suspensions of the Hopf map and of its square; proof: $\Sigma_{\mathbb{G}_m}\eta\in\pi_{1,3}(\mathbb{A}^2\smallsetminus0)(\mathbb{C})\cong\mathrm{W}(\mathbb{C})=\mathbb{Z}/2$, $\tau\Sigma_{\mathbb{G}_m}\eta\colon\mathbb{P}^{1\wedge2}\to\mathbb{A}^2\smallsetminus0$ realizes to $\Sigma\eta$, composed with $\Sigma_{\mathbb{P}^1}\eta$ it realizes to the square of the Hopf map; written out for $i=0$ | `afh_hopf_quadrics_complex`, `pi_5_3_of_s_3_2_c` (implication) |
| AFH v3 | Remark 2.2.2 (p. 14) | AF14b Theorem 7.4 claimed realization $\pi_{2,3}(\mathrm{SL}_2)(\mathbb{C})\cong\mathbb{Z}/2\to\pi_5(S^3)$ is an isomorphism; its proof "is mistaken": it correctly gets $\mathbb{Z}/2$, but the lift composes $\Sigma_{\mathbb{G}_m}\eta$, whose source is not $\mathbb{P}^{1\wedge2}$; Proposition 2.2.1 supplies a correct proof | `pi_5_3_of_s_3_2_c`, erratum `asok_fasel_2014_thm_7_4_proof` (notes.md) |
| Asok–Fasel 2014 (arXiv 1204.0770v5) | Theorem 7.4 and its proof (p. 29) | realization $\pi_{2,3}(\mathrm{SL}_2)(\mathbb{C})\to\pi_5(S^3)=\mathbb{Z}/2$ and $\pi_{2,4}(\mathrm{SL}_2)(\mathbb{C})\to\pi_6(S^3)=\mathbb{Z}/12$ are isomorphisms; the first half's proof writes $\Sigma_{\mathbb{G}_m}\eta\colon\mathbb{P}^{1\wedge2}\to\mathbb{A}^2\smallsetminus0$ and composes it with $\Sigma_{\mathbb{P}^1}\eta$; the second half uses the fiber sequence $\mathrm{Sp}_2\to\mathrm{Sp}_4\to\mathrm{Sp}_4/\mathrm{Sp}_2$ and Borel–Serre, not that lift | `pi_5_3_of_s_3_2_c`, erratum (notes.md) |
| AFH v3 | Remark 2.2.7 (p. 17) | $\pi_{1,3}(\mathrm{SL}_2)\cong(\mathbf{K}^{MW}_2)_{-3}\cong\mathbf{W}$ over any field | agreement with `a2_minus_0_line` at $b=3$ (no change) |

Read but not entered (see notes.md): Theorem 2.2.3, Propositions 2.2.4 and 2.2.5, Remark 2.2.6, Example 2.2.8, Remark 2.2.9,
Lemma 2.2.10, Example 2.2.11 (pp. 14–17): $p$-local classes $\alpha_1$, $\tau\alpha_1$, $\alpha_1^2$, $\tau\alpha_1^2$ and the rational
vanishing $\pi_{i,j}(\mathbb{A}^m\smallsetminus0)_{\mathbb{Q}}=0$ for $j>m$.

## Log, 2026-12-04 (Claude, May et al. 1996 first-hand: equivariant Freudenthal and the orbit adjunction, lane F)

Read: May, *Equivariant homotopy and cohomology theory* (CBMS 91), as Konrad's copy of the manuscript ("Alaska notes", 435-page
scan without text layer), rendered at 130–200 dpi: PDF pp. 3–12 (contents), 22–24 (ms pp. 13–15), 102–105 (ms pp. 93–96), 124 and
127–132 (ms pp. 115, 118–123, Chapter XI by L. G. Lewis, Jr.). Locators are the manuscript's printed pages; agreement with the
published volume was not checked. Indices: $S^{p,q}=S^{(p-q)+q\sigma}$; for $V=\rho=1+\sigma$ and $Y=S^{p,q}$, $\rho^{C_2}\ne0$ and
$\rho^e\ne\rho^{C_2}$, so (1) gives $\nu(e)\le2c^e(Y)+1=2p-1$, $\nu(C_2)\le2c^{C_2}(Y)+1=2(p-q)-1$ and (2), for $K=e\subseteq H=C_2$, gives
$\nu(C_2)\le c^e(Y)=p-1$; with $\dim X^e=a$, $\dim X^{C_2}=a-b$ for $X=S^{a,b}$ these are exactly F-01's inequalities (bijective:
$a\le2p-2$, $a-b\le2(p-q)-2$, $a-b\le p-2$; onto: each bound one larger). No mismatch with F-01.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| May 1996 (manuscript) | Theorem IX.1.4 (ms p. 95) | $\eta\colon Y\to\Omega^V\Sigma^VY$ is a $\nu$-equivalence if $\nu(H)\le2c^H(Y)+1$ for $V^H\ne0$ and $\nu(H)\le c^K(Y)$ for $K\subseteq H$ with $V^K\ne V^H$; then $\Sigma^V\colon[X,Y]_G\to[\Sigma^VX,\Sigma^VY]_G$ is onto if $\dim X^H\le\nu(H)$, bijective if $\dim X^H\le\nu(H)-1$, for all $H$ | `c2_freudenthal_iso`, `c2_freudenthal_edge`, technique `equivariant_freudenthal` |
| May 1996 | IX §1 (ms p. 94) | $c^H(Y)$ the connectivity of $Y^H$, $-1$ if not path connected; the theorem "due first to Hauschild" | same |
| May 1996 | Definitions IX.2.1, IX.2.2, Corollary IX.2.3, Remark IX.2.4 (ms pp. 95–96) | complete universe ($V^\infty$, $V$ the regular representation, for $G$ finite); $\{X,Y\}_G=\mathrm{colim}_V[\Sigma^VX,\Sigma^VY]_G$; for $G$ finite, suspensions past some $V_0(X)$ are isomorphisms; $\pi^G_V(X)=\{S^V,X\}_G$ | `c2_freudenthal_iso`, map `stab_c2` |
| May 1996 | I (1.2), (1.3) (ms p. 14) | unbased: $G\mathcal{U}(K,X)\cong\mathcal{U}(K,X^G)$ and $G\mathcal{U}(X,K)\cong\mathcal{U}(X/G,K)$ for $K$ with trivial action | `c2_trivial_target_sign_row` |
| May 1996 | I (2.2), (2.3) and the paragraph after (2.7) (ms p. 15) | based: $G\mathcal{T}(K,X)\cong\mathcal{T}(K,X^G)$, $G\mathcal{T}(X,K)\cong\mathcal{T}(X/G,K)$ for a based space $K$; based homotopies are based $G$-maps $X\wedge I_+\to Y$ | `c2_fixed_points_trivial_source`, `c2_trivial_target_sign_row`, `c2_trivial_target_two_sign_row` |
| May 1996, Ch. XI (Lewis) | §2 (ms p. 119) | for $G=\mathbb{Z}/2$, $n\ge3$, $V$ the sign representation: $[S^n,S^n]_G=\mathbb{Z}$, $[S^{n+V},S^{n+V}]_G=\mathbb{Z}^2$ (superscript 2 on the rendered page), "simple calculations", no proof | `c2_sign_suspended_self_maps` |

The atlas's own steps: as in F-01 (dimensions and connectivities of representation spheres, persistence of the range under
$\rho$-suspension, cofinality of the multiples of $\rho$ in $\rho^\infty$); for the trivial target, the orbit spaces
$S^\sigma/C_2=[0,\infty]$ (contractible) and $S^{2\sigma}/C_2\cong S^2$ ($z\mapsto z^2$), $(X\wedge I_+)/C_2=(X/C_2)\wedge I_+$, the
group structures from the trivial coordinates, and the underlying map on the row $b=2$ (precomposition with a degree-2 map, so
multiplication by 2). Checks: the row $b=2$ meets `c2_freudenthal_iso` only at $a=p$ (outside the displayed window, $m=-2$), where
$\pi^{C_2}_{0,2}=\mathbb{Z}$ (Araki–Iriye) agrees with $\pi_p(S^p)$; for $a<p$ both rows give 0, as do `c2_unstable_vanishing` and
`c2_fixed_points_below_underlying`; on the column $k=0$, `c2_fixed_points_underlying_edge` (onto $\pi_{p-1}(S^p)=0$) agrees with the
zero of the row $b=1$.

Not entered from May 1996: Chapter XI §§3–5 (Lewis's suspension and Hurewicz theorems in terms of $V$-Mackey functors, ms
pp. 120 ff.; only §§1–4 up to Examples 4.2 were looked at; they describe $\sigma_W$ outside IX.1.4's range through the
$V$-Burnside category, which would need computations of that category for $C_2$); the rest of the book (not read).

## Log, 2026-12-04 (Claude, tom Dieck 1987 first-hand: equivariant obstruction theory and suspension, lane F)

Read: tom Dieck, *Transformation groups* (de Gruyter Studies in Mathematics 8, 1987), as Konrad's scan (324 pages, OCR text layer
used only to find pages), rendered at 120 dpi: PDF pp. 113–118 (printed pp. 103–108) and 128–131 (printed pp. 118–121). Indices:
$X=S^{a,b}$ is a $C_2$-complex with fixed cells of dimension $\le a-b$ and free cells of dimension $\le a$, so its cellular dimension
function is $\mathrm{Dim}\,X(C_2)=a-b$, $\mathrm{Dim}\,X(e)=a$ (= May's $\dim X^H$ here); for $Y=S^{p,q}$, $\mathrm{Hur}(Y^e)=p$ and
$\mathrm{Hur}(Y^{C_2})=p-q$ when $p>q$. For $V=\rho$, (2.9) gives $n(e)\le2p-1$, $n(C_2)\le\min(2(p-q)-1,\,p-1)$, and (2.6) turns
$\mathrm{Dim}\,X<n$ into F-01's bijective range and $\mathrm{Dim}\,X\le n$ into its onto range: the same as May's IX.1.4, no mismatch.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| tom Dieck 1987 (scan) | II, definitions before (2.5), (2.5) (p. 106) | $\nu$-connected $G$-maps ($f^H$ an ordinary $\nu(H)$-equivalence); cellular dimension $\mathrm{Dim}(X,A)(H)$; relative lifting of homotopies along a $\nu$-equivalence for $\mathrm{Dim}(X,A)\le\nu$ | `c2_unstable_vanishing` |
| tom Dieck 1987 | II (2.6) (p. 107) | $f\colon Y\to Z$ a $\nu$-equivalence, $X$ a $G$-complex: $f_*\colon[X,Y]_G\to[X,Z]_G$ onto if $\mathrm{Dim}\,X\le\nu$, bijective if $\mathrm{Dim}\,X<\nu$ | `c2_unstable_vanishing`, `c2_freudenthal_iso`, `c2_freudenthal_edge` |
| tom Dieck 1987 | II (2.8)–(2.10) (p. 108) | suspension on pointed $G$-homotopy sets; $\mathrm{Hur}(B)$; $\eta\colon Y\to\Omega^V\Sigma^VY$ is an $n$-equivalence if $n(H)\le2\,\mathrm{Hur}(Y^H)-1$ for $\dim V^H>0$ and $n(H)\le\mathrm{Hur}(Y^K)-1$ for $K\subset H$ with $\dim V^K>\dim V^H$ | `c2_freudenthal_iso`, `c2_freudenthal_edge`, technique `equivariant_freudenthal` |
| tom Dieck 1987 | II, conventions before (3.15), (3.15) (p. 119) | $n\ge1$, $Y$ $n$-simple and $(n-1)$-connected, $(X,A)$ relative $G$-complex free on $X\smallsetminus A$: every $G$-map $A\to Y$ extends over $X_n$, two extensions are homotopic rel $A$ on $X_{n-1}$; a homotopy on $A$ extends to one between the restrictions to $X_{n-1}$ (as BMS quote it in D-06/F-02) | `c2_fixed_points_below_underlying`, `c2_fixed_points_underlying_edge`, `c2_unstable_sign_target_vanishing`, technique `equivariant_obstruction_theory` |

The atlas's own steps: the cell structures and dimension functions above; (2.6) applied to $S^W\to*$ (a $\nu$-equivalence with
$\nu(e)=p$, $\nu(C_2)=p-q$) gives D-06's vanishing for unbased classes, the passage to based classes as in D-06; the applications of
(3.15) as in F-02.

Not entered from tom Dieck: (2.7) (the equivariant Whitehead theorem; BMS's "II Prop. 2.7" is this, not a vanishing statement, so
the vanishing is cited at (2.5)–(2.6)), (2.11) exercises, (3.10)–(3.14) and (3.16)–(3.18) (obstruction sequences and classification
by cohomology, no cell values without further work), §4 (degrees of maps between representation spheres, (4.11)–(4.19); a source for
$[S^V,S^V]^G$ in the stable range, not read in detail), the rest of the book (not read).

## Log, 2026-12-04 (Claude, Landweber 1969 first-hand: the Bredon–Landweber image, lane F)

Read: Landweber, *On equivariant maps between spheres with involutions*, Ann. of Math. 89 (1969) 125–137, as the JSTOR scan
(Konrad's PDF, 14 pages with cover), rendered at 110 dpi: journal pp. 125–126 in full, the rest through the text layer and
spot-rendered. Indices: $\Sigma^{p,q}$ has $p$ reversed and $q$ fixed coordinates, so it is the atlas's $S^{p+q,p}$; Landweber's
$\pi^S_{n,0}=\lim[\Sigma^{n+k,l},\Sigma^{k,l}]$ is $\pi^{C_2}_{n,n}$ (coweight 0) and $\varphi$ lands in $\pi^S_0=\mathbb{Z}$.
Check: $b_n$ from Landweber's definition equals the power of 2 in D-07's note (Guillou–Isaksen's form) for all $1\le n\le64$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Landweber 1969 (JSTOR scan) | §2, definitions of $a_n$, $b_n$ (pp. 125–126) | $a_n=2^{\theta(n)}$, $\theta(n)$ the number of $0<k<n$ with $k\equiv0,1,2,4\pmod 8$ (the order of $\widetilde{KO}(P^{n-1})$); $b_n=2a_n$ for $n\not\equiv0\ (4)$, $4a_n$ for $n\equiv0\ (4)$ | note `bredon_landweber_coweight_zero` |
| Landweber 1969 | Theorem 2.2 (p. 126) | the fixed point homomorphism $\varphi\colon\pi^S_{n,0}\to\pi^S_0\cong\mathbb{Z}$ has image $b_n\pi^S_0$ for $n>0$ (integral) | same |
| Landweber 1969 | Introduction (p. 125); §4, first paragraph (p. 130) | the theorem verifies a conjecture of Bredon; Bredon proved all but a factor 2 for $n\equiv0\ (4)$ and checked $n=4,8,12$ | same |

Not entered from Landweber: Theorem 2.1 (unstable form, maps $\Sigma^{n+k,l}\to\Sigma^{k,l}$: the fixed point degree is a multiple of
$b_n$; existence of degree $b_n$ only for some $k,l$, since the proof suspends to $k,l\equiv0\ (8)$; for $k=0$, $n=1$ every such
degree is 0, as the atlas's row `c2_trivial_target_sign_row` says. A divisibility of the image of the fixed point map is not a
map rule property the schema has); Corollary 2.3 (the forgetful map $\pi^S_{n,0}\to\pi^S_n$ is nonzero for $n\equiv1,2,3,7\ (8)$;
no `nonzero` property for map rules); Theorem 2.4, Corollary 2.5, §§5–6 (the groups $\lambda^S_{p,q}$ as cobordism groups and
stable (co)homotopy of stunted projective spaces; no cell values without those groups).

Also read, not entered: Bredon, *Equivariant cohomology theories*, LNM 34 (1967), Konrad's scan, Introduction (PDF p. 5): the case
of spheres with involutions was split off into the announcement *Equivariant stable stems* (Bull. AMS 73, 1967) and a separate
publication, so the notes contain no statement on the coweight-zero region; Chapter II (equivariant obstruction theory) was not
needed, tom Dieck (F-04) covers it.

## Log, 2026-12-04 (Claude, lane G: James 1955, the reduced product)

Read on the JSTOR scan (Annals of Math. 62 (1955), local copy from the papers folder); its text layer is OCR, so the
theorem was read on the page image of p. 183 (150 dpi).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| James 1955 (JSTOR scan) | Introduction, pp. 170–171 | the reduced product complex $A_\infty$ of a special complex $A$; for $A=S^n$ one cell in each dimension $mn$; canonical maps $A_\infty\to\Omega$, $\Omega$ the loops on the suspension of $A$ | reference `James1955`; technique `motivic_ehp` (summary citation) |
| James 1955 | Theorem (5.6), Corollary (5.7), p. 183; Corollary (5.8), p. 184 | a canonical map induces an isomorphism of the homotopy sequence of $(A_\infty,A)$ onto that of $(\Omega,A)$, likewise on singular homology, and on cohomology rings | same |

Nothing about groups of spheres is entered from James 1955; it is cited as the origin of the James model that the
motivic EHP technique imitates.

## Log, 2026-12-04 (Claude, classical stems: Wang–Xu, the 61-stem)

Read on the rendered PDF pages of arXiv 1601.02184v4 (14 Jun 2017); journal data from the bibliography of
Lin–Wang–Xu, arXiv 2412.10879v2.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Wang–Xu (arXiv 1601.02184v4) | Theorem 1.9 and the proof of its second claim (p. 3) | the 2-primary $\pi_{61}$ is $0$, so $S^{61}$ has a unique smooth structure; at odd primes the cokernel of $J$ vanishes in dimension 61 (Ravenel's table, quoted) | `classical_stable_pi_61`, `classical_stable_pi_61_two_primary` |
| Wang–Xu v4 | §2, p. 9 | $\pi_{61}=0$ reduced to $d_3(D_3)=B_3$, $d_5(A')=h_1B_{21}$ and a differential killing $gz$; "no elements left in the $E_\infty$-page of the 61-stem" | `classical_stable_pi_61`, `classical_stable_pi_61_two_primary` (sketch) |
| Wang–Xu v4 | Corollary 1.13 (p. 4) | the odd-dimensional spheres with a unique smooth structure are $S^1,S^3,S^5,S^{61}$ | `classical_stable_pi_61` (statement) |
| Wang–Xu v4 | Corollary 2.1 and proof (p. 9) | the 2-primary $\pi_{60}$ is $\mathbb{Z}/4$, generated by $\bar\kappa^3$ ($g^3$, $d_0^2l$ joined by a hidden 2-extension) | `classical_stable_pi_60`, `classical_stable_pi_60_two_primary` |
| Wang–Xu v4 | pp. 4–5, before Theorem 1.14; Theorem 1.14 and proof (p. 5) | Isaksen (quoted): $\pi_{56}$ has order 2, not 4, generated by a class in the image of $J$; $S^{56}$ has a unique smooth structure | `classical_stable_pi_56_two_primary` |
| Wang–Xu v4 | proof of Corollary 1.15 (p. 5) | at $p=2$, Barratt–Mahowald–Tangora (quoted): $\pi_{30}=\mathbb{Z}/2$ generated by $\theta_4$; May (quoted): the cokernel of $J$ in dimension 30 is $\mathbb{Z}/3$ at $p=3$ | `classical_stable_pi_30_two_primary` |
| Wang–Xu v4 | Proposition 1.12 and proof (p. 4) | $\bar\kappa^4\{w\}\neq0$ in $\pi_{125}\mathit{tmf}$, hence in $\pi_{125}S^0$ and in the cokernel of $J$; $S^{125}$ has no unique smooth structure | `classical_stable_pi_125_nonzero` |
| Wang–Xu v4 | §2, pp. 6–7 | history of the stem-wise computation; the Adams spectral sequence bounds $\pi_n$ from above, so differentials are the main problem at $p=2$ | technique `adams_spectral_sequence` |

The integral $\pi^s_{61}=0$ combines Theorem 1.9 with $\pi^s_{61}[1/2]=0$ as quoted from Ravenel in ORØ Example 1.6
(read for `oro_vanishing_real`); Ravenel was not read. Over the new base `two_primary` the 2-primary groups of stems 30,
56, 60 and 61 are entered as values; the stems 30 and 56 are Wang–Xu's quotations of Isaksen and of
Barratt–Mahowald–Tangora (secondary, the originals not read). Over `integral` the stems 60 and 125 stay `open_unknown`:
the source determines only the 2-primary part, respectively one nonzero class; stems 30 and 56 get no integral entry.

Not entered from Wang–Xu: the Adams differentials themselves (Theorems 3.1, 11.1, 12.1) and the Toda bracket
$\theta_5\in\langle2,\theta_4,\theta_4,2\rangle$ (Corollary 1.10; the atlas has no Adams charts or brackets); the
smooth-structure statements as such (Theorem 1.9 second claim, Corollaries 1.13, 1.15, Conjecture 1.17: no atlas of
exotic spheres; Corollary 1.13 is quoted in the statement of `classical_stable_pi_61`); the integral groups
$\pi^s_{30}$, $\pi^s_{56}$ (the odd parts are quoted only in pieces, from May and Ravenel; to be entered from those
sources); Remark 1.16 (Behrens–Hill–Hopkins–Mahowald,
quoted); and the computational history of §2.

## Log, 2026-12-04 (Claude, classical stems: Wang–Xu, the 51-stem)

Read on the rendered PDF pages of arXiv 1707.01620v2 (10 Dec 2018).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Wang–Xu 2018 (arXiv 1707.01620v2) | Abstract; Proposition 1.1 (p. 1) | a nontrivial 2-extension from $h_0h_3g_2$ to $gn$; the 2-primary $\pi_{51}$ is $\mathbb{Z}/8\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$, the last open 2-extension through the 61-stem | `classical_stable_pi_51`, `classical_stable_pi_51_two_primary` |
| Wang–Xu 2018 v2 | Corollary 1.2 and the sentence before it (p. 2); references (p. 15) | combined with Isaksen–Xu [7, Theorem 1.1]: the 2-primary $\pi_{51}$ is $\mathbb{Z}/8\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$, generators detected by $h_3g_2$, $P^6h_2$, $h_2B_2$ | `classical_stable_pi_51`, `classical_stable_pi_51_two_primary` |
| Wang–Xu 2018 v2 | Proposition 1.3, Corollary 1.4 (p. 2); proofs pp. 3–4 | $\sigma$-extension $h_3d_1\to N$ and $\eta$-extension $h_1g_2\to N$ (46-stem); $\eta$-, $\nu$-, $\sigma$-extensions to $gn$ (51-stem); $gn$ detects $\sigma^3\theta_4$ | `classical_stable_pi_51` (statement, sketch) |

Not entered from Wang–Xu 2018: the extensions in the 46-stem (Proposition 1.3, Lemma 2.2) and the Massey products of
Lemma 2.1 (the atlas has no Adams charts; the 46-stem group is not stated in the paper), Remark 1.5 and Remark 2.3 (a
gap in Isaksen's *Stable stems*, Lemmas 4.2.47 and 4.2.52, about two $\eta$-extensions; no atlas item rests on them),
and the method of §§3–6. The 2-primary group is entered over the base `two_primary`; the odd-primary part of $\pi^s_{51}$
is not in the paper, so the integral entry is `open_unknown` with the 2-primary group as a bound.

## Log, 2026-12-04 (Claude, classical stems: Xu, dimension 62)

Read on the rendered PDF pages of arXiv 1410.6199v1 (22 Oct 2014).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Xu 2016 (arXiv 1410.6199v1) | §1, p. 1 | $\theta_n\in\pi_{2^{n+1}-2}S^0$ is a class detected by $h_n^2$ when it survives; the strong problem asks for one with $2\theta_n=0$; $\theta_1,\theta_2,\theta_3=\eta^2,\nu^2,\sigma^2$ of order 2; $\theta_4$ exists with $2\theta_4=0$ (Mahowald–Tangora, quoted) | `classical_stable_pi_62_theta5` |
| Xu 2016 v1 | Theorem 1.1, Theorem 1.2 (p. 1); Corollary 1.3 (p. 2) | Barratt–Jones–Mahowald's induction (quoted); $\theta_4^2=0$; hence $\theta_5$ exists and can be chosen with $2\theta_5=0$ | `classical_stable_pi_62_theta5` |
| Xu 2016 v1 | Theorem 1.6 and proof (pp. 2–3); §2 (p. 3) | $g\circ f\colon S^{62}\to X\to S^0$ through a 4-cell complex realizes a $\theta_5$; the proof of Theorem 1.2 from Theorems 2.1, 2.2 and Lemmas 2.3, 2.4 | `classical_stable_pi_62_theta5` (sketch) |

Not entered from Xu 2016: the Toda brackets $\langle\theta_4,2,\sigma^2+\kappa\rangle$, $\theta_4=\langle2,\sigma^2+\kappa,2\sigma,\sigma\rangle$,
$\langle\theta_4,2,\sigma^2\rangle$ (Theorems 2.1, 2.2, 3.1), the products $\theta_4^2=0$ and $\sigma\pi_{53}=0$ (Theorem 1.2,
Lemma 2.3; the atlas records groups, not the ring structure), the Adams chart of stems 44–54 (p. 4), and Remarks 1.4, 1.5
with the discussion on p. 2 (Milgram's gap; the earlier, contradicted claims of Lin and Kochman). The group $\pi^s_{62}$ is not determined in the paper, so the entry
is `open_unknown` with the subgroup generated by $\theta_5$ as a bound.

## Log, 2026-12-04 (Claude, classical stems: Lin–Wang–Xu, dimension 126)

Read on the rendered PDF pages of arXiv 2412.10879v2 (22 Feb 2025).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Lin–Wang–Xu (arXiv 2412.10879v2) | Abstract, Theorem 1.1, Corollary 1.2 (p. 1) | framed manifolds of Kervaire invariant one exist in dimension 126; with Browder, Mahowald–Tangora, Barratt–Jones–Mahowald, Hill–Hopkins–Ravenel exactly in dimensions 2, 6, 14, 30, 62, 126 | `classical_stable_pi_126_theta6` |
| LWX v2 | Theorem 1.3 (Browder), Theorem 1.4 (p. 2); Questions 1.6, 1.7 (p. 3) | Kervaire invariant one in dimension $n$ iff $n=2^{j+1}-2$ and $h_j^2$ survives; $\theta_j\in\pi_{2^{j+1}-2}$ the detected classes; $h_6^2$ survives; open: a $\theta_6$ of order 2, a $\theta_5$ with $\theta_5^2=0$ | `classical_stable_pi_126_theta6` |
| LWX v2 | pp. 5–6 (strategy); Theorem 7.1 (p. 41); Proposition 7.8, 7.9 and the proof of Theorem 7.1 (p. 44) | the only possible nonzero differential on $h_6^2$ is $d_{12}(h_6^2)=h_1h_4x_{109,12}$; it would need an $\eta$-extension in stem 125 that Proposition 7.9 excludes | `classical_stable_pi_126_theta6` (sketch) |

Not entered from Lin–Wang–Xu: Corollary 1.5 (the surviving elements of the Adams 2-line; no Adams charts in the atlas),
the extension spectral sequence, the generalized Leibniz rule and Mahowald trick (§§2–6) and the machine-computed tables
of the Appendix (methods and Adams data, not groups), and Questions 1.6, 1.7 (questions, not conjectures; quoted in the
entry's statement and citations). The group $\pi^s_{126}$ is not determined in the paper, so the entry is
`open_unknown` with the class $\theta_6$ as a bound.

## Log, 2026-12-04 (Claude, classical stems: Bhattacharya–Bobkova–Quigley, 192-periodic families)

Read on the rendered PDF pages of arXiv 2404.10062v3 (26 Feb 2026).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| BBQ (arXiv 2404.10062v3) | Theorem 1, Remark 1.1 (p. 2) | for $m\in\{23,47,71,74,95,119,167\}$, $k\in\mathbb{N}$: an element of order 2 in stem $m+192k$ with trivial tmf-Hurewicz image; suggested detecting classes in the Adams chart | `bbq_192_periodic_not_tmf_detected` |
| BBQ v3 | Theorem 2 (p. 3); Theorems 3.11, 3.14 named there | the elements of Theorem 1 are nonzero in the $T(2)$- and $K(2)$-local stems at $p=2$ | `bbq_192_periodic_not_tmf_detected` (statement) |
| BBQ v3 | Theorem 3.5, proof of Theorem 1, Remark 3.6 (pp. 21–23) | the families $\{\bar s_{k-6+192i}:i\in\mathbb{N}\}$ start at $i=0$; Case (II) gives nonzero elements outside the Hurewicz image; the lifts $8\Delta,4\Delta^2,8\Delta^3,(\eta\Delta)^3,2\Delta^4,8\Delta^5,8\Delta^7$; the degree lists of the proof read 119, 114 where Theorem 1 and Remark 3.6 give 125, 120 | `bbq_192_periodic_not_tmf_detected` |
| BBQ v3 | Theorem 3, Remark 1.3 and the paragraph before them (p. 5) | elements of [BMQ] have order at most 8; there are simple 2-torsion elements with Hurewicz image $\Delta^{8k}x$, $k\ge0$, for nine listed $x$ | `bbq_192_periodic_tmf_detected_simple_torsion` |

The stems $m=17,20,42,65,68,80,90,116,164$ of Theorem 3 are the atlas's arithmetic from the degrees of the classes $x$
in $\pi_*\mathit{tmf}$; the cell $m=17$, $j=0$ is left out of that family because Toda's table determines $\pi^s_{17}$
(which contains $\mathbb{Z}/2$, consistent with the family).

Not entered from BBQ: the Corollary and Conjecture 1.2 on very exotic spheres (pp. 3–4; no atlas of exotic spheres, and
the conjecture is about manifolds, not a cell value), the $T(2)$- and $K(2)$-local stems as such (Theorems 3.11–3.15; no
such atlas), the tmf-homology computations of §2 (homotopy of $\mathit{tmf}\wedge X$, not of spheres), and Table 1
(periodicities of known families, quoted from the literature).

## Log, 2026-12-04 (Claude, classical unstable stems 20–33 at the prime 2: Yang–Hirato–Lee–Miyauchi–Mukai–Ohara)

Read on the rendered PDF pages of arXiv 2610.28447v4 (20 Nov 2026), a 291-page book; printed page numbers (printed p. 252
is PDF p. 270). Every group was read on the page image and then compared, by script, with the PDF's text layer; the one
disagreement of the first transcription ($\pi_{36}(S^4)$: four summands $\mathbb{Z}/2$ between $\mathbb{Z}/8$ and
$\mathbb{Z}/4$, not five) was settled on a 250 dpi crop of p. 268, as were six other lines where the text layer was garbled.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Yang et al. (arXiv 2610.28447v4) | Appendix B, preamble (p. 252) | everything 2-local: $\pi_i(S^n)\cong\pi_i(S^n_{\mathrm{int}})\otimes\mathbb{Z}_{(2)}$, stable groups $(\operatorname{colim}_k\pi_{k+r}(S^k_{\mathrm{int}}))\otimes\mathbb{Z}_{(2)}$; an ordered decomposition lists cyclic $\mathbb{Z}_{(2)}$-modules | all tables below |
| Yang et al. v4 | §3.2, Table 3.1 and the paragraphs after it (pp. 29–30) | sources: Toda (stems 0–19), Mimura–Toda 1963 (20), Mimura 1965 (21, 22), Mimura–Mori–Oda 1975 (23, 24), Oda 1979 (25–31, except $\pi_{40}(S^9)$, $\pi_{41}(S^{10})$, resolved by Inoue–Miyauchi–Mukai 2015), Miyauchi–Mukai 2017 (32); stem 33 for $2\le n\le8$ from Oda 1979, Prop. 9.20, extensions for $n=6,7,8$ resolved by Yang–Wu 2025, $n=9$ from Miyauchi–Mukai 2017 | citations of all tables (originals at second hand, not read) |
| Yang et al. v4 | Appendix B.2.1 (pp. 258–259) | $\pi_{n+20}(S^n)$, $2\le n\le22$, and $\pi^S_{20}=\mathbb{Z}/8$ | `mimura_toda_stem_20`, `stable_stems_20_32_two_primary` |
| Yang et al. v4 | Appendix B.3.1–B.3.2 (pp. 259–260) | $\pi_{n+k}(S^n)$, $k=21,22$, $2\le n\le k+2$, and $\pi^S_{21}$, $\pi^S_{22}$ | `mimura_stems_21_22`, `stable_stems_20_32_two_primary` |
| Yang et al. v4 | Appendix B.4.1–B.4.2 (pp. 260–262) | $\pi_{n+k}(S^n)$, $k=23,24$, $2\le n\le k+2$, and $\pi^S_{23}$, $\pi^S_{24}$ | `mimura_mori_oda_stems_23_24`, `stable_stems_20_32_two_primary` |
| Yang et al. v4 | Appendix B.5.1–B.5.7 (pp. 263–268) | $\pi_{n+k}(S^n)$, $25\le k\le31$, $2\le n\le k+2$, and $\pi^S_{25},\dots,\pi^S_{31}$ | `oda_stems_25_31`, `stable_stems_20_32_two_primary` |
| Yang et al. v4 | Appendix B.6.1 (pp. 268–269) | $\pi_{n+32}(S^n)$, $2\le n\le34$, and $\pi^S_{32}=(\mathbb{Z}/2)^4$ | `miyauchi_mukai_stem_32`, `stable_stems_20_32_two_primary` |
| Yang et al. v4 | Appendix B.7 (p. 269) | $\pi_{n+33}(S^n)$, $2\le n\le9$ | `stem_33_low_spheres` |

The atlas's own checks, in Python on the transcription: every stem $20\le k\le32$ has a group for each $2\le n\le k+2$ and
the group at $n=k+2$ equals the listed stable group; $\pi_{k+2}(S^2)$ equals $\pi_{k+1}(S^3)$ of the previous stem
(Hopf) for $21\le k\le33$, and $\pi_{22}(S^2)=\mathbb{Z}/4\oplus\mathbb{Z}/2$ is the 2-part of Toda's
$\pi_{22}(S^3)=\mathbb{Z}/132\oplus\mathbb{Z}/2$; a $\mathbb{Z}_{(2)}$ summand occurs exactly at $n=k+1$ for odd $k$.
The stable 30-stem ($\mathbb{Z}/2$) agrees with `classical_stable_pi_30_two_primary` and is not repeated in the table.

Not entered from Yang et al.: the main results, the 2-primary groups $\pi_i(SO(n))$ for $23\le i\le28$ and some
$\pi_{29}(SO(n))$ (Chapters 8–14; no atlas for Lie groups); the theory of Toda brackets and its exercises (Chapters 1–7);
Appendix A (generator names and composition relations; the atlas has no compositions); the generators of the groups in
Appendix B (the names depend on Appendix A and on Oda's renamings, p. 262; the cells hold the groups only); the stems 0–19
of Appendix B (already in the atlas integrally from Toda's tables, whose 2-primary parts they are; not compared cell by
cell); Oda's 1986 orders of generators in the 18-stem (p. 30; stem 18 is in Toda's table); Chapter 15 on the unstable
Adams spectral sequence (no values).

## Log, 2026-12-04 (Claude, the 33-stem at the prime 2: Yang–Wu)

Read on the rendered PDF pages of arXiv 2406.08621v5 (4 Jul 2024), 6 pages.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Yang–Wu (arXiv 2406.08621v5) | Theorem 1.1 (p. 2); Proposition 2.5 (p. 5) | localized at 2: $\pi_{39}(S^6)\cong\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$ with $\kappa'_6$ of order 4, $\pi_{40}(S^7)\cong\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$, $\pi_{41}(S^8)\cong\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$ (Oda's extension problems) | `stem_33_low_spheres` (citation) |
| Yang–Wu v5 | Lemma 2.4 and its proof (p. 4) | $2\kappa'_6=\nu_6\sigma_9\nu_{16}\bar\kappa_{19}$; "In fact, $\pi^S_{33}(S^0)\approx(\mathbb{Z}/2)^5$" (quoting Barratt–Mahowald–Tangora, p. 315) | `classical_stable_pi_33_two_primary` |
| Yang–Wu v5 | Lemma 2.6 and the paragraph after it (p. 5) | Thomeier's Satz 1.2 (quoted): from $G=\pi^S_{8k+1}$ the eight groups $\pi_{n+8k+1}(S^n)$, $8k-4\le n\le8k+3$, are $G$, $G\oplus\mathbb{Z}/2$, $G\oplus(\mathbb{Z}/2)^2$ or $G\oplus\mathbb{Z}$; $\pi^S_{33}\approx(\mathbb{Z}/2)^5$ again | `yang_wu_stem_33_near_stable` (sketch) |
| Yang–Wu v5 | Corollary 2.7, Table 1 (p. 5) | localized at 2, $\pi_{33+n}(S^n)$ for $2\le n\le9$ and $28\le n\le35$; the caption says "$n\ge27$" but the table starts at $n=28$ | `yang_wu_stem_33_near_stable`, `stem_33_low_spheres` (citation) |

The atlas's own checks: the eight groups for $28\le n\le35$ are what Lemma 2.6 gives with $k=4$, $G=(\mathbb{Z}/2)^5$; the
lemma also reproduces Toda's tables in stems 9 and 17 (all 16 cells) and the book's stem 25 at the prime 2 (A-06). The
groups for $2\le n\le9$ in Table 1 equal those of the book's Appendix B.7, and Remark 2.1 (p. 3: $\pi_{34}(S^5)$,
$\pi_{35}(S^6)$, $\pi_{36}(S^7)$, $\pi_{36}(S^4)$) agrees with the book's stems 29 and 32 (A-06).

Not entered from Yang–Wu: the Toda-bracket relations and the generators (Lemmas 2.2–2.4, Remark 2.1, Proposition 2.5
as spans; the atlas has no compositions, and the groups of Remark 2.1 are already in A-06's tables, from the book);
Thomeier's theorem as a family for every $k$ (quoted, not read; better entered from Thomeier itself, and for $k=1,2$ its
cells are Toda's); the problem in §2.5 (a question, not a conjecture).

## Log, 2026-12-04 (Claude, stable stems to 90: Isaksen–Wang–Xu, PNAS)

Read on the rendered PDF pages of arXiv 2001.04247v1 (13 Jan 2020); journal data from the bibliography of
Burklund–Isaksen–Xu (arXiv 2408.00987v1), DOI from the arXiv record.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Isaksen–Wang–Xu, PNAS (arXiv 2001.04247v1) | Theorem 2.1 and the paragraphs after it (p. 3) | Table 1 describes $\pi_k$ for $k\le90$; $n$ is $\mathbb{Z}/n$, $n\cdot m$ a direct sum, $n^j$ $j$ copies; each group is the direct sum of the 2-primary $v_1$-torsion, the odd-primary $v_1$-torsion and the $v_1$-periodic part; columns 1 and 3 give the 2-primary component | all items below |
| IWX PNAS v1 | Table 1 (pp. 3–5) | the three columns for $k=1,\dots,90$; alternatives ("or") in rows 70, 71, 82–87, 90 | `iwx_stable_stems_20_90`; `classical_stable_pi_{51,60,62}_iwx`; the open entries `classical_stable_pi_{70,71,82,…,87,90}_iwx` |
| IWX PNAS v1 | Section 7 (pp. 11–12) | four undetermined Adams differentials; the alternatives come in linked pairs 70/71, 82/83, 84/85, 86/87 (orders of the 2-primary $v_1$-torsion) | the open entries (statements, bounds) |

Every row was read on the page images and compared, by script, with the PDF text layer (they agree; the four rows
that wrap over two lines were checked by eye). The atlas's own checks: rows 1–19 agree with Toda's table
(`toda_stable_stems`) after normalizing the groups; the 2-primary parts of rows 20–33, 51, 56, 60, 61 agree with the
2-primary cells of A-01, A-02, A-06 and A-07; row 61 ($0$) agrees with `classical_stable_pi_61`.

Not entered from Isaksen–Wang–Xu (PNAS): rows 1–19 (Toda's table holds them and agrees) and row 61 (in the atlas,
agrees); Table 2 (the 2-primary $v_1$-periodic groups, quoted from Adams; they are the third column's 2-parts);
Figure 1 (a chart); Theorem 1.1 (classical structure results already in the atlas: $\pi_k=0$ for $k<0$, $\pi_0=\mathbb{Z}$,
finiteness); Theorem 6.1 and the description of the method (§§4–6, no values); the separate 2-primary cells for
$34\le k\le90$ (they follow from the integral cells, which hold more).

## Log, 2026-12-04 (Claude, stems 82 and 83 at 2; 70 and 71: Burklund–Isaksen–Xu)

Read on the rendered PDF pages of arXiv 2408.00987v1 (2 Aug 2024); pages 1, 2, 5 and 14 as images, the rest in the
text layer.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Burklund–Isaksen–Xu (arXiv 2408.00987v1) | Theorem 1.1 (p. 1) | the 2-primary component of $\pi_{82}$ is $(\mathbb{Z}/2)^6\oplus\mathbb{Z}/8$, that of $\pi_{83}$ is $(\mathbb{Z}/2)^3\oplus(\mathbb{Z}/8)^2$ | `classical_stable_pi_82_two_primary`, `classical_stable_pi_83_two_primary`, `classical_stable_pi_82_bix`, `classical_stable_pi_83_bix` |
| BIX v1 | Table 1 (p. 2); Theorem 2.17 (p. 14) | $h_6g+h_2e_2$ in stem 83 detects a synthetic class, so it is a permanent cycle ($d_9=0$) | the two 2-primary entries |
| BIX v1 | §1.2 (p. 5) | the IHÉS values of $\pi_{70}$, $\pi_{71}$ are incorrect; the 2-primary $v_1$-torsion is $(\mathbb{Z}/2)^6\oplus\mathbb{Z}/4$ and $(\mathbb{Z}/2)^5\oplus\mathbb{Z}/4\oplus\mathbb{Z}/8$; the underlying $d_5$ is "not proved in this manuscript" (machine computations, a personal communication) | `classical_stable_pi_70_iwx`, `classical_stable_pi_71_iwx` (replaced: citation added, still open) |
| Isaksen–Wang–Xu, PNAS (arXiv 2001.04247v1) | Table 1, rows 82, 83 (p. 5) | the odd-primary and $v_1$-periodic columns (read for A-08) | the two integral entries |

Atlas checks: BIX's 2-primary values are PNAS alternative (1) for 82 and 83 (column 1 plus the 2-part of column 3:
$\mathbb{Z}/2$ in 82, $\mathbb{Z}/8$ in 83) and alternative (2) for 70 and 71, consistent with the pair linkage of
PNAS §7 (orders 256/64 for 82/83, 256/1024 for 70/71). The integral sums are the atlas's own combination of the two
sources.

Not entered from Burklund–Isaksen–Xu: Tables 1–4 (Adams differentials, hidden extensions, synthetic elements and Toda
brackets in the $\mathbb{F}_2$-synthetic Adams spectral sequence; the atlas holds groups, not these); the remark in §1.2
that a hidden 2-extension in IWX's Table 15 (stem 70) is incorrect (no atlas item holds it); Lemma 2.x and the
6-cell complex of §2 (construction, no values); the $\mathbb{C}$-motivic remarks in §3 (statements about
differentials and extensions, not groups).

## Log, 2026-12-04 (Claude, classical unstable: Serre's thesis, 1951)

Read in a JSTOR scan of the journal version (Annals 54, 1951), Chapter V: page images of pp. 494, 496–498, text of
pp. 489–493.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Serre 1951 (journal) | Ch. V, no. 1 (pp. 489–490) | the spaces $X_n$, $T_n$: universal covers and loop spaces killing $\pi_1,\dots,\pi_n$; $\pi_i(X_n)=\pi_{i+n}(X)$ | note `serre_finiteness` |
| Serre 1951 | Ch. V, Proposition 3 and its proof (p. 494) | $\pi_i(S^n)$ finite for $i>n$, $n$ odd; rationally the higher homotopy vanishes | note `serre_finiteness` |
| Serre 1951 | Ch. V, Proposition 4 and the Example (pp. 496–497) | $m\ge3$ odd: $\pi_i(S^m)\otimes\mathbb{F}_p=0$ for $m<i<m+2p-3$, $=\mathbb{F}_p$ for $i=m+2p-3$; $\pi_6(S^3)\otimes\mathbb{F}_3=\mathbb{F}_3$, known to Steenrod (unpublished) | note `first_p_torsion` |
| Serre 1951 | Ch. V, no. 6, Lemma 7, Corollaries 1–4 (pp. 497–498) | the Stiefel manifold $W_{2m-1}$ of unit tangent vectors; $\pi_i(S^m)$, $m$ even, finite except $\pi_{2m-1}(S^m)=\mathbb{Z}\oplus$ finite; $p$-components | note `serre_finiteness`, note `first_p_torsion` |
| Serre 1951 | Ch. V, Proposition 5 (p. 498) | summary: finite except $\pi_{2n-1}(S^n)$, $n$ even; $p$-component of $\pi_i(S^n)$ ($n\ge3$) zero for $i<n+2p-3$, cyclic of order $p^k$, $k\ge1$, for $i=n+2p-3$ | both notes |

Not entered as values: the paper determines no group $\pi_i(S^n)$ completely (only finiteness, the vanishing of
$p$-components below stem $2p-3$ and a nonzero cyclic $p$-component in stem $2p-3$). Chapters I–IV (the spectral sequence
itself, loop-space homology) and VI (Eilenberg–MacLane spaces) are not about the groups of spheres.

## Log, 2026-12-04 (Claude, Serre's class theory applied to spheres: Annals 58, 1953)

Read on the page images (250 dpi for the statements used) of a JSTOR scan of the journal version (Ann. of Math. 58
(1953), 258–294); Chapter IV (pp. 278–287) in full, the rest for orientation. The text layer is OCR; statements were
checked on the image.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Serre 1953 (Annals, journal) | Ch. IV, Proposition 7 (p. 283) | the $p$-component of $\pi_i(S^3)$ is $0$ for $i<2p$ and $\mathbb{Z}/p$ for $i=2p$ | not entered ($p$-primary; see notes.md) |
| Serre 1953 | Ch. IV, Proposition 10 and its proof (p. 284) | $\pi_{n+1}(S^n)\cong\pi_{n+2}(S^n)\cong\mathbb{Z}/2$ for $n\ge3$; $\pi_6(S^3)$ has 12 elements | `serre_stem_1`, `serre_stem_2`; citation of `toda_unstable_table` |
| Serre 1953 | Ch. IV, Remark 3 after Proposition 10 (p. 285) | the method does not show that $\pi_6(S^3)$ is cyclic | citation note of `toda_unstable_table` |
| Serre 1953 | Ch. IV, Proposition 11 (p. 285) | for $n\ge3$ odd and $p$ an odd prime: the $p$-component of $\pi_i(S^n)$ is $0$ for $i<n+2p-3$, $\mathbb{Z}/p$ at $i=n+2p-3$, $0$ for $n+2p-3<i<n+4p-6$; the $p$-components of $\pi_{4p-3}(S^3)$, $\pi_{4p-2}(S^3)$ are $\mathbb{Z}/p$ | not entered ($p$-primary) |
| Serre 1953 | Ch. IV, Corollary to Proposition 11 (p. 285) | $\pi_7(S^3)$, $\pi_8(S^3)$ are 2-groups; $\pi_9(S^3)\cong\mathbb{Z}/3\oplus$ 2-group; $\pi_{10}(S^3)\cong\mathbb{Z}/15\oplus$ 2-group | citation of `toda_unstable_table` |
| Serre 1953 | Ch. IV, Note (p. 286) | the results were first obtained (and announced) by H. Cartan; J. C. Moore found the proof independently | citation note of `toda_unstable_table`, reference note |

The atlas's own step: the families $\pi_{n+1}(S^n)\cong\pi_{n+2}(S^n)\cong\mathbb{Z}/2$, $n\ge3$, agree with every
explicit integral cell in the window (Hatcher's and Toda's tables, $n\le20$); the cells $\pi_i(S^3)$, $i\le10$, of
Hatcher's table are consistent with Proposition 10 and the Corollary to Proposition 11. The strict validator compares the
families with the explicit cells (W063/E062): no finding.

Not entered from Serre 1953: Propositions 7 and 11 and their consequences for even spheres (Remark 4, p. 286) and the
splitting of Proposition 3, Corollary 2 (all $p$-primary: the atlas has no $p$-local base yet); Chapter V on Lie groups
(no atlas); the class theory of Chapters I–III (foundations, no values). The finiteness of $\pi_i(S^n)$ is not in this
paper (it is quoted from Serre's thesis).

## Log, 2026-12-04 (Claude, the 3- and 4-stems: Serre, Comment. Math. Helv. 27, 1953)

Read on the page images of a scan of the whole volume 27 of Commentarii Mathematici Helvetici (361 pages, no text
layer); the article "Cohomologie modulo 2 des complexes d'Eilenberg-MacLane" is on printed pp. 198–232 (PDF pages
203–237; received 16 January 1953). Located by rendering pages at 40–50 dpi; the statements used were read at 150 dpi.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Serre 1953 CMH (journal) | Introduction (p. 198) | §2 the mod 2 cohomology of $K(\Pi,q)$; §3 infinitely many nonzero homotopy groups of a simply connected finite polyhedron with nonzero mod 2 homology; §5 the groups $\pi_{n+3}(S^n)$, $\pi_{n+4}(S^n)$ | reference note |
| Serre 1953 CMH | no. 38, Corollary and footnote 10 (p. 229) | $\pi_6(S^3)\cong\mathbb{Z}/12$; also follows from Barratt–Paechter's announcement that $\pi_6(S^3)$ contains $\mathbb{Z}/4$; Rokhlin announced results equivalent to no. 40 | citation of `toda_unstable_table`, reference note |
| Serre 1953 CMH | no. 40 (pp. 229–230) | $\pi_7(S^4)\cong\mathbb{Z}\oplus\mathbb{Z}/12$; $\pi_8(S^5)\cong\mathbb{Z}/24$ generated by $E\nu'_4$; by suspension $\pi_{n+3}(S^n)\cong\mathbb{Z}/24$ for $n\ge5$ | `serre_stem_3_stable` |
| Serre 1953 CMH | no. 41 (pp. 230–231) | $\pi_7(S^3)\cong\mathbb{Z}/2$, $\pi_8(S^4)\cong(\mathbb{Z}/2)^2$, $\pi_9(S^5)\cong\mathbb{Z}/2$ generated by $[\iota_5,\iota_5]$, which suspends to 0; hence $\pi_{n+4}(S^n)=0$ for $n\ge6$ | `serre_stem_4_stable` |
| Serre 1953 CMH | Théorème (p. 231) | summary of nos 38–41 | citations of both families and of `toda_unstable_table` |
| Serre 1953 CMH | no. 42, Remark 2 (p. 231) | the same method gives $\pi_8(S^3)\cong\mathbb{Z}/2$ and $\pi_9(S^3)\cong\mathbb{Z}/3$; details omitted | citation of `toda_unstable_table` |

The atlas's own step: the two families agree with every explicit integral cell of Hatcher's and Toda's tables in the
window ($5\le n\le20$ resp. $6\le n\le20$); the strict validator finds nothing.

Not entered from Serre CMH: §§1–4 (the cohomology of Eilenberg–MacLane complexes, Steenrod squares and the
transgression; no atlas for them); the theorem of §3 (no cell form for "nonzero for infinitely many $i$"; see notes.md);
the generators.

## Log, 2026-12-04 (Claude, the 20-stem at all primes: Mimura–Toda 1963)

Read on the page images of the journal version (J. Math. Kyoto Univ. 3-1 (1963), 37–58, received July 10, 1963), a scan
whose text layer is an unreliable OCR. Every group entered was read on a 300 dpi rendering of pp. 37–38; the text layer
was used only to find the passages.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura–Toda 1963 (journal) | Theorem (pp. 37–38) | the integral groups $\pi_{n+20}(S^n)$ for $2\le n\le22$, and $G_{20}\cong\mathbb{Z}/24$ for the stable group; $Z_m$ is cyclic of order $m$ | `mimura_toda_1963_stem_20` (all 21 cells), `MimuraToda1963` (reference record) |
| Mimura–Toda 1963 | Introduction (p. 38) and §XVI (i) (pp. 45–55) | the 2-primary components $\pi^n_{n+20}$ are computed in §XVI (i) | citation of `mimura_toda_1963_stem_20`; replaced citation of `mimura_toda_stem_20` |
| Mimura–Toda 1963 | §XVI (ii), Theorems 16.7 and 16.8 (pp. 55–57) | odd components: for $S^{2m+1}$ the 3-component is $0$ ($m=1$) or $\mathbb{Z}/3$ ($m\ge2$), the $p$-components for $p\ge5$ vanish; for $S^{2m}$ the odd components are $\mathbb{Z}/3$ ($m=6,8$, $m\ge10$), $(\mathbb{Z}/3)^2$ ($m=4,9$), $\mathbb{Z}/15\oplus\mathbb{Z}/3$ ($m=3,7$), $\mathbb{Z}/33$ ($m=1$), $\mathbb{Z}/63\oplus\mathbb{Z}/3$ ($m=5$), $0$ ($m=2$) | citation of `mimura_toda_1963_stem_20` |

The atlas's own checks, in Python on the transcription: the 2-part of every integral group equals the 2-primary group of
A-06's `mimura_toda_stem_20` (21 of 21; Yang et al., Appendix B.2.1); the odd part of every integral group equals the
group of Theorem 16.7 or 16.8 (21 of 21); $\pi_{22}(S^2)\cong\mathbb{Z}/132\oplus\mathbb{Z}/2$ equals Toda's
$\pi_{22}(S^3)$ (Hopf); $\pi_{42}(S^{22})\cong\mathbb{Z}/24$ equals $G_{20}$ and the integral stable cell
$\pi^s_{20}\cong\mathbb{Z}/24$ already in the atlas (K-03, and A-08's 2- and 3-parts).

Not entered from Mimura–Toda: the generators of the groups (the cells hold groups only); the relations among compositions
and Toda brackets of §§I–XV (the atlas has no compositions); the groups $\pi_{n+i}(S^n)$, $i<20$, used along the way
(Toda's tables, already in the atlas).

## Log, 2026-12-04 (Claude, the 2-primary stems 25–33: Oda's announcements of 1977)

Read on the page images of the journal versions (Proc. Japan Acad. 53, Ser. A, No. 6, pp. 202–205, communicated
Nov. 12, 1977; No. 7, pp. 215–218, communicated Dec. 12, 1977). The text layer is OCR and garbles most subscripts;
every group was read on 300 dpi crops and transcribed by hand, then compared by script with the cells of A-06 and A-07.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Oda 1977 I (journal) | introduction and footnote (p. 202) | announces, with generators, the 2-components $\pi^n_{n+k}$ for $25\le k\le28$ and all $n$, omitting $n=2,4,8$ (immediate from Toda's Proposition 4.4); proofs to follow | `Oda1977I`, statement of `oda_stems_25_31` |
| Oda 1977 I | §1 (pp. 202–203), §2 (pp. 203–204), §3 (p. 204), §4 (pp. 204–205) | the groups of the 25-, 26-, 27- and 28-stems | cell notes and citation of `oda_stems_25_31`; stable cells $k=25,\dots,28$ in A-12 |
| Oda 1977 II (journal) | introduction (p. 215) | $\pi^n_{n+29}$, $\pi^n_{n+30}$ for all $n$, $\pi^n_{n+31}$ for $n\le29$, $\pi^n_{n+32}$, $\pi^n_{n+33}$ for $n\le8$; $\pi^9_{40}$ not determined completely, extensions of $\pi^{10}_{41}$ and of $\pi^n_{n+33}$ ($n=6,7,8$) not settled | `Oda1977II`, statements |
| Oda 1977 II | §5 (pp. 215–216), §6 (pp. 216–217), §7 (pp. 217–218) | the 29-, 30- and 31-stems; in §7 $\pi^9_{40}$ with a summand "0 or $Z_2$" and $\pi^{10}_{41}$ with "$Z_4$ or $Z_2\oplus Z_2$" (p. 217) | cell notes and citation of `oda_stems_25_31`; stable cell $k=29$ in A-12 |
| Oda 1977 II | §8 (p. 218) | $\pi^n_{n+32}$ for $n=3,5,6,7$; $\pi^n_{n+33}$ for $n=3,5$, and for $n=6,7$ with an extension "$Z_2\oplus Z_2$ or $Z_4$" left open | `miyauchi_mukai_stem_32`, `stem_33_low_spheres` |

The atlas's own step, in Python on the transcription: 186 groups compared with the 2-primary cells of A-06
(`oda_stems_25_31`, `miyauchi_mukai_stem_32`) and A-07 (`stem_33_low_spheres`) as multisets of cyclic orders. 185
agree (for $\pi_{40}(S^9)$, $\pi_{41}(S^{10})$, $\pi_{40}(S^7)$ one of Oda's alternatives). One disagrees:
$\pi_{39}(S^6)$, of order $2^7$ in Oda II, §8, and $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$, of order $2^8$, in A-07
(Yang–Wu, from Oda 1979, Proposition 9.20). Not settled here; recorded in the cell note and in notes.md.

Not entered from Oda 1977: the generators and their Hopf invariants, the relations among compositions, and the Toda
brackets defining new elements (the atlas has no compositions); the groups for $n=2,4,8$ (not given there).

## Log, 2026-12-04 (Claude, lane G: Inoue–Mukai 2012, the 31-stem on S^9 and S^10)

Read in arXiv 1210.0995v1 (3 Oct 2012, the only version); Theorem 1.1 on the 300 dpi page image of p. 2, Oda's open
alternatives (1.1), (1.2) on p. 1 in the text layer.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Inoue–Mukai (arXiv 1210.0995v1) | Introduction, (1.1)–(1.2), p. 1 | Oda (1979, Theorem 3(c)) leaves a summand $G_1\in\{\mathbb{Z}/2,0\}$ of $\pi^9_{40}$ and $G_2\in\{(\mathbb{Z}/2)^2,\mathbb{Z}/4\}$ in $\pi^{10}_{41}$ open; $\pi^n_k$ = torsion-free part plus 2-primary component | reference `InoueMukai2012` |
| Inoue–Mukai (arXiv 1210.0995v1) | Theorem 1.1, p. 2 | (i) $\bar\nu_9\nu_{17}\bar\kappa_{20}=0$ and $\pi^9_{40}\cong(\mathbb{Z}/2)^4\oplus\mathbb{Z}/16$; (ii) $\delta_{10}\sigma_{34}=2\kappa^*_{10}$ and $\pi^{10}_{41}\cong\mathbb{Z}/8\oplus\mathbb{Z}/16\oplus\mathbb{Z}/4$ | `oda_stems_25_31`, cells $(n,i)=(9,40)$, $(10,41)$ (citation added; values unchanged, both agree) |

The 2-part of A-42's integral $\pi_{40}(S^9)\cong\mathbb{Z}/4080\oplus\mathbb{Z}/6\oplus(\mathbb{Z}/2)^3$ is
$\mathbb{Z}/16\oplus(\mathbb{Z}/2)^4$, the same group (the atlas's arithmetic).

## Log, 2026-12-04 (Claude, classical unstable stems 21 and 22: Mimura 1965)

Read on the 300 dpi page images of the journal version (J. Math. Kyoto Univ. 4-2 (1965) 301–326), a scan supplied by
Konrad; the text layer is OCR and was not used for any number. Printed page numbers (PDF p. 1 is p. 301).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura 1965 (journal) | Introduction, Theorem A (pp. 301–302) | the 2-primary components $\pi^n_{n+21}$, $2\le n\le23$, with generators, and $(G_{21}:2)\cong(\mathbb{Z}/2)^2$; $\pi^{22}_{43}\cong\mathbb{Z}\oplus(\mathbb{Z}/2)^2$ | `mimura_1965_stems_21_22`, `mimura_stems_21_22` |
| Mimura 1965 | Theorem B (pp. 302–303) | the 2-primary components $\pi^n_{n+22}$, $2\le n\le24$, and $(G_{22}:2)\cong(\mathbb{Z}/2)^2$; $\pi^{14}_{36}\cong\mathbb{Z}/16\oplus(\mathbb{Z}/2)^3$ | `mimura_1965_stems_21_22`, `mimura_stems_21_22` |
| Mimura 1965 | §8, p. 321 | $\pi^{14}_{36}=\{\sigma^{*\prime\prime},\omega_{14}\nu^2_{30},\varepsilon_{14}\kappa_{22},\nu_{14}\bar\sigma_{17}\}\cong\mathbb{Z}/16\oplus(\mathbb{Z}/2)^3$ in the computation | `mimura_1965_stems_21_22` (cell $n=14$, $i=36$) |
| Mimura 1965 | Appendix, p. 325 | odd components quoted from Toda, "On iterated suspensions" (then to appear): of $\pi_{2m+22}(S^{2m+1})$: $\mathbb{Z}/3$ for $m=2,3,4$, else $0$; of $\pi_{2m+23}(S^{2m+1})$: $\mathbb{Z}/105,\mathbb{Z}/45,\mathbb{Z}/9,\mathbb{Z}/9,\mathbb{Z}/3$ for $m=1,\dots,5$, $0$ for $m\ge6$; even $n$ by Serre's isomorphism | `mimura_1965_stems_21_22` |
| Mimura 1965 | Appendix, Table of $\pi_{n+21}(S^n)$ and $\pi_{n+22}(S^n)$ (pp. 325–326) | the integral groups for $n=1,\dots,23$ and $n\ge24$ | `mimura_1965_stems_21_22` (transcribed from here) |

One disagreement inside the paper: the Appendix table prints $\pi_{36}(S^{14})\cong16+(2)^2$, Theorem B and the
computation on p. 321 give $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^3$ (four generators); neither has an odd part. The atlas
enters Theorem B's group and says so in the cell's note; Yang et al. (Appendix B.3.2, as transcribed in A-06) agree with
Theorem B.

The atlas's own checks, in Python on the transcription: the 2-parts of all 45 Appendix groups ($2\le n\le k+2$) equal
Theorems A and B except $\pi_{36}(S^{14})$; the odd parts for odd $n$ equal the quoted odd components; for even $n=2m$ the
odd parts equal those of $\pi_{n+k-1}(S^{n-1})\oplus\pi_{n+k}(S^{4m-1})$ (Serre's isomorphism) computed from this table,
Toda's tables, the stable stems and $\pi_{23}(S^3)$ of Mimura–Toda (all 23 even cells agree); Theorems A and B agree with
all 45 cells of `mimura_stems_21_22` (Yang et al.); the stable cells ($(\mathbb{Z}/2)^2$ in both stems) agree with
Isaksen–Wang–Xu; every odd-primary part of $\pi_k(S^3)$ is of exponent $p$ (Selick).

Not entered from Mimura 1965: the generators and composition relations (§§1–6; the atlas has no compositions); the
generalized Hopf homomorphism and higher compositions as tools; the column $n=1$ ($0$, already the family
`pi_i_s1_vanishing`); the stable groups $\pi^s_{21}$, $\pi^s_{22}$ as stable entries (the stable cells are Isaksen–Wang–Xu's
already; Mimura's are the cells $n=k+2$ of the table).

## Log, 2026-12-04 (Claude, 2-components of the 23- and 24-stems: Mimura–Mori–Oda 1975)

Read on the 300 dpi page images of the journal version (Mem. Fac. Sci. Kyushu Univ. Ser. A 29 (1975) 1–42), a scan
supplied by Konrad without a text layer; printed page numbers (PDF p. 1 is p. 1). For each group the number of cyclic
summands was checked against the number of generators listed with it.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura–Mori–Oda 1975 (journal) | §1, p. 1 and footnote 1 | $\pi^n_{n+k}$ is the 2-component of $\pi_{n+k}(S^n)$; the work was announced in [MMO] (Proc. Japan Acad. 1974) | `mimura_mori_oda_1975_stems_23_24` (convention) |
| Mimura–Mori–Oda 1975 | Theorem 1.1 (a), pp. 2–3 | $\pi^n_{n+23}$ for all $n\ge2$, with generators; $\pi^{24}_{47}\cong\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2\oplus\mathbb{Z}$; $\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$ for $n\ge25$ | `mimura_mori_oda_1975_stems_23_24` |
| Mimura–Mori–Oda 1975 | Theorem 1.1 (b), pp. 3–5 | $\pi^n_{n+24}$ for all $n\ge2$, with generators; $(\mathbb{Z}/2)^2$ for $n\ge26$ | `mimura_mori_oda_1975_stems_23_24` |
| Mimura–Mori–Oda 1975 | Theorem 1.2, p. 5 | ${}_2\pi^S_{23}\cong\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$ (generators $\bar\rho$, $\nu\bar\kappa$, $\eta^*\sigma$), ${}_2\pi^S_{24}\cong(\mathbb{Z}/2)^2$ | `mimura_mori_oda_1975_stems_23_24` (cells $n=k+2$) |

The atlas's own checks, in Python on the transcription: all 49 groups ($2\le n\le k+2$) equal the cells of
`mimura_mori_oda_stems_23_24` (Yang et al., A-06); the stable groups equal the 2-parts of Isaksen–Wang–Xu's integral
$\pi^s_{23}$, $\pi^s_{24}$ (A-08); $\pi_{25}(S^2)$, $\pi_{26}(S^2)$ (2-components $\mathbb{Z}/2$, $\mathbb{Z}/4$) equal
$\pi_{25}(S^3)$ (2-part of Mimura's $\mathbb{Z}/210$) and $\pi_{26}(S^3)$ of this table (Hopf fibration). The values are
2-components: the table carries the localization marker (completion at 2), and $\pi_{47}(S^{24})$ is written with
$\mathbb{Z}_2$ for the printed $Z$.

Not entered from Mimura–Mori–Oda: the generators and the relations among them (§§2–5; the atlas has no compositions);
the stable 2-components as a stable table (they are the cells $n=k+2$ here, and the stable cells over the base
`two_primary` are A-06's, citing the announcement through A-12); Remark 1.3 (decomposability of $\phi$ and $\delta$,
Mahowald–Tangora's names, at second hand); the overlap with Mahowald's metastable computations (p. 5, a remark).

## Log, 2026-12-04 (Claude, the 2-primary 23- and 24-stems: Mimura–Mori–Oda's announcement of 1974)

Read on the page images of the journal version (Proc. Japan Acad. 50 (1974), No. 4, pp. 277–280, communicated April 18,
1974). Every group was read on 300 dpi crops (the text layer is OCR and unusable for subscripts) and compared by script
with A-06's cells.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura–Mori–Oda 1974 (journal) | introduction and §1 (p. 277) | announces the 2-components $\pi^n_{n+23}$, $\pi^n_{n+24}$ for all $n$, by Toda's composition method and the EHP sequence; details in a paper in preparation (their [7]) | `MimuraMoriOda1974` |
| Mimura–Mori–Oda 1974 | Theorem 1.2 (a), (b) (pp. 277–279) and its footnote | the groups of the 23- and 24-stems for every $n$, with generators; obtained independently by Barratt and Mahowald | cell notes and citation of `mimura_mori_oda_stems_23_24` |
| Mimura–Mori–Oda 1974 | Remark 1.3 (p. 279) | ${}_2\pi^S_{23}\cong Z_{16}\oplus Z_8\oplus Z_2$ and ${}_2\pi^S_{24}=\{\delta\}\oplus\{\bar\mu\circ\sigma\}$ | stable cells $k=23,24$ of `stable_stems_20_32_two_primary` |
| Mimura–Mori–Oda 1974 | §2, Theorem 2.1, Remark 2.2, Corollaries 2.3, 2.4 (pp. 279–280) | unstable periodicity: direct summands $\mathbb{Z}/2,\mathbb{Z}/4,\mathbb{Z}/8,\mathbb{Z}/16$ in stems $8s-1,\dots,8s+3$ on low spheres, via Adams's $d$- and $e$-invariants; non-vanishing of $\pi_{n+2}(S^2)$, $\pi_{n+3}(S^3)$, $\pi_{n+4}(S^4)$ for some $n$ mod 8 | not entered (see notes.md) |
| Mimura–Toda 1963 | Theorem (p. 38) | $G_{20}\cong\mathbb{Z}/24$ | stable cell $k=20$ (read for A-10) |
| Oda 1977 I, II | §§1–5 | the groups $\pi_{n+k}(S^n)$ at $n=k+2$ for $k=25,\dots,29$ | stable cells $k=25,\dots,29$ (read for A-11) |

The atlas's own step, in Python: all 49 groups of Theorem 1.2 agree with A-06's `mimura_mori_oda_stems_23_24`; the
stable groups of Remark 1.3 and of the stable rows of Oda I/II agree with A-06's `stable_stems_20_32_two_primary`
($k=23,\dots,29$), and with the 2-parts of A-08's integral stable stems.

Not entered: the generators; Theorem 2.1 and its corollaries (bounds only, and on low spheres in stems beyond the
display window for most $s$).

## Log, 2026-12-04 (Claude, odd exponents of the 3-sphere: Selick 1978)

Read on the 300 dpi page image of p. 407 of the journal version (Topology 17 (1978) 407–412), a scan supplied by Konrad;
DOI checked against Crossref (title, author, volume, pages agree).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Selick 1978 (journal) | Theorem, §1, p. 407 | $p$ odd prime: in the $p$-component of $\pi_k(S^3)$, $k>3$, all nonzero elements have order $p$; improves Toda's exponent $p^2$, answering Barratt's conjecture | rule `selick_odd_exponent_s3` (kind `exponent`) |
| Selick 1978 | §1, p. 407 | method: $\pi_k(S^3)_{(p)}$ is a retract of $\pi_{k+1}(S^{2p+1};\mathbb{Z}/p\mathbb{Z})$ for $k>3$ | — |

The atlas's own check: every integral cell $\pi_k(S^3)$, $k>3$, in the atlas after the lane-A packages (Toda's tables,
Mimura–Toda's $\pi_{23}(S^3)$, Mimura's $\pi_{24}(S^3)\cong\mathbb{Z}/2$, $\pi_{25}(S^3)\cong\mathbb{Z}/210$): 22 cells, every
odd-primary cyclic summand of prime order (no $\mathbb{Z}/9$, $\mathbb{Z}/25$, …). Agrees.

Not entered from Selick: the
construction of the maps $\Omega^2S^3\langle3\rangle_{(p)}\rightleftarrows\Omega^2S^{2p+1}\{p\}$ (§§3–5, tools); the
Cohen–Moore–Neisendorfer exponent $p^n$ for $\pi_*(S^{2n+1})$, $p>3$, quoted on p. 407 (second hand).

## Log, 2026-12-04 (Claude, classical stable stems: Ravenel's green book, 2-primary stems 34–45 and the 61-stem)

Read on the rendered pages (pdftoppm, 150–300 dpi) of the author's online PDF of the second edition (418 PDF pages,
title page undated, PDF of 6 March 2008); page numbers are the book's printed ones. Isaksen–Wang–Xu's Table 1 read again
on the page images of arXiv 2001.04247v1 (pp. 3–5) for the comparison.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Ravenel, 2nd ed. (online PDF) | Appendix 3, p. 366 | Table A3.3 gives the 2-component of $\pi^s_k$ for $k\le45$ without the $v_1$-periodic summands, which are listed: $\mathbb{Z}/2^{m+4}$ in stem $8t-1$ ($t$ an odd multiple of $2^m$), $\mathbb{Z}/2$ for $k\equiv0,2$, $(\mathbb{Z}/2)^2$ for $k\equiv1$, $\mathbb{Z}/8$ for $k\equiv3\bmod8$, $k>7$; at $p=3,5$ the omitted part is im $J$, $\mathbb{Z}/p^{m+1}$ in stem $(2p-2)t-1$, $t=sp^m$ | `ravenel_stable_stems_34_45_two_primary`; `classical_stable_pi_61` |
| Ravenel | Table A3.3 (pp. 366–368) | group column for stems 17–45 (⊗ printed for ⊕ in 23 and 34); footnote: order 2 unless indicated, im $J$ and $\mu$'s omitted | `ravenel_stable_stems_34_45_two_primary` (stems 34–39, 41–45) |
| Ravenel | Tables A3.4 (p. 369), A3.5 (p. 370) | no element of coker $J$ in stem 61 at $p=3$ or $p=5$ | `classical_stable_pi_61` |
| Ravenel | Theorem 1.1.14 (p. 5) | for $p\ge3$ the $p$-component of coker $J$ in dimensions $\le3pq-6$ ($q=2p-2$) is generated by $\beta_1$ ($pq-2$), $\alpha_1\beta_1$, $\beta_1^2$, $\alpha_1\beta_1^2$, $\beta_2$, $\alpha_1\beta_2$, $\beta_1^3$, each of order $p$ | `classical_stable_pi_61` (nothing below stem 82 for $p\ge7$) |
| Ravenel | §1.2, p. 6; Appendix 3, p. 366 | the Adams–Novikov spectral sequence (Novikov 1967) streamlined odd-primary computations, has a richer $E_2$-term and fewer differentials; at 2 the Adams spectral sequence remains indispensable; Tables A3.4–A3.5 recapitulate Chapter 7 | technique `adams_novikov_spectral_sequence` |
| Isaksen–Wang–Xu, PNAS (arXiv 2001.04247v1) | Table 1, columns 1 and 3 (p. 4) | 2-primary components of stems 28–71 | confirmation for `ravenel_stable_stems_34_45_two_primary` |

The atlas's own steps: the value of each 2-primary cell is Ravenel's group plus his listed $v_1$-periodic summand; the
sums agree with the 2-primary parts of Isaksen–Wang–Xu's rows 17–39 and 41–45 (and, in 20–33, with the 2-primary cells
of A-01, A-06, A-07). **Stem 40 disagrees** and is not entered: Ravenel lists six classes ($h_1^2h_3h_5$, $f_1$,
$h_1h_5c_0$, $Ph_1h_5$, $g^2$, and "$h_1n$", evidently $h_1u$) forming $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$, plus the
$v_1$-periodic $\mathbb{Z}/2$, order $2^7$; Isaksen–Wang–Xu give $2^3\cdot4$ and $2$, order $2^6$. The odd-primary part of
$\pi^s_{61}$ is $0$: at $p\ge3$ im $J$ lies only in stems $(2p-2)t-1$, and 62 has no even divisor $2p-2$ with $p$ an odd
prime; coker $J$ has nothing in 61 at 3 and 5 (Tables A3.4, A3.5) and nothing below $pq-2\ge82$ for $p\ge7$
(Theorem 1.1.14).

Not entered from Ravenel here: stems $\le33$ of Table A3.3 (Toda's table and the 2-primary cells of A-06, A-07 hold them;
they agree), the figures and the Adams/Adams–Novikov names, Toda's unstable table A3.6 (in the atlas from Toda), and the
rest of the book. The odd-primary tables go in A-31.

## Log, 2026-12-04 (Claude, classical stable stems: Ravenel's 3- and 5-primary tables, stems 91–126)

Read on the rendered pages (pdftoppm, 150–300 dpi) of the author's online PDF of the second edition of Ravenel's green
book (PDF of 6 March 2008); page numbers are the book's printed ones.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Ravenel, 2nd ed. (online PDF) | Table A3.4 and footnote (p. 369) | 3-primary stable homotopy excluding im $J$, stems 10–108; order 3 unless indicated ($x_{45}$, $x_{75}$, $x_{93}$ of order 9) | `ravenel_three_primary_stems_91_106` |
| Ravenel | Table A3.5 (pp. 370–375) | 5-primary stable homotopy excluding im $J$ to stem 999; in 91–126 the elements $\alpha_1\beta_2$ (93), $\beta_1^3$ (114), $\alpha_1\beta_1^3$ (121), $\beta_1\beta_2$ (124) | `ravenel_five_primary_stems_91_126` |
| Ravenel | Appendix 3, p. 366 | the omitted $v_1$-periodic part at $p=3,5$ is exactly im $J$: $\mathbb{Z}/p^{m+1}$ in stem $(2p-2)t-1$, $t=sp^m$, $p\nmid s$ | both tables (im $J$ summands) |
| Ravenel | Theorem 1.1.13 (p. 5) | im $J$ in stem $4k-1$ is cyclic with $p$-component $\mathbb{Z}_{(p)}/(pk)$ if $(p-1)\mid 2k$, else 0; it is a direct summand (text after the theorem) | both tables |
| Ravenel | Theorem 1.1.14 (p. 5) | the $p$-component of coker $J$ in dimensions $\le3pq-6$: seven generators of order $p$ | `ravenel_five_primary_stems_91_126` (order 5 through stem 114) |
| Ravenel | Theorem 7.5.3, list $O$ (pp. 278–279) | the $p=3$ computation behind Table A3.4, printed to stem 106 | `ravenel_three_primary_stems_91_106` |
| Ravenel | §7.6 opening (p. 281), Theorem 7.6.5 first installment (p. 284) | the $p=5$ computation reaches the 1000-stem; list $O$ has 93, 114, 121, 124 in this range | `ravenel_five_primary_stems_91_126` |

The atlas's own steps: each cell is the coker $J$ part of the table plus the im $J$ summand; the order 5 of
$\alpha_1\beta_1^3$ and $\beta_1\beta_2$ (beyond Theorem 1.1.14's range) because $\alpha_1$ and $\beta_1$ have order 5.
Check of the method (script, atlas's): the odd-primary parts predicted from Tables A3.4, A3.5 and Theorems 1.1.13,
1.1.14 (for $p\ge7$: coker $J$ only $\beta_1$ in stem $pq-2$ and $\alpha_1\beta_1$ in $(p+1)q-3$ below 126) agree with
the odd-primary parts of columns 2 and 3 of Isaksen–Wang–Xu's Table 1 (arXiv 2001.04247v1, pp. 3–5, page images) in
**every stem 1–90**.

Left out: stem 101 at $p=3$ (Table A3.4: $\beta_1^2\gamma_2$, $\beta_1^2x_{81}$; Theorem 7.5.3 lists only
$\underline2\beta_1^2\beta_5=\beta_1^2x_{81}$ at 101, and prints a second, dimensionally impossible line
$\underline2\beta_1^2\beta_5$ under 100); stems 107 and 108 at $p=3$ (in the table, beyond the end of the printed list
$O$); stem 116 at $p=5$ (value $0$; the validator compares it with the open integral family
`bbq_192_periodic_tmf_detected_simple_torsion` of A-05 and reports E062, see notes); $p\ge7$ (no tables entered; see
notes).

## Log, 2026-12-04 (Claude, classical stable stems: Kochman, LNM 1423, 2-primary stems 46–59)

Read on the page images (pdftoppm, 100–200 dpi) of a scan of the printed book (Springer LNM 1423, 1990; the text layer is
poor and was used only to find pages); page numbers are the printed ones. Isaksen–Wang–Xu's Table 1 read on the page
images of arXiv 2001.04247v1 (pp. 3–5); Isaksen's *Stable stems* read in arXiv 1407.8418v2 (text, §1.4).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Kochman, LNM 1423 (scan) | Preface, pp. iii–iv | computes the first 64 stems by the Atiyah–Hirzebruch spectral sequence for $BP$; works exclusively at the prime two | `kochman_stable_stems_46_59_two_primary` (2-primary reading) |
| Kochman | Appendix 1, "The stable stems" (pp. 294–296) | the groups of stems 0–64 as sums of cyclic groups with named generators; composition series only in 54, 62, 63 | `kochman_stable_stems_46_59_two_primary`; confirmation on `ravenel_stable_stems_34_45_two_primary` |
| Kochman | §1.1, p. 1 | the first 45 stems by Barratt–Mahowald–Tangora and Mahowald–Tangora, as corrected by Bruner | original attribution on `ravenel_stable_stems_34_45_two_primary` |
| Isaksen–Wang–Xu, PNAS (arXiv 2001.04247v1) | Table 1, columns 1 and 3 (pp. 3–5) | 2-primary components | comparison |
| Isaksen, *Stable stems* (arXiv 1407.8418v2) | §1.4 | calculations inconsistent with Kochman: $d_3(Q_2)=gt$, so $\pi_{56}$ has order 2, not 4, and $\pi_{57}$ order 8, not 16; hidden extensions in 45, 50 | the stems left out (notes) |

Comparison (atlas's): Kochman's 2-primary groups agree with Isaksen–Wang–Xu in stems 1–39, 41–50, 52, 53, 58, 59, 60;
they differ in 40 (Kochman order $2^7$, IWX $2^6$; Ravenel agrees with Kochman), 51 (Kochman
$\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2\oplus\mathbb{Z}/8$, IWX and Wang–Xu $\mathbb{Z}/2\oplus(\mathbb{Z}/8)^2$), 55
($\mathbb{Z}/2\oplus\mathbb{Z}/16$ vs $\mathbb{Z}/16$), 56 ($(\mathbb{Z}/2)^3$ vs $\mathbb{Z}/2$), 57 ($(\mathbb{Z}/2)^4$
vs $(\mathbb{Z}/2)^3$), 61 ($(\mathbb{Z}/2)^2$ vs 0), 62 (order $2^7$ vs $2^4$), 64 ($(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/4)^2$
vs $(\mathbb{Z}/2)^6\oplus\mathbb{Z}/4$, same order); 54 and 63 are composition series (orders 8 and $2^{11}$, as in
IWX). Entered: 46–50, 52, 53, 58, 59.

## Log, 2026-12-04 (Claude, Kahn–Priddy 1978: the note "Every 2-primary stem comes from RP^∞")

Read on the page images (pdftoppm, 150 dpi) of the publisher's PDF (Math. Proc. Camb. Phil. Soc. 83 (1978), 103–111).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Kahn–Priddy 1978 (publisher's PDF) | Introduction, the Theorem (p. 103) | spaces localized at $p$; there is $t\colon Q_0S^0\to QB\Sigma_p$ with $\bar f\circ t$ an equivalence at $p$ for every $f\colon B\Sigma_p\to Q_0S^0$ nontrivial on $H_{2p-3}(-;\mathbb{Z}/p)$; also with $B\mathbb{Z}/p$ | note `kahn_priddy_stems_from_rp_infinity` |
| Kahn–Priddy 1978 | §2, end of the proof (p. 110) | $\bar f\cdot t\simeq r\cdot i=\mathrm{id}$, so $\bar f\cdot t$ is an equivalence | same |

The atlas's steps: an equivalence induces isomorphisms on $\pi_k$, and $\pi_k(QB\Sigma_p)=\pi^s_k(B\Sigma_p)$,
$\pi_k(Q_0S^0)=\pi^s_k$ for $k\ge1$, so $\bar f_*$ is onto the $p$-primary part; $B\Sigma_2=\mathbb{R}P^\infty$. The
paper does not name the transfer as the map $f$ (the lead's "transfer $\mathbb{R}P^\infty\to S^0$" is the 1972
announcement, Bull. AMS 78, lead L127, not read); the note does not say it either.

## Log, 2026-12-04 (Claude, odd-primary components of odd spheres: Toda, On iterated suspensions II)

Read on the journal scan (J. Math. Kyoto Univ. 5-3 (1966) 209–250, received May 6, 1966). Its text layer is an OCR that
garbles formulas; every formula used was read on 300 dpi renderings of pp. 236–240 (PDF pp. 28–32), the clauses of (11.9)
twice (the fourth clause reads $m\not\equiv0\pmod p$; a first reading as $m\equiv0$ was caught by the cross-check below).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Toda 1966 (journal) | Theorem 11.1 (pp. 236–237) | for $m\ge1$, $k<2p^2(p-1)-3$, $p$ odd: $\pi_{2m+1+k}(S^{2m+1}:p)=A(m,k)+B(m,k)+\sum_{t=1}^4U_t(m,k)$, $A+B$ mapped isomorphically into the stable group | all `toda_1966_*_primary_*` tables |
| Toda 1966 | (11.3) (p. 237) | $A$: $\mathbb{Z}/p^2$ on $\alpha'_{sp}$ in stem $2sp(p-1)-1$ for $m\ge2$, $1\le s<p$; $\mathbb{Z}/p$ on $\alpha_r$ in stem $2r(p-1)-1$ for $m=1$ and for $r\not\equiv0$; else $0$ | same |
| Toda 1966 | (11.4) (p. 238) | $B$: $\beta_1^r\beta_s$ in stem $2((r+s)p+s-1)(p-1)-2(r+1)$ for $m\ge p-1$ ($r\ge1$), $m\ge p$ ($r=0,s=1$), $m\ge p+1$ ($r=0,s\ge2$); $\alpha_1\beta_1^r\beta_s$ in stem $2((r+s)p+s)(p-1)-2(r+1)-1$ for $m\ge1$ ($r\ge1$ or $s=1$), $m\ge2$ ($r=0,s\ge2$); each $\mathbb{Z}/p$ | same |
| Toda 1966 | (11.6), (11.7) (p. 239) and the note on p. 240 | $U_4$ ($l\ge1$, $s\ge2$, $s+l<p$; empty for $p=3$ and outside the window for $p\ge5$), $U_3$ ($u_3$, $\bar u_3$ with their ranges of $l$, $j$), each $\mathbb{Z}/p$ | same |
| Toda 1966 | (11.8) (p. 240) | $U_2$ in stem $2sp(p-1)-2$: $\mathbb{Z}/p^2$ on $\gamma_s(2m+1)$ for $2\le m<sp-1$ and $m=p-1$, $s=1$; $\mathbb{Z}/p$ for $m=1$ and for $m=sp-1$, $s\ge2$ | same |
| Toda 1966 | (11.9) (p. 240) | $U_1$: five clauses, each $\mathbb{Z}/p$ (the first $\mathbb{Z}/p\oplus\mathbb{Z}/p$), with conditions $1\le m<p-1$; $1\le m<r$, $r\not\equiv0$, $r-m\ne p^2-p$; $m\not\equiv-1$ except $(r,s)=(p-2,1)$ and $m=1,r=0,s\ge2$; $m\not\equiv0$ except $m=1,r=0,s\ge2$; $2\le m<t$ | same |
| Toda 1966 | Lemma 11.3 (p. 238); proof of 11.1 (pp. 243–245) | $A+B$ are direct factors; the remaining quotient is $U_2$ or produces $\bar u_3$, $u_4$, $U_1$; no further summands | same |

The atlas's own work, in Python: a script enumerates, for each odd prime $p$ and each $(m,k)$, the generators of the
clauses above and takes their direct sum. Checks: the $p$-parts ($p=3,\dots,23$, inside Toda's range) of every odd-sphere
cell of Toda's tables in the atlas ($k\le19$) and of the stable stems 1–90 (Toda; Isaksen–Wang–Xu, odd columns) agree,
1661 comparisons, no disagreement; the odd parts of Mimura–Toda's integral 20-stem (A-10) and Mimura's 21- and 22-stems
(A-20) agree on all odd spheres; with Serre's splitting for even spheres, also the odd parts of every even-sphere cell of
Toda's tables, A-10 and A-20 (1218 comparisons). On the branch code (localization markers in place) `validate_atlas
--strict` raises no W068 against A-10 and A-20, and a deliberately wrong cell is flagged.

Not entered from Toda 1966: Section 8 (periodicity of $\pi_i(Q_2^{2m-1}:p)$, Theorem 8.1; not spheres); Sections 9–10 (the
unstable elements' existence theorems 10.3–10.8, used only through 11.1); Section 12 (metastable groups, Theorems 12.1, 12.5;
corrected in Part III; outside the window); the generators and relations (11.10)–(11.12) (the cells hold groups only); the
$p$-components for $p=3$, $k\le19$ (in the atlas integrally from Toda's book) and for even spheres (see notes.md).

## Log, 2026-12-04 (Claude, 3-primary components of odd spheres in stems 33–42: Toda, On iterated suspensions III)

Read on the journal scan (J. Math. Kyoto Univ. 8-1 (1968) 101–130, received December 28, 1967). The table was read on a
300 dpi rendering of pp. 124–125 (PDF pp. 24–25), cell by cell, and entered from that reading; the text layer was not used.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Toda 1968 (journal) | Introduction (p. 101) | Theorem 15.2 determines $\pi_{2m+1+k}(S^{2m+1}:p)$ for $2p^2(p-1)-1\le k<2(p^2+p)(p-1)-5$; for $k=2p^2(p-1)-3,-2$ two cases (I) $\alpha_1\beta_1^p=0$, (II) $\alpha_1\beta_1^p\ne0$; case (II) is negative by the author's note in Proc. Japan Acad. | choice of the starred values; `Toda1968` |
| Toda 1968 | Theorem 15.1 (p. 119) | the groups for $k=h-2$, $h-1$ ($h=2p^2(p-1)-1$) in cases (I) and (II) | citation of the table |
| Toda 1968 | Theorem 15.2 (i), (ii) and the table (pp. 124–125) | 3-primary $\pi_{n+k}(S^n:3)$, $n$ odd, $33\le k\le42$; rows $n=3,\dots,17$ and $n\ge19$ ($k\le37$), $n=3,\dots,21$ and $n\ge23$ ($k\ge38$); $*$ marks case (I); generators of the stable rows $\alpha''_9$, $\beta_1\beta_2$, $\varepsilon'_1$, $\varepsilon_1$, $\alpha_{10}$, $\alpha_1\beta_1\beta_2$, $\beta_1^4$, $\varepsilon_2$ | `toda_1968_3_primary_stems_33_42` (88 cells), the four `toda_1968_3_primary_*` families |

The atlas's own checks: the stable rows ($n\ge19$, $n\ge23$) equal the 3-parts of Isaksen–Wang–Xu's integral stems 33–42
in the atlas (0, 0, $\mathbb{Z}/27$, $\mathbb{Z}/3$, $\mathbb{Z}/3$, $\mathbb{Z}/3$, $(\mathbb{Z}/3)^2$, $\mathbb{Z}/3$, 0,
$\mathbb{Z}/3$), which also confirms case (I) stably ($\pi^s_{33}$, $\pi^s_{34}$ have no 3-torsion). On the branch code
`validate_atlas --strict` 0/0.

Misprints and illegible cells, left out: $k=40$, $n=3$ is printed "$Z_2$" in a 3-primary table; $k=42$, $n=15$ is printed
"$Z_3+Z_ʒ$" with a damaged subscript (probably $Z_3+Z_3$); the row label "$n+19$" ($k\ge38$) is read as $n=19$.

Not entered from Toda 1968: §13 (stable mod $p$ homotopy of a special complex), §14 (Theorem 14.1, unstable elements of the
fourth type; Theorem 14.2, the corrected Theorem 12.5 for metastable groups: general $p$, stated by generators, outside the
window for $p\ge5$ except as already covered by Part II), Theorem 15.2 for $p\ge5$ (stems $\ge 2p^2(p-1)\ge200$), the
generators and relations of Proposition 15.6.

## Log, 2026-12-04 (Claude, odd-primary exponents for p > 3: Cohen–Moore–Neisendorfer 1979, two papers)

Read on the JSTOR scans (Annals of Math. 109 (1979) 121–168; 110 (1979) 549–565), page images.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| CMN, Torsion in homotopy groups (JSTOR) | Introduction (p. 122); Corollary 1.10 and the paragraph after it (p. 124) | $p>3$: $p^3\pi_*(\Omega^2S^{2n+1})\subset p^2\cdot$ image of the double suspension; $S^{2n+1}$ has exponent $p^{n+1}$; the kernel of $\Sigma^2_*$ has exponent $p$; Toda had $p^{2n}$ | `CohenMooreNeisendorfer1979Torsion`, note `odd_primary_exponents_p_gt_3` |
| CMN, The double suspension and exponents (JSTOR) | Introduction (p. 549) | James ($p=2$) and Toda ($p$ odd) gave $p^{2n}$; Barratt conjectured $p^n$; no smaller power works by Gray; Selick proved $n=1$ | reference note, note text |
| same | §1, Theorem 1.1, Corollaries 1.2, 1.3 (p. 550) | $p>3$: $\pi\colon\Omega^2S^{2n+1}\to S^{2n-1}$ with $\pi\Sigma^2\simeq p$ and $\Sigma^2\pi\simeq\Omega^2p$; kernel and cokernel of $\Sigma^2_*$ annihilated by $p$; $S^{2n+1}$ has exponent $p^n$ at $p$ | note `odd_primary_exponents_p_gt_3` |

The atlas's own check: no 5-, 7-, 11-, 13-, 17- or 19-primary cell of the atlas (Toda's tables, A-40) on a row $S^{2m+1}$
has an element of order above $p^m$; the bound is reached at $p=5$ in $\pi_{10}(S^3)$ and $\pi_{44}(S^5)$.

Not entered: the Moore-space results (exponents of $P^n(p^r)$, product decompositions of $\Omega P^{2n+1}(p^r)$, Theorems
1.1–1.8 of the first paper; Corollaries 1.5, 1.6 and §§2–5 of the second: multiplicative exponents, $C(n)$), which are about
other spaces.

## Log, 2026-12-04 (Claude, 3-primary exponents: Neisendorfer 1981)

Read on the publisher's scan (Math. Proc. Camb. Phil. Soc. 90 (1981) 63–83), page images of pp. 63 and 71.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Neisendorfer 1981 | Introduction (p. 63) | $3^n$ annihilates the 3-primary component of $\pi_*(S^{2n+1})$; the methods of Cohen–Moore–Neisendorfer extended to $p=3$, where Samelson products in mod 3 homotopy fail the Jacobi identity | note `three_primary_exponents` |
| same | §4, Theorem 4-1, Corollaries 4-2, 4-3 (p. 71) | $\pi\Sigma^2\simeq p$, $\Sigma^2\pi\simeq\Omega^2p$; kernel and cokernel of $\Sigma^2_*$ annihilated by $p$; for $p$ odd the $p$-primary component of $\pi_*(S^{2n+1})$ is annihilated by $p^n$; the case $n=1$ first by Selick | same |

The atlas's own check: no 3-primary cell on a row $S^{2m+1}$ has an element of order above $3^m$; the maxima 3, 9, 27 on
$S^3$, $S^5$, $S^7$ are reached in $\pi_6(S^3)$, $\pi_{16}(S^5)$, $\pi_{42}(S^7)$ (A-41).

Not entered: §§1–3, 5–6 (Samelson products, higher torsion in Moore spaces, decompositions of loop spaces, Bockstein
formulas) and Theorem 4-4 (null-homotopic power maps of $\Omega^{2n}S^{2n+1}\langle2n+1\rangle$ and $C(n)$): not cells.

## Log, 2026-12-04 (Claude, 2-primary exponents: Selick 1984)

Read on the publisher's scan (Topology 23 (1984) 97–99), all three pages, the formulas on 300 dpi renderings.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Selick 1984 | §1 Introduction (p. 97) | James: $\exp_2\pi_*(S^{2n+1})\le4\exp_2\pi_*(S^{2n-1})$, so $2^{2n}$; Cohen: $2^{2n-2}$ for $n\ge4$; Barratt–Mahowald conjecture with factors 4, 2, 1 for $n\equiv1$; $0,2$; $3\pmod4$; Mahowald: at least that large; this paper: factor 2 for $n\equiv0\pmod4$ | note `two_primary_exponents_of_odd_spheres` |
| same | Theorem 1 (p. 98) | if $2^r\pi_q(S^{4n-1})=0$ for $q>4n-1$ then $2^{r+1}\pi_q(S^{4n+1})=0$ for $q>4n+1$ (cases $n=1,2$ earlier by Cohen) | same |
| same | Corollary (p. 99) | printed: $2^{(3/2)n+\epsilon}\pi_q(S^{2n+1})=0$ for $q>2n+1$, $\epsilon=0$ ($n$ even), $1$ ($n$ odd) | same (even $n$ only) |

Two readings to flag: Theorem 1 gives the factor 2 for every even $n$ (from $S^{4n-1}$ to $S^{4n+1}$), while the Introduction
says $n\equiv0\pmod4$; and the Corollary's exponent is not an integer for odd $n$ as printed. The note uses Theorem 1 and the
Corollary for even $n$ only. The atlas's own check: the largest 2-primary orders on $S^3,S^5,S^7,S^9$ in the window (stems
$\le33$) are 4, 8, 8, 16, the Barratt–Mahowald values; no cell exceeds Selick's or James's bound.

Not entered: the proof's fibrations (the space $Q$, the splitting of $\Omega^3S^{4n+1}\{2\}$), Barratt's and Cohen's history.

## Log, 2026-12-04 (Claude, sphere of origin of the odd-primary image of J: Gray 1969)

Read on the publisher's scan (Topology 8 (1969) 219–232), page images of pp. 219–220 and 232.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Gray 1969 | §1 (p. 219) | the e-invariant $e\colon G_r\to\mathbb{Q}/\mathbb{Z}$, $G_r\cong(\operatorname{Im}J)\oplus(\ker e)$ for $p>2$; conjecture that the constructed elements lie in the image of J; Theorems 5.4, 5.8, 6.1 (constructions in Moore spaces) | reference note |
| same | p. 220, Main Theorem 6.2 | in the $p$-component, $p>2$, only stems $2k(p-1)-1$ can have nonzero e-invariant, with values $-1/p^t$ iff $p^{t-1}\mid k$; in that stem there are elements with $e\equiv-1/p^t$ on $S^{2t+1}$ but not on $S^{2t}$ if $p^{t-1}\mid k$ (nonexistence on $S^{2t}$: Hoffman) | note `sphere_of_origin_image_of_j_odd` |

The atlas's own reading: an element with $e=-1/p^t$ has order at least $p^t$; with the exponent theorem (A-43, A-44) its
order on $S^{2t+1}$ is exactly $p^t$. The cells named: $p=3$: $k=1,3,9$ give $\pi_6(S^3)$, $\pi_{16}(S^5)$, $\pi_{42}(S^7)$ with
$\mathbb{Z}/3$, $\mathbb{Z}/9$, $\mathbb{Z}/27$ in their 3-parts; $p=5$: $k=5$ gives $\pi_{44}(S^5)$ with $\mathbb{Z}/25$. All
agree with the atlas's values.

Not entered: Theorems 5.4, 5.8, 6.1 (maps between Moore spaces and spheres, Toda brackets), §§2–4 (multiplications in Moore
spaces): not cells.

## Log, 2026-12-04 (Claude, the suspension sequence and 2-primary orders: James 1957)

Read on the JSTOR scan (Annals of Math. 65 (1957) 74–107), page images of pp. 74 and 79–80.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| James 1957 | §1 Introduction (p. 74), Theorems (1.1), (1.2) | the suspension sequence of $S^n$ (exact sequence of the suspension triad, $E$, $i$, $\Delta$); $h\colon\pi_{r+1}(S^{n+1};E_+,E_-)\to\pi_{r+1}(S^{2n+1})$ an isomorphism for $n$ odd, kernel and cokernel of odd order for $n$ even (from the author's earlier papers) | `James1957`; proposed citation of `ehp_spectral_sequence` |
| same | Theorem (1.21), Corollaries (1.22), (1.23) (p. 80) | $n$ even: $2m\pi_{r+1}(S^{n+1})\subset E\pi_r(S^n)$, $4m\pi_{r+1}(S^{n+1})\subset E^2\pi_{r-1}(S^{n-1})$ for some odd $m$; $\pi_*(S^{n+1})$ has no element of order $2^k$, $k=n+1$ ($n$ even) or $2n+2$ ($n$ odd); the stable $i$-stem has no element of order $2^{i+1}$ | note `james_two_primary_orders` |

The atlas's own check: no cell of the atlas (main + A-01 … A-09 + A-40 … A-42) has an element of order $2^k$ forbidden by
Corollary 1.22.

Not entered: Theorems (1.3)–(1.20), (1.25) and §§2–6 (compositions, Whitehead products, the Hopf construction, the triad
groups): relations between elements, not groups.

## Log, 2026-12-04 (Claude, classical stems: Browder 1969, the Kervaire invariant)

Read in a JSTOR scan of the journal version (Annals 90, 1969), on the page images; Lin–Wang–Xu in arXiv 2412.10879v2.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Browder 1969 (journal, scan) | Introduction (pp. 157–158) | Kervaire invariant zero in dimensions $\neq2^k-2$; in dimension $2^k-2$ a framed manifold of invariant one exists iff $h_{k-1}^2$ persists to $E_\infty$; Barratt–Mahowald announced $h_5^2$ persists (footnote); the invariant is the Arf invariant of a quadratic function | note `kervaire_invariant_one` |
| Browder 1969 | Theorem 7.1, its Corollary and the paragraph after it (p. 178) | Kervaire invariant one in dimension $2q$ iff $q=2^l-1$ and $h_l^2$ represents a stable class; with Mahowald–Tangora's $h_4^2$, a framed 30-manifold of invariant one; with Pontrjagin's $S^1\times S^1$, $S^3\times S^3$, $S^7\times S^7$: dimensions 2, 6, 14, 30 | `classical_stable_pi_126_theta6`, `classical_stable_pi_30_two_primary` (citations added), note `kervaire_invariant_one` |
| Lin–Wang–Xu (arXiv 2412.10879v2) | Theorem 1.1, Corollary 1.2 (p. 1); Theorem 1.3 (p. 2); proof of Corollary 1.5 (p. 3) | dimension 126; exactly 2, 6, 14, 30, 62, 126; $\theta_j$ the classes detected by $h_j^2$; Barratt–Jones–Mahowald: $h_5^2$ survives; Hill–Hopkins–Ravenel: $h_j^2$ supports a nonzero differential for $j\ge7$ | note `kervaire_invariant_one` |

Not entered from Browder: the Wu-cospectra theory and the quadratic operation (§§1–6, foundations); Corollaries 1–3 of the
introduction (statements on $\Theta_n$, $bP_{n+1}$ and Poincaré complexes, not cells; see the Kervaire–Milnor package A-57
for $\Theta_n$); the existence of $\theta_4$ is entered only as a citation on the 2-primary 30-stem, since the group itself is
Barratt–Mahowald–Tangora's (quoted by Wang–Xu).

## Log, 2026-12-04 (Claude, lane G: Hill–Hopkins–Ravenel and Miller's Bourbaki exposé)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hill–Hopkins–Ravenel (arXiv 0908.3724v4) | Theorem 1.1 and the paragraph after it, p. 2 | for $j\ge7$, $h_j^2$ does not represent a stable class: no $\theta_j$, $j\ge7$; framed Kervaire-one manifolds only in dimensions 2, 6, 14, 30, 62 and possibly 126 (126 open at the time) | note `kervaire_invariant_one` (citation added) |
| Hill–Hopkins–Ravenel (v4) | Introduction, p. 2 | $\theta_4$ seen in computations and built by Jones; $\theta_5$ by Barratt–Mahowald and Barratt–Jones–Mahowald (printed "$\pi_{60}$", evidently for $\pi_{62}$) | verification note of `kervaire_invariant_one` (attribution of 62, secondary) |
| Miller, Bourbaki exposé 1029 (arXiv 1104.4523v2) | Theorem 0.1, p. 1029-02 | the Kervaire invariant on $\Omega^{fr}_{4k+2}$ is trivial unless $4k+2=2,6,14,30,62$ or possibly 126 | note `kervaire_invariant_one` (exposition) |
| Miller (v2) | §1.2, Theorem 1.1 (Browder), p. 1029-04; §1.3, p. 1029-05 | Browder: vanishes except in dimensions $2(2^j-1)$, detected by $h_j^2$; HHR amounts to $h_j^2$ supporting a differential for all $j>6$ | note `kervaire_invariant_one` (exposition) |

Both read in the text layer (LaTeX sources, clean); Miller's Theorem 0.1 also on the page image (150 dpi).

## Log, 2026-12-04 (Claude, classical stems: Mahowald, bo-resolutions)

Read in the journal version (Pacific J. Math. 92, 1981, PDF from Mathematical Sciences Publishers), on the page images
of pp. 365–366 and in the text of pp. 367 and 381–383.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mahowald 1981 (journal) | Theorem 1.1 (pp. 365–366) | 2-locally, $E_\infty^{0,t}$ of the bo-resolution is $\mathbb{Z}$ ($t=0$), $\mathbb{Z}/2$ ($t\equiv1,2$ mod 8), else 0; $E_\infty^{1,t}$ is $\mathbb{Z}/2^{\rho(k)}$ ($t=4k$, $4k\equiv2^{\rho(k)-1}$ mod $2^{\rho(k)}$), $\mathbb{Z}/2$ ($t\equiv1,2$ mod 8), else 0, all $v_1$-periodic; $E_\infty^{s,t}=0$ for $6s>t+12$ and an $\mathbb{F}_2$-vector space for $s>1$ | technique `bo_resolution` |
| Mahowald 1981 | Theorem 2.4 (p. 367) | $bo\wedge bo\simeq\Omega^+\wedge bo$, $\Omega^+$ a wedge of suspended Thom spectra $B(i)$ | technique `bo_resolution` |
| Mahowald 1981 | Theorem 6.3 (p. 382) | the only $v_1$-periodic elements of $\pi_*(S^0)$ are those in $E_\infty^{0,*}$ and $E_\infty^{1,*}$ | technique `bo_resolution` |

Not entered: the $E_\infty$-term as cells (a spectral-sequence term is not a group; the groups it describes in stems
$4k-1$ are the image of J, which is A-14's from Adams J(X) IV); the unstable and Moore-spectrum statements of §§2–5.

## Log, 2026-12-04 (Claude, classical unstable: Mahowald, the image of J in the EHP sequence)

Read in a JSTOR scan of the journal version (Annals 116, 1982), on the page images of pp. 67–68 and 109, and in the text
of pp. 65–69 and 108–110. The correction (Annals 120, 1984, 399) was not available and was not read.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mahowald 1982 (journal) | §1 (pp. 65–66) | James's 2-local fibration $S^n\to\Omega S^{n+1}\to\Omega S^{2n+1}$; the filtration of $QS^0$ by $\Omega^nS^n$ and its spectral sequence with $E_1$ the homotopy of odd spheres; the stable EHP sequence via Snaith's maps | technique `ehp_spectral_sequence` |
| Mahowald 1982 | Theorems 1.1–1.4 (pp. 67–68) | after inverting $v_1$ the EHP and stable EHP spectral sequences are isomorphic; $v_1^{-1}\pi_*$ of odd spheres and stunted projective spaces | technique `ehp_spectral_sequence` |
| Mahowald 1982 | Theorem 1.5 (p. 68) | $\pi_j(\Omega^{2n+1}S^{2n+1})\to J_j(P^{2n})$ onto for $j\ge2n+1$, $j\not\equiv-2$ mod 8 (with an exception tied to the Kervaire problem) | family (sketch) |
| Mahowald 1982 | Theorem 1.6 (p. 68) and the paragraph after it (p. 69) | $n\equiv3,5$ mod 8, $n>3$: $\pi_{j+n}(S^n)\neq0$ for all $j\ge n$; follows from 1.5 and the table after 7.9 | `mahowald_image_of_j_nonvanishing` |
| Mahowald 1982 | Theorems 8.2, 8.3 and the paragraph after 8.3 (pp. 108–109) | Adams filtrations of the image of J generators in stems $8k$, $8k+1$, $8k+3$; the $v_1$-periodic homotopy studied is the image of J | note `telescope_conjecture` (A-54/A-55) |

Checked against the atlas: every cell the atlas has on $S^n$, $n\equiv3,5$ mod 8, in stems $k\ge n$ is nonzero (integral
Toda cells $n=5,11,13,19$, $k\le19$; 2-primary cells of A-06/A-07 for $20\le k\le33$).

Not entered: Theorem 8.4 (sphere of origin of the image of J, p. 109; misprinted, see notes); the Conjectures 1–3 of §9
(pp. 109–110; exponent conjectures, no cells); Theorems 1.0–1.5 as cells (statements about $v_1$-localized homotopy).

## Log, 2026-12-04 (Claude, classical stable: Ravenel's conjectures, 1984)

Read in a JSTOR scan of the journal version (Amer. J. Math. 106, 1984), §10 (pp. 400–411): page images of pp. 401, 404 and
409, text of the rest of §10.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Ravenel 1984 (journal) | §10 opening and 10.1 (p. 400), remark after 10.1 (p. 401) | list of conjectures; 10.1 nilpotence (a) a self-map of a finite spectrum zero in $MU_*$ is nilpotent, (b), (c); Nishida's theorem is a special case of 10.1(a) | note `telescope_conjecture`; note `nilpotence` (A-56) |
| Ravenel 1984 | 10.5 Telescope conjecture (p. 404) | for $X$ as in 10.1(c) and $\hat X$ the telescope of its $K(n)_*$-equivalence $g$, $\langle\hat X\rangle$ depends only on $n$ and equals $\langle K(n)\rangle$ | note `telescope_conjecture` |
| Ravenel 1984 | Theorem 10.12 and its proof (p. 409) | 10.1(c), 10.5, 10.6, 10.7 true for $n=1$; at $p=2$ the proof uses that the e-invariant detects a summand of $\pi_{8k-1}$ (Adams conjecture or Adams's arguments) | note `telescope_conjecture`; technique `adams_conjecture` (A-57) |
| Ravenel 1984 | summary (pp. 410–411) | the list 10.1–10.8 and the known implications | notes.md (open-problems proposal) |

Not entered: §§1–9 (Bousfield classes, $E(n)$-localization, the Boolean algebra; no cells) and the conjectures other than
10.1 and 10.5 (no cells; listed in the open-problems proposal of A-55's notes).

## Log, 2026-12-04 (Claude, classical stable: Burklund–Hahn–Levy–Schlank, the telescope conjecture)

Read in arXiv 2310.17459v1 (26 Oct 2023), pp. 1–4, on the rendered text; reference list pp. 98–100.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| BHLS (arXiv 2310.17459v1) | Introduction (p. 3) | Ravenel's conjectures [Rav84] mostly proved by Devinatz–Hopkins–Smith [DHS88] and Hopkins–Smith [HS98]; the telescope conjecture remained; for height 1 proved by Mahowald at $p=2$ ([Mah81] = bo-resolutions) and Miller for $p>2$ | note `telescope_conjecture`; note `nilpotence` (A-56) |
| BHLS | Theorem A (p. 3) | every prime $p$, $n+1\ge2$: $L_{T(n+1)}K(BP\langle n\rangle^{hp^k\mathbb{Z}})$ is not $K(n+1)$-local; so $\mathrm{Sp}_{K(n+1)}\neq\mathrm{Sp}_{T(n+1)}$ | note `telescope_conjecture` |

Not entered: Theorems B–E (cyclotomic asymptotic constancy, $T(2)$-local K-theory of $K(1)$-local Galois extensions; not
groups of spheres). The Clay Research Award mentioned in a seed was not checked and is not entered.

## Log, 2026-12-04 (Claude, classical stable: Nishida, nilpotence)

Read in the publisher's PDF of the journal version (J. Math. Soc. Japan 25, 1973), on the page images of pp. 707, 718
and 731.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Nishida 1973 (journal) | §0 Introduction (p. 707) | proves Barratt's conjecture: every element of positive stem of the stable stems is nilpotent; extended powers $D_n(X)$; the general method gives large exponents, Corollary 4.2 better ones | note `nilpotence` |
| Nishida 1973 | Theorem 4.1, Corollary 4.2 (p. 718) | $\gamma\in\pi^s_*(S^0;p)$ of order $p$: $\gamma^{n+1}=0$ for the least $n$ with stem $\gamma<[(2p-3)n/p]-1$ | note `nilpotence` |
| Nishida 1973 | Corollaries 8.2, 8.4 (p. 731) | every element of $\pi^s_i(S^0;2)$ and of $\pi^s_i(S^0;p)$, $i>0$, is nilpotent | note `nilpotence` |

## Log, 2026-12-04 (Claude, classical stable: Quillen, the Adams conjecture)

Read in a scan of the journal version (Topology 10, 1971, received 3 July 1970): page images of pp. 67–68, text of p. 69
up to Theorem 1.6, and the reference list.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Quillen 1971 (journal) | §0 Introduction (p. 67) | the Adams conjecture: $k^nJ(\psi^kx-x)=0$ for some $n$; Sullivan's independent proof; the method via finite structure groups | technique `adams_conjecture` |
| Quillen 1971 | Theorem 1.1 (p. 68) | the conjecture for real vector bundles over a finite complex | technique `adams_conjecture` |
| Quillen 1971 | Proposition 1.2, (1.3)–(1.5), Theorem 1.6 (pp. 68–69) | reduction to bundles with finite structure group (Brauer induction); lifting modular representations of $GL_n(\mathbb{F}_q)$, $O_n(\mathbb{F}_q)$ | technique `adams_conjecture` |
| Ravenel 1984 (journal) | proof of Theorem 10.12 (p. 409, page image) | the e-invariant detects a direct summand of $\pi_{8k-1}$, via the Adams conjecture or Adams's arguments | technique `adams_conjecture` (last sentence of the summary) |

Quillen states no consequence for the stable stems; the link to the image of J is Ravenel's sentence (and Adams's J(X)
papers, not read here).

## Log, 2026-12-04 (Claude, the image of J in the stable stems: Adams, J(X) IV)

Read on the page images of pp. 21–22 of the journal version (Topology 5 (1966), 21–71, received 6 July 1965), where §1
states the results on the stable stems. The proofs (§§2–12) were not read; the statements are cited as the paper's
theorems.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Adams 1966 (journal) | Theorem 1.1 (p. 21) | for $r\equiv0\pmod 8$, $r>0$: $J$ is mono and its image ($\mathbb{Z}/2$) is a direct summand of $\pi^S_r$ | cells $k=96,104,112,120$ |
| Adams 1966 | Theorem 1.2 (p. 21) | for $r\equiv1,2\pmod 8$: $\pi^S_r$ contains an element $\mu_r$ of order 2, detected by real $K$-theory | cells $k\equiv1,2$ |
| Adams 1966 | Theorems 1.3, 1.4 (p. 22) | $r\equiv1\pmod8$, $r>1$: a direct summand $\mathbb{Z}/2\oplus\mathbb{Z}/2$ spanned by $\mu_r$ and the image of $J$; $r\equiv2\pmod8$: a direct summand $\mathbb{Z}/2$ spanned by $\mu_r$ | cells $k=97,105,113,121$ and $98,106,114,122$ |
| Adams 1966 | Theorem 1.5 and the definition of $m(t)$ (p. 22) | $r=4s-1\equiv3\pmod8$: the image of $J$ is cyclic of order $m(2s)$ and a direct summand; $m(2s)$ is the denominator of $B_s/4s$ ($B_s$ the $s$-th Bernoulli number, old indexing) | cells $k=91,99,107,115,123$ |
| Adams 1966 | Theorem 1.6 and the paragraph after it (p. 22) | $r=4s-1\equiv7\pmod8$: the image of $J$ is cyclic of order $m(2s)$ or $2m(2s)$; $e'_R\colon\pi^S_r\to\mathbb{Z}/m(2s)$ with $e'_RJ$ onto; the odd part of the image of $J$ is a direct summand | cells $k=95,103,111,119$ |

The atlas's own steps, in Python: $m(2s)$ for $s=23,\dots,31$ computed from exact Bernoulli numbers as the denominator of
$B_{2s}/4s$ and checked against $2^{3+\nu_2(s)}\prod p^{1+\nu_p(2s)}$ over odd primes $p$ with $(p-1)\mid 2s$ (von
Staudt–Clausen); e.g. $m(46)=1128$, $m(48)=4455360$, $m(60)=6814407600$, $m(62)=24$. The same check on the 84 stems
$1\le k\le90$ with integral values in the atlas (after A-01 to A-09): every one has the summands Theorems 1.1–1.6 require
(for $k\equiv7$ the 2-part of order $m(2s)_2$ or twice it). No mismatch.

Not entered from Adams: the stems $k\le90$ (the atlas has their groups or open entries; the image of $J$ is visible in
them); the $e$-invariants and the $d$-invariant; §§2–12 (the machinery: Adams operations, the $J$-groups of spheres,
Theorem 1.7 on maps of Moore spaces); stems $k\ge127$ (outside the display window, $k_{\max}=126$).

## Log, 2026-12-04 (Claude, classical stable: Kervaire–Milnor, Groups of homotopy spheres I)

Read in a JSTOR scan of the journal version (Ann. of Math. 77, 1963, received 19 April 1962): page images of pp. 504,
512, 530 and 531, text of pp. 505–511.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Kervaire–Milnor 1963 (journal) | Theorems 1.1, 1.2, table (p. 504) | $\Theta_n$ is an abelian group under connected sum, finite for $n\neq3$; orders for $n\le18$ tabulated, proofs announced for Part II | note `exotic_spheres_and_coker_j` |
| Kervaire–Milnor 1963 | Remark (p. 505) | by Smale, for $n\ne3,4$ h-cobordism classes are diffeomorphism classes | note `exotic_spheres_and_coker_j` |
| Kervaire–Milnor 1963 | Lemma 4.5, Theorem 4.1 and proof (pp. 511–512) | $bP_{n+1}$ is a subgroup; $\Theta_n/bP_{n+1}$ embeds in $\Pi_n/p(S^n)$ | note `exotic_spheres_and_coker_j` |
| Kervaire–Milnor 1963 | Remarks and table after Theorem 4.1 (p. 512) | $p(S^n)$ is the image of J; for $n\le8$: $\Pi_n/p(S^n)=\mathbb{Z}/2$ for $n=2,6,8$, else 0; $\Theta_8/bP_9=\mathbb{Z}/2$; orders of $bP_{n+1}$: 28, 992, 8128 for $n=7,11,15$ | notes `exotic_spheres_and_coker_j`, `exotic_spheres_and_zeta` |
| Kervaire–Milnor 1963 | Corollary 7.6, formulas (1), (2) (pp. 530–531) | the order formula for $bP_{4m}$ with Bernoulli numbers (old indexing); exactness announced for Part II | note `exotic_spheres_and_zeta` |

Part II was not read. The consistency of the table with the atlas (stems 2, 6, 8 have a class outside im J; stem 7 is all
im J) was checked against the atlas's values $\pi^s_2=\mathbb{Z}/2$, $\pi^s_6=\mathbb{Z}/2$,
$\pi^s_7=\mathbb{Z}/240$, $\pi^s_8=(\mathbb{Z}/2)^2$: consistent.

## Log, 2026-12-04 (Claude, classical stable: Mahowald, the family η_j)

Read in a scan of the journal version (Topology 16, 1977, received 25 June 1976) from Konrad's library
(SHA-256 `9982f6312e2eaa57…`): page image of p. 249, text of pp. 249–250.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mahowald 1977 (journal) | Theorem 1, Theorem 1′ (p. 249) | for $i\ne2$ there is $\eta_i\in\pi^S_{2^i}$ detected by $h_1h_i$; $h_1h_i$ is a permanent cycle | note `eta_j_family` |
| Mahowald 1977 | paragraphs between the theorems, Theorem 2 (p. 249) | not in the image of J; construction via a finite complex mapping to the sphere and a secondary operation | note `eta_j_family` |
| Lin–Wang–Xu 2024 (arXiv v2) | proof of Corollary 1.5 (p. 3) | Mahowald proved that $h_1h_j$ survives for $j\ge3$ | note `eta_j_family` |

Consistency: the atlas has nonzero 2-primary classes in stems 8, 16, 32, 64 (Toda; Isaksen–Wang–Xu), consistent with
$\eta_j\ne0$. The DOI was not checked, so the reference has none.

## Log, 2026-12-04 (Claude, mistakes in the literature: errata from the campaign)

Nothing was read anew for these errata except Yiğit pp. 10–11 (re-read on the journal PDF) and Błaszczyk–Marzantowicz–Singh v2
pp. 1–4 (to check their citations of tom Dieck); each side rests on a reading logged with the item named.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura 1965 (journal, page images) | Appendix, p. 326, column $n=14$, row $\pi_{n+22}$ | $16+(2)^2$ | `mimura_1965_pi_36_s_14` (as logged for `mimura_1965_stems_21_22`) |
| Mimura 1965 | Theorem B (pp. 302–303); §8, p. 321 | $\pi^{14}_{36}\cong\mathbb{Z}/16\oplus(\mathbb{Z}/2)^3$, four generators | `mimura_1965_pi_36_s_14` |
| Yang et al. (v4, page images) | Appendix B.3.2 (p. 260) | the same group at $\pi_{36}(S^{14})$ | `mimura_1965_pi_36_s_14` (as logged for `mimura_stems_21_22`) |
| Oda 1977 II (journal page images) | §8, p. 218 | $\pi^6_{39}$ with seven generators, order $2^7$, one extension open; $\bar\sigma_7\circ\sigma_{26}^2$ listed in $\pi^7_{40}$ | `oda_1977_pi_39_s_6` (as logged for the Oda 1977 replaces) |
| Yang–Wu (arXiv 2406.08621v5) | Theorem 1.1 (p. 2); Proposition 2.5 (p. 5) | $\pi_{39}(S^6)_{(2)}\cong\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$, generators after Oda 1979 | `oda_1977_pi_39_s_6` (as logged for `stem_33_low_spheres`) |
| Yiğit 2021 (journal PDF) | p. 11, (3.3), (3.4), (3.6) and after; Lemma 15, p. 10 | $\pi_{2+\sigma}(S^{3+\sigma})\cong\pi_{2+\sigma}(S^{4\sigma})\cong\mathbb{Z}$ "by [1]"; (3.3) with $S^{\lvert V\rvert\sigma+\sigma}$, Lemma 15 and (3.4) with $S^{V\otimes\rho}$, $S^{V\otimes\rho+\sigma}$ | `yigit_2021_pi_2_sigma_s_4sigma` |
| Błaszczyk–Marzantowicz–Singh (arXiv 1704.01656v2) | Theorem 3.2(2) (pp. 3–4) | two $G$-maps $X\to Y$ are $G$-homotopic when each $Y^H$ is $d_H(X)$-connected and simple | `yigit_2021_pi_2_sigma_s_4sigma` (as logged for `c2_unstable_vanishing`) |
| Dugger–Isaksen (arXiv 1603.09305v1) | Table 1 (p. 10), column 12, row 6; column 13, row 7; §1.2 (p. 2) | $2^2\cdot\pi_6$; $48$; the fixed point map is split for $s\geq2w$ | `dugger_isaksen_table_1_12_6`, `dugger_isaksen_table_1_13_6` (as logged for the wider $C_2$ grid) |
| Guillou–Isaksen (arXiv 2404.14627v1) | Figure 14.5 (pp. 91–99), coweights 6 and 7, stems 12 and 13 | the classes from which the atlas reads $(\mathbb{Z}/2)^2$ and $(\mathbb{Z}/16)^2$, 2-completed | the same two errata (as logged for `gi_c2_stable_stems`) |

The atlas's own steps (said in the items' verification notes): the translation of Yiğit's $RO(C_2)$ indices into $\pi^{C_2}_{a,b}(S^{p,q})$
and the diagnosis via Lemma 15; that $48\cdot\pi_7$ was meant; the group structures read from Guillou–Isaksen's chart. Not read:
Oda 1979, Araki–Iriye (both only as quoted).

| Belmont–Isaksen, ℝ-motivic stable stems (arXiv 2001.03606v1, the only version; SHA-256 787fa9a2…ed88) | Abstract and §1 (p. 1) | for $s-w\le11$ they describe $\pi_{s,w}$ of a completion of the ℝ-motivic sphere; the large-scale ℝ-motivic Adams charts are their reference [7], and the paper consists of the arguments for what those charts display | reference `BelmontIsaksen2022` (note: no ℝ-motivic group is printed in the paper) |
| BI v1 | §2 and "Grading conventions" (pp. 4–5) | $\pi_{p,q}$ are maps out of $S^{p,q}$, the smash of $p-q$ simplicial circles and $q$ copies of $\mathbb{A}^1-0$; $\rho\in\pi_{-1,-1}$; all groups completed so that the Adams spectral sequences converge, motivically at 2 and $\eta$ (citing Hu–Kriz–Ormsby); coweight $s-w$: the atlas's $\pi_{s,w}$ and Milnor–Witt stem $m$ | reference, `belmont_isaksen_c_motivic_pi_15_5` |
| BI v1 | Lemma 10.4 and its proof (p. 25) | $\pi^{\mathbb{C}}_{15,5}$ is generated by an element of order 32, detected by $\tau^3h_0^3h_4$, and an element of order 2, detected by $\tau^4h_1d_0$; used in $0\to(\operatorname{coker}\rho)_{15,5}\to\pi^{\mathbb{C}}_{15,5}\to(\ker\rho)_{15,6}\to0$ | `belmont_isaksen_c_motivic_pi_15_5` ($\mathbb{Z}/32\oplus\mathbb{Z}/2$, completed at 2; the splitting is the atlas's step from the Adams filtrations 4 and 5) |
| BI v1 | Theorem 3.4, Corollaries 3.5 and 3.8, Remark 3.7 (p. 7) | $\pi^{\mathbb{R}}_{*,*}(S/\rho)\cong\pi^{\mathbb{C}}_{*,*}$; extension of scalars kills exactly the $\rho$-divisible elements; the long exact sequence $\pi^{\mathbb{R}}_{s+1,w+1}\xrightarrow{\rho}\pi^{\mathbb{R}}_{s,w}\to\pi^{\mathbb{C}}_{s,w}\to\pi^{\mathbb{R}}_{s,w+1}$; Remark 3.7 speaks of the 2-complete cellular categories | not entered (no base-change map in the atlas); notes.md |
| BI v1 | Remark 2.3 (p. 5) | there are 256 choices of an element $\sigma\in\pi_{7,4}$ detected by $h_3$ | cross-check only: agrees with `dugger_isaksen_r_motivic_mw_stems_0_3` at $(7,4)$, $\mathbb{Z}/32\oplus(\mathbb{Z}/4)^2$ of order 512 with $h_3$ alone in Adams filtration 1, so the elements of higher filtration number $512/2=256$ |

Cross-checks. $\pi^{\mathbb{C}}_{15,5}\cong\mathbb{Z}/32\oplus\mathbb{Z}/2$ is the 2-part of the atlas's classical $\pi^s_{15}=\mathbb{Z}/480\oplus\mathbb{Z}/2$
(no map rule joins the two cells, so the validator does not compare them). The atlas had no value at $(15,5)$ over any base.

Not entered: the ℝ-motivic groups for $s-w\le11$ (the paper's subject), because the paper does not print them: Table 9
(pp. 31–32) lists multiplicative generators with their degrees and detecting classes, Tables 2, 4, 5, 12, 13 the
Bockstein and Adams differentials, Tables 7, 8, 14–16 hidden extensions, Table 17 hidden values of extension of scalars;
the groups are in the external charts [7]. The Mahowald invariants (Theorem 1.5, Table 1, p. 3; Table 3, p. 25) have no
place in the schema.

## Log, 2026-12-05 (Claude, classical stable: Behrens–Hill–Hopkins–Mahowald, Detecting exotic spheres using coker J)

Read as arXiv 1708.06854v4 (2 Nov 2019, 52 pp., SHA-256 1cfed656…6a95) on the page images of pp. 1–4, 12–14 and 43–48,
and the bibliography in the text of pp. 49–52. Not read: Sections 2, 3 (except p. 12), 5–11 (the tmf and
$M(8,v_1^8)$ computations behind the classes $v_2^{16}x$).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| BHHM (arXiv 1708.06854v4) | Theorem 1.2, Corollary 1.3 (p. 4) | for every even $k<140$ except 2, 4, 6, 12, 56, coker $J_k$ has a nonzero element of Kervaire invariant 0; the spheres below 140 with a unique smooth structure are in dimensions 1, 2, 3, 5, 6, 12, 56, 61 and perhaps 4 | table `bhhm_coker_j_two_primary_stems_96_122`, problem `smooth_structures_on_spheres` |
| BHHM v4 | Introduction (p. 4) | dimension 126 is due to Isaksen and Xu (Theorem 12.6); whether coker $J_{140}$ has a nonzero class is not known | entry `classical_stable_pi_126_two_primary_coker_j_kervaire_zero`, problem `smooth_structures_on_spheres` |
| BHHM v4 | Section 4, Proposition 4.2 (p. 13) | the even homotopy of $SO$ is $\mathbb{Z}/2$ in degrees $8k$ only, where $J$ is nonzero; $v_1^{-1}$coker $J_{8k+2}=\mathbb{Z}/2\{P^kh_1^2\}$; $\Theta_{8k+2}\neq0$ for $k>1$ | table, cells 98, 106, 114, 122; the image of $J$ in cells 96, 104, 120 |
| BHHM v4 | Section 3 (p. 12) | $\beta_{k/j,i}$ defined as $v_2$-periodic composites, nonzero where they exist (Miller–Ravenel–Wilson) | entry `classical_stable_pi_112_three_primary_coker_j` |
| BHHM v4 | Section 12 opening (p. 43); Table 1 (p. 44); Table 2 (p. 45) | nonzero elements of (coker $J_{4k}$)$_{(p)}$ and, of Kervaire invariant 0, of (coker $J_{8k-2}$)$_{(p)}$ for $p=2,3,5$; 0 means known zero; the 3- and 5-primary classes are $v_2$-periodic | table (column $p=2$, rows 96–120); entry 112 (row 112, $p=3$) |
| BHHM v4 | p. 44 after Table 1; dim 96, 100, 108, 120, 126 paragraphs (pp. 45–46) | the classes $v_2^{16}x$ are detected by the tmf-Hurewicz map; $\eta_6\{d_1\}$ and $\eta_6\{g_2\}$ are detected by $h_6h_1d_1$, $h_6h_1g_2$, which no differential can hit; $\bar\kappa^5$ is nonzero in $\pi_*\mathit{tmf}$ | table, cells 96–120 |
| BHHM v4 | Proposition 12.1 and proof (pp. 46–47) | $\bar\kappa^6$ is nonzero in $\pi^s_{120}$: its image in $\pi_*F(3)$ is nonzero | table, cell 120 |
| BHHM v4 | Theorem 12.6 and proof (pp. 47–48) | coker $J_{126}$ has a nonzero element of Kervaire invariant 0: $\theta_5\eta_6$, or else an element of $\langle\theta_5,2,\{X_2+C'\}\rangle$ detected by $h_6(X_2+C')$; uses an analysis of the 63-stem that the authors say is not published | entry `classical_stable_pi_126_two_primary_coker_j_kervaire_zero` |
| Wang–Xu (arXiv 1601.02184v4), text | Corollary 1.13 (p. 4) | the only odd-dimensional spheres with a unique smooth structure are $S^1,S^3,S^5,S^{61}$ (as read for A-01) | problem `smooth_structures_on_spheres` |

Checks made by the atlas. The degrees of the 3-primary classes of the tables were recomputed from
$|\beta_{s/j}|=(sp+s-j)q-2$, $q=4$: all agree except row 94 of Table 2, which prints $\beta_5$ (stem 74); Ravenel's
Table A3.4, as transcribed in `ravenel_three_primary_stems_91_106`, has $\beta_1^2\beta_5$ in stem 94. The 3-primary
entries of rows 92, 96, 100, 102 and the 5-primary entries of rows 92–126 agree with the atlas's Ravenel tables. Every
row of Tables 1 and 2 below 90 was compared with the atlas's integral values: each listed class lies in a nonzero
$p$-primary part beyond the image of $J$, and each 0 is a $p$-part equal to the image of $J$; the 0 at $p=2$ in rows 6
and 30 of Table 2 matches $\pi^s_6=\mathbb{Z}/2\{\nu^2\}$ and $\pi^s_{30}{}_{(2)}=\mathbb{Z}/2\{\theta_4\}$, classes of
Kervaire invariant one. No conflict.

## Log, 2026-12-05 (Claude, motivic stable: Druzhinin, the homomorphism K^MW_* → π^{*,*}_s over a base)

Read as arXiv 1809.00087v6 (13 Dec 2018, 15 pp., SHA-256 ba33dc43…d004) on the page images of pp. 1–3, 8–11 and the
bibliography (pp. 14–15). Not read: Sections 2–4 and 6–8 beyond p. 11 (the relations over a base, Neshitov's moving
lemma). Published in Ann. K-Theory 6 (2021) 651–671 (arXiv record); the published version was not read.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Druzhinin (arXiv 1809.00087v6) | Abstract, Theorem 1.2 (p. 1) | a homomorphism of presheaves $\mathrm{K}^{\mathrm{MW}}_*\to\pi^{*,*}_s$ over any base scheme $S$, $[x]$ going to $pt\mapsto x$ in $[pt,\mathbf{G}_m^{\wedge1}]_{\mathbf{SH}(S)}$; the abstract calls the argument over a field a partly alternative proof of Morel's isomorphism | reference `Druzhinin2021KMW` (index translation: $\pi^{n,n}_s$ is the atlas's $\pi_{-n,-n}$) |
| Druzhinin v6 | §5.1 (p. 8) | Garkusha–Panin give $\pi^{n,n}_s\cong h^0(\mathbb{Z}F(\Delta\times-,\mathbf{G}_m^n))$ over a perfect field; Neshitov proved $\mathrm{K}^{\mathrm{MW}}\cong\pi^{n,n}_s$ in characteristic 0, Druzhinin–Kylling for perfect fields of characteristic $\neq2$ | citation notes (what the proof rests on) |
| Druzhinin v6 | Theorem 5.8 and proof (p. 9) | if $k$ is perfect, or of characteristic $\neq2$, the homomorphisms of sheaves $\mathrm{K}^{\mathrm{MW}}_n\to h^0(\mathbb{Z}F(\Delta\times-,\mathbf{G}_m^n))\to\pi^{n,n}_s$ are isomorphisms, $n\in\mathbb{Z}$; the proof passes from $n\ge0$ to all $n$ by $\pi^{n,n}_s(\mathbf{G}_m)\cong\pi^{n-1,n-1}_s(pt)$ | families `morel_stable_zero_line`, `morel_stable_zero_line_sheaf` (citation, role `confirmation`) |
| Druzhinin v6 | §5.2 (pp. 9–10) | summarises known proofs of the strict $\mathbb{A}^1$-invariance of $\mathrm{K}^{\mathrm{MW}}_n$ (Morel's, for char $\neq2$ and for perfect fields; Milnor–Witt cycle modules; Chow–Witt correspondences) on which Lemmas 5.3, 5.4 rest | citation notes ("partly alternative") |

## Log, 2026-12-05 (Claude, classical stable: Isaksen–Wang–Xu, the 63-stem behind Behrens–Hill–Hopkins–Mahowald's Theorem 12.6)

Read as arXiv 2001.04511v3 (19 Jan 2023, 144 pp., SHA-256 f79cf973…5bcc) on the page images of the printed pp. 2–4,
15, 44, 69 and 126; the rest searched in the extracted text only. BHHM read again on the page images of arXiv
1708.06854v4, pp. 47–48.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| BHHM (arXiv 1708.06854v4) | proof of Theorem 12.6 (p. 47) | the input needed: $X_2+C'\in\operatorname{Ext}^{7,63+7}$ is a permanent cycle and detects an element of order 2 in $\pi^s_{63}$, from an analysis by Isaksen–Wang–Xu not published at the time | entry `classical_stable_pi_126_two_primary_coker_j_kervaire_zero`, problem `smooth_structures_on_spheres` |
| Isaksen–Wang–Xu (arXiv 2001.04511v3) | Lemma 5.40 and proof (p. 44) | $d_4(\tau X_2)=\tau Mh_2d_0$; since $d_4(C')=Mh_2d_0$, the element $\tau X_2+\tau C'$ in $(63,7,33)$ is nonzero on the $\mathbb{C}$-motivic $E_\infty$-page | entry (citation, sketch), problem (2023 step) |
| IWX v3 | Lemma 7.19(2) (p. 69); Table 16 (p. 126) | there is no hidden 2 extension on $\tau X_2+\tau C'$; it heads the table of null hidden 2 extensions | entry, problem |
| IWX v3 | Definition 2.10 (p. 15) | a hidden extension from $b$ requires $ab=0$ in $E_\infty$; so the lemma presupposes $h_0(\tau X_2+\tau C')=0$ there | entry (verification note: the step to "order 2" is the atlas's) |
| IWX v3 | Corollary 1.2 (p. 4); §1, step (7) (p. 2) | the classical Adams spectral sequence and classical stems are obtained by inverting $\tau$ | entry (classical $X_2+C'$) |
| IWX v3 | §1 (p. 2) | they anticipate their method may reach the Kervaire problem in dimension 126 but have not carried out a careful analysis; BHHM's Theorem 12.6 is not mentioned | notes.md (IWX do not claim to supply BHHM's input) |

Names: IWX Table 4 lists $X_2$ and $C'$ in $(63,7,34)$ (Isaksen's naming, which BHHM's Figure 12.1, "courtesy of Dan
Isaksen", uses); BHHM's $\operatorname{Ext}^{7,63+7}$ is the same degree.

## Log, 2026-12-05 (Claude, Dissent: Behrens–Hill–Hopkins–Mahowald, Table 2, row 94)

BHHM read on the page images of arXiv 1708.06854v4 (SHA-256 1cfed656…6a95), pp. 43–45. Ravenel read on the page image
of p. 369 of the author's PDF of the second edition (the file read for A-30, in Konrad's folder of 2026-12-04;
SHA-256 f3a092a9…8a65; not an arXiv paper, no download).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| BHHM (arXiv 1708.06854v4) | Table 2, row 94, column $p=3$ (p. 45) | $\beta_5$ as a non-trivial element of $(\operatorname{coker}J_{94})_{(3)}$ of Kervaire invariant 0 | erratum `bhhm_2020_table_2_row_94_p3` |
| BHHM v4 | Table 1, row 84, column $p=3$ (p. 44) | $\beta_5\beta_1$ in dimension 84 | erratum (by) |
| BHHM v4 | §12 opening (p. 43) | for $p=3$ below 104 the elements are in Ravenel's book (Rav86); all 3- and 5-primary entries are $v_2$-periodic | erratum (why Ravenel settles it) |
| Ravenel 2003 (author's PDF, 2nd ed.) | Appendix 3, Table A3.4 (p. 369) | 3-primary stable homotopy excluding im $J$: $\beta_5$ in stem 74; stem 94: $\alpha_1\beta_1\gamma_2$, $\beta_1^2\beta_5$; all of order 3 unless said | erratum (source, by); agrees with the atlas's `ravenel_three_primary_stems_91_106`, cell 94 |

Check made by the atlas: $|\beta_s|=16s-6$ at $p=3$ ($|\beta_{s/j}|=(sp+s-j)q-2$, $q=4$) gives 74 for $\beta_5$ and 94
for $\beta_1^2\beta_5$; the table's own stems 10, 26, 42, 74, 90 for $\beta_1,\beta_2,\beta_3,\beta_5,\beta_6$ agree.

## Log, 2026-12-05 (Claude, the η-periodic atlas: Bachmann–Hopkins, η-periodic motivic stable homotopy theory over fields)

Read in the text layer of arXiv 2005.06778v4 (3 May 2021; SHA-256 4201d4fe…44a1), pp. 2–3, 9–10 and 48–49, downloaded
from arxiv.org into the session's scratch directory.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Bachmann–Hopkins (arXiv 2005.06778v4) | §1.1 (p. 2) | the η-periodization $E\mapsto E[\eta^{-1}]$, a colimit along $\eta$, is left adjoint to the inclusion of η-periodic spectra; Morel: $\pi_0(\mathbb{1}[\eta^{-1}])\cong W(k)$ | map `eta_periodization` |
| BH v4 | §2.4.2 and §2.4.7 (pp. 9–10) | $\underline{\pi}_i(E)_j$ is the sheaf of maps from $\Sigma^i$ to $E\wedge\mathbb{G}_m^{\wedge j}$; $\pi_{i,j}=\underline{\pi}_{i-j}(E)_{-j}$, so $\pi_m(E)_0=\pi_{m,0}$ | SPEC §13.16 (indexing) |
| BH v4 | §2.4.6 (p. 10) | $\underline{\pi}_0(\mathbb{1})_*\cong K^{MW}_*$ (Morel), hence $\underline{\pi}_0(\mathbb{1}[\eta^{-1}])_*\cong W[\eta^{\pm1}]$ | family `bh_eta_periodic_stem_0` |
| BH v4 | Theorem 1.1, Corollary 1.3 (1) (p. 3) | over a field of characteristic $\neq2$, $\mathbb{1}[\eta^{-1}]_{(2)}$ is the fibre of $\varphi\colon\mathrm{kw}_{(2)}\to\Sigma^4\mathrm{kw}_{(2)}$ ($\beta\varphi=\psi^3-1$); 2-locally the stems are $W_{(2)}$, coker and ker of $8n$, and 0 | families `bh_eta_periodic_stems_4n_minus_1`, `_4n` |
| BH v4 | Theorem 8.1 and proof (pp. 48–49) | integrally: $W$ in stem 0; $W[1/2]\otimes\pi^s_*\oplus\operatorname{coker}(8n)$ in stem $4n-1>0$; $\oplus\ker(8n)$ in stem $4n>0$; $W[1/2]\otimes\pi^s_*$ otherwise; "the cases $*\le0$ are clear"; $\varphi$ is $9^n-1$ on $\pi_{4n}\mathrm{kw}$, and $\nu_2(9^n-1)=\nu_2(8n)$ (Lemma 8.2) | all families and the rule `bh_eta_periodic_negative` |

The atlas's own steps: $\operatorname{coker}(8n)$ on $W_{(2)}$ written as $W/2^{\nu_2(8n)}$ and $\ker(8n)$ as the
$2^{\nu_2(8n)}$-torsion of $W$ (the odd part of $8n$ is a unit on $W_{(2)}$, and $W_{(2)}$ has no odd torsion); the
families over $\mathbb{C}$ and $\mathbb{R}$ specialize Theorem 8.1 with $W(\mathbb{C})=\mathbb{Z}/2$ and $W(\mathbb{R})=\mathbb{Z}$
and stay `unverified` (the paper prints no groups over a particular field). The perfect base with $\operatorname{char}\neq2$
narrows the theorem, which needs no perfectness; algebraically closed fields are left out of the atlas's bases because
the base does not exclude characteristic 2.

## Log, 2026-12-05 (Claude, Hornbostel, motivic nilpotence, with Zibrowius's appendix, lane D)

Read as arXiv 1511.07292v4 (24 Jan 2017, 21 pp.; sha256 4305a848…, the same file as the campaign's fetch): pages 2, 5, 9,
11, 12, 13 and 18 on the rendered page, the rest in the text layer. v1 (23 Nov 2015, 13 pp.) compared in its text layer for
Question 2.1, Corollary 1.2 and Corollary 2.8. Grading (p. 2): $S^{1,0}$ simplicial, $S^{1,1}$ the punctured affine line, so
its $\pi_{s,w}(S)$ is the atlas's $\pi_{s,w}(\mathbb{1})$; $\pi_{d,d}\cong K^{MW}_{-d}$ (p. 18), as in the atlas.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hornbostel (arXiv 1511.07292v4) | §1 after Theorem 1.1 (p. 2) | grading as above; $\mu_9\in\pi_{9,5}$, first defined after 2-completion, exists integrally (Lemma 2.10), detected by $Ph_1$, $2\mu_9=0$ | `hornbostel_pi_9_5_c`, `Hornbostel2017` |
| Hornbostel v4 | §2 before Lemma 2.10 (p. 11) | $S^\wedge_p:=L_{S/p}S\simeq\operatorname{holim}S/p^n$ (after Hu–Kriz–Ormsby) | `hornbostel_pi_9_5_c` |
| Hornbostel v4 | Lemma 2.10 and proof (p. 11) | over $\mathbb{C}$, $\pi_{9,5}(S)\to\pi_{9,5}(L_{S/2}S)$ is an isomorphism, so $\mu_9$ has a unique integral lift; proof: arithmetic square "at the prime 2" ($L_{S\mathbb{Q}}$, $L_{S/2}$), $\pi_{9,5}$, $\pi_{8,5}$ of $L_{S/2}S$ finite 2-torsion, $\pi_{9,5}(L_{S\mathbb{Q}}S)=0$ by Morel and $H^{-9,-5}_{\mathrm{mot}}(\mathbb{C})=0$ | `hornbostel_pi_9_5_c` |
| Hornbostel v4 | Theorem 3.2, proof (p. 13) | complex realization takes $\mu_9$ to the topological $\mu_9\in\pi_9$, which maps to the nonzero element of $KO_9^{top}=\mathbb{Z}/2$ (Adams, J(X) IV) | `hornbostel_pi_9_5_c` (implication `nonzero`) |
| Hornbostel v4 | Question 2.1 and the discussion after it (p. 5) | for which $k$ and bidegrees is every torsion element nilpotent?; over $\mathbb{C}$ no in general ($\eta$, $\mu_9$ torsion, not nilpotent), yes in weight $0$; odd-primary torsion suggested | `motivic_nishida_nilpotence` |
| Hornbostel v4 | Corollary 1.2(i) (p. 2) | over $\mathbb{C}$, $\mu_9$ is not nilpotent (from Andrews–Miller's Theorem 1.1) | `motivic_nishida_nilpotence` |
| Hornbostel v4 | Definition 2.2 (p. 6, text layer); Theorems 2.7, 2.8 (p. 9) | unstable motivic Kahn–Priddy at $p$ ⇒ $p$-power torsion in $\pi_{s,t}$, $s\ge1$, nilpotent; at $p=2$ it fails: $(\tau_2)_*\colon\pi_{9,2w+1}(D_2S^{4,w})\to\pi_{9,2w+1}(S^{8,2w})$ not 2-locally onto, $w=1,2,3$, $k$ not formally real | `motivic_nishida_nilpotence` |
| Hornbostel v4 | Corollary 2.11 (p. 12); §2 (p. 5) | over $\mathbb{R}$, $d_1\in\pi_{32,18}(L_{S/2}S)$ lifts to a unique non-nilpotent element of $\pi_{32,18}(S)$; rests on unpublished computations of Isaksen; $4d_1=0$ reported from Isaksen | `motivic_nishida_nilpotence` |
| Zibrowius, appendix to Hornbostel v4 | statement before Prop. A.1 and Proposition A.1 (p. 18) | perfect field of char $\ne2$: Nishida nilpotence holds in $\pi_{d,d}(S)$ for $d\le0$, and for all $d$ iff the field is formally real; for non-real fields $\eta\in K^{MW}_{-1}$ is torsion and not nilpotent | `motivic_nishida_nilpotence` |
| Hornbostel v1 (arXiv 1511.07292v1) | Question 2.1 (p. 3); Corollary 1.2; Corollary 2.8 | Question 2.1 and the discussion after it as in v4; Corollary 2.8 there: Kahn–Priddy fails over $\mathbb{C}$ at $p=2$, with $(\tau_2)_*\colon\pi_{9,9}(D_2S^{4,4})\to\pi_{9,9}(S^{8,8})$ | dates in `motivic_nishida_nilpotence` |

Read but not entered (see notes.md): Theorem 1.3 = Theorem 3.2 ($\pi_{*,*}S[\eta^{-1},\mu_9^{-1}]\to\pi_{*,*}KT$ onto, kernel $\pi_{*,*}KT$
shifted by $(7,4)$, over $\mathbb{C}$), Lemma 2.9 ($\epsilon$, $\rho$ not nilpotent over $\mathbb{R}$), Propositions 2.3–2.6 (motivic power
operations), Theorem 2.8's second bullet (conditional on an unproved unstable lift of $\mu_9$), Corollary 1.2(ii), (iii).

## Log, 2026-12-05 (Claude, classical stable: Clausen, p-adic J-homomorphisms and a product formula)

Read as arXiv 1110.5851v2 (28 Jan 2012, 42 pp., SHA-256 c3512835…2d97) on the page images of pp. 3 and 12–14; the
rest searched in the extracted text only.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Clausen (arXiv 1110.5851v2) | Theorem 0.1 (p. 3) | for $k>0$, after completion at an odd prime $\ell$, every $J_{\mathbb{Q}_p}$ ($p\le\infty$) has the same image on $\pi_{4k}$, mapping isomorphically to $\pi_{4k-1}$ of the $E(1)$-local sphere | reference `Clausen2011` (note) |
| Clausen v2 | §4.2, items 1–3 (p. 12) | for a generator $u$ of $\mathbb{Z}_\ell^\times$: $\pi_{2k-1}L_{K(1)}S\cong\mathbb{Z}_\ell/(u^k-1)$, $\pi_0\cong\mathbb{Z}_\ell$, other degrees zero (recalled as classical) | table `adams_image_of_j_stems_91_124` (citation) |
| Clausen v2 | Definition 4.3, Theorem 4.4 (p. 13) | for $n>0$ the subgroup $\mathrm{Im}(J)_n\subseteq\pi_nS_{\hat\ell}$ maps isomorphically to $\pi_nL_{K(1)}S$; each $\mathrm{Im}(J_{\mathbb{Q}_p})_n$ equals it, except possibly $p=\ell$, $n$ even | table (citation, statement) |
| Clausen v2 | after Theorem 4.4 and the proof, case $p=\infty$ (p. 14) | the statement about $J_{\mathbb{R}}$ is essentially classical (Adams); the proof is new, via Rezk's logarithm; $\mathrm{Im}(J_{\mathbb{R}})_n=\mathrm{Im}(J)_n$ | table (that $\mathrm{Im}(J)_n$ is the real image of J) |
| Clausen v2 | §0.2 (p. 3) | the author withdraws a claim made at Oberwolfach (Sept. 2011) for degrees not divisible by four | reference note |

Check made by the atlas: the composite $\mathrm{Im}(J)_n\to\pi_nS_{\hat\ell}\to\pi_nL_{K(1)}S$ is an isomorphism, so the
$\ell$-part of the image of J is a direct summand; $\nu_\ell(u^{2s}-1)=1+\nu_\ell(2s)$ if $\ell-1\mid2s$ and $0$ otherwise,
which is the odd part of Adams's $m(2s)$ (e.g. stem 107, $s=27$: $3^4$, $7$, $19$; the table has $\mathbb{Z}/81\oplus\mathbb{Z}/7\oplus\mathbb{Z}/19$).

## Log, 2026-12-05 (Claude, classical unstable: Ivanov–Mikhailov–Wu, nontriviality of the homotopy groups of S^2)

Read as arXiv 1506.00952v1 (2 Jun 2015, 8 pp., SHA-256 dd07df95…0163) on the page images of pp. 1–2 and 5–6; pp. 3–4
(the lambda algebra, Lemma 3) and 6–7 (the closing remark) in the extracted text only. The journal version (Homology
Homotopy Appl. 18 (2016) 337–344, titled "On nontriviality of certain homotopy groups of spheres") was not read.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Ivanov–Mikhailov–Wu (arXiv 1506.00952v1) | Theorem 1 and the next paragraph (p. 1) | $\pi_n(S^2)\neq0$ for $n\ge2$; hence $\pi_n(S^3)\neq0$ for $n\ge3$ | family `imw_s2_s3_nonvanishing` |
| IMW v1 | display after Theorem 1, "In particular" (p. 1) | for odd $p$ and $n\ge2$, $\mathbb{Z}/p\subseteq\pi_{(2p-2)n+1}(S^3)$; so $\mathbb{Z}/3\subseteq\pi_{4n+1}(S^3)$ and $\mathbb{Z}/15\subseteq\pi_{8n+1}(S^3)$ | families `imw_s2_s3_contains_z3`, `imw_s2_s3_contains_z15`; erratum (by) |
| IMW v1 | Introduction (pp. 1–2) | Curtis: $\pi_n(S^2)\neq0$ for $n\not\equiv1\pmod 8$; the 2-components of $\pi_9(S^3)$, $\pi_{10}(S^3)$ vanish; Gray (1984, Thm. 12(e)) covered the stems $\equiv1\pmod 8$ before, by another method; Conjecture 1 (2-component of $\pi_n(S^3)$ nonzero for $n>10$) | nonvanishing family (statement, citation note); reference note |
| IMW v1 | §3, (A) and (B), and the display combining them (p. 6) | (A) $\mathbb{Z}/p\subseteq\pi_{2(p-1)k+1}(S^3)$ for $k\not\equiv1$ mod $p$, from $\alpha_{k-1}$ and the CMN fibration; (B) the same for $k\not\equiv0$ mod $p$, from Toda's element with $H_p$-image $\alpha_{k-2}$ and Proposition 2; combined display printed for $k\ge1$; a "$\mathbb{Z}/15$-summand" in $\pi_{8l+1}(S^2)$, $l\ge2$ | the three families (sketch); erratum `imw_2015_k_at_least_1` |
| IMW v1 | §3, items (1)–(3) (p. 5) | the inputs: $\alpha_k$ not $p$-divisible for $k\not\equiv0$; the CMN fibre sequence with $\pi_*\Sigma^2$ = multiplication by $p$; Toda's map $I$ with $I$ after the boundary $=H_p$ | sketch |

Checks made by the atlas: (A) uses $\alpha_{k-1}$, so $k\ge2$; (B) uses Toda's element for $k-1\ge2$, so $k\ge3$; together
$k\ge2$, as on p. 1, while $k=1$, $p=3$ would contradict $\pi_5(S^3)\cong\mathbb{Z}/2$ (Serre, `serre_stem_2`). Against the
atlas's cells of $S^3$ (and $S^2$ where present): every recorded group or primary part for $3\le i\le45$ is nonzero;
$\mathbb{Z}/3$ lies in $\pi_9,\pi_{13},\pi_{21}$ and the 3-primary parts of $\pi_{29},\pi_{37},\pi_{45}$; $\mathbb{Z}/3$ and
$\mathbb{Z}/5$ in $\pi_{17}\cong\mathbb{Z}/30$, $\pi_{25}\cong\mathbb{Z}/210$ and the odd parts of $\pi_{33}$, $\pi_{41}$.

## Log, 2026-12-05 (Claude, classical unstable: Brunerie, the homotopy groups of spheres in homotopy type theory)

Read as arXiv 1606.05916v1 (19 Jun 2016, PhD thesis, 187 pp., SHA-256 df0f1654…c7cc) on the page images of PDF pages
1, 9–10, 65, 72, 91, 98 and 133 (printed pp. 1–2, 57, 64, 83, 90, 125; printed = PDF − 8); the abstract, pp. 3 and 84
(Proposition 3.4.4), §5.4 (pp. 115–116), the conclusion (pp. 127–128) and Appendix B in the extracted text only.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Brunerie (arXiv 1606.05916v1) | Theorem 1 and the paragraphs after it (pp. 1–2) | $\pi_4(S^3)\cong\mathbb{Z}/2$ in homotopy type theory; classically due to Freudenthal (1937); the thesis is not formalized, some intermediate results are, in the HoTT libraries for Coq, Agda and Lean | family `serre_stem_1`; reference note |
| Brunerie v1 | Corollary 6.3.3 and proof (p. 125) | $\pi_4(S^3)\cong\mathbb{Z}/2$ and $\pi_{n+1}(S^n)\cong\mathbb{Z}/2$ for $n\ge3$, from Corollary 5.4.7 (Hopf invariant $\pm1$ of the Hopf map, by the Gysin sequence of $\mathbb{C}P^2$) and Corollary 3.4.2 | family `serre_stem_1` |
| Brunerie v1 | Proposition 4.1.2 (p. 90) | the smash product is a 1-coherent symmetric monoidal product; "essentially admitted", only a sketch of proof | `serre_stem_1` (citation note); reference note |
| Brunerie v1 | Propositions 2.4.1, 2.4.2 (p. 57) | $\pi_k(S^n)$ trivial for $k<n$; $S^n$ is $(n-1)$-connected | rule `classical_vanishing` |
| Brunerie v1 | Proposition 2.6.8 (p. 64) | $\pi_2(S^2)\cong\mathbb{Z}$ and $\pi_k(S^2)\cong\pi_k(S^3)$ for $k\ge3$, from the Hopf fibration | rule `classical_hopf_iso` |
| Brunerie v1 | Proposition 3.4.1, Corollary 3.4.2 (p. 83) | $\pi_{n+k}(S^n)\to\pi_{n+k+1}(S^{n+1})$ iso for $n\ge k+2$, onto for $n=k+1$; $\pi_n(S^n)\cong\mathbb{Z}$ for $n\ge2$ | map rules `freudenthal_iso`, `freudenthal_edge` |
| Brunerie v1 | §5.4, Propositions 5.4.5–5.4.6, Corollary 5.4.7 (text only) | $\pi_{4n-1}(S^{2n})$ infinite (Hopf invariant of $[\iota_{2n},\iota_{2n}]$ is 2); the $n$ of $\pi_4(S^3)\cong\mathbb{Z}/n$ is 1 or 2, and 2 iff a map of Hopf invariant $\pm1$ exists | `serre_stem_1` (statement); not entered otherwise |

Indices: Brunerie's $\pi_{n+k}(S^n)$ with $n\ge k+2$ is the atlas's $\pi_i(S^n)$ with $i<2n-1$; $n=k+1$ is $i=2n-1$.

## Log, 2026-12-05 (Claude, η-periodic: Ormsby–Röndigs, the homotopy groups of the η-periodic motivic sphere spectrum, lane C)

Read as arXiv 1906.11670v2 (24 Sep 2019, 15 pp.; sha256 9e2d152f…8301, the campaign's fetch) on the page images of
pp. 1, 2, 12 and 13. Index translation (p. 1): $\pi_{m+n\alpha}\mathrm{S}=[(S^1)^{\wedge m}\wedge(\mathbb{A}^1\smallsetminus0)^{\wedge n},\mathrm{S}]$,
the atlas's $\pi_{m+n,n}$; for $\eta^{-1}\mathrm{S}$ it does not depend on $n$ and is the η-periodic atlas's $\pi_m$ (Milnor–Witt stem $m$).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Ormsby–Röndigs (arXiv 1906.11670v2) | Theorem 4.8 and proof (p. 12) | for $k$ not of characteristic 2 with $-1$ a sum of four squares, $\pi_\star\mathrm{sc}(\eta^{-1}\mathrm{S})\cong W(k)[\eta^{\pm1},\sigma,\mu]/(\sigma^2)$, $\lvert\sigma\rvert=3+4\alpha$, $\lvert\mu\rvert=4+5\alpha$; if moreover $\operatorname{cd}k<\infty$, $\mathrm{sc}(\eta^{-1}\mathrm{S})\simeq\eta^{-1}\mathrm{S}$; the proof reduces to characteristic 0 (Proposition 3.4) and uses collapse (Theorem 4.5) and convergence (Theorem 4.6) | `bh_eta_periodic_negative`, `bh_eta_periodic_stem_0`, `bh_eta_periodic_stems_4n_minus_1`, `bh_eta_periodic_stems_4n`, `bh_eta_periodic_stems_odd_only` (citation, role `confirmation`); `bh_eta_periodic_over_c`, `bh_eta_periodic_over_c_zero` (with $k=\mathbb{C}$; now `citation_checked`) |
| Ormsby–Röndigs v2 | Main Theorem (p. 2) | the same, written out: $W(k)$ for $m\ge0$, $m\equiv0,3\pmod4$, and $0$ otherwise, for $k$ of finite cohomological dimension, characteristic $\neq2$, $-1$ a sum of four squares | the same five items |
| Ormsby–Röndigs v2 | §1 (p. 1) | over $\mathbb{C}$, $W(\mathbb{C})\cong\mathbb{Z}/2$ in the stems $m\ge0$, $m\equiv0,3\pmod4$, reporting Andrews–Miller and Guillou–Isaksen (the line writes $\pi_{m+n\alpha}\mathrm{S}$; the paragraph is about $\eta^{-1}\mathrm{S}$) | `bh_eta_periodic_over_c` |

Read but not entered: Theorem 4.7 (characteristic 0 with slice profile $\{r_k\}$: $W(k)/2^{r_k}$ in stem $4\ell-1$, ${}_{2^{r_k}}W(k)$ in
stem $4\ell$, $k=\nu_2(4\ell)$, for $\mathrm{sc}(\eta^{-1}\mathrm{S})$), Conjecture 4.10 (profile $\{3,4,5,\dots\}$ over $\mathbb{Q}$) and the formula it
implies (p. 13), Conjecture 4.11 ($\eta^{-1}\mathrm{S}^\wedge_2\simeq\mathrm{jw}_3$). Corollary 4.9 is already cited by `or_eta_periodic_witt`.

## Log, 2026-12-05 (Claude, η-periodic: Culver–Quigley, kq-resolutions I, lane C)

Read as arXiv 1905.11952v3 (28 Dec 2020, 56 pp.; the campaign's fetch `pdf/1905.11952v3.pdf`) on the page images of pp. 1–3
and 39; p. 7 in the text layer. Setting (p. 2): from Theorem C on, an algebraically closed field of characteristic 0, in
2-complete cellular motivic spectra; p. 7 (4): the results hold for every such field. Indices: $\pi^F_{t,u}$ is the atlas's
$\pi_{t,u}$; with $\eta$ inverted the η-periodic atlas's stem is $m=t-u$, so $x$ $(0,0)$ is in stem 0, $y$ $(8,5)$ in stem 3, $v_1^4$ $(8,4)$ adds 4.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Culver–Quigley (arXiv 1905.11952v3) | Theorem 5.3 and proof (p. 39); Theorem E (p. 3) | $\pi_{**}(\eta^{-1}S^{0,0})\cong\mathbb{F}_2[h_1^{\pm1},v_1^4]\{x,y\}$, $\lvert\eta\rvert=(1,1)$, $\lvert v_1^4\rvert=(8,4)$, $x$ detected in ${}^{kq}E_\infty^{0,0,0}$, $y$ in ${}^{kq}E_\infty^{1,9,5}$, $\lvert y\rvert=(8,5)$; recovers Andrews–Miller | `bh_eta_periodic_over_c`, `bh_eta_periodic_over_c_zero` (citation, role `confirmation`) |
| Culver–Quigley v3 | §1 (p. 2); Remark list (4) (p. 7) | the conventions above | the same |

Read but not entered: Theorem B = 2.4 (Milnor–Witt stems 0 and 1 via $kq$, a reinterpretation of Morel and Röndigs–Spitzweck–Østvær,
whose identification with $K^{MW}_*$ and $K^M_*/24$ uses those works), Theorem C = 5.7 (the $v_1$-torsion-free component of the
$\mathbb{C}$-motivic stems; notes.md), Theorem D = 7.13 (the spectrum $j_o$).

## Log, 2026-12-05 (Claude, motivic unstable: Asok–Fasel, algebraic vs. topological vector bundles on spheres, lane D)

Read as arXiv 1402.4156v2 (5 Jun 2017, 14 pp.; sha256 12de6e09…696a, the campaign's fetch) on the page images of pp. 1–3
and 8–10; pp. 4–7 in the text layer (the spectral sequences of §2 and Proposition 3.1.1). Index translation (p. 3):
$\pi^{\mathbb{A}^1}_{i,j}$ is the sheaf of $S^i_s\wedge\mathbb{G}_m^{\wedge j}$, the atlas's $\pi_{i+j,j}$; $\mathrm{SL}_2\simeq\mathbb{A}^2\smallsetminus0=S^{3,2}$,
$\mathbb{A}^3\smallsetminus0=S^{5,3}$. Complex realization $\pi_{a,b}(S^{p,q})\to\pi_a(S^p)$ as in the conventions.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Fasel (arXiv 1402.4156v2) | Theorem 5 (p. 2) | $\pi^{\mathbb{A}^1}_{4,6}(\mathrm{SL}_2)(\mathbb{C})\to\pi_{10}(S^3)\cong\mathbb{Z}/15$ is surjective | `af_sl2_realization_onto_pi_2p_s3` |
| Asok–Fasel v2 | Theorem 3.2.1 and proof (pp. 8–9) | for $p=3,5$, $\pi^{\mathbb{A}^1}_{p-1,p+1}(\mathbb{A}^2\smallsetminus0)(\mathbb{C})\to\pi_{2p}(S^3)$ is surjective; $p=3$ from [AF14b, Theorem 7.5]; $p=5$ by comparing the symplectic spectral sequence with the topological one, using $\pi^{\mathbb{A}^1}_{3,5}(\mathbb{A}^3\smallsetminus0)(\mathbb{C})\cong\mathbb{Z}/24$ [AF15, Prop. 5.2.1] | `af_sl2_realization_onto_pi_2p_s3` (cells $(6,4)$, $(10,6)$ on $S^{3,2}$) |
| Asok–Fasel v2 | Theorem 3.3.1 and proof (p. 10); §3.3 (p. 9) | $\pi^{\mathbb{A}^1}_{5,7}(\mathbb{A}^3\smallsetminus0)\to\pi_{12}(S^5)\cong\mathbb{Z}/30$ is surjective (evaluated at $\mathbb{C}$ in the proof); proof only sketched, via the anti-symmetric spectral sequence | `af_a3_realization_onto_pi_12_s5` (cell $(12,7)$ on $S^{5,3}$) |
| Asok–Fasel v2 | Question 6 (p. 3) and the sentence before it (p. 2) | is $\pi^{\mathbb{A}^1}_{p-1,p+1}(\mathrm{SL}_2)(\mathbb{C})\to\pi_{2p}(S^3)$ surjective on $p$-components for every prime $p$? Positive for $p\le5$ | `af_lifting_first_p_torsion` |
| Asok–Fasel–Hopkins (arXiv 2008.03363v3) | Proposition 2.2.5 (2) and proof (pp. 15–16) | $k$ not formally real, char $\neq2$, $p$ odd: a $p_\epsilon$-torsion class $\alpha_1\in\pi^{\mathbb{A}^1}_{p-1,p+1}(S^{1,2})$; in characteristic 0 its complex realization generates the $p$-torsion ($\cong\mathbb{Z}/p$) of $\pi_{2p}(S^3)$ | `af_lifting_first_p_torsion` (answer for odd $p$; the link to Question 6 is the atlas's) |
| Asok–Fasel–Hopkins v3 | Bibliography [AF17] (p. 19, text layer) | Asok–Fasel, J. Ramanujan Math. Soc. 32(3), 201–216 | reference `AsokFasel2017Spheres` (journal data) |

Read but not entered: Theorem 1 ($\mathfrak{R}_{2,Q_{11}}$ surjective: rank 2 bundles on $Q_{11}$), Remarks 2–4, §4 (stable triviality of
the bundles), Propositions 2.1.1, 2.2.1, 2.3.1 and Corollaries 2.2.2, 2.3.2 (Grothendieck–Witt sheaves of $\mathrm{Sp}$ and
$\mathrm{GL}/\mathrm{Sp}$), Proposition 3.1.1 (topological). Recalled from [AF15, Proposition 5.2.1], not entered:
$\pi_{8,5}(\mathbb{A}^3\smallsetminus0)(\mathbb{C})\cong\mathbb{Z}/24$ (p. 9).

## Log, 2026-12-05 (Claude, motivic unstable: Asok–Fasel–Hopkins, localization and nilpotent spaces, lane D)

Read as arXiv 1909.05185v3 (18 Feb 2022, 63 pp.; the campaign's fetch `pdf/1909.05185v3.pdf`) on the page images of
pp. 1–3 and 57–62 (§5.3 and the start of the bibliography). Sections 2–4 and 5.1–5.2 not read. Indices: $Q_{2n-1}\simeq\mathbb{A}^n\smallsetminus0
\simeq\Sigma^{n-1}\mathbb{G}_m^{\wedge n}$ is the atlas's $S^{2n-1,n}$, $Q_{2n}\simeq(\mathbb{P}^1)^{\wedge n}$ its $S^{2n,n}$; $\pi^{\mathbb{A}^1}_i(X)$ is the atlas's
$\pi_{i,0}(X)$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Fasel–Hopkins (arXiv 1909.05185v3) | Theorem 5 (pp. 3–4); Theorem 5.3.3 and proof (p. 57) | $k$ not formally real: $Q_{2n-1}\to K(\mathbb{Z}(n),2n-1)$ (fundamental class) an $\mathbb{A}^1$-equivalence for $n=1$, a $\mathbb{Q}$-$\mathbb{A}^1$-weak equivalence for $n\ge2$ | note `beyond_rational_motivic_spheres` |
| AFH v3 | Remarks 5.3.4, 5.3.5 (p. 57) | complex realization gives $S^{2n-1}\to K(\mathbb{Z},2n-1)$; stable variant due to Morel | note |
| AFH v3 | Corollary 5.3.7 and proof (p. 58) | $k$ not formally real, $n>1$, $L/k$: Beilinson–Soulé in weight $n$ for all subfields of $L$ ⇔ $\pi^{\mathbb{A}^1}_i(\mathbb{A}^n\smallsetminus0)_{\mathbb{Q}}(L)=0$ for $i\ge2n-1$ ⇔ $\mathbf{H}^{\mathbb{A}^1}_i(\mathbb{A}^n\smallsetminus0,\mathbb{Q})(L)=0$ for $i\ge2n-1$; proof: $\pi^{\mathbb{A}^1}_i(K(\mathbb{Z}(n),2n-1))(L)=H^{2n-1-i,n}(L,\mathbb{Z})$ | problem `afh_rational_vanishing_punctured_affine_space`, note |
| AFH v3 | Remark 5.3.8 (p. 59) | Beilinson–Soulé known for finite fields, totally imaginary number fields, function fields of curves over finite fields; integral $\mathbb{A}^1$-homology vanishing of $\mathbb{A}^n\smallsetminus0$ above $2n-1$ is a case of Morel's Conjecture 6.34 | problem |
| AFH v3 | Proposition 5.3.10 and proof (pp. 59–60) | $k$ not formally real, $R\subset\mathbb{Q}$ with $2$ invertible: the $\mathbb{A}^1$-EHP sequence $Q_{2n-1}\to\Omega Q_{2n}\to\Omega Q_{4n-1}$ splits, $\Omega Q_{2n}\simeq Q_{2n-1}\times\Omega Q_{4n-1}$ $R$-locally | note |
| AFH v3 | Theorem 5.3.11 (p. 60); Remark 5.3.13 (p. 62) | $k$ not formally real, $n\ge1$: $\mathbb{Q}$-$\mathbb{A}^1$-fibre sequence $Q_{2n}\to K(\mathbb{Z}(n),2n)\to K(\mathbb{Z}(2n),4n)$; realizes to Serre's | note |

Read but not entered: Theorem 3 = Theorem 5.2.1 ($\mathrm{SL}_n\simeq\prod Q_{2i-1}$ after inverting $(n-1)!$; not read at its locator),
Corollary 5.3.9 (cohomology of $K(\mathbb{Z}(n),2n-1)$ with coefficients in a strictly $\mathbb{A}^1$-invariant $\mathbb{Q}$-sheaf), Theorem 5.1.1 (Morel's
degree, already in the atlas).

## Log, 2026-12-05 (Claude, motivic stable: Quigley, motivic Mahowald invariants over general base fields, lane C)

Read as arXiv 1905.03902v2 (the campaign's fetch `pdf/1905.03902v2.pdf`, 14 pp.) on the page images of pp. 2–4, 12 and 13.
Pages 5–11 (motivic Lin theorem, Section 3) not read; Theorem 3.1 (algebraically closed fields vs. $\mathbb{C}$, after Wilson and
Wilson–Østvær) is used by the proof and not re-read. Indices: $\pi^F_{s,w}(S^{0,0})$ is the atlas's $\pi_{s,w}(\mathbb{1}_F)$; $\sigma\in\pi_{7,4}$, $16\sigma\in\pi_{7,4}$
and $v_1^4\eta\in\pi_{9,5}$ (p. 3). The bidegrees of the families are the atlas's, from $P=(8,4)$, $h_1=(1,1)$, $\tau=(0,-1)$, $h_3=(7,4)$ in
(stem, weight).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Quigley (arXiv 1905.03902v2) | Definition 4.4, Theorem 4.5 and proof (p. 13) | char $F>2$: the classes $v_1^{4i}\eta$, $v_1^{4i}\tau\eta^2$, $v_1^{4i}\tau\eta^3$, $v_1^{4i}8\sigma$ of $\pi^F_{**}(S^{0,0})$, detected by $P^ih_1$, $P^i\tau h_1^2$, $P^i\tau h_1^3$, $P^ih_0^3h_3$, are nonzero; char $F=0$: $v_1^{4i}\tau\eta^2$, $v_1^{4i}\tau\eta^3$ nonzero; proof by base change along $k\to F\to L$ and $\pi^L_{**}\cong\pi^{\mathbb{C}}_{**}$ (Theorem 3.1) | the five `quigley_v1_periodic_*` families |
| Quigley v2 | Introduction (pp. 2–3) | the same theorem; $v_1^4\eta\in\pi_{9,5}$ detected by $Ph_1$ over $\mathbb{C}$; over $\mathbb{R}$, $16\sigma\in\pi_{7,4}$ is nonzero (from Dugger–Isaksen) | index anchors |
| Quigley v2 | §1.2 (5) (p. 4) | everything implicitly $(2,\eta)$-complete | localization marker (completion at 2, read as 2-completion over $\mathbb{F}_q$ and number fields by Hu–Kriz–Ormsby, as in the atlas's note `beyond_eta_completed_stems`; HKO not re-read) |

Read but not entered: Theorems 4.1, 4.2, 4.6 (Mahowald invariants of $2^i$ and $(2+\rho\eta)^i$: no cell), Example 1.1 (over $\mathbb{R}$, reported
from Dugger–Isaksen and Belmont–Isaksen), the $8\sigma$ family (outside the display window, notes.md).

## Log, 2026-12-05 (Claude, motivic unstable: Asok–Fasel 2015, π_{3,5}(A³∖0) and its realizations, lane D)

Read as arXiv 1209.5631v4 (11 Jun 2014, 33 pp.; sha256 168a5c4b…193c, fetched today by `lit.py start --force`; the version
the atlas's reference `AsokFasel2015JAMS` names) on the page images of pp. 6, 21, 22, 23 and 24; p. 3 (Theorem 3) in the text
layer. Indexing (§2.1, p. 6): $\pi^{\mathbb{A}^1}_{i,j}$ is the sheaf of $S^i_s\wedge\mathbf{G}_m^{\wedge j}$, the atlas's $\pi_{i+j,j}$; $\mathbb{A}^3\smallsetminus0=S^{5,3}$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Fasel (arXiv 1209.5631v4) | §2.1 (p. 6) | the indexing above; $k$ perfect throughout, infinite for the appeals to Morel's Theorem 2.2.1 | all items (index translation) |
| Asok–Fasel v4 | Lemma 5.1.1 (p. 21) | for even $n$, $(\mathbf{T}_{2n+1})_{-2n}\cong(\mathbf{F}_{2n+1})_{-2n}$, a fibre product of $\mathbf{I}$ and $\mathbf{K}^M_1/(2n)!$ over $\mathbf{K}^M_1/2$ | `pi_8_5_of_s_5_3` |
| Asok–Fasel v4 | Proposition 5.2.1 and proof (pp. 22–23) | $\pi^{\mathbb{A}^1}_{3,5}(\mathbb{A}^3\smallsetminus0)\cong\mathbb{Z}/24\times_{\mathbb{Z}/2}\mathbf{W}$, generated as a $\mathbf{K}^{MW}_0(k)$-module by $\delta$; proof: $(\mathbf{GW}^3_4)_{-5}=0$, so the group is $(\mathbf{F}_5)_{-5}$, then Lemma 5.1.1 | `pi_8_5_of_s_5_3` (value written as the extension $\mathbb{Z}/12\,.\,\W$, the atlas's rewriting) |
| Asok–Fasel v4 | §5.3 (p. 23); Corollary 5.3.1 and proof (p. 24) | over $\mathbb{C}$, realization of $\mathbb{A}^3\smallsetminus0\to X_3\to\mathrm{SL}_5/\mathrm{SL}_4$ is $S^5\to SU(6)/Sp(6)\to S^9$, $\pi_8(SU/Sp)=0$; $\pi^{\mathbb{A}^1}_{3,5}(\mathbb{A}^3\smallsetminus0)(\mathbb{C})\to\pi_8(S^5)=\mathbb{Z}/24$ is an isomorphism, $\delta\mapsto u\Sigma\nu^{top}$ | `pi_8_5_of_s_5_3_c` |
| Asok–Fasel v4 | §5.4, Corollary 5.4.1 and proof (p. 24) | real points: $S^2\to SO(6)/U(3)\to S^4$, connecting map the Hopf map; for every $j\ge0$, real realization $\pi^{\mathbb{A}^1}_{3,j}(\mathbb{A}^3\smallsetminus0)(\mathbb{R})\to\pi_3(S^2)=\mathbb{Z}$ is surjective (as printed; wrong for $j\ge6$ by AFW Proposition 3.2.1, so since 2026-12-23 the rule has $0\le j\le5$) | `af_real_realization_a3_onto_pi3_s2`; implication of `pi_3_0_of_s_5_3` (unknown → surjective); implication of `pi_8_5_of_s_5_3` |

Read but not entered: Remark 5.3.2, Remark 5.4.2 (expects $\pi^{\mathbb{A}^1}_{4,5}(\mathbb{P}^{1\wedge3})=\mathbb{Z}/24$, "should": an expectation, not a theorem),
Remark 5.1.3 (classical $\pi_{4n}(X_n(\mathbb{C}))$), Theorem 2 (splitting of vector bundles).

## Log, 2026-12-05 (Claude, motivic stable: Ananyevskiy–Elmanto–Röndigs–Yakerson, the motivic Adams conjecture, lane C)

Read as arXiv 2310.00974v2 (8 May 2025, 26 pp.; the campaign's fetch `pdf/2310.00974v2.pdf`) on the page images of
pp. 4, 22 and 23. Sections 2–6 (the Adams conjecture proper) and the case $e=2$ of the proof of Theorem A.2 (p. 24) not
read. Indices: the notation table (p. 4) defines $\Sigma^p_s,\Sigma^p_t,\Sigma^p_T$ as the $p$-fold simplicial,
$(\mathbb{G}_m,1)$- and $T$-suspensions, so $\pi_{s+(w)}(\mathbb{1})=\mathrm{Hom}(\Sigma^w_t\Sigma^s_s\mathbb{1},\mathbb{1})$ is the atlas's
$\pi_{s+w,w}$, Milnor–Witt stem $m=s$ (paper's $s$), weight $w$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| AERY (arXiv 2310.00974v2) | Theorem A.2 (p. 22) | $F$ a field of exponential characteristic $e$; for "0 < s, w ∈ N" there is $N$ depending only on $s,w$, not on $F$, with $\pi_{s+(w)}\mathbb{1}[1/e]$ $N$-torsion; no value of $N$ | note `uniform_torsion_bound_motivic_stems` |
| AERY v2 | Proof of Theorem A.2, case $e\neq2$ (p. 23) | $\eta$-arithmetic square; $\eta$-inverted part torsion by Bachmann–Hopkins (Theorem 8.1); $\eta$-complete part by the slice spectral sequence, a finite filtration whose last piece is $0$, $W(F)/2^a$ or ${}_{2^a}W(F)$ | note |
| AERY v2 | Notation table (p. 4) | $\Sigma_t$ is the $(\mathbb{G}_m,1)$-suspension | reference note, note |

Read but not entered: Lemma A.1 (torsion of the Witt group, cited from EKM), the remark on $\nu$ (p. 2, finding f2; agrees
with the atlas's $\mathbb{Z}/24$ at $\pi_{3,2}$, a remark without proof). The range "0 < s, w ∈ N" is ambiguous about $w=0$;
the note states $w\ge1$, the narrower reading.

## Log, 2026-12-05 (Claude, classical unstable: Milnor–Moore, rational homotopy of H-spaces; technique only)

Read in Konrad's local library file `milnor-moore65 - On the structure of hopf algebras.pdf` (55 pp., SHA-256
1b938a561d31bd5c…), the JSTOR scan of the journal version: Annals of Mathematics, Second Series, Vol. 81, No. 2
(Mar. 1965), pp. 211–264, stable URL jstor.org/stable/1970615; received June 27, 1963 (p. 264). Page images of pp. 211,
234, 244, 262, 263, 264; other pages only in the extracted text (to locate 4.18 and 5.18).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Milnor–Moore (Annals 81, JSTOR scan) | p. 211, introduction | the eight sections; §5: in characteristic 0 graded Lie algebras correspond to primitively generated Hopf algebras; an appendix on characteristic-0 homology of H-spaces | reference note |
| Milnor–Moore | Corollary 4.18 (p. 234) | for a connected quasi Hopf algebra over a field of characteristic 0, the comultiplication is commutative and associative iff $P(A)\to Q(A)$ is onto | technique `milnor_moore` (citation 2) |
| Milnor–Moore | Theorem 5.18 (p. 244) | in characteristic 0, $PU$ is the identity of graded Lie algebras and $UP$ the identity of primitively generated Hopf algebras | technique `milnor_moore` (summary, sentence 1) |
| Milnor–Moore | Appendix (pp. 262–263) and its Theorem (p. 263) | for a connected homotopy-associative H-space $G$ with unit, $H_*(G;K)=U(P(H_*(G;K)))$; the Samelson product on $\pi_*(G)\otimes K$ satisfies (1)–(3), the Hurewicz map is a Lie map; its image is exactly the primitives (Cartan–Serre); hence $U(\pi_*(G)\otimes K)\to H_*(G;K)$ is an isomorphism of Hopf algebras; topological groups qualify | technique `milnor_moore` (summary, sentence 2); reference note |

The atlas's step: $\Omega S^{n+1}$ ($n\ge1$) is a pathwise connected homotopy-associative H-space with unit and
$\pi_q(\Omega S^{n+1})=\pi_{q+1}(S^{n+1})$; said so in the technique's verification note. The paper does not mention spheres.

## Log, 2026-12-05 (Claude, classical unstable: Mimura–Toda, Topology of Lie Groups, the Hopf fiberings and the suspension)

Read in Konrad's local DjVu scan `mimuratodatopology91 - mimura and toda - topology of lie groups. i, ii.djvu` (SHA-256
bb177956ba6195c1…), the AMS edition (Translations of Mathematical Monographs 91, 1991; translated from the Japanese of
1978; ISBN 0-8218-4541-1 on the copyright page), on the page images of pp. 212–215 and 218–219; the rest of Ch. IV §6 and
the table of contents in the extracted text only. Page numbers are the printed ones.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura–Toda (AMS 1991) | Ch. IV, Theorem 6.5 (p. 213) | (1) for $n=2,4,8$ the bundle $SO(n)\to S^{n-1}$ has a cross section; (2) given a cross section, there is a fibre bundle $S^{n-1}\to S^{2n-1}\xrightarrow{h}S^n$ with $\pi_i(S^{n-1})\oplus\pi_{i+1}(S^{2n-1})\cong\pi_{i+1}(S^n)$, $(\alpha,\beta)\mapsto S\alpha+h_*\beta$ | map rule `hopf_edge_suspension_iso` (sketch); note `hopf_fibration_splittings` |
| Mimura–Toda | Ch. IV, 6.7 and 6.7′ (p. 214) | 6.7: $S$ onto for $k\le2n-1$, iso for $k<2n-1$; 6.7′: for $n=1,3,7$, $S\colon\pi_k(S^n)\to\pi_{k+1}(S^{n+1})$ is a monomorphism, in particular $\pi_{2n-1}(S^n)\cong\pi_{2n}(S^{n+1})$ | map rule `hopf_edge_suspension_iso`; note |
| Mimura–Toda | Ch. IV, (6.8), 6.9, Theorem 6.10 (p. 215) | $\pi_k(S^3)\cong\pi_k(S^2)$, $k\ge3$; $\pi_{n+1}(S^n)\cong\pi_{n+2}(S^n)\cong\mathbb{Z}/2$ for $n\ge3$ resp. $n\ge2$; Serre's finiteness theorem | note (citation for $m=2$); otherwise not entered (in the atlas from Serre, Toda) |
| Mimura–Toda | Ch. IV, Table 4.2 (p. 219) | $\pi_k(Sp(1))=\pi_k(S^3)$ for $3\le k\le8$: $\mathbb{Z},\mathbb{Z}/2,\mathbb{Z}/2,\mathbb{Z}/12,\mathbb{Z}/2,\mathbb{Z}/2$ | not entered; agrees with `toda_unstable_table` |

Checks made by the atlas: the composite $\pi_{2n-1}(S^n)\to\pi^s_{n-1}$ is an isomorphism for $n=1,3,7$ by 6.7′ and 6.7
($\pi_{2n}(S^{n+1})$ lies in the stable range); the cells agree ($\pi_1(S^1)=\pi^s_0=\mathbb{Z}$,
$\pi_5(S^3)=\pi_6(S^4)=\mathbb{Z}/2$, $\pi_{13}(S^7)=\pi_{14}(S^8)=\mathbb{Z}/2$). The splitting for $m=4,8$ was checked as
abstract groups against every integral cell of data/atlas.yaml (2026-12-05) where the cell and both summands are
recorded: $\pi_i(S^4)$ for $6\le i\le26$ and $\pi_i(S^8)$ for $26\le i\le30$, all agree (e.g. $\pi_{18}(S^4)\cong
\mathbb{Z}/2520\oplus\mathbb{Z}/6\oplus\mathbb{Z}/2\cong\mathbb{Z}/30\oplus\mathbb{Z}/504\oplus\mathbb{Z}/2$,
$\pi_{30}(S^8)\cong\mathbb{Z}/1440\oplus\mathbb{Z}/24\oplus(\mathbb{Z}/2)^4\cong\pi_{29}(S^7)\oplus\pi_{30}(S^{15})$).

## Log, 2026-12-05 (Claude, classical stable: Carrick–Davies, periodic families of height two)

Read as arXiv 2506.20507v2 (5 Sep 2025; "Date: September 8, 2025" on p. 1) on the page images of pp. 1–8 and 21–27
(Table 1 on p. 3 from the page image; the readers' extracted text of it was garbled). Pp. 9–20 (synthetic spectra, the
synthetic Hurewicz image of TMF, Theorem 4.2) not read; Equation (4.2) only as the proof of Theorem 5.4 (p. 23) states it. No published version checked.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Carrick–Davies (arXiv 2506.20507v2) | Theorem A (p. 2) and Table 1 (p. 3) | 125 nonzero $v_2^{32}$-periodic families in $\pi_d\mathbf{S}_2$, $d$ congruent mod 192 to the Degree column, of the order in the Group column, all with trivial image in $\pi_*\mathrm{TMF}$. Group column: $\mathbf{Z}/8$ in rows 23a, 71a, 170a; $\mathbf{Z}/4$ in 47a, 74a, 119a, 170b; $\mathbf{Z}/2$ in 23b, 26, 47b, 48, 71b, 72, 73, 74b, 95, 119b, 120, 122, 143, 144, 145, 167, 168, 169, 170c; the # families column sums to 125 | `cd_192_periodic_order_8`, `cd_192_periodic_order_4`, `cd_192_periodic_order_2` |
| CD v2 | Definition 2.1 (p. 7) | a $v_h^k$-periodic family generated by $x$ is $(v^t(x))_{t\ge0}$; nonzero if every member is nonzero | the three families (start at $j=0$) |
| CD v2 | Table 2 (p. 4), §1.2 (pp. 3–4) | the generators per row; families counted "in a maximal sense", one per periodic factor of a generator | the three families (statements) |
| CD v2 | Theorem 5.2 and its proof, Table 3 (pp. 22–23) | the rows with a check mark have nonzero image in $J_0(3)$; $\nu\bar\kappa$ has order 8 | `cd_192_periodic_order_8` (sketch, citation) |
| CD v2 | Theorem 5.1 (p. 21); Theorem 5.4 = Theorem A and its row-by-row proof (pp. 23–27) | the rows 26, 74a, 74b, 122, 170a–c by the filtration argument (Equation (5.1)); the count per row | the three families (sketch, citation) |
| CD v2 | Remarks 1.3–1.5 (pp. 5–6), Remark 5.5 (p. 27) | which rows recover families of Hopkins–Mahowald, Behrens–Hill–Hopkins–Mahowald, Bhattacharya–Bobkova–Quigley and Bobkova–Quigley (the last two expected, not proved, to share subfamilies); all families nonzero $T(2)$-locally by definition, $K(2)$-locally as claimed in Remark 5.5 | `cd_192_periodic_order_2` (statement); not entered otherwise |

Checks made by the atlas: each class mod 192 is entered once, in the family of the largest order its rows give (23, 71, 170
order 8; 47, 74, 119 order 4; the other thirteen order 2). $\pi_d\mathbf{S}_2$ is the 2-primary part of the finite group
$\pi^s_d$ ($d>0$), so the bounds hold for $\pi^s_d$. Against the atlas's 2-primary groups: $\pi^s_{23}\supseteq\mathbb{Z}/8$,
$\pi^s_{47}\supseteq\mathbb{Z}/4$, $\pi^s_{74}\supseteq\mathbb{Z}/4$, and stems 26, 48, 72, 73 are nonzero; stems 71, 95, 119, 120,
122 are open in the atlas (bounds only), with no contradiction.

Not entered: Corollary B (exotic spheres in dimensions 72, 144, 168 mod 192, very exotic in 143, 145, 169; no atlas of
exotic spheres), the $T(2)$- and $K(2)$-local nonvanishing as such, the Questions of §5.4, the number of families per
stem (only the order of one element per stem is a cell bound).

## Log, 2026-12-05 (Claude, classical stable: Bobkova–Quigley, simple η-torsion families)

Read as arXiv 2410.21181v3 (3 Apr 2026) on the page images of pp. 1–6 and 12–13. Pp. 7–12 (Lemmas 2.4–2.7, Table 1 of
tmf-homology classes) not read. Earlier arXiv versions and any published version not read.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Bobkova–Quigley (arXiv 2410.21181v3) | Theorem A (p. 2) | for $m\in\{23,73,95,120,145\}$ and $k\in\mathbb{N}$ there is a simple $\eta$-torsion element in stem $m+192k$ with trivial tmf-Hurewicz image (2-local, §2) | `bq_192_periodic_simple_eta_torsion` |
| BQ v3 | Remark 1.1 (p. 2) | BBQ constructed no elements in 73, 120, 145 mod 192, so these are new; the elements in 23 and 120 mod 192 likely coincide with BBQ's (contradictory about 120 as printed; see notes.md) | reference note, family statement (only "new: 73, 120, 145") |
| BQ v3 | Remark 1.2 (p. 2) | for $k=0$ the elements in 23 and 73 are expected to be detected by $gh_1^3$ and $\Delta h_1d_0e_0^2$ in the Adams spectral sequence (no proof) | citation note only |
| BQ v3 | Theorem 2.1 and its proof, (4)–(11) (pp. 5–6) | the cofiber sequences $S\to C\to Y\to A_1$; case (1) gives a 192-periodic family $\{\bar s_{k-6+192i}:i\in\mathbb{N}\}$ of nonzero simple $\eta$-torsion elements with trivial Hurewicz image, the first in $\pi_{k-6}S$ | family (start at $j=0$, sketch) |
| BQ v3 | proof of Theorem A (p. 12) | the classes $y_{26,4},y_{76,10},y_{98,4},y_{123,11},y_{148,18}\in\mathit{tmf}_*Y$ satisfy the hypotheses of Theorem 2.1(1) | family (sketch; stems 23, 73, 95, 120, 145 by $s\mapsto s-3$) |
| BQ v3 | Corollary 1.5 (p. 3) | very exotic spheres in at least 100 classes mod 192; BBQ and earlier work did not cover 120 mod 192 | reference note (supports reading Remark 1.1 as "new in 120") |

Checks made by the atlas: the stems from the classes $y_s$ ($c=p_2(y_s)\in\mathit{tmf}_{s-1}C$, element in $\pi_{s-3}S$) agree
with Theorem A. A nonzero 2-local element of the finite group $\pi^s_d$ ($d>0$) gives $\mathbb{Z}/2\subseteq\pi^s_d$; "simple
$\eta$-torsion" does not by itself bound the order, so only $\mathbb{Z}/2$ is entered. Against the atlas: the 2-primary
$\pi^s_{23}$ and $\pi^s_{73}$ are nonzero; stems 95 and 120 are open there (at 120 the 2-primary cokernel of J contains
$(\mathbb{Z}/2)^2$). Carrick–Davies (arXiv 2506.20507v2, Table 1, p. 3) have families of order 2 or more in all five classes.

Not entered: Theorem B (fifteen tmf-detected families with simple $\eta$-torsion lifts; the nonvanishing in those stems is
Behrens–Mahowald–Quigley's, and "simple $\eta$-torsion" is not a cell bound), Remark 1.3 ($T(2)$-, $K(2)$-local
nonvanishing, stated as easy without proof), Corollary 1.5 (exotic spheres).

## Log, 2026-12-05 evening (Claude, modelling changes: nothing read anew)

The modelling changes of SPEC §2.4.1 (unnamed bound), §2.4.2 (direct sums), §13.18–§13.20 rest on readings logged
above; nothing was read for them.

| Record | Rests on | What changed |
|---|---|---|
| rule `hopf_splitting_s4_s8` (`citation_checked`) | Mimura–Toda, Ch. IV, Theorem 6.5 (p. 213), as logged for the note `hopf_fibration_splittings` | new direct-sum rule; the cell $\pi_i(S^n)$, $i\geq1$, for the theorem's $\pi_{i+1}(S^n)$ and the cases $n=4,8$ only are the atlas's. The rule agrees with all 33 cells of the window that hold a value and both summands (31 integral, 2 at 2-completion) and fills 12 empty cells $\pi_i(S^8)$, $33\le i\le49$, 3-completed |
| rule `aery_uniform_torsion_bound` (`citation_checked`) | AERY, Theorem A.2 (p. 22) and its proof for $e\neq2$ (p. 23), as logged for the note `uniform_torsion_bound_motivic_stems` | the note became an exponent rule with an unnamed bound (`m >= 1 and w >= 1`, base `perfect_field`, the characteristic inverted); the note is removed. E056 finds no free summand among the 42 concrete values in its region |
| map rules `dugger_isaksen_iso`, `dugger_isaksen_inj`; the implication of `motivic_stable_pi_3_2` | Dugger–Isaksen, Theorem 1.5 / 4.1, as logged | "after 2-completion" moved from `qualifier` to `localization: {kind: completion, at: 2}`; verification unchanged |
| families `abh_first_stem_punctured`, `abh_first_stem_s3` | ABH Theorems 7.2.1, 7.2.2(3), as logged | restricted to $j\geq d-3$ resp. $r\geq d-3$, as `abh_first_stem_suspended`; verification unchanged. That Röndigs–Spitzweck–Østvær give the quotient below $d-3$ as $\pi_{-3,-4}f_0\mathrm{KQ}$ is from the frontier search of 2026-12-05, not read at a locator |

## Log, 2026-12-05 (Claude, classical stable: Barratt–Jones–Mahowald 1984, θ_5 and the 2-primary stems 30, 41, 45)

Read in Konrad's local PDF `Journal of London Math Soc - December 1984 - Barratt - Relations Amongst Toda Brackets and
the Kervaire Invariant in.pdf` (SHA-256 d0876e8816e55527…), the journal version: J. London Math. Soc. (2) 30 (1984)
533–550, doi 10.1112/jlms/s2-30.3.533 (received 19 Nov. 1982, revised 8 Dec. 1983 and 27 Feb. 1984). Page images of
pp. 533–538 and 540–545; pp. 539 and 546–550 (incl. the appendix and the references) in the extracted text only.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| BJM 1984 (journal) | Introduction (p. 533); Theorem 2.1 (pp. 536–537) | a stable complex $X$ and maps $f\colon S^{62}\to X$, $g\colon X\to S^0$ with $gf=\theta_5\in\pi_{62}$ (2-primary), detected by $\phi_{5,5}$; so a 62-dimensional framed manifold of Kervaire invariant one exists | entry `classical_stable_pi_62_theta5` (citation, role original); problem `kervaire_invariant_problem` (history 1984); note `kervaire_invariant_one` (citation) |
| BJM 1984 | p. 538 | $\theta_4^2=0$ is not proved here; the better argument giving $\theta_5$ with $2\theta_5=0$ is referred to refs. [11, 4] | entry `classical_stable_pi_62_theta5` (citation note: existence only) |
| BJM 1984 | §2, p. 537 | $\theta_4$ is the unique nontrivial element of $\pi_{30}=\mathbb{Z}/2$ (2-primary), citing Mahowald–Tangora 1967 | entry `classical_stable_pi_30_two_primary` (citation; Mahowald–Tangora second hand) |
| BJM 1984 | Theorem 3.3(ii), (iii) (p. 542) | $\pi_{45}=\mathbb{Z}/16\oplus\mathbb{Z}/2\oplus\mathbb{Z}/2\oplus\mathbb{Z}/2$ (2-primary), generators of orders 16, 2, 2, 2; (i), (ii) proved in part 2 of Tangora (Aarhus 1970) | table `ravenel_stable_stems_34_45_two_primary`, cell $k=45$ (cell citations; Tangora second hand, original) |
| BJM 1984 | proof of Lemma 2.4(i), N.B. (p. 544) | $\pi_{41}=(\mathbb{Z}/2)^5$ (2-primary), by the corrections of Barratt–Mahowald–Tangora to Mahowald–Tangora | same table, cell $k=41$ (cell citations; BMT second hand, original) |
| BJM 1984 | pp. 540, 544, 545 | $\pi_{29}=0$, $\pi_{18}=\mathbb{Z}/8\oplus\mathbb{Z}/2$, $\pi_{16}=\mathbb{Z}/2\oplus\mathbb{Z}/2$ (2-primary), used in proofs | not entered (agree with the atlas; well sourced already) |

Checks made by the atlas: the cells agree ($\pi^s_{45}$ 2-primary $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^3$, $\pi^s_{41}$
2-primary $(\mathbb{Z}/2)^5$, $\pi^s_{30}$ 2-primary $\mathbb{Z}/2$, and $\pi^s_{29}$, $\pi^s_{18}$, $\pi^s_{16}$). That
$\phi_{5,5}$ detects the same classes as $h_5^2$ is the classical identification (Adams), the atlas's step.

## Log, 2026-12-05 (Claude, classical stable: Adams, On the groups J(X)—I, the Adams conjecture)

Read in Konrad's local PDF `1-s2.0-0040938363900016-main.pdf` (SHA-256 07aa3fdd369dcb82…), the journal version: Topology
2 (1963) 181–195 (received 29 May 1963), on the page images of pp. 181–184; §§2–4 in the extracted text only.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Adams, J(X) I (journal) | §1, p. 181 | $J(X)=K_R(X)/T(X)$; for a sphere, $\tilde J(X)$ is the image of the classical J-homomorphism (Atiyah) | reference note; problem `adams_conjecture_problem` (statement) |
| Adams, J(X) I | §1, p. 182 | $J'(X)$ is a lower bound for every $X$; $J''(X)$ an upper bound, proved so far for $\mathbb{R}P^n$, $\mathbb{C}P^n$ and $S^m$ with $m\not\equiv0\bmod 8$ | table `adams_image_of_j_stems_91_124` (citation note) |
| Adams, J(X) I | §1, Conjecture 1.2, Theorems 1.3, 1.4 (p. 183) | the Adams conjecture: $k^e(\Psi^k-1)y\mapsto0$ in $J(X)$; true for combinations of $O(1)$-, $O(2)$-bundles, and over $S^{2n}$ for $y$ in the image of $K_C(S^{2n})\to K_R(S^{2n})$; Part II turns 1.4 into the result on the J-homomorphism; if 1.2 holds, $J''(X)$ is an upper bound | problem `adams_conjecture_problem` (history 1963); table `adams_image_of_j_stems_91_124` (citation) |

Not read anew: Quillen 1971, Theorem 1.1 (history line 1971), as read earlier for the reference `Quillen1971`. The last
sentence of the problem's statement restates the table `adams_image_of_j_stems_91_124` (Adams 1966, Quillen 1971).

## Log, 2026-12-05 (Claude, classical stable: Adams, On the groups J(X)—III)

Read in Konrad's local PDF `J-III.pdf` (SHA-256 d02ff275a2122d11…), the journal version: Topology 3 (1965) 193–222
(received 25 November 1963), on the page images of pp. 193 and 218; the rest in the extracted text only.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Adams, J(X) III (journal) | §1, Theorem 1.1 and the paragraph before it (p. 193) | $J'(X)$ is a lower bound, $J''(X)$ conjecturally an upper bound for $J(X)$; Theorem 1.1: $J'(X)=J''(X)$ for every finite CW-complex $X$ (the subgroups $V(X)=W(X)$) | problem `adams_conjecture_problem` (history 1965) |
| Adams, J(X) III | §1 (p. 193), §7 (p. 218) | announces for Part IV that the image of the stable J-homomorphism in stem $8m+3$ is a direct summand; §7 is a heuristic generalisation, explicitly not theorems | not entered (Part IV, `Adams1966`, is already cited for the summand) |

Check made by the atlas: "so the conjecture would determine $J(X)$" combines Theorem 1.1 with J(X) I, p. 182 ($J'$ a
lower bound for all $X$; $J''$ an upper bound where the conjecture holds, p. 183).

## Log, 2026-12-05 (Claude, classical stable: Miller–Ravenel, Mark Mahowald's work on the homotopy groups of spheres)

Read in Konrad's local scan `miller-ravenel.pdf` (SHA-256 be0ad0cdf3b637ca…), on the page images of all 30 pages. The scan
is the authors' typescript in the Contemporary Mathematics style (header "Volume 00, 0000"), pages 1–30; the published
version, Contemp. Math. 146 (1993) 1–30, doi 10.1090/conm/146/01212 (Crossref, lead L109), was not compared.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Miller–Ravenel (typescript) | §2, pp. 6–7 | Mahowald's class $\beta_{4k-1}$ in stem $8k-1$ has order $2^{\nu(k)+4}$, the 2-part of $16k$; Mahowald (Bull. AMS 1970) resolved the ambiguous factor 2 in the image of J, details by Davis–Mahowald (1989) | table `adams_image_of_j_stems_91_124` (citation, role exposition) |
| Miller–Ravenel | §4.1, Figure 2 (pp. 11–12), p. 13 | $\pi_nJ$ at 2 for $n\le11$ ($\mathbb{Z}/8$, $\mathbb{Z}/16$, $\mathbb{Z}/2$, $(\mathbb{Z}/2)^2$, $\mathbb{Z}/2$, $\mathbb{Z}/8$ in $n=3,7,8,9,10,11$); the Adams conjecture gives $Q_0S^0=J\times C$, so $\pi_*J$ is a direct summand; Mahowald's classes are identified with $\pi_*J$ | same citation |
| Miller–Ravenel | §3, pp. 9–10 | Mahowald's theorem: every $h_1h_j$ survives to a class $\eta_j\in\pi^s_{2^j}$; the construction via Brown–Gitler spectra | note `eta_j_family` (citation, paste) |
| Miller–Ravenel | pp. 8, 19, 24–25 | Mahowald's Memoir conjecture on $[\iota_n,\beta_j]$; Mahowald invariant; BJM's theorem relating the Kervaire invariant to $j_*P$ | not entered (see notes.md) |

Checks made by the atlas: $2^{\nu(k)+4}$ equals the 2-part of $m(4k)$ in the table's cells: stems 95, 103, 111, 119
($k=12,13,14,15$) give $2^6,2^4,2^5,2^4$, as in the cells ($\mathbb{Z}/64$, $\mathbb{Z}/16$, $\mathbb{Z}/32$, $\mathbb{Z}/16$);
Figure 2 agrees with the integral stems 3–11.

## Log, 2026-12-05 (Claude, classical stable: Miller–Ravenel–Wilson, periodic phenomena in the Adams–Novikov spectral sequence)

Read in Konrad's local copy of the JSTOR scan of Ann. of Math. 106, No. 3 (Nov. 1977), 469–516 (JSTOR stable 1971064;
sha256 bb4df4364085…), on the page images of pp. 469–481 (introduction, §1, §2 "Statement of results", the start of §3)
and pp. 515–516 (bibliography). §§3–10 (the chromatic spectral sequence in detail and the proofs) not read; the reader's
extracted text was not used for any statement.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Miller–Ravenel–Wilson (Ann. of Math. 106, 1977) | Introduction (pp. 469–470) | $\beta_t$ lies in the $p$-component of the $(2(p^2-1)t-2(p-1)-2)$-stem ($p>3$), $\gamma_t$ in the $(2(p^3-1)t-2(p^2-1)-2(p-1)-3)$-stem ($p>5$); $p$ never divides $\beta_t$ | `mrw_beta_family_nonzero` |
| MRW | Introduction (pp. 470–471); §3 A, (3.1)–(3.2) (pp. 480–481) | the resolution $0\to BP_*\to M^0\to M^1\to\cdots$, $M^n$ $v_n$-local and $v_i$-torsion for $i<n$; the chromatic spectral sequence converging to $H^*(BP_*)$; im J first order, β second, γ third order periodicity | technique `chromatic_spectral_sequence` |
| MRW | Theorem 2.2 a) and Remark 2.3 (p. 476) | odd $p$: $H^1BP_*$ generated by $\alpha_{sp^n/n+1}$ of order $p^{n+1}$ (Novikov); isomorphic to the $p$-primary image of J | optional citation on `adams_image_of_j_stems_91_124` (table-citations.yaml) |
| MRW | (2.5), Theorem 2.6 (p. 477) | $H^2BP_*$ a direct sum of cyclic groups on $\beta_{sp^n/j,i+1}$ of order $p^{i+1}$ under conditions i)–iii); internal dimension $2(p^2-1)sp^n-2(p-1)j$ | stems in both families; E_2 only, not entered |
| MRW | Theorems 2.7, 2.8 (p. 477) | $\gamma_t\neq0$ in $H^3$ for odd $p$; $\alpha_1\beta_{sp^n/j}\neq0$ in $H^3$ iff the listed conditions | `mrw_alpha1_beta_products_nonzero` (2.8 b); 2.7 statement only |
| MRW | (2.11), Lemma 2.10, definitions of $\alpha_t,\beta_t,\gamma_t$ (p. 478) | $\alpha_t$ ($p\ge3$), $\beta_t$ ($p\ge5$), $\gamma_t$ ($p\ge7$) from Adams', Smith's and Toda's self-maps; they survive and cannot be hit | both families (sketch) |
| MRW | Theorem 2.12 a), b), b'), c) (p. 479) | $\alpha_t\neq0$ ($p\ge3$, Toda), $\beta_t\neq0$ ($p\ge5$, Smith), $p\nmid\beta_t$, $\gamma_t\neq0$ ($p\ge7$), all $t\ge1$, in $\pi_*(S^0)$ | `mrw_beta_family_nonzero` (b, b'; c in its statement) |
| MRW | Theorem 2.13 and the paragraph before it (p. 479) | $p\ge5$, $n\ge0$, $p\nmid s\ge1$: $\alpha_1\beta_{sp^n}\neq0$ in $\pi_*S^0$ if $s\not\equiv-1\ (p)$, or $s\equiv-1\ (p^{n+2})$, or $s=p-1$ | `mrw_alpha1_beta_products_nonzero`; optional cell citation at $k=93$ of `ravenel_five_primary_stems_91_126` |
| MRW | Theorems 2.14, 2.15 (pp. 479–480) | non-divisibility of the elements of Oka, Smith and Zahler; $\alpha_1\beta_{sp/j}$, $\alpha_1\beta_{sp^2/j}\neq0$ | not entered (stems above 200) |
| MRW | Bibliography [29], [33] (p. 516) | Smith, Amer. J. Math. 92 (1970) 793–856; Toda, Mem. Coll. Sci. Kyoto A 32 (1959) 297–332 | reference `Smith1970` (read on 2026-12-16, see the log of that day) |

Checks made by the atlas: stems $2(p^2-1)t-2p$ and $2(p^2-1)s-3$ (sum of $2p-3$ for $\alpha_1$ and the stem of $\beta_s$);
in the window: $\beta_1,\beta_2$ at $p=5$ in stems 38, 86, $\beta_1$ at $p=7$ in stem 82; $\alpha_1\beta_1$ at $p=5$ in 45,
$\alpha_1\beta_2$ at $p=5$ and $\alpha_1\beta_1$ at $p=7$ both in 93. A nonzero element of the $p$-component gives a
subgroup $\mathbb{Z}/p$. Against the atlas: $\mathbb{Z}/5$ in $\pi^s_{38}$, $\pi^s_{45}$ (Isaksen–Wang–Xu), $\pi^s_{86}$
(bounds), $\mathbb{Z}/7$ in $\pi^s_{82}$, 5-primary $\pi^s_{93}=\mathbb{Z}/5$ (Ravenel, $\alpha_1\beta_2$); the 7-primary
part of $\pi^s_{93}$ was not in the atlas. No conflict.

## Log, 2026-12-05 (Claude, motivic stable: Voevodsky's open problems, Conjectures 9, 10, 13, and their resolutions)

Voevodsky read in Konrad's scan (OCR copy, sha256 6cab8f8a3d6e… of the original scan per the reader's findings), always on
the page images; printed pages 3–34 of the volume (PDF page = printed page − 2): pp. 3–5, 11–12, 22–27. The other sources
were read on the page images of the literature campaign's local cache copies.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Voevodsky, Open problems I (Int. Press Lect. Ser. 3, 2002) | Introduction (pp. 4–5); §2 (p. 5) | main conjecture is Conjecture 10; the description of the slices of the sphere first suggested by Rezk; the convergence conjectures are guesses; $S$ a Noetherian scheme | all three problems |
| Voevodsky 2002 | §3.4, Conjecture 6 (p. 11), Conjecture 9 (p. 12) | Conjectures 1 and 6 give $s_q(\mathbb{1})=\Sigma^q_TH_{\pi_{2q}N(MU)}$; cohomology of $\pi_{2q}N(MU)$ is $\mathrm{Ext}_{MU_*MU}(MU_*,MU_*)_{2q}$ | `voevodsky_slices_of_the_sphere` |
| Voevodsky 2002 | Conjecture 10 and the paragraph after it (p. 12) | $s_0(\mathbb{1})=H\mathbb{Z}$; equivalent to divisibility plus T-rigidity; divisibility unknown even over a field of characteristic 0 | `voevodsky_zero_slice` |
| Voevodsky 2002 | Definition 7.1 (p. 22); Conjecture 13, Lemmas 7.3–7.4 (pp. 23–25) | convergence: $\bigcap_{i\ge0}f_{q+i}\pi_{p,n}(f_qE)=0$; every finite spectrum convergent; $\mathbb{1}_\mathbb{Q}$ is not; equivalent modulo the rest to convergence of the motivic Adams spectral sequence | `voevodsky_slice_convergence` |
| Voevodsky 2002 | §7, (7.6)–(7.7) and the display after (p. 27) | for $k$ algebraically closed of characteristic 0 the weight-0 slice spectral sequence becomes the Adams–Novikov one; prediction $\pi_{p,0}(\mathbb{1})=\pi^s_p(S^0)$ | `voevodsky_slices_of_the_sphere`; citation on `levine_weight_zero` |
| Levine, A comparison … (arXiv 1201.0283v4) | §8, Conjecture 8.1, Theorem 8.3, proof of 8.1, Theorem 8.6 (pp. 23–25, 28–29) | Voevodsky's Conjecture 9 restated and proved from Hopkins–Morel (via Hoyois), "without any claim to originality"; $E_2$ comparison for $k$ algebraically closed of characteristic 0 | `voevodsky_slices_of_the_sphere` |
| Levine, The Adams–Novikov spectral sequence and Voevodsky's slice tower (arXiv 1311.4179v3) | Introduction, Theorem 1 (pp. 1–2) | $k$ algebraically closed, characteristic 0: the slice (Atiyah–Hirzebruch) spectral sequence for $\pi_{*,0}$ and the Adams–Novikov spectral sequence agree after reindexing | `voevodsky_slices_of_the_sphere` |
| Levine, The homotopy coniveau tower (arXiv math/0510334v1) | Introduction (p. 5); Theorem 10.5.1 (p. 59) | over a perfect field, rev: $H\mathbb{Z}\to\sigma_0\mathbb{1}$ an isomorphism; Voevodsky proved the characteristic-0 case by another method | `voevodsky_zero_slice` |
| Bachmann–Elmanto–Morrow (arXiv 2508.09915v1) | Definition 1.5, Theorem 1.6 (p. 5); Remark 1.7 (p. 6) | qcqs $X$: $H\mathbb{Z}^{\mathbb{A}}_X:=s^0\mathrm{KGL}_X$; the unit induces $s^0(\mathbb{1}_X)\simeq H\mathbb{Z}^{\mathbb{A}}_X$; with this definition Conjectures 10, 17 established, 12 by the weight-zero equivalence, 1, 7 vacuous | `voevodsky_zero_slice` |
| Levine, Convergence of Voevodsky's slice tower (arXiv 1201.0279v2) | Conjecture 1 (p. 2); Remarks 1, item 2 (p. 3); Theorem 4, Remarks 2, Conjecture 5 (p. 4) | restates Conjecture 13 over a perfect field; false over $\mathbb{R}$ for $\mathbb{S}_k/\ell$ (Kriz); true over perfect fields of finite cohomological dimension after inverting the exponential characteristic | `voevodsky_slice_convergence` |

Not read: Voevodsky, On the zero slice of the sphere spectrum (2004), entered second hand from Levine 2008 p. 5. Levine
2008 Theorem 9.0.3 (slice tower = homotopy coniveau tower) read only as stated in the introduction. Spitzweck (slices
over Dedekind domains), Hopkins–Morel, Hoyois, Bachmann–Elmanto–Østvær (derived convergence) not read.

## Log, 2026-12-05 (Claude, motivic stable: Morel's finite generation conjecture over finite fields)

Morel, *On the motivic $\pi_0$ of the sphere spectrum*, read in two versions: Konrad's DjVu scan of the NATO volume
(`greenlees04 -  - axiomatic, enriched and motivic homotopy theory.djvu`, SHA-256 310bda412cb8e2be…, DjVu pages 116–117
= printed pp. 220–223) and the Newton Institute preprint of September 2002 (`morel-newton.pdf`, SHA-256
ec64c0558ab41a6e…, pp. 5–6), all on page images. Wilson–Østvær, arXiv 1601.06398v2 (cache), page images of pp. 3, 15–16.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Morel 2004 (printed) / preprint 2002 | Conjecture 1.1.4 (p. 222; preprint pp. 5–6) | for a finite field $k$ (or a regular scheme of finite type over $\mathrm{Spec}\,\mathbb{Z}$) and smooth $X$, the groups $[S^n,\Sigma^\infty(X_+)]$ are of finite type; same wording in both versions | problem `morel_finite_generation_conjecture` (statement, history 2002) |
| Morel 2004 | p. 221, paragraph before the conjecture (preprint p. 5) | the analogue of Serre's finiteness is the third fundamental point, much more difficult, perhaps the main conjecture of the area; it seems out of reach | problem (statement) |
| Wilson–Østvær 2017 (arXiv v2) | Proposition 5.14 (pp. 15–16) | $F$ of characteristic $p$, finite mod-$\ell$ cohomological dimension, finite $H^{s,w}(F;\mathbb{Z}/\ell)$, a vanishing line (e.g. $F$ finite): the $\ell$-primary part of $\pi_{s,w}(F)$ is finite for $s>w\ge0$, $\ell\neq p$ | problem (history 2017) |
| Wilson–Østvær 2017 | Theorem 1.3 and its proof, Remark 1.4 (p. 3) | assuming Morel's connectivity over $\mathbb{F}_q$: $\pi_{n,0}(\mathbb{F}_q)[p^{-1}]\cong(\pi^s_n\oplus\pi^s_{n+1})[p^{-1}]$, $0\le n\le18$; $\mathrm{GW}(\mathbb{F}_q)\cong\mathbb{Z}\oplus\mathbb{Z}/2$ (Scharlau) | problem (statement, history 2017) |

Checks made by the atlas: reading $[S^n,\Sigma^\infty(X_+)]$ for $X$ a point as $\pi_{n,0}$ (Morel writes $\mathbb{G}_m$
separately, as in Theorem 6.2.1); that the known results leave the $p$-primary parts and general finite generation open.

## Log, 2026-12-05 (Claude, C₂ stable: Araki–Iriye 1982, the original of `araki_iriye_low_stems`, lane D)

Read the journal version (Osaka J. Math. 19 (1982), 1–55; received April 28, 1980) on the page images of Konrad's scan
(local `araki-iriye82.pdf`, 56 pp.; the text layer is unusable). Pages 1–4, 18, 22–35, 38, 53–55 were read; pp. 31, 32, 34, 38 and 54 also at
300 dpi. Indexing (p. 1, p. 3): $\pi^S_{p,q}$ (Landweber's notation, Bredon's $\pi_{p+q,p}$) $=\operatorname{colim}[\Sigma^{k+p,l+q},\Sigma^{k,l}]$,
with forgetful map $\psi\colon\pi^S_{p,q}\to\pi^S_{p+q}$ and fixed point map $\phi\colon\pi^S_{p,q}\to\pi^S_q$. So $p$ counts sign and $q$ trivial
coordinates, and **$\pi^S_{p,q}=\pi^{C_2}_{s,w}$ with $s=p+q$, $w=p$** (Milnor–Witt degree $s-w=q$), as `/conventions/` says. Their
"$k$ stem" is $p+q=s$; each stem has one theorem listing $\pi^S_{p,k-p}$ for all $p$, by $p$ mod 4, 8 or 16.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Araki–Iriye (journal scan) | Introduction (p. 1); §1 (p. 3) | the indexing above; stems $p+q\le8$ in this paper, up to 13 announced | `araki_iriye_low_stems` (index translation) |
| Araki–Iriye | Proposition 4.8 (p. 18) | $\pi^S_{p,q}\cong\lambda^S_{p,q}\oplus\pi^S_q$ for $p<q$ or $q<-1$, split by $\chi^{q-p}\circ Sq$ | the $\pi^s_k$ summands; erratum `araki_iriye_1982_theorem_13_12_v` |
| Araki–Iriye | Proposition 7.0 (p. 22) | $\phi\colon\pi^S_{p,q}\cong\pi^S_q$ for $p+q<0$ | cells $s=-2,-1$ (14) |
| Araki–Iriye | Theorem 7.6 (p. 23) | stem 0: $\pi_{0,0}=A$; $\pi_{1,-1}=0$; $\pi_{2n,-2n}\cong\mathbb{Z}\oplus\pi_{-2n}$; $\pi_{2n+1,-2n-1}\cong\mathbb{Z}/2\oplus\pi_{-2n-1}$ ($n\ne0$) | cells $s=0$ |
| Araki–Iriye | Theorem 8.7 (p. 25) | stem 1, items i)–vi) | cells $s=1$ |
| Araki–Iriye | Theorem 9.6 (pp. 27–28) | stem 2, items i)–vi) | cells $s=2$ |
| Araki–Iriye | Theorem 10.11 (p. 31) | stem 3, items i)–ix) | cells $s=3$ |
| Araki–Iriye | Theorem 11.3 (p. 32) | stem 4, items i)–ix) | cells $s=4$ |
| Araki–Iriye | Theorem 12.4 (p. 34) | stem 5, items i)–x) | cells $s=5$ |
| Araki–Iriye | Theorem 13.12 (p. 38) | stem 6, items i)–xii); item v) prints the summand $\pi^S_{n+6}$, read as $\pi^S_{-8n+6}$ | cells $s=6$; erratum `araki_iriye_1982_theorem_13_12_v` |
| Araki–Iriye | Theorem 15.26 iv) (p. 54) | $\pi^S_{8,0}=\mathbb{Z}\oplus(\mathbb{Z}/2)^4$ (generators $\hat\eta y_7$; $\mathring\eta_8\sigma$, $\rho\mathring\eta_8\sigma$, $\mathring\varepsilon_8$, $\rho\mathring\varepsilon_8$) | not entered (cell $(8,8)$ of `araki_iriye_more_stems` agrees; coordinator's check of Bredon's "Z_16") |

Comparison: all 63 cells of `araki_iriye_low_stems` ($-2\le s\le6$, $-3\le s-w\le3$) agree with the original at the item
and $n$ named in each cell's citation; the summands marked $\pi^s_k$ are exactly the $\pi^S_q$ summands of the theorems.
Read but not entered: Theorem 7.6–13.12 at $q=4$ (the row $s-w=4$ of `araki_iriye_more_stems`, $s\le6$: all agree), Theorems
8.8, 9.7, 10.12, 11.4 (relations), Propositions 8.3–13.11 (the restricted groups $\lambda$).

## Log, 2026-12-05 (Claude, C₂ stable: Bredon 1967, the original announcement of the fixed point map results, lane D)

Read Bredon, *Equivariant stable stems*, Bull. AMS 73 (1967), 269–273 (communicated November 14, 1966; an announcement,
"The proofs of these results will be published elsewhere", p. 272) on the page images of Konrad's scan (5 pp., all read;
p. 271 also at 400 dpi). Indexing (p. 269): $S^n(r)$ has fixed set of codimension $r$; $\pi_{n,k}=\lim_t\pi_n(t+k;t)$ with
$\psi\colon\pi_{n,k}\to\pi_n$ and $\phi\colon\pi_{n,k}\to\pi_{n-k}$, so **$\pi_{n,k}=\pi^{C_2}_{s,w}$ with $s=n$, $w=k$**
(Landweber p. 126: Araki–Iriye's/Landweber's $\pi^S_{p,q}$ is Bredon's $\pi_{p+q,p}$). Also read for this package:
Araki–Iriye 1982 pp. 14–18 and 45 (Propositions 4.2, 4.8, 5.2; Theorem 14.18), and Landweber 1969 (JSTOR scan)
pp. 125–126, 136–137.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Bredon 1967 (journal scan) | p. 269 | the indexing above | all items (index translation) |
| Bredon 1967 | Proposition (p. 271) | $\phi$ onto if $n\ge2k$; onto and split if $k\le0$; iso if $n<0$ (announced) | `fixed_points_negative`, `fixed_points_split` |
| Bredon 1967 | p. 271, after the Proposition | $\phi$ maps $\pi_{n,n}$ isomorphically onto $2^n\pi_0$ ($1\le n\le4$), onto $16\pi_0$ ($n=5$); kernels $Z_2$, $Z_2\oplus Z_2$ for $n=6,7$ with image $16\pi_0$; for $n=8$ kernel printed $Z_{16}$, cokernel of the image in $16\pi_0$ is $Z_2$ | cells $(1,1)$–$(7,7)$ of `araki_iriye_low_stems`, `araki_iriye_more_stems`; cell note at $(8,8)$; note `bredon_landweber_coweight_zero`; problem `bredon_fixed_point_image_conjecture` |
| Bredon 1967 | Note added in proof (p. 272) | conjecture: image $a_n\pi_0$ with $a_8=a_9=2^5$, $a_{10}=2^6$, $a_{11}=2^7$, $a_{12}=a_{13}=a_{14}=2^8$ | problem `bredon_fixed_point_image_conjecture`; note `bredon_landweber_coweight_zero` |
| Araki–Iriye 1982 | Proposition 4.2 (p. 15) | $Sq\colon\pi^S_n\to\pi^S_{n,n}$ with $\phi\circ Sq=\mathrm{id}$, $\psi\circ Sq(x)=x^2$; $Sq$ additive only up to a correction term | `fixed_points_split` (onto at $s=2w$) |
| Araki–Iriye 1982 | Proposition 4.8 (p. 18) | $\pi^S_{p,q}\cong\lambda^S_{p,q}\oplus\pi^S_q$ for $p<q$ or $q<-1$ | `fixed_points_split` ($s>2w$) |
| Araki–Iriye 1982 | Proposition 5.2 (p. 18) | $\theta\colon\pi^S_n\to\pi^S_{0,n}$ a ring homomorphism with $\psi\theta=\phi\theta=\mathrm{id}$ | `fixed_points_split` ($w=0$) |
| Araki–Iriye 1982 | Proposition 7.0 (p. 22) | $\phi$ an isomorphism for $p+q<0$ | `fixed_points_negative` |
| Araki–Iriye 1982 | Theorem 14.18 iv) (p. 45); Theorem 15.26 iv) (p. 54) | $\pi^S_{7,0}=\mathbb{Z}\oplus(\mathbb{Z}/2)^2$; $\pi^S_{8,0}=\mathbb{Z}\oplus(\mathbb{Z}/2)^4$ | cells $(7,7)$, $(8,8)$ of `araki_iriye_more_stems` |
| Landweber 1969 (JSTOR scan) | Introduction (p. 125); Theorem 2.2 and the definitions of $a_n$, $b_n$ (pp. 125–126); references (p. 137) | the image of $\phi$ on $\pi_{n,n}$ is $b_n\pi_0$, "verifying a conjecture of Bredon"; [7] is Bredon 1967 | problem `bredon_fixed_point_image_conjecture` |

Comparison: the cells $(n,n)$, $1\le n\le7$, agree with Bredon (his extensions split because the image in $\pi_0$ is free:
the atlas's step). At $(8,8)$ Bredon's kernel $Z_{16}$ is cyclic as printed, while Araki–Iriye's $\pi_{8,0}$ has torsion
$(\mathbb{Z}/2)^4$, which is the kernel of $\phi$ since $\phi$ is nonzero into the torsion-free $\pi_0$ (Bredon's own image is
nonzero): the atlas keeps Araki–Iriye's group and records the difference in a cell note (atlas's reading). Bredon's $a_n$
($n\le14$) equals Landweber's $b_n$ (the atlas's count of $\theta(n)$).
Read but not entered: the suspension ranges (p. 269), the periodicity theorem for $\pi_n(r,q;t)$ and $\pi^*_{n,k}$ (p. 270),
the isomorphism (8) with Stiefel manifold groups (p. 271), $\phi$ on $\pi_{n,n-j}$ for $j=1,2,3$ (pp. 271–272), the odd-primary
statements mod the class of finite 2-groups (p. 272), the equivariant maps $(S^n,A)\to(O,T_k)$ (p. 272).

| Gheorghe–Isaksen, The structure of motivic homotopy groups (arXiv 1505.01476v1, the only version; page images of pp. 1–7) | Abstract, §1 (pp. 1–2) | $\pi_{s,w}$ are the stable groups of the 2-completed motivic sphere over $\mathbb{C}$, $s$ the stem, $w$ the weight; $\tau\in\pi_{0,-1}$, $\eta\in\pi_{1,1}$; realization goes to the classical $\pi_s$: the atlas's indexing, so the rules' regions are copied without translation | all `gheorghe_isaksen_*` |
| Gheorghe–Isaksen v1 | Theorem 4.5 and its proof (p. 6); §1, The τ-local region (p. 2); Example 4.6 (p. 6) | $\tau\colon\pi_{s,w}\to\pi_{s,w-1}$ iso if $w\leq\frac12s+1$, $s>0$, or $w\leq0$, $s=0$; there $\pi_{s,w}\cong$ the classical (2-completed) $\pi_s$, realization inducing $\tau$-localization (Isaksen, Stable stems, Prop. 3.0.2, not read); sharp by $P^kh_1^4$ on $w=\frac12s+2$. That the isomorphism is realization itself is the atlas's reading (the region is closed under $w\mapsto w-1$) | `gheorghe_isaksen_tau_local_betti` |
| Gheorghe–Isaksen v1 | Theorem 4.8 and its proof (p. 6); §1, The η-local region (pp. 2–3); Proposition 2.4(3) (p. 4); Remark 4.10, Example 4.11 (pp. 6–7) | $\eta\colon\pi_{s,w}\to\pi_{s+1,w+1}$ iso if $w>\frac35s+1$ (slope $\frac35$ on the page image; the text layer reads "53"); $\pi_{*,*}S^{0,0}[\eta^{-1}]\cong\mathbb{F}_2[\eta^{\pm1},\sigma,\mu_9]/\sigma^2$ quoting Andrews–Miller (not read); sharp by $h_2^3g^k$ on $w=\frac35s+\frac35$. The step to the atlas's $\eta$-periodization map (region closed under $\eta$; $(\mathbb{1}^\wedge_2)[\eta^{-1}]$ is the 2-completion of $\mathbb{1}[\eta^{-1}]$) is the atlas's | `gheorghe_isaksen_eta_local` |
| Gheorghe–Isaksen v1 | Theorem 4.2 and its proof, Remark 4.3 (p. 5) | $\pi_{s,w}=0$ if $w>s$ or $s<0$ (2-completed, over $\mathbb{C}$); the case $s<0$ by "a similar argument" to the May $E_1$-page argument; sharp by $\tau^k$ on $s=0$ and $\eta^k$ on $w=s$ | `gheorghe_isaksen_negative_stems` |
| Gheorghe–Isaksen v1 | §1, The τ-local region (p. 2); §2, first paragraph (p. 3) | weight zero is Levine's Theorem 6.7, "even before 2-completion", quoted, not reproved (so not cited on `levine_betti_weight_zero`); "Our results extend to any other algebraically closed field of characteristic zero", without proof: the rules are entered over $\mathbb{C}$ only | — |

| Gheorghe–Isaksen–Krause–Ricka, C-motivic modular forms (arXiv 1810.11050v1, the only version; page images of pp. 22–23) | §6, first paragraphs, Lemma 6.1 and its proof (p. 22) | in cellular 2-complete $\mathbb{C}$-motivic spectra, $B(S^{p,q})=S^p$, $\tau\colon S^{0,-1}\to S^{0,0}$ realizes to the identity; for $p\leq q$ Betti realization gives $\mathrm{Map}(S^{0,p},S^{0,q})\simeq\mathrm{Map}(S^0,S^0)$; the proof attributes this to Gheorghe–Isaksen ("Betti realization induces an isomorphism" $\pi_{s,w}\to\pi_s$ for $w\leq0$). That $\pi_k\mathrm{Map}(S^{0,p},S^{0,q})=\pi_{k,p-q}$, so the lemma is the case $w\leq0$ of `gheorghe_isaksen_tau_local_betti`, is the atlas's reading | `gheorghe_isaksen_tau_local_betti` (confirmation) |

## Log, 2026-12-05 (Claude, motivic stable: Déglise–Fasel–Khan–Jin, the rational motivic homotopy category, lane C)

Read as arXiv 2005.10147v3 (29 Jan 2021; the campaign's fetch `pdf/2005.10147v3.pdf`) on the page images of pp. 5, 8,
9, 12 and 24. Not read: §§3–5 apart from what pp. 8–9 summarize, §§7–8, the appendices. Journal data (J. Éc. polytech.
Math. 8 (2021), 533–583, doi 10.5802/jep.153) from the arXiv record; the published version was not read. Indices: the
Tate sphere is $\mathbb{1}(1)=\mathrm{Th}(\mathbb{A}^1)[-2]$ (p. 5, footnote 4) and $\mathrm{Th}(\mathbb{A}^1)=\mathbb{P}^1=S^{2,1}$, so
$\mathbb{1}(i)[n]=S^{n,i}$ and $\mathrm{Hom}(\mathbb{1},\mathbb{1}(i)[n])=\pi_{-n,-i}(\mathbb{1})$: $s=-n$, $w=-i$, Milnor–Witt stem
$m=i-n$; the K-theory degree $2i-n$ is $m-w$, the Witt degree $n-i$ is $-m$. (The reader's findings had $s=i-n$; that
was wrong, as the lead said.)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| DFKJ (arXiv 2005.10147v3) | Corollary 6.2 (p. 24) | for any scheme $S$, $\mathbb{1}_S\otimes\mathbb{Q}\simeq\mathbf{H}_{\mathrm{MW}}\mathbb{Q}_S$; for $S$ regular, $\mathrm{Hom}_{\mathrm{SH}(S)_\mathbb{Q}}(\mathbb{1}_S,\mathbb{1}_S(i)[n])\cong K^{(i)}_{2i-n}(S)\oplus H^{n-i}_{\mathrm{Zar}}(S_\mathbb{Q},\underline{W})\otimes\mathbb{Q}$ for all $(n,i)$ | families `dfjk_rational_stems_spec_z`, `dfjk_rational_stems_fields`; note `motivic_serre_finiteness` (citation) |
| DFKJ v3 | Introduction, (V) Comparison (pp. 8–9) | the same formula written $[\mathbb{1}_S,\mathbb{1}_S(i)[n]]\otimes_\mathbb{Z}\mathbb{Q}$; generalizes ALP Remark 4.5; over a field recovers Morel's stems; plus part = Beilinson motivic cohomology; $\underline{W}_S$ is the Zariski sheaf of $X\mapsto W(X_\mathbb{Q})$ | both families, note |
| DFKJ v3 | p. 5, footnote 4 | $\mathbb{1}_X(1):=\mathrm{Th}(\mathbb{A}^1_X)[-2]$ | reference note, both families |
| DFKJ v3 | §2.1 and Key Lemma 2.2 (p. 12) | $X_\mathbb{Q}=X\times_{\mathrm{Spec}\,\mathbb{Z}}\mathrm{Spec}\,\mathbb{Q}$; a continuous motivic category vanishing on fields of positive characteristic only sees $X_\mathbb{Q}$ | `dfjk_rational_stems_spec_z` ($S_\mathbb{Q}=\mathrm{Spec}\,\mathbb{Q}$) |
| DFKJ v3 | remark after Corollary 6.2 (p. 24) | the formula was conjectured by Morel (discussion after Theorem 5.2.2 of [Mor04]) | problem `morel_rational_witt_cohomology_conjecture` |
| Morel 2004 (printed, Konrad's DjVu scan of the NATO volume, DjVu page 130) | Theorem 5.2.2 and the paragraph after it (pp. 248–249) | quotes $[S^i,\mathbb{G}_m^{\wedge j}]\otimes\mathbb{Q}\cong H^{j-i}(S;\mathbb{Q}(j))$ when $-1$ is a sum of squares, else a further summand $A_{i,j}(S)$; names $H^n_W(S;\mathbb{Q}):=A_{-n,j}(S)$ the rational Witt cohomology and conjectures it is $H^n_{\mathrm{Nis}}(S;\underline{W}\otimes\mathbb{Q})$ | problem |
| Morel, Newton Institute preprint (Sept 2002), text layer only | pp. 33–34 | the same wording | problem |
| ALP (arXiv 1504.04860v1) | Theorem 5 (p. 9) | as logged for the note `motivic_serre_finiteness`; not re-read | problem (field case) |

The atlas's steps: the index translation above; Zariski cohomology vanishes in negative degree, so for $m\geq1$ the Witt
summand is $0$ (over $\mathbb{Z}$, $S_\mathbb{Q}=\operatorname{Spec}\mathbb{Q}$; over a field, the field or the empty scheme);
$\mathrm{Hom}$ in $\mathrm{SH}(S)_\mathbb{Q}$ is $\pi_{s,w}\otimes\mathbb{Q}$, as the introduction writes it. Misprint noticed: the
introduction (p. 9) prints the Adams weight as $K^{(n)}_{2i-n}$; Corollary 6.2 has $K^{(i)}_{2i-n}$, which is what Beilinson
motivic cohomology $H^{n}(-,\mathbb{Q}(i))$ gives. Not entered as an erratum (a superscript in an introduction summary).

For the problem: Morel conjectures Nisnevich cohomology of $S$ with $\underline{W}\otimes\mathbb{Q}$; DFKJ prove Zariski cohomology
of $S_\mathbb{Q}$ with their $\underline{W}$ and call it Morel's formula. The atlas records the status `proved` on the
authors' word and says in the verification note that it has not compared the two forms.

## Log, 2026-12-05 (Claude, motivic unstable: Asok–Doran–Fasel, smooth models of motivic spheres, lane D)

Read as arXiv 1408.0413v3 (27 Nov 2015; the campaign's fetch `pdf/1408.0413v3.pdf`) on the page images of pp. 2–3 and
9–10. Not read: §2.1–2.2 before Theorem 2.2.5 (the proof's ingredients), §§3–4 (contractible subvarieties, clutching).
Journal data from the bibliography of Asok–Fasel–Hopkins 2025 (arXiv 2008.03363v3, p. 19, page image): IMRN 2017, no. 6,
1890–1925; arXiv records no journal reference and lists the title without "and the clutching construction"; the
published version was not read. Indices: their $S^i_s\wedge\mathbb{G}_m^{\wedge j}$ is the atlas's $S^{i+j,j}$ (SPEC §1.1).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| ADF (arXiv 1408.0413v3) | Question 1 (p. 2) | which spheres $S^i_s\wedge\mathbb{G}_m^{\wedge j}$ have the $\mathbb{A}^1$-homotopy type of a smooth scheme? | problem `smooth_models_of_motivic_spheres` |
| ADF v3 | definition of $Q_{2m-1}$, $Q_{2m}$; Theorem 2 (p. 2) | split quadrics, smooth over $\operatorname{Spec}k$; for a commutative unital ring $k$, $Q_{2m-1}\sim S^{m-1}_s\wedge\mathbb{G}_m^{\wedge m}$, $Q_{2m}\sim S^m_s\wedge\mathbb{G}_m^{\wedge m}$; the odd case "well-known" (Morel–Voevodsky, Example 2.20) | reference note; problem; map rule `afh_hopf_quadrics_complex` (citation) |
| ADF v3 | Theorem 2.2.5 (p. 9) | for any base ring, $Q_{2n}\to(\mathbb{P}^1)^{\wedge n}$ is an isomorphism in $\mathcal{H}_\bullet(k)$ | same |
| ADF v3 | Proposition 4 (p. 3) = Proposition 2.3.1 (p. 9) | for integers $i>j$, $S^i_s\wedge\mathbb{G}_m^{\wedge j}$ has not the homotopy type of a smooth scheme (intro: "smooth (affine)"); proof via a nonzero class in $H^{i+j,j}$, zero on smooth schemes for $i>j$ | problem |
| ADF v3 | Conjecture 2.3.3 (p. 10) | for $i,j\in\mathbb{N}$, $i<j-1$: no smooth model | problem |
| AFH 2022 (arXiv 1909.05185v3) | p. 46 (§5.1) | $Q_{2n}$ (written with $z(1-z)$) is $\mathbb{A}^1$-equivalent to $(\mathbb{P}^1)^{\wedge n}$ by [ADF17, Theorem 2], over $\operatorname{Spec}\mathbb{Z}$ | reference note `AsokFaselHopkins2022Localization` |
| AFH 2025 (arXiv 2008.03363v3) | References (p. 19) | [ADF17] IMRN 6:1890–1925, 2017; [AFH22] Compos. Math. 158(3):654–720, 2022 | reference data of both |
| AFH 2025 v3 | Introduction (p. 4), text layer only | $Q_{2n-1}$, $Q_{2n}$ have the homotopy types of motivic spheres [ADF17, Theorem 2] | map rule citation note |

The atlas's steps: $i>j$ is $p>2q$, $i<j-1$ is $p<2q-1$, so the open range ($i\ge0$) is $q\le p\le2q-2$; the cells named in
`about` (the zeroth Milnor–Witt stem $\pi_{p,q}(S^{p,q})$ of $S^{2,2}$, $S^{3,2}$, $S^{4,2}$, $S^{5,2}$). Later literature on
Conjecture 2.3.3 was not searched; `partly` is the state the source gives.

## Log, 2026-12-06 (Claude, classical: Barratt–Mahowald–Tangora 1970 and Thomeier 1966, first read)

Both were "sources not yet seen" (cited at second hand through Yang–Wu and Barratt–Jones–Mahowald). Konrad supplied scans
on 2026-12-06 (SHA-256 `95ca7855fb55e912…` and `bc9c5e91ef2ca31c…`); the
text layers are poor, so the statements were read on rendered page images (100–110 dpi).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Barratt–Mahowald–Tangora, Topology 9 (1970), printed | §4, opening paragraph (p. 315) | generators for the stable stems 30–45; every group listed is Z₂ unless stated otherwise | table attribution in the 2-primary stable table |
| same | §4, stem (33) (p. 315) | five generators (ηη₄, νθ₄, η[[q]], η²J₃₁, μ₄), none with a stated order: $(\mathbb{Z}/2)^5$ | `classical_stable_pi_33_two_primary`, `yang_wu_stem_33_near_stable` |
| same | §4, stem (41) (p. 316) | five generators of order 2 (η{f₁}, η⟨θ₄,2ι,μ⟩, ηκ̄², η²J₃₉, μ₅): $(\mathbb{Z}/2)^5$ | cell k = 41 of the 2-primary stable table |
| same | note added in proof (p. 316) | the extension in π₃₈ is non-trivial; an element of order 16 in π₄₅ | not used (agrees with the table) |
| Thomeier, Math. Ann. 164 (1966), printed | Satz 1.2 (p. 227) | for k ≥ 1, the last unstable groups of the (8k+1)-stem: $G\oplus\mathbb{Z}$ at n = 8k+2, $G\oplus\mathbb{Z}/2$ at 8k+1 and 8k−1, $G\oplus(\mathbb{Z}/2)^2$ at 8k, $G$ at 8k−2, 8k−3, 8k−4 (with $G^q_r=\pi_{2r+q+2}(S^{r+q+2})$, p. 226) | `yang_wu_stem_33_near_stable` (its sketch agrees) |

The differentials of BMT §3 were not checked, and §4 was compared with the atlas only in stems 33 and 41. Both references
lose `not_seen`; their citations are first hand.

## Log, 2026-12-06 (Claude, motivic stable: Hoyois, the motivic sphere without A¹-invariance)

Read as arXiv 2410.16757v1 (22 Oct 2024; the campaign's text cache, typeset PDF), pp. 1–2 and 10. Konrad, 2026-12-06: the
open question goes in as a problem, and what follows for cells goes in "as if there was a non-A¹-local atlas" (a note of
kind `beyond`).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hoyois (arXiv 2410.16757v1) | Introduction (p. 1) | in $\mathrm{MS}_S$ the Tate circle is $\Sigma^{-1}\mathbb{P}^1$, a summand of $\mathbb{G}_m$, which is not ⊗-invertible; η, ε, [a], ⟨a⟩ defined there, ⟨a⟩ = η[a] + 1, ε = −⟨−1⟩ | note `hoyois_sphere_without_a1` |
| same | Theorem 1.1 (p. 1) | the Milnor–Witt relations (Steinberg, [ab], η[a] = [a]η, ηh = 0) hold in $\pi_0\mathrm{Map}(\mathbb{1},(\Sigma^{-1}\mathbb{P}^1)^{\otimes *})$ over any derived scheme | note |
| same | Theorem 1.2 (p. 2) = Corollary 5.3 (p. 10) | the Grothendieck–Witt relations hold in $\pi_0\mathrm{Map}(\mathbb{1},\mathbb{1})$ | note |
| same | Theorem 1.3 (p. 2) and the paragraph before it | $\mathbb{1}^+_\mathbb{Q}=H\mathbb{Q}$ in $\mathrm{MS}_S$ for every derived scheme; Morel showed it for $L_{\mathbb{A}^1}$ over regular noetherian schemes | note |
| same | Proposition 5.6, Remark 5.7 (p. 10) | ⟨−1⟩ = 1 in $\mathrm{MS}_S[1/2]$ if −1 is a unit sum of squares in each henselian local ring of $S$; the property fails in $\mathbb{Z}/4$; "We do not know whether ⟨−1⟩ = 1" there | problem `hoyois_minus_one_over_z4` |
| same | Remark 5.8(i) (p. 10) | a ring map $K^{MW}_*(S)\to\pi_0\mathrm{Map}(\mathbb{1}_S,(\Sigma^{-1}\mathbb{P}^1)^{\otimes *})$; for $S$ a field or a regular local ring over an infinite field of characteristic ≠ 2, $\mathbb{A}^1$-localization provides a retraction (Morel; Gille–Scully–Zhong) | note ("direct summand" is the atlas's reading of the retraction) |

The note names the zero line $s=w$ of the motivic stable display window, where the atlas holds $K^{MW}_{-w}$ over a perfect
field. Sections 2–4 and 6–7 (the proofs) were read by the literature campaign, not here. Later work on the question of
Remark 5.7 was not searched.

## Log, 2026-12-06 (Claude, C₂ stable: Iriye 1982, Part II, the stems 9–13)

Read the journal version (Osaka J. Math. 19 (1982), 733–743; received October 31, 1980) on the page images of Konrad's scan
(local `ojm19_04_03.pdf`, SHA-256 8886bccc…1b44, 13 pp.: a repository cover sheet, then the printed pp. 733–743; the last
PDF page is empty; the text layer is unusable). All printed pages were read at 150 dpi; pp. 736, 741–743 also at 300 dpi.
Indexing as in Part I: $\pi^S_{p,q}=\pi^{C_2}_{s,w}$ with $s=p+q$, $w=p$, so Table 1's column $q$ is $s-w$ and its row is
$s$. Every table cell below was transcribed by hand and compared by a script with the atlas's values (scratch only).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Iriye (journal scan) | Introduction (p. 733) | stems 9, 10, 11 computed here; tables of $\pi^S_{p,q}$ ($0\le p+q\le13$, $-1\le q\le p$) and $\lambda^S_{p,q}$ at the end; the stems 12 and 13 are like 4 and 5 since $\pi^s_{12}=0$, $\pi^s_{13}=\mathbb{Z}/3$, "easily obtained by the forgetful exact sequence"; no further proof | `iriye_stems_12_13` (status `announced`), reference `Iriye1982` |
| Iriye | Proposition 1.8 i) (p. 736) | $\pi^S_{9,0}=\mathbb{Z}\cdot y_9\oplus\mathbb{Z}/2\oplus\mathbb{Z}/2$ | cell $(9,9)$ of `araki_iriye_more_stems` (agrees) |
| Iriye | Theorem 1.9 i)–xx) (pp. 736–737) | stem 9: $\pi_{5,4},\dots,\pi_{10,-1}$ and the periodic families; x) prints $\pi^S_{32n-6,-32+15}$ | cells $s=9$ of `araki_iriye_more_stems`, `araki_iriye_wide_stems` (agree); erratum `iriye_1982_theorem_1_9_x` |
| Iriye | Theorem 2.2 i)–xx) (pp. 737–738) | stem 10: $\pi_{6,4},\dots,\pi_{11,-1}$ and the periodic families | cells $s=10$ (agree) |
| Iriye | Theorem 3.16 i)–xxiv) (pp. 741–742) | stem 11: $\pi_{6,5},\dots,\pi_{12,-1}$ and the periodic families (xxiii) prints $\pi^S_{8n+6-8n+5}$, a missing comma) | cells $s=11$ (agree) |
| Iriye | Table 1 (p. 742) | $\pi^S_{p,q}$, rows $p+q=0..13$, columns $q=-1..6$; $\infty=\mathbb{Z}$, $n=\mathbb{Z}/n$, $n^k=(\mathbb{Z}/n)^k$, $+$ the direct sum | rows 0–11: 54 cells, all agree with `araki_iriye_low_stems`, `_more_stems`, `_wide_stems`; rows 12–13: the 16 cells of `iriye_stems_12_13` |
| Iriye | Table 2 (p. 743) | $\lambda^S_{p,q}$ by $p+q$ and the residue of $q$ (mod 8, refined mod 16 to 128 in the columns 6 and 7) | with Part I's Proposition 4.8: 78 cells with $w<s-w$ or $s-w<-1$, stems 0–11, all agree; cells $(12,14)$, $(12,5)$, $(13,6)$ of `iriye_stems_12_13`; errata `dugger_isaksen_table_1_12_6`, `dugger_isaksen_table_1_13_6` |
| Araki–Iriye (journal scan) | Proposition 4.8 (p. 18; read 2026-12-05) | $\pi^S_{p,q}\cong\lambda^S_{p,q}\oplus\pi^S_q$ for $p<q$ or $q<-1$ | the three cells from Table 2 |

Rows 12 and 13 against Guillou–Isaksen (`gi_c2_stable_stems`, 2-completed): at all 18 cells where both are known the
2-primary part of Iriye's group is Guillou–Isaksen's (the validator compares them; no W068). The two errata about Dugger–
Isaksen's columns 12 and 13 are now resolved by the original: at $(12,6)$ Iriye prints $2^2$, which is
$\lambda\oplus\pi_6$ with $\lambda=\mathbb{Z}/2$ from Table 2 (at $p=q$ Table 1 includes $\pi_q$, as at $(2,1)$, $(4,2)$,
$(6,3)$), while Dugger–Isaksen print $2^2\cdot\pi_6$; at $(13,6)$ Table 2 gives $\lambda=16+3=\mathbb{Z}/48$, Dugger–Isaksen's
$48$, to which Proposition 4.8 adds $\pi_7$. Both readings are the atlas's.

Iriye added as `original` to `araki_iriye_more_stems` and `araki_iriye_wide_stems` (stems 9–11 are first computed in this
paper) and as `confirmation` to `araki_iriye_low_stems`; their notes that stems 12–13 are not entered now point to
`iriye_stems_12_13`. Status `announced` for the new table: one sentence of proof, and Dugger–Isaksen (§1.2) call these
calculations announced without proof. Not read or not used: the proofs and generators of §§1–3 (Propositions 1.2–1.7,
1.10, 2.1, 2.3, 3.7, 3.8, 3.15, 3.17 were looked at, not checked); the families' members outside the display window;
Dugger–Isaksen's columns 12 and 13 cell by cell (no copy at hand in this session).

## Log, 2026-12-06 (Claude, classical: Serre's rational groups as families)

Nothing re-read: the families `serre_rational_unstable_q`, `serre_rational_unstable_zero`, `serre_rational_stable_q` and
`serre_rational_stable_zero` (rationalized, both classical atlases) cite Serre 1951, Ch. V, Propositions 3 and 5 and Lemma
7 with Corollary 2, as read on the page images for the note `serre_finiteness` (log of 2026-12-04, "classical unstable:
Serre's thesis, 1951"). The atlas's steps: a finite group tensored with $\mathbb{Q}$ is $0$ and $\mathbb{Z}\oplus$finite
gives $\mathbb{Q}$; $\pi_i(S^n)=0$ for $i<n$; in the stable range Proposition 5 gives the finiteness of $\pi^s_k$, $k>0$.
The validator compares every integral value of the two classical atlases with these families after rationalizing (W068):
no disagreement.

## Log, 2026-12-06 (Claude, classical: Miyauchi–Mukai 2017, Yang–Wu 2025, Mahowald–Tangora 1967, first read)

All three were "sources not yet seen". Konrad supplied copies on 2026-12-06 (SHA-256
`46ebb68741842bbb…`, `3bec32b9370d1335…`, `b8cbf417a0b644fd…`); the statements were read on rendered page
images.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Miyauchi–Mukai, Bol. Soc. Mat. Mex. 23 (2017), printed | Theorem 1.1 (pp. 320–321) | the 2-primary components of $\pi_{n+32}(S^n)$ for every $n$, stable $(\mathbb{Z}/2)^4$ for $n\geq34$; agrees with all 33 cells | `miyauchi_mukai_stem_32`, `stable_stems_20_32_two_primary` (stem 32) |
| same | p. 320 | for $n\leq8$ the groups are Oda's (1979) | `miyauchi_mukai_stem_32` (citation note) |
| same | §5 (p. 361) | $\pi_{42}(S^9)\cong(\mathbb{Z}/2)^6$ | `stem_33_low_spheres`, cell $n=9$ |
| Yang–Wu, Homology Homotopy Appl. 27(2) (2025), authors' version (8 pp., revised 27 Aug 2024) | Theorem 1.1 (p. 2) | $2\kappa'_6=\nu_6\sigma_9\nu_{16}\bar\kappa_{19}$ in $\pi_{39}(S^6)$, localized at 2 | `stem_33_low_spheres` |
| same | Corollary 1.2 (p. 2) | $\pi_{39}(S^6)$, $\pi_{40}(S^7)$, $\pi_{41}(S^8)$ at 2: $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$, $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$; agrees | `stem_33_low_spheres`, cells $n=6,7,8$ |
| Mahowald–Tangora, Topology 6 (1967), printed | Theorem 1.1.1, Table 1.1.2 (p. 349) | the 2-primary stable stems 29–45; agrees with the atlas in 29–32, 35, 36, 39, 42–44 (45 up to an open extension); differs in 33, 34, 37, 38, 40, 41 | erratum `mahowald_tangora_1967_table_1_1_2` |
| same | Theorem 2.2.2 (p. 356); §4.3, after Corollary 4.3.2 (p. 360) | $h_0^2k=\delta_3(r)$; with 1.1.5 this "settles" $\pi_{30}=\mathbb{Z}_2$; $h_4^2$ a permanent cycle (8.1.1) | the $\pi_{30}$ entry of the classical stable atlas |

The 32-stem cells and the cell $n=9$ of the 33-stem now cite their original first hand; the Yang–Wu 2025 copy is the
authors' version, not the typeset issue. For the erratum, Barratt–Mahowald–Tangora §4 (pp. 315–316, read earlier the same
day) gives the current groups in stems 33, 34, 41; who first corrected 37 and 38 was not traced. The orders in stems 38,
40, 41 are the atlas's reading of the table's `?` notation (explained under it). Mahowald–Tangora's §§3–8 (the
differentials) were not checked.

## Log, 2026-12-06 (Claude, C₂ stable: Bredon 1968, *Equivariant homotopy*, verifier of the literature campaign)

Read Bredon, *Equivariant homotopy*, Proceedings of the Conference on Transformation Groups (New Orleans 1967), Springer
1968, pp. 281–292, in the proceedings volume from Konrad's library (`978-3-642-46141-5.pdf`, sha256 a04e1a8e75f0; PDF
pp. 294–305), on page images of pp. 281–291. Proofs are left out (p. 281), so its results count as announced. Indexing:
$S^n(r)$ negates $r$ coordinates (p. 281), the atlas's $S^{n,r}$; $\pi_{n,k}=\lim_t\pi_n(t+k;t)$ (p. 290, (7)) is
$\pi^{C_2}_{s,w}$ with $s=n$, $w=k$; a map $S^{r+k+j}(r)\to S^{t+k}(t)$ has $s=d=r+j-t$ and $s-w=j$. Also read: Dugger–Isaksen,
arXiv 1603.09305v1, p. 2 (§1.2), downloaded from arXiv.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Bredon 1968 (proceedings) | Theorem A and the paragraph after it (p. 283) | $\deg f^G$ divisible by $2^{\Phi(d-1)+1}$, best possible for $d\not\equiv0\ (4)$; by $2^{\Phi(d-1)+2}$ for $d=4,8,12$; conjectured for $d\equiv0\ (4)$, Landweber's proof added in proof | note `bredon_landweber_coweight_zero`, problem `bredon_fixed_point_image_conjecture` |
| Bredon 1968 | Theorem B (p. 283) | $\{f^G\}=0$ for $j=1$, $d\geq4$ and for $j=2$, $d\geq7$; in $2\pi_3$, $4\pi_3$, $8\pi_3$ for $j=3$, $d=8,9,\geq10$; best possible stably | note `bredon_fixed_and_underlying_images` |
| Bredon 1968 | p. 284, before Theorem C | $g\wedge g$ makes every class of $\pi_j$ a fixed point map when $d\leq2j$ (not additive) | the same note; `fixed_points_split`; erratum `dugger_isaksen_2017_split_citation` |
| Bredon 1968 | Theorem C, Corollary (pp. 284–285) | the forgetful image vanishes, or lies in $2\pi_3$ or $12\pi_3$, according to $j\in\{1,2,3,6\}$ and $k$ mod 4 or 8; exceptions $(j,k)=(1,1),(2,2),(3,2),(3,3),(6,4)$ from nonzero $f^G$ | note `bredon_fixed_and_underlying_images` |
| Bredon 1968 | (11), (12) (p. 291) | $\phi$ onto and split for $k\leq0$; onto for $n\geq2k$ or $k\leq0$ | `fixed_points_split`; the erratum |
| Bredon 1968 | p. 291, after (14) | in $k-1\leq n\leq2k-2$, $n\leq6$, the only nonzero $\tilde\pi_{n,k}=\ker\phi$ are $\tilde\pi_{3,4}=Z_{12}$, $\tilde\pi_{6,6}=Z_2$, $\tilde\pi_{6,7}=Z_2$; $0\to\tilde\pi_{3,2}\to\pi_{3,2}\to\pi_1\to0$ does not split, $\psi\colon\pi_{3,2}\cong\pi_3$, so $\pi_{3,2}\cong Z_{24}$ | cells $(3,2)$, $(3,4)$, $(6,6)$, $(6,7)$ of `araki_iriye_low_stems` |
| Dugger–Isaksen, arXiv 1603.09305v1 | §1.2 (p. 2) | $\phi$ "is known to be split for $s\geq2w$", citing Bredon, p. 284 | `fixed_points_split`; the erratum |

Comparison: Bredon's four values agree with Araki–Iriye's ($\pi_{3,4}$ and $\pi_{6,7}$ are their kernels, as $\pi_{-1}=0$:
the atlas's step). Theorems B and C are properties of maps, and the atlas's map rules have no property `zero`, so they went
into a note, not into map rules. For $s=2w$, $w\geq1$, no source read states that $\phi$ splits. Read but not entered: the
Smith-theory argument (pp. 281–282), the braid diagram and the spectral sequences (pp. 286–288), the periodicity (5)–(8) and
Theorem D (pp. 288–290).

## Log, 2026-12-06 (Claude, motivic unstable: Asok–Fasel–Hopkins 2025, §2.2, verifier of the literature campaign)

Read Asok–Fasel–Hopkins, *Algebraic vector bundles and $p$-local $\mathbb{A}^1$-homotopy theory*, arXiv 2008.03363v3, on page
images of pp. 5 and 14–19 (the conventions and §2.2), and Asok–Fasel, arXiv 1204.0770v5, pp. 2 and 28 (Theorem 3, Lemma 7.2)
for the hypotheses of the exact sequence in Example 2.2.8. Indexing (p. 5): $S^{a,b}=S^a\wedge\mathbb{G}_m^{\wedge b}$, the
atlas's $S^{a+b,b}$, and $\pi^{\mathbb{A}^1}_{a,b}$ is the atlas's $\pi_{a+b,b}$; so $S^{1,2}=\mathbb{A}^2\smallsetminus0$ is the
atlas's $S^{3,2}$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| AFH, arXiv v3 | Proposition 2.2.4 and its proof (p. 15) | over a field that is not formally real, the rational sheaves $\pi^{\mathbb{A}^1}_{i,j}(\mathbb{A}^m\smallsetminus0)_{\mathbb{Q}}$ vanish for $j>m$ | rule `afh_rational_vanishing_above_weight` |
| AFH, arXiv v3 | Proposition 2.2.5 and its proof (pp. 15–16) | the class $\alpha_1\in\pi_{6,4}(\mathbb{A}^2\smallsetminus0)$ from the $p$-local splitting of $\mathrm{SL}_p$, and its realization | map rule `afh_alpha1_squared_realization_onto_pi_9_s3` |
| AFH, arXiv v3 | Example 2.2.8 (p. 17) | $\mathbf{I}\to\pi^{\mathbb{A}^1}_{2,4}(\mathrm{SL}_2)\to\mathbb{Z}/12\to0$; with $-1$ a sum of squares $\mathbf{I}$ is 2-primary torsion, so the 3-primary part is $\mathbb{Z}/3$ | entry `pi_6_4_of_s_3_2_three_part` |
| AFH, arXiv v3 | Lemma 2.2.10 and its proof (p. 17) | $\alpha_1^2$ in weight $2p$ and $\tau\alpha_1^2$ in weight $2p-1$ are nonzero $p_\epsilon$-torsion; over a subfield of $\mathbb{C}$ both realize to $\alpha_1^{2}$ of topology | the map rule |
| Asok–Fasel, arXiv v5 | Theorem 3 (p. 2); Lemma 7.2 (p. 28) | the description of $\pi^{\mathbb{A}^1}_2(\mathrm{SL}_2)$ and its contractions, over perfect fields of characteristic $\neq2$ | the entry's base |

Comparison: over $\mathbb{C}$ the entry's $\mathbb{Z}/3$ is the 3-part of `pi_6_4_of_s_3_2_c` ($\mathbb{Z}/12$); the map rule's
target $\pi_9(S^3)=\mathbb{Z}/3$ is Toda's cell. Steps that are the atlas's: that $\alpha_1^{2,\mathrm{top}}$ generates
$\pi_9(S^3)$, so realization is onto; writing a 3-primary part as the 3-completion; taking Asok–Fasel's hypotheses for
Example 2.2.8, which states none of its own; narrowing "not formally real" to perfect fields. Elman–Karpenko–Merkurjev
(Prop. 31.4, for $\mathbf{I}$ being 2-primary torsion) was not read. Not entered: the cases $p\geq5$ of Lemma 2.2.10 (they
reach only the $p$-part of $\pi_{4p-3}(S^3)$, so no surjectivity); Theorem 2.1.11 and the rest of §2.1.

## Log, 2026-12-06 (Claude, classical stable: Cohen 1966 and Toda 1967, verifier of the literature campaign)

Read J. M. Cohen, *Some results on the stable homotopy groups of spheres*, MIT PhD thesis, May 1966 (a scan from Konrad's
library, sha256 af0a268c37a7; thesis page = scan page − 1), on page images of thesis pp. 68–69 and 95; and H. Toda, *An
important relation in homotopy groups of spheres*, Proc. Japan Acad. 43 (1967), 839–842 (journal scan, sha256 13c6dac47b74),
on page images of pp. 839–840. Both use the stable stem $k$ as the atlas does; $q=2(p-1)$, so for $p=3$ Cohen's $p^2q-2$ is 34
and Toda's $2p^2(p-1)-3$ is 33.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Cohen 1966 | Theorem 4, §4.6 (pp. 68–69) | for $p=3$, $n\leq56$: indecomposables of order 3, among them $\gamma\in\pi_{34}$; the products $\beta_s\beta_1^j\alpha_1$ (so $\alpha_1\beta_1^3$ in stem 33) nonzero; also $\rho\in\pi_{57}$ | erratum `cohen_1966_three_primary_stems_33_34` |
| Cohen 1966 | Theorem 4 of §5.4, Main Theorem (p. 95) | the same for every odd $p$, $\gamma$ in dimension $p^2q-2$ | the erratum |
| Toda 1967 | §1, Theorem, Corollary and the paragraph after it (p. 839) | Cohen announced the stem $2p^2(p-1)-3$ to be $Z_p$, i.e. $\alpha_1\beta_1^p\neq0$; Corollary $\alpha_1\beta_1^p=0$; $\gamma$ does not exist | the erratum; `toda_1968_3_primary_stems_33_42` and the `toda_1968_3_primary_*` families (case (I)) |
| Toda 1967 | Proposition 1 (p. 839) | generators of the $p$-primary stems for $k<2(p^2+2p)(p-1)-4$ with their degrees | the erratum (no generator in degrees 33, 34 at $p=3$: the atlas's reading) |

Comparison: Isaksen–Wang–Xu have no 3-torsion at $k=33,34$, in agreement with Toda. The Toda 1968 items said "Toda's note
in Proc. Japan Acad. (not read)"; that note is now read and cited there. Not taken up: Cohen's $\rho\in\pi_{57}$, the proof of
Toda's Theorem (pp. 840–841) and his unstable list (p. 842).

## Log, 2026-12-06 (Claude, classical stable: Thomas–Zahler 1974, verifier of the literature campaign)

Read E. Thomas and R. S. Zahler, *Nontriviality of the stable homotopy element $\gamma_1$*, J. Pure Appl. Algebra 4 (1974),
189–203 (journal PDF, sha256 dd008d21ed43), on page images of pp. 189–190. The paper's stem $(p^2-1)q-3$, $q=2(p-1)$, is the
atlas's $k=2p^3-2p^2-2p-1$ (the atlas's arithmetic: 189 at $p=5$, 573 at $p=7$).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Thomas–Zahler 1974 | Introduction and Main Theorem (p. 189) | $\gamma_1\neq0$; $\gamma_t$ constructible for $p\geq7$, only $\gamma_1$ for $p=5$; Toda announced $\gamma_1=0$ in October 1971; proofs exchanged, no serious error found in either | note `thomas_zahler_gamma_1` |
| Thomas–Zahler 1974 | diagram (1) and the paragraph after it (p. 190) | $\gamma_1$ defined through Smith's $V(n)$ and $\phi_2$ (for $p=5$ through $g_2$); the $p$-primary stem $(p^2-1)q-3$ "is known to be" $Z_p$, generated by $\alpha_1\beta_{p-1}$ | the note |

Comparison: the stem is that of $\alpha_1\beta_{p-1}$ in `mrw_alpha1_beta_products_nonzero` ($s=p-1$), which already gives
$\mathbb{Z}/p$ there; for $p\geq7$ Miller–Ravenel–Wilson's Theorem 2.12 c) agrees with $\gamma_1\neq0$. The claim that the
$p$-component is exactly $\mathbb{Z}/p$ comes without a reference and is not entered as a value. The proof (pp. 191–203) was
not read, and no source read here says how Toda's contrary claim was settled for $p=5$.

## Log, 2026-12-06 (Claude, classical stable: Oka 1976, verifier of the literature campaign)

Read S. Oka, *A new family in the stable homotopy groups of spheres II*, Hiroshima Math. J. 6 (1976), 331–342 (journal PDF,
sha256 661efbbc6d46), on page images of pp. 331–332 (Statement of Results), the subscript of Theorem AII again at 300 dpi.
$G_k$ is the stable stem, the atlas's $k$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Oka 1976 | Theorem AII and the Remark (p. 331) | nonzero $\rho_{t,0}\in G_{(tp+t-1)pq-2}$ of order $p$ with $\rho_{t,1}\in\langle\rho_{t,0},p,\alpha_1\rangle$; none for $t=1$ (equivalent to a nonzero Adams differential, Toda); $\rho_{2,0}$ is Nakamura–Oka's $\rho_0$ | note `oka_rho_family` |
| Oka 1976 | Theorems BII, CII (pp. 331–332) | companion elements in the stable homotopy rings of Moore spaces, for $t\geq2$ | the range of $t$ |

The re-typeset scan prints the range in Theorem AII as "$t=2$"; $t\geq2$ is read from Theorems BII and CII and from the
remark that $\rho_{2,0}$ is the first element. Every stem of the family lies above the window ($k\leq126$; first 438), so a
family would have no displayed cell (W052): the statement went into a note. Part I and the proofs (§§8–10) were not read.

## Log, 2026-12-06 (Claude, classical unstable: Toda 1952, verifier of the literature campaign)

Read H. Toda, *Generalized Whitehead products and homotopy groups of spheres*, J. Inst. Polytech. Osaka City Univ. Ser. A 3
(1952), 43–82 (repository scan, sha256 ca335d7e8e91), on page images of pp. 43 and 81. $\pi_r(S^n)$ is the atlas's
$\pi_i(S^n)$ with $i=r$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Toda 1952 | Theorem i)–vi) (Introduction, p. 43) | $\pi_{n+3}=Z_{24}$ ($n\geq5$), $\pi_{n+4}=0$ ($n\geq6$), $\pi_{n+5}=0$ ($n\geq7$), $\pi_{n+6}=Z_2$ or $Z_2+Z_2$ ($n\geq8$), stems 7, 8 up to the order of the 2-part | erratum `toda_1952_pi_6_s_2` (stem 4) |
| Toda 1952 | Appendix 2 c)–f) (p. 81) | the groups of $S^2,\dots,S^7$ in stems 2–5 with generators; e) prints $\pi_6(S^2)=Z_2=\{\eta_2\circ\alpha_3\}$ and "$\pi_{n+4}(S^n)=$ for $n\geq6$" | `toda_unstable_table` (citation); the erratum |

Comparison: the 22 cells of `toda_unstable_table` in stems 2–5 with $n\leq8$ that Appendix 2 lists agree, except
$\pi_6(S^2)$, where d) on the same page ($\pi_6(S^3)=Z_{12}=\{\alpha_3\}$) and the isomorphism $\eta_{2*}$ give
$\mathbb{Z}/12$. Theorem iv) leaves stem 6 open between $Z_2$ and $Z_2+Z_2$; it does not conflict with the atlas's
$\mathbb{Z}/2$ and is not entered.

## Log, 2026-12-06 (Claude, motivic stable: Stahn 2016, verifier of the literature campaign)

Read S.-T. Stahn, *The motivic Adams and Adams–Novikov spectral sequences at odd primes*, arXiv 1606.06085v2 (22 Jan 2021),
on page images of pp. 16–17 (Propositions 5.6–5.9); Definition 2.1 (p. 2) and §3 (p. 6) for the conventions, in the text
layer, which is clean there. $S^{p,q}=(S^{1,0})^{\wedge(p-q)}\wedge(S^{1,1})^{\wedge q}$ is the atlas's sphere, so $\pi_{s',u}$
is the atlas's $\pi_{s,w}$; $S^\wedge_l$ is the Bousfield localization at $S/l$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Stahn, arXiv v2 | Proposition 5.9 and its proof (p. 17) | over $\mathbb{C}$, $l$ odd: $\tau$ on $\pi_{s',u}(S^\wedge_l)$ is an isomorphism for $u\leq\frac{s'}2+1$, $s'>0$, or $s'=0$, $u\leq0$; weight 0 is classical by Levine | map rules `stahn_tau_local_betti_3`, `_5`, `_7` |
| Stahn, arXiv v2 | Proposition 5.6 (p. 16) | the $E_r$-page is the classical $E_r\otimes\mathbb{Z}_l[\tau]$ in weight $t/2$ plus $\tau$-primary torsion from classical differentials | the rules' sketch |
| Stahn, arXiv v2 | Proposition 5.8 (p. 17) | $\pi_{s',u}(S^\wedge_l)=0$ for $u>s'$ | not entered (Morel's vanishing holds integrally) |

Comparison: the region is exactly Gheorghe–Isaksen's at 2 (`gheorghe_isaksen_tau_local_betti`, Theorem 4.5 there). That
the isomorphism is Betti realization is the atlas's reading, as there. Not entered: the real case (Proposition 5.7, $\theta$
in place of $\tau$), Example 5.11 (an $E_\infty$ class, not a group), and the end of §5.3 over $\mathbb{R}$, where the printed
weight of $\alpha_1$ ("$\pi_{2l-3,2}$") fits only $l=3$; that point is left for Konrad.

## Log, 2026-12-06 (Claude, motivic stable: Röndigs–Spitzweck–Østvær 2024, Theorem 1.1, verifier of the literature campaign)

Read Röndigs–Spitzweck–Østvær, *The second stable homotopy groups of motivic spheres*, arXiv 2103.17116v1, on the page image
of p. 3. Their $\pi_{t,w}$ is the atlas's $\pi_{s,w}$ ($t=s$), so $\pi_{n+1,n}$ is the 1-line, the cells of `rso_first_stem`.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| RSØ 2024, arXiv v1 | Theorem 1.1 and (1.4) (p. 3) | characteristic 0, every $n$: $0\to\mathbf{K}^M_{2-n}(F)/24\to\pi_{n+1,n}\mathbb{1}\to\pi_{n+1,n}\mathbf{kq}\to0$; at $n=0$ Morel's $\pi_1$-conjecture | family `rso_first_stem` (citation, statement) |
| RSØ 2024, arXiv v1 | p. 3, before (1.3) | over a perfect field $\mathbf{kq}$ is $f_0(\mathbf{KQ}_{\geq0})$ | the same |

The family's value keeps $f_0\mathbf{KQ}$ from the 2019 paper; whether $\pi_{n+1,n}f_0\mathbf{KQ}$ and $\pi_{n+1,n}\mathbf{kq}$
agree for every $n$ was not checked, so the value is not rewritten. RSØ 2024 calls its theorem a refinement of
"[RSØ19, Theorem 5.6]", while the family cites Theorem 5.5 of RSØ 2019: the version behind that locator was not re-checked.

## Log, 2026-12-06 (Claude, motivic stable: Ormsby–Röndigs–Østvær 2017, Theorems 1.2 and 1.4, verifier of the literature campaign)

Re-read Ormsby–Röndigs–Østvær, *Vanishing in stable motivic homotopy sheaves*, arXiv 1704.04744v1, on page images of pp. 2–3.
$\pi_{m+n\alpha}$ is the atlas's $\pi_{m+n,n}$ (reference note), so $n$ is the weight $w$ and $m$ the Milnor–Witt stem.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| ORØ, arXiv v1 | Theorem 1.2 (p. 2) | $p$ odd, $p\neq\operatorname{char}F$: the $\eta$-completion of $\mathbb{1}_{(p)}$ has $\pi_{m+n\alpha}=0$ for $m<0$, or $m\geq0$ and $(p-2)n>(p-1)m$ | rule `oro_vanishing_nonreal` (statement, citation) |
| ORØ, arXiv v1 | Theorem 1.4, last sentence (p. 3) | for nonreal $F$ (perfect of finite cohomological dimension if $q>2$), $\pi_{m+n\alpha}\mathbb{1}_{(p)}$ vanishes in that range | the same |

The atlas's localizations are completion, rationalization and inversion of the characteristic; $p$-localization is none of
them, so the range is stated, not entered. Theorem 1.5 (formally real fields, $p$-local part) is not taken up.

## Log, 2026-12-06 (Claude, classical stable: Behrens–Mahowald–Quigley, Corollary 1.5, verifier of the literature campaign)

Read Behrens–Mahowald–Quigley, *The 2-primary Hurewicz image of tmf*, arXiv 2011.08956v4, on the page image of p. 5.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| BMQ, arXiv v4 | Corollary 1.5 and the paragraphs before it (p. 5) | exotic spheres exist in the listed even classes mod 192 ($n\geq8$), from the 192-periodic families of Theorem 1.2 that are outside Im J with Kervaire invariant 0; in all $n=8k+2\geq10$ from Adams' $\mu_{8k+2}$ | problem `smooth_structures_on_spheres` (history) |

The list has 53 classes (the atlas's count; the paper says "over half of the even dimensions"). Theorem 1.2 itself and the
lifting argument were not read.

## Log, 2026-12-06 (Claude, classical stable: Kervaire–Milnor 1958, verifier of the literature campaign)

Read Milnor–Kervaire, *Bernoulli numbers, homotopy groups, and a theorem of Rohlin*, Proc. ICM 1958, pp. 454–458 (scan,
sha256 a4c3acf77246, no text layer), on page images of pp. 454–458. $\pi_{m+4n-1}(S^m)$, $m>4n$, is the stable stem
$k=4n-1$; $B_n$ is in the old indexing.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Kervaire–Milnor 1958 | Theorem 4, the examples after it, Lemma 3 (p. 457) | the order $j_n$ of the stable image of J in stem $4n-1$ is a multiple of the denominator of $B_na_n/4n$; $j_2=240$, $j_3=252$ or $504$; conjecture: $j_n$ equals the denominator of $B_n/4n$ | note `image_of_j_orders` (citation) |
| Kervaire–Milnor 1958 | added in proof (p. 458) | for $n$ odd Hirzebruch shows $\hat A[M^{4n}]$ even, so $a_n$ can be cancelled | the same |

The note's orders rest on Adams and Quillen; this is cited as history only.

## Log, 2026-12-06 (Claude, classical stable: Mahowald 1967, verifier of the literature campaign)

Read M. Mahowald, *On the order of the image of J*, Topology 6 (1967), 371–378 (journal PDF, sha256 925a4a439177), on page
images of pp. 371–372. Two-primary throughout; the stem $8j-1$ is the atlas's $k$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mahowald 1967 | §1, the paragraph before Theorem A (p. 371) | Kervaire–Milnor give a multiple of $2^{p(j)+1}$, Adams shows the 2-primary order is $2^{p(j)+1}$ or $2^{p(j)+2}$ | note `image_of_j_orders` (citation) |
| Mahowald 1967 | Theorems A–C (p. 371) | the order is $2^{p(j)+1}$ for $8j$ a power of 2, and in the ranges of Theorem B; Theorem C: $8j\leq2^{15}$ ($j\equiv0,1$ mod 4) or $8j\leq2^{12}$ ($j\equiv2,3$) | the same |

History only: the note's orders rest on Adams and Quillen. The proofs (§§2–5) were not read.

## Log, 2026-12-06 (Claude, classical stable: Toda 1959, p-primary components IV, verifier of the literature campaign)

Read H. Toda, *p-primary components of homotopy groups IV. Compositions and toric constructions*, Mem. Coll. Sci. Univ.
Kyoto Ser. A 32 (1959) (journal scan, sha256 bb5db711b11f), on page images of pp. 297 and 318–321. $G_k$ is the stable
stem $k$, $\pi_k(\mathfrak{S};p)$ its $p$-component, $p$ odd.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Toda 1959 | Theorem 4.15 (p. 321; also p. 297) | for $k<2p^2(p-1)-3$: $\pi_{2(rp+s)(p-1)-2(r-s)}=\mathbb{Z}/p=\{\beta_1^{r-s-1}\beta_{s+1}\}$ and $\pi_{2(rp+s+1)(p-1)-2(r-s)-1}=\mathbb{Z}/p=\{\alpha_1\beta_1^{r-s-1}\beta_{s+1}\}$ ($0\leq s<r\leq p-1$, the latter for $r-s\neq p-1$), with the $\alpha$'s and $\beta_1^p$; 0 otherwise | `mrw_beta_family_nonzero`, `mrw_alpha1_beta_products_nonzero` (original citations; $r-s=1$) |
| Toda 1959 | p. 297 | $\beta_s$ ($1\leq s<p$) generates $\pi_{2(sp+s-1)(p-1)-2}(\mathfrak{S};p)=\mathbb{Z}/p$ | the same |

The campaign's findings file transcribed the degrees with $q$ and got them 2 too low; the page image gives the degrees
above, which match Miller–Ravenel–Wilson's stems. The rest of Theorem 4.15 (the $\alpha'_{rp}$, $\beta_1^r\beta_s$ for $r\geq1$)
is not entered: the atlas has no odd-primary base. The toric construction (§§1–3) was not read.

## Log, 2026-12-06 (Claude, C₂ stable: Heller–Ormsby, Proposition 2.12, verifier of the literature campaign)

Read Heller–Ormsby, arXiv 1401.4728v3, on the page image of p. 10 (§2.2). $\pi_n(\mathbb{S}_{C_2})$ is $[S^n,-]_{C_2}$ with
trivial action, the atlas's $\pi^{C_2}_{n,0}$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Heller–Ormsby, arXiv v3 | Proposition 2.12 and the paragraph before it (p. 10) | $\pi_0(\mathbb{S}_{C_2})_{\mathbb{Q}}=\mathbb{Q}\oplus\mathbb{Q}$, $\pi_n(\mathbb{S}_{C_2})_{\mathbb{Q}}=0$ for $n\neq0$; $[Y,X_{\mathbb{Q}}]=[Y,X]\otimes\mathbb{Q}$ for compact $Y$ | families `heller_ormsby_rational_c2_zero`, `heller_ormsby_rational_c2_integer_degrees` |

Only the weight $w=0$ is covered; the other weights of the rational $C_2$-sphere are not entered. Agrees with the integral
$\pi^{C_2}_{0,0}=\mathbb{Z}\oplus\mathbb{Z}$ (Araki–Iriye) and with the finiteness of the other cells of weight 0 in the tables.

## Log, 2026-12-06 (Claude, classical stable: Ravenel's green book, Theorems 1.1.13 and 1.1.14, for the numerology)

Read on the page image (pdftoppm, 150 dpi) of p. 5 of the author's online PDF of the second edition (PDF of 6 March
2008, the copy read on 2026-12-04; Konrad's local file `ravenel2.pdf`). Konrad asked that every number in the stable
stems have a "why".

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Ravenel, 2nd ed. (online PDF) | Theorem 1.1.13 and the paragraph and table after it (p. 5) | $J$ is a monomorphism for $k\equiv0,1\bmod8$; $J(\pi_{4k-1}SO)$ is cyclic with 2-component $\mathbb{Z}_{(2)}/(8k)$ and $p$-component $\mathbb{Z}_{(p)}/(pk)$ if $(p-1)\mid2k$, else 0; $\eta x_{2k}$, $\eta^2x_{2k}$ generate im $J$ in dimensions $8k$, $8k+1$; im $J$ is a direct summand; its order $a_k$ (Adams up to a factor 2, settled by the Adams conjecture) is the denominator of $B_k/4k$; $a_1,\dots,a_{10}=24,240,504,480,264,65520,24,16320,28728,13200$ | `adams_image_of_j_summand`, `image_of_j_orders`, `real_j_and_mu_family` |
| the same | Theorem 1.1.14 (p. 5) | the 2-component of coker $J$ in dimensions $\leq15$ ($\mu\in\pi_9$, $\eta\mu\in\pi_{10}$ among its generators); for $p\geq3$, $q=2p-2$, the $p$-component of coker $J$ in dimensions $\leq3pq-6$ is generated by $\beta_1\in\pi_{pq-2}$, $\alpha_1\beta_1\in\pi_{(p+1)q-3}$, $\beta_1^2\in\pi_{2pq-4}$, $\alpha_1\beta_1^2\in\pi_{(2p+1)q-5}$, $\beta_2\in\pi_{(2p+1)q-2}$, $\alpha_1\beta_2\in\pi_{(2p+2)q-3}$, $\beta_1^3\in\pi_{3pq-6}$, each of order $p$ | `odd_torsion_outside_image_of_j`, `real_j_and_mu_family` |

The atlas's arithmetic, not Ravenel's: the denominators $m(2s)$ of $B_{2s}/4s$ for $s\leq22$ (`adams_m`) agree with
$a_1,\dots,a_{10}$ and with the integral values of every known stem $4s-1\leq83$, as a cyclic summand written in primary
parts; the stems of Theorem 1.1.14 are 10, 13, 20, 23, 26, 29, 30 ($p=3$), 38, 45, 76, 83, 86, 93, 114 ($p=5$) and 82
($p=7$, $\beta_1$), and the atlas's values have exactly one further summand $\mathbb{Z}/p$ there (86, 93, 114 open or
outside the integral table), so that with im $J$ they account for every $\mathbb{Z}/3$ below stem 31 and every summand
of $p$-power order, $p\geq5$, below stem 91. Adams's J(X) IV (Theorems 1.1–1.6) and Toda 1959 (Theorem 4.15) are cited
as read before (2026-12-04 and 2026-12-06), not re-read.

## Log, 2026-12-06 (Claude, classical stable: Kochman 1990 and its corrections, four errata)

Read on page images (pdftoppm, 110–150 dpi). Kochman's book in Konrad's scan (`BFb0083795.pdf`, sha256 c6082ba28107);
Kochman–Mahowald in the publisher's PDF (`kochman-mahowald-conm181-1995.pdf`, sha256 88cb46ba921a); Isaksen, *Stable
stems*, arXiv 1407.8418v2; Wang–Xu, arXiv 1601.02184v4 and 1707.01620v2; Isaksen–Wang–Xu, arXiv 2001.04247v1. All groups
are 2-primary.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Kochman, LNM 1423 (scan) | Appendix 1 (p. 296), rows 51 and 54–64 | 51: $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2\oplus\mathbb{Z}/8$; 55: $\mathbb{Z}/2\,\eta A[54,2]\oplus\mathbb{Z}/16$; 56: $(\mathbb{Z}/2)^3$; 57: $(\mathbb{Z}/2)^4$; 61: $(\mathbb{Z}/2)^2$; 54, 62, 63 composition series; 64: $(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/4)^2$ | errata `kochman_1990_stems_55_64`, `kochman_1990_stem_51` |
| Kochman–Mahowald, Contemp. Math. 181 (publisher's PDF) | §1 (p. 299) | Mahowald observed $\eta A[54,2]=0$ in $\pi_{55}$, against the book; the error spreads to 56–64; §§2–3 replace the book's pp. 226–253 | `kochman_1990_stems_55_64`; reference `KochmanMahowald1995` (new) |
| Kochman–Mahowald | §5, tables (p. 312) | 54: $\mathbb{Z}/4\oplus\mathbb{Z}/2$; 55: $\mathbb{Z}/16$; 56: $(\mathbb{Z}/2)^2$ ($\nu^2A[50,2]$ detected by $gt$); 57: $(\mathbb{Z}/2)^4$ ($A[57]$ by $Q_2$); 58: $(\mathbb{Z}/2)^2$; 59: $(\mathbb{Z}/2)^2\oplus\mathbb{Z}/8$; 60: $\mathbb{Z}/4$; 61: 0; 62: $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$; 63: $(\mathbb{Z}/2)^3\oplus\mathbb{Z}/128$; 64: $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$ | `kochman_1990_stems_55_64`, `kochman_mahowald_1995_stems_56_64` |
| Isaksen, *Stable stems* (arXiv v2) | §1.4 (pp. 4–5) | where its calculations disagree with Kochman [24] and Kochman–Mahowald [25]: (1) $d_3(Q_2)=gt$, so $\pi_{56}$ has order 2, not 4, $\pi_{57}$ order 8, not 16; (2), (3) no hidden $\eta$-extension $h_1g_2\to N$ (45-stem) or $C\to gn$ (50-stem); (4) [24]'s claims on $h_2h_5d_0$ and $h_0h_3g_2$ are incompatible; the order of $\pi_{51}$ is settled, not its group; the hidden 2-extension in the 62-stem of [25] appears implausible | `kochman_mahowald_1995_stems_56_64`, `kochman_1990_stem_51`, `isaksen_stable_stems_eta_extensions_45_50` |
| Wang–Xu, Annals 2017 (arXiv v4) | §2 (p. 7) | Kochman–Mahowald corrected the book in 52–64; Isaksen proved a new differential in the 57-stem, which corrects $\pi_{56}$ and $\pi_{57}$ | `kochman_mahowald_1995_stems_56_64` |
| Wang–Xu, AGT 2018 (arXiv v2) | Proposition 1.1, Corollary 1.2, Proposition 1.3, Corollary 1.4, Remark 1.5 (pp. 1–2); Remark 2.3 (p. 4) | the 2-extension $h_0h_3g_2\to gn$ and the $\nu$-extension $h_2h_5d_0\to gn$ hold, $\pi_{51}\cong\mathbb{Z}/8\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$ at 2; the $\eta$-extensions on $h_1g_2$ and $C$ hold; Isaksen's Lemmas 4.2.47, 4.2.52 rest on Lemma 3.3.45, which overlooks an indeterminacy | `kochman_1990_stem_51`, `isaksen_stable_stems_eta_extensions_45_50` |
| Isaksen–Wang–Xu, PNAS (arXiv v1) | Table 1, columns 1 and 3 (p. 4) | 2-primary parts: 51: $2\cdot8$ and 8; 55: 16; 56: 2; 57: $2\cdot2^2$; 61: 0; 62: $2^4$; 63: $2^2\cdot4$ and 128; 64: $2^5\cdot4$ and 2 | the resolutions of the three Kochman errata |

The comparisons of groups and orders are the atlas's. Isaksen's references [24], [25] are Kochman's book and
Kochman–Mahowald (bibliography of v2). Kochman–Mahowald's §§2–3 (the proofs) and §6 (the charts) were not read; where
their account of stems 63 and 64 goes wrong was not traced. Isaksen's published Memoir was not checked for corrections of
§1.4. Stem 40, where Kochman (with Ravenel) has order $2^7$ and Isaksen–Wang–Xu $2^6$, is not one of these errata: no
source read here attributes the difference.

## Log, 2026-12-06 (Claude, classical: Toda 1962 as the original of the two tables after Hatcher, SPEC §13.10)

Read on page images (pdftoppm, 120 dpi) of Konrad's scan of the reprint (ISBN 9781400882625, sha256 5d45d036e7f1): the
Contents (unnumbered, PDF p. 4) and the Introduction, pp. 3–4. The tables of Chapter XIV (pp. 186–189) were read on 2026-12-04
(above) and not re-read.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Toda 1962 (scan of the reprint) | Contents | Chapter IV (p. 34) the suspension sequence mod 2; V (p. 39) $\pi_{n+k}(S^n;2)$, $1\leq k\leq7$; VI (p. 51); VII (p. 61) 2-primary components, $8\leq k\leq13$; X (p. 95) $k=14,15$; XII (p. 135) $16\leq k\leq19$; XIII (p. 172) odd components; XIV (p. 186) tables | citations with `role: original` on `toda_unstable_table`, `toda_stable_stems`, `toda_1962_unstable_tables` |
| Toda 1962 | Introduction, pp. 3–4 | Chapters V–VII compute the 2-primary components for $k\leq13$, X and XII for $14\leq k\leq19$; Chapter XIII the odd components for $k\leq19$, used to complete the table of Chapter XIV | the same |

Roles now: Hatcher's two tables (§4.1, p. 339; §4.2, p. 384) are `transcribed_from` on `toda_unstable_table` and
`toda_stable_stems`, Toda's Chapter XIV `original`; on `toda_1962_unstable_tables` Toda's Tables I–III are
`transcribed_from`. The chapters where Toda computes the groups are cited at chapter level only, as the Contents and
the Introduction locate them; the chapters themselves were not read. The citations of Toda 1952 and Serre on
`toda_unstable_table` keep no role: who first computed each low cell (Freudenthal, Pontryagin, G. W. Whitehead, Serre,
Toda) was not traced.

## Log, 2026-12-06 (Claude, C₂ stable and ℂ-motivic: what is left to import from Dugger–Isaksen and Isaksen–Wang–Xu; nothing entered)

Dugger–Isaksen's Table 1 (arXiv 1603.09305v1, p. 10) re-read on the page image at 200 dpi, columns $s=-2,\dots,13$, rows
$s-w=-3,\dots,7$: every cell inside the `c2_stable` window ($-9\leq w\leq14$) has an integral value in the atlas
(`araki_iriye_low_stems`, `araki_iriye_more_stems`, `araki_iriye_wide_stems`, `iriye_stems_12_13`; checked by a script
over `data/atlas.yaml`). Outside the window are $(s,w)=(12,15)$ printed $0$, $(13,15)$ printed $16\cdot2$ and $(13,16)$
printed $3$; not entered (window). The cell $(12,14)$, printed $16\cdot2$, is in `iriye_stems_12_13` with Iriye's
$\lambda=\mathbb{Z}/16\oplus\mathbb{Z}/2$ and agrees.

Isaksen–Wang–Xu: the list of tables of arXiv 2001.04511v3 (§8, Tables 1–24: notation for $\pi_{*,*}$, Ext generators,
Adams differentials, Toda brackets, hidden extensions) and of the PNAS survey arXiv 2001.04247v1 (Table 1, classical
only) was searched in the text layer: neither tabulates $\mathbb{C}$-motivic groups $\pi_{s,w}$. Isaksen's *Stable stems*
(arXiv 1407.8418v2) has no such table either. A $\mathbb{C}$-motivic import would be the atlas's own reading of the
$E_\infty$ charts with the hidden extensions, so none was made.

## Log, 2026-12-06 (Claude, C₂ stable: the window to weight 16, three cells after Iriye's Table 2)

Konrad widened `c2_stable` to $w_{\max}=16$. Iriye's Table 2 (p. 743) re-read on the page image of the journal scan at
220 dpi (`ojm19_04_03.pdf`, sha256 8886bccca249), rows $p+q=12,13$. All three cells have $q=s-w<-1$, so by Araki–Iriye's
Proposition 4.8 (read 2026-12-05, not re-read) $\pi^S_{p,q}=\lambda^S_{p,q}\oplus\pi^s_q=\lambda^S_{p,q}$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Iriye 1982 (journal scan) | Table 2 (p. 743), row 12, column $q\equiv5$ (8) | $\lambda=0$ | `iriye_stems_12_13` at $(12,15)$, $q=-3$ |
| Iriye 1982 | Table 2, row 13, column 6, entry 126(128) | $\lambda=\mathbb{Z}/16\oplus\mathbb{Z}/2$ | `iriye_stems_12_13` at $(13,15)$, $q=-2$ |
| Iriye 1982 | Table 2, row 13, column $q\equiv5$ (8) | $\lambda=\mathbb{Z}/3$ | `iriye_stems_12_13` at $(13,16)$, $q=-3$ |

The three agree with what Dugger–Isaksen's Table 1 prints there ($0$, $16\cdot2$, $3$; log above). The other new cells
of the window ($w=15,16$, stems $14\leq s\leq23$) have no integral source; Guillou–Isaksen's charts would give their
2-completed groups and were not read for them.

## Log, 2026-12-06 (Claude, Lean: PaperLib referenced, not depended on)

Konrad, 2026-12-06: PaperLib need not be run; skim it, reference it, perhaps reuse its definitions. Four `efforts`
records `paperlib_*` name its declarations at commit `91adefe`, read in a local clone and not built (the comparison is
`research/archive/lean-paperlib-comparison.md`): the stable homotopy groups of a sequential spectrum and the sphere spectrum
(index offsets checked to give stem $k$), the Hopf isomorphism on $\pi_3$ and $\pi_3(S^2)\cong\mathbb{Z}$, Milnor K, GW,
W and the level of a field, and the Adams denominator. `Core.lean`'s docstrings point each placeholder at its
counterpart; no placeholder was replaced and nothing imports PaperLib.

## Log, 2026-12-06 (Claude, motivic unstable over $\operatorname{Spec}\mathbb{Z}$: the connectivity of $\mathbb{A}^2\smallsetminus0$)

Konrad pointed out that `spec_z_pi_2_2_of_s_3_2` is known and that the shifted unstable connectivity theorem is now
proved over arbitrary bases. Read on arXiv (downloaded 2026-12-06, text layer and page numbers checked):

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Antieau–Elmanto, arXiv 1605.00929v2 | Proposition 4.40 (p. 35) | $\mathbb{A}^n\smallsetminus0\simeq S^{2n-1,n}$ for $n\geq1$; the case $n=2$ is $S^1\wedge\mathbb{G}_m^{\wedge2}$ | `spec_z_pi_2_2_of_s_3_2` |
| Antieau–Elmanto | Corollary 4.30 (p. 32); §4 preamble (qcqs base) | $\pi_0^{\mathrm{Nis}}X\to\pi_0^{\mathbb{A}^1}X$ is an epimorphism, so $\pi_0^{\mathrm{Nis}}X=\ast$ gives $X$ $\mathbb{A}^1$-connected | `spec_z_pi_2_2_of_s_3_2` |
| Bouis–Kundu, arXiv 2512.10712v2 | Theorem 3.9 (p. 5) = Theorem 1.2 (p. 1) | over a qcqs base of valuative dimension $d$, an $n$-connective space has $(n-d)$-connective motivic localization | the base `Spec_Z`, both Spec Z entries |
| Bouis–Kundu | Introduction (p. 1) | Ayoub's counterexamples to the unshifted (stable) form over positive-dimensional bases; the shifted stable form by Schmidt–Strunk, Deshmukh–Hogadi–Kulkarni–Yadav, Druzhinin | the base `Spec_Z` |

The cell is set `proved`, value $0$: a simplicial suspension has trivial $\pi_0^{\mathrm{Nis}}$, and contractions of a
trivial sheaf are trivial (the atlas's steps). `spec_z_pi_3_2_of_s_3_2` stays open and `unverified`; its note now
names the stable analogue $\pi_{0,0}(\mathbb{1}_{\mathbb{Z}})\cong\mathrm{GW}(\mathbb{Z})$ (Röndigs 2026, read 2026-12-04), which the
text Konrad quoted called unknown. Konrad's further claim that $[\mathbb{A}^n\smallsetminus0,\mathbb{A}^n\smallsetminus0]\cong\mathrm{GW}(k)$
over every field (perfection removed) is not entered: no source named yet.

## Log, 2026-12-06 (Claude, notes on stems 0 and 1 and on $\pi_3(S^2)$)

Konrad asked for "winding number", "orientation" and "spin" in the low range. Read in the literature cache (Hatcher's
online editions, Mondal arXiv 2503.11211v1, Freed's lecture 5 of 2012):

| Source | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Hatcher, *Algebraic Topology* | Theorem 1.7 and its proof (p. 29) | $\pi_1(S^1)$ is infinite cyclic; a loop lifts to the helix $\mathbb{R}\to S^1$ and $\omega_n$ winds $\lvert n\rvert$ times | `degree_winding_number_orientation` |
| Hatcher | §2.2, properties (a)–(e) of the degree (p. 134) | the degree of $S^n\to S^n$ on $H_n$; homotopy invariant; a reflection has degree $-1$; the converse of (c) is Hopf's theorem of about 1925 | `degree_winding_number_orientation` |
| Hatcher | Corollary 4.25 and its proof (p. 361) | $\pi_n(S^n)\cong\mathbb{Z}$, generated by the identity; the degree map is an isomorphism; the suspensions $\pi_1(S^1)\to\pi_2(S^2)\to\cdots$ | `degree_winding_number_orientation` |
| Mondal | §3, Theorem 3.1 and the paragraph before it (p. 17) | for $f\colon M\to S^m$ the signed count of $f^{-1}(p)$ is $\deg f$; maps are homotopic iff their degrees agree | `degree_winding_number_orientation` |
| Hatcher, *Vector Bundles and K-Theory* (v2.2) | Chapter 3, p. 75; Introduction, p. 3 | $\pi_1(SO(n))=\mathbb{Z}_2$ for $n\geq3$, generated by rotating a plane through 360 degrees; the obstruction over 2-cells is $w_2$; $w_2$ measures a spin structure | `stem_1_spin` |
| Hatcher, *Algebraic Topology* | §3.C, Exercise 4 | the universal cover of $SO(n)$, $n>2$, is 2-sheeted, $\mathrm{Spin}(n)$ | `stem_1_spin` |
| Mondal | §4, pp. 20–21 | $J_n\colon\pi_1(SO(n))\to\Pi^{fr}_1(S^{n+1})$ is onto; the generator gives residue 1; $\pi_4(S^3)\cong\mathbb{Z}/2$ generated by $\Sigma\eta$ | `stem_1_spin` |
| Freed, lecture 5 | (5.30)–(5.33), (5.42)–(5.44), (5.56) (pp. 5–8) | the unstable and stable J-homomorphism; $\pi_*O$; J onto in stems 1, 3, 7 | `stem_1_spin` |
| Hatcher, *Algebraic Topology* | Examples 4.45 (pp. 377–378), 4.51; §4.B (p. 427) | the Hopf bundle and its fibres on the tori, winding once each way; $\pi_3(S^2)\cong\mathbb{Z}$ generated by the Hopf map; the Hopf invariant by cup products, $H=1$ for $\mathbb{CP}^2$ | `hopf_invariant_linking_number` (stays `unverified`) |

Not entered: that the stable J-homomorphism sends a reflection to $-1\in\pi^s_0$. Freed's J is a homomorphism
$\pi_0O\to\pi^s_0$, from $\mathbb{Z}/2$ into $\mathbb{Z}$, hence zero; the units $\pm1$ come from the map of spaces
$O\to QS^0$, which no source read here states. The note on stem 0 says only what the signs of the degree count. The
linking-number definition of the Hopf invariant (Hopf 1931) was not read; that note stays `unverified`.

## Log, 2026-12-06 (Claude, sources for the maps between the atlases)

Five map definitions had no source, or one not yet read. Read in the literature cache (arXiv text layers, page numbers checked
against the form feeds):

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Asok–Fasel–Williams, arXiv 1804.05030v2 | §3.1, "Real realization of endomorphism rings" (p. 14) | for $k\subset\mathbb{R}$, $X\mapsto X(\mathbb{R})$ extends to $\mathrm{H}_\bullet(k)\to\mathrm{H}_\bullet$ (MV99 §3, DI04 §5.3); $\mathbb{G}_m$ realizes to $S^0$, so $S^{p+q\alpha}$ realizes to $S^p$ | map `real_unstable` |
| Heller–Ormsby, arXiv 1401.4728v3 | §4.4, Proposition 4.8 and the definition after it (p. 21) | the $C_2$-Betti realization is a strong symmetric monoidal left Quillen functor from $\mathbb{P}^1$-spectra over $\mathbb{R}$ to $S^{1+\sigma}$-spectra, $\mathbb{P}^1\mapsto S^{1+\sigma}$; $\mathrm{Re}^{C_2}_{B,\varphi}=\mathrm{Re}^{C_2}_B\circ\varphi^*$ | map `real_stable` |
| Heller–Ormsby | §4.5, before Proposition 4.13, and Proposition 4.13 (p. 23) | for $k$ formally real, $\psi\colon k[i]\hookrightarrow\mathbb{C}$ gives the Betti realization $\mathrm{Re}_{B,\psi}=\psi^*\mathrm{Re}_B\colon\mathrm{SH}_{k[i]}\to\mathrm{SH}$; restriction $\mathrm{res}^{C_2}_{e}$ after $\mathrm{Re}^{C_2}_{B,\varphi}$ equals $\mathrm{Re}_{B,\psi}$ after base change | maps `complex_stable`, `underlying_c2_stable` |
| Heller–Ormsby | proof of Lemma 4.14 (p. 24) | geometric fixed points of a suspension spectrum are the suspension spectrum of the fixed points; the $C_2$-geometric fixed points of the realized $\Sigma^\infty X_+$ give $\Sigma^\infty X(\mathbb{R})_+$ | map `real_stable` |
| May 1996 (manuscript, read 2026-12-04, see that log) | I (2.2), (2.3) (ms p. 15) | the fixed point functor $X\mapsto X^G$ on based $G$-spaces, right adjoint to the trivial action | map `fixed_points_c2_unstable` |

The atlas's own steps: AFW's $S^{p+q\alpha}$ is the atlas's $S^{p+q,q}$; the stable real realization is read as $\Phi^{C_2}$ after
$C_2$-Betti realization, which sends $S^{p,q}$ to $S^{p-q}$; $(S^{p,q})^{C_2}=S^{p-q}$, the trivial summand of $\mathbb{R}^{p,q}$.
Not read: Panin–Pimenov–Röndigs (the construction Heller–Ormsby follow for the complex case), Morel–Voevodsky §3.3.
Still without a source: `stab_motivic` and `underlying_c2_unstable` (definitions; the atlas names none).

## Log, 2026-12-06 (Claude, the two tables of Isaksen–Wang–Xu side by side)

Read on arXiv (cache copies, `pdftotext -layout`): the survey 2001.04247v1 (the atlas's `IsaksenWangXu2020PNAS`), Table 1
(pp. 3–5), and the paper 2001.04511v3 (`IsaksenWangXu2023`), Table 1 (printed pp. 5–7) and §1.2 (p. 5). Rows 20–90 compared
column by column (2-primary $v_1$-torsion, odd-primary $v_1$-torsion, $v_1$-periodic part). They differ in seven rows:

| Stem | 2020 survey (v1) | 2023 paper (v3) | In the atlas |
|---|---|---|---|
| 40 | $2^3\cdot4$ | $2^4\cdot4$ | the survey's value; open Dissent entry `iwx_stem_40_two_versions` |
| 70 | $2^5\cdot4^2$ or $2^6\cdot4$ | $2^5\cdot4^2$ | open, after Burklund–Isaksen–Xu 2024, which revise the stem |
| 71 | $2^6\cdot4\cdot8$ or $2^5\cdot4\cdot8$ | $2^6\cdot4\cdot8$ | open, as for 70 |
| 84 | $2^6$ or $2^5$ or $2^4\cdot4$ | $2^6$ or $2^5$ | open, three alternatives (the survey's) |
| 85 | three alternatives | the same three and $2^7\cdot4$ | open, now four; open Dissent entry `iwx_stem_85_alternatives` |
| 86 | four alternatives | $2^4\cdot8^2$ or $2^2\cdot4\cdot8^2$ | open, the survey's four |
| 87 | $2^8$ or $2^7$ or $2^6\cdot4$ or $2^5\cdot4$ | $2^5\cdot4$ | open, the survey's four |

Rows 82 and 83 differ as well, but the atlas already has the values of Burklund–Isaksen–Xu 2024, which agree with the 2023
paper. Not changed: stems 84, 86 and 87 (the 2023 table narrows them, and in 87 it determines the group). The published PNAS
text was not read.

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Hill–Hopkins–Ravenel 2009, Theorem 1.1; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | HillHopkinsRavenel2016, arXiv:0908.3724v4 | Theorem 1.1 and the paragraph after it, p. 2 (rendered page) |
  "the Kervaire invariant elements θ_j do not exist for j ≥ 7"; "possibly 126" | kervaire_invariant_problem (history step)

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Li–Shi–Wang–Xu, Conjecture 1.7; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | LiShiWangXu2017, arXiv:1707.03438v2 | Conjecture 1.7 and the paragraph before it, p. 5 (rendered page) |
  "only finitely many elements survive to the E∞-page"; Doomsday refuted by Mahowald in 1977; Minami 1995 |
  minami_new_doomsday_conjecture
- 2026-12-06 | BurklundXu2023, arXiv:2302.11869v3 | Theorem 1.11 (p. 3), Recollection 1.17, Conjecture 1.20, the paragraph
  after it and Remark 1.21 (p. 4) (rendered pages) | "On the Adams 3-line and above, Conjecture 1.20 remains open." |
  minami_new_doomsday_conjecture
- 2026-12-06 | HillHopkinsRavenel2016, arXiv:0908.3724v4 | Theorem 1.1, p. 2 (rendered page) | h_j² does not survive for
  j ≥ 7 | minami_new_doomsday_conjecture (history step)

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Serre 1953, Ch. IV; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | Serre1953, JSTOR scan (sha256 a66c570ec4e7) | Ch. IV, Proposition 5 and the Remark after it (pp. 281–282)
  (rendered pages) | for n even and u ∈ π_{2n−1}(S_n) of Hopf invariant q ≠ 0, ψ_u: π_{i−1}(S_{n−1}) + π_i(S_{2n−1}) → π_i(S_n)
  is a C-isomorphism onto, C = finite groups of order dividing a power of q; proof for n ≥ 4, n = 2 by the Remark |
  serre_odd_primes_even_and_odd_spheres, hopf_splitting_s4_s8
- 2026-12-06 | Serre1953, same scan | Ch. IV, Corollaries 1, 2 to Proposition 5 and Proposition 6 with its proof (p. 282)
  (rendered page) | Cor. 1: Hopf invariant 1 gives an isomorphism, E injective; Cor. 2: n even, C = finite 2-groups;
  u = [ι_{n+1}, ι_{n+1}] has Hopf invariant 2 | serre_odd_primes_even_and_odd_spheres, hopf_splitting_s4_s8
- 2026-12-06 | Serre1953, same scan | Ch. IV, Proposition 3 and Corollaries 1, 2 (p. 279) (rendered page) | the first
  form: π_i(S_n), n even, C-isomorphic to π_{i−1}(S_{n−1}) + π_i(S_{2n−1}), C = finite 2-groups; p-components for p ≠ 2 |
  serre_odd_primes_even_and_odd_spheres
- 2026-12-06 | Serre1953, same scan | Ch. IV, Proposition 4, its Corollary and the Remark (p. 280) (rendered page) |
  "Les p-composants de π_i(S_n) et de π_{i−n+3}(S_3) sont isomorphes" for n odd ≥ 3, i < n + 4p − 6;
  E² C-injective for i < r, C-onto for i ≤ r, r = p(n+1) − 3 | serre_odd_primes_even_and_odd_spheres

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Cohen 1966, the class ρ in stem 57; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | Cohen1966, scan of the MIT thesis (sha256 af0a268c37a7) | Theorem 4, thesis pp. 68–69 (rendered pages,
  PDF pp. 69–70) | "there is an indecomposable element rho in pi_57(S) of order 3 and rho alpha_1 != 0" (paraphrase of
  the last sentence of Theorem 4) | `cohen_1966_three_primary_stems_33_34`
- 2026-12-06 | Ravenel2003, author's PDF of the 2nd edition | Appendix 3, Table A3.4 and its footnote, p. 369 (rendered
  page, PDF p. 382) | 3-primary stable homotopy excluding im J: entries at stems 55 and 62, none at 33, 34, 56–61; all of
  order 3 unless said | `cohen_1966_three_primary_stems_33_34` (resolution.by)
- 2026-12-06 | Ravenel2003 | Appendix 3, p. 366 (text layer checked; the page was read for
  `ravenel_three_primary_stems_91_106` on 2026-12-04) | the omitted v1-periodic summand at p = 3 is Z/(3^{m+1}) in stem
  4t − 1 only | same item

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Toda 1965, Section 7; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | Toda1965, journal scan (local copy 1250524559.pdf, sha256 5264a83fc79b) | Theorem 7.1, p. 132 (rendered
  page, PDF p. 46) | p-primary pi_{2m-1+k}(S^{2m-1}:p) = Z_p for k = 2r(p-1)-1, 1 <= r <= p-1, m >= 2; Z_p for
  k = 2r(p-1)-2, p > r >= m >= 2; 0 otherwise for k < 2p(p-1)-2; Z_{p^2}/Z_p at k = 2p(p-1)-2, -1 | agrees with the atlas
  in every cell of the window (see notes); no item (the atlas has these cells from Toda 1962 and Toda 1966)
- 2026-12-06 | Toda1965 | Theorem 7.2, pp. 133–134 (rendered pages) | p > r >= 2: the p-primary groups for
  2p(p-1) <= k < 4p(p-1)-5 | agrees with the atlas (p = 3, k = 12–19; p = 5, k = 40–42)
- 2026-12-06 | Toda1965 | Theorem 7.6 (i)–(iii), pp. 138–139 (rendered pages) | 3-primary groups of S^{2m-1} for
  20 <= k <= 32 | agrees with `toda_1966_3_primary_stems_20_32` except (m, k) = (3, 30) and (2, 32):
  `toda_1965_1966_three_primary_stem_30_32`
- 2026-12-06 | Toda1965 | proof of Theorem 7.6, pp. 140–141 (rendered pages) | "the result pi^5_35 = Z3+Z3 follows";
  "The result pi^3_35 = Z3 is verified from an exact sequence" (Toda's notation pi^n_i = pi_i(S^n:3)) | same erratum
- 2026-12-06 | Toda1966 | (11.9), p. 240 (rendered page, 300 dpi) | U_1(m, 2r(p-1)-2) excludes r - m = p^2 - p; the
  p_*Q^{m+1}(beta_1^r beta_s) clause excludes m = 1, r = 0, s >= 2; the Z_p + Z_p clause needs 1 <= m < p-1 | same erratum

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Ormsby–Østvær, stable π₁ of low-dimensional fields; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | OrmsbyOstvaer2014, arXiv:1310.2970v2 | Theorem 7.1, last case, p. 23 (rendered page) | "If k is low-dimensional with p = 2, then π1S[1/2] ≅ K^M_2(k)/3, consisting of K^MW_2(k)-multiples of ν" | motivic_stable_pi_1_0_low_dim_char2
- 2026-12-06 | OrmsbyOstvaer2014, arXiv:1310.2970v2 | Theorem 5.13, p. 20 (rendered page) | "Over a 2-low-dimensional field k, π1S∧2 fits into a short exact sequence 0 → K^M_2(k)/8 → π1S∧2 → k^M_1(k) ⊕ Z/2 → 0" | motivic_stable_pi_1_0_low_dim_2_complete
- 2026-12-06 | OrmsbyOstvaer2014, arXiv:1310.2970v2 | Theorems 4.1, 4.2, p. 13 (rendered page) | "If k is 3-low-dimensional, then π1S∧3 ≅ K^M_2(k)/3"; π1S∧ℓ = 0 for ℓ > 3 | motivic_stable_pi_1_0_low_dim_3_complete
- 2026-12-06 | OrmsbyOstvaer2014, arXiv:1310.2970v2 | Lemma 6.3, Proposition 6.5, p. 22 (rendered page) | "If k is nonreal, then πm+nαSQ = 0 vanishes in the same range as πm+nαMQ stated in Lemma 6.3" | oo_rational_vanishing_nonreal
- 2026-12-06 | OrmsbyOstvaer2014, arXiv:1310.2970v2 | Main Theorem p. 3, Theorem 7.1 p. 23 (rendered pages); Rondigs2019Moore v1 p. 5 after (2.3) | OO: "In general, the sequence does not split"; Röndigs: "(2.3) splits as a sequence of abelian groups, but not as a sequence of K^MW_0-modules" | motivic_stable_pi_1_0_low_dim (statement sentence)

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Ormsby 2011, p-adic fields, Theorem 5.13; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | Ormsby2011Padic, arXiv:1002.5007v2 | Theorem 5.13 and proof, p. 18 (rendered page) | "The algebra Γ survives to E∞ of the motivic Adams-Novikov spectral sequence and represents a copy of (HZ2)★ in π★1^2"; Γ in filtration 0 | ormsby_padic_hz_quotient
- 2026-12-06 | Ormsby2011Padic, arXiv:1002.5007v2 | Theorem 5.8, p. 16 (rendered page) | π★BPGL⟨0⟩^2: Z/w_i in dimension (i−1)(1−α)−εα, i ≥ 1, ε = 1, 2; w_i = 2^a (i odd), 2^{λ−1+ν(i)} (i even), a = ν2(q−1), λ = ν2(q²−1) | ormsby_padic_hz_quotient
- 2026-12-06 | Ormsby2011Padic, arXiv:1002.5007v2 | Theorem 5.12, p. 17; p. 1; p. 2 (rendered pages) | E2 of the motivic ANSS is topE2^s ⊗ Γ ⊕ Tor1(topE2^{s+1}, Γ), Γ := π★BPGL⟨0⟩^2 = π★HZ2; "over a p-adic field, p > 2"; S^{m+nα} = (S¹)^∧m ∧ (A¹∖0)^∧n | ormsby_padic_hz_quotient, Ormsby2011Padic

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Asok–Fasel, the KO-degree map; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | AsokFasel2017KOdegree, arXiv:1403.4588v2 | Theorem 5, p. 4 (rendered page) | "The morphism Ψ_{n,n,j} is an
  epimorphism for j ≥ n − 3 or j = 0 and n ≤ 3, i.e., the homomorphism π_n(A^n∖0) → GW^n_{n+1} becomes an epimorphism
  after (n − 3)-fold contraction" | af_ko_degree_onto_punctured
- 2026-12-06 | AsokFasel2017KOdegree, arXiv:1403.4588v2 | §4.4, Theorem 4.4.1 and the display after Remark 4.4.2, p. 33
  (rendered page) | "π_{i,j}(X) := π_i(RΩ^j_{G_m} X) = π_i(X)_{−j}"; "Ψ_{n,n,j} : π_{n,j}(A^n∖0) ≅ π_n(Q_{2n−1}) →
  π_{n,j}(Ω^{−n}_{P¹}O) ≅ GW^{n−j}_{n+1−j}" | af_ko_degree_onto_punctured (index translation)
- 2026-12-06 | AsokFasel2017KOdegree, arXiv:1403.4588v2 | Theorem 4.4.5, Examples 4.4.3–4.4.4, p. 34 (rendered page) |
  "(Ψ_{n,n})_{3−n} : π_{n,n−3}(A^n∖0) → (GW^n_{n+1})_{3−n} ≅ GW^3_4 is surjective" (n ≥ 4); n = 2, 3 are AF14b Thm 3.3,
  AF15b Prop 4.2.2 | af_ko_degree_onto_punctured
- 2026-12-06 | AsokFasel2017KOdegree, arXiv:1403.4588v2 | Corollary 6 and the display before it, p. 4 (rendered page) |
  "For j ≤ 3, there are epimorphisms π^{sA¹}_{1,j}(S^0_k) → GW^{−j}_{1−j}", with π^{sA¹}_{1,j}(S^0_k) = colim_n
  π_{n+1,n+j}(P^{1∧n}) | af_ko_degree_onto_first_stem (range narrowed, see note 2)
- 2026-12-06 | AsokFasel2017KOdegree, arXiv:1403.4588v2 | Notation/Conventions and footnote 1, p. 5 (rendered page) |
  "Throughout the paper k will be a field having characteristic unequal to 2"; footnote: a cautious reader may assume k
  infinite and perfect | base of both families

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Asok–Bachmann–Hopkins, Theorem 7.2.1; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | AsokBachmannHopkins2023, arXiv:2306.04631v3 | Theorem 7.2.1, p. 70 (rendered page) | char 0, d ≥ 4:
  0 → K^M_{d+2−j}/24 → π_{d+j,j}(S^{2d−1,d}) → GW^{d−j}_{d+1−j}, "which is an isomorphism if j ≥ d − 3" |
  abh_first_stem_punctured_low.
- 2026-12-06 | ABH, v3 | proof of Theorem 7.1.1, p. 69 (rendered page) | the maps π_{d+j,j}(S^{2d−1,d}) → GW^{d−j}_{d+1−j}
  are epimorphisms for j ≥ d − 3 [AF17, Thm 5], "though are not known to be so for smaller j" | same.

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Heller–Ormsby, Proposition 3.10; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | HellerOrmsby2018, arXiv:1701.09099v1 | Proposition 3.10 and its proof, p. 6 (rendered page) | the map
  π^R_{m+nα}((S_R)^_p) → π^{C2}_{m+nσ}((S_{C2})^_p) is an injection if m = ⌊p/(p−1)·n − (4p−2)/(p−1)⌋ and an isomorphism
  if m ≥ ⌊p/(p−1)·n − (4p−2)/(p−1)⌋ + 1; no condition on n; for p = 2 it is Dugger–Isaksen | heller_ormsby_p_complete_iso_3,
  _5, _7, heller_ormsby_p_complete_inj_3, _5, _7.
- 2026-12-06 | HellerOrmsby2018, v1 | Theorem 3.8, p. 6 (rendered page) | the same range for (p,η)-complete stems | same
  (input of the proof; not entered separately).

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Wickelgren–Williams survey, §3.1; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | WickelgrenWilliams2020, arXiv:1902.08857v1 | §3.1, equation (5) and the paragraph after it, p. 14
  (rendered page) | "When j = m, the identity map generates both source and target, and one has an isomorphism
  Z = GW(C) → Z = π_{n+m}(S^{n+m})" (n ≥ 2, j ≥ 1) | complex_realization_morel_diagonal
- 2026-12-06 | WickelgrenWilliams2020, arXiv:1902.08857v1 | same paragraph, p. 14 (rendered page) | for j < m,
  K^MW_{j−m}(C) = W(C) has the single nontrivial class η^{m−j} (printed "η^{j−m}") and the image of (5) is generated by
  η_top^{m−j} | complex_realization_morel_eta_eta2 (unverified: combined with the classical groups)

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Bachmann 2018, Corollary 38; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | Bachmann2018, arXiv:1608.08855v3 | Corollary 38, p. 22 (rendered page) | "Let E ∈ SH(R). Then
  π_i(E)(R)[ρ^{-1}] = π_i(RE)", R any of the canonically isomorphic real realisations (Props 36, 37, p. 21-22) |
  map real_stable.
- 2026-12-06 | Bachmann2018, v3 | Introduction, p. 2 (rendered page) | "π_i(E)_n(R) = [1[i], E ∧ G_m^{∧n}]", with
  ρ: π_i(E)_n(R) → π_i(E)_{n+1}(R), and π_i(R_R E) = colim_n π_i(E)_n(R) | map real_stable (indexing).

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Behrens–Shah, Theorems 1.2 and 7.4; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | BehrensShah2020, arXiv:1908.08378v3 | Theorem 7.4, p. 27 (rendered page, 400 dpi) | outside j−1 ≤ i ≤ 2j,
  (π^{C2}_{i,j})_{a-tors} ≅ (π^{C2}_{i,j+2^{γ(i−1)}})_{a-tors}, γ(m) = #{0 < k ≤ m : k ≡ 0,1,2,4 mod 8}; 2-complete
  (p. 26) | erratum behrens_shah_thm_7_4_period.
- 2026-12-06 | Iriye1982 (journal scan) | Table 2, p. 743 (rendered page) | λ^S_{p,q} for 0 ≤ p+q ≤ 13 by q mod 8; rows 0–3
  read: ∞,2,∞,2,…; 0,2²,2,4,0,2²,2,4; 0,2,2²,8,0,2,2²,8; 2,12,2,24+8,2,12,2²,16+12 | erratum (the counterexamples).
- 2026-12-06 | Landweber1969 (JSTOR scan) | Theorem 2.4 (p. 127), Proposition 6.1 and the paragraph before it (p. 135),
  rendered | λ^S_{p,q} ≅ Ω^p_{p+q}; Ω^{p,m}_n ≅ Ω^{p+a_m,m}_n; Ω^{p,m}_n → Ω^p_n "epic if m ≥ n and isomorphisms if
  m > n" | erratum (the source Behrens–Shah cite).
- 2026-12-06 | BehrensShah2020, v3 | Theorem 1.2, p. 3, and the bigrading S^{i,j} (topological degree i, weight j),
  p. 2 (rendered pages) | Be_R: π^R_{i,j}X[ρ^{-1}] ≅ π_{i−j}Be_R(X) for all X ∈ SH(R) (Bachmann) | map real_stable.

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Asok–Wickelgren–Williams, Theorem 4.4.1; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | AsokWickelgrenWilliams2017, arXiv:1507.05152v2 | Theorem 4.4.1 and proof, pp. 38–39 (rendered pages) |
  for k perfect, p > 1, q ≥ 1, HP: K^MW_{2q} = π_{2p+2}J((S^{p+1+qα})^∧2) → π_{2p}J((S^{p+qα})^∧2) = K^MW_{2q} "is
  given by 1 − (−1)^p ε^q", i.e. 0, 2, h, 1 + ε for (p,q) even/even, odd/even, even/odd, odd/odd; ε = −⟨−1⟩ (p. 38) |
  technique motivic_ehp.
- 2026-12-06 | AWW, v2 | Theorem 2, p. 3 (rendered page) | the same element written ⟨1⟩ + (−1)^{p+1+q}⟨−1⟩^q ∈ GW(k);
  equal to 1 − (−1)^p ε^q since ε^q = (−1)^q⟨−1⟩^q | same.
- 2026-12-06 | AWW, v2 | Theorem 5.2.9 and the following paragraph, p. 51 (rendered page) | (ν_n)_*: K^M_{n+2}/24 →
  π_{n+1}(S^{n+nα}) non-trivial, n ≥ 4; the composite K^MW_{n+2} → π_{n+1}(S^{n+nα}) → GW^n_{n+1} is trivial; section
  heading "On the structure of π_{n+1}(S^{n−1+nα})" | erratum aww_conjecture_5_2_10_subscript (evidence, not resolution).

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Bachmann 2022, §1.2; Bachmann–Hopkins §1.8; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | Bachmann2022Strictly, arXiv:2111.02320v2 | §1.2 Background, p. 2 (rendered page) | "π_{2w−s,w}((1_{F_p})^∧_p)
  ≃ Ext^{s,2w}_{MU_*MU}(MU_*)^∧_p"; "K^M_n is placed in bidegree (−n,−n) ... L_{2n} is placed in bidegree (2n,n)";
  "π_{*,0}((1_{F_p})^∧_p) ≃ Z_p for * = 0, 0 else"; all "Assuming the equivalence in SH(F_p)" MGL/(p,t_1,t_2,…) → HZ/p |
  `beyond_characteristic_p_at_p`
- 2026-12-06 | BachmannHopkins2026Characteristic, arXiv:2611.02320v1 | §1.8 Notation, p. 6 (rendered page) | "S^{a,b} ... The
  motivic sphere of bidegree (a,b) ... Ω^{1,1} = Ω_{G_m} and Ω^{2,1} = Ω_{P^1}"; Theorem 7.6, p. 58: "π_{2*,*}MGL ≃ L_*" |
  `beyond_characteristic_p_at_p`

## Log, 2026-12-06 (Claude, verifier of the literature campaign: Bachmann, η-periodic over Dedekind domains; applied 2026-12-07)

Read on the rendered pages by the campaign's verifier (claude-opus), drafted as a proposal, applied on Konrad's word
(2026-12-07, "Include as suggested").

- 2026-12-06 | Bachmann2022Dedekind, arXiv:2006.02086v3 | Proposition 5.2, p. 11 (rendered page) | S essentially smooth
  over a Dedekind scheme (2 invertible, §5): π_*(1_S[η^{-1}]) ≅ W (* = 0); W[1/2]⊗π^s_* ⊕ coker(8n: W_(2) → W_(2))
  (* = 4n−1 > 0); W[1/2]⊗π^s_* ⊕ ker(8n: W_(2) → W_(2)) (* = 4n > 0); W[1/2]⊗π^s_* (else) | beyond_eta_periodic_z_half
- 2026-12-06 | Bachmann2022Dedekind, arXiv:2006.02086v3 | Example 5.4 (pp. 11–12) and Remark 5.5 (p. 12), rendered
  pages | π_*(1_{Z[1/2]}[η^{-1}]): W(Z[1/2]) at 0, π^s_*[1/2] ⊕ coker / ker of 8n on W(Z[1/2])_(2) at 4n−1 / 4n,
  π^s_*[1/2] else; "W(Z[1/2]) ≃ Z[g]/(g², 2g)", g = ⟨2⟩ − 1 | beyond_eta_periodic_z_half
- 2026-12-07 | AsokFasel2017KOdegree, arXiv:1403.4588v2 | Corollary 6, Theorem 5 and the display between them, p. 4;
  Remark 4.4.6, p. 34 (rendered pages) | Cor. 6 printed "For j ≤ 3"; Thm 5: Ψ_{n,n,j} onto for j ≥ n − 3; stable group
  colim_n π_{n+1,n+j}(P^{1∧n}); Rem. 4.4.6: (ψ_{n,n})_{−i} believed not onto for n ≥ 4, i ≤ n − 4 |
  asok_fasel_2017_corollary_6_range (Didn't understand)
- 2026-12-07 | AsokBachmannHopkins2023, arXiv:2306.04631v3 | Theorem 7.2.2(1)–(2), p. 70, and proof, p. 71 (rendered pages,
  verifier) | (1) printed "For any d ≥ 0": π_{4+r,r}(S^{3+d,d}) ≅ π_{d+r,r}(S^{2d−1,d}), proof by the simplicial EHP
  sequence; fails as written for d ≤ 3 against pi_8_5_of_s_5_3, afw_pi_9_5_of_s_6_3 and part (2) |
  abh_2023_thm_7_2_2_range (Didn't understand)
- 2026-12-08 | AsokBachmannHopkins2023, arXiv:2306.04631v3 (the literature cache's PDF, sha256 d4bd95572c7e2c35) |
  Theorems 7.2.1 and 7.2.2, the proof of 7.2.2 and Remark 7.2.3 (pp. 70–71), rendered at 110 dpi | re-reading for the
  TODO item "ABH Thm 7.2.2(1)–(2)" (decision D21): as logged on 2026-12-07 (7.2.2(1) "For any d ≥ 0", (2) "For any
  d ≥ 1" with K^MW_{2d−r}/h^{(1+(−1)^{d+1})/2}, (3) "for any d ≥ 2", proof of (3) from (1) and Theorem 7.2.1, which needs
  d ≥ 4); Remark 7.2.3: "In a range, depending on r", the cokernel of (2) is K^MW_{2d−r}/h^{…} itself, "we do not make
  this precise" | nothing new entered: abh_s3_first_stem_desuspends, abh_s2_first_stem_odd, abh_s2_first_stem_even and
  the errata abh_2023_thm_7_2_2_range, abh_2023_thm_7_2_2_part_3_small_d, abh_2023_thm_7_2_2_part_2_even_d already
  hold what is clear and what is not; Remark 7.2.3 names no range, so it gives no cell
- 2026-12-07 | Toda1956, journal scan of J. Inst. Polytech. Osaka City Univ. Ser. A 7 (1956) (sha256 5975595e207e) |
  title page (p. 103) and Appendix, pp. 144–145 (rendered pages, 400 dpi crop of part ii), read by the verifier) |
  values "calculated … from the results of H. Cartan for the stable case"; part ii) prints Z_{pm}, Z_{pp−1}, Z_{pp} on
  one baseline; parts i), iii), iv) agree with toda_1962_unstable_tables and toda_1966_5_primary_stems_20_42, part ii)
  agrees under neither reading | reference Toda1956, toda_1956_appendix_ii (Didn't understand)
- 2026-12-07 | Ormsby2010Thesis, local copy (page images) and Ormsby2011Padic, arXiv:1002.5007v2 | thesis Theorems
  4.11–4.12 and Remark 4.18, pp. 50–52; article Theorem 5.13 and proof, p. 18 (rendered pages, verifier) | Γ = π★HZ_2
  permanent in filtration 0, "represents a copy" in π★1^_2; the proof shows permanence and not being hit, nothing on
  higher filtrations | reference Ormsby2010Thesis, ormsby_padic_copy_of_hz (Didn't understand)
- 2026-12-07 | Toda2003, scan with OCR layer (sha256 43f6d32f0313) | table 5.6, rows k=30 and k=32, printed p. 60
  (rendered page, PDF p. 67, 150 dpi and an enlarged crop) | k=30: an upper chain "• = • = … =<beta_1^3>" from n=5 to 15
  over a lower row of single dots at n=3..15; k=32: one dot at n=3 | pi_35(S^5:3) = Z/3+Z/3, pi_35(S^3:3) = Z/3, Part I's
  values; toda_1965_1966_three_primary_stem_30_32
- 2026-12-07 | Toda2003 | Theorem 5.2 (1) and (3), printed p. 51 (rendered page, PDF p. 58) | the mod A groups for
  28 <= k <= 35: (1) removable simple unstable element ab_2 at (n,k) = (3,32); (3) one k=30 chain from n=5 ending in
  <beta_1^3> | same erratum
- 2026-12-07 | Toda2003 | pp. 41 and 43 (text) | "make a computing diagram mod A" excluding the unstable alpha families;
  p. 2 (PDF 9): the table for k <= 45 "revives" Iterated Suspensions [38] and [39] | same erratum
- 2026-12-07 | Toda2003, scan with OCR layer (sha256 43f6d32f0313) | table 5.6, rows k = 3..55, printed pp. 60-61 (PDF
  67-68), 300 dpi renderings, every cell | the 3-primary groups of odd spheres n = 3..29 and the stable labels; rows
  43-55 transcribed, rows <= 42 compared (427 agree, 2 = the open erratum) | toda_2003_3_primary_stems_43_55,
  toda_1968_3_primary_stems_33_42
- 2026-12-07 | Toda2003 | table 6.5, rows 56-79, printed pp. 73-74 (PDF 80-81), 300 dpi, and a 600 dpi crop of row 69 |
  groups mod A; rows k = 0, 1 mod 4 transcribed; 76, 77 "not yet fixed" | toda_2003_3_primary_stems_56_73
- 2026-12-07 | Toda2003 | notation p. 2 (PDF 9), (4.3.4) and Prop. 4.7 pp. 40-41 (PDF 47-48), mod-A notation p. 43
  (PDF 50), stable list (5.1.1) p. 42 (PDF 49), rendered | A^{2m+1}_i nonzero only in stems rq-1, rq-2 (q = 4) | both new
  tables
- 2026-12-07 | Toda2003 | Theorems 5.3, 5.4, 6.1, 6.2, 6.3 (pp. 53-57, 63-64, 67-70; PDF 60-64, 70-71, 74-77), 300 dpi |
  the mod-A groups as simple + short-range + remaining parts; agree with the tables except the seven cells left out |
  both new tables (check)
- 2026-12-07 | Toda2003 | table 5.6 row 45 (p. 61) against Theorem 5.3 (p. 53); table 6.5 rows 64, 72, 73 (p. 73)
  against Theorems 6.2, 6.3 (pp. 67–70) (300 dpi renderings, verifier) | the seven cells where table and theorems
  disagree: (9,45), (7,64), (9,64), (23,72), (25,72), (31,72), (23,73) | toda_2003_cell_9_45, toda_2003_cells_7_9_64,
  toda_2003_stems_72_73_block (Didn't understand)
- 2026-12-07 | Whitehead1942Orthogonal and Whitehead1946Products, Ranicki scans (sha256 5e2c65b10ca6b54e and
  1af4fa6cc4c6c611) via OCR copies | 1942: Section 8, p. 144; 1946: Appendix, example 2, p. 474, and bibliography [12],
  p. 475 (page images at 300 dpi) | both state π_5(S^3) = 0 and attribute it to Pontrjagin (C. R. Acad. Sci. URSS 19
  (1938)); against Serre1953 Prop. 10 and Toda1962 Table I (Z/2) | references Whitehead1942Orthogonal,
  Whitehead1946Products, pontryagin_pi_5_s_3_zero (error, resolved)
- 2026-12-07 | AsokBachmannHopkins2023 (arXiv 2306.04631v3) | Theorems 7.2.1, 7.2.2 (p. 70) and the proof of 7.2.2
  (p. 71), rendered at 130 dpi | 7.2.1: "short exact sequence of the form" with no zero on the right, "which is an
  isomorphism if j >= d - 3", d >= 4, char 0; 7.2.2(3): d >= 2, right map "surjective for r >= d - 3", proof by point (1)
  and 7.2.1 | abh_2023_thm_7_2_1_isomorphism_clause, abh_2023_thm_7_2_2_part_3_small_d (Didn't understand);
  verification note of abh_first_stem_punctured (from a review question of 2026-12-06)
- 2026-12-07 | Bredon1967, journal scan `new-in-2026-part2/bredon67.pdf` | p. 271 (PDF p. 3), 150 dpi | 0 -> Z_16 ->
  pi_{8,8} -> 16 pi_0 -> Z_2, below Z_2 + Z_2 for n = 7; groups for n <= 8 "with a few ambiguities"; against
  ArakiIriye1982 Thm 15.26 iv) (read for araki_iriye_more_stems) | bredon_1967_kernel_at_8_8 (disagreement, resolved)
- 2026-12-07 | Morel ms (library, 2012-02-24), Morel 2002 preprint (library), Druzhinin 1809.00087v6, Bachmann–Hopkins
  2005.06778v4, Hogadi–Kulkarni 1612.09393v3, rendered (verifier) | Morel ms p. 2 (k perfect throughout), p. 11 fn. 2
  (finite k by Gabber), p. 16 Cor. 25; Morel 2002 p. 9 (char != 2); Druzhinin Thm 5.8 (p. 9); BH Thm 8.1 (p. 48); HK
  Thm 1.1 (p. 1) | the bases of hopf_iso, pi_3_2_of_s_2_1, morel_stable_zero_line, the eta-periodic stems 4n-1: covered
  by the sources (review questions of 2026-12-06); no change
- 2026-12-07 | Hatcher2002, the literature cache's `refs/hatcher_at.pdf` (sha256 bebb3032bf9021b9) | Corollary 4.9
  (§4.1) | "π_n(S^k) = 0 for n < k" | classical_stable_vanishing (π^s_k = 0 for k < 0, its colimit; UX review
  2026-12-07)
- 2026-12-07 | WhiteheadJHC1945Stiefel, publisher's scan `new-in-2026-part5/` (sha256 dee5a0ede0ae8dd1); Paechter1956,
  the literature cache's `library-cuts/paechter-1956-59-parts-I-V.pdf` (sha256 0e9dd7ce8c13a78f) | Whitehead p. 259
  with footnote ‡ and p. 272 (Theorem 11), 150 dpi; Paechter p. 249, 200 dpi | Whitehead: "(k-1^{k+1}) = 0 if k > 3",
  citing Pontrjagin (Oslo 1936) and Freudenthal, "I have not seen a proof"; Theorem 11, column m = 1: 0; Paechter,
  footnote †: J. H. C. Whitehead's p = 2 used "the erroneous announcement by Pontrjagin", table (c) m = 1: Z_2 |
  pontryagin_pi_5_s_3_zero (third source, widened; resolution by Paechter1956)
- 2026-12-07 | Hopkins2002ICM, the literature cache's `pdf/math_0212397v1.pdf` (sha256 e50925e0a8415928) | p. 285; Proposition
  4.6 (p. 292) and the table of π_* tmf (p. 293); §5.2 (pp. 295–296); §5.3 (p. 296); Theorem 5.10 (p. 297); §6 (p. 302) |
  the e-invariant onto Z/d_n; π_3 tmf = Z/24 with ν; ν as a class of order 12 extended; θ_L in Z[c_4, c_6, Δ], c_4 =
  1 + 240 Σ σ_3(n)q^n; Borcherds' theorem; G_{2k} after Serre | notes e8_and_240, tmf_and_24 (new; UX review 2026-12-07)
- 2026-12-07 | Hesselholt2008Whitehead, `pdf/0710.2823v4.pdf` (sha256 0538ac52810ec0f2); KolderupRondigsOstvaer2025,
  `pdf/2509.16404v1.pdf` (sha256 2a3c812e4c91fd60) | Hesselholt §6, p. 26; KRØ Lemma 10.7 with its proof, pp. 42–43 |
  a generator λ of K_3(Z) with 2λ = ν (2-adic in §6); the order 48 from K_3(Z) ≅ Z/48, citing Lee–Szczarba |
  note k3_of_the_integers (new; Lee–Szczarba 1976 not read, second hand)
- 2026-12-07 | AnanyevskiyElmantoRondigsYakerson2023, published version (J. Topol. 18 (2), e70026, open-access HTML
  on the publisher's site) | Theorem A.2, its proof (case e != 2), notation table | Theorem A.2: pi_{s+(w)} 1[1/e] is
  N-torsion, N depending only on s and w; proof: eta-arithmetic square; Sigma_t the (G_m,1)-suspension; all as in v2 |
  reference record of AnanyevskiyElmantoRondigsYakerson2023 (published version; locators unchanged)
- 2026-12-07 | Ormsby2026Pi0 (arXiv 2610.29065v1, the literature cache's `pdf/2610.29065v1.pdf`) | Theorem 1.2 (p. 2),
  130 dpi | k infinite perfect, char k != 2: the Pontryagin–Thom map A^u(Gamma_k) -> pi_0(S_k)(k) is a surjective ring
  map with kernel ker(d), hence pi_0(S_k)(k) = GW(k); "does not use Morel's computation of pi_0" | morel_stable_zero_line
  (confirming citation, w = 0; Konrad's request)
- 2026-12-07 | Behrens2012SE2 (arXiv 1002.0807v4), Beaudry2017AlphaFamily (arXiv 1712.09083v1), the literature cache's
  PDFs | Behrens pp. 1–2 (introduction); Beaudry p. 3 (Theorem) and p. 17 (Corollary 4.17), 110 dpi | the chromatic
  tower and spectral sequence pi_k M_n S => pi_k S_(p), pi_*S_E(1) the image of J, the beta family H^0(M_0^2), SY95
  corrected; at p = 2 the alpha family in pi_*S maps non-trivially to pi_*S_K(2) | beyond_k2_local_sphere (new; Konrad's
  request, relayed 2026-12-07)
- 2026-12-07 | BelmontShimomura2022 (arXiv 2109.01059v2, the literature cache's PDF); BehrensHillHopkinsMahowald2020
  (arXiv 1708.06854v4) | Belmont–Shimomura p. 1 ((1.1)) and p. 2 (Theorem 5.1), 110 dpi; BHHM Tables 1 and 2 (pp. 44–45),
  120 dpi | at p = 3, beta_{9t+9/j} for j = 1..8 are permanent cycles in the ANSS; (1.1): the beta_{9/j}, j <= 8, survive
  and have order 3; BHHM list no 3-primary element at 110, 114, 118, 122, 126 (the 0 at 110/118/126 is the p = 5 column);
  stem 142 - 4j and filtration 2 the atlas's | classical_stable_pi_{110,114,118,122,126}_three_primary_beta_9_{8,7,6,5,4}
  (new; Konrad's word, 2026-12-07)
- 2026-12-07 | AsokBachmannHopkins2023, arXiv:2306.04631v3 (the literature cache's `pdf/2306.04631v3.pdf`) | Theorem
  7.2.2(1)–(3), p. 70 (rendered page, and a 250 dpi crop of the theorem: the text extraction garbles the indices); its
  proof and Remark 7.2.3, p. 71 | perfect k. (1) "For any d ≥ 0": π_{4+r,r}(S^{3+d,d}) ≅ π_{d+r,r}(S^{2d−1,d}); (2) for
  d ≥ 1 a short exact sequence 0 → coker(π_{6+r,r}(S^{4+d,d}) → K^MW_{2d−r}/h^{(1+(−1)^{d+1})/2}) → π_{3+r,r}(S^{2+d,d})
  → π_{4+r,r}(S^{3+d,d}) → 0; (3) char 0, d ≥ 2: 0 → K^M_{d+2−r}/24 → π_{4+r,r}(S^{3+d,d}) → GW^{d−r}_{d+1−r}, the right
  map onto for r ≥ d − 3. Proof: (1) from the simplicial EHP sequence (AWW Thm 3.2.1); (2) the same with the
  d_1-differential, 0 for d even, multiplication by h for d odd. Remark 7.2.3: in a range the cokernel is the whole
  K^MW_{2d−r}/h^{…}, the source groups being 0 | abh_s3_first_stem_desuspends (d ≥ 5: d = 4 is the identity, d ≤ 3 see
  abh_2023_thm_7_2_2_range), abh_s2_first_stem_odd, abh_s2_first_stem_even (unverified: printed /h^0 against the
  proof's differential 0), abh_first_stem_s3_low (the bound from (3) for r ≤ d − 4), erratum
  abh_2023_thm_7_2_2_part_2_even_d. All four families are open values with bounds: a theorem relating two cells, or a
  sequence with an undetermined map, computes neither cell, and an open value does not hide a value found elsewhere
- 2026-12-07 | RondigsSpitzweckOstvaer2019, arXiv:1604.00365v2 (the literature cache's PDF) | Theorem 5.5 and its proof
  (p. 57), Remark 5.8 and Example 5.9 (p. 58), rendered at 100 dpi; the introduction around (1.2) (p. 2) in the
  extracted text | char ≠ 2, (F, Λ) compatible: exact 0 → K^M_{2−n}⊗Λ/24 → π_{n+1,n}1_Λ → π_{n+1,n}f_0(KQ_Λ), the right
  map onto for n ≥ −4 (at n = −4 using H^{−1,2} = 0); Example 5.9: π_{−4,−5}1_Λ → π_{−4,−5}f_0(KQ)_Λ is never onto, the
  summand h^{0,5} ≅ Z/2 of the E^∞-page of f_0(KQ) is missed; Remark 5.8: the image is an extension of three motivic
  cohomology groups | rso_first_stem (range cut to −4 ≤ n ≤ 1: its extension by π_{n+1,n}f_0KQ was wrong at n = −5, a
  cell of the window), rso_first_stem_kq, abh_first_stem_s3_low, abh_first_stem_punctured_low, the verification note of
  erratum abh_2023_thm_7_2_1_isomorphism_clause (Theorem 5.5 names f_0KQ, not GW, so it does not settle that question)
- 2026-12-07 | RondigsSpitzweckOstvaer2024, arXiv:2103.17116v1 (the literature cache's PDF) | Theorem 1.1 (p. 3) and
  the last paragraph of §1 (p. 4), rendered at 110 and 100 dpi | char 0, every integer n: short exact
  0 → K^M_{2−n}(F)/24 → π_{n+1,n}1 → π_{n+1,n}kq → 0; computed on F-points, holding for the homotopy sheaves (strictly
  A¹-invariant) | rso_first_stem_kq (n ≤ −5), abh_first_stem_s3_low and abh_first_stem_punctured_low (bound notes).
  The atlas's step: the first stems of S^{3+d,d} (d ≥ 3) and S^{2d−1,d} (d ≥ 4) lie in the range of
  abh_p1_freudenthal_iso, so they are the stable π_{n+1,n}1, n = r − d resp. j − d; inside the stable window (n ≥ −5) the
  value arrives by transport: K^M_6/24 . π_{−3,−4}f_0KQ at n = −4, K^M_7/24 . π_{−4,−5}kq at n = −5
- 2026-12-07 | AsokBachmannHopkins2023, arXiv:2306.04631v3 (the literature cache's PDF) | Theorem 1 and Remark 2 (p. 3),
  2.1.10 (p. 8), Lemma 3.1.19 (p. 30), Theorem 6.3.1, Remark 6.3.2 and Theorem 6.3.3 (p. 67), proof of 6.3.3 (p. 68),
  rendered | re-reading for the TODO item "`freudenthal_range` rule": the same statements as in the log of 2026-12-04
  (lane E): char 0, X weakly S^{p,q}-cellular, p − q ≥ 2, q ≥ 2, the fibre of X → Ω^{2,1}Σ^{2,1}X (and of X → QX) is
  weakly S^{a,2q}-cellular, a = min(2p − 1, p + 2q − 1); without a weight hypothesis false (Z → GW) | map rules
  abh_p1_freudenthal_iso, abh_p1_freudenthal_edge, unchanged. The rule the TODO asked for was already in the data; the
  derivation (fibre (min(2s − 2, p − 2))-connected, iso for m ≤ min(s, w) − 2, onto at m = min(s, w) − 1) was redone and
  agrees; only SPEC §2.4, §10 M4, DEVELOPMENT_PLAN and the table row above still called it "not implemented"
- 2026-12-08 | AsokBachmannHopkins2023, arXiv:2306.04631v3 (the literature cache's PDF, sha256 d4bd95572c7e2c35) |
  Theorem 1 (p. 3), 2.1.10 (p. 8), Lemma 3.1.19 (p. 30), Theorems 6.3.1, 6.3.3 and Remark 6.3.2 (p. 67), rendered at
  100 dpi | as in the log of 2026-12-07: char 0, X ∈ O(S^{p,q}), p − q ≥ 2, q ≥ 2: fib(X → QX) ∈ O(S^{a,2q}),
  a = min(2p − 1, p + 2q − 1); X ∈ O(S^{p,q}) connected is (p − q − 1)-connected; π_i(Ω^{1,1}X) ≅ π_i(X)_{−1} |
  abh_rso_first_stem_stable_range (TODO item "ABH cells n ≤ −6", decision D10)
- 2026-12-08 | RondigsSpitzweckOstvaer2024, arXiv:2103.17116v1 (the literature cache's PDF, sha256 a946739342d7f4df) |
  Theorem 1.1 (p. 3) and the last paragraph of §1 (p. 4), rendered at 100 dpi | char 0, every integer n: short exact
  0 → K^M_{2−n}(F)/24 → π_{n+1,n}1 → π_{n+1,n}kq → 0; computed on F-points, holding for the homotopy sheaves |
  abh_rso_first_stem_stable_range. The atlas's step: for s, d ≥ 3 the first stem π_{s+1+r,r}(S^{s+d,d}) lies in the
  range of abh_p1_freudenthal_iso (Milnor–Witt stem 1 ≤ min(s, d) − 2), so it is π_{n+1,n}1 with n = r − d, and the
  composite gives K^M_{d+2−r}/24 . π_{r−d+1,r−d}kq; entered for r ≤ d − 6 (n ≤ −6, below the stable window), where
  the transport along stab_motivic does not reach. abh_first_stem_s3_low and abh_first_stem_punctured_low were cut
  to n = −5, −4, the cells the transport reaches
- 2026-12-07 | BachmannOstvaer2022, arXiv:2102.01618v2 (the literature cache's PDF) | proof of Theorem 5.3 (p. 18),
  rendered | presentations of GW of fields of characteristic ≠ 2 (citing Lam 1973, Theorem 4.1) give GW(R) ≃ Z ⊕ Z{⟨−1⟩},
  GW(C) ≃ Z, GW(F_q) ≃ Z ⊕ Z/2, the F_q being residue fields of O_F[1/2] (q odd); a non-square a can be −1 iff
  q ≡ 3 mod 4 | evaluations GW at R, GW at F_q (vocabularies.sheaves). Second-hand: Lam not read
- 2026-12-07 | Levine2013, arXiv:1201.0279v2 | Remarks 1.2 (p. 3), rendered | for k = R, GW(R) = Z ⊕ Z, by virtual rank
  and index | evaluation GW at R (second source)
- 2026-12-07 | WilsonOstvaer2017, arXiv:1601.06398v2 | proof of Theorem 1.3 (p. 3), rendered | n = 0 via Morel's
  π_0 = GW, "GW(F_q) ≅ Z ⊕ Z/2 as shown by Scharlau" (Ch. 2, 3.3, not read) | evaluation GW at F_q (second source)
- 2026-12-07 | BachmannHopkins2020EtaPeriodic, arXiv:2005.06778v4 | proof of Lemma 3.9(2) (p. 16), rendered | in passing:
  π_n(KO) ≃ W(R) ≃ Z if n ≡ 0 mod 4 | evaluation W at R. Second-hand: the original (Sylvester, Lam) not read
- 2026-12-07 | Kelly, arXiv:1608.02913v1 | Example 35 (p. 13), rendered | q odd: K^MW_0(F_q) ≅ Z ⊕ Z/2; K^MW_{−n}(F_q),
  n > 0, i.e. W(F_q), is Z/4 for q ≡ 3 mod 4 and Z/2[ε]/ε² for q ≡ 1 mod 4 (citing Lam 2005) | nothing entered: the
  base F_q (q odd) does not fix q mod 4, so W at F_q has no single value (TODO)
- 2026-12-07 | Morel2004Pi0, Konrad's DjVu scan of the NATO volume (SHA-256 310bda412cb8e2be…, DjVu pages 132, 133, 135 =
  printed pp. 252–253, 254, 258), rendered | §6.1 (p. 252): the P¹-stable Hopf map η: G_m → S⁰, an element of degree −1,
  is induced by the classical Hopf map A² − {0} → P¹ (A² − {0} ≅ (G_m∧G_m)[1], P¹ = G_m[1]); Remark 6.1.6(b) (p. 253):
  GW(k) ≅ K^MW_0(k), W(k) ≅ K^MW_i(k) for i < 0; Theorem 6.2.2 (p. 254): k perfect, char ≠ 2, GW(k) → [S⁰, S⁰]_{P¹} is
  an isomorphism of rings; Corollary 6.4.5(2) (p. 258): [S⁰, G_m^∧(−n)] ≅ W(k), S⁰[η⁻¹] never contractible, so η is not
  nilpotent | the stab_motivic implications of pi_3_2_of_s_2_1 (η ↦ η, nonzero) and pi_3_2_of_s_3_2_sections (identity
  ↦ 1 ∈ GW(k), nonzero), both qualified "characteristic ≠ 2"; they were `unknown`. The atlas's steps: Σ^∞ of the Hopf class
  is Morel's η (his definition), and Σ^∞ keeps identities. Not claimed: that the degree map is an isomorphism (both sides
  are GW(k), but no source read compares the two identifications). Also read in the text layer of Morel 2012 (ms),
  Introduction, Corollaries 24–25: the same stable groups, η "the (suspension of the) Hopf map"
- 2026-12-08 | Bachmann2021Zeroth, arXiv:2003.12021v3 (the literature cache's PDF, sha256 ad8fad90df95a14e) | Theorem
  1.1 and Example 1.2 (p. 2), title page (p. 1), rendered at 100 dpi | k perfect, n ≥ 3, n = 2 also allowed if
  char k = 0: the canonical map π_0Q_nX → π_0QX is an isomorphism for every X ∈ Spc(k)_* (Q_n = Ω^n_{P¹}Σ^n_{P¹},
  Q = colim Q_n); Example 1.2: "Morel's computations [Mor12, Corollary 6.43] imply that for X = S⁰, already
  π_0Q_2S⁰ ≃ GW ≃ π_0QS⁰", the paper's results reaching "only Q_3" | pi_3_2_of_s_3_2_sections (stab_motivic: iso at
  char0_field), erratum bachmann_2021_example_1_2_positive_characteristic (Didn't understand). The search of the TODO item
  (decision D16): the literature cache's text layer searched for "degree" with "stabiliz"/"suspension" and GW; also
  found, not comparing the maps: Brazelton et al. arXiv 1912.04788v2 §2.1 (defines the local degree through Σ^∞ and
  Morel's stable degree), Quick–Strand–Wilson arXiv 2011.04046v2 (Morel's degree an isomorphism for n ≥ 2, unstable only)
- 2026-12-08 | Morel2012, author's manuscript (the literature cache's `refs/morel_ms.pdf`, sha256 748029293918976f) |
  Introduction, Corollaries 24 and 25 and Remark 26 (ms p. 16), rendered at 100 dpi | Cor. 24: for n ≥ 2 the canonical
  morphism [A^n − {0}, A^n − {0}] ≅ [(P¹)^∧n, (P¹)^∧n] → K^MW_0(k) = GW(k) is an isomorphism; Cor. 25, introduced by
  "Our computations in Theorem 23 stabilize as follows": [S⁰, G_m^∧n]_SH(k) ≅ K^MW_n(k), the unstable and stable
  identifications not compared | pi_3_2_of_s_3_2_sections (stab_motivic: iso at char0_field). The atlas's steps: the
  first ≅ of Cor. 24 is the simplicial suspension (P¹)^∧2 ≃ Σ(A²∖0); its composite with Bachmann's Q_2 → Q is the
  stabilization of the cell
- 2026-12-07 | Toda1962, scan of the reprint (Konrad's copy, SHA-256 5d45d036e7f12a82, PDF pages 193–194 = printed
  pp. 186–187), rendered at 110 and 300 dpi | Chapter XIV, Table I (p. 186), row k = 8: n = 7 (2)³, n = 8 (2)⁴, n = 9
  (2)³, n = 10 (2)², stable (2)²; Table II (p. 187), row k = 18: n = 7 "24 + 2", n = 9 "24 + 2", n = 10 "24 + (2)²" |
  errata wu_table_pi_25_s_7 (π₂₅(S⁷) = Z/24 ⊕ Z/2) and wu_table_pi_17_s_9 (π₁₇(S⁹) = (Z/2)³), against the web table
  (reference WuSpheresTable), whose values come from the campaign's cross-check of 2026-12-04, not re-read here (no web
  access): both errata stay unverified for that side
- 2026-12-07 | Whitehead1950GHI, scan of Ann. of Math. 51 (the literature cache's `library-cuts/ranicki-whitehead-1950-a-
  generalization-of-the-hopf-invariant-ocr.pdf`, sha256 789dcbaab87500c7) | Introduction, p. 192, 110 dpi | the kernel of
  E_{2r−1} is cyclic; "In case r is odd, the kernel of E_{2r−1} is infinite cyclic; if r is even, it is either zero or
  cyclic of order two" (parities swapped against (3.49)) | reference note of Whitehead1950GHI (misprint)
- 2026-12-07 | Whitehead1950GHI, same scan | (3.49), p. 206; its proof, p. 228, 110 dpi | the kernel of E on
  π_{2r−1}(S^r) is cyclic, generated by [ι_r, ι_r]; r even: Hopf invariant ±2, infinite order; r odd: 2[ι_r, ι_r] = 0, and
  [ι_r, ι_r] = 0 iff π_{2r+1}(S^{r+1}) has an element of Hopf invariant 1; the proof has the same parities | reference
  note of Whitehead1950GHI
- 2026-12-07 | Whitehead1950GHI, same scan | Introduction, pp. 192–193; bibliography [11], p. 236, 110 dpi | Hopf [11]
  (Fund. Math. 25, 1935, 427–440) proposed the problem, proved Hopf invariant 0 for r odd, found invariant 2 for r even
  and invariant 1 for r = 2, 4, 8; for r ≡ 2 (mod 4), r > 2, no map with odd Hopf invariant; S^{4k+1} admits no
  continuous multiplication with two-sided identity for k > 0 | problem hopf_invariant_one (steps 1935, 1950)
- 2026-12-07 | Whitehead1950GHI, same scan | Section 9, title and first paragraph, p. 233, 110 dpi | "Proof of the
  non-existence of elements of π_{8k+3}(S^{4k+2}) with Hopf invariant 1", for k > 0, answering Hopf's question in the
  negative | problem hopf_invariant_one (step 1950)
- 2026-12-07 | Adams1958, scan of Bull. AMS (the literature cache's `pdf/local-c74e049233ae704e.pdf`, sha256
  c74e049233ae704e) | Theorem 1, p. 279; references, p. 282, 110 dpi | (a) S^{n−1} is not an H-space unless n = 2, 4, or 8;
  (b) no element of Hopf invariant one in π_{2n−1}(S^n) unless n = 2, 4, or 8; the theorem "results from reasonings with
  secondary cohomology operations", no proof in the note | problem hopf_invariant_one (step 1958), reference Adams1958
- 2026-12-07 | Adams1960, JSTOR scan of Ann. of Math. 72 (`pdf/local-b3e1450fa6e667aa.pdf`, sha256 b3e1450fa6e667aa) |
  Theorem 1.1.1 and the paragraph after it, p. 20, 110 dpi | unless n = 1, 2, 4 or 8: (a) S^{n−1} is not an H-space,
  (b) [ι_{n−1}, ι_{n−1}] ≠ 0 in π_{2n−3}(S^{n−1}), (c) no element of Hopf invariant one in π_{2n−1}(S^n), (d) Sq^n is zero
  on H^m(S^m ∪ E^{m+n}; Z_2); "classical" that the four are equivalent and false for n = 2, 4, 8 (complex numbers,
  quaternions, Cayley numbers); n = 1 "trivial and exceptional" | problem hopf_invariant_one (statement, step 1960)
- 2026-12-07 | Whitehead1942, JSTOR scan of Ann. of Math. 43 (the literature cache's `pdf/local-15c071bbb5fc3144.pdf`,
  sha256 15c071bbb5fc3144) | Theorem 4 and its proof, p. 638; Introduction and footnote 5, p. 634, 110 dpi | "But
  π_{n+3}(S^{n+1}) = 0 for n > 1⁵, and hence H_{2,n} maps π_2(R_n) on π_{n+3}(S^{n+1})"; Theorem 4: H_{m,n} maps π_m(R_n)
  onto π_{m+n+1}(S^{n+1}) for m = 1 and for m = 2, n > 1; footnote 5: Pontrjagin, C. R. Acad. Sci. URSS 19 (1938),
  147–149, 361–363 | erratum pontryagin_pi_5_s_3_zero (fourth source, widened), reference Whitehead1942
- 2026-12-07 | Whitehead1950Stem2, scan of Ann. of Math. 52 (`library-cuts/whitehead-1950-gww7-ocr.pdf`, sha256
  82d7d736730c189b) | first paragraph and footnote 1, p. 245, 110 dpi | π_{n+2}(S^n) is cyclic of order two for all n ≥ 2,
  "This contradicts a result announced by Pontrjagin in 1938"; footnote 1: obtained also by Pontrjagin, C. R. Acad. Sci.
  URSS 70 (1950), 957–959, by an entirely different proof | erratum pontryagin_pi_5_s_3_zero (resolution)
- 2026-12-07 | WhiteheadG1953, JSTOR scan of Ann. of Math. 57 (the literature cache's `pdf/local-590d879344355659.pdf`,
  sha256 590d879344355659) | §1 Introduction, p. 209, 110 dpi | Freudenthal proved E onto for q ≤ 2n − 1, iso for
  q < 2n − 1, determined the image of E for q = 2n and had partial results on the kernel for q = 2n − 1, completed in
  Whitehead's [2] | reference WhiteheadG1953; map rules freudenthal_iso, freudenthal_edge (Freudenthal 1938 commit)
- 2026-12-07 | WhiteheadG1953, same scan | Theorem 1 with the definitions of H′ and P, p. 211, 110 dpi | the sequence
  π_{3n−2}(S^n) → … → π_q(S^n) −E→ π_{q+1}(S^{n+1}) −H′→ π_{q−1}(S^{2n−1}) −P→ π_{q−1}(S^n) → … is exact; E²∘H′ = H
  (Whitehead's Hopf homomorphism, q ≤ 3n − 2), P(α) = [ι_n, ι_n]∘α | technique ehp_spectral_sequence (summary)
- 2026-12-07 | WhiteheadG1953, same scan | §2 after Theorem 4, p. 212, 110 dpi | from Theorem 1: E onto for q < 2n, an
  isomorphism for q < 2n − 1; E(π_{2n}(S^n)) is the subgroup of elements of Hopf invariant zero of π_{2n+1}(S^{n+1});
  the kernel of E: π_{2n−1}(S^n) → π_{2n}(S^{n+1}) is P(π_{2n−1}(S^{2n−1})), cyclic, generated by [ι_n, ι_n] |
  freudenthal_iso, freudenthal_edge, freudenthal_even_sphere_2n_surjective (Freudenthal 1938 commit)
- 2026-12-07 | WhiteheadG1953, same scan | Corollary 5.3, p. 219, 110 dpi | for q ≤ 3n − 3 the kernel of E on π_q(S^n)
  consists of the [α, ι_n], α ∈ π_{q−n+1}(S^n) | not entered (no property for a kernel)
- 2026-12-07 | Serre1952, cut of Konrad's scan of C. R. Acad. Sci. Paris 234 (the literature cache's `library-cuts/serre-
  1952-suspension-freudenthal-CRAS234-pp1342-1345.pdf`, sha256 339f5b349314b038; printed pp. 1340–1342 = cut pp. 1–3) |
  Proposition 6 and its Corollary, p. 1342, 110 dpi | π_7(S_3) = Z_2 "retrouvé"; π_8(S_3) = Z_2, π_9(S_3) = Z_3 ou Z_6;
  Corollaire: π_9(S_4) = Z_2 + Z_2, π_10(S_5) = Z_2, π_11(S_6) = Z, π_{n+5}(S_n) = 0 si n ≥ 7 | toda_unstable_table
- 2026-12-07 | Serre1952, same | Proposition 3, p. 1341, 110 dpi | n odd: the kernel (resp. cokernel) of E²: π_i(S_n) →
  π_{i+2}(S_{n+2}) has zero p-primary component for i < p(n+1) − 3 (resp. i ≤ p(n+1) − 3) |
  serre_odd_primes_even_and_odd_spheres
- 2026-12-07 | Serre1952, same | Proposition 4 and its Corollary, Proposition 5, pp. 1341–1342, 110 dpi | n even, u:
  S_{2n−1} → S_n of Hopf invariant 2: kernel and cokernel of E + u_*: π_{i−1}(S_{n−1}) + π_i(S_{2n−1}) → π_i(S_n) are finite
  of order a power of 2, all i ≥ 0; Corollary: for p ≠ 2 the p-component of π_i(S_n), n even, is the sum of those of
  π_{i−1}(S_{n−1}) and π_i(S_{2n−1}); Prop. 5: n odd, E²π_i(S_n) has index a power of 2 in E(π_{i+1}(S_{n+1})), with
  u = [i, i] | serre_odd_primes_even_and_odd_spheres
- 2026-12-07 | Serre1952, same | title, author, "Séance du 24 mars 1952", pp. 1340–1342 | reference Serre1952
- 2026-12-07 | Serre1953CRAS, cut of Konrad's scan of C. R. Acad. Sci. Paris 236 (the literature cache's `library-cuts/
  serre-1953-quelques-calculs-CRAS236-pp2477-2480.pdf`, sha256 c8ca50a112d08d51; printed pp. 2475–2477 = cut pp. 1–3) |
  Théorème 2, p. 2476, 110 dpi and the line at 400 dpi | "π_10(S_4) = Z_2 + Z_24, π_{n+6}(S_n) = Z_2 si n ≥ 5"; the first
  subscript is the glyph 2 | erratum serre_1953_cras_pi_10_s4
- 2026-12-07 | Serre1953CRAS, same | Théorème 1 and §3, p. 2476, 110 dpi | π_9(S_3) = Z_3, π_10(S_3) = Z_15, π_11(S_3) = Z_2;
  Théorème 2 follows "assez facilement du théorème 1" with the Freudenthal suspension and π_6(SO(n)) = 0 for n ≥ 5 |
  erratum serre_1953_cras_pi_10_s4
- 2026-12-07 | Serre1953CRAS, same | title, author, "Séance du 29 juin 1953", pp. 2475–2477 (Théorèmes 3, 4 on pp.
  2476–2477) | reference Serre1953CRAS
- 2026-12-07 | Hopf1935, scan of Fund. Math. 25 (the literature cache's `pdf/local-d5d77a7b72872d92.pdf`, sha256
  d5d77a7b72872d92; double-page spreads) | Satz I, p. 430, 180 dpi | for odd n, γ = 0 for every map S^{2n−1} → M^n; for odd n
  the question whether essential maps S^{2n−1} → S^n exist stays open | problem hopf_invariant_one (step 1935); rule
  freudenthal_even_sphere_2n_surjective (Freudenthal 1938 commit)
- 2026-12-07 | Hopf1935, same | Satz II, II′, III, IV, p. 431, 180 dpi | II′: for every k ≥ 1 maps S^{4k−1} → S^{2k} with
  γ = 2; III: a map S^r × S^r → S^r of type (c_1, c_2) gives a map S^{2r+1} → S^{r+1} with γ = c_1·c_2; IV: type (1, 2) for
  odd r | hopf_splitting_s4_s8; erratum freudenthal_1938_footnote_4_citation (Freudenthal 1938 commit)
- 2026-12-07 | Hopf1935, same | Satz V, VI and its proof, pp. 436–437, 180 dpi | for r = 1, 3, 7 maps S^r × S^r → S^r of
  type (1, 1), from complex numbers, quaternions and Cayley numbers | hopf_splitting_s4_s8, problem hopf_invariant_one
- 2026-12-07 | Hopf1935, same | Satz VII, VII′ and the sentence after them, p. 438, 180 dpi | maps S^3 → S^2, S^7 → S^4,
  S^15 → S^8 with γ = 1; whether γ = 1 occurs in other cases is not known to Hopf | hopf_splitting_s4_s8,
  hopf_edge_suspension_iso, problem hopf_invariant_one (step 1935, now first hand)
- 2026-12-07 | Hopf1935, same | Satz VIII, p. 440, 180 dpi | fibrations of S^3, S^7, S^15 by great spheres of dimension
  1, 3, 7 over S^2, S^4, S^8, the fibre map with γ = 1 | hopf_splitting_s4_s8
- 2026-12-07 | Freudenthal1938, numdam scan of Compositio Math. 5 (the literature cache's `pdf/local-a0b6dfa4b87484c6.pdf`,
  sha256 a0b6dfa4b87484c6; printed page = PDF page + 297) | Einleitung, p. 299, 160 dpi | the Hopf invariant c on (d^e) =
  π_e(S^d) for d ≥ k + 1, k = e − d, zero for d > k + 1; its kernel (d^e)_0 is all of (d^e) for d > k + 1 and for odd
  d = k + 1 (footnote 3: Hopf II, Satz I); footnote 2: Hopf, Fund. Math. 25 (1935), 427–440 |
  freudenthal_even_sphere_2n_surjective, reference Hopf1935
- 2026-12-07 | Freudenthal1938, same | Satz I with its "Oder:" reformulation, Satz II (1., 2., 3a., 3b.) and footnote 4,
  p. 300, 160 dpi | E(d^e) = (d+1^{e+1})_0 for d ≥ k; all classes are suspensions for d > k + 1 and odd d = k + 1; E maps
  (d^e)_0 isomorphically for d > k + 1, for even d = k + 1, and for odd d = k + 1 if (d+1^{e+2}) has an element of
  invariant 1, which holds for d = 1, 3, 7 (footnote 4: "Hopf II, Satz II′") | freudenthal_iso, freudenthal_edge,
  freudenthal_even_sphere_2n_surjective, hopf_edge_suspension_iso, erratum freudenthal_1938_footnote_4_citation
- 2026-12-07 | Freudenthal1938, same | the consequence of Satz I, II and Satz III, p. 301, 160 dpi | every k-stem constant
  from d = k + 2 on; the step d = k + 1 → k + 2, and for even k also d = k → k + 1, at most makes the group smaller;
  Satz III, even d = k + 1: c(g) odd implies Eg ≠ 0, and for every c ∈ c(d^e) some h with c(h) = 2c, Eh = 0; all even
  values of the invariant occur ("Hopf II, 431, Satz II′") | freudenthal_iso, freudenthal_edge,
  freudenthal_even_sphere_2n_surjective, erratum freudenthal_1938_footnote_4_citation
- 2026-12-07 | Freudenthal1938, same | p. 302, 160 dpi | Satz I for d > k and Satz II for d > k + 1 are elementary; where the
  Hopf invariant enters (d = k, d = k + 1) Hopf's transfer theorem is needed | freudenthal_even_sphere_2n_surjective
  (the range d ≥ k of Satz I is meant)
- 2026-12-07 | Freudenthal1938, same | p. 314, 160 dpi | "Eingegangen den 4. September 1937" | reference Freudenthal1938
- 2026-12-07 | Toda1956, journal scan of J. Inst. Polytech. Osaka City Univ. Ser. A 7 (the literature cache's
  `pdf/local-5975595e207e75fc.pdf`, sha256 5975595e207e75fc; printed page = PDF page + 102) | Theorem (8.10) and Corollary
  (8.11), p. 143, 130 dpi | n even, p odd: E²(π_{i−1}(S^{n−1}; p)) ⊃ p²(π_{i+1}(S^{n+1}; p)) for all i; since π_i(S¹; p) = 0,
  p^n(π_i(S^{n+1}; p)) = 0 for all i | note odd_primary_exponents_p_gt_3 (Toda's exponent p^{2m} of S^{2m+1})
- 2026-12-07 | Toda1960, PNAS scan of Proc. Nat. Acad. Sci. USA 46 (the literature cache's `pdf/local-90186f6f42bb7980.pdf`,
  sha256 90186f6f42bb7980; printed page = PDF page + 1101) | Theorem 2 and its proof, p. 1105, 130 dpi | for an odd prime
  p, k ≥ 1 and i ≥ 3 the p-primary component of π_{2k(p−1)−1+i}(S^i) is not zero; α_k(i) is of order p |
  toda_1960_alpha_contains_z3, toda_1960_alpha_contains_z15
- 2026-12-07 | Toda1960, same | Lemma 1 and the paragraph after it, p. 1103, 130 dpi | α_k(3) ∈ π_{2k(p−1)+2}(S^3) with
  H_p(α_1(3)) ≡ 1 (mod p), pα_k(3) = 0; α_k(i) = E^{i−3}α_k(3), i ≥ 3; the stable limit is Toda's α_k | same families
- 2026-12-07 | Toda1960, same | title, introduction, p. 1102, 110 dpi | "Communicated by Saunders Mac Lane, May 18, 1960";
  throughout, p is an odd prime | reference Toda1960
- 2026-12-07 | Toda1968PJA, journal scan of Proc. Japan Acad. 44, No. 4 (the literature cache's
  `pdf/local-c9f53e56462d2423.pdf`, sha256 c9f53e56462d2423; printed page = PDF page + 197) | Theorems 3–5, Corollary 1 and
  the paragraph before it, Corollary 2, p. 201, 150 dpi | for odd p: α₁γ^p = 0 if pγ = 0; β₁γ^p = 0 if α₁γ = 0; with
  γ = β₁, s = 2 and the vanishing of the p-component of G_c ([7] = Toda 1967), β₂β₁^p = 0 and the p-component of the
  (2(p²+2p)(p−1)−4)-stem group vanishes; β_s, 1 ≤ s ≤ p−1, nilpotent | table iwx_stable_stems_20_90 (stem 56, no
  3-primary summand), reference Toda1968PJA
- 2026-12-07 | Toda1968PJA, same | title, p. 198, and references, p. 203, 110 dpi | paper 46, "Comm. by Zyoiti Suetuna,
  M.J.A., April 12, 1968"; [7] is Toda, Proc. Japan Acad. 43(9), 839–842 (1967) | reference Toda1968PJA
- 2026-12-07 | May1965, Bull. Amer. Math. Soc. 71 (the literature cache's `pdf/local-c7a1ffe824891b07.pdf`, sha256
  c7a1ffe824891b07; printed page = PDF page + 376) | Theorem 1 and the paragraph before it, p. 378, 150 dpi (row k = 23 at
  400 dpi) | H^23(A) = Z2+Z4+Z8+Z16, π_23(S,2) = Z2+Z2+Z8+Z16; "enough relations to allow complete determination of
  π_k(S,2), k ≤ 28"; rows 18–22 and 24–28 agree with the atlas's 2-primary cells | erratum may_1965_stem_23, reference
  May1965
- 2026-12-07 | May1965, same | p. 377, property (3) of the Adams spectral sequence, 150 dpi | π_k(S, p) is π_k(S) modulo
  the elements of finite order prime to p; "Communicated by W. S. Massey, November 6, 1964"; footnote 2: the work is in
  May's Princeton thesis | erratum may_1965_stem_23, reference May1965
- 2026-12-07 | May1965, same | Remarks and Theorem 2, p. 379, 130 dpi | the facts on π_30(S,2), π_31(S,2) follow from
  unpublished results of Maunder; Theorem 2 lists generators of E_4 for p > 2, 0 < k ≤ 2(p−1)(p²+2p)−4 | reference May1965
- 2026-12-07 | AroneMahowald1999, journal version, Invent. Math. 135 (Konrad's copy; the literature cache's
  `pdf/local-e8ce1b87b60a0f35.pdf`, sha256 e8ce1b87b60a0f35; printed page = PDF page + 742) | Theorem 0.1 and Theorem 4.1,
  p. 747, 110 dpi | for an odd sphere X, D_n(X) ≃ * unless n is a prime power, D_{p^k}(X) has only p-primary torsion;
  localized at p, X → P_{p^k}(X) is a v_j-periodic equivalence for all k ≥ 0 and 0 ≤ j ≤ k; for even spheres the tower is
  finite but "twice as long" | technique goodwillie_tower
- 2026-12-07 | AroneMahowald1999, same | Theorem 4.1 restated, p. 778, 110 dpi | S^{2s+1} → R_k is a v_i-periodic
  equivalence for all k ≥ 0, i ≤ k; the proof assumes p = 2, "the odd primary case is only marginally more complicated" |
  technique goodwillie_tower
- 2026-12-07 | AroneMahowald1999, same | Introduction, pp. 744–746, 110 dpi | only the layers at powers of p are
  nontrivial; k + 1 layers in v_k-periodic homotopy; Serre: X → Ω^∞Σ^∞X a v_0-equivalence; Mahowald–Thompson: X → P_2(X)
  a v_1-equivalence, P_2 the fibre of the stable James–Hopf map; P_1(X) ≃ Q(X); D_n(X) ≃ Ω^∞((C_n ∧ X^{∧n})_{hΣ_n}),
  C_n the n-th derivative of the identity (Johnson's Δ_n) | technique goodwillie_tower, reference AroneMahowald1999
- 2026-12-07 | OkaShimomura1982, journal PDF of Hiroshima Math. J. 12 (the literature cache's
  `pdf/local-5741b760b6b81414.pdf`, sha256 5741b760b6b81414; printed page = PDF page + 610) | Theorem A, p. 611, 120 dpi |
  p ≥ 5, r ≤ p, r ≤ p−1 if t = 1: β_sβ_{tp/r} = 0 in π^S_* if (i) r ≤ p−2, (ii) r = p−1 and s ≢ −1 mod p, (iii) r = p−1, p
  and t ≡ 0 mod p; "(Received April 30, 1982)" | note oka_shimomura_beta_products, reference OkaShimomura1982
- 2026-12-07 | OkaShimomura1982, same | Theorem B and (2.1)–(2.4), p. 612; (2.5), p. 613, 120 dpi | p ≥ 5, s ≢ 0, 1 mod p,
  t ≢ 0 mod p, t ≥ 2: β_sβ_{tp/p} and β_sβ_{tp²/p,2} are nontrivial; β_s = ππ_1β^si_1i, β_{sp/r} = ππ_rR(r)^si_ri,
  β_{sp/p} = ππ_pR(p)^{(s)}i_pi with β: Σ^{(p+1)q}X(1) → X(1), R(r): Σ^{p(p+1)q}X(r) → X(r), π_r: X(r) → Σ^{rq+1}M; so
  β_sβ_{tp/r} lies in stem ((s+tp)(p+1)−1−r)q−4 (the atlas's arithmetic) | note oka_shimomura_beta_products
- 2026-12-07 | OkaShimomura1982, same | Propositions 3.1 and 3.4, p. 618, 120 dpi | β_sβ_{tp/r} = 0 for s, t ≥ 1,
  1 ≤ r ≤ p−2; β_sβ_{tp/p−1} = 0 if s ≢ −1 mod p or t ≡ 0 mod p, tβ_{s+(t−1)p}β_{p/p−1} otherwise | note
  oka_shimomura_beta_products
- 2026-12-07 | OkaShimomura1982, same | Theorem 5.6 and the proof of Theorem B, p. 623, 120 dpi | in Ext^4 of the
  Adams–Novikov E_2-term β_sβ_{tp/p} ≠ 0 and β_sβ_{tp²/p,2} ≠ 0 if s ≢ 0, 1 and t ≢ 0 mod p; nontrivial permanent cycles,
  not bounded by sparseness | note oka_shimomura_beta_products
- 2026-12-07 | OkaShimomura1982, same | Corollary 6.2, Lemma 6.3 and its proof, p. 624, 120 dpi | β_{p−1}β_{p/p−1} = 0 in
  π^S_*, p ≥ 5, since F^{2p+2} = 0 in dimension (2p²−1)(2p−2)−4; β_2β_{2p/p} = x{k_{1,0}b_{11}a_2}, x ≢ 0 mod p; by [6,
  Th. 4.1] (Nakamura–Oka, not read) the ((2p²+3p+1)q−4)-stem is generated by that one element | note
  oka_shimomura_beta_products (stems 388 and 524 at p = 5)
- 2026-12-07 | HopkinsMahowald1998, preliminary report "From elliptic curves to homotopy theory" (the literature cache's
  `pdf/local-9f10889238860dbe.pdf`, sha256 9f10889238860dbe; 30 pp., PDF page = page) | Theorem 11.1 with its proof,
  Corollary 11.2, Proposition 11.3 and its proof, pp. 24–25, 140 dpi | Thm 11.1: α represented by a ∈ Ext_A mapping to a
  nonzero cycle in Ext_{A(2)} gives v_2^{32k}α ≠ 0, through S^{|α|+192} → M^{|α|+202} → M^{|α|+10}; p. 24: κ̄ "has order 8
  and so the argument does not quite work"; Prop. 11.3 "κ̄ is v_2^32-periodic"; p. 25: "κ̄ as an element of order 8 is
  v_2^32-periodic", "4κ̄ = ν²κ is v_2^32-periodic" | family hm_kappa_bar_192_periodic
- 2026-12-07 | HopkinsMahowald1998, same | title page, p. 1, 90 dpi | "A preliminary report", "Date: July 20, 1998";
  EO_2 = E_2^{hG}, G of order 24, for the supersingular curve over F_4 | reference HopkinsMahowald1998
- 2026-12-07 | Segal1971, scan of Actes du Congrès international des mathématiciens (Nice 1970), Tome 2 (the literature
  cache's `library-cuts/ranicki-segal-1971-equivariant-stable-homotopy-theory-ocr.pdf`, sha256 6b654fd7208fb07c; two
  printed pages per PDF page, PDF p. 1 right = p. 59) | title, Proposition 1, Definition 1, p. 59, 170 dpi | "Actes, Congrès
  intern. Math., 1970. Tome 2. p. 59 à 63"; [S^{V⊕W}; S^W]_G for large W is the cobordism set of compact V-framed
  G-manifolds | reference Segal1971
- 2026-12-07 | Segal1971, same | Corollary after Proposition 1 and the diagram after it, p. 60, 170 dpi | "For large W,
  [S^W; S^W]_G ≅ A(G) as rings"; A(G) free abelian on the conjugacy classes of subgroups of finite index; the class of a
  map is determined by the degrees of its restrictions to the fixed-point sets | table araki_iriye_low_stems, cell (0,0);
  note segal_c2_weight_zero_splitting
- 2026-12-07 | Segal1971, same | Proposition 2 and its proof, p. 60, 170 dpi | V = R^n with trivial action:
  [S^{V⊕W}; S^W]_G ≅ ⊕_H π^S_n(BW_H), H over conjugacy classes, W_H = N_H/H; a V-framed manifold is ⊔ (G/H) ×_{W_H} M_H
  with M_H free | note segal_c2_weight_zero_splitting
- 2026-12-07 | Segal1971, same | Propositions 3–5 and the Corollary, p. 61, 170 dpi | Prop. 4: G acting trivially on X,
  ω^n_G(X) ≅ ⊕_H {X; S^nBW_H^+}, BW_H^+ with a disjoint base point; Prop. 5: ω^α_G(X) ⊗ Q ≅ ⊕_H H^{α_H}(X^H; Q)^{W_H},
  α_H = dim V^H − dim W^H; {S^V; S^W}_G finitely generated; Corollary: "finite unless dim V^H = dim W^H for some subgroup H
  of G" | family segal_rational_c2_finite, note segal_c2_weight_zero_splitting
- 2026-12-07 | Andrews2018, preprint of 18 October 2014 (Konrad's copy; the literature cache's
  `pdf/local-4ddb7b95bb165d55.pdf`, sha256 4ddb7b95bb165d55; 12 pp.) | Definition 3.11, Theorem 3.12, Lemma 3.14, p. 8,
  110 dpi | for n ≥ 0: P^n(ν) ∈ π_{3+20n,2+12n}, P^n(ν²) ∈ π_{6+20n,4+12n}, P^n(ν³) ∈ π_{9+20n,6+12n}, P^n(η²η_4) ∈
  π_{18+20n,11+12n}, P^n(σ̄) ∈ π_{19+20n,11+12n}, P^n(σ̄ν) ∈ π_{22+20n,13+12n} "are non trivial"; detected by P^n(α_{2/2}),
  P^n(α_{2/2}²), P^n(α_{2/2}³), P^n(α_1²β_{4/3}), P^n(z_19), P^n(z_19α_{2/2}) | note andrews_w1_periodic_families
- 2026-12-07 | Andrews2018, same | title page, p. 1; §2, pp. 3–4; Definitions 3.1, 3.2, p. 5; Proposition 3.3, Definition
  3.6, p. 7; proof of Theorem 3.12, p. 10, 110 dpi | over C at the prime 2; the motivic ANSS converges to π_{t−s,w}(X^_2);
  η ∈ π_{1,1}, ν ∈ π_{3,2}, σ ∈ π_{7,4}; β_{4/3} ∈ H^{2,18,9} detects a unique η_4 ∈ π_{16,9}; η²η_4 factors through
  w_1^4; σ̄ = ⟨ν, σ, ησ⟩ ∈ π_{19,11}, no indeterminacy, nonzero; the detecting classes map to P^n(h_1), P^n(h_1²),
  P^n(h_1³), P^n(h_0³h_3), P^n(c_0), P^n(c_0h_1) | note andrews_w1_periodic_families, reference Andrews2018
- 2026-12-07 | Druzhinin (arXiv 1809.00087v6, literature cache `pdf/1809.00087v6.pdf`) | Theorem 5.8 (p. 9), 100 dpi |
  "Assume one of the following (a) the base field k is perfect, (b) the base field k is of characteristic different
  from 2": then K^MW_n → h^0(ZF(Δ^• × −, G_m^n)) → π_s^{n,n} are isomorphisms of sheaves, n ∈ Z | family
  morel_stable_zero_line_sheaf: base widened to every perfect field (requires char_ne_2 dropped)
- 2026-12-07 | Morel, A¹-algebraic topology over a field, author's manuscript A1TopologyLNM.pdf (sha256
  748029293918976f) | p. 11, Lemma 15 and footnote 2, 100 dpi | Gabber's presentation lemma is used throughout; it "is
  proven in [28, 21] only when k is infinite", Gabber proved the finite case in a private communication | why
  hopf_iso and pi_3_2_of_s_2_1 cite Hogadi–Kulkarni for finite fields
- 2026-12-07 | Hogadi–Kulkarni (arXiv 1612.09393v3, sha256 41db2f00f0301eff) | Theorem 1.1 and Introduction (p. 1),
  100 dpi | Gabber's presentation lemma for a smooth variety over a finite field; the published proof worked only over
  infinite fields | citations on hopf_iso and pi_3_2_of_s_2_1
- 2026-12-07 | Ormsby, Computations in stable motivic homotopy theory (PhD thesis, Michigan 2010), local copy
  ormsby_1.pdf (sha256 ebb26e414586) | Theorem 1.45 and its proof, printed p. 29 (PDF p. 35), 110 dpi |
  π_{0+nα}1 ≅ K^MW_{−n}(F) ≅ W(F) (n > 0), GW(F) (n = 0), K^M_1(F) ⊕ I(F)² (n = −1), printed "K^M_n(F)" (n < −1);
  proof: split exact sequences 0 → I(F)^{n+1} → K^MW_n(F) → K^M_n(F) → 0 (Theorem 1.27) and I(F)^n = 0 for n ≥ 3 |
  families ormsby_padic_witt_line_q1, ormsby_padic_witt_line_q3, ormsby_padic_pi_0_0_q1, ormsby_padic_pi_0_0_q3,
  ormsby_padic_pi_m1_m1, ormsby_padic_milnor_line; erratum ormsby_2010_theorem_1_45_milnor_index
- 2026-12-07 | Ormsby2010Thesis (sha256 ebb26e414586) | Theorem 1.44, printed pp. 27–28, 110 dpi | quoting Lam,
  Theorem VI.2.2: q ≡ 1 (4): GW(F) ≅ Z ⊕ (Z/2)³ as abelian groups, generated by ⟨1⟩, ⟨u⟩−⟨1⟩, ⟨π⟩−⟨1⟩, ⟨uπ⟩−⟨π⟩,
  W(F) ≅ Z/2[Z/2 × Z/2] as rings; q ≡ 3 (4): GW(F) ≅ Z ⊕ Z/4 ⊕ Z/2, generated by ⟨1⟩, ⟨π⟩−⟨1⟩, ⟨−1⟩−⟨1⟩,
  W(F) ≅ Z/4[Z/2]; p. 27: ρ trivial iff q ≡ 1 (4) | the same families (Lam's book not read)
- 2026-12-07 | Ormsby2010Thesis (sha256 ebb26e414586) | Remark 1.4 (p. 6), Theorem 1.27 (p. 19), Theorem 1.28 and
  Remark 1.29 (p. 20), Definition 1.35 and Convention 1.36 (p. 23), 110 dpi | S^{m+nα} = m copies of S¹ smashed with n
  copies of A¹∖0; K^MW_n(k) ≅ I(k)^n ×_{I^n/I^{n+1}} K^M_n(k) (Morel); π_{nα}1 ≅ K^MW_{−n}(k); "p-adic field" means
  finite over Q_p with p > 2 | index translation (0+nα ↦ (n,n)) and hypotheses of the same families; the splitting
  for n = −1 and I(F)² ≅ Z/2 were checked by the atlas
- 2026-12-07 | Isaksen–Wang–Xu, Stable homotopy groups of spheres: from dimension 0 to 90 (arXiv 2001.04511v3, literature
  cache `pdf/2001.04511v3.pdf`, sha256 f79cf973414fb3c1) | Table 1, rows 70 and 71, printed p. 6 (PDF p. 13), 150 dpi |
  70: 2-primary v1-torsion 2^5·4^2, odd-primary ·, v1-periodic ·; 71: 2^6·4·8, ·, 16·27·5·7·13·19·37 ("n·m stands for
  Z/n ⊕ Z/m"): alternative (1) of the PNAS table in both stems | citations on classical_stable_pi_70_iwx,
  classical_stable_pi_71_iwx (status open_unknown unchanged)
- 2026-12-07 | Asok–Bachmann–Hopkins (arXiv 2306.04631v3, literature cache `pdf/2306.04631v3.pdf`, sha256
  d4bd95572c7e2c35) | 2.2.3, p. 13, 110 dpi | SH(k) := Spc(k)_*[(P¹)^{-1}], with the adjunction Σ^∞ ⊣ Ω^∞, Σ^∞
  symmetric monoidal | map stab_motivic (the indexing on spheres is the atlas's)
- 2026-12-07 | Dugger–Isaksen, Z/2-equivariant and R-motivic stable stems (arXiv 1603.09305v1, literature cache
  `includer/1603.09305/paper.pdf`, sha256 94fb8120397bb3c9) | §1.2, p. 1, 110 dpi | R^{p,q} = (R^{1,0})^{⊕(p−q)} ⊕
  (R^{1,1})^{⊕q} for p ≥ q, S^{p,q} its one-point compactification | map underlying_c2_unstable (underlying space S^p
  is the atlas's step)
- 2026-12-07 | Morel, A¹-algebraic topology over a field, author's manuscript (literature cache `refs/morel_ms.pdf`,
  sha256 748029293918976f) | Remark 5.42, ms p. 196, 110 dpi | for n = 1 "we only get, by the Hurewicz Theorem, a
  canonical epimorphism" π_1(S¹ ∧ G_m^{∧i}) → K^MW_i; non-trivial kernel for i = 1, isomorphism for i = 2; "We don't
  know π_1(S¹ ∧ (G_m)^{∧i}) for i > 2" | family pi1_s1_gm_open; erratum morel_remark_5_42_degree_one_hurewicz
- 2026-12-07 | Wendt–Wittich, Algebraic knots and their universal K^MW_2-coverings (arXiv 2607.17716v1, literature
  cache `pdf/2607.17716v1.pdf`, sha256 9e2164711f3b84f6) | Introduction pp. 2–3, Example 3.14 p. 9, Remark 4.1 p. 11,
  110 dpi | the degree-1 Hurewicz map is the initial morphism to a strictly A¹-invariant sheaf and "is not fully
  understood"; Choudhury–Hogadi's epimorphism argument is incomplete (their [9], Balwe–Hogadi–Sawant); the obstacle is
  that quotients of strongly A¹-invariant sheaves of groups are not known to be strongly A¹-invariant; "essentially no
  non-trivial case of the Hurewicz theorem is known"; A²∖0 an h-space, so the case S^{3,2} holds | family
  pi1_s1_gm_open, erratum morel_remark_5_42_degree_one_hurewicz (kind unclear), reference WendtWittich2026
- 2026-12-07 | Schmidt–Strunk, Stable A¹-connectivity over Dedekind schemes (arXiv 1602.08356v3, literature cache
  `pdf/1602.08356v3.pdf`, sha256 967b32b5dee5254c) | Definition 4.11, Question 4.12, Remark 4.13 (p. 20), Theorem 4.16
  (p. 21), 110 dpi | the shifted stable A¹-connectivity property (L_{A¹} takes i-connective S¹-spectra to
  (i−d)-connective ones); asked for regular noetherian schemes; proved for fields and for Dedekind schemes with all
  residue fields infinite (Theorem 4.16), nothing known beyond | reference note SchmidtStrunk2018 (does not cover
  Spec Z)
- 2026-12-07 | Behrens–Shah (arXiv 1908.08378v3, literature cache `pdf/1908.08378v3.pdf`, sha256 2a212186ba4342d1) |
  §7 opening, Proposition 7.1, (7.2) (p. 26); (7.3), Theorem 7.4 and its proof (p. 27), 110 dpi | 2-complete; outside
  j−1 ≤ i ≤ 2j the map λ_{i,j} → (π^{C2}_{i,j})_{a-tors} is an isomorphism and λ_{i,j} ≅ λ_{i,j+2^{γ(i−1)}} (citing
  Landweber Thm 2.4, Prop. 6.1); λ_{i,j} sits in the sequence of the stunted projective spectra P^{−j−1}_{−∞} |
  note beyond_c2_a_torsion_period (unverified: the period 2^{γ(s+1)} is the atlas's)
- 2026-12-07 | Iriye1982 (journal scan ojm19_04_03.pdf, sha256 8886bccca249595f) | Table 2, p. 743, 130 dpi | rows
  s = 0–6 by q mod 8: ∞,2,…; 0,2²,2,4,…; 0,2,2²,8,…; 2,12,2,24+8,2,12,2²,16+12; 2,0,0,8,2,0,2,16; the same;
  2²,2,0,8,4,0,2²,16+2: minimal periods 2, 4, 4, 8, 8, 8, 8 | note beyond_c2_a_torsion_period
- 2026-12-07 | Landweber1969 (JSTOR scan, sha256 7e228d4bbbf63ccd) | §6 and Proposition 6.1, p. 135, 110 dpi |
  Ω^{p,m}_n → Ω^p_n "epic if m ≥ n and isomorphisms if m > n"; Ω^{p,m}_n ≅ Ω^{p+a_m,m}_n, a_m the order of η − 1 in
  KO~(P^{m−1}) | note beyond_c2_a_torsion_period (the period 2^{γ(s)} this range gives fails at s = 0, 1, 3: the atlas's
  comparison with Iriye's table)
- 2026-12-07 | OkaToda1975, journal scan of Hiroshima Math. J. 5 (Konrad's copy `Oka–Toda 1975.pdf`, sha256
  ce6646e90156c7dc; printed page = PDF page + 114) | Main Theorem, introduction and Corollary 1, p. 115, 110 dpi | for
  every prime p ≥ 5, γ₁ ∈ G_{(p²−1)q−3}, q = 2(p−1), is non-trivial, a non-zero multiple of α₁β_{p−1}; "Originally, this
  paper was intended to prove γ₁ = 0", postponed by the contradiction with Thomas–Zahler, "we have concluded the opposite
  result"; Corollary 1: α₁β_{p−1}β_s = 0 for s ≥ 3 and the consequences for α₁β₁β_k, α₁β₂β_{k−1}, α₁β₁²β_k | note
  thomas_zahler_gamma_1 (Toda's 1971 announcement withdrawn), reference OkaToda1975
- 2026-12-07 | Oka1975, journal scan of Hiroshima Math. J. 5 (Konrad's copy `Oka 1975.pdf`, sha256 ad2fc55ebbe5da88;
  printed page = PDF page + 86) | Introduction and Theorem A, p. 87, 110 dpi, the subscript at 300 dpi; Theorems B and
  C, p. 88, 110 dpi | for every prime p ≥ 5 and t ≥ 1 there are p − 1 elements ρ_{t,r} ∈ G_{(tp²+(t−1)p+r)q−2},
  r = 1, …, p − 1, of order p, with ρ_{t,r+s} ∈ ⟨ρ_{t,r}, p, α_s⟩ for r + s ≤ p − 1, and ρ_{t,p−1} = β_{tp}; for t = 1
  these are Oka's earlier ε_r | note oka_rho_family, reference Oka1975
- 2026-12-07 | Oka1977, journal scan of Hiroshima Math. J. 7 (Konrad's copy `Oka 1977.pdf`, sha256 4ddd7588670089c0;
  printed page = PDF page + 426) | Introduction, Theorems 4.3, 4.4, 5.3, 5.4, pp. 427–428, 110 dpi | p ≥ 5, s ≥ 2:
  β_{sp²/(p,2)} ∈ π_{(sp³+sp²−p)q−2}(S) nontrivial of order p², indecomposable, a summand Z/p²Z; β_{sp²/(j)} ∈
  π_{(sp³+sp²−j)q−2}(S), p + 1 ≤ j ≤ 2p, indecomposable cyclic summands of order p; the known elements of order p² were
  Im J and φ, μ, φ₂, none in even degree | note oka_order_p2_families, reference Oka1977
- 2026-12-07 | Oka1977, same | Theorems 5.3–5.5 and the paragraphs before them, note added in proof, p. 446, 130 dpi
  (Theorem 5.5 at 300 dpi); references, p. 447, 110 dpi | α₁β_{tp} = pφ_t ([14; Cor. 7.6] = Oka 1975); Theorem 5.5:
  "Let p ≥ 5, n ≥ 0, p ∤ s ≥ 1, and assume that s ≢ −1 mod p, s ≡ −1 mod p^{n+3} or s = p − 1. Then, the element
  φ_{sp^n} in π_{(sp^{n+2}+sp^{n+1})q−3}(S) is nontrivial of order p²" (three alternatives) | note oka_order_p2_families
- 2026-12-07 | Mahowald 1984, Correction to "The image of J in the EHP sequence", Ann. of Math. 120, 399–400 (JSTOR
  scan, Konrad's copy `Mahowald-CorrectionTheImage-1984.pdf`, sha256 9710fa2329428506; PDF p. 1 is the JSTOR cover) |
  pp. 399–400, 110 dpi | restates Theorems 7.7, 7.9 (|j|₂ → |2j|₂); misprints p. 98 ("j = 8k + i" → "j = 8k − i") and
  p. 99; an error in the proof of Theorem 7.11, a correct proof in [BJM]; an error in [M2] (bo resolutions) affects
  Theorems 2.5c, 2.6c; Theorem 8.4: for j ≥ 15 the origin of the generator of im J in the j-stem is 3, 2, 5 for
  j ≡ 0, 1, 3 (8); for j = 8k − 1 the element of order 2^a has sphere of origin 5+8b, 6+8b, 7+8b, 1+8b for a = 1+4b,
  2+4b, 3+4b, 4b | reference note Mahowald1982 (the statement not entered)
- 2026-12-07 | Andrews2018, preprint of 18 October 2014 (the literature cache's `pdf/local-4ddb7b95bb165d55.pdf`, sha256
  4ddb7b95bb165d55) | Definitions 3.9–3.11, Theorem 3.12, Definition 3.13, Lemma 3.14, p. 8, 110 dpi (the bidegrees at
  300 dpi) | for n ≥ 0: P^n(ν) ∈ π_{3+20n,2+12n}, P^n(ν²) ∈ π_{6+20n,4+12n}, P^n(ν³) ∈ π_{9+20n,6+12n}, P^n(η²η_4) ∈
  π_{18+20n,11+12n}, P^n(σ̄) ∈ π_{19+20n,11+12n}, P^n(σ̄ν) ∈ π_{22+20n,13+12n}, "non trivial"; detected by P^n(α_{2/2}),
  P^n(α_{2/2}²), P^n(α_{2/2}³), P^n(α_1²β_{4/3}), P^n(z_19), P^n(z_19α_{2/2}) | families andrews_w1_periodic_nu_c,
  _nu2_c, _nu3_c, _eta2_eta4_c, _sigmabar_c, _sigmabar_nu_c
- 2026-12-07 | Andrews2018, same | §2 (pp. 3–4), Definitions 3.1, 3.2 (p. 5), Proposition 3.3, Lemma 3.5, Definition 3.6,
  Corollary 3.8 (p. 7), Lemma 4.7 and the proof of Theorem 3.12 (p. 10), 100 dpi | ground field always C, prime 2; the
  MANSS converges to π_{t−s,w}(X^_2); η ∈ π_{1,1}, ν ∈ π_{3,2}, σ ∈ π_{7,4}; η_4 ∈ π_{16,9} the unique class detected by
  β_{4/3}; η²η_4 factors through w_1^4; σ̄ = ⟨ν, σ, ησ⟩ ∈ π_{19,11}, no indeterminacy, nonzero; the six detecting classes
  map to P^n(h_1), P^n(h_1²), P^n(h_1³), P^n(h_0³h_3), P^n(c_0), P^n(c_0h_1) ≠ 0 | the same six families
- 2026-12-07 | HopkinsMahowald1998, preliminary report (the literature cache's `pdf/local-9f10889238860dbe.pdf`, sha256
  9f10889238860dbe) | Corollary 11.2, p. 24, 140 dpi, the table at 400 dpi | stems and names: …, 14 κ, …, 40 "κ̄², 2κ̄",
  41 "ηκ̄²", 42 "η²κ²" (no bar), …, 60 "κ̄³, 2κ̄³", …; Proposition 11.3's proof puts κ̄ on M^{20}(2) | errata
  hm_1998_cor_11_2_stem_40 (2κ̄² meant), hm_1998_cor_11_2_stem_42 (η²κ̄² meant), both misprints, resolved
- 2026-12-07 | Toda1960, PNAS scan (the literature cache's `pdf/local-90186f6f42bb7980.pdf`, sha256 90186f6f42bb7980) |
  Theorem 2 and its proof, p. 1105; Lemma 1 and the paragraph after it, p. 1103, 130 dpi (re-read) | for an odd prime p,
  k ≥ 1, i ≥ 3 the p-primary component of π_{2k(p−1)−1+i}(S^i) is not zero, α_k(i) of order p; α_k(3) ∈
  π_{2k(p−1)+2}(S^3), pα_k(3) = 0, α_k(i) = E^{i−3}α_k(3) | the eleven families toda_1960_alpha_p3, …, toda_1960_alpha_p37
  (one per odd prime p ≤ 37), replacing toda_1960_alpha_contains_z3 and toda_1960_alpha_contains_z15
- 2026-12-07 | Burklund–Isaksen–Xu, Classical stable homotopy groups of spheres via F2-synthetic methods (arXiv
  2408.00987v1, literature cache `pdf/2408.00987v1.pdf`, sha256 c10ac39258cc70c5) | §1.2, p. 5; Table 1 and Theorem 1.3
  with the paragraph after it, p. 2, 110 dpi; reference [15], p. 21 (text layer) | d_5(p_1 + h_0²h_3h_6) = λ⁴h_2²C′ +
  λ⁴h_3(Δe_1 + C_0), proof "[15]" (Lin–Wang–Xu, personal communication, 14 May 2024), "not proved in this manuscript";
  the value of [12, Table 8] is incorrect, [12, Lemma 5.61] correct; d_5(h_1p_1) = λ⁴h_1h_3(Δe_1 + C_0) non-zero,
  "previously believed to be zero"; the values of π_70, π_71 in [12, Table 1] are incorrect, the 2-primary v_1-torsion
  is (Z/2)⁶ ⊕ Z/4 and (Z/2)⁵ ⊕ Z/4 ⊕ Z/8; the hidden 2 extension of [12, Table 15] from h_1h_3H_1 is incorrect ([12] is
  Isaksen–Wang–Xu, Publ. IHÉS 137) | erratum iwx_2023_stems_70_71
- 2026-12-07 | Isaksen–Wang–Xu (arXiv 2001.04511v3, literature cache `pdf/2001.04511v3.pdf`, sha256 f79cf973414fb3c1) |
  Lemma 5.61, printed p. 48 (PDF p. 55); Lemma 5.71, p. 51 (PDF p. 58); Lemma 7.19, p. 69 (PDF p. 76), 110 dpi; Table 8,
  p. 115 (PDF p. 122, rotated), 130 dpi; Table 1, rows 70 and 71, p. 6 (PDF p. 13), re-read | d_5(τp_1 + h_0²h_3h_6) is
  τ²h_2²C′ or τ²h_2²C′ + τh_3(Δe_1 + C_0); Table 8 row (70, 4, 36) enters τ²h_2²C′, proof "Lemma 5.61, [15]" ([15] =
  Burklund–Isaksen–Xu, in preparation); τh_1p_1 a permanent cycle by Lemma 5.61 and [15]; Lemma 7.19(3): a hidden 2
  extension from τh_1h_3H_1 to τh_1h_3(Δe_1 + C_0); rows 70, 71: 2^5·4^2 and 2^6·4·8 | erratum iwx_2023_stems_70_71
- 2026-12-07 | Gray–Theriault, An elementary construction of Anick's fibration (arXiv 0710.1024v1, literature cache
  `pdf/0710.1024v1.pdf`, sha256 f40ef23ed6756a71) | abstract and Introduction, p. 1; Theorem 1.1(a), p. 2, 110 dpi | for
  p ≥ 3, r ≥ 1 Cohen–Moore–Neisendorfer constructed π_n : Ω²S^{2n+1} → S^{2n−1} with E²∘π_n the p^r-power map; [CMN3]
  asked whether π_n occurs in a fibration (A) Ω²S^{2n+1} → S^{2n−1} → T → ΩS^{2n+1}; Anick constructed one for p ≥ 5;
  Theorem 1.1(a): for p ≥ 3 and r ≥ 1 there is such an H-fibration, the composite the p^r-power map | note
  odd_primary_exponents_p_gt_3, reference GrayTheriault2010
- 2026-12-07 | Kervaire, A manifold which does not admit any differentiable structure, Comment. Math. Helv. 34 (OCR'd
  scan from Ranicki's archive, the literature cache's `pdf/local-a704d98b4d6a25fe.pdf`, sha256 a704d98b4d6a25fe; printed
  page = PDF page + 256) | §5, Lemma 5.1 and the paragraph after it, p. 267; the continuation of the proof, p. 268, 120
  dpi; title page p. 257 and bibliography p. 270, 90 dpi | "The map π_{n+9}(S^n) → π_{n+10}(S^n), for n ≥ 12, defined by
  composition with the generator η of π_{n+10}(S^{n+9}) is surjective on the 2-component"; communicated without proof by
  Toda, who also proved that the 2-component of π_{n+10}(S^n) is Z_2 ([11] = Toda, Memoirs Kyoto 31, 1958, Corollary to
  Proposition 4.10); a sketch by the mod 2 Postnikov decomposition; p. 268: π_9 ≅ Z_2 + Z_2 + Z_2 and π_10 ≅ Z_2
  (2-components, stable range) | table toda_stable_stems (citation, rows 9 and 10), reference Kervaire1960CMH

## Log, 2026-12-08 (Claude, the $C_2$ atlases: the equivariant degree, Guillou–Isaksen's extension tables)

tom Dieck, *Transformation groups* (1987), read as a scan from Konrad's library (`transformation-groups-…_compress.pdf`,
sha256 67bba5778eb86017; printed page = PDF page − 10), PDF pp. 133–142 rendered at 110 dpi. Szymik, arXiv 2002.04880v1, read
through the text layer (introduction, §§1, 3, 7, 8). Indices: $X=Y=S^{p,q}$ has the isotropy groups $e$ ($n(e)=p$, $WH=C_2$) and
$C_2$ ($n(C_2)=p-q$, $WH=1$); $X^{>e}=S^{p-q}$, $X^{>C_2}=\emptyset$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| tom Dieck 1987 (scan) | II (4.10), (4.11) and the remarks after it (pp. 125–126) | hypotheses on $X$, $Y$ (dimension $n(K)$ of $X^K$, $Y^K$ $(n(K)-1)$-connected, $P(K)\cong\mathbb{Z}\cong\pi_{n(K)}(Y^K)$, $P(K)\cong Q(K)$ as $WK$-modules); (ii) degrees can be changed by multiples of $\lvert WK\rvert$ keeping $f$ on $X^{>K}$; (iii) $d(f^K)\bmod\lvert WK\rvert$ depends only on $f\vert X^{>K}$; (iv) if $1+\dim X^{>K}<n(K)$ for all $K$, $G$-maps are $G$-homotopic iff all degrees agree | `c2_equivariant_degree` |
| tom Dieck 1987 | II (4.15)–(4.18) (pp. 129–130) | $X=\Sigma A$, $Y^G$ simply connected: pointed and unpointed classes agree; the degree function is an injective homomorphism $[\Sigma A,Y]^0_G\to\prod\mathbb{Z}$; its cokernel has order $\prod\lvert WH\rvert$ | same |
| tom Dieck 1987 | II, hypotheses (i)–(vii) and Theorem (4.19) with its proof (pp. 131–132) | the image of the degree function is cut out by congruences (4.20, H); a $\mathbb{Z}$-basis $e(H)$ with $e(H)(H)=\lvert WH\rvert$, $e(H)(K)=0$ for $(K)\not\leq(H)$; (v) $\dim X^K>1+\dim X^{>K}$, (vi) $Y^G$ simply connected | same |
| Szymik (arXiv 2002.04880v1) | Introduction, Theorems 1–3 (pp. 4–5) | $M$ an oriented $W$-dimensional semi-free $G$-manifold, fixed set of dimension and codimension $\geq2$: $[M_+,S^W]^G\to\{M_+,S^W\}^G_{sf}$ bijective; the ghost map $f\mapsto(f,f^G)$ injective with cyclic cokernel of order $\lvert G\rvert$; the image is $x\equiv\sum_\alpha y_\alpha\bmod\lvert G\rvert$ | same |
| Szymik v1 | §3, Proposition 2 and its proof (pp. 10–11); Proposition 8, §8 (pp. 16–18) | $W$ orientable, the $G$-action on $W$ orientation preserving (so for $C_2$ an even number of sign summands); the collapse maps $f_\alpha$ have ghost image $(1,1_\alpha)$ | same |

The atlas's own steps: the hypotheses checked for $S^{p,q}$ ((v) is $q\geq2$, (vi) is $p-q\geq2$, $\Sigma A$ needs $p-q\geq1$,
the $C_2$-modules $H^p$ agree since both are the sign $(-1)^q$); the image $\{x\equiv y\bmod2\}$ from the basis $e(e)=(2,0)$
and the identity $(1,1)$. Not entered from tom Dieck: (4.11) for $p-q=1$ (the fixed sphere $S^1$ is not simply connected, so
(4.15) does not identify based with unbased classes) and for $p-q=0$ (no trivial suspension coordinate, no group); the
"$C_2$ self-maps of low fixed dimension" of the TODO therefore stay without a value. §5 (complex representation spheres) not read.

arXiv searched on 2026-12-08 (API, titles and abstracts: "equivariant Hopf theorem", "equivariant degree", $C_2$ unstable
homotopy groups of (representation) spheres, equivariant EHP and James): no paper with unstable $C_2$-equivariant groups of
representation spheres beyond the degree was found; besides Szymik, Miller, *Non-orientable representation spheres* (arXiv
2608.18015v1, abstract and introduction read) is about orientability and gives no groups.

Guillou–Isaksen, arXiv 2404.14627v1 (the literature cache's `pdf/2404.14627v1.pdf`; the arXiv copy fetched again for this
reading), PDF pp. 54–62 rendered at 130 dpi; §1 and §§12, 14.5 through the text layer. Belmont–Isaksen, arXiv 2001.03606v1,
p. 35 rendered at 130 dpi, §1 and Table 9 through the text layer. Indices: their $(s,f,c)$ is stem, Adams filtration,
coweight; the atlas's cell is $(s,s-c)$; Belmont–Isaksen write $(s,f,w)$.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| GI v1 | §12, first paragraph (p. 52) | only extensions by ρ, η and h = 2 + ρη (detected by $h_0$) are studied; numerous other hidden extensions are not attempted | errata `gi_2024_two_extensions_stems_15_17`, `gi_bi_two_extension_stem_15_coweight_7` |
| GI v1 | Theorem 12.6, Table 12.1 (pp. 54–55); Remarks 12.7–12.9 (p. 56) | all hidden ρ-extensions for $s<26$, coweights −1 to 7, 39 rows; in coweights 3–5, stems 15–18: (15,3,3), (17,4,3), (18,4,3), (15,1,4), (15,3,4), (17,4,4), (18,5,4), (18,4,5); coweight 7: (15,4,7) $h_0^3h_4\to\rho^4h_1e_0$, (17,5,7); the coweight-7 ones are $\mathbb{R}$-motivic, studied in [BI] | same |
| GI v1 | Theorem 13.1, Table 13.1 (p. 57); Remarks 13.2–13.4 (p. 58) | all hidden h-extensions for $s<26$, 13 rows; none in stems 15–17 of coweights 3, 4, 5, 7 | same |
| GI v1 | Theorem 13.11, Table 13.2 (p. 60); Lemmas 13.15–13.17 (p. 62) | all hidden η-extensions with source $s<25$, 17 rows; (15,3,3), (15,3,4), (15,4,5), (15,4,7) $h_0^3h_4\to\rho^3h_1^2e_0$ | same |
| GI v1 | §1.3 (p. 5); §14.5 (p. 64) | the groups can be read from the $E_\infty$-charts (Figure 14.5) "in the usual way"; the chart key | same |
| BI v1 | Table 9 (p. 31) | multiplicative generators of $\pi^{\mathbb{R}}_{*,*}$; coweight 7: $\rho_{15}$ in $(15,8)$ detected by $h_0^3h_4$, $\eta_4$ in $(16,9)$ | `gi_bi_two_extension_stem_15_coweight_7` |
| BI v1 | Tables 13–16 (p. 35) | $d_3(h_0h_4)=h_0d_0+\rho h_1d_0$; hidden ρ- and η-extensions on $h_0^3h_4$ at (15,4,8) as in GI; hidden h-extensions: none at (15,8) | same |
| BI v1 | §1, p. 1 | the large-scale Adams charts are a separate reference ([7]), an essential companion | same |

None of the three GI tables, nor BI's, tabulates a group; they list extensions by ρ, h and η. With $2=\mathsf{h}-\rho\eta$ they
fix $2x$ only up to higher Adams filtration, which is what left the cells $(15,12)$, $(16,12)$, $(17,12)$, $(15,8)$ open on
2026-12-04 (log "the wider $C_2$ stable grid"). They become `unclear` errata; nothing is entered.

The $C_2$-stable rows $w=15,16$ (stems $14\leq s\leq23$, coweights −1 to 7): Guillou–Isaksen tabulate no groups there
either, only the extensions above; the groups would have to be read from Figure 14.5, which the decision of 2026-12-08 rules
out (the atlas transcribes tables, it does not read charts). Nothing entered; the rows stay without a value.

## Log, 2026-12-08 (Claude, the data items of M13 delegated on 2026-12-08: D1, D7, D9, D11, D14, D15, D19, A3, B1)

Read on rendered pages unless said otherwise; the decisions are those of the decision table of 2026-12-08 (Konrad: "you
have to decide; if unclear, make it go to didn't understand").

- 2026-12-08 | Hornbostel2017, arXiv 1511.07292v4 (the literature cache's PDF, sha256 4305a8487765e3d5) | Lemma 2.10 and
  its proof, p. 11, 110 dpi | "For k = C, the canonical map π_{9,5}(S) → π_{9,5}(L_{S/2}S) is an isomorphism. In
  particular, the element μ9 ... has a unique integral lift"; proof: "the restriction of the motivic arithmetic square
  ... at the prime 2, that is for the motivic localization functors L_{SQ} and L_{S/2}", π_{9,5}, π_{8,5} of L_{S/2}S
  finite 2-torsion, π_{9,5}(L_{SQ}S) = 0 by Morel | hornbostel_pi_9_5_c narrowed (audit point A3): a square of
  L_{SQ} and the single prime 2 computes the 2-localization, so the entry now bounds the integral group by its
  2-primary part (Z/2)^3 (a direct summand, the atlas's step) and leaves the odd part open
- 2026-12-08 | Andrews2018, preprint of 18 October 2014 (the literature cache's `pdf/local-4ddb7b95bb165d55.pdf`, sha256
  4ddb7b95bb165d55) | Definition 3.2, p. 5; Proposition 3.3, p. 7; Definition 3.11 and Theorem 3.12, p. 8; 110 dpi |
  "In the motivic Adams-Novikov spectral sequence β_{4/3} ∈ H^{2,18,9}(BP_*BP) detects a unique homotopy class. We call
  this homotopy class η_4 ∈ π_{16,9}(S^{0,0})"; η²η_4 the composite S^{18,11} → Σ^{18,11}S/η → Σ^{−2,−1}S/η → S^{0,0};
  P^n(η²η_4) = (Φ_{n+1})_*(i), non trivial for n ≥ 0 | andrews_eta_4_c (new, audit point B1: the cell π_{16,9} over C,
  2-completed, bounded nonzero)
- 2026-12-08 | AsokFaselHopkins2022Localization, arXiv 1909.05185v3 (the literature cache's PDF, sha256 f56b505c8846b6d0)
  | Theorem 5.3.3 and its proof, p. 57; Lemma 5.3.6, Corollary 5.3.7 and its proof, p. 58; Corollary 4.3.10, p. 45; 100
  dpi | "If k is a field that is not formally real, then for every integer n > 1, the map Q_{2n−1} → K(Z(n), 2n − 1) of
  (5.2) is a Q-A¹-weak equivalence"; π_i^{A¹}(K(Z(n), 2n − 1))(L) = [Σ^i Spec L_+, K(Z(n), 2n − 1)]_{A¹} =
  H^{2n−1−i,n}(Spec L, Z); Beilinson–Soulé in weight n ⇔ π_i^{A¹}(A^n ∖ 0)_Q(L) = 0 for i ≥ 2n − 1; Cor. 4.3.10: for
  weakly A¹-nilpotent spaces over a perfect field, R-A¹-weak equivalence ⇔ isomorphisms π_i(−)_R | family
  afh_rational_punctured_affine_space (new, TODO item D7): the sections π_{i,0}(A^n ∖ 0)(k) ⊗ Q = H^{2n−1−i,n}(k; Q),
  written K^{(n)}_{i+1} ⊗ Q (the vocabulary's symbol for that group), n ≥ 2, i ≥ n − 1, k perfect and not formally
  real; only b = 0 (the contraction of the motivic cohomology sheaves not read at a locator)
- 2026-12-08 | OrmsbyOstvaer2014, arXiv 1310.2970v2 (the literature cache's PDF, sha256 cc5f294204eab1a8) | abstract and
  §1, p. 1; Theorem 6.2, p. 22; 100 dpi | "Let k be a field with cohomological dimension less than 3; we call such
  fields low-dimensional. Examples include algebraically closed fields, finite fields and function fields thereof,
  local fields, and number fields with no real embeddings"; Theorem 6.2: "If k is nonreal (i.e., −1 is a sum of squares
  in k), then S_Q ≃ MQ. In particular, if k is low-dimensional with p ≠ 2, S_Q ≃ MQ" (p the exponential
  characteristic) | base p_adic_field (TODO item D9): properties `cd_le_2` and `nonreal` now satisfied by `p_adic`.
  That "local fields" include the finite extensions of Q_p, and that the "In particular" makes low-dimensional fields
  of characteristic ≠ 2 nonreal, are the atlas's readings. Items reviewed (hypotheses against p-adic fields, as cited
  in each item, not re-read): oro_vanishing_nonreal (ORØ 2017 Thm 1.4, nonreal, char 0 by base change),
  oo_rational_vanishing_nonreal, oo_low_dim_first_stem_vanishing, oo_low_dim_second_stem_vanishing,
  motivic_stable_pi_0_m1_low_dim, motivic_stable_pi_1_0_low_dim, _2_complete, _3_complete, motivic_stable_pi_2_1_low_dim,
  motivic_stable_pi_3_2_low_dim (OO 2014, low-dimensional or ℓ-low-dimensional); no conflict with the Ormsby 2011
  entries on the base. `finite_cd_level_4` not given (or_eta_periodic_witt stays off the base): the level ≤ 4 of a
  p-adic field is not stated in a source read; Lam's or Serre's book would do (not on arXiv)
- 2026-12-08 | RondigsSpitzweckOstvaer2019, arXiv 1604.00365v2 (the literature cache's PDF, sha256 21bcedbb55b2d97b) |
  Theorem 5.5 and its proof, p. 57; Definition 2.1 and Remark 2.2, p. 5; 100 dpi | Theorem 5.5: "(F, Λ) a compatible
  pair, where F is a field of char(F) ≠ 2": 0 → K^M_{2−n} ⊗ Λ/24 → π_{n+1,n}1_Λ → π_{n+1,n}f_0(KQ_Λ), onto for n ≥ −4;
  "π_{3,2}1_Λ ≅ Λ/24 and π_{n+1,n}1_Λ = 0 for n ≥ 3"; Remark 2.2: "If F is a field of exponential characteristic
  p ≥ 1, then (Spec(F), Z[1/p]) is a compatible pair" | TODO item D11: rso_first_stem_vanishing narrowed to
  characteristic 0 (it claimed the integral vanishing over perfect fields of odd characteristic, where the theorem gives
  it for 1_Λ only); rso_first_stem_vanishing_char_p (new, characteristic inverted); rso_first_stem_char_p (citation of
  the 2019 form added; its RSØ 2024 citations not re-read). The Λ = Z[1/p] first stem was already in the atlas
  (rso_first_stem_char_p, motivic_stable_pi_3_2_char_p, from RSØ 2024)
- 2026-12-08 | Kelly2016FiniteField, arXiv 1608.02913v1 (the literature cache's PDF, sha256 a6869fc406184b50) | Example 35,
  p. 13, 100 dpi (re-read; first read 2026-12-07) | q odd: K^MW_{≥0}(F_q) ≅ (Z ⊕ Z/2) ⊕ F_q^* ⊕ 0 ⊕ …; for n > 0,
  K^MW_{−n}(F_q) = Z/4 (q ≡ 3 mod 4), Z/2[ε]/ε² (q ≡ 1 mod 4), citing [Lam05, pp. 36–37] and [Mil70] (not read) | note
  witt_ring_of_finite_fields and reference Kelly2016FiniteField (new, TODO item D15); W at F_q stays without an
  evaluation, the base not fixing q mod 4 (decision D15: no new bases)
- 2026-12-08 | (no new reading) | — | the evaluations of GW at R and F_q and of W at R were sourced at locators on
  2026-12-07 (commit 28bd50d; log above: Bachmann–Østvær 2022, Levine 2013, Wilson–Østvær 2017, Bachmann–Hopkins 2020),
  each a statement read in an arXiv paper that cites the textbook (Lam, Scharlau); nothing dropped | TODO item D19,
  already done
- 2026-12-08 | arXiv search (export.arxiv.org API, abstracts; queries: Freudenthal AND motivic; Brouwer AND degree AND
  motivic; Hurewicz AND "strongly A1-invariant"; "punctured affine" AND integers; Dedekind AND "motivic homotopy";
  "A1-connectivity"; "motivic spheres" AND integers) and the cached texts of Asok–Wickelgren–Williams 2017 (arXiv
  1507.05152v2), Asok–Bachmann–Elmanto–Hopkins 2025 (2501.15651v1, Corollary 6.8 and its proof, p. 23, text) and
  Bachmann 2020 (2003.12021v3, §1.1, text) | — | nothing settles π_1(S¹ ∧ G_m^{∧i}), i ≥ 3, or the unstable degree
  [A²∖0, A²∖0] over Spec Z: AWW say nothing on the former; ABEH use π_1(BS¹ ∧ G_m^{∧i}) ≃ K^MW_i (the simplicial S²
  case, Morel's Corollary 6.43); Bachmann's degree-zero Freudenthal theorem and ABH's P¹-stabilization are over
  fields; Röndigs 2026 (2610.03069, already in the atlas) is stable; Burghardt 2026 (2610.11802, A¹-invariance of the
  sphere after inverting primes) and Maity 2026 (2606.22887, birational Freudenthal) do not touch these cells.
  Schmidt–Strunk 2018 was read on 2026-12-07 (above) | TODO item D14: verification notes of pi1_s1_gm_open and
  spec_z_pi_3_2_of_s_3_2 record the search; both stay open
- 2026-12-08 | release page https://www.math.ias.edu/~bhatt/resolutions/ (one request) and an arXiv abstract search
  ("resolution of singularities" AND "positive characteristic", newest first) | — | the page answers 403 with a
  Cloudflare challenge ("Just a moment..."), not bypassed; arXiv has no human-written preprint of the release (newest
  hits: equivariant resolution for T-varieties, 2611.18258, unrelated) | TODO item D1: effort resolution_lean_2026
  stays `announced`, note beyond_char_p_inverted_and_resolution_2026 unchanged; no data rests on the release

## Log, 2026-12-08 (Claude, data items of the decision table: D8, D12, D13, D24, A1)

- 2026-12-08 | Toda2003, scan with OCR layer (Ravenel archive `otherpapers/Toda03-ocr.pdf`, sha256 43f6d32f03137f3a) |
  table 5.6, rows k = 30 and k = 32, printed p. 60 (PDF p. 67), 150 dpi and a 300 dpi crop measured against the column
  header; Theorem 5.2 (1) and (3), printed p. 51 (PDF p. 58), 130 dpi | k = 30: an upper chain from n = 5 to 15 ending
  "=⟨β₁³⟩" over a lower row of single dots at n = 3, …, 15, so two dots at n = 5; k = 32: one dot at n = 3; Theorem
  5.2(1): removable simple unstable element ab₂ at (n,k) = (3,32), (3): the k = 30 chain from n = 5 ending in ⟨β₁³⟩ |
  π₃₅(S⁵:3) = (Z/3)², π₃₅(S³:3) = Z/3 entered in toda_1966_3_primary_stems_20_32 (the atlas follows the later source);
  erratum toda_1965_1966_three_primary_stem_30_32 resolved
- 2026-12-08 | WuSpheresTable, the Bielefeld copy (https://www.math.uni-bielefeld.de/~sek/top/hopf/spheres.htm), read
  with WebFetch (a text rendering; superscripts flattened) | header "n=1" … "n=20", "n>k+1", 21 value cells per row; row
  k = 8: n = 8 "24", n = 9 "22", n = 10 "22"; row k = 18: n = 6 "8+22+32", n = 7 "8+22+3", n = 8 "82+2+9+3+7"; the
  neighbours fix the reading as 2⁴, 2², 2² and 8+2²+3², 8+2²+3, 8²+2+9+3+7 (Toda: (2)⁴, (2)², 24+6+2, 504+24+2); no
  date, no last-modified line, "From: Jie Wu", "From Toda's book" | errata wu_table_pi_17_s_9 (web 2², Toda (2)³) and
  wu_table_pi_25_s_7 (web 8+2²+3, Toda 24+2), both now citation_checked; reference year 2026 = year of access
- 2026-12-08 | Hatcher2002, online edition (the literature cache's `refs/hatcher_at.pdf`, sha256 bebb3032bf9021b9) |
  Corollary 4.25 and its proof, p. 361 (PDF p. 370), 110 dpi; §2.2, property (c) of the degree, p. 134 (PDF p. 143, text
  layer) | "π_n(S^n) ≈ Z, generated by the identity map, for all n ≥ 1. In particular, the degree map π_n(S^n) → Z is
  an isomorphism"; the proof by the suspensions (onto, then isomorphisms) and the degree of z ↦ z^k; (c) calls the
  converse "a fundamental theorem of Hopf from around 1925" | family classical_degree (π_n(S^n) = Z on every sphere,
  so that no value carried from the motivic atlas is shown there)
- 2026-12-08 | Ravenel2003, online PDF of the second edition (6 March 2008; the literature cache's
  `pdf/konrad-2026-12-04/ravenel-green-book-2nd-ed.pdf`, sha256 f3a092a9ba02c5df) | Appendix 3, Table A3.4 and its
  footnote, p. 369 (PDF p. 382), 130 dpi, the stems 36–78 at 300 dpi | 3-primary stable homotopy excluding im J: 36
  β₁β₂; 37 ⟨α₁,α₁,β₁³⟩ = ⟨β₁,3,β₂⟩; 38 β_{3/2} = ⟨α₁,β₁³,3,α₁⟩; 39 α₁β₁β₂; 40 β₁⁴; 42 β₃; 45 x₄₅ = ⟨α₁,α₁,β_{3/2}⟩ with
  3x₄₅ = α₁β₃; 46 β₁²β₂; 47 ⟨α₁,α₁,β₁⁴⟩; 49 α₁β₁²β₂; 50 β₁⁵; 52 β₂² = ⟨α₁,α₁,x₄₅⟩; 55 α₁β₂²; 62 β₁β₂²; 65 α₁β₁β₂²; 68
  x₆₈ = ⟨α₁,β_{3/2},β₂⟩; 72 β₁²β₂² = ⟨α₁,3,x₆₈⟩; 74 β₅; 75 x₇₅ = ⟨α₁,α₁,x₆₈⟩ (second bracket misprinted) with 3x₇₅ =
  α₁β₁²β₂²; 78 β₂³ = β₁x₆₈; "All elements have order 3 unless otherwise indicated" | note
  three_primary_classes_stems_31_80; the atlas's 3-parts of the stems 31–80 equal im J plus these at every determined
  stem (70, 71 open)
- 2026-12-08 | Morel2012, author's manuscript (the literature cache's `refs/morel_ms.pdf`, sha256 748029293918976f), text
  layer | Corollary 6.34 and its proof; Theorem 5.13; Lemma 1.48; Introduction, the paragraph after Definition 21 |
  (F^{A¹}(1))_{−1} abelian, ≅ Z ⊕ K^MW_1, by Lemma 1.48 for unramified Milnor–Witt K-theory; π_n(RHom•(G_m, B)) ≅
  π_n(B)_{−1}, [S^n ∧ G_m^{∧i}, B] ≅ π_n(B)_{−i}(k) for n > 0; (M_n)_{−1} ≅ M_{n−1}; for n > 0 multiplication by η^n:
  K^MW_0(F) → K^MW_{−n}(F) is onto and gives W(F) ≅ K^MW_{−n}(F) | family p1_contracted_witt (π_{b+1,b}(P¹) ≅ W, b ≥ 3;
  the iteration is the atlas's)
- 2026-12-08 | DuggerIsaksen2010, arXiv 0901.1632v1 (downloaded for this check) | text layer, searched for a statement
  that Ext over C vanishes in negative stems | none found (Definition 2.10 and the following paragraph speak of motivic
  cohomology in non-negative Chow weight, not of Ext); so the cell (−1, −4) is not entered and the table
  dugger_isaksen_c_motivic_mw_stems_3_4 states its range as its cells have it (stem 3 from weight −3)
- 2026-12-10 | Hatcher2002, online edition (the literature cache's `refs/hatcher_at.pdf`, sha256 bebb3032bf9021b9), text layer
  | §3.C, pp. 281–282 (S^1, S^3, S^7 the unit spheres of C, H, O are H-spaces since |ab| = |a||b|; S^1 and S^3 Lie groups,
  inverses from a·ā = |a|²; S^7 not a group, octonion multiplication not associative; S^0 = {±1} a topological group;
  Adams: S^0, S^1, S^3, S^7 the only H-sphere spheres); §3.D, pp. 293–294 (SO(2) ≅ S^1 the unit complex numbers; SO(4) ≈
  S^3 × SO(3) via unit quaternions; S^3 × S^3 → SO(4), (u, v) ↦ (w ↦ uwv⁻¹), a 2-sheeted cover; the diagonal gives the
  universal cover S^3 → SO(3), SO(3) ≅ S^3/{±1}; with octonions SO(8) ≈ S^7 × SO(7)); §2.B after Theorem 2B.5, p. 173
  (R, C, H, O the four classical division algebras; Hurwitz 1898: dimension 1, 2, 4 or 8 if |ab| = |a||b|) | notes
  sphere_s0_unit_reals and sphere_s3_unit_quaternions (citation_checked); sphere_s1_unit_complex and
  sphere_s7_unit_octonions stay unverified: each has one sentence (the Hopf fibration with fibre S^1; the Hopf construction
  S^15 → S^8) whose passage was not read
- 2026-12-10 | Hatcher2002, online edition (the literature cache's `refs/hatcher_at.pdf`, sha256 bebb3032bf9021b9), text layer
  | Examples 4.45–4.47, pp. 377–379 (CP^1 = S^2 and S^1 → S^3 → S^2, p = z_0/z_1; S^3 → S^{4n+3} → HP^n, n = 1; S^7 → S^15 →
  S^8 from the octonions, p = z_0 z_1^{-1}, the non-associativity remark); §4.B pp. 427–428 (the three Hopf maps have
  Hopf invariant 1, CP^2, HP^2, OP^2; Adams: n = 2, 4, 8; the bundles (0,1,1), (1,3,2), (3,7,4), (7,15,8)); §4.2
  Exercise 31 (the split sequences π_n(S^4) ≅ π_n(S^7) ⊕ π_{n-1}(S^3), π_n(S^8) ≅ π_n(S^15) ⊕ π_{n-1}(S^7)); §4.J after
  Corollary 4J.4 (π_7(S^4) → π_8(S^5) is Z ⊕ Z_12 → Z_24, onto, kernel [ι, ι]) | notes sphere_s2_complex_projective_line,
  sphere_s4_quaternionic_projective_line, sphere_s8_octonionic_projective_line (citation_checked)
- 2026-12-10 | FaselPersonalCommunication2026, Jean Fasel's e-mail to Konrad Völkel of 2026-12-10 (cc Aravind Asok), read
  in Konrad's mailbox | five points: (1) Asok–Fasel Corollary 6 holds for j ≥ −3, "a typo"; (2) ABH Theorem 7.2.1: the
  right map onto for j ≥ d − 3, K^M_{d+2−j} trivial for j ≥ d + 3, so an isomorphism there, "probably the typo"; (3) ABH
  Theorem 7.2.2(3): for d = 2, 3 not of that form, the left-hand term more complicated (Asok–Fasel threefolds Theorem 3;
  for d = 3 the splitting paper's Theorem 3); (4) π_1(S^1 ∧ G_m^i) → K^MW_i: not onto for i = 0, onto for i = 1 (Morel's
  π_1(P¹)), an isomorphism for i = 2, unknown for i ≥ 3; (5) the A¹-degree of A² ∖ 0 stabilizes in characteristic ≠ 2 by
  the KO-degree map (his expectation), unknown in characteristic 2 | errata asok_fasel_2017_corollary_6_range,
  abh_2023_thm_7_2_1_isomorphism_clause, abh_2023_thm_7_2_2_part_3_small_d (resolved), morel_remark_5_42_degree_one_hurewicz,
  bachmann_2021_example_1_2_positive_characteristic (open, answer recorded); families af_ko_degree_onto_first_stem,
  abh_first_stem_punctured, abh_first_stem_punctured_high (new), abh_first_stem_s3, abh_first_stem_suspended,
  pi1_s1_gm_open, pi1_s1_gm_contractions_open; entries afw_pi_4_0_of_s_6_3, pi_3_2_of_s_3_2_sections
- 2026-12-10 | AsokFasel2014Duke, arXiv 1204.0770v5 (downloaded from arXiv for this check, sha256 e739f9d2a8230e0c),
  text layer | Theorem 3, p. 2 (k perfect, char ≠ 2: 0 → T′_4 → π_2(SL_2) → K^Sp_3 → 0, I^5 → T′_4 → S′_4 → 0, K^M_4/12 ↠
  S′_4, an isomorphism after 2-fold contraction); Theorem 3.3 | erratum abh_2023_thm_7_2_2_part_3_small_d (the case
  d = 2 Fasel names)
- 2026-12-10 | AsokFasel2015JAMS, arXiv 1209.5631v4 (the literature cache), text layer | Theorem 3, p. 3 (k infinite
  perfect, char ≠ 2: 0 → F_5 → π_3(A³ ∖ 0) → GW^3_4 → 0, F_5 a quotient of T_5, T_5 → F_5 an isomorphism after 4-fold
  contraction) | erratum abh_2023_thm_7_2_2_part_3_small_d (the case d = 3 Fasel names)

## Log, 2026-12-10 (Claude, the notes: the twelve doubts of the language pass, resolved against the sources)

The language pass over the notes (2026-12-10) left twelve places where a sentence looked wrong or unclear. Each was
read at its locator by claude-fable-5-2, from the literature cache. No verification level changed: the note
`beyond_c2_a_torsion_period` stays `unverified` (no source states its period), the others were `citation_checked` and
stay so with the corrected wording. Three doubts needed no source: `sphere_s0_unit_reals` loses the clause "which is
why they come first among the spheres" (it said nothing checkable); the pointer of `thomas_zahler_gamma_1` to
`mrw_beta_family_nonzero` is right, since that family's statement records Theorem 2.12 c) beside b); the title of
`james_two_primary_orders` and the representation in `segal_c2_weight_zero_splitting` change a letter only ($n$ for
$m$, as in the note's text; $U$ for Segal's $W$, to keep it apart from $W_H$).

- 2026-12-10 | HellerOrmsby2014Galois, arXiv 1401.4728v3 (the literature cache, sha256 2abcb7ff77956fb9), text layer |
  Corollary 1.3 and the paragraph before it, pp. 2–3 | Araki and Iriye "compute the groups π_m S_{C_2} for m ≤ 8";
  "If k is a real closed field, then π_m(S_k)^∧_2, 0 ≤ m ≤ 8, is the 2-completion of the values displayed in the
  following table" | note beyond_real_closed_fields: the groups it lists (Z², …, (Z/240)² ⊕ Z/16 ⊕ Z/2, (Z/2)⁷) are
  the table's, before completion; the wording said they were the 2-completions
- 2026-12-10 | BehrensShah2020, arXiv 1908.08378v3 (the literature cache, sha256 2a212186ba4342d1), text layer | (7.3),
  footnote 8, Theorem 7.4 and its proof, p. 27 | footnote 8: π_{i,j} and λ_{i,j} are indexed by the paper's bigrading,
  "not Landweber's"; proof: outside the region λ_{i,j} → (π_{i,j})_{a-tors} is an isomorphism and "James periodicity
  implies" λ_{i,j} ≅ λ_{i,j+2^{γ(i−1)}} | note beyond_c2_a_torsion_period (one notation: λ^S_{w,s−w}, written
  λ_{s,w} by Behrens–Shah); erratum behrens_shah_thm_7_4_period
- 2026-12-10 | Iriye1982, journal scan (the literature cache, sha256 8886bccca249595f) | Table 2, p. 743 (PDF p. 12),
  page image at 130 and 260 dpi, all rows | rows 4–13 by q mod 8 (rows 0–3 as logged on 2026-12-06): 4: 2,0,0,8,2,0,2,16;
  5: 2,0,0,8,2,0,2,16; 6: 2²,2,0,8,4,0,2²,16+2; 7: 2³, 240+2, 2, 240+4, 2², 240, [6(16): 2; 14(16): 2²], [7(16):
  240+16+2; 15(16): 32+120+2]; 8: 2⁵, 2⁴, 4, 8, 2⁴, 2³, [6(16): 4; 14(32): 4+2; 30(32): 4²], [7(16): 16+2; 15(16):
  32+2]; 9: 2³, 2⁷, 8+2, 8, 2², 2⁵, [6(16): 4+2; 14(32): 4+2²; 30(64): 4²+2; 62(64): 8+4+2], [7(16): 16+2; 15(32):
  32+2; 31(32): 64+2]; 10: 2+3, 2⁴, 8+2²+3, 8, 3, 2², [6(16): 2³+3; 14(32): 2⁴+3; 30(64): 4+2³+3; 62(64): 8+2³+3],
  [7(16): 16; 15(32): 32; 31(64): 64; 63(64): 128]; 11: 2, 504+2², 8+2, 8²+63, 0, 504, [6(16): 2²; 14(32): 2³; 30(64):
  4+2²; 62(128): 8+2²; 126(128): 16+2²], [7(16): 32+252; 15(32): 64+252; 31(64): 128+252; 63(64): 256+252]; 12: 2, 2²,
  8, 8, 0, 0, [6(16): 2; 14(32): 2²; 30(64): 4+2; 62(128): 8+2; 126(128): 16+2], [7(16): 16; 15(32): 32; 31(64): 64;
  63(128): 128; 127(128): 256]; 13: 2, 2²+3, 8, 8+3, 0, 3, [6(16): 2; 14(32): 2²; 30(64): 4+2; 62(128): 8+2; 126(128):
  16+2], [7(16): 16+3; 15(32): 32+3; 31(64): 64+3; 63(128): 128+3; 127(128): 256+3] | the minimal periods of rows 0–13
  are 2, 4, 4, 8, 8, 8, 8, 16, 32, 64, 64, 128, 128, 128, which is 2^{γ(s+1)} in every row; the printed 2^{γ(s−1)} is 1,
  1, 2, 4, 4, 8, 8, 8, 8, 16, 32, 64, 64, 128, equal to them only for s = 5, 6, 13. Note beyond_c2_a_torsion_period and
  erratum behrens_shah_thm_7_4_period: "too small for s ≤ 3" becomes "for s ≤ 4 and 7 ≤ s ≤ 12"; new counterexamples
  s = 4 ((4,1): Z/8, (4,−3): Z/16, both cells in the atlas with these a-torsion summands) and s = 7 ((7,1): Z/2,
  (7,−7): (Z/2)²); the range of Landweber's "m > n" reading, 2^{γ(s)}, fails at s = 0, 1, 3, 7, 8, 9, 11
- 2026-12-10 | Hoyois2024MotivicSphere, arXiv 2410.16757v1 (the literature cache, sha256 fdea25cf1cc36209), text layer
  | Proposition 5.6 and Remark 5.7, p. 10 | "If −1 is a unit sum of squares in each henselian local ring of S, then
  ⟨−1⟩ = 1 in MS_S[1/2]"; the condition "holds in Z[i]^h_(1+i) but fails in Z/4. We do not know whether ⟨−1⟩ = 1 in
  MS_{Z/4}[1/2]" | note hoyois_sphere_without_a1: 2 is inverted in the category, not in the ring Z/4 (the wording
  "over Z/4 with 2 inverted" read as the zero ring); the passage is now cited on the note
- 2026-12-10 | Browder1969, journal scan (the literature cache, sha256 c193503233aa6885), text layer | pp. 157 and 178
  | p. 157: Haefliger showed that Kervaire's invariant and "the invariant of Pontrjagin [17] for 2, 6, and 14
  dimensional framed manifolds" could be defined in a common fashion; Pontrjagin's invariant is nonzero for certain
  framings on S¹×S¹, S³×S³ and S⁷×S⁷; p. 178: "the framed S¹×S¹, S³×S³, and S⁷×S⁷ of Pontrjagin" | note
  kervaire_invariant_one: the attribution of the three framed manifolds to Pontryagin is Browder's and is now worded
  so; Pontrjagin's book ([17]) was not read
- 2026-12-10 | Ravenel2003, online PDF of the second edition (6 March 2008; the literature cache, sha256
  f3a092a9ba02c5df), text layer | Theorem 1.1.14 and the paragraph after Theorem 1.1.13, p. 5 (PDF p. 17) | "The image
  of J is also known to a direct summand"; "For p ≥ 3 the p-component of coker J has the following generators in
  dimensions ≤ 3pq − 6 (where q = 2p − 2), each with order p": β₁ ∈ π_{pq−2}, α₁β₁ ∈ π_{(p+1)q−3}, β₁² ∈ π_{2pq−4},
  α₁β₁² ∈ π_{(2p+1)q−5}, β₂ ∈ π_{(2p+1)q−2}, α₁β₂ ∈ π_{(2p+2)q−3}, β₁³ ∈ π_{3pq−6} | notes
  odd_torsion_outside_image_of_j (the theorem covers every stem up to 3pq − 6; the comparison with the atlas is
  restricted to the stems where it has the whole group: below 91 all but 70, 71, 84–87, 90, recomputed from the built
  data, no mismatch) and three_primary_classes_stems_31_80 ("β₁ and six further classes")
- 2026-12-10 | Rondigs2016EtaInverted, arXiv 1602.08798v3 (the literature cache, sha256 f93e31dd33a7fed5), text layer |
  Introduction, pp. 1–2 | Guillou and Isaksen's work "computes π_{n+k,n} 1^∧_2[1/η] for all integers n and k over the
  complex and real numbers [10], [11]. It implies that π_{n+3,n} 1^∧_2 is nontrivial"; "The next task is to determine
  π_{n+3,n} 1[1/η]" | note eta_inverted_sphere: the nonvanishing is that of the 2-completed η-inverted sphere; as
  printed (without [1/η]) and read for every n, it would contradict the atlas's cells π_{4,1} = π_{5,2} = 0 over C,
  2-completed (table dugger_isaksen_c_motivic_mw_stems_3_4)
- 2026-12-10 | Guillou–Isaksen, *The η-local motivic sphere*, arXiv 1406.7733v1 (not an atlas reference; the literature
  cache, sha256 7ea01e3291d41ed6), text layer | Conjecture 1.3 and Remark 1.4, pp. 2–3 | conditional on Conjecture
  1.2: π_{*,*}(S^{0,0}[η^{−1}]) ≅ F_2[η^{±1}, μ, ε]/ε² (2-complete), η, μ, ε of degrees (1,1), (9,5), (8,5); so
  Milnor–Witt stem 3 is F_2[η^{±1}]·ε, one Z/2 in every weight (the last step is the atlas's arithmetic) | note
  eta_inverted_sphere (verification note)
- 2026-12-10 | Guillou–Isaksen, *The η-inverted R-motivic sphere*, arXiv 1510.01283v2 (the literature cache, sha256
  7bd2ec1a100f6f88; since the erratum below the reference GuillouIsaksen2016EtaInvertedR), text layer; Theorem 1.1 also on the page image of p. 2 (150 dpi) |
  Introduction, p. 1; Theorem 1.1, p. 2; Theorem 6.2, Corollary 6.3 and Table 5, pp. 13–14 | "In [AM] and [GI], the
  η-inverted C-motivic 2-completed stable homotopy groups … were explicitly computed to be F_2[η^{±1}][μ, ε]/ε²";
  Theorem 6.2: over R the ring is generated over Z_2[η^{±1}] by 1 and P^{2^{n−1}k}λ_n (n ≥ 2, k ≥ 0), in the
  Milnor–Witt (2^{n+1}k + 2^n − 1)-stem, annihilated by 2^{n+1}; Table 5: Milnor–Witt stem 3, generator λ_2,
  2³-torsion. Theorem 1.1 (2) and Corollary 6.3 print "k > 1" for the (4k − 1)-stems, which leaves out the 3-stem that
  Theorem 6.2, Table 5 and the introduction ("the generator of the Milnor-Witt 3-stem") contain | note
  eta_inverted_sphere (verification note): Z/8 in every weight over R, agreeing with the 2-part of the atlas's family
  bh_eta_periodic_over_r_4n_minus_1
- 2026-12-10 | Hopkins2002ICM, arXiv math/0212397v1 (the literature cache, sha256 e50925e0a8415928), text layer | §5.2,
  proceedings' pp. 294–295 | "The obstruction to the existence of an x′ with residue 1 is the Yoneda class ν of this
  extension"; "12ν = 0. In fact the group H¹(G; A_4) is cyclic of order 12 with ν as a generator. The group π_3 tmf =
  Z/24 is assembled from H¹(G; A_4) and H³(G; A_6) = Z/2, and sits in an exact sequence 0 → H³(G; A_6) → π_3 tmf →
  H¹(G; A_4) → 0" | note tmf_and_24: "a class of order 12, extended by a Z/2" becomes "it generates a group of order
  12, the quotient of π_3 tmf by a Z/2"
- 2026-12-10 | Bredon1968, scan of the proceedings volume (the literature cache, sha256 a04e1a8e75f07b7c), text layer |
  the paragraphs after Theorem B (p. 283), after Theorem C (p. 284) and after the Corollary (p. 285) | "This result is
  best possible (stably) in the sense, for example, that if j = 1 and d < 4 then any value of {f^G} ∈ π_1 is
  possible"; "This result is best possible in the sense that, for example, if j = 1 and k = 1 or k ≡ 0 (4) then such
  maps f exist (when n and t are sufficiently large; see [3]) with {f} ≠ 0"; of the Corollary: "in the stable
  category it is best possible" | note bredon_fixed_and_underlying_images: "best possible stably" is said of both
  theorems, no longer of the coweight 3 clause alone
- 2026-12-10 | HatcherVBKT (the literature cache's `refs/hatcher_vbkt.pdf`, sha256 04282b30dfa63051), text layer |
  Theorem 4.7 and the two sentences after it; the end of its proof | "e(J_C f) = ±β_k/k where β_k is defined via the
  power series x/(e^x − 1) = Σ_i β_i x^i/i!"; "The numbers β_k are known in number theory as Bernoulli numbers"; β_1 =
  −1/2 | notes bernoulli_denominators and zeta_values_and_j now write B_k, as e8_and_240 does (Hopkins's B_{2k}, the
  same numbers: −B_4/8 = 1/240); β_k stays the name of the classes of the beta family
- 2026-12-10 | IsaksenWangXu2023, arXiv 2001.04511v3 (the literature cache, sha256 f79cf973414fb3c1), text layer | §1.4,
  the paragraph before Theorem 1.5 | Θ_n "has a subgroup Θ^{bp}_n, which consists of homotopy spheres that bound
  parallelizable manifolds" | note exotic_spheres_and_zeta now writes bP_{n+1}, Kervaire–Milnor's name for this
  subgroup, as exotic_spheres_and_coker_j does

## Log, 2026-12-10 (Claude, the errata found while reading for the note on the η-inverted sphere)

Konrad, 2026-12-10: the two passages found on the way are entered as errata. Read by claude-fable-5-2 on the page
images, from the literature cache.

- 2026-12-10 | GuillouIsaksen2016EtaInvertedR, arXiv 1510.01283v2 (the last arXiv version; sha256 7bd2ec1a100f6f88),
  page images at 130 dpi | abstract, p. 1; Theorem 1.1, p. 2; Theorem 6.2 and Corollary 6.3, p. 13; Table 5, p. 14 |
  abstract: "the Milnor-Witt (4k−1)-stem has order 2^{u+1}", u the 2-adic valuation of 4k, no range of k; Theorem 1.1
  (2): "If k > 1, then the η-inverted Milnor-Witt (4k − 1)-stem is isomorphic to" Z/2^{u+1}[η^{±1}], and (3): the
  n-stem "is zero otherwise"; Corollary 6.3: the sentence of (2) again, with "If k > 1"; the paragraph after Theorem
  1.1: all the groups are built from 2 and "the generator of the Milnor-Witt 3-stem"; Theorem 6.2 and Table 5 as
  logged above (λ_2 in stem 3, 2³-torsion) | erratum gi_2016_thm_1_1_k_range (misprint, resolved by Theorem 6.2 and
  Table 5: k ≥ 1 is meant; that Theorem 6.2 has one generator in each stem 4j − 1, j ≥ 1, is the atlas's count, from
  2^{n+1}k + 2^n − 1 = 2^n(2k + 1) − 1); the journal version was not compared. The reference's journal data are those
  of the arXiv record (Algebr. Geom. Topol. 16 (2016) 3005–3027, DOI 10.2140/agt.2016.16.3005), not checked
- 2026-12-10 | Rondigs2016EtaInverted, arXiv 1602.08798v3 (the last arXiv version; sha256 f93e31dd33a7fed5), page
  images of p. 2 (140 dpi) and p. 9 (130 dpi) | Introduction, p. 2; Theorem 4.10 and the paragraph after it, p. 9 |
  p. 2 as logged above: "It implies that π_{n+3,n} 1^∧_2 is nontrivial", the group printed without [1/η], between a
  sentence on π_{n+k,n} 1^∧_2[1/η] and one on π_{n+3,n} 1[1/η]. Theorem 4.10 (Andrews–Miller): "Over C, the graded
  ring π_{*,*} 1[1/η] is isomorphic to the ring" F_2[η, η^{−1}, σ, μ_9]/ησ² with |η| = (1,1), |σ| = (7,4), |μ_9| =
  (9,5); after it: over C, 1[1/η] "is already 2-complete" | erratum rondigs_2016_third_line_eta_inverted: with
  [1/η] the sentence holds for every n; as printed it holds over C for n ≥ 4 (η^{n−4}σ ≠ 0, the atlas's step from
  Theorem 4.10) and fails for n = 1, 2, where the atlas's cells π_{4,1} and π_{5,2} are 0 (Dugger–Isaksen's chart, as
  read on 2026-12-04, not re-read). First entered as kind unclear, open, because of the reading as printed; the same
  day a misprint, resolved, on Konrad's word ("Make it a misprint"): [1/η] is missing, and the paper's own text
  gives that reading (the sentences before and after, Theorem 4.10). v1, v2 and the published version were not
  compared, and the author was not asked. Note eta_inverted_sphere: Theorem 4.10 is now cited for the complex
  numbers, where the computation is Andrews–Miller's theorem and Guillou–Isaksen's first paper has it as Conjecture 1.3

## Log, 2026-12-11 (Claude, three sources read together: Bachmann–Burklund–Xu, the Asok–Bachmann–Hopkins survey, Balderrama–Pstrągowski)

Only what the papers state enters. Read by
claude-opus-5-5 from the literature cache, page images at 110 dpi where marked. arXiv's records were checked on
2026-12-11: each paper has only a v1. All three are about $\mathbb{C}$ or about fields with all $\ell$-power roots of
unity; values completed at $\ell$ and $\eta$ are not atlas values except where the completion is the $\ell$-completion.

- 2026-12-11 | BachmannBurklundXu2025, arXiv 2503.12060v1 (sha256 cdd11e5a0fae4631) | §1.1, p. 1 (text layer);
  Theorem 1.1, Remark 1.2, §1.2, p. 2 (page image); §§1.3–1.5, pp. 2–3 (text layer); Corollary 7.25, Example 7.28,
  Proposition 7.33, pp. 46–48 (p. 47 on the page image); §8 introduction, Proposition 8.1, Remark 8.2, Theorem 8.3
  with (1), (2) and its proof, Remark 8.4, pp. 48–51 (pp. 50–51 on the page images); Theorem 8.10, p. 53 (text layer) |
  p. 1: over an algebraically closed field of characteristic $\neq\ell$ the $(\ell,\eta)$-completed stems are the
  $\ell$-completed synthetic stems (attributed on p. 2 to Gheorghe–Isaksen–Krause–Ricka, §6, not re-read). Theorem 8.3:
  $k$ Tate-orientable (all $p$-power roots of unity), characteristic $\neq p$:
  $\pi_{**}(\mathbb{1}^\wedge_{p,\eta})(k)\simeq K^{MW}_*(k)^\wedge_{p,\eta}\hat\otimes\pi_{**}(\mathbb{1}^\wedge_{p,\eta})(\mathbb{C})$,
  $K^{MW}_*(k)^\wedge_{p,\eta}$ free, derived completion = naive completion. Remark 8.2:
  $K^{MW}_*(\mathbb{C})^\wedge_{2,\eta}\simeq\mathbb{Z}_2[\eta]/2\eta$, $\mathbb{Z}_p$ for $p$ odd. Proof of Proposition
  8.1(3), p. 50: for $p$ odd $\eta=0$ there. Example 7.28(3): for a separably closed field the comparison functor from
  the Galois approximation $\mathcal{SH}(e)^{\wedge\mathrm{cell}}_{\ell,\eta}$ is an equivalence. Theorem 8.10 concerns
  fields with $\mu_{p^n}$, $n<\infty$, as a statement about $1_k/(p^i,\eta^j)$ in an abstract category: no cell. |
  rule bbx_alg_closed_negative_stems (citation_checked: the specialization to algebraically closed $k$, the computation
  $K^{MW}_*(k)^\wedge_{2,\eta}=\mathbb{Z}_2[\eta]/2\eta$ from $\mathrm{GW}(k)=\mathbb{Z}$, $\mathrm{W}(k)=\mathbb{Z}/2$ and
  divisible $K^M_{\geq1}(k)$, and the use of Hu–Kriz–Ormsby's Theorem 1 in characteristic $0$ are the atlas's steps);
  note bbx_alg_closed_as_over_c; reference note. The values over $\mathbb{C}$ (2-complete, from Isaksen and others via
  Hu–Kriz–Ormsby) agree with Theorem 8.3 at $k=\mathbb{C}$: nothing to compare differs. Not entered: the 2-complete values
  over $\mathbb{C}$ on the base `alg_closed` (no transport between bases), anything in positive characteristic or over
  fields that are not algebraically closed (only $(\ell,\eta)$-completed groups, and no base for them).
- 2026-12-11 | AsokBachmannHopkins2026Survey, arXiv 2607.26190v1 (sha256 ea4acfb8638721b8) | Question 1, Theorems 3
  and 4, footnote 1, p. 2 (page image); pp. 1, 3–17 (text layer: §1 complete); Theorem 1.4.9, p. 13 (page image);
  Remark 1.5.3, p. 16 (page image); §§2.3–2.4, pp. 24–26 (text layer) | Theorem 3: for $n\geq m$ the map
  $\mathrm{Hom}_*(\mathrm{S}^n_{\mathbb{C}},\mathrm{S}^m_{\mathbb{C}})/\sim_{\mathbb{A}^1}\to\pi_n(S^m)$ is surjective.
  p. 3: no complete proofs of the main theorems, the method is illustrated in a simpler setting (Theorem 1.5.1,
  $[X,\mathrm{BSL}_r]\to[X^{an},\mathrm{BSU}(r)]$ bijective for $X$ even cellular), Remark 1.5.3: Theorem 3 approached
  the same way. Theorem 1.4.9 (Bachmann–Hopkins, no reference): MGL-pure Tate objects are preserved by
  $\mathrm{MGL}[\Omega^\infty_{\mathbb{P}^1}-]$ and $r_{\mathbb{C}}\Omega^\infty_{\mathbb{P}^1}=\Omega^\infty r_{\mathbb{C}}$;
  called the resolution of the Wilson space hypothesis. p. 6: $S^{i+j,j}=S^i\wedge\mathbb{G}_m^{\wedge j}$,
  $Q_{2n-1}\simeq S^{2n-1,n}$, $Q_{2n}\simeq S^{2n,n}$. Theorem 1.3.1 = Asok–Bachmann–Hopkins 2023, Theorem 1 (already
  in the atlas). Theorem 2.3.1 (holomorphic representatives) and Theorem 2.4.1 (vector bundles) concern no cell. |
  map rule abh_quadrics_complex_realization_onto (status announced; citation_checked means the survey states it; the
  factorization through $[\mathrm{S}^n_{\mathbb{C}},\mathrm{S}^m_{\mathbb{C}}]_{\mathbb{A}^1,*}$ and the region are the
  atlas's); errata abh_survey_c_times_indices (unclear: the printed $[S^{2m-2,m-1},S^{2m-1,m-1}]$ has Milnor–Witt stem
  $-1$; reading $S^{2m-1,m}$ gives $K^{MW}_1(\mathbb{C})=\mathbb{C}^\times$) and abh_survey_bijectivity_claim (unclear: no
  precise bijectivity statement); note beyond_algebraic_vs_topological_quadrics. Cross-check: on the 126 quadric cells of
  the window over $\mathbb{C}$ no atlas value contradicts surjectivity (where both sides are known, e.g.
  $\pi_{8,4}(S^{6,3})(\mathbb{C})=\mathbb{Z}/2\oplus K^M_1(\mathbb{C})/24=\mathbb{Z}/2\to\pi_8(S^6)=\mathbb{Z}/2$).
- 2026-12-11 | BalderramaPstragowski2026Malcev, arXiv 2601.08802v1 (downloaded 2026-12-11 from arxiv.org; sha256
  5f54fae32e6e5da7) | abstract, pp. 1–10 (text layer), p. 3 (page image); §9.5, pp. 77–79 (text layer) | the
  unstable cofibre-of-$\tau$ formalism is the subject of the sequels II and III; p. 3: forthcoming work of Bachmann and
  Hopkins on the motivic Wilson space hypothesis relates $\mathbb{C}$-motivic spaces to even $MU$-synthetic spaces;
  Definition 9.5.10 ($R$-synthetic spaces), Example 9.5.4 ($MU$ has free loop spaces, after Wilson). No statement about
  motivic spheres or their groups | note beyond_algebraic_vs_topological_quadrics; reference note. Paper II (arXiv
  2601.08812) exists and was not read.

## Log, 2026-12-11 (Claude, base rules: Wilson–Østvær re-read for the base change from ℂ)

For the base rules of SPEC §13.29. Bachmann–Burklund–Xu as in the log above (same day), not re-read; Hu–Kriz–Ormsby as
logged on 2026-12-04.

- 2026-12-11 | WilsonOstvaer2017, arXiv 1601.06398v2 (sha256 ae91ca966504ce10) | Proposition 5.10, p. 14 (page image);
  Propositions 5.14 and 5.15, p. 15 (text layer); Lemma 6.4 and its proof, pp. 17–18 (text layer, the end on the page
  image of p. 18); Theorem 6.6 and its proof, p. 18 (page image); Theorem 1.1, p. 2 (text layer) | Proposition 5.10:
  $F$ of characteristic $p\neq\ell$, $X$ cellular of finite type; if $\ell>2$ and $F$ has finite mod $\ell$
  cohomological dimension, or $\ell=2$ and $F[\sqrt{-1}]$ has finite mod 2 cohomological dimension, the motivic Adams
  spectral sequence converges to $\pi_{s,w}(X^\wedge_H)$, and $X^\wedge_H\simeq X^\wedge_\ell$. Lemma 6.4: an extension
  $k\to K$ of algebraically closed fields of characteristic $0$ induces $\pi_{s,w}(k)\cong\pi_{s,w}(K)$ for $w\geq0$;
  its proof shows $\pi_{**}(\mathbb{1}^\wedge_H(k))\cong\pi_{**}(\mathbb{1}^\wedge_H(K))$ from the isomorphism of
  $E_2$-pages, and that Propositions 5.14 and 5.15 identify $\pi_{s,w}(\mathbb{1}^\wedge_H)$ with
  $\pi_{s,w}(\mathbb{1})^\wedge_\ell$ for $s\geq w\geq0$. Theorem 6.6: $\overline{F}$ algebraically closed of
  characteristic $p$, $\ell\neq p$: $\pi_{s,w}(\overline{F})^\wedge_\ell\cong\pi_{s,w}(\mathbb{C})^\wedge_\ell$ for
  $s\geq w\geq0$; its proof compares $\overline{F}\leftarrow W\to\overline{K}$ on $E_2$-pages. | base rules
  `wo_alg_closed_char_p_from_c` (citation_checked; reading Theorem 6.6, a statement about $G^\wedge_\ell$, as one about
  the 2-completed sphere is the atlas's step, from Propositions 5.10, 5.14, 5.15 as the proof uses them) and
  `bbx_alg_closed_char0_from_c` (Lemma 6.4's proof and Proposition 5.10 as a second argument beside Bachmann–Burklund–Xu
  with Hu–Kriz–Ormsby). Not entered: the proofs give $\pi_{**}(\mathbb{1}^\wedge_2(\overline{F}))\cong
  \pi_{**}(\mathbb{1}^\wedge_2(\mathbb{C}))$ in every bidegree, but the theorem states $s\geq w\geq0$; the rule keeps the
  stated region. Lemma 6.4 is an integral statement ($w\geq0$); the atlas has no integral base rule (SPEC §13.29: base
  rules carry completed values only), so it is not used integrally.

## Log, 2026-12-11 (Claude, the 2026 resolution claim and the characteristic restrictions; nothing changes level)

Konrad (2026-12-11) reports that the GitHub mirror of the resolution release was verified by con-leche, and asks
whether that changes anything, in particular about inverting $p$. Two questions: what the public record of the check
says, and why each source behind a characteristic restriction of the atlas assumes characteristic $0$ or inverts $p$.
All papers read as text: from the literature cache, Zargar from arXiv. No level, status or value changed: the note
`beyond_char_p_inverted_and_resolution_2026` stays `unverified` by Konrad's rule of 2026-12-07, and the effort
`resolution_lean_2026` stays `announced`.

The record of the check:

- 2026-12-11 | GitHub mirror `CBirkbeck/resolutionOfSingularities`, commit 35194a3e (9 Dec 2026), through the GitHub
  API | README; `Comparator/README.md`, `Challenge.lean`, `Statements.lean`, `Solution.lean`; `comparator.json`;
  `Verification/FormalConjecturesResolution.lean`; `Desingularization/ResolutionOverPerfectFields.lean`;
  `Desingularization/Statements.lean`, ll. 1–200; the proof declarations' types; pull requests 1–10 and issue 7 with
  their comments | `Scheme.HasResolution sX` (Formal Conjectures e1528c8, restated verbatim): an integral $Y$ and a
  proper $f\colon Y\to X$ with $f\circ s_X$ smooth and $f$ birational over $X$; no isomorphism over the regular
  locus, no normal crossings, not projective, not functorial. `HasRegularResolution` (the challenge over
  $\mathbb{Z}$): the same with regular stalks in place of smooth. `Desingularization.ResolutionOverPerfectField`:
  $W$ integral with regular stalks, $\pi$ proper, an isomorphism over a nonempty open $U$ that is exactly the regular
  locus. `Desingularization.ResolutionInt` = `ResolutionOver ℤ`: for reduced separated $X$ of finite type, a strict log
  resolution with boundary the singular locus (the blowup of an ideal supported there, $W$ regular, the inverse image
  of the singular locus strict normal crossings, an isomorphism over the normal-crossings locus of the boundary).
  `comparator.json` permits propext, Quot.sound, Classical.choice. PR 1 (Brasca, merged 2026-12-07): the axioms
  printed are those three, "Not done: an independent leanchecker replay". PR 9 (merged 2026-12-09): the sandboxed
  comparator accepted both challenges, statement matching, axiom check and Lean's standard kernel passed. PRs 5 and 10
  (Lynch): `lake comparator` passed, both theorems, the three axioms. Issue 7: the characteristic-$0$ part compiled,
  same axioms, no replay. The Comparator README describes `--paranoid` ("the external kernels bundled with Lean"); no
  record that it or con-leche was run on this repository. | effort `resolution_lean_2026` (where, checked, note);
  reference `ResolutionLean2026` (note)
- 2026-12-11 | Searched for a con-leche record | math.mit.edu/~drew/ (verification pages for RH, the shorter RH
  proof, the exotic 4-sphere; none for resolution; no `resolution` directory), the mirror's issues and pull requests,
  `leanprover/con-leche` (README, OVERVIEW §0–1, perf data, issues), Formal Conjectures' `ResolutionOfSingularities.lean`
  on main (still `research open`), GitHub search | none found; the release page still behind a bot check | effort note
- 2026-12-11 | arXiv search (abstracts: resolution of singularities, positive characteristic, Lean) | no human-written
  preprint of the proofs. Chen–Ding, arXiv 2612.15456v1 (sha256 0c1141b41fda1ccc), pp. 1–3: assume the December 2026
  theorems (Hypothesis 1.1) to prove Claborn–Fossum vanishing and $L_*\cong\bigoplus_n\pi_{2n,n}\mathrm{MGL}_R$ for
  regular local rings; over fields they cite Bachmann–Hopkins for the latter; AI use disclosed (§1.1) | reference note
  only; not about a field, so no atlas cell

The reasons for the characteristic restrictions (grouping is the atlas's):

- 2026-12-11 | Hoyois2015, arXiv 1210.7182v5 (sha256 7f35ebaccf2172d9) | Introduction p. 2; §5, Lemma 5.8 p. 18; §8
  opening p. 32 | in characteristic $p$ only $\mathrm{MGL}/(a_1,\dots)[1/p]\simeq H\mathbb{Z}[1/p]$; to remove $[1/p]$ it
  would suffice to compute $H\mathbb{Z}/p\wedge\mathrm{MGL}/(a)\to H\mathbb{Z}/p\wedge H\mathbb{Z}$ over $\mathbb{F}_p$,
  and the methods for $\ell\neq p$ (symmetric powers, resolution) "all fail when $\ell=p$"; "if Theorem 7.12 is true
  without inverting $c$, then so are all the results in this section" | note (reason (b): motivic cohomology at $p$)
- 2026-12-11 | HoyoisKellyOstvaer2013, arXiv 1305.5690v2 (sha256 0dddaac03808fdfb) | Abstract p. 1; §1 pp. 2–3;
  §3.1 p. 16 | for $\ell\neq\operatorname{char}$, Voevodsky's proof with étale realization and Gabber's alterations
  ($\ell$dh topology) in place of resolution, which "is only known to hold for fields of characteristic zero" | note
  (alterations in place of resolution, for $\ell\neq p$ only)
- 2026-12-11 | RondigsSpitzweckOstvaer2019, arXiv 1604.00365v2 (sha256 21bcedbb55b2d97b) | Definition 2.1, Remark
  2.2 p. 5; Lemma 3.26 p. 27 | compatibility = Hopkins–Morel–Hoyois for $\Lambda$, $f_1M\Lambda=0$, weight-zero
  cohomology; no mention of resolution | `rso_*`, `motivic_stable_pi_*` (char 0 and char $p$): reason (b)
- 2026-12-11 | RondigsSpitzweckOstvaer2024, arXiv 2103.17116v1 (sha256 a946739342d7f4df) | §1 pp. 2–4 | Theorem 1.1
  over any field of exponential characteristic $c\neq2$ with $\Lambda=\mathbb{Z}[1/c]$; "It is unclear whether the
  restriction on $c$ is necessary", the Steenrod algebra at the characteristic "may be required" | `rso_second_stem_*`,
  `rondigs_second_stem*`, `motivic_stable_pi_3_1`, `_6_4*`: reason (b)
- 2026-12-11 | Rondigs2019Moore, arXiv 1910.00834v1 (sha256 0add9c3358b6b17c) | Theorem 2.2 p. 2; pp. 4 and 7 (text
  layer) | Röndigs–Spitzweck–Østvær's theorem "after inverting $e$"; no own reason | reason (b), inherited
- 2026-12-11 | OrmsbyOstvaer2014, arXiv 1310.2970v2 (sha256 cc5f294204eab1a8) | §1 p. 1; §1.4 p. 5; §3.1 pp. 7, 10 |
  slices of $\mathrm{MGL}[1/p]$ by Hopkins–Morel–Hoyois; in characteristic $p$ the convergence argument needs the dual
  Steenrod algebra of Hoyois–Kelly–Østvær, $\ell\neq p$ | `oo_*`, `motivic_stable_pi_*_low_dim*`,
  `ormsby_ostvaer_finite_field_first_stem`: reason (b)
- 2026-12-11 | OrmsbyRondigsOstvaer2017, arXiv 1704.04744v1 (sha256 e6e27de1493c6d4b) | §1 p. 2 and footnote 1;
  Convention 1.7 p. 3 | inverts $q$ throughout, methods of Röndigs–Spitzweck–Østvær; no reason given | `oro_vanishing_*`:
  reason (c), presumably inherited
- 2026-12-11 | OrmsbyRondigs2020, arXiv 1906.11670v2 (sha256 9e2d152f8b957aed) | Theorem 2.2 and footnote 3, p. 3 |
  the slices of $\eta^{-1}\mathbb{1}$ are known without inverting the characteristic: in odd characteristic $p$ acts
  invertibly on the Witt ring | `or_eta_periodic_witt*`: no restriction from resolution (the `[1/p]` marker of
  `or_eta_periodic_witt_fq` may be unnecessary by this footnote; not changed, for Konrad)
- 2026-12-11 | AnanyevskiyElmantoRondigsYakerson2023, arXiv 2310.00974v2 (sha256 3314f8f179567f48) | Abstract p. 1;
  Theorem A.2 p. 22; Remark A.4 p. 24 | "The conjectured Hopkins–Morel isomorphism in characteristic p provides a
  computation of the p-local motivic stable stems … Hence Theorem A.2 should hold without inverting the exponential
  characteristic" | `aery_uniform_torsion_bound`: reason (b)
- 2026-12-11 | AsokBachmannHopkins2023, arXiv 2306.04631v3 (sha256 d4bd95572c7e2c35) | Remark 2 p. 3; Proposition
  2.2.15 p. 17; Remark 5.2.3 p. 54; Theorem 5.2.7 p. 56; §5.4 pp. 57–59 (Theorem 5.4.5); Theorem 6.3.1 p. 67 |
  characteristic $0$ enters through resolution for singular quotients (Remark 5.2.3) and $|\Sigma_r|$ invertible
  (Theorem 5.2.7); in characteristic $p$, non-tame actions, handled in $\mathrm{DM}$ with Kelly's $\ell$dh results
  (§5.4); Theorem 6.3.1 holds with $\pi_*(X)$ uniquely $p$-divisible; Proposition 2.2.15 uses resolution (char 0) or
  Gabber's alterations | `abh_*` families and map rules: mixed (a) and (b); their stable input is
  Röndigs–Spitzweck–Østvær, reason (b)
- 2026-12-11 | AsokWickelgrenWilliams2017, arXiv 1507.05152v2 (sha256 c5f7e758eef83d38) | Theorem 4 p. 3; Remark
  5.2.4 pp. 47–48 | characteristic $0$ for complex realization; "can likely be weakened to … characteristic unequal
  to 2 via appeal to étale realization" | `aww_z24_line`: reason (b)
- 2026-12-11 | Levine2014, arXiv 1201.0283v4 (sha256 412519e196db70b2) | Abstract p. 1; Lemma 5.3 p. 13; Theorem 5.7
  p. 16; proof of Theorem 8.3 p. 25 | Betti realization; resolution for a cdh hypercover by smooth schemes;
  $\mathrm{DM}(k)\simeq$ $H\mathbb{Z}$-modules in characteristic $0$; Suslin–Voevodsky | `levine_weight_zero*`: mixed
  (a) and (b)
- 2026-12-11 | Levine2013, arXiv 1201.0279v2 (sha256 9566f8abd15fc191) | Theorem 4 and Remarks 2 p. 4; Remarks 6.2
  pp. 16–17; p. 21; Appendix A p. 24 | $[1/p]$ throughout, the $p$-torsion asked about; Bloch–Kato for $N$ prime to
  the characteristic; transfers for purely inseparable extensions after inverting $p$; resolution only identifies
  $\mathrm{SH}^{\mathrm{fin}}$ with the compact objects (the sphere is in $\mathrm{SH}^{\mathrm{fin}}$ regardless) |
  problem `voevodsky_slice_convergence`: reason (b)
- 2026-12-11 | WilsonOstvaer2017, arXiv 1601.06398v2 (sha256 ae91ca966504ce10) | Abstract p. 1; §1 p. 2 | the
  mod-$\ell$ motivic Adams spectral sequence with Hoyois–Kelly–Østvær's Steenrod algebra, $\ell\neq p$ |
  `wilson_ostvaer_fq_weight_zero`, `wo_weight_zero_alg_closed_char_p`: reason (b)
- 2026-12-11 | Zargar2019, arXiv 1705.03575v3 (sha256 b92d84b96cb0bb7e, from arXiv) | Abstract and Introduction
  pp. 1–3 | "The inversion of the exponential characteristic occurs in a number of places … Most importantly, it
  occurs when dealing with resolution of singularities in the spirit of de Jong and Gabber"; "étale cohomology does not
  behave well at the residue characteristics", no good cohomology theory at $p$ | `zargar_weight_zero_away_from_p`:
  mixed (a) and (b)
- 2026-12-11 | BachmannHopkins2026Characteristic, arXiv 2611.02320v1 (sha256 91211135ea497565) | Remark 1.1 p. 2;
  Theorems 1.2–1.5 pp. 2–3 | the lack of resolution "does not seem to be the primary stumbling block … no results like
  ours can be found in the literature, even conditional on resolution"; the dual Steenrod algebra and Hopkins–Morel over
  any base | note
- 2026-12-11 | BachmannBurklundXu2025 (as logged above, same day) | — | `bbx_alg_closed_char0_from_c`: characteristic
  $0$ only so that completion at $2$ and $\eta$ is the 2-completion (Hu–Kriz–Ormsby); no relation to resolution
- 2026-12-11 | Frankland–Spitzweck, arXiv 1711.05230v4 (sha256 384d969961e5eb15); Bachmann–Elmanto–Morrow,
  arXiv 2508.09915v1 (sha256 2912d8a61577e3f2); Cisinski–Déglise, arXiv 0912.2110v4 (sha256 ef936de6073bd110) |
  abstract p. 1; Remark 1.12 p. 7; index of resolution in §4.1 | Frankland–Spitzweck: for $p=\ell$ the conjectured dual
  Steenrod algebra is a retract of the actual one; Bachmann–Elmanto–Morrow: $\mathbb{A}^1$-motivic cohomology replaces
  Friedlander–Voevodsky's theory without resolution in characteristic $p$; Cisinski–Déglise use de Jong's alterations
  for rational coefficients | context only; no atlas cell rests on them

Result: no source behind a characteristic restriction of the atlas says the restriction is there only for lack of
resolution. Where a source names resolution or its replacements (Hoyois–Kelly–Østvær, Asok–Bachmann–Hopkins, Levine
2014, Zargar), it names other reasons beside it.

## Log, 2026-12-11 (Claude, Fasel's second e-mail: Theorem 7.2.2(3) at $d=3$, and the first stem of $(\mathbb{P}^1)^{\wedge2}$)

The follow-up question of 2026-12-10 asked whether the sequence of Asok–Bachmann–Hopkins' Theorem 7.2.2(3) holds on
$S^{3+d,d}$ at $d=3$ (and perhaps $d=2$), since Asok–Fasel–Williams give exactly that form for $\pi_4((\mathbb{P}^1)^{\wedge3})$.
Fasel answered on 2026-12-11; read that day. Theorem 7.2.2 re-read in the cached text of arXiv 2306.04631v3 (lines
around Theorem 7.2.2; the indices as on the rendered p. 70 read on 2026-12-07).

- 2026-12-11 | FaselPersonalCommunication2026b (e-mail of 11 December 2026) | first sentence | "You're right about
  $\pi_4((\mathbb{P}^1)^3)$": at $d=3$ the form of (3) holds, as Asok–Fasel–Williams prove at $r=0$ | erratum
  `abh_2023_thm_7_2_2_part_3_small_d` narrowed from $d=2,3$ to $d=2$ (title, statement, resolution, atlas choice,
  sources); families `abh_first_stem_s3`, `abh_first_stem_suspended` (statement, citation, verification note)
- 2026-12-11 | FaselPersonalCommunication2026b | second and third sentences | the form "is definitely not correct" for
  $\pi_3((\mathbb{P}^1)^2)$; "one can show" $\pi_3((\mathbb{P}^1)^2)=\KMW_4\oplus\pi_2(\mathbb{A}^2\smallsetminus0)$, not
  known to him in the literature | new family `fasel_first_stem_p1_wedge_2`, status `announced` (no proof given),
  `citation_checked` for the statement as written; the contractions for $r>0$ and the base (perfect field; the e-mail
  names none) are the atlas's
- 2026-12-11 | the indices, the atlas's reading | Theorem 7.2.2(3) at $d=2$ is about $\pi_{4+r,r}(S^{5,2})$, one simplicial
  suspension above $(\mathbb{P}^1)^{\wedge2}=S^{4,2}$; at $d=3$ the two coincide, $S^{6,3}=(\mathbb{P}^1)^{\wedge3}$. So
  the decomposition fills the neighbouring cells $\pi_{3+r,r}(S^{4,2})$ and leaves $\pi_{4+r,r}(S^{5,2})$ open | erratum
  resolution text; erratum `abh_2023_thm_7_2_2_part_2_even_d` (resolution text: consistent with reading (a), decides
  nothing without $\pi_{4,0}(S^{5,2})$)
- 2026-12-11 | the atlas's step | contracting Asok–Fasel–Williams' $0\to\KM_5/24\to\pi_{4,0}(S^{6,3})\to\GWsh^3_4\to0$
  $r$ times gives the form of (3) at $d=3$ for every $r\geq0$; at $r=5$ it gives $\mathbb{Z}/24$, as
  `afw_pi_9_5_of_s_6_3` has | erratum text; the cells $1\leq r\leq4$ are not entered

The vocabulary gained the cell symbol `pi_mot_unstable` ($\pi_{a,b}(S^{p,q})$, a cell of the motivic unstable atlas),
so that the new family's value is a term.

## Log, 2026-12-11 (Claude, a misprint in Morel's book found while formalizing his Lemma 2.10)

Konrad, 2026-12-11: the passage found on the way gets a misprint entry. Read by claude-fable-5-2 on the page image, in
Konrad's library copy.

- 2026-12-11 | Morel2012, the author's manuscript (296 pages; sha256 e9b7ffedf4237f64), page image of p. 65 at
  110 dpi | §2.1, Lemma 2.9 and the text after it down to Lemma 2.10 | Lemma 2.9: $GW(F)$ is generated by the
  $\langle u\rangle$, with the relations (i) $\langle u(v^2)\rangle=\langle u\rangle$, (ii)
  $\langle u\rangle+\langle-u\rangle=1+\langle-1\rangle$, (iii)
  $\langle u\rangle+\langle v\rangle=\langle u+v\rangle+\langle(u+v)uv\rangle$ if $(u+v)\neq0$. After it: "When
  char(F) ≠ 2 the first two relations imply the third one", giving the standard presentation, "see [78, ]" (Scharlau,
  no locator printed); in characteristic 2 "the third relation becomes" $2(\langle u\rangle-1)=0$. Then the ideal
  $(h)$, the square (2.1), the maps $\phi_0$ and $\phi_{-n}$, Lemma 2.10 | erratum
  morel_2012_lemma_2_9_second_third (misprint, resolved by the lemma's own relations: "second" and "third" are
  exchanged in both sentences). The atlas's computations, not from a source: (ii) with $-u=u$ is
  $2\langle u\rangle=2$; (i) and (iii) give (ii) for $u\neq\pm1$ by (iii) on $ux^2$, $-uy^2$ with $x=(u+1)/2u$,
  $y=(u-1)/2u$; over $\mathbb{F}_3$ the relations (i), (ii) present $\mathbb{Z}^2$ and all three
  $\mathbb{Z}\oplus\mathbb{Z}/2$. Scharlau's book was not read. The Springer edition was not compared (its chapters
  are numbered one higher: the library's copy of its Chapter 2 is the manuscript's Chapter 1, and it does not contain
  this passage)

## Log, 2026-12-14 (Claude, Asok's argument for the splitting of the first stem of $(\mathbb{P}^1)^{\wedge2}$)

Konrad, 2026-12-14: Asok's argument goes into `fasel_first_stem_p1_wedge_2`. Recorded as a personal communication
(`AsokPersonalCommunication2026`), like Fasel's; only point 1 of the e-mail is used.

- 2026-12-14 | AsokPersonalCommunication2026, e-mail of 2026-12-11 to Jean Fasel, copy to Konrad Völkel | point 1 | in
  the fiber sequence $\mathbb{A}^2\smallsetminus0\to\mathbb{A}^4\smallsetminus0\to(\mathbb{P}^1)^{\wedge2}$ the first
  map is null-homotopic by connectivity of the target, "which gives the required splitting"; called a classical fact
  from the geometry of Hopf maps and well known, no written source named | family `fasel_first_stem_p1_wedge_2`
  (sketch, citation, verification note; stays `announced`: no written proof). The loop-space decomposition, the split
  short exact sequences and Morel's $\pi_3(\mathbb{A}^4\smallsetminus0)\cong\KMW_4$ are the atlas's, not his words

## Log, 2026-12-14 (Claude, Cazanave in degree 0)

Konrad, 2026-12-14: correct `pi_2_1_of_s_2_1_alg_closed` and record the erratum. Read by claude-sonnet-5-5 in the cached
arXiv 0912.2227v2 (sha256 b6e857426837ef2e).

- 2026-12-14 | Cazanave v2 | Definition 2.1, Remark 2.2 (pp. 3–4, text layer); Theorem 3.7, Definition 3.9, Proposition
  3.10, Corollary 3.11, Example 3.12 (pp. 9–10, page images) | a degree-0 pointed rational function is $1/0$, one point;
  Proposition 3.10 is stated for positive $n$, Corollary 3.11 takes the union over $n\geq0$, whose degree-0 summand is
  $k^{\times2}$ | erratum cazanave_2012_corollary_3_11_degree_zero; `pi_2_1_of_s_2_1_alg_closed` (statement, sketch,
  citation note; value unchanged). The row of 2026-12-04 for Example 3.12(1) reports the source as printed

## Log, 2026-12-15 (Claude, the stems 40, 70, 71, 84–87, 90: Lin–Wang–Xu's dataset and the 2023 tables)

Konrad fetched the dataset and asked for these updates. Read by claude-opus-5-5. The dataset
(`kervaire_csv.rar`, sha256 5c447901c2f12e0d; `proofs_csv.rar`, sha256 de0dca647c8a8d51, parts 1–3; files dated February
2025) was read by a script of the atlas, as data; the programs were not rerun. The tables of Isaksen–Wang–Xu 2023 were
read on the page images of arXiv 2001.04511v3 (printed pp. 7, 115, 126) and in the text layer (Table 15, p. 125; Lemmas
7.26, 7.45, 7.51).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| LWX, arXiv 2412.10876v2 (sha256 226fdd5b7d0078ea) | §§3–4, Notations 3.5, 3.6 (pp. 13–17) | level 9000: permanent cycle; $10000-r$: source, $r$: target of $d_r$; the same for extensions along a cofibre sequence; assumption rows T and conclusion rows D of the Table of Proofs | all items below |
| LWX dataset | stem 40 | 7 surviving classes, one 2-extension ($8\to10$), nothing undetermined | `iwx_stable_stems_20_90` (cell 40), erratum `iwx_stem_40_two_versions` (resolved) |
| LWX dataset | stems 70, 71; proofs 2397118–2397119 | $d_5\colon(71,5)\to(70,10)$ non-zero; 8 classes and one 2-extension in 70; in 71 ten $v_1$-torsion classes, 2-extensions $4\to6$, $13\to14\to15$, undetermined on filtration 3 | `classical_stable_pi_70_lwx`, `classical_stable_pi_71_lwx`, erratum `iwx_2023_stems_70_71` (resolved) |
| LWX dataset | stem 84; proofs 2670051–2670052 | $d_9$ on $(85,6)$ non-zero; 5 classes, 2 is zero on each | `classical_stable_pi_84_lwx` |
| LWX dataset | stem 85 | 9 classes; 2-extension $13\to14$; only $5\to7$ undetermined | `classical_stable_pi_85_iwx` (narrowed), erratum `iwx_stem_85_alternatives` (resolved) |
| LWX dataset | stem 90; proof 2653689 | $d_9$ on $(91,6)$ non-zero; 5 $v_1$-torsion classes, $14\to15\to16$, undetermined on filtration 12 | `classical_stable_pi_90_lwx` |
| IWX 2023, v3 | Table 1, rows 84–87, 90 (p. 7); Table 9 (p. 115); Tables 16, 17 (p. 126) | alternatives in 84, 85, 86, 90, one value in 87; the undecided differentials; null and possible hidden 2-extensions | the same entries, `classical_stable_pi_86_iwx`, `classical_stable_pi_87_iwx_2023` |
| IWX 2023, v3 | Lemma 7.26 (p. 70), Lemma 7.51 (p. 75) | no hidden 2-extension on $h_1h_3h_6$ nor on $M^2$ | stems 71 and 90 |

The groups of stems 84 and 90 are not stated in a text read here; they are the atlas's conclusion from the two sources.

## Log, 2026-12-15 (Claude, closer reading for the open Dissent entries)

Read by claude-opus-5-5, on page images unless "text" is said. Subagents prepared the harder items; every row below was
read again for the entry.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Baer, arXiv 2609.23984v1 (sha256 4f33557e6492355c) | Table 2 (p. 14), text | base-2 logarithms of orders, upper/lower; $s=33$, $n=6$: 8 | `oda_1977_pi_39_s_6`; comparison of 745 atlas values with the tables, by a script, no conflict (free summands and cells with "?" skipped) |
| Araki–Iriye 1982 (sha256 a1d611185682b721) | Prop. 7.0 (p. 22), text; pp. 27, 32, 38 | $\phi$ iso for $p+q<0$; the groups $\pi^S_{1,1}$, $\pi^S_{2,2}$, $\pi^S_{3,3}$ with $Sq$ of the generators | `yigit_2021_pi_2_sigma_s_4sigma`, `dugger_isaksen_2017_split_citation`, `fixed_points_split` |
| Yiğit 2021 (sha256 befce9e64bbf62c1) | p. 11 | as logged on 2026-12-04 | the same |
| ABH, arXiv 2306.04631v3 | Theorems 7.2.1, 7.2.2 (p. 70), proof and Remark 7.2.3 (p. 71) | 7.2.1: $d\geq4$, char 0, "a stronger form" of the AWW conjecture; the differential is 0 for $d$ even | `abh_2023_thm_7_2_2_range`, `abh_2023_thm_7_2_2_part_2_even_d`, `aww_conjecture_5_2_10_subscript`, `abh_s2_first_stem_even` |
| AWW v2 | Theorem 3.2.1, Remark 3.2.3 (pp. 23–24) | simplicial EHP sequence; $J(\mathcal{X}^{\wedge2})$ is $(2n-1)$-connected | `abh_2023_thm_7_2_2_range` |
| AFW v2 | Prop. 3.3.3 (p. 19) | $\pi_{4+6\alpha}(S^{3+3\alpha})=0$, char $\neq2$ | the same |
| Asok–Fasel, arXiv 1209.5631 | Theorem 3 of the introduction, Lemma 5.1.1, text | $0\to\mathbf{F}_5\to\pi_3(\mathbb{A}^3\smallsetminus0)\to\mathbf{GW}^3_4\to0$; $\mathbf{F}_5$ after four contractions | the same |
| ABH survey, arXiv 2607.26190v1 | Remark 1.5.3 (p. 16) | $Q_{2n-1}\to K(\mathbb{Z}(n),2n-1)$ rational equivalence | `abh_survey_c_times_indices` |
| Morel 2012, manuscript | Cor. 24 (p. 16), Lemmas 2.5, 2.6, text | $[ab]=[a]+\langle a\rangle[b]$; $K^{MW}_0(F)$ generated by the $\langle u\rangle$ | `bachmann_2021_example_1_2_positive_characteristic`, `pi_3_2_of_s_3_2_sections` |
| Morel 2004, preprint of 2002 | Lemma 6.1.3 (p. 39), text | $\langle u\rangle$ is the class of $[x_0,x_1]\mapsto[x_0,ux_1]$ | the same |
| Toda 1958 III (sha256 1f431520bd8c9eb6) | p. 191 | (A)–(C): the stable $p$-components for $k<2p^2(p-1)-3$ | `toda_1956_appendix_ii` |
| Ormsby–Østvær v2 | §8.6 (p. 26), §8.10 (p. 27) | the extension at $1-2\alpha$; the printed 0 for $n\leq-2$ | `ormsby_ostvaer_finite_field_first_stem`, `ormsby_ostvaer_2014_finite_field_weight_minus_two` |
| RSØ 2019 v2 | Theorem 5.5 (p. 57), Cor. 5.6, Remark 5.8 (p. 58) | $\pi_{n+1,n}\mathbb{1}_\Lambda\to H^{-n-1,-n}$ onto; the image an extension of three groups | the same |
| Ormsby 2011 v2 | Theorems 5.8, 5.12, 5.13 (pp. 16–18), as logged on 2026-12-06 | the $E_2$-term counted in the total stems $-1$, $-2$ | `ormsby_padic_hz_quotient`, `ormsby_padic_stem_minus_two`, `ormsby_padic_copy_of_hz` |
| Toda 2003 (sha256 43f6d32f0313) | Prop. 5.1 (p. 45); Theorems 5.3 (p. 53), 5.4 (pp. 56–57), 6.1 (p. 63), 6.2 (p. 67), 6.3 (pp. 69–70) | $HP$ on the stable type invariants by $m$ mod 3; the lists of simple and short-range elements | `toda_2003_cell_9_45`, `toda_2003_cells_7_9_64`, `toda_2003_stems_72_73_block`, `toda_2003_cell_9_56`, the two tables |
| Mahowald 1967, Memoir 72 (sha256 7d5467e3087677e4) | Table 4.1, rows $k\geq15$ (p. 7); p. 51 | $\pi$ of stunted projective spaces by $n$ mod 16; not all group extensions settled | `gi_2024_two_extensions_stems_15_17`, `gi_bi_two_extension_stem_15_coweight_7` |

The orders in Toda's tables were checked by a script for exactness along (5.1.3), stems up to 75: as printed they fail at
$(9,45)$, $(7,64)$/$(9,64)$ and $(9,56)$, and with the columns of Theorem 6.3 in the stems 72 and 73; with the values now in the
atlas, and $(\mathbb{Z}/3)^3$ at $(9,56)$, there is no failure.

Konrad's decision of 2026-12-15: the four groups that the atlas derives and no source states are entered, marked as the
atlas's conclusion (`toda_pi_65_s_9_three_primary`, `c2_stable_pi_15_12` and its neighbours); nothing new was read for them.

## Log, 2026-12-15 (Claude, five papers found through MathSciNet)

Read by claude-opus-5-5, in the text layer; "image" marks the pages read on the rendered page too.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Greenlees–Quigley, arXiv 2205.02382v2 (sha256 a194a8044893218e) | Theorem 2.3 (p. 4); Prop. 6.1, Remark 6.2 (p. 6, image) | the rank of $\pi^{C_2}_V$: 2 at $V=0$, 1 elsewhere on $\mathbb{Z}\{\sigma\}$ and $\mathbb{Z}\{2(1-\sigma)\}$, else 0 | the families `greenlees_quigley_rational_c2_*`; confirmation of `heller_ormsby_rational_c2_zero`, `segal_rational_c2_finite` |
| Belmont–Xu–Zhang, arXiv 2211.04611v1 (sha256 01f171da34f7e299) | complete; Theorems 1.1, 1.3, 2.2, 2.4, Cor. 1.4 (pp. 2–4, image) | additive basis and ring structure modulo nilpotents; the same ranks | note `c2_stems_modulo_nilpotents`, the same families, erratum `bxz_2022_theorem_1_3_index` |
| Dong, New York J. Math. 32 (2026) (sha256 f5fca8c5f0b1dbda) | §1 (pp. 155–158), Prop. 3.1 (p. 165), §5 (pp. 178–193); p. 189, image | $q=1-\epsilon$, $\eta h=h\eta=0$ on $S^{3,2}$, three nontrivial brackets; Cazanave's co-diagonal is the one of $S^1\wedge\mathbb{G}_m$ | note `unstable_null_hopf_relations`, `pi_5_3_of_s_3_2_c`, `pi_6_4_of_s_3_2_c`, reference `Cazanave2012` |
| Dong, arXiv 2503.19816v1 (sha256 b0c1780b68e1c721) | §1 (p. 3, image), Lemma 2.7 (p. 13), Cor. 3.5–3.10 (pp. 26–38; pp. 29, 38, image) | $\eta\nu=0$, $\nu\eta=0$, $\nu=-\epsilon\nu$, $2\nu^2=0$ unstably; three nontrivial brackets | the same note, erratum `dong_2025_corollary_3_8_diagonal` |
| Dong, arXiv 2402.15906v1 (sha256 1366a6fb1e1c236d) | introduction (pp. 1–6), statements of §§2.2–2.3, 3.4 | unstable motivic Toda brackets and their rules | the same note |
| Dugger–Isaksen, arXiv 1307.6596v2 | introduction, Prop. 5.4 (p. 24) | $\eta\nu=0$ stably | the same note |

The proofs of Dong's Propositions 3.1 (both papers), 3.2–3.4 and 5.2 were not checked. The ranks were compared by a script with
all 229 determined cells of the $C_2$-stable atlas: no disagreement.

## Log, 2026-12-16 (Claude, the stem $\pi^{C_2}_{15,8}$)

Computed and read by claude-fable-5-2; "image" marks the pages read on the rendered page. The result was written down before
the Dissent entry, Mahowald's memoir and the atlas's computation of 2026-12-15 were opened.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| GI v1 | Figure 14.5, coweight 7 (p. 99, image, 700 dpi) | 14 classes in stem 15, with the undrawn ρ-multiples of $h_1^2h_4$ and $h_1^3h_4$; 8 in stem 16; none in stem 19, filtrations 5 to 7 | `c2_stable_pi_15_8`, `gi_bi_two_extension_stem_15_coweight_7` |
| GI v1 | Figure 14.6, coweight 7 (p. 107, image); Prop. 3.7, Table 12.1 (p. 55), Theorem 13.1 (p. 57), Table 13.2 (p. 60), text | the underlying map is onto in stem 15; hidden ρ- and η-extensions on $h_0^3h_4$, no hidden $h$-extension in this degree | the same |
| BI v1 | Table 1 (p. 3), Table 7 (p. 29), Tables 14–16 (p. 35), text | $R(\sigma)=\sigma^2$, $R(2\sigma)=\eta_4$; hidden $h_0$ from $h_0^7h_4$ to $\rho^7h_1^5e_0$; the same hidden extensions | the same |
| Belmont–Guillou–Isaksen, arXiv 2001.02251v1 | Theorem 1.1(1) (p. 2), text | realization is an isomorphism for $2w-s<5$, $(s,w)\neq(0,2)$ | `motivic_stable_pi_15_8_r` |
| Mahowald 1967, Memoir 72 | Table 4.1 (p. 7, image); p. 51, text; Table 8.9, stem 15 (p. 61, image) | $\mathbb{Z}/32\oplus\mathbb{Z}/16\oplus(\mathbb{Z}/2)^2$, between $\mathbb{Z}/2\oplus\mathbb{Z}/32$ (bottom cell) and $\mathbb{Z}/16\oplus\mathbb{Z}/2$ | the same |

The atlas's own steps: the e-invariant in $C_2$-equivariant KO-theory, with the group
$\mathbb{Z}_2[s]/(s^2-1,81(2+s)^4-1)\cong\mathbb{Z}/64\oplus\mathbb{Z}/8$ (the Bott class of $8+8\sigma$ and $\psi^3$ on it are used without a
locator; a second Claude session went through this step), and the order $8$ of the corrected $\rho\eta_4$ (a second Claude
session read Figure 14.5 on the page image, 300 dpi: 14 classes in stem 15, nothing in stem 19 below filtration 8). The same formula gives the known summands at $(7,4)$, $(7,0)$ and
$(15,12)$. Konrad's decision of 2026-12-16: the group is entered, over $C_2$ and over
$\mathbb{R}$, marked as the atlas's conclusion.

## Log, 2026-12-16 (Claude, the fixed point map on $s=2w$)

Read by claude-fable-5-2; "image" marks the pages read on the rendered page. The scan of Crabb has two printed pages per PDF
page (SHA-256 `41eb89ff98596a9f`).

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Crabb 1980 | Corollary (4.11), Lemma (4.10) (p. 33, image); Prop. (4.6) (p. 30, text; first logged as p. 28) | after Bredon: $\omega_{i,j}\to\omega_j$ onto for $i\leq2j$, split for $i<2j$; the operation $P^2$ with its sum formula; the fixed point sequence | `fixed_points_split`, `fixed_points_onto_2w`, `fixed_points_split_2w`, `dugger_isaksen_2017_split_citation` |
| Araki–Iriye 1982 | Prop. 4.2 (p. 15), Cor. 4.7, Prop. 4.8, 5.2 (p. 18), image | sum formula; $Sq(mx)=m\,Sq(x)+\frac{m(m-1)}2\delta_1\tilde\xi^{-1}(x^2)$; splitting for $s>2w$; $\phi\theta=\mathrm{id}$ | the same |
| Toda 1962 | pp. 189–190 with Theorem 14.1, image | $\epsilon\in\langle\nu^2,2\iota,\eta\rangle$; $\nu\epsilon=\eta\sigma^2=\epsilon^2=\bar\nu^2=0$, $\mu^2=\eta\bar\mu$, $\sigma\mu=\eta\rho$ | `fixed_points_split_2w` |
| Adams 1966 | Prop. 3.2 (p. 28), Theorem 12.13 (p. 68), Example 12.15 (p. 69), image | $d$ and $e$ of composites; $\mu_{8s+1}\in\{\eta,2,\alpha_s\}$ of order 2 with $e_C=\frac12$; $e_R(\theta\mu_r)\neq0$ | the same |
| Isaksen–Wang–Xu v3 | Table 1 (p. 5 image, p. 6 text); Lemma 7.137 (p. 89), Table 24 (p. 120), text | the groups; $\theta_4^2=0$; $\kappa^2=\epsilon\bar\kappa$; $\sigma\eta_4$ detected by $h_4c_0$ | the same |
| Isaksen, arXiv 1401.4983v3 | p. 3, image | the classical $E_\infty$-page; in stem 38 one class in filtration 6 and none above | the same |
| Behrens–Mahowald–Quigley v4 | Figure 1.1 (p. 3), image | $\pi_7=\pi_{31}=0$, $\pi_{16}=\mathbb{Z}$, $\kappa^2\neq0$, $q\neq0$ in tmf | the same |

The atlas's own steps: the criterion ($x$ of order $m$ lifts with its order iff $\frac{m(m-1)}2ix^2\in m\,\pi_w(P_{-w})$), the relations on the bottom
cell of $P_{-w}$, and the case list up to $w=30$. $h_1^2h_4^2=0$ and $c_1^2\neq0$ in Ext come from a program of Claude's. A second Claude session
checked the criterion, $w=6,7$, the binomial conditions behind the cell relations (by computer, $w\leq200$), and $w=14,19$ given their inputs; not the Ext computations,
$\bar\sigma^2=\nu^2\kappa_1$, $\eta_4^2=0$, the generators up to $w=30$, or Crabb's page.

## Log, 2026-12-16 (Claude, two sources no longer unseen: Smith 1970 and Abe 1940)

Both were "sources not yet seen". Smith's paper was in Konrad's library since 2026-12-07 (JSTOR scan, SHA-256 `4ce71c73056d0771`) and
had been missed because the atlas had its title, after Miller–Ravenel–Wilson's bibliography, with "cobordism" for "bordism". Abe's paper is
free on J-STAGE (SHA-256 `4dd1bbeb3fd87a62`). Read by claude-opus-5-5; "image" marks the pages read on the rendered page.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Smith, Amer. J. Math. 92 (1970) | Theorem 5.3 (p. 833, image) | for $p>3$ and every $t\geq1$, $[\Psi_t]=[q\psi_t]$ in the stable stem $2tp^2-2p-2t$ is nonzero of order $p$ | `mrw_beta_family_nonzero` (now first hand) |
| same | remark after Theorem 5.3, footnote 2 (p. 833, image) | $2tp^2-2p-2t=2(p-1)(tp+t-1)-2$; $[\Psi_t]=\beta_t$ up to a unit mod $p$ for $t\leq p-1$, where Toda's group is cyclic of order $p$; the family generalizes Toda's | the same |
| same | pp. 793–794 (text) | the aim, the spaces $V(0),V(1),V(2)$ ($V(2)$ only for $p>3$), the two families of elements of order $p$ | reference note |
| Abe, Jap. J. Math. 16 (1940) 169–176 | §§2–8 (image) | the group $\kappa^n(Y)$, a split extension of $\pi_1(Y)$ by $\pi_n(Y)$; free homotopy classes of maps $S^n\to Y$; examples $P^n$ and topological groups | reference note only; no homotopy group of a sphere beyond $\pi_n(S^n)$ |

Smith's proofs (§§3–5) were not checked. $2tp^2-2p-2t=2(p^2-1)t-2p$, the stem the atlas has.

## Log, 2026-12-16 (Claude, the integral unstable groups of stems 23 to 31)

The tables `integral_unstable_stems_23_24` and `integral_unstable_stems_25_31` are the atlas's own sums, not transcriptions: the 2-primary
parts of `mimura_mori_oda_1975_stems_23_24` and `oda_stems_25_31`, and the odd parts of the seven tables `toda_1966_<p>_primary_…`, for even
$n$ through Serre's isomorphism (`serre_odd_primes_even_and_odd_spheres`). No source was opened for this: each part was checked at its own
source when its table was entered, and the locators are those of these checks. Primes above 19 have no torsion below stem 43.
`tests/test_integral_assembly.py` does the sum again from the parts and compares it with the tables, and with the integral groups of stems
20 to 22 of Mimura–Toda (1963) and Mimura (1965): 63 groups, no difference.

## Log, 2026-12-17 (Claude, James's EHP sequence as data)

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mahowald 1982 (JSTOR scan) | §1 (p. 65) | after James: $S^n\to\Omega S^{n+1}\to\Omega S^{2n+1}$ is a fibration when localized at 2; the maps are called $E$, $H$, the boundary $P$ | `james_ehp_2` |
| James 1957 (JSTOR scan) | §1 (p. 74), Theorems (1.1), (1.2) | the suspension sequence is the exact sequence of the triad; $h$ to $\pi_{r+1}(S^{2n+1})$ is an isomorphism for odd $n$, kernel and cokernel of odd order for even $n$ | `james_ehp_odd`, `james_ehp_2` |

## Log, 2026-12-17 (Claude, the classical groups: stable range, fibrations, products)

Mimura–Toda 1991 was read on the page images of a DjVu scan (SHA-256 `bb177956ba6195c1`; no text layer used), pp. 210–221; Yang et al. 2026 in
the text layer of arXiv:2610.28447v4.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura–Toda 1991, Ch. IV | Theorem 6.2, Table 4.1 (p. 212), with p. 211 | the homotopy of U, O, Sp has period 2, 8, 8; the table of one period; SO and SU differ from O and U in degrees 0 and 1 only | `su_stable_zero`, `su_stable_z`, `so_stable_zero`, `so_stable_z`, `so_stable_z2`, `sp_stable_zero`, `sp_stable_z`, `sp_stable_z2` |
| Mimura–Toda 1991, Ch. IV | (6.11) (p. 216) | $\pi_k(G(n))\cong\pi_k(G)$ for $k<d(n+1)-2$, $d=1,2,4$ for SO, SU, Sp | the same |
| Mimura–Toda 1991, Ch. IV | Theorem 6.5 (p. 213) | $S^{n-1}\times\operatorname{SO}(n-1)\cong\operatorname{SO}(n)$ for $n=2,4,8$ | `so4_splitting`, `so8_splitting` |
| Mimura–Toda 1991, Ch. IV | p. 215 | $\pi_1(S^1)\cong\mathbb{Z}$, the higher groups vanish since $\mathbb{R}$ is contractible; $S^3$ is $\operatorname{Sp}(1)$ | `so2_circle`, `so2_circle_zero`, `su2_is_s3`, `sp1_is_s3` |
| Mimura–Toda 1991, Ch. IV | (6.12) (p. 216); proof of Corollary 6.14 (p. 218) | the homotopy sequence of $G(n)\to G(n+1)\to S^{d(n+1)-1}$ | `eval_su`, `eval_so`, `eval_sp`, `su_fibration`, `so_fibration`, `sp_fibration` |
| Mimura–Toda 1991, Ch. IV | 6.17 (p. 218) | for $k>1$ the groups $\pi_k$ of Sp(1), SU(2), SO(3) agree, of Sp(2) and SO(5), of SU(4) and SO(6) | `su2_is_s3`, `spin_cover_sp`, `spin_cover_su`, `spin_cover_sp_iso`, `spin_cover_su_iso` |
| Yang et al. 2026 (v4) | §5.3 (p. 41), §5.4 (p. 42), §1.1 (p. 2) | J as the map $\operatorname{SO}(n)\to\Omega^nS^n$ up to translation and sign; the two products; $\operatorname{SO}(2)\cong S^1$ | `j_homomorphism`, `so4_splitting`, `so8_splitting`, `so2_circle` |

## Log, 2026-12-17 (Claude, the groups of SU(n), SO(n) and Sp(n) to degree 23)

All read on page images of scans; the text layers garble exponents and indices. SHA-256 (first 16 digits): Bott 1958 `4ce32fb96ce7dead`, Bott
1959 `e7bcf9c0f1dae70c`, Kervaire 1960 `a26ce467abca3159`, Mimura–Toda 1964 `775ff7c84e1d51d4`, Mimura 1967 `fe4f687d855a48b7`, Toda 1960
`90186f6f42bb7980`.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Bott 1959 | Corollary to Theorem II, (1.5) (pp. 314–315) | the periods 2 and 4 + 4 of the stable groups, with the table of one period | `su_stable_zero`, `su_stable_z`, `so_stable_zero`, `so_stable_z`, `so_stable_z2`, `sp_stable_zero`, `sp_stable_z`, `sp_stable_z2` |
| Bott 1958 | Theorem 5, (8.2) and its proof (p. 56) | $\pi_{2n-1}(\Omega\operatorname{SU}(n))=\mathbb{Z}/n!=\pi_{2n}(U(n))$ | `su_2n` |
| Toda 1960 | p. 1103 | $\pi_{2n}(\operatorname{SU}(n))\approx Z_{n!}$ | `su_2n` |
| Mimura–Toda 1991, Ch. IV | Theorem 6.13 (3), Corollary 6.14 (pp. 216–218) | $\pi_{2n}(U(n))$, $\pi_{4n+2}(\operatorname{Sp}(n))$, $\pi_{n-1}(\operatorname{SO}(n))$; two misprints for $\operatorname{Sp}$ | `su_2n`, `sp_4n_plus_2_even`, `sp_4n_plus_2_odd`, `kervaire_1960_so`; errata `mimura_toda_1991_thm_6_13_3`, `mimura_toda_1991_cor_6_14_3` |
| Mimura–Toda 1991, Ch. IV | Remark 6.16 (p. 218) | $\pi_{2n+1}$, $\pi_{2n+2}$, $\pi_{2n+3}$ of $U(n)$, $n\geq3$, stated without proof | `su_2n_plus_1`, `su_2n_plus_1_zero`, `su_2n_plus_2_even`, `su_2n_plus_2_odd`, `su_2n_plus_3_even`, `su_2n_plus_3_odd`, `su_2n_plus_3_zero` |
| Kervaire 1960 | the tables on pp. 161 and 162 | $\pi_{m+r}(U(m))$ for $r=1,2$; $\pi_{m+r}(\operatorname{SO}(m))$ for $-1\leq r\leq4$, by $m$ modulo 8 and for $m=3,\dots,7$; three groups up to a factor $d\in\{1,2\}$ | `su_2n_plus_1` and the next three, `kervaire_1960_so`, `so_degree_14` |
| Mimura–Toda 1964 | §1, the table (p. 217) | $\operatorname{SU}(3)$, $\operatorname{SU}(4)$, $\operatorname{Sp}(2)$ in degrees 3 to 23 | `mimura_toda_1964_su`, `mimura_toda_1964_sp`; erratum `mimura_toda_1964_su3_fibre` |
| Mimura 1967 | §1, the table (p. 132) and p. 133 | $\operatorname{Spin}(7)$, $\operatorname{Spin}(9)$ in degrees 1 to 23; degree 23 up to an extension | `mimura_1967_so`, `kervaire_1960_so`, `so_degree_14` |
| Ôguchi 1964 (scan) | Theorems (6.6), (6.11), (7.2), (7.6), (7.10) (pp. 95–103) | 2-primary components of $\pi_k(U_n)$, $14\leq k\leq22$, $n\geq5$ | `oguchi_1964_unitary`; erratum `oguchi_1964_thm_7_6_bound` |
| Yang et al. 2026 (v4, text layer) | Theorem 8.1.1 (pp. 66–67) | $\pi_{23}(\operatorname{SO}(n))$ localized at 2, all $n$ | `yang_2026_so_23`, `mimura_1967_so` |
| Adams 1966 | Theorems 1.1, 1.3, 1.5, 1.6 (pp. 21–22) | stable J is a monomorphism for $r\equiv0,1\pmod8$; its image is cyclic of order $m(2s)$ for $r=4s-1\equiv3\pmod8$ and for $r=7,15$; for $r=1$ it is generated by $\mu_1=\eta$ | `j_stable_injective`, `j_stable_surjective` |

The stable groups, $n=\infty$ (the same day; Mimura–Toda p. 216 and p. 212 read again on the page images):

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura–Toda 1991, Ch. IV | (6.11) (p. 216) | the inclusion $G(n)\to G$ induces an isomorphism on $\pi_k$ for $k<d(n+1)-2$ | `stab_su`, `stab_so`, `stab_sp`, `stab_su_iso`, `stab_so_iso`, `stab_sp_iso` |
| Mimura–Toda 1991, Ch. IV | (6.12) and the line after it (p. 216) | the exact sequence with $G(N)/G(n)$, which is $(d(n+1)-2)$-connected; that the inclusion is onto for $k=d(n+1)-2$ is read off by the atlas | `stab_su_edge`, `stab_so_edge`, `stab_sp_edge` |
| Adams 1966 | Theorems 1.1, 1.3, 1.5, 1.6 (pp. 21–22), as in the row above | stated for $J\colon\pi_r(\operatorname{SO})\to\pi^s_r$ itself | `j_stable`, `j_so_injective`, `j_so_surjective` |

Cross-checks by the validator: the fibre sequences (E096), the coverings and the two products (W065), no conflict; where Kervaire and Mimura
both have a group ($n=7,9$), they agree. Not at hand: Mimura–Toda, *Homotopy groups of symplectic groups* (1964); Kachi (1968); Lundell (1992);
Matsunaga (1961).

## Log, 2026-12-17 (Claude, $\operatorname{SO}(n)$ between Kervaire's range and degree 22)

The tables of Mimura 1967 (`fe4f687d855a48b7`, p. 132) and Kervaire 1960 (`a26ce467abca3159`, p. 161) read again on page images.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura 1967 | §1, the table (p. 132) | $\pi_{14}$, $\pi_{15}$ of $\operatorname{Spin}(9)$: $8+2$, $\infty+(2)^3$ | `so_degree_15` |
| Kervaire 1960 | the table on p. 161, $r=4$, $m=8s+3$ | $Z+Z_2$, so $\pi_{15}(\operatorname{SO}(11))$ | `so_degree_15` |
| Kachi–Mukai 1999 (Project Euclid's PDF, `f0dce4dc93000b53`) | Theorems 1, 2 (pp. 328–329); Remark 1 and the tables (pp. 343–344) | 2-primary $\pi_{17}$, $\pi_{18}$ of all $\operatorname{SO}(n)$; the integral groups in degrees 16 to 18 for $n\leq20$; one misprint | `kachi_mukai_1999_so`; erratum `kachi_mukai_1999_so5_table` |
| Yang et al. 2026 (v4, PDF and LaTeX source) | (8.21) (p. 79); p. 83; §5.6 (p. 45); pp. 168, 169, 195 | restated, 2-primary: $\pi_{16}$ of $\operatorname{SO}(10)$ and generators for $\operatorname{SO}(11)$; $\pi_{18}(\operatorname{SO}(13))$; also, as the originals have them, $\pi_{20}$ of $\operatorname{SO}(11)$, $\operatorname{SO}(12)$ and $\pi_{21}(\operatorname{SO}(14))$ | `kachi_mukai_1999_so` |
| Yang et al. 2026 (v4) | (7.25), (7.26) (p. 65) | at odd primes $\operatorname{SO}(2n+1)$ has the homotopy groups of $\operatorname{Sp}(n)$, $\operatorname{SO}(2n+2)$ those of $\operatorname{SO}(2n+1)\times S^{2n+1}$ | `kachi_mukai_1999_so` |
| Hirato–Kachi–Mukai 2006 (scan of the university's repository, `e0f6e4cada9ef736`) | Theorems 0.1, 0.2 (pp. 2–3) | 2-primary $\pi_{21}$, $\pi_{22}$ of all $\operatorname{SO}(n)$; $\pi_{22}(\operatorname{SO}(9))$ corrects Mimura | `hirato_kachi_mukai_2006_so`, `mimura_1967_so`; erratum `mimura_1967_spin9_22` |
| Kachi–Mukai 2000 (journal's PDF, `13f40d182b68f341`) | the table (p. 89), Theorems 2.1 (p. 93), 3.2 (pp. 101–102) | $\pi_{19}$, $\pi_{20}$ of all $\operatorname{SO}(n)$; two mistakes in the table | `kachi_mukai_2000_so`; errata `kachi_mukai_2000_so10_odd`, `kachi_mukai_2000_so5_table` |

No paper at hand states $\pi_{15}(\operatorname{SO}(10))$. The atlas's argument is in `so_degree_15`. The nLab page "orthogonal group" (read 2026-12-17)
has the same group, $\mathbb{Z}\oplus(\mathbb{Z}/2)^2$, and credits the *Encyclopedic Dictionary of Mathematics*, Appendix A, Table 6.VII; the
Dictionary itself was not read, so neither is cited.

## Log, 2026-12-17 (Claude, the exceptional groups $G_2$ and $F_4$)

Mimura 1967 (scan, `fe4f687d855a48b7`) and Toda 1962 read on page images; Miyauchi–Mukai–Ohara (arXiv:1705.00273v1, `9ea1dbd031dcab6f`) in the
PDF's text.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Mimura 1967 | §1, the table (p. 132) | $\pi_i(G_2)$, $\pi_i(F_4)$ for $i\leq23$; $\pi_{22}(F_4)$ is $\mathbb{Z}/9$ or $\mathbb{Z}/27$, degree 23 up to an extension of order 4 for both; $F_4/\operatorname{Spin}(9)=\Pi$ | `mimura_1967_exceptional`, `g2_degree_23`, `f4_degree_23`, `spin9_f4_iso` |
| Mimura 1967 | Theorems 6.1 (pp. 159–160), 8.1 (pp. 171–172) | the 2-primary components, with generators | the same, `mimura_1967_f4_22`; erratum `mimura_1967_f4_degree_23` |
| Mimura 1967 | §3 (pp. 142–149) | the odd components | the same; erratum `mimura_1967_f4_degree_12` |
| Mimura 1967 | Lemma 5.1 (p. 154), (8.1)′, (8.3), (8.5) and the case $i=22$ (pp. 170–171) | the groups of $S^{15}\cup_\sigma e^{23}$ and the boundary maps to $\pi_i(G_2)$ | `f4_degree_23` |
| Mimura 1967 | (6.1) (p. 159), p. 143, Proposition 9.1 (p. 172) | the two bundles of $G_2$; $\operatorname{Spin}(7)$ splits off $S^7$ at every prime but 3 | `g2_fibration`, `spin7_g2_fibration`, `g2_spin7_injective_at_2` |
| Miyauchi–Mukai–Ohara 2018 (v1) | Proposition 1.2, Theorem 1.3 (p. 2) | $\pi_{23}(G_2:2)\cong\mathbb{Z}/4\oplus\mathbb{Z}/2$, with twice the generator of order 4 | `g2_degree_23`, `f4_degree_23` |
| Toda 1962 | Lemma 6.4 (p. 54), Theorem 12.17 (p. 155) | $\eta_n\sigma_{n+1}=\sigma_n\eta_{n+7}=\bar\nu_n+\varepsilon_n$ for $n\geq10$; the groups $\pi_{n+17}(S^n)$ | `f4_degree_23` |
| Yang et al. 2026 (v4, text layer) | p. 70; Lemma 10.3.4 (p. 114), Proposition 11.2.4 (p. 136), Proposition 13.3.11 (p. 184) | 2-primary $\pi_{23}$, $\pi_{25}$, $\pi_{26}$, $\pi_{28}$ of $G_2$ | `g2_degree_23`, `yang_2026_g2` |

That $\pi_{23}(F_4)$ has the torsion $\mathbb{Z}/4$ is the atlas's argument; no source read states it. Cross-checks by the validator: both exact
sequences of $G_2$ against the groups of $\operatorname{SU}(3)$, $S^6$, $\operatorname{SO}(7)$ and $S^7$, and the map rules; no conflict.

## Log, 2026-12-17 (Claude, $\operatorname{SO}(n)$ in degrees 23 to 26)

Yang et al. (arXiv:2610.28447v4, the cache's PDF `includer/2610.28447/paper.pdf`) read on the page images; page numbers are the printed ones (the PDF's
page is 18 more). The proofs of the theorems were not read; the odd-primary propositions were read with their proofs.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Yang et al. 2026 (v4) | Proposition 8.6.1 (p. 89) | the odd part of $\pi_{23}(\operatorname{SO}(n))$ is $\mathbb{Z}/3$ for $n=6,14$, else $0$ | `yang_2026_so_23_integral` |
| Yang et al. 2026 (v4) | Theorem 9.1.1 (pp. 90–91), Proposition 9.7.1 (pp. 105–106) | $\pi_{24}(\operatorname{SO}(n))$ at 2, all $n$; the odd part ($33$ at $n=6$; $3$ at $7,8,12,22$; $15$ at $10,18$; $63$ at $14$) | `yang_2026_so_24` |
| Yang et al. 2026 (v4) | Theorem 10.1.1 (pp. 107–108), Proposition 10.8.1 (p. 132) | $\pi_{25}(\operatorname{SO}(n))$ at 2, all $n$ (with $\mathbb{Z}_{(2)}\oplus\mathbb{Z}/2$ at $n=26$); the odd part ($105$ at $3,5$; $105^2$ at $4$; $3^2\cdot5\cdot7$ at $6$; $21$ at $7$; $3^2\cdot7$ at $8$; $3$ at $9,10,16$) | `yang_2026_so_25` |
| Yang et al. 2026 (v4) | Theorem 11.1.1 (pp. 133–134) | $\pi_{26}(\operatorname{SO}(n))$ at 2, all $n$ | `yang_2026_so_26` |

The integral groups of degrees 24 and 25 are the sum of the two components; each cyclic summand of order $2^a$ and the odd summands were merged by the
Chinese remainder theorem into invariant factors. Cross-checks: the validator's exact sequences of $\operatorname{SO}(n)\to\operatorname{SO}(n+1)\to S^n$ against the sphere groups
(a deliberately wrong $\pi_{24}(\operatorname{SO}(14))$ is caught as E096); the odd parts of $\operatorname{SO}(6)$ against $\operatorname{SU}(4)$ (degree 23) and of $\operatorname{SO}(2m+2)$
against $\operatorname{SO}(2m+1)\times S^{2m+1}$ (degrees 23 to 25, by hand); $n=3$ against $\pi_i(S^3)$ ($\mathbb{Z}/210$ in degree 25, $\mathbb{Z}/4$ at 2 in degree 26). Not entered: the odd components of degree 26 and above (the book has none), degree 27 to 29.

## Log, 2026-12-17 (Claude, $E_6$, $E_7$, $E_8$ at the prime 2)

Konrad supplied six PDFs and said to use them; they went into his library as new files. Read here:
Kachi, Nagoya Math. J. 32 (1968), pp. 109–110, on the page images (p. 109 at 110 dpi, p. 110 at 220 dpi, the tables), and Kachi–Mimura, Proc. Japan Acad. 75A
(1999), pp. 47–48, through the text layer.

| Source (version read) | Locator | What it says (paraphrase) | Used by |
|---|---|---|---|
| Kachi 1968 (Cambridge's PDF) | §1, the three tables (pp. 109–110) | $\pi_j(E_6:2)$ for $j\leq22$, $\pi_j(E_7:2)$ for $j\leq25$, $\pi_j(E_8:2)$ for $j\leq28$; the first table is headed $E_8$ | `kachi_1968_e678_two_primary` |
| Kachi 1968 | §1 (p. 109) | $\pi_2=0$, $\pi_3=\mathbb{Z}$; the first non-zero groups after $\pi_3$ (Bott–Samelson): $\pi_9(E_6)$, $\pi_{11}(E_7)$, $\pi_{15}(E_8)$ are $\mathbb{Z}$ | `bott_samelson_e678_low` |
| Kachi 1968 | p. 110, the table of $E_7$, degree 23 | prints $\mathbb{Z}_2+\mathbb{Z}_2+\mathbb{Z}_2$, rank 0 against rank 1 | erratum `kachi_1968_e7_degree_23` (`unclear`; no cell) |
| Kachi–Mimura 1999 (page 48 at 200 dpi) | Theorem 1, the table, $\pi_i(F_4:3)$, $i=22$ | the 3-primary component of $\pi_{22}(F_4)$ is $27$; the rows of $G_2$, $F_4$ for $i\leq21$ agree with the atlas at 3 | `kachi_mimura_1999_f4_22` |
| Harper 1974 (LNM 418, page image of p. 58) | the Theorem | $F_4\simeq_{(3)}K\times B_5(3)$, $B_5(3)$ the $S^{11}$-bundle over $S^{15}$ classified by $\alpha_1$, $H^*(K;\mathbb{Z}_3)=\Lambda(x_3,x_7)\otimes\mathbb{Z}_3[x_8]/(x_8^3)$ | `kachi_mimura_1999_f4_22` (the splitting Kachi–Mimura start from) |
| Kachi–Mimura 1999 | the rest of the table (pp. 47–48) | 3-primary components of $\pi_i(G_2,F_4,E_6,E_7,E_8)$, $i\leq36$ | not entered (needs a base for the prime 3); the integral groups also need the primes $\geq5$, which no source at hand treats |

Cross-checks: the free summands sit in the degrees of the rational type ($E_6$: 3, 9, 11, 15, 17; $E_7$: 3, 11, 15, 19; $E_8$: 3, 15, 23, 27) except the printed $\pi_{23}(E_7)$; $\pi_{12}(E_7)=\pi_{13}(E_7)=\mathbb{Z}/2$ and $\pi_{14}(E_7)=0$ agree with Mimura–Toda's Corollary 7.20 and Remark 7.20′ (text layer, not the page images).

## Log, 2026-12-17 (Claude, the 3-primary components of the exceptional groups)

Kachi–Mimura 1999 (Proc. Japan Acad. 75A, pp. 47–48), Theorem 1, the four tables, read on the rendered page 48 at 200 to 230 dpi: `kachi_mimura_1999_three_primary`
(rows $G_2$, $F_4$, $E_6$, $E_7$, $E_8$). The proofs (cell complexes, exact sequences) were not checked. Checks made: free summands lie in the rational degrees of each group,
except $E_6$ in degrees 11 and 15 (printed 0; rank 1 by the exponents and by $E_6\simeq_{(3)}F_4\times B_2(9,17)$, erratum `kachi_mimura_1999_e6_degrees_11_15`); the
3-parts of the atlas's integral groups of $G_2$ and $F_4$ for $i\leq23$ (and $\pi_{22}(F_4)$) equal the table cell by cell (script, no mismatch). Cells the paper leaves empty
($F_4$, $E_6$ from 35, $E_7$ from 34) or prints as "9 or 3" ($\pi_{26}(E_7:3)$) are not entered.

## Log, 2026-12-17 (Claude, Kachi 1968, Shinshu)

Kachi, On the homotopy groups of rotation groups $R_n$ (J. Fac. Sci. Shinshu Univ. 3, 13–33), read on the page images: Proposition 2.1 (degree 15, p. 16) and Proposition 4.1
(degree 16, pp. 24–25); the proofs for $R_{10}$, $R_{15}$, $R_{16}$ (pp. 28–32) were looked at. The paper treats degrees 15 and 16 only (the introduction also names 17). Compared with
the atlas, 2-primary part by 2-primary part: $\pi_{15}(R_n)$ for $n=7,9,10,11,12,13,14,15,16$ and $\pi_{16}(R_n)$ for $n=5,7,9,10,\dots,17$ agree (with $\mathbb{Z}_2^k$ against $(\mathbb{Z}/2)^k$ and
$\mathbb{Z}$ for $\mathbb{Z}_{(2)}$); no disagreement. `so_degree_15` and `kachi_mukai_1999_so` now cite it as a read source (the second-hand flag is gone), and it also gives
$\pi_{16}(R_5:2)=\mathbb{Z}_2+\mathbb{Z}_2$, the value of erratum `kachi_mukai_1999_so5_table`.

## Log, 2026-12-17 (Claude, SO(n) in degrees 27 and 28 at the prime 2)

Yang et al. (arXiv 2610.28447v4), Theorem 12.1.1 (printed pp. 162–163) and Theorem 13.1.1 (pp. 172–173), read on the page images next to the text layer (no difference):
`yang_2026_so_27` ($3\leq n\leq27$; $\mathbb{Z}_{(2)}$ written $\mathbb{Z}_2$ for $n\geq15$) and `yang_2026_so_28` ($3\leq n\leq27$ except $n=11$). The proofs were not read.
$\pi_{28}(\operatorname{SO}(11))$ is $(\mathbb{Z}/2)^5$ or $(\mathbb{Z}/2)^3\oplus\mathbb{Z}/4$ in the source itself: `yang_2026_so_28_n11` (open, cell `?`). The rank of
degree 27 is 1 from $n=15$ (rational type); degree 28 has rank 0. The odd components are not in the source. The validator's exact-sequence checks (E096) pass with the new cells.

## Log, 2026-12-17 (Claude, SU(3), SU(4), Sp(2) in degrees 24 to 27)

Furukawa 1978 (Bull. Aichi Univ. Education 27, pp. 71–79), Theorem 1.1, the tables on pp. 71–72, read on the page images: `furukawa_1978_su` ($n=3,4$) and `furukawa_1978_sp` ($n=2$),
degrees 24, 25 and 27. The 2-primary parts agree with Yang et al.'s $\pi_i(\operatorname{SO}(5))$ and $\pi_i(\operatorname{SO}(6))$ (degrees 24 to 27) and the odd parts with the atlas's integral
groups of $\operatorname{SO}(5)$ and $\operatorname{SO}(6)$ in degrees 24 and 25. Degree 26 is not entered: all three printed groups lack odd summands that the exact sequences of the bundles force
($\mathbb{Z}/13$ in all three, $\mathbb{Z}/5$ and $\mathbb{Z}/7$ in $\operatorname{SU}(3)$): erratum `furukawa_1978_degree_26`. The proofs (pp. 73–79) were not read; Oda 1978, which treats the same groups, is not read.

## Log, 2026-12-17 (Claude, Oda 1978: SU(3), SU(4), Sp(2) at 2 in degrees 24 to 36)

Oda, Some homotopy groups of $SU(3)$, $SU(4)$ and $Sp(2)$ (Fukuoka Univ. Sci. Reports 8(2), 77–89): the table of p. 77 and Theorems 4.1, 5.1, 6.1 (pp. 82, 85, 88) read on the page images:
`oda_1978_su`, `oda_1978_sp`. The table's small superscripts were checked against the numbers of generators in the theorems ($\pi_{32}(SU(4))=8^2+2^6$, $\pi_{29}(Sp(2))=16+2^3$). Degrees 24 to 27 agree with
the 2-primary parts of Furukawa 1978 and with Yang et al.'s $\operatorname{SO}(5)$, $\operatorname{SO}(6)$. The paper has no odd components, so the erratum `furukawa_1978_degree_26` stays open. The proofs were not read.

## Log, 2026-12-17 (Claude, SO(n) in degree 29 at the prime 2)

Yang et al., Theorem 14.1.1 (printed p. 197), the page image against the text layer: `yang_2026_so_29`, $n=3,\dots,6$ and $15,\dots,27$ (the cases $7\leq n\leq14$ are open in the book, no cells).
The exact-sequence checks pass. The odd components are not in the source.

## Log, 2026-12-21 (Claude, two misprints found in the reading for the spectra)

Ravenel 1984 (JSTOR scan of the journal version), Theorem 8.15 on p. 393, and Bousfield 1979 (Elsevier PDF), Corollary 4.5 on p. 269, read on
the page images: `ravenel_1984_8_15_degree_8s_minus_1`. Ravenel prints $\mathbb{Z}_{(2)}/(2s)$ in degree $8s-1$, which contradicts part (c) of
the same theorem in degree 7; Bousfield's formula gives $\mathbb{Z}/16$ there. Kylling 2015 (thesis PDF), Theorems 4.1.2 (p. 49) and 4.1.5 (p. 51),
read on the page images and in the text layer: `kylling_2015_thm_4_1_2_relation`; the degrees of the generators printed in 4.1.2 settle it.
No value enters with either erratum. The references `Bousfield1979` and `Kylling2015` are new.

Later the same day (Konrad approved the entry): Ravenel 1984 (the same JSTOR scan), Theorem 8.10 on p. 391, and Bousfield 1979, Corollary 4.5
on p. 269 (its odd-primary sentence), read on the page images: `ravenel_1984_8_10_exponent_j`. Ravenel's $\mathbb{Z}/(p^j)$ has no definition
of $j$; Bousfield's $i+1=2(p-1)qp^{v-1}$ gives $j=k+1$. Entered as a misprint (a near-certain wrong letter, the rule of 2026-12-10) rather
than as `unclear`. No value enters.

## Log, 2026-12-21 (Claude, four readings in Konrad's library)

- **Mazza–Voevodsky–Weibel**, *Lecture notes on motivic cohomology* (the library copy, 228 pages; SHA-256 `c13efb40a8bc624e`), Theorem 4.1 and
  Corollary 4.2 with Figure 4.1 (Lecture 4, printed p. 25, PDF p. 37), read in the text layer and checked on the page: $H^{p,q}(X,\mathbb{Z})=0$
  for $q\leq1$ outside $(0,0),(1,1),(2,1)$. New rule `mvw_rational_weight_minus_one_vanishing`: $\pi_{s,-1}(\mathbb{1}_k)\otimes\mathbb{Q}=0$ for
  $s\geq0$ over a perfect field, with Déglise–Fasel–Khan–Jin as read on 2026-12-05. It reaches 67 stable and 156 unstable cells. The family
  `dfjk_rational_stems_fields` still prints $K^{(1)}_j\otimes\mathbb{Q}$ beside the $0$: group symbols with two indices have no evaluations yet.
  (2026-12-24: the family is limited to $w\leq-2$, so these cells show the $0$; no new reading.)
  The reference `MazzaVoevodskyWeibel2006` is new.
- **Kachi**, *Homotopy groups of compact Lie groups $E_6$, $E_7$ and $E_8$* (Nagoya 1968), Proposition 4.4 on p. 132 and its proof through the
  tables (4.10), (3.13), (4.11) and (4.16) on pp. 121 and 131–133, read on the page images at 220 dpi: $\pi_{23}(E_7:2)=Z+Z_2+Z_2$, where the
  table of §1 (p. 110) prints $Z_2+Z_2+Z_2$. The erratum `kachi_1968_e7_degree_23` is now a resolved `misprint`, and the cell enters
  `kachi_1968_e678_two_primary` as $\mathbb{Z}_2\oplus(\mathbb{Z}/2)^2$. Degree 24 is the same in both places.
- **Mimura–Toda**, *Cohomology operations and the homotopy of compact Lie groups — I* (Topology 9, 1970; SHA-256 `b7f72c63ce11449b`), Tables 2–6
  on p. 329 and Theorem 4.5 on p. 334, read on the page images; the notation on p. 318. Cited as `confirmation` for the components at
  $p\geq5$ of `mimura_1967_exceptional`; every cell agrees. Not entered: the components beyond the atlas's windows (the atlas has no basis for
  $p\geq5$), and the step on p. 326 that calls $\pi_{4p-2}(\operatorname{Spin}(n))$ stable for $p\leq(n-1)/2$, which the atlas's
  $\pi_{10}(\operatorname{SO}(8))$ and $\pi_{18}(\operatorname{SO}(12))$ contradict (Theorem 4.2 still holds by $\operatorname{Spin}(2n)\simeq_p\operatorname{Spin}(2n-1)\times S^{2n-1}$, p. 328).
  The reference `MimuraToda1970` is new.
- **Mimura**, *The homotopy groups of Lie groups of low rank* (Kyoto 1967), Proposition 9.1 (p. 172) and the notation of §1 (p. 133), read on the
  page images: $\pi_i(X:p)$ is a free subgroup of index prime to $p$ plus the $p$-primary component; the isomorphism of Proposition 9.1 comes from
  Corollary 4.5 (p. 151) as a $\mathcal{C}_p$-isomorphism. No change of value; `g2_spin7_injective_at_2` notes it, for its Lean statement
  (`research/interim-plan.md` §9, I1.2).

## Log, 2026-12-21 (Claude, the campaign's last Asok–Bachmann–Hopkins draft)

Asok–Bachmann–Hopkins, arXiv:2306.04631v3 (SHA-256 `d4bd95572c7e2c35`), Theorem 7.2.2(2), (3) on p. 70 and its proof on p. 71, read on the
page images at 130 dpi: `abh_s2_first_stem_char0`, the first stem of $S^{2+d,d}$ in characteristic $0$ as an extension of
$\KM_{d+2-r}/24\mathbin{.}\GWsh^{d-r}_{d+1-r}$ by an undetermined subsheaf. The verifier's draft of 2026-12-07 had $d\geq2$; it is entered for
$d\geq4$, the range of `abh_first_stem_s3` since Fasel's e-mails, and the kernel for $d$ even follows the erratum
`abh_2023_thm_7_2_2_part_2_even_d`. 24 cells.

## Log, 2026-12-21 (Claude, a false step in Mimura–Toda 1970)

Mimura–Toda, Topology 9 (1970), the proof of Theorem 4.2 on p. 326, read on the page image (PDF p. 10, 140 dpi): erratum
`mimura_toda_1970_thm_4_2_spin_step` (kind `error`). The proof calls $\pi_{4p-2}(\operatorname{Spin}(n))$ stable and zero for $p\leq(n-1)/2$;
the atlas's $\pi_{10}(\operatorname{SO}(8))$ (Kervaire) and $\pi_{18}(\operatorname{SO}(12))$ (Kachi–Mukai) have $3$- and $5$-torsion. No value changes.

## Log, 2026-12-21 (Claude, Furukawa 1978 in degree 26)

Furukawa, Bull. Aichi Univ. Education 27 (1978), read on the page images: §3 (p. 73, the isomorphism
$\pi_i(\operatorname{SU}(3):p)\cong\pi_i(S^3:p)\oplus\pi_i(S^5:p)$ for odd $p$ and the table of odd components), the computations in degree 26
(pp. 76, 78) and the isomorphism for $\operatorname{Sp}(2)$ at $p\geq5$ (p. 77). Erratum `furukawa_1978_degree_26` resolved (kind `error`): the table
leaves out $\mathbb{Z}/13$ in $\pi_{26}(S^3)$, and the printed $\pi_{26}(\operatorname{SU}(3))$ disagrees with the paper's own splitting. Three cells
entered with a note (SU(3), SU(4), Sp(2) in degree 26); check E096 passes on them.

## Log, 2026-12-21 (Claude, the integral groups of E₆; Mimura–Toda's Table 2)

Mimura–Toda, Topology 9 (1970), Table 1 and Lemma 4.3 (p. 328), Tables 2 and 4 (p. 329) and the equivalence $K_p(G)\simeq_pG$ (p. 330), read on
the page images (PDF pp. 12–14, 130 dpi). Entry `e6_integral_from_primary_parts`: $\pi_i(E_6)$ for $10\leq i\leq22$ from the atlas's 2- and
3-primary cells (Kachi, Kachi–Mimura) and Table 4; Table 4 checked in this range against the factors of Table 1. Erratum
`mimura_toda_1970_table_2_g2_degree_25` (kind `error`): Table 2 has no $7$-torsion in $\pi_{25}(G_2)$, which the splitting at $7$ and two exact
sequences force; no integral cell for $\pi_{25}(G_2)$.

## Log, 2026-12-21 (Claude, the base `p_geq_5`; Mimura–Toda's Tables 3–6)

Mimura–Toda, Topology 9 (1970), library copy SHA-256 `b7f72c63ce11449b`, read on the page images: (1.1)–(1.5) and Theorem 1.1 (p. 318),
Proposition 3.1 and Theorem 3.2 (p. 324), Table 1 (p. 328, at 300 dpi), Tables 3–6 (p. 329, at 200 dpi), the definition of $K_p(G)$ and
$K_p(G)\simeq_pG$ (p. 330), Theorem 4.5 and the regular primes (p. 334); PDF pp. 1–2, 8, 12–14, 18. Table `mimura_toda_1970_p_geq_5`
(`citation_checked`): $\pi_i(F_4)\otimes\mathbb{Z}[1/6]$ for $3\leq i\leq33$ and $\pi_i(E_6)\otimes\mathbb{Z}[1/6]$ for $3\leq i\leq31$, the sum of
the printed rows with the free part of Lemma 4.3. Before entering, every row of Tables 3–6 was recomputed from the factors of Table 1 (Toda's
$p$-primary groups of the spheres; Theorem 3.2 on $B_n(p)$, $n\geq2$; $\alpha_i$ of $S^3$ on $B_1(p)$): Tables 3, 4 and 5 agree in every entry,
Table 6 in every entry but one. Erratum `mimura_toda_1970_table_6_e8_degree_74` (kind `error`): $\pi_{74}(E_8)$ at 19 is $\mathbb{Z}/19$, printed
$\mathbb{Z}_{p^2}$. Erratum `mimura_toda_1970_table_1_e8_factors` (kind `misprint`, resolved by the paper's own (1.5) and Theorem 1.1): $B_{19}(11)$,
$S^{39}$ at 17 and $S^{47}$ at 19, printed $B_{15}(11)$, $S^{29}$, $S^{39}$. Tables 5 and 6 ($E_7$, $E_8$, rows from $p=11$) say nothing at 5 and 7 and
are the table `mimura_toda_1970_p_geq_11` on the base `p_geq_11` (`citation_checked`, Konrad's decision of the same day): $E_7$ for
$3\leq i\leq41$, $E_8$ for $3\leq i\leq81$ without degree 74; no integral cell of $E_7$, $E_8$ lies there to compare with. The cells of `p_geq_5` agree with the integral cells of $F_4$ ($i\leq23$) and $E_6$ ($10\leq i\leq22$) after inverting 2 and 3 (check
W049).

## Log, 2026-12-22 (Claude, the degree-1 Hurewicz map and $\pi_1$ of $S^{i+1,i}$)

Found by the leads catch-up of 2026-12-21 (arXiv 2026-12-07 to 12-21), read by the campaign's readers, then checked here at the
locators. Wittich, arXiv 2612.22232v1 (14 Dec 2026, four pages), on the text layer: the standing assumption of a perfect base
field (p. 2) and Corollary 2.4 (p. 4), the degree-1 Hurewicz map $\pi^{\mathbb{A}^1}_1(X)\to H^{\mathbb{A}^1}_1(X)$ is an
epimorphism for every pointed $\mathbb{A}^1$-connected Nisnevich sheaf $X$. Du, arXiv 2612.24342v1 (15 Dec 2026), on the text
layer: Theorem 3.5 (p. 7), the same for every pointed $\mathbb{A}^1$-connected motivic space over a perfect field; the rest of
the paper (pp. 3–6, 8–45) not read. With $H^{\mathbb{A}^1}_1(S^1\wedge\mathbb{G}_m^{\wedge i})=\KMW_i$ (Morel, Remark 5.42) this
resolves erratum `morel_remark_5_42_degree_one_hurewicz` (reading (b): the epimorphism rested on the general statement, which is
now proved), and family `pi1_s1_gm_contractions_open` again carries the bound `surjects_onto` $\KMW_{i-b}$. Du, arXiv 2612.28733v1
(17 Dec 2026), on the page images of pp. 1–3 (the text layer garbles the formulas): the standing assumption, a perfect field of
characteristic $\neq2$ (p. 1 and §2), Theorem A (non-abelian for $r\geq3$; the commutator quotient
$\KMW_{2r}/((1+\varepsilon^r)\KMW_{2r}+\rho^{r-2}\KMW_{r+2})\cong\gamma_2P_r/\gamma_3P_r$; class 2 with commutator exponent 2 in even
weight; class 3 and $\KM_{3r}/3\cong\gamma_3P_r$ in odd weight), Theorem B (the presentation; $(P_r)^{\mathrm{ab}}\cong\KMW_r$) and
Theorem C (for $m=0$: $0\to\KMW_4/6h\KMW_4\to\pi_2(\mathrm{SL}_2)\to\mathbf{GW}^2_3\to0$, nonsplit). New families `pi1_s1_gm_even`,
`pi1_s1_gm_odd` (`citation_checked`, base: perfect field, char $\neq2$); `pi1_s1_gm_open` keeps characteristic 2 open;
`pi_2_0_of_s_3_2` gets the exact kernel and `split: no`. The proofs were not read. A single-author preprint, not refereed, whose
section on methods says ChatGPT was used for arguments and drafting; entered with `status: proved` like any preprint with a proof,
with the caveat in each verification note. Not entered: Theorem C for $m\geq1$, Corollaries 4.2 and 4.3 (contractions), Theorem 7.1
(the summands $\mathbf{k}_{r+2}(3)$ and $\mathbf{k}_{2r+2}(3)$ of $\pi_2$), read only as the reader's notes.

## Log, 2026-12-22 (Claude, the problems on `/open/` against the literature of 2023–2026)

Every problem and open item on `/open/` checked for later work (`research/open-problems-review-2026-12-22.md`). Two problems
get a step; no status changes. Problem `morel_finite_generation_conjecture`: Bachmann–Hopkins, arXiv 2611.02320v1 (sha256
91211135ea497565, text layer), Theorem 1.4 (p. 3) and Theorem 7.8 with its proof (p. 58): for $k$ of characteristic $p$,
$\pi_{**}(\mathbb{1}^\wedge_p)\cong\operatorname{Ext}(BP_{2*}BP)\otimes_{\mathbb{Z}[\eta]}K^{MW}_*(k)^\wedge_p$; the statement no longer says the
$p$-primary parts are open, finite generation stays open (the paper does not mention the conjecture). Problem
`minami_new_doomsday_conjecture`: Li–Li, arXiv 2602.20184v1 (sha256 857e772e9cb53353, text layer), Theorem 1.8 (p. 2),
Corollary 1.9 and Remark 1.10 (p. 3): $d_2(e_j)=h_0x_{j-1}\neq0$ for $j\geq2$; Benson–Li, arXiv 2611.02614v1 (sha256
e953abef246e64e2, text layer), Theorem 1.4 and the paragraphs after Remark 1.1 (p. 3): the families $f_j$, $p_j$, $D_3(j)$,
$p'_j$, and of the seven indecomposable families of the 4-line only $d_j$ and $g_{j+1}$ remain. Lin–Wang–Xu, arXiv
2412.10879v2, Questions 1.6 and 1.7 (p. 3) read again: a $\theta_6$ of order 2 and a $\theta_5$ with $\theta_5^2=0$ are still
open there; no later paper answering them was found.

## Log, 2026-12-22 (Claude, the $5$-component of $\pi_{25}(G_2)$)

- Toda, *Composition Methods* (1962), Konrad's scan (sha256 `5d45d036e7f1`), page images of the printed pp. 176–179 (PDF pp. 183–186,
  110 dpi): Theorem 13.4 (p. 176), (13.6)$'$ (p. 177), Lemma 13.5 (p. 178) and Proposition 13.6 (p. 179),
  $\pi_{2i(p-1)+1}(S^3;p)=\{\alpha_1(3)\circ\alpha_{i-1}(2p)\}\cong\mathbb{Z}_p$ for $2\leq i<p$. For $p=5$, $i=3$: $\pi_{25}(S^3;5)$ is
  generated by $\alpha_1(3)\circ\alpha_2(10)$, the fact the earlier check of Mimura–Toda's tables had taken without a source.
- Mimura–Toda 1970, page image of p. 322: §2, (2.1)–(2.3), the bundle $B_n(p)$ with characteristic element $\alpha_1(2n+1)$ and
  $\partial(Ex)=\alpha_1(2n+1)\circ x$.
- Hence $\pi_{25}(G_2;5)=0$ (the boundary kills $\pi_{25}(S^3;5)$, and $\pi_{25}(S^{11};5)=0$): Mimura–Toda's Table 2 is right at $5$.
  Entered: table `g2_degree_25`, $\pi_{25}(G_2)=\mathbb{Z}/224\oplus\mathbb{Z}/2$ (`citation_checked`; combining the components and the
  argument at $5$ are the atlas's); erratum `mimura_toda_1970_table_2_g2_degree_25` updated.

## Log, 2026-12-22 (Claude, the three leads of the review of `/open/`)

- Balderrama, arXiv 2604.12679v1, text layer, pp. 1–4 and 10–12: Theorem 1.8 (= 3.1), Corollary 1.9 (= 3.2) and Remark 1.10, a stable
  motivic Kahn–Priddy theorem for the transfer from $B_{\mathrm{\acute et}}C_p$ over a qcqs base with $p$ invertible. No statement on
  nilpotence; entered as a history line of `motivic_nishida_nilpotence`, status unchanged (`partly`).
- Bachmann–Hopkins, arXiv 2611.02320v1, text layer, p. 57: Theorems 7.2 and 7.3 ($\mathrm{MGL}/(t_1,t_2,\dots)\simeq H\mathbb{Z}$ and
  $s_*\mathrm{MGL}\simeq L_*\otimes H\mathbb{Z}$ over every scheme). The whole text searched for the slices of the sphere and for Voevodsky's
  Conjecture 9: not stated. Entered as a history line of `voevodsky_slices_of_the_sphere`, status unchanged; that Levine's argument
  would carry over is not claimed.
- Chen, arXiv 2611.39054v1, text layer, pp. 1–4 and 29: Conjecture 1.4 (= Voevodsky's Conjecture 15) and Theorem 1.5. Entered as
  context in `voevodsky_slice_convergence` (Conjecture 13), status unchanged. The proofs were not read; §7 discloses AI use.

## Log, 2026-12-22 (Claude, the rest of Du 2026, arXiv 2612.28733v1)

- Read in the text layer of v1, Theorem C also on the page image of p. 3 (120 dpi): Du's notation $K_i=\KMW_i$ and
  $\mathbf{k}_j(\ell)=\KM_j/\ell$ (pp. 1–2); Theorem C for all $m$ (p. 3); Corollaries 4.2 and 4.3 (p. 10); Theorems 5.13 and 5.14 (p. 23);
  the standing assumption $\operatorname{char}k\neq2,3$ of §7 and Theorem 7.1 with (7.1) (p. 29). The proofs were not read.
- Entered (`citation_checked`, each with the caveat that the paper is a single-author preprint of 2026-12-17 whose methods section names
  ChatGPT): `pi2_sl2_contractions_nonsplit` ($m=1,2$), `pi2_sl2_contraction_3`, `pi2_sl2_contractions_high` ($m\geq4$), with the symbol
  `KMWmod6h` for $\KMW_n/6h\KMW_n$; `pi2_s1_gm_odd_summands` and `pi2_s1_gm_even_summand` (open, with the summands of Theorem 7.1 as a
  bound); `pi1_s1_gm_odd_contractions` (open, with the quotient of Corollary 4.3 as a bound). The values over $\mathbb{C}$ at $m=3,4$
  agree with `pi_5_3_of_s_3_2_c` and `pi_6_4_of_s_3_2_c` ($\mathbb{Z}/2$, $\mathbb{Z}/12$); $h=0$ on $\W$ is the atlas's step.

### 2026-12-22 — Published sources in place of personal communications (claude-opus-5-6)

Every item that cited an e-mail of Jean Fasel or Aravind Asok was compared with the literature; where a paper states the same, the
e-mail is no longer cited (Konrad, 2026-12-22). Read for this in the cached text layers:

- Asok–Bachmann–Hopkins, arXiv 2306.04631v3, p. 69 (proof of Theorem 7.1.1): the maps $\pi_{d+j,j}(S^{2d-1,d})\to\GWsh^{d-j}_{d+1-j}$ "are
  epimorphisms for $j\geq d-3$" by Asok–Fasel's Theorem 5, "though are not known to be so for smaller $j$"; pp. 70–71, Theorems 7.2.1 and
  7.2.2 with their proofs, again.
- Asok–Fasel, arXiv 1403.4588v2, p. 4: Theorem 5, the definition of the stable groups, Corollary 6 ("For $j\leq3$"), said to follow
  immediately from Theorem 5.
- Relied on as logged before, not read again: Asok–Fasel–Williams, Theorem 3.3.10(1); Wittich, Corollary 2.4; Du, Theorem 3.5.

No published statement was found for two claims, which keep the e-mails: that Theorem 7.2.2(3) fails at $d=2$, and
$\pi_3((\mathbb{P}^1)^{\wedge2})\cong\KMW_4\oplus\pi_2(\mathbb{A}^2\smallsetminus0)$. Searched for the second: the cached papers (Hopf fibration,
Ganea's theorem, $S^{4,2}$, $\mathrm{HP}^1$) and one web search. Devalapurkar–Haine (arXiv 1912.04130v5) and Wendt (arXiv 1009.2930v3,
1012.0454v2) have the general tools, not this splitting.

### 2026-12-22 — The fixed point map at $s=2w$, $w=45$ (claude-opus-5-6)

- Behrens–Mahowald–Quigley, arXiv 2011.08956v4, page images: Figure 1.1 (p. 3), $w=\Delta\eta\bar\kappa$ in stem 45 and $w^2$ as a class of its own in
  stem 90; Lemma 7.3 (p. 47), $w$ is the image of the class detected by $\Delta h_1g$; Corollary 7.5 (p. 47), $w^2\in\pi_{90}(\mathrm{tmf})$ is in the
  Hurewicz image. So the square in $\pi_{90}$ of any class with image $w$ is nonzero.
- Entered: the problem `c2_fixed_points_split_diagonal`. Not computed: whether $i_*(w^2)$ is divisible by 2 in $\pi_{45}(P_{-45})$, and
  whether a class of order 2 has image $w$. `dugger_isaksen_2017_split_citation` is resolved as a wrong attribution (Konrad, 2026-12-22).

### 2026-12-22 — The range of bijectivity in Asok–Bachmann–Hopkins's survey (claude-opus-5-6)

- arXiv 2607.26190v1 (still the only version), text layer, pp. 2–3 and 14–16 again: Theorem 3 with footnote 1, the sketch of Theorem 1.5.1,
  Remark 1.5.3. Asok–Fasel–Hopkins, arXiv 1909.05185v3, text layer: Theorem 5.3.3 (p. 57, $n>1$) and Theorem 5.3.11 (p. 60), over fields
  that are not formally real.
- The atlas's step, no second reader: with $H^i(\mathbb{C},\mathbb{Q}(j))$ in the degrees that occur, the fibre of the comparison is nonzero only for
  $Q_{2r-2}\to Q_{2r-1}$ and $Q_{4r-2}\to Q_{2r}$, with kernel $\mathbb{C}^\times$ (in the second case $\mathbb{Q}$ modulo the Hopf invariants, extended by
  $\mathbb{C}^\times\otimes\mathbb{Q}$). Compared with the atlas's sections over $\mathbb{C}$ on quadric cells: $(2,1)\to(2,1)$, $(5,3)\to(3,2)$,
  $(6,3)\to(4,2)$, $(8,4)\to(6,3)$ and $(9,5)\to(6,3)$ agree.
- `abh_survey_bijectivity_claim` resolved; the surjectivity rule stays `announced`.

### 2026-12-22 — The Lean statement for $\theta_6$ (claude-opus-5-6)

- `classical_stable_pi_126_theta6`: the Lean statement was $\pi^s_{126}\neq0$ and is now "some element does not have mod 2 Adams filtration
  $\geq3$". No value and no citation changed.
- The atlas's step, no second reader: that this is the survival of $h_6^2$. It uses the lines 0 to 2 of the Adams $E_2$-page in stem 126 (as quoted by
  Lin–Wang–Xu, arXiv 2412.10879v2, p. 2; Adams's papers were not read) and the passage from spectra to spaces, written out in
  `lean/AtlasOfSpheres/Theory/Classical/AdamsFiltration.lean`.
- Checked by Lean: $0$ has every filtration, so the statement implies $\pi^s_{126}\neq0$; the class of the identity of $S^{n+1}$ does not have
  filtration $\geq1$, for every prime.

### 2026-12-22 — Three rows of Isaksen–Wang–Xu's tables for the cofibre of $\tau$ (claude-opus-5-6)

- Zenodo 6987227, `algNovikov-E2.csv` (SHA-256 `3c2d90286b8897907d628342809bc73a4ccda095d066d5e3fde364df606fd1d7`), lines 1903, 1904, 1982, 1983, 2040, 2647, 2932;
  Zenodo 6987157, `Adams-motivic-E2.csv` (`ae9a60596b2721fc71bdfac3d0bb6bc1d798caa065b1177bca5e27ddd2e058e1`), lines 1546, 1547, 1601–1603, 1646, 2026. The README of each
  record for the columns; "Beware that naming conventions have changed over time". Both records are the latest versions.
- The atlas's step, no second reader: the comparison with `data/ext/motivic-c-large.csv.gz` (classes 82.12.1 and 82.12.2, 84.12.2, 85.13.2 and 85.13.3, 90.19.3) and with the named
  classes of `algnov` 0.2.0 through the maps from and to the sphere.
- Entered: erratum `iwx_cofibre_tau_products_82_83_91` (`unclear`, open). No value changed. The references `IsaksenWangXu2022AlgebraicNovikovData` and `IsaksenWangXu2022AdamsData` are new.

### 2026-12-23 — Corrections in seven notes, and the essays (claude-opus-5-6)

- Ananyevskiy–Levine–Panin, arXiv 1504.04860v1, text layer, Remark 5 (p. 10): the rational group is "in general not zero"; for a number field $H^1(K,\mathbb{Q}(n))$ has dimension $r_2$ ($n$ even)
  or $r_1+r_2$ ($n$ odd). Note `motivic_serre_finiteness`: over $\mathbb{Q}$, $(-1,-2)$ is torsion and $(-1,-3)$ has rank 1.
- Guillou–Isaksen, arXiv 1907.01539v1, text layer, p. 1: whether $\eta$ has fixed points of degree $2$ or $-2$ depends on orientations. Belmont–Xu–Zhang, arXiv 2211.04611v1, Theorem 1.3: $2=\omega_0+\rho\eta$ and
  $\eta\omega_0=0$, so $2$ in their choice. Note `bredon_landweber_coweight_zero`.
- Hatcher, VBKT, §4.1 (p. 108): complex K-theory gives $a_n/2$, real K-theory $a_n$. Note `k3_and_twenty_four`.
- The atlas's own values against the notes: stems 70 and 71 (`three_primary_classes_stems_31_80`), completions at $\eta$ (`beyond_k1_local_sphere`), weight 0 over $\mathbb{R}$ (`beyond_real_closed_fields`),
  $\eta\sigma$ in stem 8 (`eta_j_family`; Mahowald's page was not read again).
- For the essays read again: Adams 1966, Theorems 1.5 and 1.6 (pp. 21–22; for $4n-1\equiv7\pmod8$ the order is known up to a factor 2); Isaksen–Wang–Xu 2023, arXiv v3, Theorem 1.5 and Conjecture 1.7 with the paragraphs
  after it (pp. 9–10); Freed, (5.60)–(5.63). Everything else in them rests on the checks of the notes they draw on. The atlas's own steps: the kernel of $\pi_7(S^4)\to\pi_8(S^5)$ has component $\pm2$ in
  $\mathbb{Z}$, 15 smooth 7-spheres without orientation, the table of bounds at the prime 2.

### 2026-12-23 — The 2-primary 109-stem (claude-opus-5-6)

- Lin–Wang–Xu, dataset (`kervaire_csv.rar`, sha256 5c447901c2f12e0d; dated 2025-02-15, the latest version by DataCite), read by a script. `S0_AdamsE2_ss.csv`: six permanent classes of stem 109 that
  are not hit (filtrations 8, 9, 10, 10, 13, 15); the only undetermined differential into or out of the stem is $d_5$ on (109,5); (108,9) supports a $d_2$; both classes of (108,10) are not hit.
  `S0_AdamsE2_generators.csv`: (109,5) is $D_{11}$. `cofseq_S0__C2__S0.csv`, rows iC = 2: five classes detect elements killed by 2, and 13 → 15.
- Zenodo 6987227, `algNovikov-E2.csv` (sha256 3c2d90286b889790), lines 4748 and 4608: `DD11` (109, 5, weight 57, bottom cell) has $d_5$ = `D h1 h6 g` (108, 10, weight 57, bottom cell). The columns
  by its README. `algnov` finds a $d_5$ from the same place.
- The atlas's steps, no second reader: no $d_2$, $d_3$, $d_4$ on $D_{11}$ over $\mathbb{C}$ (weights and τ-torsion from `data/ext/motivic-c-large.csv.gz`: (108,7) and (108,9) have one τ-free
  generator each, (108,8) is zero); naturality to the cofibre of $\tau$; inverting $\tau$; the group from order and number of summands.
- Entered: `classical_stable_pi_109_two_primary_lwx`; the ranges of the stems 108 (at most $2^4$) and 109.

### 2026-12-23 — The stems 92, 93, 97 and 110, and ranges to stem 127 (claude-opus-5-6)

- Lin–Wang–Xu, dataset (`kervaire_csv.rar`, sha256 5c447901c2f12e0d), read by a script. `S0_AdamsE2_ss.csv`: into and out of the stems 93, 97 and 110 nothing is undetermined; for stem 92
  only $d_5$ on $(92,4)$. `cofseq_S0__C2__S0.csv`, rows iC = 2: the classes of small level detect elements killed by 2, so their number is the number of cyclic summands. Decided on all classes
  of the stems 92 (4 of 5), 97 (7 of 7) and 110 (10 of 12); in stem 93 two of eight are open.
- Isaksen–Wang–Xu 2023, Lemma 5.65: as for stem 91.
- Bruner–Rognes, preliminary version of Surveys 253 (sha256 cad4df7d4f605740), text layer: Proposition 11.83 with its proof (p. 499), $2\kappa_4=\iota(\bar\kappa\{w\}^2)\ne0$ in degree 110; Table 9.4
  (p. 340), $\Gamma_B\pi_{110}(\mathrm{tmf})=\mathbb{Z}/4$. DOI, year and series from the Crossref record.
- Ravenel 2003, Theorem 1.1.14 (as logged on 2026-12-06): at 7 the cokernel of J has only the stems 82 and 93 in dimensions $\le246$.
- The atlas's steps, no second reader: the groups from order and number of summands; in stem 110 the exclusion of $(\mathbb{Z}/2)^9\oplus\mathbb{Z}/8$ by tmf; the ranges (`scripts/ext_published_ranges.py`).
  Test: order and number of summands lie in the ranges that the two files give in all 88 stems up to 90 with a value.
- Entered: `classical_stable_pi_92_lwx`, `classical_stable_pi_93_lwx`, `classical_stable_pi_97_lwx`, `classical_stable_pi_110_two_primary_lwx`; the open cells for stem 97 (Adams) and 110
  (Behrens–Hill–Hopkins–Mahowald) left their tables.

### 2026-12-23 — The 91-stem (claude-opus-5-6)

- Lin–Wang–Xu, dataset (`kervaire_csv.rar`, sha256 5c447901c2f12e0d, as on 2026-12-15), read by a script. `S0_AdamsE2_ss.csv`: six permanent classes of stem 91 that are not hit
  (filtrations 9, 12, 13, 45, 46, 47); the only undetermined differential out of the stems 91 and 92 is $d_5$ on $(92,4)$. `cofseq_S0__C2__S0.csv`: the classes of filtration 9,
  12, 13 and 45 have nonzero image in $\pi_*(S/2)$, those of 46 and 47 are divisible by 2.
- Isaksen–Wang–Xu 2023, arXiv 2001.04511v3, text layer: Lemma 5.65 and its proof (pp. 49–50), $d_5(g_3)=h_6d_0^2$, not checked step by step; Lemma 5.31 (p. 42) and Lemma 7.144
  (p. 90), $M^2h_1$ is not hit and detects $\eta\theta_{4.5}^2$. The paper claims completeness to stem 90 only.
- The atlas's step, no second reader: the order $2^5$, three cyclic summands, one of them the $\mathbb{Z}/8$ of the image of J. Test of the reading: number of summands and order at
  the prime 2 from the two files against the atlas's groups in the stems 1 to 90. 78 agree, 10 differ (67, 69, 70, 72, 73, 78, 79, 80, 83, 87), each next to an entry the dataset leaves
  undetermined; 85 and 86 have no value to compare.
- Entered: `classical_stable_pi_91_lwx`; the open cell for stem 91 left the table `adams_image_of_j_stems_91_124`.

### 2026-12-23 — Technique pages: examples, four new pages, methods of the tables (claude-opus-5-6)

Each `example` and each new `summary` was written from the passages at its citations' locators. Read this day unless a date is given:

| Item | Passages read |
|---|---|
| `freudenthal_suspension` | Hatcher, Cor. 4.24, 4.25 (pp. 360–361), §4.J with Cor. 4J.4 (pp. 473–474); Freudenthal 1938 and G. W. Whitehead 1953 on 2026-12-07 |
| `serre_method` | Serre 1951, Ch. V, no. 1 (pp. 489–490; Prop. 5 on 2026-12-04); Serre 1953, Ch. IV up to Prop. 7 (p. 283), Prop. 10 (p. 284) |
| `toda_brackets` | Toda 1962, Introduction (pp. 1–4), Ch. I to Prop. 1.4 (pp. 9–11), Ch. V to Prop. 5.8 (pp. 39–43); Oda 1979, Introduction (p. 49); Mimura–Mori–Oda 1974, §1 (p. 277); Miyauchi–Mukai, abstract |
| `cofiber_of_tau` | Gheorghe–Wang–Xu, arXiv 1809.09290v3, pp. 1–12 and 16 (Theorems 1.3 = 1.17, 1.18), no proof; Isaksen–Wang–Xu, arXiv 2001.04511v3, pp. 2–3; Ravenel §4.4 (p. 144); Dugger–Isaksen 2010 §4 (v1, p. 10) |
| `hopf_fiber_sequences` | Hatcher, Example 4.51; Mimura–Toda and Serre as read for `hopf_splitting_s4_s8` and `toda_unstable_table` |
| `ehp_spectral_sequence` | Hatcher §4.J (pp. 473–474); Toda 1962, Prop. 5.1 (p. 39) |
| `adams_spectral_sequence`, `adams_novikov_spectral_sequence` | Ravenel, 2nd edition (online PDF): pp. 3, 5, 8–9, 12, 60, 144, 213, 227 |
| `contractions`, `milnor_witt_k_theory` | Morel ms pp. 15, 65–66, 120. $\mathrm{W}(\mathbb{C})$ and $\mathrm{W}(\mathbb{R})$ from Sylvester's law of inertia, no locator |
| `hermitian_k_theory`, `slice_spectral_sequence` | Röndigs–Spitzweck–Østvær 2019 (v2), pp. 2, 10–11, 14, 57–58 |
| `motivic_adams_spectral_sequence`, `rho_bockstein_spectral_sequence` | Dugger–Isaksen, arXiv 0901.1632v1, §4 (p. 10); arXiv 1502.01007v1, Prop. 3.2 (p. 7) |
| `affine_grassmannians` | Asok–Bachmann–Hopkins, arXiv 2210.05933v3, Theorem 6.7 (p. 22); Asok–Fasel (Duke), Theorem 7.4 |
| `milnor_moore`, `obstruction_theory` | Hatcher, Theorem 4J.1, Example 3C.7 (p. 288), Theorem 4.57 (p. 393); the conclusions are the atlas's step |
| `complex_realization`, `real_realization`, `equivariant_obstruction_theory` | as read for `complex_realization_morel_eta_eta2`, `afw_real_mw_line`, `c2_equivariant_degree`; Toda 1962, Ch. V |

Methods entered at tables and rules (`techniques`), from what the sources say of themselves: Toda 1962 (Introduction); Mimura–Toda 1963 (p. 38); Mimura–Mori–Oda 1974 (p. 277); Oda 1977 (p. 202)
and 1979 (p. 49, also for Mimura 1965, which was not read for this); Miyauchi–Mukai and Yang–Wu (abstracts); Toda 2003 (abstract); Isaksen–Wang–Xu 2023 (Chapter 1); Serre 1951 and 1953.
Not entered: Toda 1966 and 1968.

## Log, 2026-12-23 (Claude, the references' bibliographic data and notes, SPEC §13.49)

- DOIs, volumes, pages and years: 108 DOIs added and 29 works listed as preprints given their published version, each from the publisher's record at Crossref, matched by title, authors
  and, where the atlas had them, volume and pages. The published versions themselves were not opened; `read` still names the version that was. Years: the year of the volume, where the
  record gives only the online date (Proc. AMS 149, Trans. AMS 370 and 374, J. Eur. Math. Soc. 24).
- Left as they are because the records disagree: Röndigs–Spitzweck–Østvær 2024 (pp. 1019–1086 on arXiv, 1017–1084 at Crossref) and Barratt–Jones–Mahowald 1983 (pp. 9–23 in later
  bibliographies, 9–22 at Crossref).
- The old `note` texts, with the dates of receipt, the copies used, their hashes and the origin of each bibliographic record, are in `data/atlas.yaml` at commit `7d447dd9`. The one hash that
  stood only there: the Resolution Lean overview, SHA-256 beginning `4e1dd19a2ce5eab2`.

### 2026-12-23 — The questions on $\theta_6$ and $\theta_5$ (claude-opus-5-6)

- Lin–Wang–Xu, arXiv 2412.10879v2 (sha256 9377faa5f2cdfc39), text layer, p. 3: Questions 1.6 (a $\theta_6$ of order 2) and 1.7 (a $\theta_5$ with $\theta_5^2=0$), "still open" there;
  the paragraph before them: the theorem of Barratt–Jones–Mahowald (1983), and $2\theta_j=0$ for $j\leq5$ (Mahowald–Tangora; Xu 2016 and Isaksen–Wang–Xu for $j=5$); after them: a yes to 1.7
  gives a yes to 1.6. The papers of 1983 and 2016 were not read (`second_hand`).
- Entered: `strong_kervaire_theta_6`, split off from `kervaire_invariant_problem`. The new fields `asked` and `remaining` of the problems not settled repeat what their
  statements and histories already say; nothing was read anew for them.

## Log, 2026-12-23 (Claude, the odd primes; `/ext/odd/`)

- Miller–Ravenel–Wilson 1977, text layer: Theorem 2.6 (p. 477 f.), the summands of $H^2BP_*$ at odd $p$ with the three conditions.
- Ravenel 2003, second edition, text layer: Proposition 4.4.2 (p. 128), Theorem 4.4.20 (p. 134) and 4.4.22 with the remarks after it (p. 137: no other differentials in that range), Theorems 5.2.6 (a), 5.3.7 (a),
  5.4.1, Lemma 5.4.3 (p. 173 f.), pp. 279–281; Tables A3.4 and A3.5 as in `research/odd-primes.md`.
- Bruner–Rognes, preliminary version of Surveys 253: p. 464, who computed how far. Aubry 1984 itself was **not** read; the pages say so.
- Computed, no second reader: the tables `data/ext/adams-novikov-P.json`. The numbers of classes agree with `sseq` in the ranges named in `research/odd-primes.md` §§2, 6; products and group extensions have no second program. Found on the way: the last degree of Theorem 4.4.20 at $p=3$.

## Log, 2026-12-23 (Claude, generators and products of the stems 0 to 20; SPEC §13.52)

- Toda 1962, on page images of the scan: p. 189 (table of generators of $G_k$, the ten "relations in secondary compositions"), pp. 190–191 (Theorem 14.1 with its proof). Entered: all generators, the ten brackets, every product of the theorem.
  The chapters the proof refers to were not read.
- Ravenel 2003, second edition, on page images: pp. 366–367 (Table A3.3, stems 6 to 20, and the list of omitted $v_1$-periodic summands), p. 369 (Table A3.4). The list prints $\mathbb{Z}/(4)$ for $k=3$ at 2, where
  the group is $\mathbb{Z}/8$; not used.
- Isaksen–Wang–Xu, arXiv 2001.04511v3, p. 97 (Table 1, on the page image).
- $\nu^2\kappa=4\bar\kappa$: Ravenel gives it on the level of names; exact by our table, since the class is the last one of stem 20.
- Computed, no second reader: `data/ext/low-stems-2.json`. It agrees with the groups in every stem 1 to 20 (`tests/test_low_stems.py`).

## Log, 2026-12-23 (Claude, generators of the stems 21 to 28; SPEC §13.52)

- Ravenel 2003, second edition, on page images: p. 367 (Table A3.3, stems 21 to 28), p. 369 (Table A3.4, stems 23 and 26).
- Isaksen–Wang–Xu, arXiv 2001.04511v3: p. 97 (Table 1), the first rows of Table 15 (p. 125), Table 18 (p. 127), Table 24 (p. 134), on page images and in the text layer. The bracket $\langle\sigma,16,2\rho_{15}\rangle$ for $\rho_{23}$:
  Table 10, text layer only.
- Computed, no second reader: stems 21 to 28 of `data/ext/low-stems-2.json`. The groups agree with the atlas's values, with one hidden extension, in stem 23. On the way an error in our program was found and fixed, not in published data beyond
  it: a class missing from the file of the cofibre was read as having no differential. The stems 1 to 20 did not change.
- The names of the odd generators of the image of J ($\alpha_6'$, $\alpha_{3,5}$, …) and $\zeta_{27}$ are ours, after Toda's pattern; the orders are those of the image of J.

## Log, 2026-12-23 (Claude, stem 29 and the unstable generators in stems 1 to 7; SPEC §13.52, §13.53)

- Stem 29: $\alpha_1\beta_2$ at 3 from Ravenel 2003, Table A3.4 (p. 369, page image). At 2 nothing is left; this uses the ledger's $d_3$ at (30, 6), whose proof is ours and rests on published $d_2$ as well.
- Toda 1962, page images of pp. 39–46 and 48–50: Propositions 5.1, 5.3, 5.6, 5.8, 5.9, 5.11, 5.15; (5.3)–(5.16) as far as on these pages; Lemmas 5.4, 5.5, 5.7, 5.13, 5.14. Page 47 was not read. The proofs were read only where the suspension
  or the Hopf invariant is stated in them.
- On p. 49 the statement of Lemma 5.14 and the end of its proof differ in an index: $H(\sigma'')=\eta_{11}^2$ and $\eta_{12}^2$. $H(\sigma'')$ lies in $\pi_{13}(S^{11})$, so the statement is right.

## Log, 2026-12-23 (Claude, orders of unstable 2-primary groups; SPEC §2.3.2)

- Baer, arXiv 2609.23984v1 (sha256 4f33557e6492355c): Tables 2, 3 and 4 (pp. 14–16), rows $s=33$ to 50, columns $n=2$ to 35, on the page images and in the text layer, which agree; Theorem 1.1 (p. 1), §1.3.1 (p. 3), §1.4,
  the assumptions in §3 and §4.5 (p. 13), text. Entered in `baer_orders_stems_33_50` (584 cells) and `baer_order_two_stems_36_48` (12 cells of order $2^1$).
- What it rests on: all differentials of the stable Adams spectral sequences of $S$ and $S/2$ to stem 80, assumed after Isaksen–Wang–Xu and Lin–Wang–Xu. The proofs are by computer; they were **not** checked, and the program was not rerun.
- Compared: no conflict with 574 groups of the atlas (498 orders equal, 59 inside the range, 17 with a $\mathbb{Z}$, where the source gives none).
- $\pi_{52}(S^2)$: the source has the range $2^5$ to $2^6$, but $2^6$ exactly for the isomorphic $\pi_{52}(S^3)$. Entered as printed, with a note.

## Log, 2026-12-23 (Claude, the unstable generators in stems 8 to 13; SPEC §13.53)

- Toda 1962, page images of pp. 51–81 (Chapters VI and VII): Theorems 7.1, 7.2, 7.3, 7.4, 7.6, 7.7; Lemmas 6.1 to 6.7 and 7.5; (6.1), (6.2), (7.1) to (7.30).
- Suspensions that no single formula states, taken from two: $E(\nu_8\sigma_{11})=2\sigma_9\nu_{16}$ up to an odd factor, from $E\Delta=0$ and (7.19); $E(\nu_4^2\sigma_{10})=0$, from $\Delta(\sigma_9\nu_{16})$ (p. 76) and
  $E^2\pi_{16}(S^3)=0$ at 2 (p. 77).
- $E(\eta_2\varepsilon')=0$ is our argument; (7.11) leaves $0$ and $\eta_3^2\mu_5=2\mu'$. $E(\eta_2\varepsilon')=\eta_3\circ E\varepsilon'$ and $E\varepsilon'\in\pm\{E\nu',2\nu_7,\nu_{10}\}$, so by Proposition 1.4 it lies in
  $\{\eta_3,E\nu',2\nu_7\}\circ\nu_{11}$, which consists of multiples of $\varepsilon_3\nu_{11}$ as $\pi_{11}(S^3)$ is $\{\varepsilon_3\}$ at 2. $\varepsilon_3\nu_{11}$ and $2\mu'$ are independent (Theorem 7.4).
- Misprints: Theorem 7.7 (p. 75) has $\nu_4^2\circ\sigma_8$ for $\nu_4^2\circ\sigma_{10}$ (entry `toda_1962_theorem_7_7_index`). In the proofs, without effect: p. 63 has $E\sigma'\circ\eta_{14}$ and $E\sigma'\circ\eta_{14}^2$ for $\eta_{15}$, and
  p. 71 has $\bar\nu_8\circ\nu_{15}$ for $\bar\nu_8\circ\nu_{16}$; Theorems 7.1, 7.2 and 7.4 have the right indices.

## Log, 2026-12-23 (Claude, the unstable generators in stems 14 to 19; SPEC §13.53)

- Toda 1962, page images of pp. 95–111 (Chapter X) and 135–171 (Chapter XII): Theorems 10.3, 10.5, 10.10, 12.6 to 12.9, 12.16, 12.17, 12.22, 12.23, with the lemmas and numbered relations between them.
- Mimura and Toda 1963, page image of p. 39: (15.1)′ leaves $2\kappa_7=\bar\nu_7\nu_{15}^2$ or $2(\kappa_7+2\sigma'\sigma_{14})=\bar\nu_7\nu_{15}^2$; (15.5) changes $\kappa_7$ so that the first holds, and then $2\kappa_n=0$ for $n\geq10$.
- Yang, Hirato, Lee, Miyauchi, Mukai and Ohara 2026 (arXiv 2610.28447v4), page images of pp. 238–241 and 257: Table A.2.1 (Ôguchi's table, revised) and B.1.9. From there: $\nu_5\circ E\rho''=0$ (they cite Ôshima 1982),
  $\nu_5\circ E\sigma'\circ\sigma_{15}=0$, $\sigma_{10}\nu_{17}^3=\sigma_{10}\eta_{17}\varepsilon_{18}=0$, $2\xi''=\sigma_{10}\zeta_{17}$ up to an odd factor, and the generators of the single summands of $\pi_{28}(S^{10})$, $\pi_{29}(S^{11})$ and
  $\pi_{30}(S^{12})$ (they cite Oda 1986). Toda gives these three groups with generators, but not which generates which summand. Ôshima, Oda 1986 and Ôguchi were not read.
- $E^2\eta^{*\prime}$: stably $\eta^{*\prime}$ lies in $\langle\sigma,4\sigma,\eta\rangle\supset\langle\sigma,2\sigma,2\eta\rangle\ni0$, with indeterminacy $\{\sigma\mu\}$. So it is $0$ after adding $\sigma_{15}\mu_{22}$ to $\eta^{*\prime}$ if needed, which stays in the bracket.
- Misprints in Toda's proofs, without effect on the theorems: p. 97 has $\nu_5\sigma_6\nu_{15}$ and $\nu_5\eta_7\mu_8$ for $\nu_5\sigma_8\nu_{15}$ and $\nu_5\eta_8\mu_9$; p. 99 $\nu_5\zeta_9$ for $\nu_5\zeta_8$; p. 149 $E^2\bar\mu'\sigma_{16}$ and $\eta_2\mu'\sigma_{15}$ for
  $E^2\mu'\sigma_{16}$ and $\eta_2\mu'\sigma_{14}$.

## Log, 2026-12-23 (Claude, Oda 1979; the Hopf invariant of $\kappa_7$)

- Oda 1979, a scan of the journal version in Konrad's library (SHA-256 5d9c4d6aaaf74b37), page images: Theorem 1 (pp. 50–52), Theorem 2 (pp. 80–81), Theorem 3 (pp. 104–106), Proposition 9.20 (pp. 144–145), and pp. 60, 82, 83, 111,
  113, 142. It was marked as not seen until now, and its groups were cited through Yang et al. 2026. The proofs were not checked, and Proposition 9.10 (stem 32) was not read.
- Compared by a script, from the orders typed from the page images: 196 pairs (stem, sphere) in stems 25 to 31 and $n=2,\dots,5$ in stem 33 are equal to Yang et al., Appendix B, whose groups the atlas has. By eye: $n=6,7,8$ in stem 33,
  up to the extensions that Oda leaves open. $\pi_{39}(S^6)$ has order $2^8$ on p. 145, as in the atlas; the announcement of 1977 (part II, p. 218) has $2^7$.
- The four misprints in relations that Yang et al. name (pp. 250–251) are in this copy, on pp. 60, 82, 111 and 113. No entry of the atlas uses these relations.
- $H(\kappa_7)=\bar\nu_{13}$: Yang et al. 2026, page image of p. 35, item (10), for the $\kappa_7$ with $2\kappa_7=\bar\nu_7\nu_{15}^2$. They credit a paper on the 32-stem, which was not read for this.

## Log, 2026-12-24 (Claude, the split groups as motivic spaces; SPEC §13.54)

Read in the text layer of the arXiv versions named; the journal versions were not compared.

- Asok–Fasel, *Algebraic vector bundles on spheres* (1204.4538v3): Theorem 2.2 (p. 7), Lemma 2.7, Remark 2.8 and Proposition 2.9 (p. 9), Lemma 3.1 (p. 10), Theorem 3.2 (p. 11), Corollary 3.11 (p. 17), Theorem 3.14 and Proposition 3.15
  (p. 20), §5 on realization (p. 31), Theorem 5.5 with its proof (p. 32). Proposition 3.15 is printed for "$nm\geq1$" and has no $n$; we read $m\geq1$. It is not entered as a misprint before the journal version is compared.
- Asok–Fasel, Duke 2014 (1204.0770v5): Proposition 2.2 (p. 6), Corollary 2.4 (p. 6), Theorem 2.6 (p. 7), Theorem 3.3 (p. 10), Proposition 4.4 (p. 12), Theorem 7.5 with its proof (pp. 29–30).
- Morel–Sawant (2007.14770v3): Theorem 1 (p. 2) and Remark 5 (p. 4). The proof of Theorem 1 was not checked.
- Asok–Hoyois–Wendt (1704.03657v1): Lemma 3.2.1 (p. 20), Proposition 3.3.1 (p. 23), Theorem 3.4.6 (p. 28), Remark 3.4.7, Theorem 3.4.9 (p. 29).
- Morel 2012, manuscript: Remark 5.40 ($\operatorname{SL}_2\to\mathbb{A}^2\smallsetminus0$ is an $\mathbb{A}^1$-weak equivalence) and Remark 5.41 ($\mathbb{A}^n\smallsetminus0$ as a sphere). The entry `pi_2_0_of_s_3_2` cites only the second for the equivalence.
- Which way the information goes between $\operatorname{SL}_2$ and $\mathbb{A}^2\smallsetminus0$. Morel, Remark 5.40 and the text before Lemma 6.14: $\pi_1$ is abelian because $\operatorname{SL}_2$ is a group, its value comes from the Hurewicz theorem. Asok–Fasel (Duke, v5), introduction before Theorem 3 and §3: $\pi_2$ is computed for $\operatorname{Sp}_2$, from the torsor $\operatorname{Sp}_4\to\operatorname{Sp}_4/\operatorname{Sp}_2$. Both read in the text layer.
- **Our own steps.** Contraction is exact, so it can be applied to the short exact sequences of the sources: the contracted sequences for $\pi_n(\operatorname{Sp}_n)$ (`msp_first_unstable_contracted`), and the contractions of $\pi_2(G_2)$ in weights $1$ to $3$ and
  from $5$ on (`mexc_g2_pi2_weight_1`, `mexc_g2_pi2_contracted`, `mexc_g2_pi2_vanishing`); weight $4$ is Theorem 3.4.9 over a separably closed field and the same step over the others.
- Compared by the validator over $\mathbb{C}$, where complex realization is an isomorphism: $\pi_{2n-1}$ and $\pi_{2n}$ of $\operatorname{SU}(n)$, $\pi_{4m+2}$ of $\operatorname{Sp}(m)$, $\pi_3$ and $\pi_6$ of $G_2$. The values agree.

## Log, 2026-12-24 (Claude, the split spin groups; SPEC §13.56)

Read in the text layer of the arXiv versions named; the journal versions were not compared.

- Asok–Hoyois–Wendt (1704.03657v1): Theorem 2.3.5 (p. 13), Proposition 2.3.8 with its proof (pp. 16–17), Proposition 3.1.3 (p. 19), Proposition 3.4.1, the paragraph on the coincidences and Proposition 3.4.2 (p. 25), Corollary 3.4.3 with its proof (p. 27).
- Wendt, spin torsors (1704.07768v1): Propositions 4.1 to 4.8 (pp. 8–9), Remark 5.24 (pp. 18–19).
- Wendt, Witt cancellation (1810.04228v1): Remark 2.10 (p. 7), Propositions 4.1 (p. 15) and 4.5 (p. 17), Proposition A.1 with its proof and Remark A.2 (pp. 24–25).
- Asok–Fasel, Duke 2014 (1204.0770v5): the negative Grothendieck–Witt groups after Definition 4.1 (p. 11). Asok–Fasel–Hopkins (1909.05185v3): Remark 5.2.9 and Lemma 5.2.10 with its proof (p. 53); the degree in the lemma is a misprint
  (`afh_2022_lemma_5_2_10_pi1`).
- **Our own steps.** Proposition A.1 is for $\operatorname{SO}(n)$; the double covering is an isomorphism on $\pi_i$ for $i\geq2$. Its contractions, down to the Witt sheaf (`mspin_stable_*`). The edge of the stable range, from the connectivity of the quadrics.
- Compared by hand with the stable compact group: the weights $i+1$ over $\mathbb{C}$ give $\mathbb{Z},\mathbb{Z}/2,\mathbb{Z},0$ for $i\equiv3,0,1,2\pmod4$, as $\pi_{2i+1}(\operatorname{SO})$ does.

## Log, 2026-12-24 (Claude, the groups with an involution; SPEC §13.57)

Read in the text layer; journal versions were not compared. No source was found that states $C_2$-equivariant homotopy groups of these groups.

- Keurentjes (hep-th/0210178v3), Appendix C.1 (p. 46): the table of the maximal compact subgroups of the split forms. The author says he disregards global differences, so the entries use it from degree $2$ on only.
- Morel–Sawant (2007.14770v3), Remark 16 (pp. 8–9): $G(\mathbb{R})$ path-connected, $\pi_1$ equal to $\mathbb{Z}/2$, or $\mathbb{Z}$ for symplectic type; $\pi_1$ and $\pi_2$ of $G(\mathbb{C})$ vanish. Its proof was not checked.
- Gritschacher–Hausmann (1807.06864v2), Theorem 1.1 (p. 1), Remark 2.5 (p. 6) and §3.3 (p. 13). Greenlees (1705.09365v3), §3 to the text after Lemma 3.4 (pp. 10–13).
- Mimura–Toda 1991, Ch. IV, Table 4.1 and Theorem 6.2, in the text layer of the scan, which is poor in the table; the periodic groups agree with those of `classical_so`.
- **Our own steps.** The polar decomposition is compatible with conjugation. The splitting $\operatorname{U}\cong\operatorname{SU}\times S^\sigma$. The reading of $\pi_{i+(b-1)\sigma}(k\mathbb{R})$ as $\pi_{i-b+1}(\mathrm{KO})$ for $i\geq0$, $b\geq1$, from the basis in the source. The stable ranges,
  from the connectivity of representation spheres. The degrees $0$ and $1$ in small weights, from the cells of $S^{i+b\sigma}$.
- **Compared.** The exact sequence $\pi_{i+b}(G)\to\pi^{C_2}_{i+b\sigma}\to\pi^{C_2}_{i+(b-1)\sigma}\to\pi_{i+b-1}(G)$ in the 451 cells where all four groups are in the atlas: ranks and zeros are consistent. The first version of `c2su_stable_zero` had a wrong condition, and `c2exc_pi1` held in too
  many weights; both were found by reading the tables, before the commit.

## Log, 2026-12-26 (Claude, two entries for the Corrections page, found while working on the stems 85 and 129)

- `isaksen_wang_xu_2023_lemma_5_26_weight`: arXiv 2001.04511v3, p. 41 and p. 112 on the page image, Lemma 5.50 (p. 45) and Table 4 (p. 106) in the text layer.
- `davies_2026_corollary_4_4_gap`: arXiv 2511.02324v2, pp. 2–3 and 13–18, p. 16 on the page image. **Our own step**, unrefereed: Corollary 4.4 fails in stem 130. Computed from the tables of
  Belmont and Wang: the 2-line there is $\mathbb{Z}/9$, and $\beta_1$ times its generator is $\pm\beta_4\beta_{6/3}$. Not claimed: that the two products in stem 129 vanish. The second step (Proposition 4.3, $j>3^{n-1}$, p. 17 on the
  page image) was found by one session and checked by another; no counterexample is known there. Indices by Miller–Ravenel–Wilson, Theorem 2.6.

## Log, 2026-12-26 (Claude, five entries for the Corrections page)

All read on the page images; they were found by the readers of the essays and read again for the entries.

- `Ravenel1984`, Theorem 8.15 (p. 393): (c) has "dimensions 1 and 2", (b) and (d) give 0 and 1 | erratum ravenel_1984_8_15_cokernel_dimensions
- `Ravenel2003`, Theorem 4.4.47 and the paragraph before it (p. 143): two indices differ, and the degrees fit the paragraph | erratum ravenel_2003_theorem_4_4_47_indices
- `MimuraToda1991`, Chapter VI, Theorem 7.15 and Remark 7.16′ (p. 362); `KachiNagoya1968` p. 109 in the text layer only | erratum mimura_toda_1991_pi_23_e8 (the argument from Theorem 7.15 is ours)
- `Isaksen2019StableStems`, Table 24 (arXiv v2, p. 120): the published version was not compared | erratum isaksen_2019_table_24_row_21_6
- `LinWangXu2024`, §1 (v2, p. 2) | erratum lin_wang_xu_2024_h_j_survival

## Log, 2026-12-26 (Claude: the period of the $a$-torsion over $C_2$; the names on the Ext pages)

- **`beyond_c2_a_torsion_period`, erratum `behrens_shah_thm_7_4_period`.** Both said that no source read states the period $2^{\gamma(s+1)}$. Two do, read on page images: Bredon 1967, Theorem (p. 270; journal scan, sha256 `71eaf816992378b8`):
  $\pi^*_{n,k}\approx\pi^*_{n,k-j}$ for $2^{\Phi(n+1)}\mid j$, best possible when $n+1\equiv0,1,2,4$ mod 8, announced without proof; Guillou–Isaksen (arXiv 2404.14627v1, sha256 `525de2eb1a2d6dbc`), Notation 3.8, Theorems 3.9 and 3.10,
  Proposition 3.11 and the proof (p. 11), which take the periodicity of the free part from Bredon. Our argument by James periodicity stays as a second one.
- **`/ext/classical/`, `/ext/motivic-c/`.** Two names were equated where one was only right up to other classes, for example "h₁²d₀ = h₀⁴h₁h₄" in stem 16, where the right-hand side is 0. The names are now multiplied out as elements
  (`label` in `web/lib/ext.mjs`). Test: 2,013 published names (Isaksen–Wang–Xu) are also reached as products, and none contradicts its class.

## Log, 2026-12-25 (Claude, three questions: Minami, Gant–Williams, Wendt)

- Minami, *Non-null framed bordant simple Lie groups* (2408.02682v1, SHA-256 13a8b45f559d08ce), page images of pp. 2 and 6: Theorem 2 (v) prints $\mathbb{Z}_{240}\oplus\mathbb{Z}_2$ for $\pi^s_{15}$, the end of its proof
  $\mathbb{Z}_{420}\oplus\mathbb{Z}_2$. A misprint for $480$ (`minami_2024_thm_2_stem_15`); the claim of the theorem is about the $\mathbb{Z}/2$. The other proofs were not read.
- Gant–Williams (2510.10033v3, SHA-256 aa3ae6fe17da8916), text layer of pp. 1–4 and 7–17: Theorem 1.1, (1), Remark 1.3, Notation 1.4, Proposition 3.1, Corollaries 3.2 to 3.4, Remarks 3.5 to 3.8, Propositions 4.1 and 4.3, the proofs of
  Theorems 1.5 and 1.6. Statement (1) is about the **stable** sphere over an algebraically closed field of characteristic $0$, with $S^{s,w}$ as in the atlas; $(s,w)=(9,5)$ lies in its range, $5\leq\frac92+1$. So
  $\pi_{9,5}(\mathbb{1}_{\mathbb{C}})\cong\pi^s_9=(\mathbb{Z}/2)^3$ integrally (`hornbostel_pi_9_5_c`, open until now). Rules `gant_williams_betti` and `gant_williams_unstable_betti`. Not entered: that the integral groups with $s\geq1$, $w\geq-1$
  are the same over every algebraically closed field of characteristic $0$ (a base rule carries completed values only, E095), and the results on Stiefel varieties (no atlas).
- One degree in that paper has to be left out, $(s,w)=(-1,-1)$, where the group is $k^\times$ (`gant_williams_2026_minus_one_stem`).
- Wendt, Witt cancellation (1810.04228v1, SHA-256 f20f595faf349e3b), page images of pp. 25–27: Proposition A.3 with its proof, Remarks A.4 and A.5; Proposition 4.1 (p. 15) in the text layer. The proposition is for $\operatorname{SO}(2n-1)$ only and leaves
  the first map of its sequence open. Remark A.4 says that this map is $0$ over an algebraically closed field after $n$ contractions; for $n=4$ that is false (`wendt_2018_remark_a_4_rank_7`).
- **Our own steps**: $\operatorname{Spin}$ for $\operatorname{SO}$ from degree 2 on, and the contractions (`mspin_first_unstable_contracted`).

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 20 to 22; SPEC §13.53)

All on page images of the journal versions.

- Mimura–Toda 1963 (SHA-256 7ee2a7261f8a7dcd), pp. 43–56: Lemmas 15.3, 15.4, 16.1 to 16.6, (16.1) to (16.12) and the groups of §XVI (i) with their generators.
- Mimura 1965 (aae013c16b9f0db3), pp. 301–324: Theorems A and B, §§7 and 8 completely. Six misprints, without effect on the results (`mimura_1965_misprints`).
- Mimura 1964 (42787143dd8ea97c), pp. 187–190: Lemma 6.2, the elements $\sigma^{*\prime\prime\prime}$, $\sigma^{*\prime\prime}$, $\sigma^{*\prime}$ and $\sigma^*_{16}$.
- Yang et al. 2026: B.2.1, B.3.1, B.3.2 and the relations of these stems in Table A.3.1, in the TeX source of v4; the same generators.
- **Our own step**: the suspensions of the first two generators of $\pi_{34}(S^{12})$. Mimura gives $\Delta(\zeta_{25})=2\sigma^{*\prime\prime\prime}+x\sigma_{12}\rho_{19}$ up to $\varepsilon_{12}\kappa_{20}$ and $\nu_{12}\bar\sigma_{15}$, with $x$ odd, of order $8$, and (8.7);
  so $E\sigma^{*\prime\prime\prime}$ is an odd multiple of $\rho_{13}\sigma_{28}$ and the generator of order $4$ goes to $\pm4\rho_{13}\sigma_{28}$, up to the two other generators.
- **Checked**: exactness of $E$, $H$, $\Delta$ on all spheres to stem 22, the orders against the atlas's tables, the stable groups against our Ext tables, $E(\alpha\beta)=E\alpha\,E\beta$ (`tests/test_unstable_elements.py`).
- A second look at the maps of the groups with an involution: the fixed points of $\operatorname{Sp}(n)$ are $\operatorname{U}(n)$, whose $\pi_1$ is $\mathbb{Z}$; the map to the atlas of $\operatorname{SU}(n)$ now has no target in degree 1. No value depended on it.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 23 and 24; SPEC §13.53)

- Mimura–Mori–Oda 1975 (SHA-256 8d945a4a8d079da5), pp. 1–42 on page images: Theorem 1.1, §§2 to 6 completely.
- Oda 1979 (5d9c4d6aaaf74b37), pp. 49–60, 107 and 108 on page images: Part I, (2.1) to (2.7), Propositions 3.1 to 3.5 with proofs; Part III, Propositions 2.1 and 2.2.
- **Known only up to other elements**, as the notes say: the suspensions of $E\bar\rho'$, $\sigma_8\eta^{*\prime}$, $\bar\varepsilon^*_{18}$, $\sigma_8\eta^{*\prime}\eta_{31}$, $\tilde\varepsilon_{16}$, $\mu^*_{17}$ and $\bar\sigma'_{19}$.
- **Our own steps**, from the source and Oda's relations: the suspensions of $\sigma_9\omega_{16}$, $\bar\nu^*_{17}$, $\sigma_9\varepsilon^*_{16}$, $\eta^*_{17}\varepsilon_{33}$ and $\eta^*_{17}\bar\nu_{33}$.
- **A later improvement:** Mimura, Mori and Oda (4.39) have $\psi_{22}=0$ only up to $8\bar\rho_{22}$, $4\nu_{22}\bar\kappa_{25}$ and $\phi_{22}$. Yang et al. (v4, the lemma and remark on lifts of $\sigma_9^2$, read in the TeX source) prove $\psi_{22}=0$ and $\Delta(\nu_{43})=\psi_{21}$: $\psi_{10}$ is the J-image of an element that is torsion and goes to zero in $\pi_{23}(SO)$. The table follows them.
- **Checked** as before to stem 24. In stem 23 the comparison with our Ext tables needs the hidden extension $4\nu\bar\kappa=\eta^3\bar\kappa\neq0$, which the classes do not show.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 25 to 28; SPEC §13.53)

- Oda 1979 (SHA-256 5d9c4d6aaaf74b37), Parts I and II, pp. 49–103 on page images, completely; compared with the lists of generators B.5.1 to B.5.4 of Yang et al. (2610.28447v4, TeX source).
- **One summand sharpened after the later source:** in $\pi_{32}(S^7)$ and $\pi_{32}(S^4)$ Oda writes two generators, among them $\phi'''$ and $E^2\phi''$, with the group $\mathbb{Z}/4\oplus\mathbb{Z}/8$ in one bracket, since $2\phi'''=\nu_7^2\bar\sigma_{13}$ only up to a multiple of $2E^2\phi''$. The table has the element $\phi'''-tE^2\phi''$ of order 4 of Yang et al.
- **Known only up to other elements**, as the notes of the elements say: in stem 25 the suspensions of $\nu_4\sigma'\rho_{14}$, $E\phi'$, $E\phi'''$ and $E^3\phi''$; in stem 26 those of $\eta_2\phi'$, $\nu_4\bar\rho'$, $\nu_5\bar\kappa_8\nu_{28}$, $R_1$, $E\tau'''-8\tau^{IV}$ and $EM_1^{(1)}$; in stem 27 that of $E\mu'_3$; in stem 28 those of $\nu_4(\phi'''-tE^2\phi'')$, $\nu_4E^2\phi''$, $EC_2^{(1)}$ and $E^2F_2$.
- Misprints of indices found on the way (they change no group): p. 66, Proposition 6.3 (11), $\eta_{35}^2\sigma_{38}$ for $\eta_{35}^2\sigma_{37}$; p. 70, (7.13), $\eta_7\bar\mu_8\sigma_{25}$ for $\eta_8\bar\mu_9\sigma_{26}$; p. 93, Proposition 4.5 (12), $\zeta_{39}$ for $\zeta_{37}$.
- **Checked** as before to stem 28.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 29 and 30; SPEC §13.53)

- Oda 1979 (SHA-256 5d9c4d6aaaf74b37), Part III, pp. 104–142 on page images, completely; compared with the lists of generators B.5.5 and B.5.6 of Yang et al. (2610.28447v4, TeX source): the same generators and orders. The element of $\pi_{35}(S^6)$ with $2\tilde\varepsilon'=\Delta(\tilde\varepsilon_{13})$ is written $\bar\varepsilon'$ there; the table writes it with the tilde of $\tilde\varepsilon_{13}$, to keep it apart from Toda's $\bar\varepsilon'$ in $\pi_{20}(S^3)$.
- **Known only up to other elements**, as the notes of the elements say: in stem 29 the suspensions of $\nu_5\bar\kappa_8\nu_{28}^2$, $\nu_5^3\bar\kappa_{14}$ and $\tilde\varepsilon'$; in stem 30 those of $\phi_9\sigma_{32}$, of the second generator of $\pi_{42}(S^{12})$ and of $\omega_{16}\kappa_{32}$.
- **Our conclusions**, not stated by Oda: $E(\sigma_8\sigma^{*\prime})$ is an odd multiple of $2\sigma_9\sigma^*_{16}$; $E(E\theta^V\pm2\theta^{IV})$ is an odd multiple of $4E\theta^{IV}$ (from (8.18)); $E(E^4\theta^{IV}+2x\theta''')$ is an odd multiple of $16E\theta'''$ (from (8.24)). The notes give the argument.
- **Checked** as before to stem 30; the comparison with the stable stems we compute ends with that file, at stem 29.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stem 31; SPEC §13.53)

- Oda 1979 (SHA-256 5d9c4d6aaaf74b37), Part III, pp. 104–107 and 142–150 on page images; compared with the list B.5.7 of Yang et al. (2610.28447v4, TeX source): the same generators and orders.
- **Two groups after the later source:** Oda leaves open one summand of $\pi_{40}(S^9)$ ((10.2), $\bar\nu_9\nu_{17}\bar\kappa_{20}$ is zero or not) and the extension in $\pi_{41}(S^{10})$ ((10.5), $2\kappa^*_{10}=x\delta_{10}\sigma_{34}$ with $x=0$ or $1$). Inoue and Mukai (1210.0995v1, Theorem 1.1) prove that the element is zero and that $x=1$.
- **Known only up to other elements**, as the notes of the elements say: the suspensions of $\sigma_8\tilde\varepsilon_{15}$, $\sigma_8EG_1$, $E\alpha'''_3$, $\sigma_9\delta_{16}$, $\sigma_9\bar\sigma'_{16}$, $\alpha^V_3$ and $E^3\kappa^{*\prime}$.
- **Checked** as before to stem 31. Oda's stems 32 and 33 follow in the next log.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 32 and 33; SPEC §13.53)

- Oda 1979 (SHA-256 5d9c4d6aaaf74b37), Part III, pp. 119–120, 122, 125 and 142–146 on page images: Propositions 9.10 (stem 32) and 9.20 (stem 33), $n\leq8$, with the Hopf invariants of Proposition 4.4 and the values of Δ in Propositions 4.8 and 4.9.
- Miyauchi and Mukai 2017 (SHA-256 46ebb68741842bbb): Theorem 1.1 (pp. 320–321) on page images; the values of $P$ (our Δ) in §5 and §6 (pp. 355–381) in the text layer. The proofs were not checked.
- **Known only up to other elements**, as the notes say: in stem 32 the suspensions of $\nu_4\delta''$, $\nu_4\sigma'\omega_{14}\nu_{30}^2$, $G_0^{(2)}$, $\sigma_8\eta^{*\prime}\mu_{31}$, $E^3\phi''\sigma_{33}$, $\eta^{*2}_{17}$, $\mu^{**}_{17}$, $\theta^{\prime*}$ and $\theta''_{33}$; in stem 33 those of $\eta_2\phi'\sigma_{28}$, $\nu_4\sigma'\bar\rho_{14}$, $\nu_4\sigma'\phi_{14}$ and $\nu_4\sigma'\psi_{14}$.
- **Our conclusion:** $E(\sigma_{11}\xi_{18}\sigma_{36})=0$, from the relation $\sigma_{12}\xi_{19}=2\xi_{12}\sigma_{30}$ (2.63) and the exponent 2 of $\pi_{44}(S^{12})$; the paper lists the image of $E$ without it.
- **Checked:** orders against the atlas's values in both stems, the exact sequence of $E$, $H$ and Δ for every sphere in stem 32 and for $n\leq8$ in stem 33, compositions, and the stable group.

## Log, 2026-12-25 (Claude, stable names in stems 22 to 28, and misprints in Mimura–Mori–Oda 1975)

- **Read on page images:** Bruner and Rognes 2021, Theorem 11.61 (8)–(36), pp. 461–462 (authors' version); Mimura, Mori and Oda 1975, pp. 2, 5, 24, 28, 39, 40; Miyauchi and Mukai 2017, (2.56)–(2.93), pp. 327–329.
- **Equal:** $\varepsilon\kappa=\eta^2\bar\kappa$, $\bar\mu\sigma=\eta\rho_{23}$ and $\varepsilon\bar\kappa=\kappa^2$ are stated by Bruner and Rognes. $\eta\bar\mu\sigma=\eta^2\rho_{23}$ and $\eta\mu_3=\eta\mu_{25}$ follow, the second as $\eta^3\rho_{23}=4\nu\rho_{23}=0$.
- **Up to other elements, our conclusion:** $\phi\equiv\sigma\omega$ modulo $4\nu\bar\kappa$ (2.88), and $\omega$ and $\eta^*$ differ stably at most by $\eta\rho$ (Toda, Proposition 12.20), on which $\sigma$ is zero; so $\phi\equiv\eta^*\sigma$.
  $\delta\equiv\eta\phi$ modulo $\bar\mu\sigma$ (2.66), as $E\varepsilon'$ is $2\nu\sigma=0$ stably; so $\delta\equiv\eta\eta^*\sigma$. For $\bar\rho$, $\mu_3$ and $\zeta_3$ the orders and the bases leave no more than what `up_to` says.
- **Misprints:** seven, in the erratum `mimura_mori_oda_1975_misprints`; no result is affected.

## Log, 2026-12-25 (Claude, the printed tables over ℝ; SPEC §13.58)

- Belmont–Isaksen, arXiv 2001.03606v1 (SHA-256 787fa9a27c2d57ec), on page images: Tables 4 and 5 (pp. 26–27), 7 and 8 (pp. 29–30), 12 to 17 (pp. 34–36). In the text layer: Propositions 6.1 and 6.2, Theorem 6.11, Propositions 7.8 and 7.10, Theorems 8.6 and 8.13,
  Proposition 9.1, Theorems 9.3, 9.8 and 10.1, with their proofs as far as they say what the tables are complete for. The proofs of the rows were not checked. The journal version was not seen.
- **Entered** as printed, 183 rows; two additions: the filtration in Table 15, which prints only $(s,w)$, and the row $k=0$ for the family of Table 17.
- **Checked** by a test: the degree of every class and target. One misprint: Table 7, $(18,5,6)$, $\tau^6h_0f_0$ for $\tau^4h_0f_0$.
- **"Some" or "all":** Theorem 9.8 says "some hidden η extensions"; §9 announces all through coweight 11, and the proof excludes the others. The page says so.

## Log, 2026-12-25 (Claude, Hauschild 1977; Harris 1961 and 1962; Furukawa 1978 in degree 27)

- Hauschild, Äquivariante Homotopie I, Arch. Math. 29 (SHA-256 6ca5fc7d2a304e10): pp. 161–162 on the page images. Satz (2.4) is now the first source of `c2_freudenthal_iso` and `c2_freudenthal_edge`. With $[a/b]$ read as rounding up, its two
  conditions for $U=\rho$ are the three inequalities of the rule; Satz (2.3) says "smallest integer greater than", which read strictly gives one degree less for even dimensions. Korollar (2.6) is false as printed for
  $i+j=2(r+t)-1$ (erratum `hauschild_1977_korollar_2_6`); the counterexample is ours.
- Harris, Ann. of Math. 74 (SHA-256 c2ddf5c9a7549b23): (1) to (4), pp. 407–408, on the page images; Ann. of Math. 76 (SHA-256 eb0e2e6dea632328): Theorems 1 and 2, pp. 295–296, on the page images, to p. 301 in the text layer. The proofs were not checked. Cited where
  the atlas uses the comparison of $\operatorname{SO}$ with $\operatorname{Sp}$ at odd primes, until now after Yang et al. only.
- **Checked:** `tests/test_harris_splittings.py` compares the odd parts of the integral groups of $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$, $\operatorname{SU}(3)$ and $\operatorname{SU}(4)$ wherever the atlas has all terms. One disagreement: $\pi_{27}(\operatorname{SU}(3))$.
- Furukawa 1978 (SHA-256 ceb69c420542885a), pp. 71–73 and 77 on the page images: the printed $\pi_{27}(\operatorname{SU}(3))=2+4+5+9$ lacks the $\mathbb{Z}/3$ of $\pi_{27}(S^3)$ that the splitting on p. 73 gives (erratum `furukawa_1978_degree_27`). The cell is now
  $\mathbb{Z}/180\oplus\mathbb{Z}/6$. The 3-primary parts of $\operatorname{Sp}(2)$ and $\operatorname{SU}(4)$ are as printed; that $\pi_{27}(\operatorname{Sp}(2))$ has no 3-torsion rests on Furukawa alone.

## Log, 2026-12-25 (Claude, faults in the records of the literature)

- **Read now.** Hopf 1931 (SHA-256 a77c1f48a0360f01), pp. 637–638 and 655 on page images: the linking number of two preimages, and the map with great circles as preimages. `hopf_invariant_linking_number` is `citation_checked` with it.
  Voevodsky, arXiv math/0301013v1 (ee84d52217938f15), Theorem 6.6 (p. 15), text layer. Wang and Xu 2017 (e13534583737c5b5), pp. 6–7, text layer: Bruner's differential corrected the stems 37 and 38.
  Kochman and Mahowald 1995 (88cb46ba921a5ba5), p. 300 on the page image and p. 312: $\pi^s_{61}=0$ at 2. Freudenthal 1938 (a0b6dfa4b87484c6), pp. 300–301, text layer, with footnotes 5 and 8.
- **Year.** The note on the degree had 1925 as its year, without a source. Hopf (1931, p. 638) cites Brouwer (1911) and his own paper of 1926; the note has 1926.
- **Not read, no copy at hand:** Bott and Samelson 1958, Lee and Szczarba 1976, Inoue, Miyauchi and Mukai 2015, Bruner 1984.
- Five records are cited by nothing and say so: Abe 1940, Liulevicius 1962, May 1964, Barratt, Jones and Mahowald 1983, Schmidt and Strunk 2018.

## Log, 2026-12-25 (Claude, generators at the prime 3 in stems 1 to 19)

- **Read:** Toda 1962 (his Chapter XIII), pp. 174, 175, 180 and 182–185 on page images, pp. 172–179 and 181 in the text layer: (13.1), Propositions 13.3 and 13.6, Lemma 13.8, Theorems 13.4, 13.9, 13.10 with their proofs.
- **Toda's:** the groups, and the generators $\alpha_i$, $\alpha_3'$, $\beta_1$, $\alpha_1(3)\alpha_2(6)$, $\alpha_1\beta_1$, $\alpha_2(3)\beta_1(10)$.
- **Our conclusion, four names on $S^3$:** $\alpha_1(3)\alpha_1(6)$, $\alpha_1(3)\alpha_3'(6)$, $\alpha_1(3)\alpha_1(6)\beta_1(9)$ and $\alpha_1(3)\alpha_4(6)$ generate the stems 6, 14, 16 and 18: there $G(\beta)=\alpha_1(3)\circ E\beta$ is onto in the sequence of Proposition 13.3, with the values of Δ on pp. 183–184.
- **Double suspensions that are 0:** those of stems 6, 14, 16, 17 ((13.14)) and 18 out of $S^3$. In stem 14 also our conclusion: $\pi_{16}(S^3)\to\pi_{18}(S^5)$ is an isomorphism, so $\pi_{19}(S^5)$ maps onto the relative group of order 3 next to it, and the image of $\pi_{17}(S^3)$ is 0.
- **Not named by Toda**, left out: $\pi_{19}(S^5)$, $\pi_{21}(S^7)$, $\pi_{23}(S^5)$, $\pi_{25}(S^7)$, $\pi_{27}(S^9)$, each of order 3.

## Log, 2026-12-25 (Claude, metastable groups of $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$; SPEC §13.34)

- **Read:** Mimura, Homotopy theory of Lie groups, Handbook of Algebraic Topology (1995), Chapter 19, §3.2: the table on p. 970 and the formulas on p. 971, on the rendered pages; pp. 968, 969, 972, 973 in the text layer. The chapter gives no proofs
  and refers to Matsunaga (1961 to 1963), Mimura (1966) and Toda (1959), which we have not read.
- **Entered:** 19 rules, $\pi_{2n+4}$ to $\pi_{2n+6}$ of $\operatorname{SU}(n)$ and $\pi_{4n+3}$ to $\pi_{4n+8}$ of $\operatorname{Sp}(n)$. For $\pi_{2n+5}$ and $\pi_{2n+6}$ of $\operatorname{SU}(n)$ the source gives the group of $\operatorname{U}(n+1)$; we inserted its formula for that.
- **Checked:** the table on p. 970 against the atlas for $\operatorname{SU}(n)$, $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$ in the degrees 6 to 15: every cell the atlas determines agrees. The formulas for $\operatorname{SU}(n)$ against 19 cells of the tables from
  Mimura–Toda (1964) and Ôguchi (1964): no difference. For $\operatorname{Sp}(n)$ the odd part is a summand of that of $\operatorname{SU}(2n)$ in the 34 cells where both are known. Ôguchi's relations (pp. 91–93, Tables II and III)
  agree with the orders at 2 of $\pi_{14}(\operatorname{Sp}(3))$, $\pi_{18}(\operatorname{Sp}(4))$, $\pi_{22}(\operatorname{Sp}(5))$.
- **Not covered:** Ôguchi's generators for $\operatorname{Sp}(n)$ are not entered. He takes the groups from Mimura–Toda, Homotopy groups of symplectic groups (1964), of which we have no copy.

## Log, 2026-12-25 (Claude, Ext over ℝ computed; Iriye's second table)

- **Ext over ℝ** (`scripts/ext_motivic_r.py`, SPEC §13.58). A minimal resolution over the ℝ-motivic Steenrod algebra, stem + filtration at most 45, coweight at most 13. The Adem relations were written from memory and are tested on the cohomology of three copies of
  $B\mu_2$, where they hold for $a+b\leq12$. Modulo ρ the resolution has the 488 generators of our table over ℂ, degree by degree. A separate program in C++ (not kept) gave the same table.
- **Belmont–Isaksen against it:** the 62 differentials of Tables 4 and 5 occur, each in its degree and with its length. Of the 75 hidden extensions of Tables 7 and 8, 74 come out with exactly the printed power of ρ for every lift of the source; for $\tau^2f_0$ in Table 8
  it depends on the lift, because there is a second class in its degree. Compared are degrees, not names. Not tested: that there are no others.
- **Iriye 1982, Table 2** (p. 743, on the rendered page): the groups $\lambda^S_{p,q}$. By Araki–Iriye, Proposition 4.8, $\pi^S_{p,q}\cong\lambda^S_{p,q}\oplus\pi^s_q$ for $p<q$ or $q<-1$. All 86 cells of our tables for $\pi^{C_2}_{s,w}$ in that range with $0\leq s\leq13$ agree
  (`tests/test_iriye_lambda.py`). For $-1\leq q\leq p$ only the orders were compared, where both groups are finite (51 cells): they are compatible with the exact sequence.

## Log, 2026-12-25 (Claude, worked examples for the last 13 techniques)

- **Read again at the places cited in the examples:** Morel (ms pp. 9, 13, 17, 195), Asok–Fasel 1204.0770v5 (pp. 6, 7, 10) and 1209.5631v4 (pp. 22–24), Asok–Bachmann–Hopkins v3 (pp. 3, 67, 70), Asok–Wickelgren–Williams v2 (Theorem 2 and p. 40),
  Röndigs–Spitzweck–Østvær v2 (p. 2), Mahowald 1981 (pp. 365–366, on the rendered pages), Miller–Ravenel–Wilson (pp. 477–478), Arone–Mahowald (p. 747 and Theorem 4.1 again on p. 778), Quillen (p. 68), Hatcher (p. 385; vector bundles, p. 64). May (ms p. 95, on
  the rendered page). Tom Dieck, cited for the groups of the equivariant example, is as recorded in the summary; those pages were not opened again.
- **Our own steps** are named in the note of each example: mostly the comparison with the classical groups, and the dimension functions for $C_2$.
- The locators of the maps: every map of the atlas has a citation read at its place; the task was done and is gone from `TODO.md`.

## Log, 2026-12-25 (Claude, second reading of two arguments of the atlas)

- **Baer's ranges.** The earlier count (14 ranges, `TODO.md`) had left no list. Counted again from Tables 2 to 5 (pp. 14–17, text layer) and the groups of the atlas, over all sequences of James for $n\le50$ and the splittings over $S^2$, $S^4$, $S^8$:
  twelve ranges in the stems 33 to 50 get narrower. Which two more the earlier count had is not known. No contradiction came up in any sequence. The twelve steps were checked by hand and are repeated by `tests/test_baer_counting.py`.
- **The fixed point map for $8\leq w\leq30$** (`fixed_points_split_2w`): the generators of $\pi_w$ compared with Isaksen–Wang–Xu, Table 1 (v3, pp. 5–6), and the condition checked for each. $\eta_4^2=0$: $h_1^2h_4^2=0$ in our Ext table; in filtration 5 and above
  $\pi_{32}$ has $q$, seen in tmf, where $\eta_4$ goes to $0$, and the image of J, seen by the $e$-invariant, which vanishes on the product. $\rho^2=0$ and $\bar\rho^2=0$ by filtration (stems 30 and 46). $\sigma^4=0$ through tmf. No gap found.
  The cell relation $i\nu^2=0$ for $w\equiv3$ mod 8 was taken from the earlier check.
- Crabb 1980, pp. 30–33 on the page images: Proposition (4.6) is on p. 30, not p. 28; corrected.
- First sources: Hopf 1931 (read before) added to `classical_degree` and to Toda's table for $\pi_3(S^2)$; Wang–Xu marked as the original for $\pi_{61}^s=0$, with Kochman–Mahowald's earlier statement at 2 still cited beside it.

## Log, 2026-12-25 (Claude: Wendt on the orthogonal groups)

- **Wendt**, *Motivic obstructions to Witt cancellation* (arXiv 1810.04228v1), Appendix A: Proposition A.3 with its proof and Remarks A.2, A.4 (pp. 24–26) on the page
  images of pp. 25–26, Remark A.5 (p. 27) and Proposition 4.1 (pp. 15–16) in the text layer. Families `mspin_first_unstable` and six more: the first sheaf outside the stable
  range of $\operatorname{Spin}_{2m-1}$, $m\geq5$, with its contractions. Tested before entering: for $m=3$ the sequence agrees with $\pi_1(\operatorname{Spin}_5)=\KMW_2$ (the
  kernel of $\KMW_2\to\KM_2$ is $\mathbf{I}^3$), for $m=4$ with $\pi_2(\operatorname{Spin}_7)=\mathbf{K}^{\mathrm{ind}}_3$ only if the first map is onto. Remark A.4 says it is zero for all
  even $m$ over algebraically closed fields: entered as the correction `wendt_2018_remark_a_4_rank_7`.
- **Integral groups from primary parts** (no new reading): `so_degrees_26_to_29_integral`, `sp2_degree_28_integral`, `su4_degree_28_integral`,
  `g2_degrees_26_28_integral`. At odd primes the groups of $\operatorname{Sp}(m)$, $2\leq m\leq6$, in degrees 26 to 28 follow from the sphere groups, the known groups in
  degrees 24 and 25 and $\pi_{26}(\operatorname{Sp}(6))=\mathbb{Z}/13!$; worked out by hand and, independently, by a search over all orders that fit the exact sequences at
  $p=3,\dots,13$: one solution each, the same. The $3$-component of $\pi_{26}(G_2)$ from the same sequences has the order Kachi and Mimura print. Not forced, and left open: the
  $3$-component in degree 29 below $\operatorname{SO}(15)$, and whether that of $\pi_{28}(\operatorname{SU}(3))$ (order 9) is cyclic.

## Log, 2026-12-25 (Claude: the real forms of the groups; SPEC §13.59)

- **Yokota**, *Exceptional Lie groups* (arXiv 0902.0431v1): Theorems 1.13.1 (p. 23), 2.14.1 (p. 67), 3.15.1 (p. 105, on the page image), 4.15.1 (p. 156) and 5.13.1 (p. 199), the polar decompositions of the 12 non-compact exceptional groups, with the
  definitions before them; the others in the text layer. The proofs were not checked. His $Ss(16)$ is written $\operatorname{Spin}(16)/\mathbb{Z}_2$.
- **Adams–Taïbi** (arXiv 1611.05956v2): Theorem 3.12, Corollary 3.15 and the text after Definition 4.1 (pp. 8–11), §10.1 (p. 30), and the table of the exceptional groups (p. 31, on the page image): the same 17 forms with the same types of $K$, and the real ranks.
- **Mimura–Toda 1991**, on the page images: Theorem 4.11 and Corollary 4.12 of Ch. I (pp. 34–35; p. 34 in the text layer), the list in Ch. III §6 (p. 147), Remarks 7.18 and 7.19 of Ch. V (p. 304). Three misprints, in two corrections: `mimura_toda_1991_diii` and
  `mimura_toda_1991_exceptional_subgroups`.
- **Compared.** The dimensions in all 12 rows (E105). The groups of the five split forms with weight 0 of `c2_exceptional`: 74 cells, all equal; that atlas took the same $K$ from other sources.
- **Our own steps.** $\pi_1$ from the finite quotient; the kernel of $\operatorname{GL}_m(\mathbb{H})\to\mathbb{R}_{>0}$ as $\operatorname{SL}_m(\mathbb{H})$; which involution belongs to which classical name.

## Log, 2026-12-25 (Claude, remarks from the proof paper)

- `c2_stable_pi_15_12`, `_16_12`, `_17_12`: Mahowald 1967, p. 12 on the page image: "not all the group extensions have been settled. This applies particularly to table 4.1." The three statements say so now. $E_2$ of the Adams spectral sequence of $P_{-12}$ computed by a small
  separate resolution (it gives the known groups of $\mathbb{RP}^\infty$ to degree 9): 13, 7 and 10 classes in the stems 3, 4 and 5, against the orders $2^{11}$, $2^6$ and $2^8$. The multiplications by $h_0$ fit the groups; hidden extensions are not excluded.
- `e6_integral_from_primary_parts`: the first $p$-torsion of the product of spheres is on $S^3$, in degree $2p\geq34$, not $2p+2\geq36$; the conclusion holds. `integral_unstable_stems_23_24`, `_25_31`: Toda 1962, Chapter XIII, named as the source of the odd parts of the lower stems.
- `unstable_elements_3_primary_stems_20_to_32`: Toda 2003, printed pp. 38–40, 42–54, 60, 61 on page images. The diagrams of Theorems 5.1 and 5.2 give each class with its origin and its end. All orders on odd spheres agree with the atlas (stems 20 to 42, also those from 33 on, which are not entered).
  The five classes of stems 14 and 18 without a name in Toda 1962 are $\alpha^*_4$ and $\alpha^*_5$. Erratum `toda_2003_theorem_4_3_range`: the range $m\leq r-s$ contradicts his table 5.6.
- `unstable_elements_5_primary_stems_1_to_42` and the tables for 7 to 19: Toda 1965, Theorem 7.1 with (7.1), (7.2) and the proofs, pp. 132–133 on page images. Even spheres by the splitting (13.1) of Toda 1962.
- `iriye_c2_stems_high_degree`, `iriye_c2_stems_12_13_high_degree`: Iriye 1982, Table 2 (p. 743), on the page image, with Araki–Iriye's Proposition 4.8 (read 2026-12-05). The transcription gives the 2-primary parts of all 51 values of the atlas with $0\leq s\leq13$ and $1\leq s-w\leq7$ to which the
  proposition applies.
- `r_stems_by_realization`, `r_stems_12_13_by_realization`: Belmont–Guillou–Isaksen, Theorem 1.1(1) (read 2026-12-04), applied to the $C_2$-equivariant values. That the 2-complete $C_2$-equivariant sphere is $\eta$-complete is argued in the sketch and is ours. The order of Ext over ℝ from our own
  resolution is the order of the group at all cells of coweight 4, 5 and 8 to 12; in 6 and 7 it is larger from stem 9 and 10 on, where Belmont–Isaksen's Table 12 has differentials.
- `sp2_degree_29_integral`, `su4_degree_29_integral`, `su3_degrees_28_to_36_integral`: Toda 2003, Theorem 2.4 (p. 10, on the page image): the sequence with $G(\xi)=\alpha_1(3)\circ E(\xi)$. The rest is no new reading: Oda's 2-primary components, Harris's splittings and the sphere groups. Putting
  them together is ours. The same sum gives the atlas's integral groups of $\operatorname{SU}(3)$ in degrees 24 to 27. The $3$-part of $\pi_{28}(\operatorname{SU}(3))$ is $\mathbb{Z}/9\oplus\mathbb{Z}/3$, so the order 9 in the log above was wrong. Still open: the $3$-component in degree 29 for $\operatorname{SO}(7)$ to $\operatorname{SO}(12)$.
- `mspin_first_unstable_even` and `_contracted`: no source; the argument is ours and stands in the sketch. It agrees with $\operatorname{Spin}_6=\operatorname{SL}_4$ and $\operatorname{Spin}_8\cong\operatorname{Spin}_7\times Q_7$.
- `data/ext/stem-bounds-2.json`, column `bound_with_tmf`: computed again from the published files; no contradiction with the published differentials to stem 90 with the $d_3$ known to stem 0, 60 and 90, none with Lin–Wang–Xu in the stems 91 to 127 (`research/stem-bounds.md` §3a).
- `pi1_s1_gm_far_contractions_odd`: Du 2026 (arXiv 2612.28733v1), Theorems 4.1 (p. 9) and 5.14 (p. 23) and the proof of Theorem 4.14 (p. 14), which has the same $\W/2$, on the page images; Corollary 4.8 (p. 12) in the text layer. Not entered: the finite quotients of his §6, which are no values of the
  atlas. Proofs not checked.
- `Lin2026Kervaire` (arXiv 2612.33289v1): Theorem 1.1 and the paragraph before it, p. 2 on the page image. The Uniform Doomsday Conjecture is Conjecture 1.22 of Burklund–Xu (text layer). Proofs not checked.
- `stable_elements_30_to_60`: `Adams-classical-Einfty.csv` of Zenodo 6987157 (with its README, p. 3, for the columns), read by a program; its columns give the 2-primary groups of the atlas in every stem 1 to 81 with a stored value but 40, 41 (two $h_1$-multiples in the $h_0$-column) and 45. For 45: Isaksen–Wang–Xu 2023, p. 15 on the page image, "$4\theta_{4.5}$ is detected by
  $h_0h_5d_0$". The element $2\theta_{4.5}-\{h_5d_0\}$ of order 2 is our conclusion from the group. At 3: Toda 2003, (5.1.1), p. 42 on the page image.

## Log, 2026-12-25 (Claude: a misprint in Röndigs–Spitzweck–Østvær, Corollary 3.53)

- **Read on page images** by the session that wrote the note on quadratic forms, and again in the text layer before the entry: Röndigs–Spitzweck–Østvær (arXiv 1604.00365v2), Corollary 3.53 (p. 37), $\mathbb{Q}^s$ at $(-1,\text{odd})$ over a
  totally imaginary number field; Ananyevskiy–Levine–Panin (arXiv 1504.04860v1), Remark 5 (p. 10), $\dim H^1(K,\mathbb{Q}(n))=r_2$ for $n$ even and $r_1+r_2$ for $n$ odd; Ormsby–Østvær (arXiv 1310.2970v2), §8.5 (p. 26), $H^1(k;\mathbb{Q}(2))=\mathbb{Q}^{r_2}$.
- **Entered** as `rondigs_spitzweck_ostvaer_2019_corollary_3_53_weights`, on Konrad's word. No value of the atlas rests on the corollary.
- **Not done.** The published version (Annals 189) was not compared, Borel's paper was not read, the authors were not asked. Why the text says "odd" is our guess.

## Log, 2026-12-25 (Claude, the essay `/notes/why-quadratic-forms/`)

Read in the text layer of the copies named; journal versions were not compared unless said.

- Morel 2012, manuscript: Definition 2.1 to Remark 2.12 (pp. 61–66), Lemmas 2.40 to 2.43 with their proofs (pp. 89–91), Theorem 5.40 to Corollary 5.43 (pp. 195–196), Theorem 6.36 and Remark 6.37 (pp. 226–227).
- Morel 2004 (Comment. Math. Helv. 79, published version): introduction (pp. 689–690), Theorem 5.3 with its proof and Remark 5.5 (p. 702).
- Cazanave 2012 (published version): §§3.2 to 3.5 (pp. 516–523); Theorem 3.6 (p. 517; 3.7 in arXiv v2) is cited in the essay. The Bézout form of $ax-b/x$ is $\langle a\rangle+\langle b\rangle$ (our computation from Definition 3.4).
- Kass–Wickelgren (1608.05669v3), Main Theorem and the text after it (pp. 1–2). Hoyois 2014 (1309.6147v3), pp. 1–5.
- Elmanto–Hoyois–Khan–Sosnilo–Yakerson (1711.05248v6), §1.2 and Theorem 3.5.18 (p. 42). Hoyois–Jelisiejew–Nardin–Yakerson (2103.15474v4), §1, §2 to Example 2.4, Theorem 10.1 (p. 28).
- Elman–Karpenko–Merkurjev, manuscript: Lemma 4.4 to Theorem 4.8 (p. 23). Voevodsky 2011 (published version): Theorem 6.16 (p. 436).
- Ananyevskiy–Levine–Panin (1504.04860v1): Remark 4 and Theorem 5 (p. 9). Ormsby 2026 (2610.29065v1): §1 (pp. 1–4). Bachmann–Burklund–Xu (2503.12060v1): §1.1 to §1.3 with Remark 1.2 (pp. 1–3), Theorem 7.13 and Example 7.15 (p. 44), Theorem 8.3 (p. 50).
- Read for the revised last section: Voevodsky 2011, Theorem 6.17 (p. 437; the comparison with $L$-cohomology, which for coefficients prime to the characteristic is étale cohomology of $\mu^{\otimes q}$ by Mazza–Voevodsky–Weibel, Theorem 10.2); Mazza–Voevodsky–Weibel, lecture notes, Theorem 3.6 (p. 22: $H^{p,q}(k)=0$ for $p>q$), Theorem 5.1 and Example 19.7; Elman–Karpenko–Merkurjev, Fact 16.2 (p. 68, quoted there, not proved).
- Ormsby–Østvær (1310.2970v2), Theorem 6.2 (p. 22) and §8.5 (p. 26): $\pi_{1-2\alpha}\otimes\mathbb{Q}=H^1(k;\mathbb{Q}(2))=\mathbb{Q}^{r_2}$ for a nonreal number field, zero for a finite field. Röndigs–Spitzweck–Østvær (1604.00365v2), Corollary 3.53 (p. 37), page image. Borel's and Quillen's computations were not read at their own source. For imaginary number fields the corollary prints rank $r_2$ at $(-1,\text{odd})$ only; by Ormsby–Østvær, and by Ananyevskiy–Levine–Panin, Remark 5, it is also $r_2$ at $(-1,-2)$, and no restriction to negative weight is printed. The final essay does not cite the corollary. The correction is entered on the trunk as `rondigs_spitzweck_ostvaer_2019_corollary_3_53_weights`.
- Read for the version with the list of sources (the same copies): Morel 2012, manuscript, Introduction, Corollaries 24 and 25 (pp. 15–16); Kass–Wickelgren, Propositions 14 and 15 (pp. 11–12) and Lemma 33 (p. 23); Cazanave, Theorem 3.22 (p. 522); Elmanto–Hoyois–Khan–Sosnilo–Yakerson, the remark after Theorem 3.5.18 (p. 42: an analogue of the Barratt–Priddy–Quillen theorem); Hoyois–Jelisiejew–Nardin–Yakerson, Theorem 10.1 as a whole (p. 28, $S$ regular over a field). The Milnor conjecture is cited as Elman–Karpenko–Merkurjev quote it; the papers of Voevodsky and of Orlov, Vishik and Voevodsky were not read for it.
- **Our own steps.** The Bézout matrix of $ax-b/x$. The two counts of $f(x)=ax-b/x$ (values $a-b$ and $\infty$), and of $x+1/x$ over $\mathbb{R}$. That trace forms generate $\mathrm{GW}(k)$ outside characteristic 2: $\langle2\rangle+\langle2a\rangle$ for $k(\sqrt a)$, with $a=2$ for $\langle2\rangle$ and $\langle1\rangle$ for $k$ itself. That every power of $\eta$ is nonzero over $\mathbb{C}$, from $K^{MW}_{-n}=W$. The closing formulas are an
  opinion and marked as slogans. The essay no longer names Segal's theorem.

## Log, 2026-12-25 (Claude, a list of references from Konrad)

- `Behrens2012EHP` (arXiv 1009.1125v2; the printed Memoir not seen): Table 6.5.4 (pp. 63–65) and the second page of Table 6.5.1 (p. 60) on page images, the introduction (pp. ix–xii) and §6.4 in the text layer. Transcribed into `tests/test_ehp_table.py`: the order of the 2-primary part of
  $\pi_{n+k}(S^n)$ for $k\leq19$, $2\leq n\leq k+2$ agrees with the atlas in 197 of the 199 cells with a finite group. In the other two Table 6.5.4 lacks a differential that Table 6.5.1 has (erratum `behrens_2012_table_6_5_4`); with it all agree. The cells $n=k+1$ with $k$ odd, whose group
  is infinite, are not compared. Behrens does not solve the extensions, so this confirms orders, not groups.
- `BurklundHahnSenger2023` (arXiv 1910.14116v3): Theorem 1.1, Remark 1.2, Theorem 1.4 (p. 2), Theorem 1.7 (pp. 3–4), Definition 3.7 and Theorem 3.8 (p. 13) on page images; Remark 3.9 (p. 14) in the text layer. Proofs not checked.

## Log, 2026-12-25 (Claude, second reading of two arguments of our own)

Each argument went to a separate reader (Claude) with the statement, the data and the sources and the task to find a gap or a counterexample. No value and no bound was found wrong; the points below are corrected.

- **131 cells over ℝ** (`r_stems_by_realization`, `r_stems_12_13_by_realization`). Belmont–Guillou–Isaksen (arXiv 2001.02251v1) read in full: Theorem 1.1 (p. 2) is an isomorphism for $2w-s<5$, $(s,w)\neq(0,2)$, without another limit, between the targets of the Adams spectral sequences. All 131 cells lie in the
  range, checked by a program; five on its edge. 123 cells recomputed from a new transcription of Iriye's Tables 1 and 2, the other 8 compared with the atlas's values after Guillou–Isaksen. Independent tests: our own resolution of stunted projective spaces (92 of 108 cells equal in order, 16 larger on $E_2$, as they may be),
  the exact sequence of ρ, the differentials of Belmont–Isaksen by count.
- *Corrected there:* the completion over $C_2$ rested on an argument of ours; it is published (Heller–Ormsby, arXiv 1401.4728v3, Proposition 2.8 and Lemma 2.9, p. 9, checked again in the text layer). For 21 cells ($13\leq s-w\leq18$) the text pointed to a $C_2$ entry that does not exist; their source is Iriye's Table 2 with
  Araki–Iriye's Proposition 4.8, now said. The comparison with Ext over ℝ holds for Adams filtration at most 12.
- *Not covered:* the printed version of Belmont–Guillou–Isaksen; Hu–Kriz, Hu–Kriz–Ormsby and Araki–Iriye in the original; Iriye's proofs (the stems 12 and 13 stay announced); the group extensions in the stems 14 to 18; the order at $(18,11)$ rests on Guillou–Isaksen alone.
- **68 bounds for the stems 91 to 158** (`data/ext/stem-bounds-2.json`, `research/stem-bounds.md` §5, at the end): the outcome, what they depend on and what was not covered stand there. *Corrected:* a gap in the general statement of §3a that no class to stem 160 falls into; three sentences on the published
  differentials from stem 111 and 128 on.

## Log, 2026-12-25 (Claude: Thomeier's near-stable groups to stem 89, Toda's 3-primary stems 58 to 79)

- **Thomeier 1966** (sha256 `bc9c5e91ef2ca31c`), Satz 1.1 to 1.8 (pp. 227–228), page images; the proofs were not checked. Entered: `thomeier_near_stable_stems_34_89` (257 groups), `thomeier_near_stable_orders_38_87` (66 orders).
  The stable groups are those of the atlas; 85 and 86 are not known. Checked by a script: the theorems reproduce 141 groups and orders of the atlas in the stems 8 to 33; the 2-primary orders agree with Baer
  (arXiv 2609.23984v1, sha256 `4f33557e6492355c`, Tables 3 to 5, text layer) in all 105 places to stem 50 where both have a value, 83 of them for $n\geq36$.
- **Toda 2003** (sha256 `43f6d32f0313`), page images: Theorem 4.3 (p. 39), (4.3.4) and the diagram after Proposition 4.6 (p. 40), Theorems 6.1 to 6.4 (pp. 63–64, 67–71), Proposition 6.3 and (6.4.1) (p. 72), table 6.5 (pp. 73–74), rows
  $k\equiv2,3$ mod 4, each cell against the theorems. Entered: `toda_2003_3_primary_stems_58_79` (154 groups), `toda_2003_3_primary_orders_58_78` (61 orders), and the misprints `toda_2003_alpha_subgroup_index` and
  `toda_2003_theorem_6_3_cell_27_74`. In (6.4.1) the first index is printed 69 and has to be 79.
- **Our own steps.** The order of the subgroup $A$ (tested on the 246 cells of the 3-primary tables in the stems 20 to 55 with $k\equiv2,3$ mod 4); that $A$ is a direct summand for $k=4r-1$ and $m>\nu$, by the image of J; on $S^3$ by Selick's exponent.
- **Not entered.** $k=76,77$; the cell $(5,79)$, a dot in the table that Theorem 6.4 does not have.

## Log, 2026-12-25 (Claude, the large Ext table to stem + filtration 267 and the bounds to stem 176)

- **The table** (`data/ext/motivic-c-large.csv.gz`, `large-2.json`; program `cmot`, version `bc1744f507`). At τ = 1 the number of classes agrees with Zenodo 8021736 in all 35,456 bidegrees of its range, the stems 1 to 256 (with stem + filtration at most 267), and with the ranks of Lin, Wang and Xu
  (Zenodo 7865526) in every bidegree to stem + filtration 261, where their table ends: 23,822 classes.
- *Not compared:* the classes killed by a power of τ and the weights beyond stem + filtration 132, for which we know no published table. There only inner checks speak: the program checks d² = 0 and exactness as it runs; the maps between the sphere and the cofibre of τ are exact in all 88,540 places,
  and the products by the $h_i$ commute with each other and with these maps wherever both sides are in range (about 4 million cases).
- The first 188,721 classes, to stem + filtration 251, are those of an earlier table, with the same weights, torsion and products. Against the published table to 240 only products that were open there are new; no entry changed.
- **The bounds** (`stem-bounds-2.json`). Blind, with the published $d_3$ only to stem 0, 30, 40, 60, 75 and 80: no $d_3$ to stem 90 is wrong, no bidegree has more differentials than published, and no bound lies below the published $E_\infty$. Against the differentials of Lin, Wang and Xu
  (Zenodo 14272279), from stem 91 to stem + filtration 261: no contradiction; the one bidegree where a $d_3$ differs, (173,22), is explained in `research/stem-bounds.md` §4. No bound lies below the upper ends of `stem-ranges-lwx-2.json`.
- *Not covered:* the second reading of the same day was of the 68 bounds to stem 158 from the table to 240. Nobody has read the new ones a second time; the argument is the same.

## Log, 2026-12-25 (Claude, eighteen essays)

Each essay was written by one reader of the sources (Claude) and read against them by a second. The places below are the cited ones; both opened them unless the text says "quoted in", mostly in the text layer. Proofs were
not checked and journal versions not compared unless said. No value of the atlas was changed.

- **`/notes/what-a-weight-is/`.** `DuggerIsaksen2013` (Remark 4.14); `RondigsSpitzweckOstvaer2019` (Theorem 5.5 and Remark 5.8); `ArakiIriye1982` (Theorem 10.11, Proposition 10.1, p. 1); `RondigsSpitzweckOstvaer2024` (p. 4, p. 5); `AsokFasel2015JAMS` (§2.1); `Levine2014` (p. 2); `OrmsbyRondigsOstvaer2017` (§1); `Bachmann2018` (p. 2); `DegliseFaselKhanJin2021` (p. 5); `Landweber1969` (pp. 125–126); `GuillouIsaksen2024` (§2). **Our own steps.** The translations between the eight indexings, checked by a script (ν = 2η + η_top in each); that the Tate twist explains $\mu_{24}$ in weight 1 is our interpretation, without a source.
- **`/notes/what-tau-is/`.** `BurklundHahnSenger2026` (§2.1, pp. 17–18, Proposition 2.2, §1, p. 3); `GheorgheWangXu2021` (§1.2, Theorem 1.18, §1.3, p. 16, Theorem 1.17, Example 1.21, §1.1 and §1.3); `WilsonOstvaer2017` ((5.1) and (5.2)); `GheorgheIsaksen2016` (proof of Theorem 4.5, §1 and Theorem 4.5, Example 4.6, Proposition 3.1, Proposition 2.1 and Corollary 2.2, Proposition 2.4); `IsaksenOstvaer2020` (§4.2); `Ravenel2003` (§4.4, after Figure 4.4.46, §4.4, p. 144); `IsaksenWangXu2023` (Chapter 1, pp. 2–5, §1.1.2, pp. 3–4). **Our own steps.** The column of the cofibre of τ from the long exact sequence; $4\nu=\tau\eta^3$ in homotopy from the relation in Ext; that κ has order 2. **Not read.** Wilson–Østvær's odd-primary input is not read at its source.
- **`/notes/reading-an-ext-chart/`.** `Ravenel2003` (Lemma 3.1.3, p. 144, Corollary 4.4.50); `Hatcher2002` (Proposition 4.56); `Isaksen2019StableStems` (Tables 8 and 20, §4.1.1, Table 29, Definition 4.1.2, Propositions 4.1.14, 4.1.19 and 4.1.24, Proposition 4.1.14 and Table 27). **Our own steps.** $d_2(h_4)$ from $2\sigma^2=0$; that no further differential remains, by comparison with the orders in the atlas.
- **`/notes/maps-between-the-atlases/`.** `Morel2012` (Corollary 25 and Lemma 2.10 of the manuscript); `AsokFaselWilliams2020` (Proposition 3.1.3); `HellerOrmsby2014Galois` (Proposition 4.13, Proposition 4.8 and the proof of Lemma 4.14); `HellerOrmsby2018` (Theorem 1.2); `ArakiIriye1982` (p. 24 and Theorem 8.8, p. 24, (1.5), (8.2) and Theorem 8.7, Theorem 11.3, Theorems 8.7 and 9.6); `GantWilliams2026` (§1 and Corollary 3.3); `AsokFaselHopkins2025` (Lemma 2.2.10, Remark 2.1.8 and Lemma 2.2.10, Proposition 2.2.4); `Bredon1968` (Theorems B and C). **Our own steps.** The splitting of $\mathbb{Z}/3$ in $\pi_{9,6}$ of $S^{3,2}$ over $\mathbb{C}$ and two proofs from cells of Araki–Iriye next to them (Bredon announced the results). A third reader checked these three.
- **`/notes/the-base-field/`.** `RondigsSpitzweckOstvaer2019` (Theorem 5.5, Corollary 5.6 and Remark 5.8, Corollary 3.53); `Rondigs2019Moore` (Theorem 2.5, (2.3) and the proof of Proposition 4.1, Theorem 2.5); `Milnor1970KQuadratic` (Example 1.6, Example 1.5, Example 1.7); `OrmsbyOstvaer2014` (Example 1.2 and §8.10); `Milnor1971KTheory` (Theorem 11.6 and its proof); `OrmsbyOstvaer2013` (Definition 4.5 and Theorem 5.1); `Levine2014` (Corollary 2, Introduction, footnote 1); `WilsonOstvaer2017` (Theorem 1.1, Theorem 1.3); `AnanyevskiyElmantoRondigsYakerson2023` (Theorem A.2); `AnanyevskiyLevinePanin2017` (Remark 5). **Our own steps.** The rows for $\mathbb{Q}_5$ and $\mathbb{Q}$; that a class of $\pi_{1,0}$ over $\mathbb{Q}$ that vanishes over all $\mathbb{Q}_p$ is zero.
- **`/notes/homotopy-sheaves/`.** `Morel2012` (Introduction, p. 8, Theorem 5.40, Remark 5.41, Theorem 5.13, Lemma 1.48 and Corollary 5.43, Introduction, p. 15, Definition 7 and Remark 8, Theorem 5.1 and Remark 5.4, Theorem 4.46, Corollary 5.2, Remark 26, Remark 6.31, Conjecture 12, Remark 1.28, Definition 1.1 and p. 15, proof of Theorem 5.13, p. 184, Definition 1.9 and Theorem 1.11); `Kelly2016FiniteField` (Example 35); `Bachmann2024StronglyInvariant` (Theorem 1.6, Theorem 1.7, Remark 2.5); `Ayoub2023Pi0` (Construction 8). **Our own steps.** The class $[x][y]$ over a finite field that is trivial at all closed points.
- **`/notes/eta-is-not-nilpotent/`.** `Morel2004Pi0` (§1.1, p. 4 of the preprint, Corollary 6.4.5); `Morel2012` (Introduction, Corollary 25 and Remark 26, Introduction, Definition 21, Lemma 2.10); `Hornbostel2017` (Appendix, p. 18, Appendix, facts (W1) and (W4), Theorems 2.7 and 2.8); `Rondigs2016EtaInverted` (Introduction, p. 2, Theorem 4.10, quoted from Andrews and Miller); `DuggerIsaksen2013` (§1.7, Proposition 5.4); `Toda1962` (Theorem 14.1 i)); `RondigsSpitzweckOstvaer2019` (§1.2 and Remark 5.8); `OrmsbyRondigs2020` (Theorem 4.8); `BachmannHopkins2020EtaPeriodic` (Theorem 8.1); `GheorgheIsaksen2016` (Theorem 4.8). **Our own steps.** The ring map $K^{MW}_*(k)\to\mathbb{F}_2[t^{\pm1}]$; imperfect fields and base schemes by pullback; the additive orders of $\eta^n$.
- **`/notes/from-unstable-to-stable/`.** `Hatcher2002` (Corollary 4.24); `WhiteheadG1953` (§2, p. 212, Theorem 1); `Toda1962` (Lemmas 5.13 and 5.14, pp. 48–49, p. 48, (5.14), p. 48, Lemma 5.14, p. 49, (5.16), p. 50); `Toda1960` (Lemma 1 and Theorem 2); `James1957` (Theorems 1.1 and 1.2); `Ravenel2003` ((1.5.1) and (1.5.2), Proposition 1.5.7, Propositions 1.5.8(c) and 1.5.12, (1.5.3) to (1.5.6)); `Serre1953` (Ch. IV, Corollary 1 to Proposition 5, p. 282, Ch. IV, §2, Corollary 2, p. 279); `AsokBachmannHopkins2023` (Theorem 6.3.3, Lemma 3.1.19 and 2.1.10, Remark 6.3.2); `AsokWickelgrenWilliams2017` (Theorem 1, Theorem 4.4.1). **Our own steps.** The motivic range from the cellularity bound of Asok–Bachmann–Hopkins; the Hopf invariant of the Whitehead square of $(\mathbb{P}^1)^{\wedge n}$.
- **`/notes/odd-primes/`.** `Ravenel2003` (Lemma 1.2.3, Corollary 1.2.4, Proposition 4.4.2, Theorem 4.4.20 and Figure 1.2.19, Definitions 1.3.14 and 1.3.19, Theorems 5.2.6 and 5.3.7, pp. 134–137, Theorem 4.4.22 and p. 137, p. 5, p. 10, pp. 278–280, Theorem 1.3.11, Theorem 1.3.15, Theorems 1.3.18 and 7.6.1, Table A3.4, p. 280, pp. 178–180, Theorem 5.5.3, Tables A3.4 and A3.5); `Serre1951` (Ch. V, Proposition 5); `BelmontShimomura2022` (pp. 1–2, p. 2). **Our own steps.** For the primes 3 to 23, by a script on our tables: the lowest class on the lines from $2p+1$ on, and at most one class off line 1 in each stem below $p^2q-3$. **Not read.** The papers behind the list modulo 9 are cited through Belmont–Shimomura.
- **`/notes/toda-brackets/`.** `Toda1962` (Lemma 1.1, p. 9, and p. 32, (3.5) i), (3.6) and (3.9), p. 33, Theorem 14.1 i), p. 190, Ch. VIII, Example 2, p. 84, Lemma 5.2 and (5.4), pp. 40–41, (5.3)–(5.5), pp. 40–42, p. 189, Theorem 14.1, p. 190, Ch. VI, p. 51, Lemmas 6.2 and 6.4, pp. 53–54, p. 190); `Isaksen2019StableStems` (Table 23, Table 19, p. 113, Table 24, p. 120, Proposition 3.1.6 and Remark 3.1.7); `IsaksenWangXu2023` (Example 2.21, p. 20, Table 15, p. 125, Lemma 6.5, p. 58); `Rondigs2019Moore` (§1, p. 1). **Our own steps.** The indeterminacies in the table; that $h_1^3h_4$ is not hit.
- **`/notes/the-chromatic-picture/`.** `Ravenel1992Orange` (Examples 2.4.1 and 2.4.2, Example 2.4.1, Theorem 7.5.7, (8.6.2), 7.5.5, p. 76, 7.5.6, pp. 76–77); `DevinatzHopkinsSmith1988` (Corollary 2); `HopkinsSmith1998` (Theorem 9 and Corollary 3.3, Theorem 7); `CarrickDavies2025` (footnote 3); `BarthelBeaudry2020` ((4.4) and Remark 4.3, p. 33); `Chedalavada2026` (p. 3); `Ravenel1984` (Theorem 8.10(c) and Remark 8.12, 10.5, Theorem 10.12); `Behrens2012SE2` (§1); `BurklundHahnLevySchlank2023` (p. 3, Theorem A). **Our own steps.** That the telescope conjecture fails for every complex of type $n\geq2$, from Theorem A of the disproof (a preprint) with the thick subcategory and smash product theorems. **Not read.** Mahowald 1981 and Miller 1981 are credited second hand.
- **`/notes/kervaire-invariant-one/`.** `Miller2010Bourbaki` (§1.1, §1.2, §1.3); `Browder1969` (Theorem 7.1); `BehrensHillHopkinsMahowald2020` (Theorem 1.1, Theorem 12.6 and its proof); `LinWangXu2024` (proof of Corollary 1.5, Theorems 1.1 and 1.4, pp. 5–6, Propositions 7.8 and 7.9, Question 1.6, pp. 1–2); `HillHopkinsRavenel2016` (Theorem 1.1, Theorems 1.6–1.8). **Our own steps.** The invariant read from the Adams filtration; at least four elements in the 2-primary part of stem 126, given the preprint. **Not read.** The proof of Lin–Wang–Xu (a preprint).
- **`/notes/the-motivic-sign/`.** `Hatcher2002` (Proposition 4.56); `Morel2012` (Introduction, Corollary 25, Lemma 2.43 of the manuscript, Lemma 2.10 of the manuscript, Lemma 2.7 of the manuscript); `DuggerIsaksen2013` (Proposition 2.5, Lemma 4.8, after Morel); `Dugger2014Coherence` (Proposition 1.18, Proposition 1.19). **Our own steps.** The checks on $\eta^2$ and $\nu^2$, the values on real and complex points, independence of the convention for squares.
- **`/notes/slices-and-lines/`.** `MazzaVoevodskyWeibel2006` (Theorems 3.6 and 5.1); `Voevodsky2002` (§2, Theorem 2.2); `RondigsSpitzweckOstvaer2019` (Theorem 2.7, Theorem 2.12, Theorem 4.7, Theorem 3.50 and (1.3), Corollary 5.2, Theorem 5.1, Lemma 4.1, p. 45, after Remark 4.9, Lemma 4.4 and Theorem 4.7, proof of Theorem 5.5); `Levine2014` (§8); `RondigsSpitzweckOstvaer2024` (proof of Lemma 5.2, Theorem 5.7, proof of Lemma 5.9, Theorem 1.2, §1, after Theorem 1.2); `Levine2013` (Theorem 2, Remarks 1, item 2, Theorem 4). **Our own steps.** The limit of the slices over $\mathbb{R}$, $\mathbb{Z}\oplus\mathbb{Z}_2$, with $\lim^1=0$; the evaluated table of line 1.
- **`/notes/vector-bundles/`.** `AsokHoyoisWendt2017` (Theorem 1 and Theorem 5.2.3); `Morel2012` (Theorem 29, Remark 31, Theorem 32, Remark 33); `AsokFasel2015JAMS` (p. 3, §6.2, pp. 28–29, p. 2, Conjecture 1, p. 3 and Theorem 2, Remark 5); `AsokFasel2021ICM` (Theorem 1, Theorem 4.2.2, §3.5); `AsokFaselLerbet2025` (p. 2, Theorem 2); `AsokFasel2014Duke` (Corollary 5.3, Theorem 6.6, proof of Theorem 7.4, Proposition 4.16 and proof of Theorem 6.6, proof of Theorem 6.6); `AsokBachmannHopkins2023` (proof of Theorem 7.1.1, p. 69, Theorem 7.1.1). **Our own steps.** The count of obstruction groups; the argument for the real 2-sphere; the reading of the threefold case through the cell $\pi_{5,3}(S^{3,2})$. **Not read.** Serre, Swan and Murthy are quoted from later papers; the Euler class theorem in rank 2 rests on the statement of the survey.
- **`/notes/bott-periodicity/`.** `Bott1959` (Corollary to Theorem II, (1.5), pp. 314–315); `MimuraToda1991` (Ch. IV, (6.11), p. 216, Ch. IV, Corollary 6.14 (1), p. 217, Ch. IV, proof of Theorem 6.13 (2), p. 217); `Bott1958` (p. 56); `AnanyevskiyRondigsOstvaer2017` ((1.1), Remark 2.5, §1); `Hornbostel2005` (Introduction and the construction before Theorem 5.5, pp. 678–679, Introduction); `CalmesHarpazNardin2024` (Proposition 1.0.4, Remark 8.1.3, §1, p. 3, Proposition 1.0.7 and Remark 8.1.3); `AsokFasel2014Duke` (§4.1, Theorem 2.6); `Wendt2018WittCancellation` (Remark A.2, Proposition A.1); `AsokFasel2014Spheres` (Theorem 3.2, Theorem 5.5). **Our own steps.** $\pi_{s,w}(\mathrm{KQ})=\mathrm{GW}^{-w}_{s-2w}$ in our indexing, tested on (1,1), (2,1), (4,2). **Not read.** The proofs of Calmès–Harpaz–Nardin (a preprint).
- **`/notes/exceptional-groups/`.** `MimuraToda1991` (Ch. VI, Theorem 5.10, p. 347, Ch. VI, Theorems 7.12, 7.15 and 7.19 with Remark 7.12′, pp. 360–363, Ch. VI, Theorem 4.16, p. 334, Ch. VI, Theorems 7.11, 7.14 and 7.18, pp. 360–363); `KachiNagoya1968` (§1, p. 109); `MimuraToda1970` (§4, p. 334); `Mimura1967` ((6.1), p. 159, §4, p. 152, Proposition 6.3, p. 161, (3.1), p. 142, §1, p. 132); `MimuraToda1964` (Theorem 4.1, p. 232); `KachiMimura1999` (Theorem 1, pp. 47–48); `MorelSawant2023Cellular` (Theorem 1, p. 2); `AsokHoyoisWendt2019Octonions` (Theorem 3.4.9, v1, p. 29, Theorem 3.4.6, v1, p. 28, Lemma 3.2.1, v1, p. 20, Theorem 2.3.5, v1, pp. 13–15, Lemma 3.3.8, v1, p. 24). **Our own steps.** How the gap at the start ends (relative Hurewicz); the integral table of $G_2$, put together by hand from the 2- and 3-primary groups.
- **`/notes/c2-and-real-motivic/`.** `ArakiIriye1982` (Theorem 7.6, Theorem 12.4, Theorem 14.18); `DuggerIsaksen2017MW` (§8.2 to §8.6 and Figure 4, Proposition 3.2); `BelmontXuZhang2022` (proof of Lemma 3.9, Theorem 1.1 and Propositions 3.6 and 3.8, Proposition 3.6, Theorem 1.1); `BelmontIsaksen2022` (Theorem 3.4); `BehrensShah2020` (Corollary 1.9 and the lines after it, Theorems 1.2 and 1.5, Theorems 1.5, 1.10 and 1.11); `BelmontGuillouIsaksen2020` (Theorem 1.1, Proposition 2.2 and Lemma 3.1, Figure 1); `HuKrizOrmsby2011` (Theorem 1 and p. 575); `DuggerIsaksen2017` (§1 and §1.3, §2); `HellerOrmsby2018` (Theorem 1.2); `GuillouIsaksen2024` (§1, Notation 3.8 to Proposition 3.11, p. 3); `Bredon1967` (Theorem on p. 270). **Our own steps.** Realization has index 2 in the cell (5,5).

## Log, 2026-12-26 (Claude, Opus 5.6): stems beyond 127, generators at 3 to stem 45

- **Ranges for the stems 91 to 173.** Lin–Wang–Xu, arXiv 2412.10876v2 (text layer), §§2.1, 3.1, 4: the table of the sphere goes to $t=261$, every differential has a machine proof, an empty `diff` is undetermined; no last stem is named. Their number of classes is that of our own table in every bidegree of the stems 1 to 177 with
  $t\leq261$. No range lies above a bound of `stem-bounds-2.json`. The proofs were not rerun.
- **Twelve bounds lowered by 1** with the full map to tmf (`research/stem-bounds.md` §3a), the twelve that the second reader of 2026-12-25 had predicted with a program of its own. The blind tests pass with $d_3$ known to stem 0, 60 and 90.
- **Toda 2003**, pp. 51–55, 60, 61 on renderings of the scan (PDF 58–62, 67, 68): Theorems 5.2 and 5.3, (5.4.1) to (5.4.3), table 5.6. Entered: `unstable_elements_3_primary_stems_33_to_45`. The orders agree with every value of the atlas at 3 in these stems, the stable ones with `stable_elements_30_to_60`. At $(9,45)$ the element
  $P(\bar Q^5(\beta_2))$ is the one that table 5.6 leaves out (erratum `toda_2003_cell_9_45`).
- **Names in the stems 30 to 32.** Barratt–Mahowald–Tangora 1970, Proposition 3.1.1 (p. 311, rendered): $\langle\nu,\sigma,\bar\kappa\rangle$ is detected by $n$, with zero indeterminacy. Miyauchi–Mukai 2017, Proposition 7.2 (p. 383, rendered): $\kappa^*$ is this bracket; (3.40) (p. 346, rendered): $\eta\rho_3=\sigma\mu_3$; p. 384 (text layer):
  $\omega^*,\kappa^*,\rho_3$ generate $\pi^s_{31}$ at 2. Our conclusions: $\theta'=\theta_4$, since the 2-primary 30-stem has order 2; $\omega^*$ is $\eta\theta_4$ and $\rho_3$ an odd multiple of $\rho_{31}$, up to other elements. Left open: $\overline{\nu\bar\kappa}$ and $\bar{\bar\sigma}$ in stem 32.
- **Thomeier 1966**, Satz 1.7 (c) (p. 228, page image), with **Hill–Hopkins–Ravenel** (arXiv 0908.3724v4), Theorem 1.5 (p. 3, rendered): the Whitehead square on $S^{n+1}$ is not divisible by 2 unless $n$ is 1, 2, 6, 14, 30, 62 or 126. So 15 groups in the stems 38, 46, 54, 70 and 78 are known; entered in
  `thomeier_near_stable_stems_34_89`, their orders are those entered before. The stem 62 stays open.
- **Toda 2003**, pp. 70–72 and 74 (scan, PDF 77–79 and 81): Theorem 6.4, Proposition 6.3 and table 6.5 for $k=76,77$. Entered: the 32 cells on which both cases of Proposition 6.3 agree (`toda_2003_3_primary_stems_76_77`). At $(17,77)$ the table has one dot more than the theorem; not entered.
- **Belmont–Isaksen, Tables 5, 7 and 8** (arXiv 2001.03606v1, pp. 26–30), completeness against `scripts/ext_motivic_r.py`: each of our 621 Bockstein differentials (stem + filtration to 45, coweight to 13) starts at a multiple of a printed source, on the same page (`tests/test_ext_motivic_r.py`). Hidden extensions by $h_0$ and $h_1$ (coweight to 12,
  stem + filtration to 40), compared by names, the last 16 by hand: all follow from printed rows but the one at $(21,5,11)$, which the proof of Lemma 8.11 cites from Table 8 and Table 8 lacks (p. 30, rendered).
- **Kong–Ma–Xu–Zhang** (arXiv 2612.32689v1), Theorem 1.1 (p. 4) and Corollary 1.2 (p. 7) rendered, Theorems A and B (pp. 1–2) in the text layer: note `c2_stems_elements_of_large_order`. **Davies** (arXiv 2511.02324v2), Theorems A and C, Table 1 (pp. 2–3, rendered): family `davies_144_periodic_3_primary`. In (1.4) the paper prints
  $\beta_{6+9w/9}$ once; read as $\beta_{6+9w/3}$, and the list of stems is the same without that factor.
  Corrected on the same day, before publication, after a hint from a second reading: the proof of Corollary 4.4 (p. 16) has a gap, and with it Proposition 4.7, which Theorem C needs. The classes 49 and 129 mod 144 rest only on it and are
  taken out (33 classes before, 31 now). 24 follow from Proposition 4.2 (p. 15, proof read), seven from **Carrick–Davies** (arXiv 2410.02564v3), Theorem A (p. 4, rendered).

## Log, 2026-12-26 (Claude, Opus 5.6): faults and additions found while writing the eighteen essays

Page images unless "text layer" is said. No proof was checked.

- **Voevodsky's conjecture on the slices** (`voevodsky_slices_of_the_sphere`). Röndigs–Spitzweck–Østvær, arXiv 1604.00365v2: §2 (p. 4), Definition 2.1 and Remark 2.2 (p. 5), Theorem 2.12 (p. 10): the slices of the $\Lambda$-local sphere for every compatible pair $(S,\Lambda)$. Bachmann–Hopkins, arXiv 2611.02320v1, Theorems 7.2 and 7.3 (p. 57, text layer): $\mathrm{MGL}/(t_1,t_2,\dots)\simeq H\mathbb{Z}$ over every scheme.
  **Our step:** so $(\operatorname{Spec}F,\mathbb{Z})$ is compatible for every field $F$, and the conjecture holds integrally over fields of characteristic $p$; not refereed, and it rests on a preprint.
- **Rule `abh_p1_freudenthal_iso`.** Asok–Bachmann–Hopkins, arXiv 2306.04631v3, Remark 6.3.2 and Theorem 6.3.3 (p. 67). The example $\mathbb{Z}\to\GW$ has $q=0$, $m=0$, outside the range $m\leq q-2$: it refutes the rule without this bound, not without $q\geq2$.
- **Dimension 126.** `LinWangXu2024` has `proofs_unchecked` now (SPEC §13.42); arXiv lists it as a preprint, v2 of February 2025, without a journal (looked up today). Entries say so by themselves; the notes, problems, essays and the Ext page that name dimension 126 as settled say so in words. No status changed.
- **Ravenel 2003**, p. 143 (author's PDF): Figure 4.4.46, the text after it and Theorem 4.4.47. Two locators in the techniques said p. 144.
- **`research/spectra-reading.md`.** $\pi_{s,w}KQ=GW^{[-w]}_{s-2w}$, not $[w]$: with $[w]$, $\pi_{2,1}$ would be $GW^{[1]}_0=0$, against $\mu_2(F)$ (Ananyevskiy–Röndigs–Østvær, Proposition 4.4, as read before) and Bachmann's Table 1. The dimensions of Ravenel 1984, Theorem 8.15(c), are 0 and 1 there too.
- **`afh_alpha1_squared_realization_splits`** (new rule). Asok–Fasel–Hopkins, arXiv 2008.03363v3, Lemma 2.2.10 with its proof (p. 17), Remark 2.1.8 (p. 9, text layer). **Our step:** the splitting at $(9,6)$. Not claimed at $(9,5)$.
- **`bredon_two_cases_from_araki_iriye`** (new note). Araki–Iriye 1982: (1.5) (p. 4), p. 24, Theorem 8.7 (p. 25), Theorem 9.6 (pp. 27–28), Theorem 11.3 (p. 32). **Our step:** both arguments.
- **`mimura_toda_1991_e7_e8_low`** (new table, eleven integral groups). Mimura–Toda 1991, pp. 362 and 363. No disagreement with the atlas's components at 2, at 3 and at $p\geq11$. $\pi_{23}(E_8)$ is not entered: the book's value is an erratum of ours.
- **`read` fields** of Toda 1962, Dugger–Isaksen 2013, Mimura–Toda 1964 and Mimura 1967: extended by what was read for the essays on 2026-12-25; nothing new was read today.
- **Conventions**, the quick test: $\eta$ alone does not tell (sign, trivial) from (stem, coweight); $\eta_{\mathrm{top}}$ does. Computed from the table on the same page.
