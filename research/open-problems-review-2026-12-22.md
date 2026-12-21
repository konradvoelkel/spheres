# The items of `/open/` against the literature, and why a language model misread the page (2026-12-22)

Decided: nothing here waits for Konrad. Two problems got a dated step (Morel's finite generation, Minami's New Doomsday),
no status changed, and `/open/` and `llms.txt` were changed so that a reader that only extracts text gets the state of each
item. The proposals at the end (§3) are open and small. The three preprints of 2026-12 on the fundamental sheaf of
$S^1\wedge\mathbb{G}_m^{\wedge i}$ (Wittich 2612.22232, Du 2612.24342, Du 2612.28733) are being read elsewhere and are only
listed here.

Why: Konrad asked Gemini which items on `/open/` are no longer open. Gemini said it had trouble parsing the page and named
Hopf invariant one, Kervaire invariant one in dimension 126, the telescope conjecture, the motivic slices and $\Theta_n$.

## 1. Gemini's claims

| Claim | Verdict |
|---|---|
| Hopf invariant one (Adams 1960) and Kervaire invariant one including 126 (Lin–Wang–Xu) are settled, and the page marks them so | True. Both are under "Settled" with the badge *proved* (problems `hopf_invariant_one`, `kervaire_invariant_problem`). But the list "Conjectures and open results" below them held the entry "The 126-stem contains a Kervaire invariant class" with the badge *open / unknown*: the group $\pi^s_{126}$ is open, the class is proved. That is the likeliest source of the confusion; fixed (§2). |
| Telescope conjecture disproved at height ≥ 2 (Burklund–Hahn–Levy–Schlank); nilpotence classical | True, and so on the page (`ravenel_telescope_conjecture` *refuted*, `nilpotence_ravenel` and `nilpotence_barratt` *proved*). Chedalavada, arXiv 2612.24684 (2026-12), gives a new proof at height 1; nothing changes. |
| Motivic slices partly resolved (Bachmann–Elmanto–Morrow on $s^0$; Déglise–Fasel–Khan–Jin on the rational sphere) | True, and so on the page: `voevodsky_zero_slice` *proved* (BEM over every qcqs scheme with $H\mathbb{Z}:=s^0\mathrm{KGL}$), `morel_rational_witt_cohomology_conjecture` *proved* (DFKJ), `voevodsky_slices_of_the_sphere` and `voevodsky_slice_convergence` *partly settled*. |
| $\Theta_n$: existence of exotic spheres understood, computing all $\Theta_n$ not; $\theta_6$ of order 2 and $\theta_5^2=0$ open | True. `smooth_structures_on_spheres` is *partly settled* (open: $n=4$ and even $n\geq140$). Lin–Wang–Xu v2, Questions 1.6 and 1.7 (p. 3), read again today: both questions open there; no paper of 2025–2026 answering them was found (arXiv search "Kervaire invariant", December 2026). |

## 2. Every item of `/open/`

Literature searched: the arXiv API by title, abstract and author for each topic, 2023 to 2026-12-22, and the papers below
read at their theorems (arXiv, text layer). "Atlas" is the status on the page; "correct" means the atlas states what the
literature says as of 2026-12-22.

### 2.1 Problems (20)

| Problem | Atlas | Literature 2026-12-22 | Source, locator | Action |
|---|---|---|---|---|
| Mahowald's $v_1$-exponent conjecture | open | open; nothing new found | — | none |
| Morel's finite generation over finite fields | open | open; but the $p$-primary parts after $p$-completion are now known for every field of characteristic $p$ | Bachmann–Hopkins, arXiv 2611.02320v1, Theorem 1.4 (p. 3), Theorem 7.8 and proof (p. 58) | **done**: the statement said "the $p$-primary parts … remain open"; now says what is known, history step added, logged in `docs/VERIFICATION.md` |
| $\langle-1\rangle=1$ in $\mathrm{MS}_{\mathbb{Z}/4}[1/2]$ (Hoyois) | open | open; nothing new found | — | none |
| Minami's New Doomsday Conjecture | open | open; on the 4-line five of seven indecomposable families settled in 2026, $d_j$ and $g_{j+1}$ remain | Li–Li, arXiv 2602.20184v1, Theorem 1.8 (p. 2), Corollary 1.9 (p. 3); Benson–Li, arXiv 2611.02614v1, Theorem 1.4 and after Remark 1.1 (p. 3) | **done**: two history steps, two references, statement extended |
| Which spheres have a unique smooth structure ($\Theta_n=0$) | partly | partly; open $n=4$ and even $n\geq140$ | Bauer–Quigley 2603.23241 and Galaz-García 2612.23477 (2026) are about other questions | none |
| Motivic Nishida nilpotence (Hornbostel) | partly | partly | Balderrama, arXiv 2604.12679 (2026), "Kahn–Priddy theorems via the norm", proves a motivic Kahn–Priddy theorem; Hornbostel's route asks for an *unstable* one | **to check**: whether Balderrama's motivic statement bears on Hornbostel's Question 2.1 |
| Rational vanishing of $\pi_i(\mathbb{A}^n\smallsetminus0)_\mathbb{Q}$ | partly | partly (equivalent to Beilinson–Soulé, open) | — | none |
| Voevodsky's Conjecture 9 (slices of the sphere) | partly | partly | Bachmann–Hopkins Theorems 7.2–7.3 (v1, p. 57): Hopkins–Morel and $s_*\mathrm{MGL}\simeq L_*\otimes H\mathbb{Z}$ over any scheme, the input of Levine's proof; Emming arXiv 2608.04877 recovers it $\mathbb{C}$-motivically, 2-complete, cellular | **to check**: whether a paper now states Conjecture 9 over bases beyond Levine's fields (none found that says so) |
| Voevodsky's Conjecture 13 (slice convergence) | partly | partly | Chen, arXiv 2611.39054 (2026-11): Conjecture 15 (convergence for MGL) over finite-dimensional Noetherian bases, and a counterexample over an infinite-dimensional one; not Conjecture 13 | **to check** as context; no change |
| Smooth models of motivic spheres (Asok–Doran–Fasel) | partly | partly; open $q\leq p\leq2q-2$ | Madhavan Vijayalakshmi, arXiv 2510.21594, 2603.04167: exotic smooth models of $\mathbb{A}^n\smallsetminus0$ (a sphere that has a model); not the open range | none (could be a history note) |
| Ravenel's telescope conjecture | refuted | refuted for $n\geq2$, true for $n=1$ | BHLS 2023, Theorem A | none |
| Ravenel's nilpotence conjecture | proved | proved (DHS) | — | none |
| Kervaire invariant one | proved | proved, dimensions 2, 6, 14, 30, 62, 126 | LWX v2, Theorem 1.1, Corollary 1.2 (p. 1); Questions 1.6, 1.7 (p. 3) | none |
| Barratt's nilpotence conjecture | proved | proved (Nishida 1973) | — | none |
| First $p$-torsion of $\pi_*(S^3)$ lifts to $\mathrm{SL}_2$ | proved | proved (Asok–Fasel–Hopkins) | — | none |
| Adams conjecture | proved | proved (Quillen 1971) | — | none |
| $s_0(\mathbb{1})=H\mathbb{Z}$ (Conjecture 10) | proved | proved | also Bo Zhang, arXiv 2610.34898 (2026): $\mathrm{DM}$ as modules over $s_0$ of the sphere over Noetherian bases | none |
| Bredon's conjecture | proved | proved (Landweber 1969) | — | none |
| Morel's rational stable stems | proved | proved (DFKJ) | — | none |
| Hopf invariant one | proved | proved (Adams 1960) | May, arXiv 2609.18942 (2026), expository | none |

### 2.2 Conjectures and conditional results (2)

| Item | Atlas | Literature | Action |
|---|---|---|---|
| `af_p1_smash_stable_conjecture` (Asok–Fasel, $U_{n+1}=0$) | conjecture; proved in characteristic 0 (ABH) | nothing new found for characteristic $p$ | none |
| `aww_punctured_first_stem_conjecture` (Asok–Wickelgren–Williams) | conjecture | nothing new found | none |

### 2.3 Groups not determined (43 items on the page)

Every one states a proved bound (a nonzero class, a subgroup, an exact sequence) on a group that is open, except
`spec_z_pi_3_2_of_s_3_2`, `pi1_s1_gm_open`, `pi1_s1_gm_contractions_open` and the tables, whose statement says what is open.
No paper of 2023–2026 found determines any of these groups.

| Items | Status in the literature | Note |
|---|---|---|
| `classical_stable_pi_85_iwx`, `_86_iwx` | open (hidden 2-extensions) | LWX's machine data (2412.10876) already used; no later paper settles the extensions |
| `classical_stable_pi_125_nonzero`, `_126_theta6`, `_126_two_primary_coker_j_kervaire_zero` | groups open; bounds proved | the titles state theorems; fixed on the page by the badges *group open* / *bound known* |
| `adams_image_of_j_stems_91_124`, `bhhm_coker_j_two_primary_stems_96_122` | open | — |
| `hornbostel_pi_9_5_c` (integral $\pi_{9,5}$ over $\mathbb{C}$) | open | — |
| `spec_z_pi_3_2_of_s_3_2` (unstable degree over $\mathbb{Z}$; `unverified`) | open | Röndigs 2610.03069 (stable, used); Fasel–Hornslien 2604.12541 not about it |
| `pi1_s1_gm_open`, `pi1_s1_gm_contractions_open` | **left alone**: read elsewhere (Wittich 2612.22232; Du 2612.24342, 2612.28733), with erratum `morel_remark_5_42_degree_one_hurewicz` | — |
| `abh_s3_first_stem_desuspends`, `abh_s2_first_stem_odd`, `_even` | open | — |
| `aww_rational_hopf`, `aww_rational_hopf_real`, `af_ko_degree_onto_punctured`, `af_ko_degree_onto_first_stem` | open | — |
| Toda's $\alpha_j$ families (7 on the page), Ivanov–Mikhailov–Wu (3), Mahowald, Miller–Ravenel–Wilson, BBQ 192-periodic, Quigley (5), Andrews (6) | groups open, bounds classical | — |
| `yang_2026_so_28_n11` | open (Yang et al. 2026) | — |

The pages of open cells (`/open/<atlas>/`, 921 rows) were not checked cell by cell: their cells come from the items above and
from the atlases' rules, and no 2023–2026 paper found determines groups in their ranges beyond what the atlas holds.

## 3. Why a language model could not read the page

Fetched as a crawler (curl, no JavaScript), 2026-12-22, release v0.8.0+102:

- **The content is static HTML.** Problems, statements, histories and statuses are in the page; no JavaScript builds them.
  `robots.txt` admits every robot (`Content-Signal: search=yes, ai-input=yes, ai-train=yes`); `llms.txt` exists.
- **Size.** `/open/` is 382 KB of HTML for 55 KB of text; the open-cell pages are 1.15 MB (`/open/classical-unstable/`), 762 KB
  (motivic unstable), 161 KB, 45 KB, 11 KB. A fetcher that truncates at 100–200 KB sees the problems, not all items.
- **Formulas.** 765 of the 819 formulas on `/open/` are plain HTML and extract as readable text ($\pi_{n,0}$ as `π_{n,0}`). The
  other 54 are KaTeX markup and extract three times: MathML text, the TeX annotation, the visual HTML, for example
  `ExtA(F2,F2)\operatorname{Ext}_{\mathcal{A}}(\mathbb{F}_2,\mathbb{F}_2)ExtA​(F2​,F2​)`.
- **Status in words.** Each problem carries *open*, *partly settled*, *proved* or *refuted* after its title, and the settled
  ones follow a line "Settled, with the steps that settled them". But the list "Conjectures and open results" put 43
  undetermined groups and 2 conjectures under one heading, each with *open / unknown*, and several titles state theorems
  ("The 126-stem contains a Kervaire invariant class", "π_i(S^2) and π_i(S^3) are nonzero for all i ≥ 2"). Read as text,
  that says the Kervaire problem in dimension 126 is open.
- **`llms.txt`** tells agents to read the JSON instead of the HTML, but did not name `/data/open.json` (the problems with their
  status and history), and listed `/open/` under "Optional" without a word on what it holds.

Done (this branch, not deployed):

1. `/open/` lists "Conjectures and conditional results" apart from "Groups not determined, with what is known about them",
   with a sentence saying that a bound marked *bound known* is proved and only the group is open; such items carry the
   badges *group open* and *bound known* instead of *open / unknown*.
2. The problems section opens with the count in words: "Of the 20, 4 are open, 6 partly settled and 10 settled (proved or
   refuted)".
3. `llms.txt` names `/data/open.json` under Data and describes `/open/` under Pages.

Proposed, not done:

4. The 54 KaTeX formulas: extend the plain-HTML renderer (`web/lib/plainmath.mjs`) to the constructs that fall back here
   (`\operatorname`, `\bar`, `\colon`, `\pmod`, `\bmod`, `\allowbreak` lists), or give the KaTeX HTML a plain-text
   twin for extractors. The build's `texStats` names the fallbacks. Already in `TODO.md` ("Extracted text").
5. A plain-text or Markdown twin of `/open/` (`/open/index.md`, linked by `<link rel="alternate" type="text/markdown">`
   and from `llms.txt`), with one line per problem: title, status, last step, source.
6. Split `/open/classical-unstable/` (1.15 MB) by sphere or by stem range, as the atlas pages are split.
7. Rename the titles of `open_unknown` entries that state a theorem so that the title names the group ("π^s_126: a Kervaire
   class θ_6"), so that a title read alone does not mislead. A data change on many entries; Konrad's call.
