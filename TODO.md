# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`.

## Needs Konrad

- [ ] Review the seed (`expert_reviewed`), first `abh_first_stem_punctured` (quoted clause "which is an isomorphism if j ≥ d − 3"), `pi_3_2_of_s_2_1` and `hopf_iso` (consequences drawn by the atlas).
- [ ] Confirm the Impressum postal address (copied from the sibling sites).
- [ ] Write path go-live (SPEC §14; server TODO B57), in this order, each on Konrad's word: review the new privacy text and Impressum line (Claude API paragraph: Anthropic's DPA/SCC wording); vault entries `spheres_mod_hash` and `spheres_anthropic_key`, `spheres_write: true`, `make site TAGS=spheres,web,restic`, the GitHub deploy key (steps 3–4 in `docs/server/README.md`); `site/deploy-app.sh` (dry run first); `DEPLOY_MODE=rebuild` in `site/deploy.local.env` and a rebuild request; one real "Draft with Claude" on a test submission (costs up to $1.50) and a check of `/mod/ledger`; then the Playwright smoke against the live origin, plus a manual submit and vote there.
- [ ] Decide: `spheres.db` in a backup or not (votes and pending submissions exist only there; a backup would keep e-mail addresses longer than the six months the privacy notice promises).
- [ ] Decide: split the site build out of the unit that holds the deploy key (a malicious package in the locked set could push to the repo during a build); needs a change in `service/publish.py` and the role.
- [ ] Decide (frontier search 2026-12-05): `abh_first_stem_punctured` and `abh_first_stem_s3` enter "K^M/24 . GW" for every j, r ≥ 0, while `abh_first_stem_suspended` stops at r ≥ d − 3, where ABH Thm 7.2.2(3) states surjectivity; at r = d − 4 (e.g. (11,6,8,2), (13,7,10,3)) RSØ give the quotient as π_{−3,−4} f₀KQ, which need not be GW. Either the two families overclaim below d − 3 or the suspended one is too strict (ties to the "first" review item above).
- [ ] Decide: a `p_adic_field` base (Ormsby 2011, Thms 5.8, 5.13 would fill it with 2-complete bounds); a completion marker on map rules (would admit Gheorghe–Isaksen–Krause–Ricka Lemma 6.1 and similar 2-complete realization isomorphisms); a rationalized localization kind (would turn Asok–Fasel–Hopkins Thm 5.3.3 into a family); an exponent rule with an unnamed bound N (Ananyevskiy–Elmanto–Röndigs–Yakerson Thm A.2).
- [ ] formal-conjectures (efforts `formal_conjectures_*`): contributing needs a Google CLA signed by Konrad and an issue first. Candidates: a referencing PR for `Millennium/Poincare.lean` (Behrens–Hill–Hopkins–Mahowald 2020, Isaksen–Wang–Xu 2023 as sources of `smooth_known_cases`); a new file for the Barratt–Mahowald exponents of odd spheres; the open stable stems as `@[question value]` items (ask on the #Formal-conjectures Zulip channel first whether they want value questions). Contact for both formal-conjectures and the Tau Ceti homotopy roadmaps: Paul Lezeau. Tau Ceti's roadmap job board could take "Toda's stable stems through 19, cell by cell" with atlas ids as the acceptance list. Details: the formalization register of 2026-12-05 (scratchpad, not in git).
- [ ] Scans for the literature campaign (no arXiv version, no local copy): James, *Multiplication on spheres II* and *The suspension triad of a sphere*; Barratt–Jones–Mahowald 1984; Mimura and Mimura–Toda on Lie groups (leads L110–L112); Adams J(X) I–III and Adams 1960; Klippenstein–Snaith; Milnor–Kervaire 1960; Toda, *Composition methods* (book); Pontryagin 1955; Barratt 1983. Found by triage on 2026-12-05 evening (no arXiv text, no local copy): Joel Cohen 1966 (stable stems); Toda 1967 (*An important relation*); Oka 1971, 1975 (two), 1976, 1977; Smith 1971 (complex bordism modules II, IV) and 1972; Thomas 1974 and 1976; Ravenel 1978 (odd-primary Arf invariant). Bredon 1968 (*Equivariant homotopy*, Tulane), the source Dugger–Isaksen quote for the split fixed-point map on the diagonal s = 2w. A better scan of Mahowald 1967 (*The metastable homotopy of Sⁿ*, Memoir 72): Table 4.2 (π_{n+k}(Sⁿ), k = 23–40) is illegible in the local OCR copy.
- [ ] Publication (leave staging): pre-publication audit (PLAYBOOK §5.10), then `STAGING=0` here and `spheres_noindex: false` in the server inventory, on Konrad's word.

## Data

- [ ] Literature campaign: run `/literature` sessions (`research/literature/README.md`); verify proposals before applying them.
- [ ] Étale atlas: model Galois weights over finite fields.
- [ ] $C_2$-unstable atlas: first sourced values (equivariant degree; low stems).
- [ ] Maps marked `unverified` (real realization, complex/real realization of stable stems, fixed points and underlying on the unstable side): read a source at a locator.
- [ ] Original sources for tables (SPEC §13.10; roles, cell citations and E088/E089 are built): bring the two Toda tables up to it (Toda 1962 as a reference, its chapter locators, `role: original`; Hatcher as `transcribed_from`).
- [ ] Import more published tables: Isaksen–Wang–Xu (classical and $\mathbb{C}$-motivic stable stems to 90), the rest of Dugger–Isaksen's Table 1, Toda beyond Hatcher's excerpt. Each with its original attributions (SPEC §13.10).
- [ ] RSØ in characteristic $p$: the $\Lambda=\mathbb{Z}[1/p]$ version of the first stem (entries are over characteristic 0 now).

- [ ] Frontier (`scripts/frontier.py`, searches in `research/literature/frontier-searches.yaml`): the first 32 cells searched were nearly all gaps of the atlas itself, not of the literature. Fix: tables whose stated range exceeds their cells (`dugger_isaksen_c_motivic_mw_stems_3_4` has no cell at (−1,−4); `dugger_isaksen_r_motivic_negative_stems` states every s < 0 but stops at weight −5); contraction families that stop after one step (π_{b+1,b}(P¹) = W for b ≥ 3, Morel 2012 Cor. 6.34, Lemma 1.48); Guillou–Isaksen 2024 Tables 12.1, 13.1, 13.2 for the C₂ cells (15,12), (16,12), (17,12) and Belmont–Isaksen 2022 for (15,8); Dugger–Isaksen 2017 Table 1 at (12,14), "16 · 2", announced (Araki–Iriye), after a look at the rendered page; tom Dieck, *Transformation Groups* II.4 for the C₂ self-maps of low fixed dimension. Then the next cells of the list.
- [ ] `freudenthal_range` rule: turn ABH's weak-cellular estimate (Thm 1 / 6.3.1) into a range of cells, with a reading recorded in `docs/VERIFICATION.md`.
- [ ] Check the follow-up literature for `pi1_s1_gm_open` (Asok–Wickelgren–Williams 2017 and later) and for the Spec ℤ cells (Schmidt–Strunk 2018; unstable connectivity over Dedekind bases).
- [ ] Source GW and W of ℝ and 𝔽_q at a locator (Lam), or drop those evaluations.
- [ ] Realization maps marked `unknown` (real realization of η and of the degree; stabilization maps): find statements.
- [ ] ABH Thm 7.2.2(1)–(2): read the PDF itself (text extraction garbled the indices) and add entries.
- [ ] Stable-range imports (M4): over ℂ Isaksen–Wang–Xu, over ℝ Belmont–Isaksen, over 𝔽_q Wilson–Østvær, once the range rule exists.
- [ ] Conditional entries: none yet; add one where a source proves something conditionally.
- [ ] Errata (SPEC §13.14): enter the further cases found in the campaign once their references are in the atlas (Mimura 1965's table misprint at $\pi_{36}(S^{14})$; Oda 1977 against Yang–Wu at $\pi_{39}(S^6)$; Yiğit 2021's $\pi_{2+\sigma}(S^{4\sigma})\cong\mathbb{Z}$; Dugger–Isaksen's Table 1 at $(12,6)$ and $(13,6)$ against Guillou–Isaksen); Kochman 1990's corrected stems; the slips of the Bielefeld/NUS web table at $\pi_{25}(S^7)$ and $\pi_{17}(S^9)$ need a reference record for the page first (its year is unknown).

## Code

- [ ] SPEC §15 M9: derivations as Lean certificates, with the engine (`model.candidates`, `resolve`, transport) moved from the plain data onto `scripts/atlas/domain.py`.
- [ ] Lean statements still missing (SPEC §15.5): `F^A1(1)` needs a placeholder for sheaves of non-abelian groups; the Spec ℤ entries need placeholders over a base scheme; the two Dugger–Isaksen map rules need a 2-completion.
- [ ] Site: the drawer of a cell shows no Lean statement yet (the `/lean/` page and the item pages do, SPEC §5.5); and the `.lean` files are not linked, since the repository is private.
- [ ] `lit.py check` rewrites `proposals/ID.yaml` from the findings file and would overwrite a verifier's hand edits; keep them (refuse, or write beside).
- [ ] Transport drops sheaf-level values along sheaf-level isomorphisms (`model.candidates`/`group_value` carry only values that evaluate to sections on the base): e.g. `abh_p1_freudenthal_iso` cannot carry `rso_first_stem` to the 12 unstable cells over ℂ with p = 10–14, q = 5–7 (frontier search 2026-12-05). Also the 447 cells `frontier.py` marks `derivable`.
- [ ] Efforts (SPEC §13.17): reconfirm the 34 records marked partly unconfirmed; add the four the register could not source with an https URL (Reichert's ∞-groupoids, LFTCM 2022 Hopf, Dugger's motivic Ext, the Curtis–Tangora tables); refresh the open pull requests now and then.
- [ ] A `direct_sum` rule kind (one cell ≅ the sum of two cells): would derive π_*(S⁴) and π_*(S⁸) from the Hopf-fibration splittings (Mimura–Toda 1991 Thm 6.5, package A-66), and check them against the tables.
- [ ] Transport runs one pass; chains (e.g. motivic → classical → stable) need a fixed point iteration with cycle guard.
- [ ] CAPTCHA or similar for submissions once spam appears (Konrad: "at some point, not now").
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §14.3).
- [ ] GitHub repo is still named `motivic-sphere-atlas`; rename to match "Atlas of Spheres" if wanted.

- [ ] Lean: mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.
- [ ] CI on the owner's runner `ci-eu` (needs the runner line in `ci-server` first, PLAYBOOK §3.7).
- [ ] PLAYBOOK: add this project's row to §1 and its column to §4, and a §7 entry.
