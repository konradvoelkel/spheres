# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`, decisions to `docs/DECISIONS.md`; the steps of a release are in
`docs/MAINTENANCE.md`. Open work in Lean is in `research/lean-plan.md` §3, wishes for the site in `research/site-wishes.md`.
After Konrad's list, the sections follow the order of work: M10 (the site), M12 (submissions), M13 (data, as much as possible), M14 (`v1.0.0`, DOI).

## For Konrad: decisions, and what only he can do

- [ ] The logo improved by a diffusion model (Konrad), from the SVG; then redraw the raster icons from it
  (`web/icons.mjs`). No diffusion model is installed here: a model download needs Konrad's approval.
- [ ] Konrad: `web/assets/logo-1024.png` as the repository's avatar and social preview (GitHub settings).
- [ ] After the deploy: "Validate fix" in Search Console for the Dataset error (357 pages without `description`, Konrad).
- [ ] Search Console: 543 of 674 pages indexed on 2026-12-16, 39 of 127 stems; look again about 2026-12-30. Konrad, after the next deploy: "Request
  indexing" for the classical spheres S¹ to S⁵ and stems 1, 2, 7, 8, 10.
- [ ] Konrad, in Search Console after the deploy of the new titles: submit the sitemap again; "Request indexing" for `/new-results/`, `/orders-of-stable-stems/`,
  `/exceptional/`, then `/motivic-spin/`, `/c2-su/`, `/c2-spin/`, `/c2-sp/`, `/c2-exceptional/` and `/progress/`.
- [ ] Konrad: links to the atlas: a DOI (Zenodo), then Wikidata; the nLab pages on stable and motivic homotopy groups of spheres,
  Wikipedia's "Homotopy groups of spheres", Lean Zulip (`#maths`), the TauCeti and mathlib project lists, an arXiv or survey citation.
- [ ] The privacy page (`web/content/privacy.md`) could be revised: 38 suggestions from a comparison with the code
  (2026-12-23, local notes `entry-points-2026-12-23/privacy.md` and `privacy.jsonl`); nothing decided.
- [ ] The Anthropic API key is hAInrich2's for now; Konrad supplies a separate key for spheres when the project takes
  off (server vault `spheres_anthropic_key`, then `make site TAGS=spheres`).
- [ ] After a week of fast, green CI: the light hook, with `site/deploy.sh` refusing a commit whose run is not green (Konrad decides).
- [ ] Leads pipeline, stages B and C (`research/leads-pipeline.md` §12; stage A live since 2026-12-21, B and C off): a
  GitHub machine user and its fine-grained token, a separate Anthropic key, both into the server vault; repository
  settings (allow auto-merge; ruleset on `main` requiring `data-and-site`, `lean`, `leads-gate`; the four labels);
  `weekly.bot_login` set to the machine user's login. Then the server role's change for the ledger (`ledger.db` into its
  own directory and group; the split itself is live), the first real weekly run only on Konrad's word
  (about $3.50), then `spheres_leads_pr: true`.
- [ ] Four open decisions on Lean statements (`research/lean-plan.md` §2): 23 (the name `complete`), 26 (the form of the statement on
  $\pi_1(\mathbb{P}^1)$), 27 (locators of `pi_1_0_of_s_2_1`), 31 (the characteristic map over ℂ and ℍ).
- [ ] Lean statements that say less than their item (`research/lean-weaker-statements.md`): the faithful statements that need no new notion
  ($\theta_5$, the 2-primary parts, the image of $J$).
- [ ] formal-conjectures (efforts `formal_conjectures_*`): contributing needs a Google CLA signed by Konrad and an issue first. Candidates: a referencing PR for `Millennium/Poincare.lean` (Behrens–Hill–Hopkins–Mahowald 2020, Isaksen–Wang–Xu 2023 as sources of `smooth_known_cases`); a new file for the Barratt–Mahowald exponents of odd spheres; the open stable stems as `@[question value]` items (ask on the #Formal-conjectures Zulip channel first whether they want value questions). Konrad talks to the maintainers of both first. Tau Ceti's roadmap job board could take "Toda's stable stems through 19, cell by cell" with atlas ids as the acceptance list.
- [ ] Papers to fetch by hand, which the sites refuse to a program: the local lists in `research/literature/` (from 2027-01-03 on, Konrad).
- [ ] Problem statuses from C-25/D-18, as entered unless Konrad says otherwise: `morel_rational_witt_cohomology_conjecture` is `proved` on DFJK's word (Morel's form uses Nisnevich cohomology of $S$, theirs Zariski cohomology of $S_\mathbb{Q}$; not compared); `smooth_models_of_motivic_spheres` is `partly` as of ADF v3 (2015), later work on their Conjecture 2.3.3 not searched. DFJK's introduction (p. 9) prints the Adams weight as $(n)$, Corollary 6.2 as $(i)$: an erratum entry only if wanted.
- [ ] The history (`web/content/essays/history.md`, `research/history-lens.md`): Konrad reads the reworked draft; sources still to get for it are listed in the lens.
- [ ] Konrad: the GitHub settings still missing on 2026-12-16: a ruleset on `main` (no force push, no
  deletion; no required checks), push protection for secrets, approval of fork workflows, SHA pinning for actions, the label `data`
  that the "Data" issue template sets, more topics. On already: secret scanning, Dependabot's security updates, private vulnerability reporting.
- [ ] Konrad: the announcement (where, when).
- [ ] Strike what will never be done in `research/site-wishes.md`.
- [ ] Five questions of the maintenance of December 2026, left open by Konrad on 2026-12-27, each with our recommendation:
  1. A command that deletes one submission, for a contributor who withdraws consent: yes, after v0.11.0.
  2. Handover: who is the second person that can run the atlas, and where a copy of the files that are only on Konrad's computer goes: one person
     tries the instructions once, and an encrypted copy is kept elsewhere.
  3. Rehearse "Go back" (`docs/MAINTENANCE.md`) once on the live site: yes, right after v0.11.0.
  4. Who may mark a citation as checked once others contribute: whoever has read the statement at its place, with their name in `docs/VERIFICATION.md`.
  5. The grid's data as JSON (`research/site-wishes.md`): no, since the grid would stay a fixed table whenever submissions are off.
- [ ] A question from the data below: whether the kernel-checked comparator statements of the 2026 resolution release change the rule of
  2026-12-07.

## M10 — Ready to show

- [ ] Preview images after an accepted contribution: the server rebuilds without a browser, so a changed low-index
  cell keeps the old card until `node web/og.mjs` runs here (`check.sh` then fails until it does).
- [ ] Preview images with the drawings (Konrad, 2026-12-23, for later): `web/og.mjs` draws a section's card with the area's drawing at full
  strength behind its name, for the ten areas of `web/lib/backdrops.mjs` and for Maps, whose drawing is still to be moved there; `/ext/` has no
  card of its own yet. The atlases keep their grids as cards. `--check` then has to notice a changed drawing too, and References and Ext change
  with the data: draw those from a fixed excerpt, or accept a redraw. The drawings were seen in Chromium on all ten pages, in
  Playwright's Firefox and WebKit on four, not on a Mac or an iPad.
- [ ] The grid map (SPEC §13.28), what is left: draw only the cells in view; the current view in the address. The
  static HTML table of the default view (in the atlas page since M10's page size, each value also as plain text)
  moves to its own page `/<atlas>/table/`, linked from the map, for readers without JavaScript and for language
  models, beside `atlas.json`.

### Faults

- [ ] The home page's data file (21 MB, 0.5 MB compressed) causes most of the 1.6 s in which a phone does not react (Google's test,
  2026-12-27): split it, so that the first view loads a small part. `JSON.parse` in the module was slower in a test.
- [ ] A page or essay on the classical Hurewicz theorem: a search for it leads to our $\mathbb{A}^1$ version. Needs a source read first.
- [ ] Four nearly empty Lean pages: fill them or merge them into `/lean/statements/` (`classical-spectra`, `c2-exceptional`, `c2-spin`, `etale`; 39 to 109 words).
- [ ] Mid-January 2027: look at Search Console again. On 2026-12-27: 24,495 impressions and 19 clicks in 24 days, 40 of the 127 stable stems in the
  index, 113 table pages shown 5,373 times without a click (new descriptions since then).
- [ ] Server repo (role `spheres`), not here: a redirect for `//about/` (answers 200), HSTS
  `includeSubDomains`, `security.txt`.

### Accessibility (Google's Modern Web Guidance at `64a6d70`, read 2026-12-21; the quick fixes are in)

- [ ] Grid map on touch: `touch-action: none` on a box up to 75 % of the viewport, so a swipe there never scrolls the page; a trade with
  panning (accessibility §5).
- [ ] Trusted Types (security): `require-trusted-types-for 'script'` with one policy for the few `innerHTML` sinks (`dom.js`, `cells.js`,
  `explorer.js`, `progress.js`), and a report endpoint; in the server repo and here.
- [ ] Smaller: the global `*` reset (`02-base.css`); the zoomed-out map shows status by
  colour alone (its key says which); five font preloads on grid pages (two or three advised); the labels of the concept map are 10 px high to
  the finger on a phone.
- [ ] A test with a real screen reader and a real phone: the badges' texts (`reach.js`), the open drawer, the hidden TeX marks (`u.tx`,
  `font-size: 0`), Windows' high contrast (so far only Chromium's emulation).

## M12 — Submissions

Done when readers can suggest a value and report a mistake, a moderator accepts it, and it reaches the site without a terminal.

- [ ] Write path, what is left: a report of a mistake and the Playwright smoke tried against the live origin; Konrad reviews the privacy text and the Impressum line (Claude API paragraph: Anthropic's DPA/SCC wording).
- [ ] "Validate" on `/mod` takes about a minute and 1 GB on the server (measured 2026-12-27 beside the service): find out where the time goes in `contrib.apply`. Not urgent.
- [ ] Later (Konrad, 2026-12-06: "we can later split keys, not now"): split the site build out of the unit that
  holds the deploy key (a malicious package in the locked set could push to the repo during a build); needs a
  change in `service/publish.py` and the role. Once the repository takes pull requests, before the first outside
  code pull request is merged: a merge runs its scripts and lockfiles in that unit. Until then no
  outside change to `scripts/`, `web/`, `service/`, `site/`, `.github/`, `pyproject.toml` or a lockfile is merged without reading every line.
- [ ] Switch on the mail to the moderator (`service/notify.py`), postponed to 2027-01-03 (Konrad, 2026-12-27). On the day: the
  app password into the server's vault, a test mail, then a test submission.
- [ ] CAPTCHA or similar for submissions once spam appears (Konrad: "at some point, not now").
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §14.3).

## M13 — Data, Lean, and the rest

Done when the data work Konrad can think of is done. Also here: what runs alongside (Lean, efforts, code).

### Data

Decided on 2026-12-08 (Konrad delegated the data items): what is unclear in a source is an `unclear` Dissent entry in
the atlas, not an item here.

- [ ] The 2026 resolution release (effort `resolution_lean_2026`, note `beyond_char_p_inverted_and_resolution_2026`):
  watch for the human-written preprints and an audit of the Lean definitions and axioms; then move the effort on from
  `announced` and look again for a source deriving integral characteristic-$p$ values from resolution. Checked
  2026-12-11: the release page still sits behind a bot check, no preprint on arXiv, no public record of a con-leche
  run on the GitHub mirror. Konrad to decide whether the kernel-checked comparator statements change the rule of
  2026-12-07.
- [ ] New literature: until the weekly stage of the leads pipeline runs, go through the daily leads by hand (read up to
  2026-12-27) and hand what is relevant to the literature campaign.
- [ ] Claims from `openai/math` (chromatic splitting, Curtis, Kervaire classes at 3, the Lean proofs on the 4-sphere): look now and then for a check by people outside OpenAI, then change the status. None found by 2026-12-27.
- [ ] A second check of our $d_2$, products and Massey products over the classical Steenrod algebra against Chua's data set (Zenodo 6329875), and of the $C_2$ tables against Ma's charts (Zenodo 15833252). Only if wanted.
- [ ] `stab_mspin_edge` holds here over every perfect field of characteristic not 2, but the cited Proposition 3.1.3 of Asok, Hoyois and Wendt is said to assume an infinite field (not read again): a source for finite fields, or the condition `infinite` in the rule.
- [ ] Five places with errors in arXiv 1811.03940, 1808.08385 and 2001.01758: compare the published versions, then enter them (`research/motivic-tasters-ideas.md` §2, not merged yet).
- [ ] `WeibelKBook` has no publisher in `data/atlas.yaml`.
- [ ] Baer 2026 (arXiv 2609.23984; SPEC §2.3.2), what is left: the groups behind the orders, where a source gives them (first the joint work with Balderrama, Belmont and Isaksen that the paper announces for the metastable groups).
- [ ] Mahowald 1967, Table 4.2: 69 cells of the stems 33 to 40 cite it as a second source. Left: the 2-primary parts of 6 cells of `near_stable_groups_stems_35_87` and the orders at $(20,35)$ and $(16,36)$ of `exact_orders_stems_34_50`, which it has too (`research/mahowald-ideas.md` §2.9);
  and whether cells that an older table prints should keep the mark "concluded here", which now belongs to the whole table.
- [ ] `f4_degree_23`: record in `docs/VERIFICATION.md` that a second instance of Claude went through the argument on 2026-12-27 and found no error; `/new-results/` says so already.
- [ ] $C_2$-unstable atlas: 79 cells of the window with $b\geq q\geq1$ are open, all with $p\geq4$ (`research/c2-unstable-splitting.md` §§23 and 24).
- [ ] Numerology (Konrad, 2026-12-06: a "why" for every number in the stable stems), what is left at 2 outside the image of J and the $\mu$ family: no reason is known to us for the generators $R$ (62), $Q_3$ (67), $x_{76,9}$ (76), $h_1h_4D_3$ (77) and $h_0^6h_4h_6$ (78), and only one for the order for $B_5+D_2'$ (66), $h_2h_4h_6$ (81) and $x_{87,7}$ (87); a bracket for $\theta_{4.5}$ (45); 85 and 86 wait for their generators.
- [ ] Generators (SPEC §13.52, §13.53), what is left: the unstable groups at 3 in the stems 80 to 92 below the stable range ($S^n$ with $2n\leq k$, where the groups are not known) and from stem 93 on, and at 2 in stem 33 from $S^{10}$ on, where the groups are not known; the stable stems 85, 86 and from 93 on, and 30 to 92 by our own computation; the motivic stems over ℂ from stem 41 on, and over ℝ from Milnor–Witt stem 4 on.
- [ ] $\pi_{29}(\operatorname{Sp}(3))$ at 2: the order is $2^5$ (`sp3_degree_29_two_part_order`, ours, needs a second reader and sources for the K-theory it uses); the group is open.
- [ ] Over ℝ (SPEC §13.58): Milnor–Witt degree 11 from stem 25 on needs a longer resolution.
- [ ] Frontier (`scripts/frontier.py`): the next cells of the list (the atlas-internal gaps of the first 32 are closed,
  2026-12-08; the negative stems over ℂ are in by Gheorghe–Isaksen, `gheorghe_isaksen_negative_stems`).
- [ ] Stable-range imports (M4): over ℝ Belmont–Isaksen, over 𝔽_q Wilson–Østvær. The range rule
  (`abh_p1_freudenthal_iso`) holds in characteristic 0; over 𝔽_q ABH hold only after inverting the characteristic
  (Remark 2), for which there is no rule yet.

Not doing (decided 2026-12-08): ℂ-motivic stems read off Isaksen–Wang–Xu's charts, and the $C_2$-stable rows $w=15,16$
read off Guillou–Isaksen's charts (the atlas transcribes tables; it does not read charts); a value for
$\W(\mathbb{F}_q)$ (it depends on $q\bmod4$; the note `witt_ring_of_finite_fields` gives both cases); "conditional
entries" as a task (one is added when a source proves something conditionally); the étale atlas's Galois weights
over finite fields until after v1.0.

### Research

- [ ] Reading list over all areas (`research/literature/reading-list-2026-12-23.md`, local): what to read further, to read for the first time and to obtain, each with what it would give. Next over ℝ: Ext over $A(2)$ with
  tables to compare (Emming, arXiv 2509.11266), beside our own computation. Its top says what has been read since.
- [ ] Motivic nilpotence (`research/motivic-nilpotence.md`): the question off the line $s=2w$ over fields other than $\mathbb{C}$.
- [ ] The groups acting on spheres, what is left (SPEC §13.34). In: $\operatorname{SO}(n)$ to degree 29 at 2 (Yang et al.; integrally to 25),
  SU(3) to degree 27 integrally and to 36 at 2, SU(4) and Sp(2) to 36 integrally. Open: (1) at 2, $\pi_{29}(\operatorname{SO}(n))$ for $7\leq n\leq14$, and $\pi_{28}(\operatorname{SO}(11))$ (one of two groups, entry `yang_2026_so_28_n11`); the odd parts are in.
  (2) $\operatorname{SO}(n)$ above degree 29: to degree 36 all groups in the range $i<2(n-1)$, $n\geq17$, are in (`mahowald_1967_so_metastable`, `so_metastable_stunted_projective`).
  The program of `research/stunted-projective-groups.md` can go on above degree 36 (the grid ends there): the orders of the rows to 29 of the table were compared, the extensions were not.
  (3) $\operatorname{SU}(n)$ beyond $\pi_{2n+9}$ and $\operatorname{Sp}(n)$ beyond $\pi_{4n+16}$. (4) Kachi 1968 (Shinshu), the proofs, Oda 1978 and Furukawa 1978 outside degree 26, the proofs were not read; Mimura–Toda 1970 confirms the components at $p\geq5$ of $G_2$ and $F_4$ (cited); its proof on p. 326 has a false step that does not touch Theorem 4.2 (Dissent `mimura_toda_1970_thm_4_2_spin_step`).
- [ ] The exceptional groups, what is left (SPEC §13.37). In: $G_2$, $F_4$ to degree 23 integrally ($\pi_{22}(F_4)=\mathbb{Z}/27$), the 2-primary parts of $E_6$, $E_7$, $E_8$ to degrees 22, 25, 28 (Kachi 1968),
  the 3-primary parts of $G_2$ to $E_8$ to degrees 36, 34, 34, 33, 36 (Kachi–Mimura 1999, base `three_primary`), the components at the primes $p\geq5$ of $F_4$ and $E_6$ to degrees 33 and 31 (Mimura–Toda 1970, base `p_geq_5`), at the primes $p\geq5$ of $E_7$ to degree 41 and $p\geq7$ of $E_8$ to degree 81 (bases `p_geq_5`, `p_geq_7`, `p_geq_11`). Open: the 2-primary parts of $\pi_{24}$, $\pi_{27}$ of $G_2$ (not stated in Yang et al.; degrees 25, 26 and 28 are in),
  everything of $F_4$ above 23 at 2 and at primes $\geq5$ above 33, integral groups of $E_6$ above 22 (the 2-primary parts stop there), of $E_7$ above 25 (2-primary part; at 3 in degree 26 and above 33) and of $E_8$ above 28 (2-primary part; at 5); the table of Kachi–Mimura prints 0 for $\pi_{11}(E_6:3)$,
  $\pi_{15}(E_6:3)$, entered as $\mathbb{Z}_3$ (erratum `kachi_mimura_1999_e6_degrees_11_15`; no finite summand, by the atlas's own argument from $E_6\simeq_{(3)}F_4\times B_2(9,17)$); $\pi_{26}(E_7:3)$ is "9 or 3" in the paper.
  Lean: all five groups are defined (`ExceptionalGroups.lean`), proved are only the groups of $G_2$ and $F_4$ in degrees 1 to 5, with the fibre sequence $\operatorname{SU}(3)\to G_2\to S^6$ and the action of $F_4$ on $\mathbb{OP}^2$ (that the stabilizer is $\operatorname{Spin}(9)$ is not proved); for $E_7$ and $E_8$ the identities behind the definitions (Yokota's Lemma 4.1.1, the Jacobi identity of $\mathfrak{e}_8^{\mathbb{C}}$) are proved, some further facts only checked numerically (`research/lean-plan.md` §2, D9). Not all of these maps are stated or proved yet
  ($G_2\to S^6$, $\operatorname{SU}(3)\to G_2$, $G_2\to\operatorname{SO}(7)$, $\operatorname{Spin}(9)\to F_4$).
- [ ] Homogeneous spaces (`research/homogeneous-spaces-plan.md`): programme 1 goes on with the second unstable sheaf of $\operatorname{Spin}_n$ and with $\operatorname{Sp}_{2m}$, $m\geq4$, below the weights of `research/motivic-groups-lower-weights.md`. Programmes 2 to 4 are not begun.
- [ ] The motivic groups (G7), what stays open after the atlases of SPEC §13.54 and §13.56: over fields without an algebraically closed subfield, the maps behind the first unstable sheaves of $\operatorname{Spin}_n$: $\GWsh^0_m\to\mathbf{I}^m$ or $\KM_m/2$ for odd $n$ (Wendt suspects $0$; it is $0$ for even $m\geq6$ in weights $b\geq m$ and for odd $m$ in weights $b\geq1$; for $m=8$ in weight $0$ it is not), and into $\KMW_m\oplus\KMW_{m+1}$ for even $n$; $\pi_6(E_6)$, how $\mathbf{H}^{4-b,5-b}$ is attached in $\pi_5(E_6)$, then $\pi_5(F_4)$; a second test at the prime 2, which `tests/test_real_points.py` cannot see; in Lean the statements stand, nearly all without a proof (`research/motivic-groups.md` §4);
  the misprint in Proposition 3.15 of Asok–Fasel (1204.4538v3), once the journal version is compared. On the $C_2$ floor (§13.57): the stable $\operatorname{Sp}$ and $\operatorname{Spin}$ in positive weight, $\pi_{1+2\sigma}$ of the exceptional groups, both without a source; in Lean, $\operatorname{Spin}(n)$, the exceptional groups and the maps.
  J from $\operatorname{SO}(n)$ is from memory, not to be entered. After our own values (§13.60): a form in the schema for a value known by its layers and for a splitting with localized summands; a source for the
  Adem relations of the motivic Steenrod algebra at odd primes, so that the tables away from small primes can be `citation_checked`.
- [ ] Pages for the steps of a computation (`research/ext-and-spectra-plan.md` §5). In: Ext classical, over $\mathbb{C}$, $\mathbb{R}$ and $C_2$.
  Open: P6 from stem 31 on and P8 ($BP_*BP$). In Lean over $\mathbb{C}$:
  the weight grading of the statement (it is the ungraded module), and the products $h_i\cdot$ in Lean.
- [ ] The motivic spectra $kgl$ and $kq$ (SPEC §13.62; `research/ext-and-spectra-plan.md` §7, W7 and W8): sources for the open cells, that is kgl in negative weights, kq over ℝ and in odd weights over $\mathbb{F}_q$; a source for $KSp$ of finite fields with the 2-complete identification. Rows or pages for the covers of $KQ$ (K3) wait for Konrad. Elements over ℂ and in the stems 61 to 90: §6 there, W9 and W10.
- [ ] `/new-results/`, what nobody has read a second time: the corrections of 2026-12-27 to the page (`3d5db638`) and the comparison with Mahowald's Table 4.2, on which its counts depend; the readings of the stable stems 84, 90, 91, 92 and 97; $\pi_{65}(S^9)$ at 3 (`toda_pi_65_s_9_three_primary`). Of the work of 2026-12-27, without a second reader: `sp3_degree_29_two_part_order` (unverified), `metastable_groups_by_splitting`, the stems 31 to 40 over $\mathbb{C}$, the generators over $\mathbb{R}$, $\mathbf{kq}$ and $\mathbf{kgl}$.
- [ ] Bounds for the stems 91 to 177 (`research/stem-bounds.md`): a second reading of the 24 products in §6 there. The arguments of §6 there, for the stems 94 to 96, 102, 103, 105 and 106, are read by other instances of Claude only, not refereed.
- [ ] The stems 99 to 127 one by one, from the data set of Lin, Wang and Xu (ranges: `/ext/large/#ranges`): in
  104 and 123 one factor 2 of the order, each one differential (`research/stems-beyond-90.md`, "One open factor 2"). Settle them, and for the 3-primary part beyond stem 106 (upper bounds to stem 158: `research/odd-primes.md` §3, shown on `/ext/odd/3/`). The tables of `/ext/odd/` are from runs of up to 11 minutes (`data/ext/README.md`); the runs of an hour and 32 GB per prime are to be done when the machine is free. Open there for Konrad (§4): Table A3.5 to stem 1000 as entries, two entries for `/corrections/`, publishing `oddnov`.
- [ ] The push for new stems, `research/stems-push.md`: 85, 86, 93, 94, 96, 102, 105, 108, 109 and 110 are in the atlas as concluded here, 101 too, and orders with short lists at 2 in 95 and 98 (ours, unrefereed; the weak points are in §§10 to 23). Open: the group in 95; in 98 three differentials of the complex CW_sigma_nu_eta (§21); in 106 the order; 104 (§6); whether $h_1x_{113,9}$ is permanent, for 113 and 114 (§22); stem 273 at 3 (§7);
  for stem 96 a proof of $d_8(x_{97,7}[0])=x_{96,15}[0]$ in the cofibre of 2 that does not use the cofibre of τ (§17); for stem 101 a second proof of $d_4(z)$ (§14, weak point a); for §18 a second program for the four entries of $C\tau$ and for the ones the lower ends in 127 and 128 use.
- [ ] From Ext to the stems by rules (`research/stems-procedure.md` §7, rows 3 to 5): for the full Leibniz rule, which is built (§11), a second reading, a table of all classical $d_2$ and products on the cofibres of 2, η and ν; Moss's theorem with its crossing hypothesis checked from the ledger, the length of the differential on $Q_2$ in stem 57 by an argument of our own, differentials from hidden extensions in $C\tau$,
  extensions as facts that rule E reads (`research/tau-extensions.md` §7), what the extensions beyond stem 90 say about the stems. In the cofibres of 2 and $\nu$ modulo $\tau$, 159 and 161 classes are checked for differentials only to page 14 (`research/hidden-extensions.md` §5). The arguments have been read by a second instance of Claude, not by a person who knows the subject.
- [ ] Unstable groups in the stems 51 to 89, 13 to 18 below the stable range (`research/unstable-groups-plan.md` §16): 23 groups with a list of candidates, 84 open; a second source for the groups with $s-n\ge17$.
- [ ] Unstable groups in the stems 33 to 50 (`research/unstable-groups-plan.md`): from the published orders to the groups, 122 of them outside the metastable range. In the atlas are the groups of §7, §8, §10, §13 to §15, §17 and §19. Open: 116 groups, among them $(18,40)$ with two candidates. A second reader for $(10,43)$; of the 104 differentials decided by hand, 99 agree with a second program, which cannot prove them, and 53 groups rest on them. After new 2-primary groups in the stems 43 to 50: `scripts/tables/integral_unstable.py --write`.
- [ ] Unstable groups in the stems 51 to 89 (`research/unstable-groups-plan.md` §9): whether the stable classes $h_2h_4h_6$ (81), $gh_6+h_2e_2$ (83), $h_1f_2$ (85) and $h_1^2c_3$ (87) lift to the spheres with $s-n\leq12$; a second source for $\theta_5$ on $S^{55}$ and $S^{56}$.
- [ ] A fast program of our own that reproduces Baer's data for the unstable Adams spectral sequence (Konrad, 2026-12-27; the goal behind it is in `docs/DECISIONS.md`, "Data and sources"): $E_2$ for all spheres to $s+f=76$, the maps $E$, $H$, $P$, the compositions, and the differentials $d_2$ to $d_8$. So far we have a Python script for $E_2$ to $s+f=27$ (`scripts/tables/unstable_ext.py`); the scripts `scripts/stems/unstable_*.py` start from his pages. His differentials use stable ones, for which we use published data too.
- [ ] More spectral sequence computations, for later (Konrad, 2026-12-26), by what they would give; every long run is to be asked for:
  1. *mmf over ℂ*: Ext over $A(2)$ and the map to it from the sphere, for the differentials and extensions that Isaksen, Wang and Xu get by comparison with mmf (`research/stems-procedure.md` §2, row 5; `research/several-spectra-plan.md` §4, stage 5). Small runs; first the error at which `ext_motivic.py` stops over $A(2)$ at $t=140$ (`research/tau-multiples.md` §8).
  2. *`cmot` beyond stem + filtration 280*: needs a new format of the save file, and an option to open it read-only for the tables.
  3. *Ext over ℝ* beyond stem + filtration 45, for Milnor–Witt degree 11 from stem 25 on (the item on ℝ above). Probably needs `cmot` over ℝ instead of the Python script.
  4. *The prime 3* from stem 261 to about 400: `oddnov`, about an hour and up to 32 GB (`research/odd-primes.md`). $E_2$ only; the differentials are the bottleneck.
- [ ] What stays undecided from the works of single authors: the first table of each `research/*-ideas.md`. Fourteen ideas of 2026-12-27 are built on a branch, to be merged after v0.11.0.
- [ ] Weak chromatic splitting: read the two inputs of Beaudry and Schlank that we took as given, Nave (powers of $\beta_1$ at height $p-1$) and Henn, Karamanov and Mahowald 2013. Low priority.
- [ ] The general engine for several spectra (`research/several-spectra-plan.md`): stages 0 to 3 built, the engine is the reference; of stage 4 the cofibre of σ is computed and left out of the standard run for now (§12). The rest waits for Konrad.

### Lean

- [ ] Conditional theorems (`research/conditional-stems.md` §26): remove the hypotheses of `UnstableStems.lean` that follow from others (`two_nu'`, `P₃₂`) or should follow from `HopfSplitting.lean` (`ν_span`, `ν_free`), and find a source for $[\iota_5,\iota_5]\neq0$ that does not use $\pi_{10}(S^6)=0$.
- [ ] Conditional theorems, later and only if wanted: the unstable groups in the stems 33 to 50, with inputs written by a program (§26), and one general rule for extensions at 3 (`research/conditional-stems-plan.md`, package G).
- [ ] The items without a statement, the open proofs and the open points of single files: `research/lean-plan.md` §3.
- [ ] Statements, packages 4 to 11 of `research/lean-missing-statements.md` (Konrad says when to go on). With them: the punctured plane as $S^{3,2}$ (`PiZigzag`), a first step to `eval_msl_2_iso` and `eval_msp_2_iso`; and that a map of motivic spaces induces the same map on the sheaves of groups and of sets (`motivicPiGrpMap`, `motivicPiSetMap`).
- [ ] The Steinberg relation (`research/steinberg-relation.md` §4), from `MotSpaceFtOn.steinbergRelation`: that the suspended Steinberg map is null, and $[a][1-a]=0$ in $\pi_1$ of a fibrant replacement of $S^1\wedge\mathbb{G}_m\wedge\mathbb{G}_m$.
- [ ] Ideas from the Lean library of `openai/math` (Konrad, 2026-12-27): read it for statements and routes, as with the Stacks project; copy nothing, no dependency (Lean 4.34.1, dense code far from mathlib's style). Looked through on
  2026-12-27 at `0364b3e0`, by file names and statements only; nothing built. Worth reading, in this order, each time after a look at what TauCeti has by then:
  1. $\pi_n(K)\cong\pi_n(\mathrm{Sing}|K|)$ for a Kan complex $K$, which V6 and the first route to stability need (`research/lean-plan.md` §3.6). In `lean/OAI/CategoryTheory/Thomason/Simplicial/`: a map from the realization of the
     nerve of a finite poset to $|K|$ is homotopic to a simplicial one, and two simplicial ones are homotopic if their realizations are (`SubcomplexFaceLifting.lean`); the unit $K\to\mathrm{Sing}|K|$ for finite cubical models and contractible
     realizations, and the reduction of the general case to Kan complexes (`FinitePosetCoordinates.lean`, `SubdivisionFaceImages.lean`, `SingularCounitSurjectivity.lean`). The theorem for every Kan complex was not found there. First step: write
     down the route from these pieces to it, and compare with TauCeti's `SimplicialSet/KanComplex/`.
  2. Only when the task comes up: the homotopy fibre of a realized Kan fibration (`KanSimplexContinuousFibers.lean`, over simplices and cubes) for a simplicial `IsFiberSequence`; $\mathrm{Ex}^\infty$ as a fibrant replacement
     (`AlgebraicTopology/SimplicialSet/KanQuillen.lean`).
  By file names there is nothing on the suspension theorem, Blakers–Massey, the Hopf invariant, Milnor K-theory or motivic spaces; `Hurewicz.lean` is only the case of an acyclic space.
- [ ] Prove in Lean that our $\mathbf{I}^n$ (the image of $\eta^{n+1}$ in $\mathbf{W}$, C23) is $\mathbf{K}^{MW}_n/h$ for $n\geq1$ (Konrad, 2026-12-27). $n=1$ first; $n\geq2$ rests on the Milnor conjecture. The sources: `research/lean-plan.md` §3.2.

### Code and CI

- [ ] Sphere stories (second step): a Lean statement for "S⁷ ≃ the unit octonions" (and S³ ≃ unit quaternions, S¹ ≃ unit
  complex numbers) as a `formalization_target`; more stories (S⁶: almost complex structure from the octonions, Borel–Serre, and the open question
  of a complex structure, no source in the library yet; S⁵ = SU(3)/SU(2); S⁹ and others only with a source worth
  citing; other constructions of S³ and S⁷); a checklist of which spheres have a story, and a build warning for classical sphere pages
  without one; stories on the motivic and C₂ sphere pages (`about` with a target already validates, the paged pages do not
  render it yet); the two unverified notes (S¹, S⁷) wait for the Hopf-fibration and Hopf-construction passages; an
  octonion reference (Baez, "The octonions") is not in the library.
- [ ] Schema, with M9: let a `proved` item carry bounds without a value, so the image of J's summand family is
  `proved` instead of an open item labelled "bound only" (and the other 14 items labelled so).
- [ ] SPEC §15 M9: derivations as Lean certificates, with the engine (`model.candidates`, `resolve`, transport) moved from the plain data onto `scripts/atlas/domain.py`;
  `tests/test_model_properties.py` says what it has to do afterwards.
- [ ] Efforts (SPEC §13.17): refresh the open pull requests now and then; `resolution_lean_2026` stays partly unconfirmed until there is an audit.
- [ ] Computational roadmap (named on the about page, not started): mark which items rest on a machine computation
  (minimal resolutions, Ext, computer-found differentials) and which on deduction alone, and which programs could
  produce certificates for them; then a page beside `/lean/`.
- [ ] For later (Konrad, 2026-12-26): a daily run of `scripts/tauceti_pin.py` that only reports what is new in TauCeti. Until then it is run on request.
- [ ] If Lean pushes stay above 5 minutes: toolchain, TauCeti and mathlib side by side in place of lean-action.
- [ ] The JavaScript files are formatted by no tool: format them once, when few branches are open, then check it in `check.sh`.

### Ideas, undecided (study of 2026-12-23)

- [ ] `v1.0.0` as a promise: addresses and cell names stay, a changed value leaves a dated trace, the data files of each release can be downloaded. This would not need the DOI; Konrad decides what the number means.
- [ ] A field `covers` on a citation (the ranges are in prose now), so that a cell shows the one locator that applies.
- [ ] The filter by technique: one label per table, or drop the filter. On 2026-12-23, 996 of 7,653 values of the classical unstable atlas had a label and none of the 1,918 of the group atlases.
- [ ] The étale atlas into the classical one: 300 of its 332 values were the classical ones carried over by completion (2026-12-23).
- [ ] Marks "seen by $KO$" and "seen by $tmf$" on the stable stems (the unit maps are in `classical_spectra`); K, KQ and KW of the atlas's bases as one table; $\Theta_n$ from the stems, the image of $J$ and the Kervaire invariant.

### The proof paper (paused)

- [ ] Resume the draft in `paper/` when Konrad says so; first question: what would make it useful for human readers. What is open is in `paper/README.md`.

## Release 0.11.0 (soon; the tag waits for Konrad)

- [ ] Before the tag, which needs Konrad's explicit command: the versions, the entry on `/news/` (a local draft exists), and the numbers in it checked again.
- [ ] The entry on `/news/` thanks Alon Amit, with Claude (Konrad, 2026-12-27; he agreed). Draft: "Our thanks to Alon Amit, who pointed us to the papers of Thomeier and Toda on the unstable groups. With
  Claude, he compared our groups with his own data: all 910 of our 3-primary groups up to stem 79, and 265 groups and 57 orders near the stable range in the stems 34 to 89. No difference was found."
  If his Lean proof of `bernoulli_denominators` is in by then, name it too.

## M14 — `v1.0.0`, with a DOI (after M13)

Done when the repository is linked to Zenodo, the tag is out and the release is announced.

- [ ] A copy anyone can keep (Konrad, 2026-12-06), so the atlas stays citable if the site goes away: per release a zip
  of the built site that any static server serves (relative links, so it works from a subfolder; footer "archived copy
  of vX.Y.Z, commit …"; canonicals to the original), one A4 PDF per page and each atlas grid as a PDF on a page size
  computed from the grid (Playwright, locally like the preview images; attached to the release, not committed); all of
  it in the Zenodo record beside `atlas.json` and the `/data/` files. A page "Keep a copy" (linked from About and the footer): unzip and
  serve, or clone, `uv sync`, build and run `service.dev` as an editable edition. The built site is about 580 MB without the
  compressed copies, its largest page 1.6 MB (2026-12-27; the build stops above 2 MB).

## Postponed indefinitely (Konrad, 2026-12-21)

Not to be started or offered until Konrad brings one up again.

- [ ] One short mail to each author of an open Dissent entry (question 31).
- [ ] Konrad: link the repository to Zenodo (before: `.zenodo.json`, a dataset, CC BY 4.0 for the data and Apache 2.0 for the code, or the
  decision that `CITATION.cff` is enough); then publish `v1.0.0` as a GitHub release (Zenodo archives releases, not bare tags); the concept DOI
  goes into README, `CITATION.cff` and the about page; the first entry of `/news/` loses "not yet released".
- [ ] Dissent entries that rest on the atlas's own argument (Yiğit 2021; Asok–Wickelgren–Williams Conj. 5.2.10; Bachmann 2021
  Example 1.2; Ormsby–Østvær §8.10; Toda 2003 at $(9,56)$): whether to tell the authors.
