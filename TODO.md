# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`, decisions to `docs/DECISIONS.md`; the steps of a release are in
`docs/MAINTENANCE.md`. Open work in Lean is in `research/lean-plan.md` §3, wishes for the site in `research/site-wishes.md`.
After Konrad's list, the sections follow the order of work: M10 (the site), M12 (submissions), M13 (data, as much as possible), M14 (`v1.0.0`, DOI).

## For Konrad: decisions, and what only he can do

- [ ] The logo improved by a diffusion model (Konrad), from the SVG; then redraw the raster icons from it
  (`web/icons.mjs`). No diffusion model is installed here: a model download needs Konrad's approval.
- [ ] Search Console: "Request indexing" for the stems 1, 2 and 7, `/classical-unstable/s/1/`, `/c2-spin/`, `/c2-sp/` and `/c2-exceptional/`, which were not in the index on 2026-12-31 (about ten requests a day are allowed).
  Look at the numbers again in mid-January 2027. On 2026-12-27: 24,495 impressions and 19 clicks in 24 days, 40 of the 127 stable stems in the index, 113 table pages shown 5,373 times without a click (new descriptions since then).
- [ ] Konrad: links to the atlas: Wikidata; the nLab pages on stable and motivic homotopy groups of spheres,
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
- [ ] Decisions before `v1.0.0`, where `docs/DECISIONS.md` contradicts itself, the SPEC or the code:
  1. What does `v1.0.0` promise (section "Ideas, undecided")?
  2. The lines marked *(implementation)* there: confirm or change.
- [ ] Lean statements that say less than their item (`research/lean-weaker-statements.md`): the faithful statements that need no new notion
  ($\theta_5$, the 2-primary parts, the image of $J$).
- [ ] formal-conjectures (efforts `formal_conjectures_*`): contributing needs a Google CLA signed by Konrad and an issue first. Candidates: a referencing PR for `Millennium/Poincare.lean` (Behrens–Hill–Hopkins–Mahowald 2020, Isaksen–Wang–Xu 2023 as sources of `smooth_known_cases`); a new file for the Barratt–Mahowald exponents of odd spheres; the open stable stems as `@[question value]` items (ask on the #Formal-conjectures Zulip channel first whether they want value questions). Konrad talks to the maintainers of both first. Tau Ceti's roadmap job board could take "Toda's stable stems through 19, cell by cell" with atlas ids as the acceptance list.
- [ ] Papers to fetch by hand, which the sites refuse to a program: the local lists in `research/literature/` (from 2027-01-03 on, Konrad).
- [ ] Problem statuses from C-25/D-18, as entered unless Konrad says otherwise: `morel_rational_witt_cohomology_conjecture` is `proved` on DFJK's word (Morel's form uses Nisnevich cohomology of $S$, theirs Zariski cohomology of $S_\mathbb{Q}$; not compared); `smooth_models_of_motivic_spheres` is `partly` as of ADF v3 (2015), later work on their Conjecture 2.3.3 not searched. DFJK's introduction (p. 9) prints the Adams weight as $(n)$, Corollary 6.2 as $(i)$: an erratum entry only if wanted.
- [ ] The history (`web/content/essays/history.md`, `research/history-lens.md`): Konrad reads the reworked draft; sources still to get for it are listed in the lens.
- [ ] Konrad: the announcement (where, when).
- [ ] Strike what will never be done in `research/site-wishes.md`.
- [ ] Three questions of the maintenance of December 2026, left open by Konrad on 2026-12-27, each with our recommendation:
  1. Handover: who is the second person that can run the atlas, and where a copy of the files that are only on Konrad's computer goes: one person
     tries the instructions once, and an encrypted copy is kept elsewhere.
  2. Who may mark a citation as checked once others contribute: whoever has read the statement at its place, with their name in `docs/VERIFICATION.md`.
  3. The grid's data as JSON (`research/site-wishes.md`): no, since the grid would stay a fixed table whenever submissions are off.

## M10 — Ready to show

- [ ] Preview images after an accepted contribution: the server rebuilds without a browser, so a changed low-index
  cell keeps the old card until `node web/og.mjs` runs here (`check.sh` then fails until it does).
- [ ] Preview images with the drawings (Konrad, 2026-12-23, for later): `web/og.mjs` draws a section's card with the area's drawing at full
  strength behind its name, for the ten areas of `web/lib/backdrops.mjs` and for Maps, whose drawing is still to be moved there; `/ext/` has no
  card of its own yet. The atlases keep their grids as cards. `--check` then has to notice a changed drawing too, and References and Ext change
  with the data: draw those from a fixed excerpt, or accept a redraw. The drawings were seen in Chromium on all ten pages, in
  Playwright's Firefox and WebKit on four, not on a Mac or an iPad.
- [ ] The grid map (SPEC §9.10), what is left: draw only the cells in view; the current view in the address. The
  static HTML table of the default view (in the atlas page since M10's page size, each value also as plain text)
  moves to its own page `/<atlas>/table/`, linked from the map, for readers without JavaScript and for language
  models, beside `atlas.json`.

### Accessibility (Google's Modern Web Guidance at `64a6d70`, read 2026-12-21; the quick fixes are in)

- [ ] A test with a real screen reader and a real phone: the badges' texts (`reach.js`), the open drawer, the hidden TeX marks (`u.tx`,
  `font-size: 0`), Windows' high contrast (so far only Chromium's emulation).
- [ ] Text still moves when the text font arrives, at the widths where one line break differs from the reader's system font:
  layout shift above 0.1 on the motivic stable grid at 390 px (0.18) and 768 px (0.105), a stem page at 768 px (0.19) and
  the unstable classical grid at 360 px (0.12). A local fallback face scaled to Noto Sans made it worse on a machine whose
  system font is Noto Sans; try on Windows and Android before deciding.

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
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §11.3).

## M13 — Data, Lean, and the rest

Done when the data work Konrad can think of is done. Also here: what runs alongside (Lean, efforts, code).

Decided on 2026-12-08 (Konrad delegated the data items): what is unclear in a source is an `unclear` Dissent entry in
the atlas, not an item here.

Not doing (decided 2026-12-08): ℂ-motivic stems read off Isaksen–Wang–Xu's charts, and the $C_2$-stable rows $w=15,16$
read off Guillou–Isaksen's charts (the atlas transcribes tables; it does not read charts); a value for
$\W(\mathbb{F}_q)$ (it depends on $q\bmod4$; the note `witt_ring_of_finite_fields` gives both cases); "conditional
entries" as a task (one is added when a source proves something conditionally); the étale atlas's Galois weights
over finite fields until after v1.0.

### Sources and corrections

- [ ] The 2026 resolution project (effort `resolution_lean_2026`) counts as true as far as its Lean statements go (SPEC §5.4): look
  for a source that derives integral characteristic-$p$ values from resolution; none found by 2026-12-11. The note
  `beyond_char_p_inverted_and_resolution_2026` stays `unverified` until its text is compared with its sources again.
- [ ] New literature: until the weekly stage of the leads pipeline runs, go through the daily leads by hand (read up to
  2026-12-28) and hand what is relevant to the literature campaign.
- [ ] Claims from `openai/math` (chromatic splitting, Curtis, Kervaire classes at 3, the Lean proofs on the 4-sphere): look now and then for a check by people outside OpenAI, then change the status. None found by 2026-12-27.
- [ ] A second check of our $d_2$, products and Massey products over the classical Steenrod algebra against Chua's data set (Zenodo 6329875), and of the $C_2$ tables against Ma's charts (Zenodo 15833252). Only if wanted.
- [ ] Reading list over all areas (`research/literature/reading-list-2026-12-23.md`, local): what to read further, to read for the first time and to obtain, each with what it would give. Its top says what has been read since.
- [ ] zbMATH reviews (lists A to H read through on 2026-12-29; local `research/literature/zbmath/`): read the papers they moved up, at
  the top of `research/literature/reading-list-2026-12-23.md`. When papers join the lists, run `zbmath/extra.py`, then `zbmath/report.py`,
  and read the new reviews. Reviews come only from `api.zbmath.org`; MathSciNet shuts out Claude.
- [ ] What stays undecided from the works of single authors: the first table of each `research/*-ideas.md`.

### Stable stems

- [ ] The push for new stems, `proofs/stems-push.md`: 85, 86, 93, 94, 96, 102, 105, 108, 109 and 110 are in the atlas as concluded here, 101 too, and orders with short lists at 2 in 95 and 98 (ours, unrefereed; the weak points are in §§10 to 23). Open: the group in 95 (two candidates; open is whether $\nu\theta_4\theta_5=0$, [`proofs/stem-95-two-groups.md`](proofs/stem-95-two-groups.md) §5; what is left of it is one $d_5$ in the cofibre of η and two places in filtration 16 or more, [`research/stem-95-matric-bracket.md`](research/stem-95-matric-bracket.md) §4; the engine does not decide the $d_5$, and $\mathbb{RP}^\infty$ is not worth building, [`research/stem-95-kahn-priddy.md`](research/stem-95-kahn-priddy.md) §8; Real bordism cannot see it, [`research/stem-95-real-bordism.md`](research/stem-95-real-bordism.md); missing is a relation in homotopy, for example the value of $\nu_4\,y$ with $y\in\langle\sigma,2\sigma,\theta_5\rangle$, which is $4c$, §6.1 of the first note); in 98 three differentials of the complex CW_sigma_nu_eta (§21; what each needs: §27, not read a second time); in 106 the order; 104 (§6); whether $h_1x_{113,9}$ is permanent, for 113 and 114 (§22); stem 273 at 3 (§7). The engine alone settles none of these (§24): they need a complex it does not have, first CW_sigma_nu_eta, or an argument in homotopy;
  for stem 96 a proof of $d_8(x_{97,7}[0])=x_{96,15}[0]$ in the cofibre of 2 that does not use the cofibre of τ (§17); for stem 101 a second proof of $d_4(z)$ (§14, weak point a); for §18 a second program for the four entries of $C\tau$ and for the ones the lower ends in 127 and 128 use.
- [ ] The stems 99 to 127 one by one, from the data set of Lin, Wang and Xu (ranges: `/ext/large/#ranges`): in
  104 and 123 one factor 2 of the order, each one differential (`research/stems-beyond-90.md`, "One open factor 2"). Settle them, and for the 3-primary part beyond stem 106 (upper bounds to stem 158: `proofs/odd-primes.md` §3, shown on `/ext/odd/3/`). The tables of `/ext/odd/` are from runs of up to 28 minutes (`data/ext/README.md`); longer ones at the primes 5 to 13 are to be asked for. Open there for Konrad (§4): Table A3.5 to stem 1000 as entries, two entries for `/corrections/`, publishing `oddnov`.
- [ ] Bounds for the stems 91 to 177 (`proofs/stem-bounds.md`): stem 166 is the weakest, its bound rests on a count without a margin. The arguments of §6 there are read by other instances of Claude only, not refereed.
- [ ] From Ext to the stems by rules (`research/stems-procedure.md` §7, rows 3 to 5): for the full Leibniz rule, which is built (§11), a second reading, and the same rule on the cofibres of 2, η and ν; Moss's theorem: its hypotheses on differentials and the Massey products are checked by program (§13), its condition from hidden extensions too (55 of 76 brackets hold, 20 are open, one fails as its lemma intends); not yet these 20, fourfold products on $E_3$ and later, and the hypotheses beyond stem 95; no source that we read states a fourfold version over $\mathbb{C}$; for two brackets of Isaksen, Wang and Xu a differential crosses (§13: open is whether an element detected by $h_0h_2G_0$ times $\eta_4$ can be detected by $\tau Mh_0g^2$; the published text is not compared); the length of the differential on $Q_2$ in stem 57 by an argument of our own, differentials from hidden extensions in $C\tau$,
  extensions as facts that rule E reads (`proofs/tau-extensions.md` §7), what the extensions beyond stem 90 say about the stems. In the cofibres of 2 and $\nu$ modulo $\tau$, 159 and 161 classes are checked for differentials only to page 14 (`proofs/hidden-extensions.md` §5). The arguments have been read by a second instance of Claude, not by a person who knows the subject.
- [ ] Generators (SPEC §6.4, §6.5), what is left: the unstable groups at 3 in the stems 80 to 92 below the stable range ($S^n$ with $2n\leq k$, where the groups are not known) and from stem 93 on, and at 2 in stem 33 from $S^{10}$ on, where the groups are not known; the stable stems 85, 86 and from 93 on, and 30 to 92 by our own computation; the motivic stems over ℂ from stem 41 on above the line $2w\leq s+2$ (the atlas has no groups there; a generator table needs the last page over ℂ), and over ℝ from Milnor–Witt stem 4 on.
- [ ] Numerology (Konrad, 2026-12-06: a "why" for every number in the stable stems), what is left at 2 outside the image of J and the $\mu$ family: no reason is known to us for the generators $R$ (62), $Q_3$ (67), $x_{76,9}$ (76), $h_1h_4D_3$ (77) and $h_0^6h_4h_6$ (78), and only one for the order for $B_5+D_2'$ (66), $h_2h_4h_6$ (81) and $x_{87,7}$ (87); a bracket for $\theta_{4.5}$ (45). Threefold Massey products and the cofibre sequences of Lin, Wang and Xu are searched (`proofs/unexplained-generators.md`); not searched are fourfold and matric products and power operations. 85 and 86 wait for their generators.

### Unstable groups of spheres

- [ ] A fast program of our own that reproduces Baer's data for the unstable Adams spectral sequence (Konrad, 2026-12-27; the goal behind it is in `docs/DECISIONS.md` §1). `programs/unadams` gives $E_2$ with its maps and the differentials $d_2$ to $d_8$ for all spheres to $s+f=76$, and no value of Baer's is needed any more for the 37 groups, 22 orders and 11 differentials that were open (`proofs/unstable-groups.md` §§21, 22 and 28). Open (§§28, 29): the stable differentials, which are those of Lin, Wang and Xu, and two stable extensions of Isaksen, Wang and Xu; the $d_4$ on $(14,46,5)$, that is one Whitehead product in $\pi_{58}(S^{13})$, on which the orders of $(14,45)$ and $(14,46)$ rest (§30); $d_r$ on $(14,46,5)$; places with more than 8 classes, none in the stems to 51; the arguments of §§14 to 17 are transferred by an isomorphism and not written again in our bases.
- [ ] Unstable groups in the stems 33 to 50 (`proofs/unstable-groups.md`): from the published orders to the groups, 122 of them outside the metastable range. In the atlas are the groups of §7, §8, §10, §13 to §15, §17, §19, §20 and §26. Open: 105 cells, listed with orders and candidates in §26: in 54 only extensions by 2, in 51 a differential. Among them $(18,40)$ with two candidates and five questions about $\pi^s_*(P_n)$ alone (§20). Not proved by hand: one extension of $(25,42)$. The Leibniz rule for unstable compositions is read with its proof (§25); not read is that its pairing is at $p=2$ the composition we compute (Bousfield and Kan, Trans. AMS 177, 1973), and the published version is not compared. Of the 104 differentials decided by hand, 99 agree with a second program, which cannot prove them; it confirms 53 groups only when it is given them. After new 2-primary groups in the stems 43 to 50: `scripts/tables/integral_unstable.py --write`.
- [ ] Unstable groups in the stems 51 to 89, 13 to 18 below the stable range (`proofs/unstable-groups.md` §16): 23 groups with a list of candidates, 84 open; a second source for the groups with $s-n\ge17$.
- [ ] Baer 2026 (arXiv 2609.23984; SPEC §3.5), what is left: the groups behind the orders, where a source gives them (first the joint work with Balderrama, Belmont and Isaksen that the paper announces for the metastable groups).

### Groups acting on spheres, homogeneous spaces

- [ ] The motivic groups (G7), what stays open after the atlases of SPEC §2.13 and §2.14: over fields without an algebraically closed subfield, the maps behind the first unstable sheaves of $\operatorname{Spin}_n$: $\GWsh^0_m\to\mathbf{I}^m$ or $\KM_m/2$ for odd $n$ (Wendt suspects $0$; it is $0$ for even $m\geq6$ in weights $b\geq m$ and for odd $m$ in weights $b\geq1$; for $m=8$ in weight $0$ it is not), and into $\KMW_m\oplus\KMW_{m+1}$ for even $n$, and in low weights whether the extensions by $\GWsh$ split (the list: `proofs/motivic-groups-spin.md` §7 (vi)); $\pi_6(E_6)$ in weight 0, $\pi_7(E_6)$ and $\pi_6(F_4)$, which need the third stable stem; a second test at the prime 2, which `tests/test_real_points.py` cannot see; in Lean the statements stand, nearly all without a proof (`research/motivic-groups.md` §4);
  the misprint in Proposition 3.15 of Asok–Fasel (1204.4538v3), once the journal version is compared. On the $C_2$ floor (§2.15): the stable $\operatorname{Sp}$ and $\operatorname{Spin}$ in positive weight, $\pi_{1+2\sigma}$ of the exceptional groups, both without a source; in Lean, $\operatorname{Spin}(n)$, the exceptional groups and the maps.
  J from $\operatorname{SO}(n)$ is from memory, not to be entered. After our own values (§5.7): a form in the schema for a value known by its layers and for a splitting with localized summands; a source for the
  Adem relations of the motivic Steenrod algebra at odd primes, so that the tables away from small primes can be `citation_checked`.
- [ ] Homogeneous spaces (`research/homogeneous-spaces-plan.md`): programme 1 goes on with the third unstable sheaf of $\operatorname{Spin}_n$ at the prime 2. Programme 2: the cells of $\mathbb{OP}^2$ in characteristic 0 and its attaching map, the Hopf map, are done (`proofs/motivic-op2-cells.md`); how it is glued is proved in Lean over any base (`Theory/Motivic/OctonionicPlaneCells.lean`), and that the pieces are motivic spheres (`OctonionicPlaneSpheres.lean`), and that the attaching map is the Hopf map (`OctonionicHopf.lean`); and that the plane is the quotient of the automorphisms of the split Albert algebra by the stabilizer of a point (`OctonionicPlaneSheaf.lean`); and that the stabilizer is $\operatorname{Spin}_9$ (`SpinNineGroup.lean`), the one of the atlas (`SpinNineAtlas.lean`); and that the group of these automorphisms is the atlas's `f4Functor` (`AlbertChevalley.lean`); open there: that the fibres of this smooth group scheme are connected, and the fibre sequence ([`research/lean-octonionic-plane-quotient.md`](research/lean-octonionic-plane-quotient.md)); next, $\pi_7(\mathbb{OP}^2)$ and the values for $F_4$ against $\operatorname{Spin}(9)$. Programmes 3 and 4 are not begun.
- [ ] The groups acting on spheres, what is left (SPEC §2.10). In: $\operatorname{SO}(n)$ to degree 29 at 2 (Yang et al.; integrally to 25),
  SU(3) to degree 27 integrally and to 36 at 2, SU(4) and Sp(2) to 36 integrally. Open: (1) at 2, $\pi_{29}(\operatorname{SO}(n))$ for $7\leq n\leq14$, and $\pi_{28}(\operatorname{SO}(11))$ (one of two groups, entry `yang_2026_so_28_n11`); the odd parts are in.
  (2) $\operatorname{SO}(n)$ above degree 29: to degree 36 all groups in the range $i<2(n-1)$, $n\geq17$, are in (`mahowald_1967_so_metastable`, `so_metastable_stunted_projective`).
  The program of `proofs/stunted-projective-groups.md` can go on above degree 36 (the grid ends there): the orders of the rows to 29 of the table were compared, the extensions were not.
  (3) $\operatorname{SU}(n)$ beyond $\pi_{2n+9}$ and $\operatorname{Sp}(n)$ beyond $\pi_{4n+16}$. (4) Kachi 1968 (Shinshu), the proofs, Oda 1978 and Furukawa 1978 outside degree 26, the proofs were not read; Mimura–Toda 1970 confirms the components at $p\geq5$ of $G_2$ and $F_4$ (cited); its proof on p. 326 has a false step that does not touch Theorem 4.2 (Dissent `mimura_toda_1970_thm_4_2_spin_step`).
- [ ] The exceptional groups, what is left (SPEC §2.12). In: $G_2$, $F_4$ to degree 23 integrally ($\pi_{22}(F_4)=\mathbb{Z}/27$), the 2-primary parts of $E_6$, $E_7$, $E_8$ to degrees 22, 25, 28 (Kachi 1968),
  the 3-primary parts of $G_2$ to $E_8$ to degrees 36, 34, 34, 33, 36 (Kachi–Mimura 1999, base `three_primary`), the components at the primes $p\geq5$ of $F_4$ and $E_6$ to degrees 33 and 31 (Mimura–Toda 1970, base `p_geq_5`), at the primes $p\geq5$ of $E_7$ to degree 41 and $p\geq7$ of $E_8$ to degree 81 (bases `p_geq_5`, `p_geq_7`, `p_geq_11`). Open: $\pi_{29}$ of $G_2$ and above (open in Yang et al.),
  $F_4$ at 2 in degree 26 (order 128, three candidates, `proofs/exceptional-g2-f4-above-23.md` §3) and from 29 (Hirato–Kachi–Mimura 2001, not seen); $\pi_{26}(E_7)$ at 2 is $\pi_{26}(S^{11})$ modulo a bracket Kachi 1968 does not evaluate and at primes $\geq5$ above 33, integral groups of $E_6$ above 22 (the 2-primary parts stop there), of $E_7$ above 25 (2-primary part; at 3 in degree 26 and above 33) and of $E_8$ above 28 (2-primary part; at 5); the table of Kachi–Mimura prints 0 for $\pi_{11}(E_6:3)$,
  $\pi_{15}(E_6:3)$, entered as $\mathbb{Z}_3$ (erratum `kachi_mimura_1999_e6_degrees_11_15`; no finite summand, by the atlas's own argument from $E_6\simeq_{(3)}F_4\times B_2(9,17)$); $\pi_{26}(E_7:3)$ is "9 or 3" in the paper.
  Lean: all five groups are defined (`ExceptionalGroups.lean`), proved are only the groups of $G_2$ and $F_4$ in degrees 1 to 5, with the fibre sequence $\operatorname{SU}(3)\to G_2\to S^6$ and the action of $F_4$ on $\mathbb{OP}^2$, where the stabilizer of a point of the split plane is $\operatorname{Spin}_9$ (`SpinNineGroup.lean`); for $E_7$ and $E_8$ the identities behind the definitions (Yokota's Lemma 4.1.1, the Jacobi identity of $\mathfrak{e}_8^{\mathbb{C}}$) are proved, some further facts only checked numerically (`research/lean-plan.md` §2, D9). Not all of these maps are stated or proved yet
  ($G_2\to S^6$, $\operatorname{SU}(3)\to G_2$, $G_2\to\operatorname{SO}(7)$, $\operatorname{Spin}(9)\to F_4$).

### Motivic and $C_2$-equivariant

- [ ] Motivic nilpotence (`proofs/motivic-nilpotence.md`): the question off the line $s=2w$ over fields other than $\mathbb{C}$.
- [ ] The motivic spectra $kgl$ and $kq$ (SPEC §2.9; `research/ext-and-spectra-plan.md` §7, W7 and W8): sources for the open cells, that is kgl in the weights $w\leq-3$ over a general field, kq over ℝ and in odd weights over $\mathbb{F}_q$. Rows or pages for the covers of $KQ$ (K3) wait for Konrad. Elements over ℂ and in the stems 61 to 90: §6 there, W9 and W10.
- [ ] $C_2$-unstable atlas: 13 cells of the window with $b\geq q\geq1$ are open, all with $p=7,8$ (the end of §25 of `proofs/c2-unstable-splitting.md` says what is missing).
- [ ] Stable-range imports (M4): over ℝ Belmont–Isaksen, over 𝔽_q Wilson–Østvær. The range rule
  (`abh_p1_freudenthal_iso`) holds in characteristic 0; over 𝔽_q ABH hold only after inverting the characteristic
  (Remark 2), for which there is no rule yet.
- [ ] Frontier (`scripts/frontier.py`): the next cells of the list (the atlas-internal gaps of the first 32 are closed,
  2026-12-08; the negative stems over ℂ are in by Gheorghe–Isaksen, `gheorghe_isaksen_negative_stems`).

### Computations

- [ ] More spectral sequence computations, for later (Konrad, 2026-12-26), by what they would give; every long run is to be asked for:
  1. *mmf over ℂ* (`research/stems-procedure.md` §14): the product by $g$ and the hidden extensions of tmf as inputs of the engine, the C++ resolution over $A(2)$ as `scripts/tables/a2_resolution.cpp` with a test (§14: prototype measured), and a faster lift of φ, which limits the range to a stem near 120.
  2. *`cmot` beyond stem + filtration 280*: needs a new format of the save file, and an option to open it read-only for the tables.
  3. *Ext over ℝ* beyond the stem 30: stems to 36 need classes to stem + filtration about 65 and a filtration check again.
  4. *The prime 3* from stem 321 to about 400: `oddnov` with numbers of two words, more than 5 hours and 60 GB (`proofs/odd-primes.md` §6). $E_2$ only; the differentials are the bottleneck. A second program for the range beyond stem + s = 184.
- [ ] The general engine for several spectra (`research/several-spectra-plan.md`): stages 0 to 3 built, the engine is the reference; of stage 4 the cofibre of σ is computed and left out of the standard run for now (§12). The rest waits for Konrad.
- [ ] Pages for the steps of a computation (`research/ext-and-spectra-plan.md` §5). In: Ext classical, over $\mathbb{C}$, $\mathbb{R}$ and $C_2$.
  Open: P6 from stem 31 on and P8 ($BP_*BP$). In Lean over $\mathbb{C}$:
  the weight grading of the statement (it is the ungraded module), and the products $h_i\cdot$ in Lean.

### Lean

- [ ] Conditional theorems, later and only if wanted: for the unstable stems 33 to 50 (`research/conditional-stems.md` §28) the 100 cells with hidden extensions and fewer assumed statements; for the rule on extensions at 3 (package G, built) the 15 stems between 111 and 158 with named classes, and a proof of the geometric boundary theorem.
- [ ] The items without a statement, the open proofs and the open points of single files: `research/lean-plan.md` §3.
- [ ] Statements that are still missing (`research/lean-missing-statements.md`): the forgetful map $\mathbf{kq}\to\mathbf{kgl}$ (`forgetful_kq_rank`), which is not defined in Lean, and the unit of $\mathbf{KQ}$ (`unit_kq_zero_line`). With them: the use of $\mathbb{A}^n\smallsetminus0=S^{2n-1,n}$ and $Q_{2n}=S^{2n,n}$ (proved, `PuncturedSpheres.lean` and `QuadricSphere.lean`) in `eval_msl_2_iso` and `eval_msp_2_iso`; and that a map of motivic spaces induces the same map on the sheaves of groups and of sets (`motivicPiGrpMap`, `motivicPiSetMap`).
- [ ] Compare the fibrant motivic spaces of our library with those of the literature: until then “null” and $\pi_1$ in the Steinberg relation (`research/steinberg-relation.md` §4) are those of the library.
- [ ] Ideas from the Lean library of `openai/math` (Konrad, 2026-12-27): read it for statements and routes, as with the Stacks project; copy nothing, no dependency (Lean 4.34.1, dense code far from mathlib's style). Looked through on
  2026-12-27 at `0364b3e0`, by file names and statements only; nothing built. Worth reading, in this order, each time after a look at what TauCeti has by then:
  1. $\pi_n(K)\cong\pi_n(\mathrm{Sing}|K|)$ for a Kan complex $K$, which V6 and the first route to stability need (`research/lean-plan.md` §3.6). In `lean/OAI/CategoryTheory/Thomason/Simplicial/`: a map from the realization of the
     nerve of a finite poset to $|K|$ is homotopic to a simplicial one, and two simplicial ones are homotopic if their realizations are (`SubcomplexFaceLifting.lean`); the unit $K\to\mathrm{Sing}|K|$ for finite cubical models and contractible
     realizations, and the reduction of the general case to Kan complexes (`FinitePosetCoordinates.lean`, `SubdivisionFaceImages.lean`, `SingularCounitSurjectivity.lean`). The theorem for every Kan complex was not found there. The route is written down in `research/lean-plan.md` §3.6, by minimal fibrations and not by these pieces; its textbook steps are recalled and still to be read (Gabriel–Zisman, Goerss–Jardine). First lemma: the realization of a trivial Kan fibration is a Serre fibration.
  2. Only when the task comes up: the homotopy fibre of a realized Kan fibration (`KanSimplexContinuousFibers.lean`, over simplices and cubes) for a simplicial `IsFiberSequence`; $\mathrm{Ex}^\infty$ as a fibrant replacement
     (`AlgebraicTopology/SimplicialSet/KanQuillen.lean`).
  By file names there is nothing on the suspension theorem, Blakers–Massey, the Hopf invariant, Milnor K-theory or motivic spaces; `Hurewicz.lean` is only the case of an acyclic space.
- [ ] Prove in Lean that our $\mathbf{I}^n$ (the image of $\eta^{n+1}$ in $\mathbf{W}$, C23) is $\mathbf{K}^{MW}_n/h$ (Konrad, 2026-12-27). $n=1$ is proved where 2 is invertible; open are characteristic 2 and $n\geq2$, which rests on the Milnor conjecture. The sources: `research/lean-plan.md` §3.2.

### Code and CI

- [ ] Sphere stories (second step): a Lean statement for "S⁷ ≃ the unit octonions" (and S³ ≃ unit quaternions, S¹ ≃ unit
  complex numbers) as a `formalization_target`; more stories (S⁹ and others only with a source worth citing; other
  constructions of S³ and S⁷); for S⁶, to fetch and read: LeBrun 1987 (orthogonal complex structures), Atiyah's preprint
  (arXiv 1610.09366) and chapter, any claim of a complex structure, and whether the gap reported in
  Campana–Demailly–Peternell touches Huckleberry–Kebekus–Peternell, Theorem 1.1; a checklist of which spheres have a story, and a
  build warning for classical sphere pages without one; stories on the motivic and C₂ sphere pages (`about` with a target
  already validates, the paged pages do not render it yet); an octonion reference (Baez, "The octonions") is not in the
  library.
- [ ] Schema, with M9: let a `proved` item carry bounds without a value, so the image of J's summand family is
  `proved` instead of an open item labelled "bound only" (and the other 14 items labelled so).
- [ ] SPEC §8.5: more derivations as Lean certificates (`research/derivation-certificates.md`). All values that rest only on proved items through a family or a vanishing region are done, except the 10 of the stable $C_2$ groups SU(∞) and Sp(∞), which no Lean statement can express yet. Open: the other derivations (transport, rules, base change, completion); the values whose family or region is stated but not proved; and a lemma that a trivial motivic sheaf of groups is the trivial sheaf of abelian groups (210 certificates state the former).
- [ ] Efforts (SPEC §3.16): refresh the open pull requests now and then; `resolution_lean_2026` stays partly unconfirmed while its authors and its release page are known only second hand.
- [ ] Computational roadmap (named on the about page, not started): mark which items rest on a machine computation
  (minimal resolutions, Ext, computer-found differentials) and which on deduction alone, and which programs could
  produce certificates for them; then a page beside `/lean/`.
- [ ] For later (Konrad, 2026-12-26): a daily run of `scripts/tauceti_pin.py` that only reports what is new in TauCeti. Until then it is run on request.
- [ ] If Lean pushes stay above 5 minutes: toolchain, TauCeti and mathlib side by side in place of lean-action.
- [ ] `atlas.schema.json` describes only part of its fields (`satisfied_by`, `regime`, an entry's `source` and `target` have no description); a reader of the data has to guess them.

### Ideas, undecided (study of 2026-12-23)

- [ ] `v1.0.0` as a promise: addresses and cell names stay, a changed value leaves a dated trace, the data files of each release can be downloaded. Konrad decides what the number means.
- [ ] A field `covers` on a citation (the ranges are in prose now), so that a cell shows the one locator that applies.
- [ ] The filter by technique: 6,407 of 37,439 values shown have no label (2026-12-31), most of them in the motivic stable (2,156), classical spectra (854), motivic spectra (831), motivic unstable (564) and classical SO (510) atlases. Their method is not stated in the items: it needs the sources read for it. Lie group tables of this kind: Mimura–Toda, Lundell, Oda, Furukawa, Kachi–Mukai.
- [ ] The étale atlas into the classical one: 300 of its 332 values were the classical ones carried over by completion (2026-12-23).

### The proof paper (paused)

- [ ] Resume the draft in `paper/` when Konrad says so; first question: what would make it useful for human readers. What is open is in `paper/README.md`.

## M14 — `v1.0.0`, with a DOI (after M13)

Done when the repository is linked to Zenodo, the tag is out and the release is announced.

- [ ] `SPEC.md` as a consolidated document: rules on one subject together, each said once, no history, plans or single results. The chapters and numbers are there; what is left is the wording, a chapter at a time: `research/spec-reorganization.md`.
- [ ] A copy anyone can keep (Konrad, 2026-12-06), so the atlas stays citable if the site goes away: per release a zip
  of the built site that any static server serves (relative links, so it works from a subfolder; footer "archived copy
  of vX.Y.Z, commit …"; canonicals to the original), one A4 PDF per page and each atlas grid as a PDF on a page size
  computed from the grid (Playwright, locally like the preview images; attached to the release, not committed); all of
  it in the Zenodo record beside `atlas.json` and the `/data/` files. A page "Keep a copy" (linked from About and the footer): unzip and
  serve, or clone, `uv sync`, build and run `service.dev` as an editable edition. The built site is about 580 MB without the
  compressed copies, its largest page 1.6 MB (2026-12-27; the build stops above 2 MB).
- [ ] Konrad: link the repository to Zenodo (before: `.zenodo.json`, a dataset, CC BY 4.0 for the data and Apache 2.0 for the code, or the
  decision that `CITATION.cff` is enough); then publish `v1.0.0` as a GitHub release (Zenodo archives releases, not bare tags); the concept DOI
  goes into README, `CITATION.cff` and the about page; the first entry of `/news/` loses "not yet released".

## Later, after all of the above (Konrad, 2026-12-28)

- [ ] Use the atlas to say something about vector bundles and $G$-bundles on varieties with a linear group action: from equations to cells, and from the cells
  and the tables of $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$, $\operatorname{Spin}_n$ and $G_2$ to the bundles. A first look says that it is feasible as an essay after `vector-bundles`, with a
  table of the bundles on the split quadrics $Q_4$ to $Q_{11}$ as the first step; its own arguments need a second reading. Examples, open questions and
  papers to read: local notes `bundles-on-varieties-2026-12-28.md`.

## Postponed indefinitely (Konrad, 2026-12-21 and 2026-12-28)

Not to be started or offered until Konrad brings one up again.

- [ ] One short mail to each author of an open Dissent entry (question 31).
- [ ] Personal mails about the atlas to further mathematicians (2026-12-28).
- [ ] Dissent entries that rest on the atlas's own argument (Yiğit 2021; Asok–Wickelgren–Williams Conj. 5.2.10; Bachmann 2021
  Example 1.2; Ormsby–Østvær §8.10; Toda 2003 at $(9,56)$): whether to tell the authors.
- [ ] A command that deletes one submission, for a contributor who withdraws consent (2026-12-28).
- [ ] Rehearse "Go back" (`docs/MAINTENANCE.md`) once on the live site (2026-12-28).
