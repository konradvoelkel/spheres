# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`.

## Needs Konrad

- [ ] Review the seed (`expert_reviewed`), first `abh_first_stem_punctured` (quoted clause "which is an isomorphism if j ≥ d − 3"), `pi_3_2_of_s_2_1` and `hopf_iso` (consequences drawn by the atlas).
- [ ] Confirm the Impressum postal address (copied from the sibling sites).
- [ ] Write path go-live (SPEC §14; server TODO B57), in this order, each on Konrad's word: review the new privacy text and Impressum line (Claude API paragraph: Anthropic's DPA/SCC wording); vault entries `spheres_mod_hash` and `spheres_anthropic_key`, `spheres_write: true`, `make site TAGS=spheres,web,restic`, the GitHub deploy key (steps 3–4 in `docs/server/README.md`); `site/deploy-app.sh` (dry run first); `DEPLOY_MODE=rebuild` in `site/deploy.local.env` and a rebuild request; one real "Draft with Claude" on a test submission (costs up to $1.50) and a check of `/mod/ledger`; then the Playwright smoke against the live origin, plus a manual submit and vote there.
- [ ] Decide: `spheres.db` in a backup or not (votes and pending submissions exist only there; a backup would keep e-mail addresses longer than the six months the privacy notice promises).
- [ ] Decide: split the site build out of the unit that holds the deploy key (a malicious package in the locked set could push to the repo during a build); needs a change in `service/publish.py` and the role.
- [ ] Publication (leave staging): pre-publication audit (PLAYBOOK §5.10), then `STAGING=0` here and `spheres_noindex: false` in the server inventory, on Konrad's word.

## Data

- [ ] Literature campaign: run `/literature` sessions (`research/literature/README.md`); verify proposals before applying them.
- [ ] Étale atlas: source the $\ell$-completion step (Bousfield–Kan or Sullivan) and add values; model Galois weights over finite fields.
- [ ] $C_2$-unstable atlas: first sourced values (equivariant degree; low stems).
- [ ] Maps marked `unverified` (real realization, complex/real realization of stable stems, fixed points and underlying on the unstable side, $\ell$-completion): read a source at a locator.
- [ ] Import more published tables: Isaksen–Wang–Xu (classical and $\mathbb{C}$-motivic stable stems to 90), the rest of Dugger–Isaksen's Table 1, Toda beyond Hatcher's excerpt.
- [ ] RSØ in characteristic $p$: the $\Lambda=\mathbb{Z}[1/p]$ version of the first stem (entries are over characteristic 0 now).

- [ ] `freudenthal_range` rule: turn ABH's weak-cellular estimate (Thm 1 / 6.3.1) into a range of cells, with a reading recorded in `docs/VERIFICATION.md`.
- [ ] Check the follow-up literature for `pi1_s1_gm_open` (Asok–Wickelgren–Williams 2017 and later) and for the Spec ℤ cells (Schmidt–Strunk 2018; unstable connectivity over Dedekind bases).
- [ ] Source GW and W of ℝ and 𝔽_q at a locator (Lam), or drop those evaluations.
- [ ] Realization maps marked `unknown` (real realization of η and of the degree; stabilization maps): find statements.
- [ ] ABH Thm 7.2.2(1)–(2): read the PDF itself (text extraction garbled the indices) and add entries.
- [ ] Stable-range imports (M4): over ℂ Isaksen–Wang–Xu, over ℝ Belmont–Isaksen, over 𝔽_q Wilson–Østvær, once the range rule exists.
- [ ] Conditional entries: none yet; add one where a source proves something conditionally.

## Code

- [ ] Lean statements for the classical atlases against mathlib's homotopy groups (first placeholders that mathlib could actually replace).
- [ ] Transport runs one pass; chains (e.g. motivic → classical → stable) need a fixed point iteration with cycle guard.
- [ ] CAPTCHA or similar for submissions once spam appears (Konrad: "at some point, not now").
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §14.3).
- [ ] GitHub repo is still named `motivic-sphere-atlas`; rename to match "Atlas of Spheres" if wanted.

- [ ] Lean: mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.
- [ ] CI on the owner's runner `ci-eu` (needs the runner line in `ci-server` first, PLAYBOOK §3.7).
- [ ] PLAYBOOK: add this project's row to §1 and its column to §4, and a §7 entry.
