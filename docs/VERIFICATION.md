# Verification

`status` says what mathematics knows; `verification.level` says what this atlas has checked
(SPEC §3.2). This file says how an item gets checked and keeps the log of what was read.

## The bar

| level | meaning |
|---|---|
| `unverified` | Not yet checked against a source, or checked and not confirmed. The `note` says which. |
| `citation_checked` | The cited statement was read **at the stated locator**, in the source version named below, and it says what the item says. A consequence the atlas draws itself is allowed only if the item says so in its `sketch` or `verification.note`. |

There is no third level (Konrad, 2026-12-07): no expert review. The step after `citation_checked` is a Lean proof;
the site marks an item *proved in Lean* when the proof audit (SPEC §8.6) finds every Lean statement of it proved on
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

How an entry is added and checked:

1. Read the source; note the version and the locator.
2. Add the entry, family or rule to `data/atlas.yaml`, `verification.level: unverified` until the statement was read. The commands to run then are in [`CONTRIBUTING.md`](../CONTRIBUTING.md), "The checks".
3. After reading: an entry at the end of this file, and `citation_checked` with `by` and `date` in the item, in the same commit.

## Morel 2012: which numbering

The Springer edition (LNM 2052) was not available; the author's manuscript
`https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf` was read. Locators are therefore
written "ms …". Evidence for the offset to the printed book: Asok–Fasel (JAMS 2015) and
Asok–Bachmann–Hopkins cite **[Mor12, Theorem 6.13]** for the G_m-loop-space statement, **6.38** for
unstable connectivity, **6.40** for π_{n−1}(A^n∖0) ≅ K^MW_n and **Theorem 8.1** for the classification
of vector bundles; these are manuscript **5.13, 5.38, 5.40, 7.1**. So manuscript chapters 5–7 are book
chapters 6–8. The Introduction's numbered statements (Theorem 18, 23, Corollary 24, 25, Remark 19,
20) are cited by manuscript number only.

## The log

What was read, by day. Each day before 2026-12-25 has a file of its own in [`docs/verification/`](verification/), unchanged since it was written; the newest entries are below.
**New entries go to the end of this file** (the moderation and the weekly leads write there too). When it gets long again, move its oldest days into files of their own; the parts put together must give the old text.

To find what was read of a work, search all of it for the id of its reference: `git grep -n Morel2012 docs/VERIFICATION.md docs/verification/`.

| Day | Entries |
|---|---:|
| [2026-12-04](verification/2026-12-04.md) | 86 |
| [2026-12-05](verification/2026-12-05.md) | 32 |
| [2026-12-06](verification/2026-12-06.md) | 45 |
| [2026-12-08](verification/2026-12-08.md) | 3 |
| [2026-12-10](verification/2026-12-10.md) | 2 |
| [2026-12-11](verification/2026-12-11.md) | 5 |
| [2026-12-14](verification/2026-12-14.md) | 2 |
| [2026-12-15](verification/2026-12-15.md) | 3 |
| [2026-12-16](verification/2026-12-16.md) | 4 |
| [2026-12-17](verification/2026-12-17.md) | 13 |
| [2026-12-21](verification/2026-12-21.md) | 7 |
| [2026-12-22](verification/2026-12-22.md) | 10 |
| [2026-12-23](verification/2026-12-23.md) | 15 |
| [2026-12-24](verification/2026-12-24.md) | 3 |

## Log, 2026-12-31 (Claude, Sonnet 5.6): an input of weak chromatic splitting at p = 3

- **Henn–Karamanov–Mahowald**, *The homotopy of the K(2)-local Moore spectrum at the prime 3 revisited* (arXiv 0811.0235v1; the journal text was not compared): introduction, Theorem 1.8 (p. 5, page image). The generator 1 of the E∞-term for π_*(L_{K(2)}V(0)) has the annihilator ideal (βv₁², β³v₁, β⁶), and β detects the image of β₁ (p. 3). Hence β⁵ ≠ 0 in stem 50 there, and so β₁⁵ ≠ 0 in π₅₀ L_{K(2)}S. This is what we took as given for n = p = 3 in Beaudry–Schlank. The theorem was not checked, and Beaudry–Schlank's text was not opened again to see which statement of the paper they cite.
- **Nave**, *The Smith-Toda complex V((p+1)/2) does not exist* (Annals of Math. 171 (2010) 491–509): §2, pp. 497–499 (p. 499 on the page image), journal version. In the Hopkins–Miller spectral sequence for π_*(EO_{p−1}), p odd, n = p − 1, β₁ maps to β (p. 499); the E₂-term is F_q[Δ^±]⟨α⟩[β] in positive filtration (Theorem 2.1, p. 497); d_{2p−1} has targets with a factor α, and the next differential is d_{2n²+1}(Δ^{p−1}α) = β^{n²+1} (p. 499). Hence β^{n²} ≠ 0, so β₁^{(p−1)²} ≠ 0 in π_*L_{K(p−1)}S, which is what we took as given for p ≥ 5 (at p = 5: β₁^{16}, stem 608). Nave does not state this as a theorem; it is read off the two differentials. Theorem 2.1 is due to Hopkins–Mahowald and unpublished, with a proof indicated there; it was not checked.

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

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 20 to 22; SPEC §6.5)

All on page images of the journal versions.

- Mimura–Toda 1963 (SHA-256 7ee2a7261f8a7dcd), pp. 43–56: Lemmas 15.3, 15.4, 16.1 to 16.6, (16.1) to (16.12) and the groups of §XVI (i) with their generators.
- Mimura 1965 (aae013c16b9f0db3), pp. 301–324: Theorems A and B, §§7 and 8 completely. Six misprints, without effect on the results (`mimura_1965_misprints`).
- Mimura 1964 (42787143dd8ea97c), pp. 187–190: Lemma 6.2, the elements $\sigma^{*\prime\prime\prime}$, $\sigma^{*\prime\prime}$, $\sigma^{*\prime}$ and $\sigma^*_{16}$.
- Yang et al. 2026: B.2.1, B.3.1, B.3.2 and the relations of these stems in Table A.3.1, in the TeX source of v4; the same generators.
- **Our own step**: the suspensions of the first two generators of $\pi_{34}(S^{12})$. Mimura gives $\Delta(\zeta_{25})=2\sigma^{*\prime\prime\prime}+x\sigma_{12}\rho_{19}$ up to $\varepsilon_{12}\kappa_{20}$ and $\nu_{12}\bar\sigma_{15}$, with $x$ odd, of order $8$, and (8.7);
  so $E\sigma^{*\prime\prime\prime}$ is an odd multiple of $\rho_{13}\sigma_{28}$ and the generator of order $4$ goes to $\pm4\rho_{13}\sigma_{28}$, up to the two other generators.
- **Checked**: exactness of $E$, $H$, $\Delta$ on all spheres to stem 22, the orders against the atlas's tables, the stable groups against our Ext tables, $E(\alpha\beta)=E\alpha\,E\beta$ (`tests/test_unstable_elements.py`).
- A second look at the maps of the groups with an involution: the fixed points of $\operatorname{Sp}(n)$ are $\operatorname{U}(n)$, whose $\pi_1$ is $\mathbb{Z}$; the map to the atlas of $\operatorname{SU}(n)$ now has no target in degree 1. No value depended on it.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 23 and 24; SPEC §6.5)

- Mimura–Mori–Oda 1975 (SHA-256 8d945a4a8d079da5), pp. 1–42 on page images: Theorem 1.1, §§2 to 6 completely.
- Oda 1979 (5d9c4d6aaaf74b37), pp. 49–60, 107 and 108 on page images: Part I, (2.1) to (2.7), Propositions 3.1 to 3.5 with proofs; Part III, Propositions 2.1 and 2.2.
- **Known only up to other elements**, as the notes say: the suspensions of $E\bar\rho'$, $\sigma_8\eta^{*\prime}$, $\bar\varepsilon^*_{18}$, $\sigma_8\eta^{*\prime}\eta_{31}$, $\tilde\varepsilon_{16}$, $\mu^*_{17}$ and $\bar\sigma'_{19}$.
- **Our own steps**, from the source and Oda's relations: the suspensions of $\sigma_9\omega_{16}$, $\bar\nu^*_{17}$, $\sigma_9\varepsilon^*_{16}$, $\eta^*_{17}\varepsilon_{33}$ and $\eta^*_{17}\bar\nu_{33}$.
- **A later improvement:** Mimura, Mori and Oda (4.39) have $\psi_{22}=0$ only up to $8\bar\rho_{22}$, $4\nu_{22}\bar\kappa_{25}$ and $\phi_{22}$. Yang et al. (v4, the lemma and remark on lifts of $\sigma_9^2$, read in the TeX source) prove $\psi_{22}=0$ and $\Delta(\nu_{43})=\psi_{21}$: $\psi_{10}$ is the J-image of an element that is torsion and goes to zero in $\pi_{23}(SO)$. The table follows them.
- **Checked** as before to stem 24. In stem 23 the comparison with our Ext tables needs the hidden extension $4\nu\bar\kappa=\eta^3\bar\kappa\neq0$, which the classes do not show.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 25 to 28; SPEC §6.5)

- Oda 1979 (SHA-256 5d9c4d6aaaf74b37), Parts I and II, pp. 49–103 on page images, completely; compared with the lists of generators B.5.1 to B.5.4 of Yang et al. (2610.28447v4, TeX source).
- **One summand sharpened after the later source:** in $\pi_{32}(S^7)$ and $\pi_{32}(S^4)$ Oda writes two generators, among them $\phi'''$ and $E^2\phi''$, with the group $\mathbb{Z}/4\oplus\mathbb{Z}/8$ in one bracket, since $2\phi'''=\nu_7^2\bar\sigma_{13}$ only up to a multiple of $2E^2\phi''$. The table has the element $\phi'''-tE^2\phi''$ of order 4 of Yang et al.
- **Known only up to other elements**, as the notes of the elements say: in stem 25 the suspensions of $\nu_4\sigma'\rho_{14}$, $E\phi'$, $E\phi'''$ and $E^3\phi''$; in stem 26 those of $\eta_2\phi'$, $\nu_4\bar\rho'$, $\nu_5\bar\kappa_8\nu_{28}$, $R_1$, $E\tau'''-8\tau^{IV}$ and $EM_1^{(1)}$; in stem 27 that of $E\mu'_3$; in stem 28 those of $\nu_4(\phi'''-tE^2\phi'')$, $\nu_4E^2\phi''$, $EC_2^{(1)}$ and $E^2F_2$.
- Misprints of indices found on the way (they change no group): p. 66, Proposition 6.3 (11), $\eta_{35}^2\sigma_{38}$ for $\eta_{35}^2\sigma_{37}$; p. 70, (7.13), $\eta_7\bar\mu_8\sigma_{25}$ for $\eta_8\bar\mu_9\sigma_{26}$; p. 93, Proposition 4.5 (12), $\zeta_{39}$ for $\zeta_{37}$.
- **Checked** as before to stem 28.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 29 and 30; SPEC §6.5)

- Oda 1979 (SHA-256 5d9c4d6aaaf74b37), Part III, pp. 104–142 on page images, completely; compared with the lists of generators B.5.5 and B.5.6 of Yang et al. (2610.28447v4, TeX source): the same generators and orders. The element of $\pi_{35}(S^6)$ with $2\tilde\varepsilon'=\Delta(\tilde\varepsilon_{13})$ is written $\bar\varepsilon'$ there; the table writes it with the tilde of $\tilde\varepsilon_{13}$, to keep it apart from Toda's $\bar\varepsilon'$ in $\pi_{20}(S^3)$.
- **Known only up to other elements**, as the notes of the elements say: in stem 29 the suspensions of $\nu_5\bar\kappa_8\nu_{28}^2$, $\nu_5^3\bar\kappa_{14}$ and $\tilde\varepsilon'$; in stem 30 those of $\phi_9\sigma_{32}$, of the second generator of $\pi_{42}(S^{12})$ and of $\omega_{16}\kappa_{32}$.
- **Our conclusions**, not stated by Oda: $E(\sigma_8\sigma^{*\prime})$ is an odd multiple of $2\sigma_9\sigma^*_{16}$; $E(E\theta^V\pm2\theta^{IV})$ is an odd multiple of $4E\theta^{IV}$ (from (8.18)); $E(E^4\theta^{IV}+2x\theta''')$ is an odd multiple of $16E\theta'''$ (from (8.24)). The notes give the argument.
- **Checked** as before to stem 30; the comparison with the stable stems we compute ends with that file, at stem 29.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stem 31; SPEC §6.5)

- Oda 1979 (SHA-256 5d9c4d6aaaf74b37), Part III, pp. 104–107 and 142–150 on page images; compared with the list B.5.7 of Yang et al. (2610.28447v4, TeX source): the same generators and orders.
- **Two groups after the later source:** Oda leaves open one summand of $\pi_{40}(S^9)$ ((10.2), $\bar\nu_9\nu_{17}\bar\kappa_{20}$ is zero or not) and the extension in $\pi_{41}(S^{10})$ ((10.5), $2\kappa^*_{10}=x\delta_{10}\sigma_{34}$ with $x=0$ or $1$). Inoue and Mukai (1210.0995v1, Theorem 1.1) prove that the element is zero and that $x=1$.
- **Known only up to other elements**, as the notes of the elements say: the suspensions of $\sigma_8\tilde\varepsilon_{15}$, $\sigma_8EG_1$, $E\alpha'''_3$, $\sigma_9\delta_{16}$, $\sigma_9\bar\sigma'_{16}$, $\alpha^V_3$ and $E^3\kappa^{*\prime}$.
- **Checked** as before to stem 31. Oda's stems 32 and 33 follow in the next log.

## Log, 2026-12-25 (Claude, generators of the unstable groups in stems 32 and 33; SPEC §6.5)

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

## Log, 2026-12-25 (Claude, the printed tables over ℝ; SPEC §6.2)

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

## Log, 2026-12-25 (Claude, metastable groups of $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$; SPEC §2.10)

- **Read:** Mimura, Homotopy theory of Lie groups, Handbook of Algebraic Topology (1995), Chapter 19, §3.2: the table on p. 970 and the formulas on p. 971, on the rendered pages; pp. 968, 969, 972, 973 in the text layer. The chapter gives no proofs
  and refers to Matsunaga (1961 to 1963), Mimura (1966) and Toda (1959), which we have not read.
- **Entered:** 19 rules, $\pi_{2n+4}$ to $\pi_{2n+6}$ of $\operatorname{SU}(n)$ and $\pi_{4n+3}$ to $\pi_{4n+8}$ of $\operatorname{Sp}(n)$. For $\pi_{2n+5}$ and $\pi_{2n+6}$ of $\operatorname{SU}(n)$ the source gives the group of $\operatorname{U}(n+1)$; we inserted its formula for that.
- **Checked:** the table on p. 970 against the atlas for $\operatorname{SU}(n)$, $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$ in the degrees 6 to 15: every cell the atlas determines agrees. The formulas for $\operatorname{SU}(n)$ against 19 cells of the tables from
  Mimura–Toda (1964) and Ôguchi (1964): no difference. For $\operatorname{Sp}(n)$ the odd part is a summand of that of $\operatorname{SU}(2n)$ in the 34 cells where both are known. Ôguchi's relations (pp. 91–93, Tables II and III)
  agree with the orders at 2 of $\pi_{14}(\operatorname{Sp}(3))$, $\pi_{18}(\operatorname{Sp}(4))$, $\pi_{22}(\operatorname{Sp}(5))$.
- Ôguchi's generators for $\operatorname{Sp}(n)$, $2\leq n\leq5$, are entered as second names (`aliases`) beside those of Mimura–Toda 1964, matched by us. Three of the relations are corrected (`oguchi_1964_5_2_epsilon`).

## Log, 2026-12-25 (Claude, Ext over ℝ computed; Iriye's second table)

- **Ext over ℝ** (`scripts/tables/ext_motivic_r.py`, SPEC §6.2). A minimal resolution over the ℝ-motivic Steenrod algebra, stem + filtration at most 45, coweight at most 13. The Adem relations were written from memory and are tested on the cohomology of three copies of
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

## Log, 2026-12-26 (Claude: the third unstable sheaf of SL_n and Sp_2m; SPEC §5.7)

18 families, `msl_third_unstable_*`, `msp_third_unstable_*`, `msp_6_third_unstable_*`. The values are ours; the proof is `proofs/motivic-groups-metastable.md`, written in one session of Claude and gone through step by step in two others. They found one error in the draft (a direct sum for $n\equiv1\pmod4$ that is a non-split extension), corrected before the entry.

- **Read at the locators, in general not the proofs**, in the arXiv versions: Röndigs–Spitzweck–Østvær (2103.17116v1), Theorems 1.1 and 1.2 with the text after them, Theorem 2.38, Remark 5.10; Asok–Bachmann–Hopkins (2306.04631v3), Theorems 6.3.3 and 7.2.1, Lemma 3.1.19; Röndigs (2103.11831v3), Appendix B.
  The others as in the next log.
- **Not opened**: Röndigs, *Remarks on motivic Moore spectra*, which Appendix B cites for $\langle\mathsf{h},\eta,\mathsf{h}\rangle$; Toda for $\langle\eta,\nu,\eta\rangle=\nu^2$.
- **Tests**: the orders over $\mathbb{C}$ against $\pi_{2n+4}$, $\pi_{2n+5}$ of $\operatorname{SU}(n)$ and $\pi_{4m+5}$, $\pi_{4m+6}$ of $\operatorname{Sp}(m)$; the rule at odd primes for $\operatorname{SL}_4$, $\operatorname{SL}_5$, $\operatorname{SL}_6$, $\operatorname{Sp}_4$; each value contracted against the next weight.

## Log, 2026-12-27 (Claude: the motivic groups against real points; the first stem of $S^{p,2}$; SPEC §5.7)

- **Read in the text layer:** Asok–Bachmann–Elmanto–Hopkins, arXiv 2501.15651v1, Lemmas 7.1 to 7.4, Theorems 7.14 and 7.15, Proposition 7.22; Asok–Bachmann–Hopkins, arXiv 2306.04631v3, Theorem 7.2.2 with its proof and Remark 7.2.3 (pp. 70–71), again; Du, arXiv 2612.28733v1, Lemma 7.2 with its proof (p. 30, not checked line by line); Wickelgren–Williams, arXiv 1411.5306v3, Theorem 1.3 and Corollary 1.4. Asok–Wickelgren–Williams, arXiv 1507.05152v2, Proposition 4.3.5 and Theorem 4.4.1 with its proof (pp. 37–39): the theorem assumes $p>1$, so for $S^{4,2}$ the proposition is cited. Röndigs–Spitzweck–Østvær, arXiv 2103.17116v1, Theorem 1.1. Toda 1962, Proposition 5.8, was read on page images on 2026-12-23.
- **Ours, unrefereed:** the comparison of every value over formally real fields with the theorem on the Witt part (`proofs/motivic-groups-odd-primes.md` §4, `tests/test_real_points.py`): 129 rows, no difference. The theorem is ours as well. It sees the free part and the odd torsion on which $\langle-1\rangle$ acts as $-1$, nothing at 2, and no value that needs an algebraically closed subfield.
- **Correction** `abh_2023_thm_7_2_2_part_3_small_d`: the case $d=2$ rests on our own argument now, $\eta\nu\neq0$ in $\pi_{9,5}(S^{5,2})$, beside Fasel's e-mail. Two sessions of Claude found it independently.
- **Third reading** of `proofs/motivic-groups-small-rank.md` §§7 and 8, by a session that had not seen the earlier ones: every row confirmed, two gaps filled. The first stem of $S^{p,2}$ (`s_p_2_first_stem_*`) now holds over every field of characteristic $0$; before, the field had to contain an algebraically closed subfield. It rests on Du's Theorem C, a preprint whose proof we have not checked. Not read again: §9, and the notes on $\operatorname{SL}_n$ and $\operatorname{Sp}_{2m}$ that §§7 and 8 use.

## Log, 2026-12-27 (Claude: E_8, E_7 and E_6 by the affine Grassmannian; SPEC §5.7)

18 items (`proofs/motivic-groups-grassmannian.md`): the families `mexc_e_low_degrees`, `mexc_e_low_degrees_contracted`, `mexc_e7_pi5`, `mexc_e7_pi5_contracted`, `mexc_e7_pi5_weight_6`, `mexc_e7_pi5_high`, `mexc_e8_pi7_contracted`, `mexc_e8_pi7_weight_8`, `mexc_e7_pi6_low`, `mexc_e7_pi6_contracted`, `mexc_e7_pi6_high`, `mexc_e6_pi5_lowest`, `mexc_e6_pi5_low`, `mexc_e6_pi5_weight_6`, `mexc_e6_pi5_weight_7`, `mexc_e6_pi5_high`; `mexc_e6_pi4` now begins at weight 1, and `mexc_e6_pi4_weight_0` needs no algebraically closed subfield any more. The values are ours. Written in one session of Claude and gone through in another, which confirmed the values except the first draft of $\pi_5(E_6)$, where it found a missing layer in weights 1 to 3 and named the extension; it replaced the argument for $\pi_6(E_8/E_7)$, corrected one false sentence on $\pi_1$ and supplied missing steps. The first session has read these.

- **Read for this**: Bachmann, *Affine Grassmannians* (1801.08471v3), Theorem 20 with its proof; Asok–Bachmann–Hopkins (2306.04631v3), Example 3.3.8 and Remark 3.3.9, statements. Röndigs–Spitzweck–Østvær (2103.17116v1), Theorems 1.1 and 2.32 and Lemmas 2.30 and 2.31, and Theorem 6.3.3 of Asok–Bachmann–Hopkins again. For the extension in $\pi_5(E_6)$ also Theorem 2.1 there ($\mathrm{kq}\to\mathrm{kgl}\to\Sigma^{2,1}\mathrm{kq}$); the classical bracket $\langle\eta,2,\eta\rangle$ is computed in the essay on Toda brackets. The cells of the affine Grassmannian (Birkhoff strata) are standard and were argued, not read in a source.
- **Tests**: the first groups after $\pi_3$ of the compact $E_6$, $E_7$, $E_8$, in degrees 9, 11 and 15, and $\pi_{12}$ to $\pi_{14}$ of $E_7$ and $\pi_{10}$ to $\pi_{12}$ of $E_6$; the signs over $\mathbb{R}$ from $\operatorname{SU}(8)$ and $\operatorname{Spin}(16)$; $\pi_3$ and $\pi_4$ agree with the earlier proofs over fields that contain an algebraically closed subfield.
- **Lean**: no statement; the split groups $E_6$, $E_7$, $E_8$ have no Lean definition.

## Log, 2026-12-27 (Claude: the first unstable sheaf of Spin_n, Sp_4 and Sp_6 in all lower weights; SPEC §5.7)

21 items. $\operatorname{Spin}_n$ for all $n\geq10$ (`proofs/motivic-groups-spin.md`): the families `mspin_unstable_odd_rank_even_m`, `mspin_unstable_odd_rank_odd_m_weight_0`, `mspin_unstable_even_m_low`, `mspin_unstable_even_m_weight_m`, `mspin_unstable_even_m_2_mod_4_high`, `mspin_unstable_odd_m_low`, `mspin_unstable_odd_m_weight_m`. $\operatorname{Sp}_4$ and $\operatorname{Sp}_6$ (`proofs/motivic-groups-lower-weights.md` §9): the entries `msp_4_pi5_weight_0`, `_1`, `msp_4_pi6_weight_0` to `_2`, `msp_6_pi7_weight_0` to `_3`, `msp_6_pi8_weight_0` to `_4`. The values are ours. Each part was written in one session of Claude and gone through in another. The readers confirmed every value; one rewrote the lemma on the sheaves $\GWsh^0_i$, the other corrected a sentence of the tests, and both supplied missing steps. The first session has read these.

- **Read for this**: nothing new; Wendt (1810.04228v1), Propositions 3.3 and A.3, Asok–Fasel (1204.4538v3), Lemma 3.5, and Röndigs–Østvær (1311.5833v2), Theorems 4.18 and 5.5, were opened again by the reader.
- **Tests**: Kervaire's $\pi_{2m-1}$ and $\pi_{2m}$ of $\operatorname{SO}(2m)$ and $\pi_{2m-2}(\operatorname{SO}(2m-1))$ for $5\leq m\leq13$, up to extensions; of these only $\pi_{2m}(\operatorname{SO}(2m))=\mathbb{Z}/4$ for odd $m$ is an input. $\operatorname{Spin}_{10}$ by $E_6$ and $F_4$; the fibre sequence over $Q_{2m-1}$. For $\operatorname{Sp}_4$ and $\operatorname{Sp}_6$: the constants of order 2 over $\mathbb{C}$, rational homotopy, the rule at the primes 5 and 7, each value contracted against the next weight. No test sees the extensions by $\GWsh$.
- **Lean**: four of the families of $\operatorname{Spin}_n$ have a statement with `sorry`.

## Log, 2026-12-27 (Claude: weight 0, the third sheaf of SL_n in all lower weights, Spin_10; SPEC §5.7)

19 items. Weight 0 of small rank (`proofs/motivic-groups-small-rank.md` §9): `pi_4_s_3_2_weight_0`, `pi_4_s_5_3_weight_0`, `pi_5_s_6_3_weight_0`, `pi_5_s_5_2_weight_0`, `msl_3_pi4_weight_0`; the rules `weight_3_second_stem_stable` and `weight_2_second_stem_stable` now hold in weight 0 too. Weight 0 of the exceptional groups (`proofs/motivic-groups-exceptional-lower.md` §6): `mexc_*_pi4_weight_0` for $G_2$, $F_4$, $E_6$ (for $E_7$ and $E_8$ now `mexc_e_low_degrees`), `mexc_g2_pi3_weight_0`, `mexc_f4_pi3_weight_0`, `mspin_7_9_pi3_weight_0`, `mspin_7_9_pi4_weight_0`. $\pi_4(\operatorname{Spin}_{10})$ (§7 there) is the case $m=5$ of the families in the log above. $\operatorname{SL}_n$, $n\geq4$ (`proofs/motivic-groups-lower-weights.md` §8): `msl_third_unstable_low_*`. The values are ours. Each part was written in one session of Claude and gone through in another. The readers confirmed every value; they corrected one sentence on $\eta$ in weight 0, one wrong citation (for $\GWsh^4_4$, now proved in the note) and one false sentence on the stems of low weight, and supplied missing steps. The first session has read these.

- **Read for this**: Röndigs–Østvær, *Slices of hermitian K-theory and Milnor's conjecture on quadratic forms* (1311.5833v2), Theorems 4.18 and 5.5, statements only. The other locators as in the earlier logs.
- **Tests**: rational homotopy from the degrees of the groups; each value contracted against weight 1; the sequences of $\operatorname{SL}_2\to\operatorname{SL}_3\to\mathbb{A}^3\smallsetminus0$ and $\operatorname{SL}_3\to G_2\to S^{6,3}$, layer by layer; the rule at the prime 5 for $\operatorname{SL}_2$, $\operatorname{SL}_3$, $\operatorname{SL}_4$; $\pi_8$, $\pi_9$, $\pi_{10}$ of $\operatorname{Spin}(10)$. No test sees the splittings.
- **Lean**: only the families of $\operatorname{Spin}_7$ and $\operatorname{Spin}_9$ that have no motivic cohomology in their value have a statement, with `sorry`; the sheaves $\mathbf{H}^{i,j}$ and $\mathbf{K}^{\mathrm{low}}_j$ have no Lean term yet.

## Log, 2026-12-27 (Claude: the third sheaf of SL_3 and of S^{3,2}; SPEC §5.7)

44 items: `pi_5_s_6_3_weight_1` to `_7` and `weight_3_second_stem_stable` (§7), `pi_5_s_5_2_weight_1` to `_6`, `s_p_2_first_stem_low`, `s_p_2_first_stem_weight_3`, `s_p_2_first_stem_high` and `weight_2_second_stem_stable` (§8), `pi_4_s_5_3_weight_1` to `_7`, the rules `hopf_split_s_4_2` and `hopf_split_s_8_4`, `pi_4_s_3_2_weight_1` to `_6` (the last also states the value $\W/8$ in all higher weights), `mspin_7_9_pi4_low` and `mspin_7_9_pi4_weight_4` to `_6` (from §9 and §12 of `proofs/motivic-groups-proofs.md`, the values of $F_4$ and, at the prime 3, §5 of `proofs/motivic-groups-exceptional-lower.md`), `msl_3_pi4_weight_1` to `_7`, `msl_3_pi4_high`. The values are ours. The proof is `proofs/motivic-groups-small-rank.md`: the second stem of $S^{7,4}$ is stable, so the proofs for $n\geq4$ and $m\geq2$ hold for $n=3$ and $m=1$. Written in one session of Claude and gone through in another, which confirmed every value, corrected one false connectivity claim in the proof and supplied missing steps; the first has read these.

- **Read for this**: Asok–Bachmann–Hopkins (2306.04631v3), Theorem 6.3.3; Asok–Hoyois–Wendt III (1807.03365v1), Theorem 2.13. The other locators as in the earlier logs.
- **Tests**: $\pi_a(S^3)$ for $5\leq a\leq11$ and $\pi_a(\operatorname{SU}(3))$ for $6\leq a\leq11$ (one of these, $\pi_7(\operatorname{SU}(3))=0$, is an input that can be replaced); the rule at the prime $5$; the exact sequence of $\operatorname{SL}_2\to\operatorname{SL}_3\to\mathbb{A}^3\smallsetminus0$, layer by layer. No test sees the $\mathbf{I}^j$ or the splittings.

## Log, 2026-12-27 (Claude: G_2, F_4 and E_6 in lower weights; SPEC §5.7)

17 items: `mexc_g2_pi4_integral_weight_1` to `_7` and `mexc_g2_pi4_integral_high` (§5), weight 1 of `mexc_e6_pi4`, `mexc_f4_pi4_low`, `mexc_g2_pi4_low`, `mexc_g2_pi3_low`, `mexc_g2_pi3_weight_3` to `_6`, `mexc_g2_pi3_high`; and a sentence in `mexc_f4_pi4_weight_4`, whose top extension splits over the fields named there. The values are ours. The proof is `proofs/motivic-groups-exceptional-lower.md`, written in one session of Claude and gone through in another, which found one error (that extension) and supplied missing steps; the first has read these. A third session went through the part on $\operatorname{Spin}_7$ and $\operatorname{Spin}_9$, confirmed it and supplied two steps.

- **Read for this**: Asok–Hoyois–Wendt, *Generically split octonion algebras* (1704.03657v1), Theorem 2.3.5; Asok–Bachmann–Hopkins (2306.04631v3), §4.3, where Morel's suspension theorem is quoted (his text was not opened). The other locators as in the earlier logs.
- **Tests**: the groups over $\mathbb{C}$ against $\pi_a(G_2)$, $6\leq a\leq9$, and $\pi_a(F_4)$, $5\leq a\leq8$; only $b\leq4$ for $G_2$ is in the range of the comparison theorem, the rest is an observation. The rule at the prime $3$ gives the same layers for $\pi_3(G_2)$.

## Log, 2026-12-27 (Claude: the second and third unstable sheaves of SL_n and Sp_2m in lower weights; SPEC §5.7)

45 items. 35 families: `msl_second_unstable_w0_*`, `_wm1_*`, `_wm2_*`, `msl_third_unstable_wm2_*`, `_wm3_*`, `msp_second_unstable_even_w1` to `_wm3`, `msp_second_unstable_odd_wm1` to `_wm3`, `msp_third_unstable_*_wm1` to `_wm3`; and `msl_second_unstable_w1_3_mod_4_not_3`, `_w2_3_mod_4_not_3`, which state for $3\nmid n$ what two older families prove. From §6 of the note: the families `msl_second_unstable_low_*` and `msp_second_unstable_*_wm4` and the entries `pi_3_s_3_2_weight_0` to `_3`. The classes of $n$ and $m$ that do not occur in the tables stand in the statements. The values are ours. The proof is `proofs/motivic-groups-lower-weights.md` §1 to §5, written in one session of Claude and gone through in two others, one for each group: they found no error in the values, corrected sentences of the proof and of its tests, and supplied missing steps. §6 was gone through by a third, who found no error in the values and showed that the extension by $\mathbf{K}^{\mathrm{ind}}_j$ splits. The first session has read all these.

- **Read for this**: Du (2612.28733v1), Proposition 7.12 (pp. 35–36), a preprint; Röndigs–Spitzweck–Østvær (2103.17116v1), Theorem 1.2 with the text after it (p. 4), Theorems 2.38 (p. 19) and 5.8 (p. 38); Weibel, *The K-book*, Chapter VI (2012), Theorem 4.1, 4.3.1 and 4.3.2. The other locators as in the logs of 2026-12-26.
- **Tests**: each value contracted against the next weight; the congruences for $3\leq n<400$ and $2\leq m<400$; the orders of the torsion of $\pi_a(\operatorname{SU}(n))$ and $\pi_a(\operatorname{Sp}(m))$ in the range of the comparison; the rule at odd primes for $\operatorname{SL}_4$ and $\operatorname{SL}_5$. For §6: the exact sequences of $\operatorname{SL}_2\to\operatorname{SL}_3\to\mathbb{A}^3\smallsetminus0$ and $\operatorname{SL}_3\to\operatorname{SL}_4\to\mathbb{A}^4\smallsetminus0$, layer by layer, and $\pi_3(S^{3,2})\otimes\mathbb{Q}$ after Asok, Fasel and Hopkins. No test sees the $\mathbf{I}^j$, or whether $\KM_1/m$ splits off.
- **Lean**: the values without $\mu_m$, $\mathbf{I}^j$, $\mathbf{K}^{\mathrm{ind}}$ and $\mathbf{H}^{0,2}$ have a statement with `sorry`.

## Log, 2026-12-26 (Claude: the third unstable sheaf of SL_n in weight n; SPEC §5.7)

Four families, `msl_third_unstable_wm1_*` (the cases $n\equiv0,1,3\pmod8$ stand in the statements of the families for $n\equiv4,5,7$). The values are ours, and so is the lemma they use (over a field that contains $\overline{\mathbb{Q}}$, $H^{i,j}(F;\mathbb{Z})$ is divisible for $i<j$). The proof is `proofs/motivic-groups-next-weight.md` §5 and §6, gone through step by step in another session of Claude, which found no error in the values and supplied missing steps; the first session has gone through these.

- **Read for this**: Jannsen, *Weights in arithmetic geometry* (1003.0927v1), §2 (pp. 3–4), a survey that cites Deligne, whose papers we did not open; Weibel, *The K-book*, Chapter VI (2012), 4.3.1 and 4.3.2; Röndigs–Spitzweck–Østvær (2103.17116v1), Lemma 3.19 (p. 29). The others as in the next log.
- **Tests**: one contraction gives the values of weight $n+1$. Over $\mathbb{C}$ the torsion $\pi_{2n+1}(\operatorname{SU}(n))$ is an input. The congruences were checked for $4\leq n<400$. The four Lean statements (with `sorry`) compile in the full Lean build. Neither test sees the summand $\mathbb{Z}/2$, or whether $\KM_1/(n+1)!$ and $\KM_1/2$ split off.

## Log, 2026-12-26 (Claude: the third unstable sheaf of SL_n in weight n+1; SPEC §5.7)

Four families, `msl_third_unstable_w0_*` (the cases $n\equiv1,3\pmod8$ stand in the statements of the families for $n\equiv5,7$). The values are ours; the proof is `proofs/motivic-groups-next-weight.md` §4, gone through step by step in another session of Claude, which found no error in the values and supplied missing steps; the first session has read these.

- **Read for this**: Röndigs–Spitzweck–Østvær (2103.17116v1), Theorems 1.1, 2.32, 2.38 and 5.8 and Remark 5.10 with the text on $\eta_{\mathrm{top}}^2/\eta$ (pp. 39–40). Levine 1989 as in the next log. The comparison with $\operatorname{SU}(n)$ is `sl_unstable_betti_divisible` of the atlas, which rests on preprints.
- **Tests**: over $\mathbb{C}$ the orders are those of $\pi_{2n+2}(\operatorname{SU}(n))$; for even $n$ the group structure is an input. One contraction gives the values of weight $n+2$. The congruences were checked for $4\leq n<400$. No test sees the layers $\KM_j/m$ with $j\geq1$ or their extensions beyond what the contraction shows.

## Log, 2026-12-26 (Claude: the third unstable sheaf of Sp_2m in weight 2m+2; SPEC §5.7)

Two families, `msp_third_unstable_even_w0` and `msp_third_unstable_odd_w0`. The values are ours; the proof is `proofs/motivic-groups-next-weight.md` §3, gone through step by step in another session of Claude. It found no error in the values, supplied missing steps, and settled the outer extension for even $m$ ($(\mathbb{Z}/2)^2$ splits off, $\KM_1/2$ does not); the first session redid that argument.

- **Read for this**: Levine, *The indecomposable $K_3$ of fields* (Ann. Sci. ENS 22, 1989, the published version on Numdam), Theorems 4.12 and 4.13 and Corollaries 4.4, 4.6 and 4.14 with their proofs; Röndigs–Spitzweck–Østvær (2103.17116v1), Theorems 1.2, 2.38 and 5.8 with the proof of 5.8 (p. 38). The other sources are those of the two entries below.
- **Tests**: over $\mathbb{C}$ the value for odd $m$ is $\pi_{4m+4}(\operatorname{Sp}(m))=\mathbb{Z}/2$; for even $m$ that group is an input. One contraction gives the values of weight $2m+3$. The congruences were checked for $2\leq m<400$. No test sees $\KM_4/2$, $\mathbf{I}^3$ or the splittings.

## Log, 2026-12-26 (Claude: the third unstable sheaf of SL_n in weight n+2; SPEC §5.7)

Four families, `msl_third_unstable_w1_*` (the cases $n\equiv1,3\pmod8$ begin at $n=9$ and $11$, outside the table, and stand in the statements of the families for $n\equiv5,7$), and a sentence on the splitting in `msl_third_unstable_w2_*`. The values are ours; the proof is `proofs/motivic-groups-next-weight.md`, written in one session of Claude and gone through in another, which found one error (for $n\equiv7\pmod8$ an extension does not split), corrected before the entry.

- **Read for this**: Röndigs–Spitzweck–Østvær (2103.17116v1), Theorems 1.1, 1.2 and 5.8 and Remark 5.10 again, and Theorem 2.32 (p. 17: $\pi_1$ of $\mathbf{KQ}$ is generated by $\eta_{\mathrm{top}}$ in weights below 2, in their grading); Weibel, *The K-book*, Chapter VI in the author's file of 2012, Theorem 4.1 and Corollary 4.1.1 (p. 16), §5 up to 5.3.1 (pp. 23–24). The other sources are those of the entry on weights $\geq n+3$.
- **Tests**: over $\mathbb{C}$ the orders are those of $\pi_{2n+3}(\operatorname{SU}(n))$; one contraction gives the values of weight $n+3$; the congruences for the attaching maps were checked for $4\leq n<400$.

## Log, 2026-12-26 (Claude: our own values for the split groups; SPEC §5.7)

Statements read at the locators, in general not their proofs. arXiv versions; the published ones were not compared. The values are ours: written in one session, gone through step by step in another. The proofs: `proofs/motivic-groups-proofs.md`, `proofs/motivic-groups-odd-primes.md`.

- **For $S_n$ and $G_2$**: Röndigs (2103.11831v3), Theorem 4.8 and Corollary 4.9 (pp. 20–23); Feng–Yang–Yin (preprint, version 2, the LaTeX source), §2, Corollaries 6.1, 6.3 and §7; Asok–Fasel–Williams (1804.05030v2), Theorem 2.3.8.
- **For the integral values**: Asok–Bachmann–Hopkins (2306.04631v3), Theorems 2.2.30 and 7.2.1; Asok–Fasel (1204.4538v3), Theorem 2.2, Lemma 3.5, Corollary 3.11, Theorem 3.14; Asok–Fasel (1204.0770v5), Theorem 3.3, §4.1, Proposition 4.4; Asok–Fasel (1403.4588v2), Theorems 2 and 5; Asok–Hoyois–Wendt III
  (1807.03365v1), Theorems 2.6 and 2.13, Lemma 2.9, Example 2.10; Asok–Hoyois–Wendt (1704.03657v1), Corollary 3.4.3, Lemma 3.2.1; Déglise–Fasel (1903.11679), Theorem 4.3.2, Corollary 4.3.8; Asok–Fasel–Hopkins (1909.05185v3), 4.3.9, 4.3.11 and §5.1, which quotes Suslin 1977 (not opened); Riou (0907.2710v2), §5.3;
  Isaksen (math/0106158v2), Theorem 2.6, Corollary 2.7; Weibel's K-book, VI.4.3.2.
- **On page images**: Kervaire 1960, pp. 161–162; Mimura 1967, pp. 132–133; Adams 1966, pp. 41, 44, 46, who quotes the 3-stem from Toda's tables.
- **For the comparison over $\mathbb{C}$**: Bachmann–Engelmann–Mattis (2511.07064v1), Theorem C, 6.51; Levine, Theorem 7.1; Gheorghe–Isaksen, 4.5; Stahn, 5.8 and 5.9.
- **Away from small primes**: Bachmann–Hopkins (2611.02320v1), Lemma 2.7, Corollaries 2.17 and 2.35; Asok–Bachmann–Elmanto–Hopkins (2501.15651v1), Theorems 1.1 and 7.14; Kahn 1993, Théorème 1 (p. 140); Berrick–Karoubi–Schlichting–Østvær (1011.4977v3), Theorems 2.2 and 3.7; Bhatt–Clausen–Mathew (2001.11622v2), §3;
  Du (2612.28733v1), Theorem 7.14. *Not opened:* a source for the Adem relations of the motivic Steenrod algebra at odd primes.
- **Tests**: 462 values against the compact groups, the real points and each other, without a conflict; they see orders and ranks, not extensions or maps. Of 119 errors planted in single cells they found 118.

## Log, 2026-12-26 (Claude: Wendt's Proposition A.3 for even n)

- **Wendt** (arXiv 1810.04228v1, the only version): §2.3, §3 with Proposition 3.3, Propositions 2.9, 4.1 and A.3 with their proofs, Remarks A.4 and A.5, in the text layer. For even $n$ the map $\pi_n(V_{2,2n+3})\to\pi_{n-1}(V_{2,2n+1})$ is $\eta$, not $0$: correction `wendt_2018_proposition_a_3_even`.
  This replaces what the log of 2026-12-25 says about even $m$ in `mspin_first_unstable` and the families after it.
- **Asok–Fasel** (arXiv 1204.4538v3): Lemma 3.5 (p. 14) with its proof.
- **Our own steps**: that $\pi_n(V_{2,2n+3})$ is generated by $\operatorname{SL}_{n+1}/\operatorname{SL}_n$; the vanishing in weight $m$, by the argument of Adams and Atiyah with the Adams operations on $K_0$ (sketch in `mspin_first_unstable_weight_m_2_mod_4`). Tested on `kervaire_1960_so` for $n=6$ and $n=10$, and on $\pi_2(\operatorname{Spin}_7)$ for $n=4$.

## Log, 2026-12-25 (Claude: the real forms of the groups; SPEC §3.17)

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
- `data/ext/stem-bounds-2.json`, column `bound_with_tmf`: computed again from the published files; no contradiction with the published differentials to stem 90 with the $d_3$ known to stem 0, 60 and 90, none with Lin–Wang–Xu in the stems 91 to 127 (`proofs/stem-bounds.md` §3a).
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
- **68 bounds for the stems 91 to 158** (`data/ext/stem-bounds-2.json`, `proofs/stem-bounds.md` §5, at the end): the outcome, what they depend on and what was not covered stand there. *Corrected:* a gap in the general statement of §3a that no class to stem 160 falls into; three sentences on the published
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
  (Zenodo 14272279), from stem 91 to stem + filtration 261: no contradiction; the one bidegree where a $d_3$ differs, (173,22), is explained in `proofs/stem-bounds.md` §4. No bound lies below the upper ends of `stem-ranges-lwx-2.json`.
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

## Log, 2026-12-26 (Claude: the period of the $a$-torsion over $C_2$; the names on the Ext pages)

- **`beyond_c2_a_torsion_period`, erratum `behrens_shah_thm_7_4_period`.** Both said that no source read states the period $2^{\gamma(s+1)}$. Two do, read on page images: Bredon 1967, Theorem (p. 270; journal scan, sha256 `71eaf816992378b8`):
  $\pi^*_{n,k}\approx\pi^*_{n,k-j}$ for $2^{\Phi(n+1)}\mid j$, best possible when $n+1\equiv0,1,2,4$ mod 8, announced without proof; Guillou–Isaksen (arXiv 2404.14627v1, sha256 `525de2eb1a2d6dbc`), Notation 3.8, Theorems 3.9 and 3.10,
  Proposition 3.11 and the proof (p. 11), which take the periodicity of the free part from Bredon. Our argument by James periodicity stays as a second one.
- **`/ext/classical/`, `/ext/motivic-c/`.** Two names were equated where one was only right up to other classes, for example "h₁²d₀ = h₀⁴h₁h₄" in stem 16, where the right-hand side is 0. The names are now multiplied out as elements
  (`label` in `web/lib/ext.mjs`). Test: 2,013 published names (Isaksen–Wang–Xu) are also reached as products, and none contradicts its class.

## Log, 2026-12-26 (Claude, five entries for the Corrections page)

All read on the page images; they were found by the readers of the essays and read again for the entries.

- `Ravenel1984`, Theorem 8.15 (p. 393): (c) has "dimensions 1 and 2", (b) and (d) give 0 and 1 | erratum ravenel_1984_8_15_cokernel_dimensions
- `Ravenel2003`, Theorem 4.4.47 and the paragraph before it (p. 143): two indices differ, and the degrees fit the paragraph | erratum ravenel_2003_theorem_4_4_47_indices
- `MimuraToda1991`, Chapter VI, Theorem 7.15 and Remark 7.16′ (p. 362); `KachiNagoya1968` p. 109 in the text layer only | erratum mimura_toda_1991_pi_23_e8 (the argument from Theorem 7.15 is ours)
- `Isaksen2019StableStems`, Table 24 (arXiv v2, p. 120): the published version was not compared | erratum isaksen_2019_table_24_row_21_6
- `LinWangXu2024`, §1 (v2, p. 2) | erratum lin_wang_xu_2024_h_j_survival

## Log, 2026-12-26 (Claude, two entries for the Corrections page, found while working on the stems 85 and 129)

- `isaksen_wang_xu_2023_lemma_5_26_weight`: arXiv 2001.04511v3, p. 41 and p. 112 on the page image, Lemma 5.50 (p. 45) and Table 4 (p. 106) in the text layer.
- `isaksen_wang_xu_2023_table_12_filtration`, `isaksen_wang_xu_2023_table_15_weight`: the same version, p. 120 and p. 125 on the page image; the right degrees in Tables 6, 7 and 18 (pp. 112, 114, 128) in the text layer, and
  by hand from the degrees of $g$, $m$, $h_1$, $h_4$ and $D_3$. Found by a session that compared the tables with ours.
- `davies_2026_corollary_4_4_gap`: arXiv 2511.02324v2, pp. 2–3 and 13–18, p. 16 on the page image. **Our own step**, unrefereed: Corollary 4.4 fails in stem 130. Computed from the tables of
  Belmont and Wang: the 2-line there is $\mathbb{Z}/9$, and $\beta_1$ times its generator is $\pm\beta_4\beta_{6/3}$. Not claimed: that the two products in stem 129 vanish. The second step (Proposition 4.3, $j>3^{n-1}$, p. 17 on the
  page image) was found by one session and checked by another; no counterexample is known there. Indices by Miller–Ravenel–Wilson, Theorem 2.6.

## Log, 2026-12-26 (Claude, Opus 5.6): stems beyond 127, generators at 3 to stem 45

- **Ranges for the stems 91 to 173.** Lin–Wang–Xu, arXiv 2412.10876v2 (text layer), §§2.1, 3.1, 4: the table of the sphere goes to $t=261$, every differential has a machine proof, an empty `diff` is undetermined; no last stem is named. Their number of classes is that of our own table in every bidegree of the stems 1 to 177 with
  $t\leq261$. No range lies above a bound of `stem-bounds-2.json`. The proofs were not rerun.
- **Twelve bounds lowered by 1** with the full map to tmf (`proofs/stem-bounds.md` §3a), the twelve that the second reader of 2026-12-25 had predicted with a program of its own. The blind tests pass with $d_3$ known to stem 0, 60 and 90.
- **Toda 2003**, pp. 51–55, 60, 61 on renderings of the scan (PDF 58–62, 67, 68): Theorems 5.2 and 5.3, (5.4.1) to (5.4.3), table 5.6. Entered: `unstable_elements_3_primary_stems_33_to_45`. The orders agree with every value of the atlas at 3 in these stems, the stable ones with `stable_elements_30_to_60`. At $(9,45)$ the element
  $P(\bar Q^5(\beta_2))$ is the one that table 5.6 leaves out (erratum `toda_2003_cell_9_45`).
- **Names in the stems 30 to 32.** Barratt–Mahowald–Tangora 1970, Proposition 3.1.1 (p. 311, rendered): $\langle\nu,\sigma,\bar\kappa\rangle$ is detected by $n$, with zero indeterminacy. Miyauchi–Mukai 2017, Proposition 7.2 (p. 383, rendered): $\kappa^*$ is this bracket; (3.40) (p. 346, rendered): $\eta\rho_3=\sigma\mu_3$; p. 384 (text layer):
  $\omega^*,\kappa^*,\rho_3$ generate $\pi^s_{31}$ at 2. Our conclusions: $\theta'=\theta_4$, since the 2-primary 30-stem has order 2; $\omega^*$ is $\eta\theta_4$ and $\rho_3$ an odd multiple of $\rho_{31}$, up to other elements. Left open: $\overline{\nu\bar\kappa}$ and $\bar{\bar\sigma}$ in stem 32.
- **Thomeier 1966**, Satz 1.7 (c) (p. 228, page image), with **Hill–Hopkins–Ravenel** (arXiv 0908.3724v4), Theorem 1.5 (p. 3, rendered): the Whitehead square on $S^{n+1}$ is not divisible by 2 unless $n$ is 1, 2, 6, 14, 30, 62 or 126. So 15 groups in the stems 38, 46, 54, 70 and 78 are known; entered in
  `thomeier_near_stable_stems_34_89`, their orders are those entered before. The stem 62 stays open.
- **Toda 2003**, pp. 70–72 and 74 (scan, PDF 77–79 and 81): Theorem 6.4, Proposition 6.3 and table 6.5 for $k=76,77$. Entered: the 32 cells on which both cases of Proposition 6.3 agree (`toda_2003_3_primary_stems_76_77`). At $(17,77)$ the table has one dot more than the theorem; not entered.
- **Belmont–Isaksen, Tables 5, 7 and 8** (arXiv 2001.03606v1, pp. 26–30), completeness against `scripts/tables/ext_motivic_r.py`: each of our 621 Bockstein differentials (stem + filtration to 45, coweight to 13) starts at a multiple of a printed source, on the same page (`tests/test_ext_motivic_r.py`). Hidden extensions by $h_0$ and $h_1$ (coweight to 12,
  stem + filtration to 40), compared by names, the last 16 by hand: all follow from printed rows but the one at $(21,5,11)$, which the proof of Lemma 8.11 cites from Table 8 and Table 8 lacks (p. 30, rendered).
- **Kong–Ma–Xu–Zhang** (arXiv 2612.32689v1), Theorem 1.1 (p. 4) and Corollary 1.2 (p. 7) rendered, Theorems A and B (pp. 1–2) in the text layer: note `c2_stems_elements_of_large_order`. **Davies** (arXiv 2511.02324v2), Theorems A and C, Table 1 (pp. 2–3, rendered): family `davies_144_periodic_3_primary`. In (1.4) the paper prints
  $\beta_{6+9w/9}$ once; read as $\beta_{6+9w/3}$, and the list of stems is the same without that factor.
  Corrected on the same day, before publication, after a hint from a second reading: the proof of Corollary 4.4 (p. 16) has a gap, and with it Proposition 4.7, which Theorem C needs. The classes 49 and 129 mod 144 rest only on it and are
  taken out (33 classes before, 31 now). 24 follow from Proposition 4.2 (p. 15, proof read), seven from **Carrick–Davies** (arXiv 2410.02564v3), Theorem A (p. 4, rendered).

## Log, 2026-12-26 (Claude, the bounds with the cofibre of τ to stem 180)

- **The table** `algnov-180.csv` (SHA-256 `52b21375ac8facb2`…; stems to 180, Adams–Novikov filtration to 40, all $d_r$ with $r\leq15$; 3 hours, 46 GB). It equals the table to stem 150 on its range. Its $E_2$ is what the table over ℂ predicts in all 42,195 tridegrees where that one reaches, all 2,436 differentials of the machine table
  (Zenodo 6987227, to stem 120) are in it, the $h_1$-towers are those of Andrews and Miller, and the 1-line has the known orders to weight 90.
- *Not compared:* the differentials beyond stem 120, for which we know no published table of the cofibre. Evidence for them is indirect, from the sphere, in the next point.
- **The bounds** (`stem-bounds-2.json`). 20 of the 86 are smaller, all in the stems 152 to 176, none is larger. (The twelve bounds lowered with the full map to tmf the same day are others; the file has both.) Blind, with the published $d_3$ only to stem 0, 30, 40, 60, 75 and 80: as before, nothing wrong and nothing too many. Against Lin, Wang and Xu (Zenodo 14272279), from stem 91 to stem + filtration 261: no contradiction; the one bidegree
  where a $d_3$ differs is still (173,22), `proofs/stem-bounds.md` §4.
- Which differentials of `algnov` alone the bounds rest on was searched again: 38 places and two towers on the 1-line (`proofs/stem-bounds.md` §5). From 34 of the 38 Lin, Wang and Xu have a differential of the same length in the sphere.
- *Not covered:* nobody has read the new bounds a second time, and no person has reviewed `algnov`.

## Log, 2026-12-26 (Claude, the large Ext table to stem + filtration 269)

- **The table** `motivic-c-large.csv.gz`: 268,488 classes, by `cmot` at `bc1744f507`. It contains the table to 267 unchanged. At τ = 1 the number of classes is the published one (Zenodo 8021736) in all 35,968 bidegrees of the stems 1 to 256, and that of Lin, Wang and Xu to stem + filtration 261.
  The checks of the tables of the sphere and of $C\tau$ against each other (exactness, the maps $i$ and $p$ with the products by the $h_i$) found nothing wrong.
- *Not compared:* over ℂ there is no published table beyond stem + filtration 132 that we know.
- **The bounds** (`stem-bounds-2.json`), computed again: 124, 125, 163 and 164 lower by 1, none higher, stem 177 new. Blind with the published $d_3$ to stem 0, 30, 40, 60, 75 and 80: nothing wrong, nothing too many. Against Lin, Wang and Xu: no contradiction, the one difference is still (173,22).
  The search for what the bounds rest on gives the same places of `algnov` as with the table to 267 (`proofs/stem-bounds.md` §5).
- *Not covered:* nobody has read the bound for stem 177 or the four lower ones a second time.

## Log, 2026-12-26 (Claude, Opus 5.6): faults and additions found while writing the eighteen essays

Page images unless "text layer" is said. No proof was checked.

- **Voevodsky's conjecture on the slices** (`voevodsky_slices_of_the_sphere`). Röndigs–Spitzweck–Østvær, arXiv 1604.00365v2: §2 (p. 4), Definition 2.1 and Remark 2.2 (p. 5), Theorem 2.12 (p. 10): the slices of the $\Lambda$-local sphere for every compatible pair $(S,\Lambda)$. Bachmann–Hopkins, arXiv 2611.02320v1, Theorems 7.2 and 7.3 (p. 57, text layer): $\mathrm{MGL}/(t_1,t_2,\dots)\simeq H\mathbb{Z}$ over every scheme.
  **Our step:** so $(\operatorname{Spec}F,\mathbb{Z})$ is compatible for every field $F$, and the conjecture holds integrally over fields of characteristic $p$; not refereed, and it rests on a preprint.
- **Rule `abh_p1_freudenthal_iso`.** Asok–Bachmann–Hopkins, arXiv 2306.04631v3, Remark 6.3.2 and Theorem 6.3.3 (p. 67). The example $\mathbb{Z}\to\GW$ has $q=0$, $m=0$, outside the range $m\leq q-2$: it refutes the rule without this bound, not without $q\geq2$.
- **Dimension 126.** `LinWangXu2024` has `proofs_unchecked` now (SPEC §5.3); arXiv lists it as a preprint, v2 of February 2025, without a journal (looked up today). Entries say so by themselves; the notes, problems, essays and the Ext page that name dimension 126 as settled say so in words. No status changed.
- **Ravenel 2003**, p. 143 (author's PDF): Figure 4.4.46, the text after it and Theorem 4.4.47. Two locators in the techniques said p. 144.
- **`research/spectra-reading.md`.** $\pi_{s,w}KQ=GW^{[-w]}_{s-2w}$, not $[w]$: with $[w]$, $\pi_{2,1}$ would be $GW^{[1]}_0=0$, against $\mu_2(F)$ (Ananyevskiy–Röndigs–Østvær, Proposition 4.4, as read before) and Bachmann's Table 1. The dimensions of Ravenel 1984, Theorem 8.15(c), are 0 and 1 there too.
- **`afh_alpha1_squared_realization_splits`** (new rule). Asok–Fasel–Hopkins, arXiv 2008.03363v3, Lemma 2.2.10 with its proof (p. 17), Remark 2.1.8 (p. 9, text layer). **Our step:** the splitting at $(9,6)$. Not claimed at $(9,5)$.
- **`bredon_two_cases_from_araki_iriye`** (new note). Araki–Iriye 1982: (1.5) (p. 4), p. 24, Theorem 8.7 (p. 25), Theorem 9.6 (pp. 27–28), Theorem 11.3 (p. 32). **Our step:** both arguments.
- **`mimura_toda_1991_e7_e8_low`** (new table, eleven integral groups). Mimura–Toda 1991, pp. 362 and 363. No disagreement with the atlas's components at 2, at 3 and at $p\geq11$. $\pi_{23}(E_8)$ is not entered: the book's value is an erratum of ours.
- **`read` fields** of Toda 1962, Dugger–Isaksen 2013, Mimura–Toda 1964 and Mimura 1967: extended by what was read for the essays on 2026-12-25; nothing new was read today.
- **Conventions**, the quick test: $\eta$ alone does not tell (sign, trivial) from (stem, coweight); $\eta_{\mathrm{top}}$ does. Computed from the table on the same page.

2026-12-26, five tasks on values (elements of order 3, stems beyond 90, generators, unstable groups, stable groups over ℝ):

- **`davies_144_periodic_3_primary`.** Carrick–Davies, arXiv 2410.02564v3, Theorems A and B (pp. 4–5), Proposition 3.6 (pp. 18–19), proof of Corollary 3.31 (p. 29), rendered; Belmont–Shimomura, arXiv 2109.01059v2, Theorem 6.5 (p. 20), rendered. Four more classes: 13, 23, 85, 95 mod 144.
  For 95 the printed proofs leave a step out, which we supply. **Our step:** that the elements in the stems ≡ 3 mod 4 are not in the image of J.
- **Ranges of `stem-ranges-lwx-2.json`.** Behrens–Mahowald–Quigley, Theorem 1.2 (arXiv v4, p. 4); Bruner–Rognes, Table 9.4 and the proof of Theorem 11.89 (preliminary version, pp. 338–341, 502), and arXiv 2105.02601v3, Remarks 1.3 and 1.4; Behrens–Hill–Hopkins–Mahowald, Table 1 and
  Proposition 12.1 (arXiv v4, pp. 44, 46); Isaksen–Wang–Xu, Tables 5 and 6 (arXiv v3, pp. 109, 110). The ranges are conclusions of ours. A second reading computed all 83 again from the published data; the lower ends were tested against the 88 known orders to stem 90.
- **Toda 2003** (scan, sha256 `43f6d32f0313`), pp. 7, 35–46, 55–74, rendered: Theorems 4.2, 4.3, 5.4, 6.1 to 6.4, (6.1.1), tables 5.6 and 6.5. Entered: 2915 generators in three tables, 61 groups in `toda_2003_3_primary_stems_58_79`, and the erratum `toda_2003_labels_of_classes`.
  All 790 values of the atlas in these stems agree with the generators. **Our step:** the lifts of order 3 in the stems 58, 62, 66, 70, 74 and 78.
- **Thompson 1990**, Theorem 1.3 (p. 537) and (3.4) to (3.8) (p. 552), rendered: the summand of the unstable alpha family in the stems 58 and 70.
- **`stable_elements_62_to_92`.** Isaksen–Wang–Xu, `Adams-classical-Einfty.csv`, stems 61 to 95, read by a program; Lin–Wang–Xu, `S0_AdamsE2_ss.csv`, for each of the seven classes left out; Ravenel, second edition online (sha256 `f3a092a9ba02c5df`), Tables A3.4 and A3.5 (pp. 369–370), rendered.
- **Names in stem 32.** Miyauchi–Mukai 2017 (sha256 `46ebb68741842bbb`), Theorem 1.1 (pp. 320–321), and Ravenel 3.3.1 to 3.3.6 (pp. 77–78, text layer). The matching is our conclusion, not refereed.
- **`metastable_groups_stems_51_89`, `metastable_groups_stems_61_67`, `metastable_stabilization_iso`** (2026-12-27). Mahowald, Memoir 72, Theorem I (p. 1, page image) and Table 4.1 (p. 6); Isaksen–Wang–Xu (2001.04511v3), Table 10 (the rows with $\theta_5$) and Lemma 6.24, text layer; Ravenel, 1.5.8 to 1.5.12 (pp. 26–29) and 3.3.14 (p. 83), text layer; Baer's data set v1.0.0. 233 groups and four families, our conclusion. Two independent programs found the same groups; the second reading repaired two steps.
- **`metastable_groups_stems_69_87`** (2026-12-27). Miller–Priddy, LNM 658, pp. 341–342 (sha256 `f0776dc1`…), page images: diagram (8), and $KO^*(C)=0$ in the proof of the Proposition, with reference to Snaith, whose text was not read. Isaksen–Wang–Xu, Lemma 5.46 and the places named above; Mahowald, Memoir 72, Table 4.1 (pp. 6–7). 56 groups, our conclusion; the second reader proved the new step.
- **`exact_orders_stems_34_50`** (2026-12-27). Mukai, Geom. Topol. Monogr. 13 (2008), as arXiv 0904.1006v1: Theorem 1 with Tables 1 and 2 (pp. 355–357) and the relations after Lemma 3.6 (p. 377), read; the proofs were not checked. Baer and James as for the tables above. 44 orders, our conclusion, judged by a second reader with a program of its own.
- **`metastable_groups_stems_51_89_wider`** (2026-12-27). No page was read for it beyond those of `metastable_groups_stems_69_87`: Miller–Priddy, p. 342; Isaksen–Wang–Xu, the places named; Mahowald, Memoir 72, Theorem I and Table 4.1; Serre. 99 groups, our conclusion; for 15 of them also Isaksen–Wang–Xu, Lemmas 5.16, 5.46, 5.61, 5.63 and 5.78 (text layer, by both readers), and $\pi_{33}(S^9)$ from the atlas, not read again in the paper. A second reader judged every group; its programs and those of the first are not in the repository. Not checked: the proof of $KO^*(C)=0$; the stable groups of Lin, Wang and Xu.
- **`unstable_groups_stems_33_50`** (2026-12-27). Amelotte (1707.04185v2), introduction (p. 1), Theorems 1.1 and 2.1 and the proof of Theorem 2.5 (p. 4); Theriault (0804.2359v1), Theorem 1.2 and Corollary 1.3 (p. 2) with the proof in §§2 and 3, text layer; the papers of Cohen, Cohen–Selick and Richter that they name were not read. Baer's data set v1.0.0, read by programs. Isaksen, *Stable stems* (1407.8418v2), Table 24 (p. 120), the row of $\eta\bar\kappa^2$. Mahowald 1982, the introduction (pp. 65–66); Snaith and Kuhn, cited there, were not read. 439 groups, our conclusion. Programs of ours and of second readers who tried to refute them agree in every group they reach; a few were done by hand. Baer's Ext groups, maps and proofs of differentials were computed again up to the stem 51.
- **`integral_unstable_stems_33_42`** (2026-12-27): 290 integral groups, the sum of parts that the atlas holds; `tests/test_integral_assembly.py` adds them again. No source was read again for it.
- **`toda_1966_5_primary_stems_43_50` and the same for 7, 13 and 23** (2026-12-27). Toda 1966, pp. 236–240, page images: Theorem 11.1 for $m\geq1$, $k<2p^2(p-1)-3$, and (11.3) to (11.9). 94 cells, our evaluation (`scripts/tables/toda_odd_parts.py`). The program gives again every cell of the older tables at $p=5$ to 19, and at $p=3$ to stem 32 all but the two of the erratum `toda_1965_1966_three_primary_stem_30_32`.
  Second way: Ext from the unstable lambda algebra (`scripts/tables/odd_lambda.py`) has one class for each group and no others, also at 11, 17 and 19, and no differential fits. Each group has order $p$, so no extension is open. The relations at odd primes are from memory, no source was read for them; $d^2=0$ and the known groups test them.
- **`integral_unstable_stems_43_50`** (2026-12-27): 223 integral groups, the sum of parts that the atlas holds, by `scripts/tables/integral_unstable.py`. The test adds them again and compares the odd parts with every integral group of the stems 23 to 50 that comes from elsewhere, most of them near the stable range.
- **`near_stable_groups_stems_35_87`.** Thomeier 1966 (sha256 `bc9c5e91ef2ca31c`), pp. 227–228, 231–233, 243–247, page images; the proofs were not checked. Ravenel, Theorem 3.3.5 and (3.3.6) (pp. 77–78), Theorem 3.4.1 (p. 86), rendered; Theorem 1.2.12 (p. 9), text layer. 57 groups, our conclusion.
  A second reading, with a program of its own for the lambda algebra, found no wrong group; two steps of the argument were completed after it.
- **Baer**, arXiv 2609.23984v1, Tables 4 and 5 (pp. 16–17), page images: 52 orders for $n\geq36$; 75 others agree with the groups of the atlas.
- Notes `two_primary_outside_j_30_to_32` to `two_primary_outside_j_58_to_60`, `two_primary_theta_5_brackets`, `two_primary_seen_by_tmf_65_to_90`: read on the rendered pages: Isaksen–Wang–Xu (2001.04511v3), Tables 5 (p. 109), 10 (pp. 116, 117), 15 (p. 125), 18 (p. 127), 21 (p. 131), 24 (p. 134), §2.1.2 (p. 15), Lemmas 7.18 and 7.20 (p. 69), 7.27 (p. 71), 7.138 (p. 89);
  Isaksen (1407.8418v2), Tables 19 (pp. 113–114), 23 (pp. 117–118), 31 and 33 (p. 123), Lemmas 4.2.25 and 4.2.26 (p. 59), 4.2.91 (p. 71); Bruner–Rognes (preliminary version), Table 9.4 (pp. 338–339), Theorem 11.61 (pp. 461–463) and the proof of case (34) (p. 471), Theorem 11.80 (p. 493), Propositions 11.82 to 11.87 (pp. 498–500), Theorem 11.89 (pp. 501–502).
  What we combine is named in each note's verification.
- **`c_motivic_elements_to_20`** and the relations `c_motivic_product_…`. Rendered: Isaksen, *Stable stems* (1407.8418v2), Table 1 (p. 95), §1.7 remark (3) (p. 8), Table 8 (p. 99), Table 20 (p. 115), Tables 24 to 35 (pp. 120–124), proof of Lemma 4.2.17 (p. 58); Isaksen–Wang–Xu (2001.04511v3), Table 1 (p. 97);
  Gheorghe–Isaksen (1505.01476v1), Theorems 4.5 and 4.8 (p. 6), Proposition 2.4 (p. 4). **Our steps:** orders, realizations and multiples by τ, compared cell by cell in `tests/test_c_motivic_elements.py`.
- Lundell, LNM 1509 (publisher's PDF, SHA-256 begins `1bf7c65a8b2f1c57`), read on the rendered page: James numbers W{n,k}, X{n,k} (pp. 252-253); $\pi_{2n-1+k}(\operatorname{SU}(n))$, $k\leq10$ (pp. 254-255); $\pi_{4n+1+k}(\operatorname{Sp}(n))$, $k\leq15$ (pp. 256-257); $\pi_{n-2+k}(\operatorname{SO}(n))$ (pp. 258-261). A survey; proofs not read. `tests/test_lundell_tables.py` holds the formulas.
- Ôguchi 1964, scan, rendered: (6.1) p. 94, Theorem (6.6) with footnote p. 96, Theorem (7.10)(3) and Proposition (7.11)(7) p. 103.
- Yang et al. 2026, arXiv v4, Proposition 10.8.1 and its proof, p. 132: the odd parts of $\pi_{25}$ of $\operatorname{Sp}(3)$ and $\operatorname{Sp}(4)$.
- **Our own steps**, unrefereed: `su_2n_plus_9_from_next`, `sp_4n_plus_13_integral`, `sp_4n_plus_15_integral`, and the general forms in the errata.
- **§10 of `proofs/tau-multiples.md`**: read by another instance of Claude; no step refuted, four completed. The statement on décalage: Levine, arXiv 1311.4179v3, Proposition 6.3 (p. 34), and Antieau, arXiv 2411.09115v1, Theorem 1.1 (p. 2); the Tot tower as an Adams tower: Mathew–Naumann–Noel, arXiv 1507.06869v2, Proposition 2.14 (p. 10).
  The statements were read on the rendered page, not the proofs.
- **Stem 105 at 2.** The multiplications by $\nu$ on the cofibre of $\tau$ in stem 95 agree with the published tables of Isaksen, Wang and Xu (Zenodo 6987227), made by another program with the same method. The step that excludes $x_{98,14}$ was computed a third time from the raw tables; Isaksen–Wang–Xu, arXiv 2001.04511v3, Lemma 5.35 (printed p. 42), read as rendered. It agrees with the condition found by another way in the work on `proofs/stems-push.md`.
- **Second readings, 2026-12-26.** The odd parts of the 12 groups in `su_2n_plus_9_from_next`, `sp_4n_plus_13_integral` and `sp_4n_plus_15_integral`, and the odd-primary formulas behind the errata `lundell_1992_su_k10_odd_part` and `lundell_1992_sp_k12_primes_5_7`, were found again from K-theory and Bott periodicity; the exact 2-groups rest on Lundell alone.
- **`gant_williams_alg_closed_char0_from_c`.** Gant–Williams, arXiv 2510.10033v3, rendered: Theorem 1.1 and (1) (p. 2), the sentence after (7) and Proposition 3.1 (p. 8), Corollary 3.2 (p. 10), Corollary 3.3 (p. 11), Remarks 3.7 and 3.8 (p. 13). The rule puts Corollary 3.2 together with the independence
  of the completions from the field, which the paper quotes from Röndigs–Østvær; this step is ours, and Röndigs–Østvær's theorem was not read. The sentence of the log of 2026-12-25 that such integral groups are not entered no longer holds.
- **`data/ext/motivic-c-adams-2.json`.** Isaksen–Wang–Xu (arXiv 2001.04511v3), Tables 4, 6, 7, 14, 15, 18, 21 and Theorems 5.1, 5.7, 5.37, and Isaksen, *Stable stems* (arXiv 1407.8418v2), Tables 8, 20, 25, 27, 29, 31 and Propositions 4.1.8, 4.1.14, 4.1.19, 4.1.24, rendered, for the stems 0 to 23.
  The two agree. The last page that follows gives the 2-primary part of every group over ℂ that the atlas has in the stems 1 to 22 (`tests/test_ext_motivic_c_adams.py`).
- **Copies whose hashes left the public notes** (first digits of SHA-256): `goodwillie_tower`, journal version `e8ce1b87b60a`; Andrews 2014, preprint `4ddb7b95bb165d55`; Hornbostel, arXiv 1511.07292v4 `4305a8487765e3d5`; Hatcher, online edition `bebb3032bf9021b9`; Toda 1962, scan of the reprint `5d45d036e7f12a82`;
  Kochman 1990, scan `c6082ba28107`.
- **`c2_stable_pi_15_8`, `gi_bi_two_extension_stem_15_coweight_7`.** Balderrama, arXiv 2103.13895v3, Lemma 2.2.3 (p. 6), $E_{a,b}$ (p. 13), Table 1 (p. 22), rendered; Proposition 4.1.4 (p. 14). Guillou–Isaksen, arXiv 2404.14627v1, Figures 14.5 (p. 99) and 14.6 (p. 107), rendered,
  two readers, each of whom knew the count of 14 classes beforehand. Belmont–Isaksen, arXiv 2001.03606v1, Table 1 (p. 3) and Table 9 (p. 31), text layer. **Our steps:** the whole argument in `proofs/c2-stem-15-8.md`; a second instance of Claude, asked to refute it, found no wrong step (2026-12-26).
- **`r_stems_adams_8_11`.** Belmont–Isaksen, arXiv 2001.03606v1, Tables 10 to 16 (pp. 33–35), rendered; Theorems 8.6, 8.13, 9.3, 9.8, Proposition 9.1, Lemma 9.10, Remark 2.2 and Corollaries 3.5 and 3.8 for their statements; p. 2 and p. 22 for the completeness of Tables 14 to 16. The published version was not
  compared. The groups are conclusions of ours (`scripts/tables/ext_motivic_r_groups.py`), compared with 95 known groups; the arguments for single cells of degree 11 are not tested by that. A second instance of Claude read the rules with the task to refute them, ran the program again and found no wrong step; gaps in the text were closed.
  Belmont–Isaksen–Kong, arXiv 2204.05937v1, Figure 17 (p. 39), rendered: the orders of the $v_1$-periodic part in degree 11 agree in the stems 14 to 23.

2026-12-26, second round (suspected misprints, second readings, stem 105):

- **Morel**, manuscript (sha256 `748029293918976f`), pp. 46–47, 53–59, 70, 74–81, and Chapter 2 of the book (`8564ac1eaa3488fa`), pp. 37, 43, 44, 46, rendered: five errata. Chapter 3 of the book was not seen.
- **Colliot-Thélène–Hoobler–Kahn**, preprint (`c91cb86240562539`), pp. 15, 16, 18, 19, rendered: two errata. The printed volume was not seen.
- **Thomeier 1966** (`bc9c5e91ef2ca31c`), pp. 227–229, 234, 243–247, with Toda 1962, p. 188, rendered: `thomeier_1966_4_2`. **Our step:** that the two kernels are the same subgroup, so that the proof fails for every $l$.
- **Ormsby–Röndigs**, arXiv 1906.11670v2, pp. 2, 12, with Ormsby–Röndigs–Østvær, arXiv 1704.04744v1, pp. 3, 12, rendered: one erratum. The hypothesis of `or_eta_periodic_witt` was compared and stays.
- **Carrick–Davies**, arXiv 2410.02564v3, pp. 24, 25, 29, 30, with Miller–Ravenel–Wilson 1977, p. 477, rendered: one erratum.
- **Names in stem 32**, second reading: Miyauchi–Mukai 2017, Theorem 1.1 (pp. 320–321), and Ravenel 2003, 3.3.1 to 3.3.7 (pp. 77–78), rendered; the lambda algebra computed again with independent code. The leading words of $d_1$ and $q$ agree with the Hopf invariants in the source. $\sigma\mu_3=\eta\rho_{31}$ holds exactly.
- **$2\theta_4=0$ over $\mathbb{C}$**: Isaksen–Wang–Xu, arXiv 2001.04511v3, proof of Theorem 7.1 (p. 66).
- **The rules from Ext to the stems** (`research/stems-procedure.md` §5, `proofs/tau-extensions.md` §4, `proofs/tau-multiples.md` §1, §6, §7, §9): read by a second instance of Claude. None was refuted; a hypothesis missing in the text of one (B1!) was in the program. The new §10 of `tau-multiples.md` has had no second reader.
- **Stems 95, 96, 105, 106 at 2** (`proofs/stem-bounds.md` §6). Isaksen–Wang–Xu, Lemmas 5.35, 5.83 and the proof of Lemma 6.17; Lin–Wang–Xu's tables for the sphere and the cofibres of 2, η, ν and σ; arXiv 2412.10879v2, Fact 7.13 and Lemma 7.14, from the extracted text. The bounds are conclusions of ours.
  A second instance of Claude read the argument with readers of its own for the tables and found no fault; one multiplication by ν rests on our program alone.

2026-12-26, the atlas `classical_spectra` (ko, ku, tmf, the $K(1)$-local sphere). Statements only; no proof was checked. All pages rendered:

- **Bruner–Rognes**, authors' preliminary version, pp. 2, 114, 121, 131, 132, 333, 337–341 (Table 9.4 complete), 432, 435, 436, 501, 575, 579, 587, 592, 595. The published book was not compared. **Our step:** the integral groups of $tmf$, put together from the parts at 2 and 3; that the unit map to $tmf$ is one-to-one in low degrees, by comparing orders.
- **Behrens–Mahowald–Quigley**, arXiv 2011.08956v4, Theorem 1.2 (p. 4). **Bousfield 1979**, pp. 262, 263, 267–269. **Ravenel 1984**, pp. 391–393. **Barthel–Beaudry**, arXiv 1901.09004v2, pp. 33, 34.
  **Our step:** from Bousfield's connective $j$ to the $K(1)$-local sphere in the rules `unit_k1_*_onto`.
- **Compared** (`tests/test_classical_spectra.py`): the ranks for $tmf$ with the dimensions of modular forms in all 192 degrees; the orders for the $K(1)$-local sphere with the fibre sequence of $\psi^r-1$, degrees −18 to 191; the images of the unit maps with the stable stems. No contradiction.

## Log, 2026-12-26 (Claude, Opus 5.6): heights at odd primes, the rational K(n)-local sphere, chromatic splitting

- **Ravenel 2003**, on the page images of the author's file (book pages): 5.1.7 to 5.1.10 (p. 150), 5.1.12 to 5.1.16 (p. 151), 5.2.1 (p. 158), 5.3.5 (p. 166), the opening of §5.4 (p. 173), 6.2.10 (p. 196). Used for the least height of a class on line $s\ge2$ at an odd
  prime (`web/lib/odd.mjs`, `lowestHeight`; essay `the-chromatic-picture`). Our step, unrefereed: $\mathrm{Ext}^i(M_{m+1}^{j-1})=0$ for $i>n^2$ makes $v_m$ injective on $\mathrm{Ext}^i(M_m^j)$, where every element is killed by a power of $v_m$, so that group is 0; $n$ such steps
  lead from $M_n^0$ to $M_0^n$. With 5.2.1 and 5.3.5 the columns 0 and 1 give nothing on the lines $s\ge2$ in positive degrees.
- **Barthel–Schlank–Stapleton–Weinstein** (arXiv 2402.00960v2): Theorem A on the page image of p. 2; pp. 3 and 9–11 in the text layer. The degrees at heights 2 and 3 are our arithmetic.
- **Beaudry–Goerss–Henn** (arXiv 1712.08182v4): Theorems 1.1.6 (p. 4, text layer), Conjectures 1.1.10 and 1.1.11 (pp. 5–6, page images). **Barthel–Beaudry** (arXiv 1901.09004v2): Conjecture 2.20 (p. 14, text layer), 6.3 and Theorem 6.7 (pp. 47–48, page images).
  **Barthel–Mann–Ray–Schlank–Senger–Weinstein–Zhou** (arXiv 2611.27879v1): Theorem A, Corollary B, Theorem C (p. 3, page image). Entered: the problem `chromatic_splitting_conjecture`. No proof was checked.
- **Morava** (arXiv 1406.3286v2): the Proposition of §2 (pp. 2–3, page image of p. 3). The rows $n\le3$ were computed again from its recursion; $n=2,3$ agree with the paper. The Corollary on p. 4 is not used.

## Log, 2026-12-26 (Claude, Opus 5.6): rational stems over ℤ (C-25), the two halves of zeta

- **Weibel, The K-book**, Chapter IV in the author's file of 17 August 2012: Theorems 1.17 and 1.18 (Borel) on the page image of p. 12. For $F=\mathbb{Q}$ ($r_1=1$, $r_2=0$) the rank of $K_n$, $n\ge2$, is 1 for $n\equiv1\pmod4$ and 0 otherwise, and the same for $\mathbb{Z}$.
- **Dupont** (arXiv 2404.03770v2), pp. 19–20 on the page images: Theorem 5.1 (the regulator and $\zeta_F(n)$), (26), (29): over a number field $K_{2n-i}\otimes\mathbb{Q}$ has a piece of weight $n$ only for $i=1$. Used with **Déglise–Fasel–Khan–Jin**, Corollary 6.2 (read 2026-12-05), for
  `dfjk_rational_stems_spec_z` (now $\mathbb{Q}$ in $(s,w)=(-1,-n)$, $n\ge3$ odd) and the new `dfjk_rational_stems_spec_z_zero`. The steps that are ours are named in the entries. Borel's papers were not read.
- **Deligne–Goncharov** (arXiv math/0302267v2), (2.1.3), text layer; **Ravenel 2003**, Theorems 5.2.6 and 5.3.7, text layer; **Morava** (arXiv math/0306151v3, §4.2; arXiv 0908.3124v1, §1), text layer: only for the essay `two-halves-of-zeta`.

## Log, 2026-12-26 (Claude, Opus 5.6): four sections after Snaith

- **Snaith 2009** (scan), on the page images: Theorem 1.5.6 (p. 20), Theorems 1.8.6 and Corollary 1.8.8 (p. 31), §2.3 with Lemma 2.3.2 and Proposition 2.3.4 (pp. 44–46), Propositions 6.1.7 and 6.1.10 (pp. 122–124), Theorem 6.3.2 (pp. 129–130), Theorem 7.2.2 (p. 148); by OCR: §1.8.5 (p. 30),
  Proposition 2.2.7 (p. 43). The proof of Theorem 7.2.2 was not read, nor Knapp's.
- **The matrix in `hopf-fibrations` is ours.** In $\mathrm{KU}_n(\mathbb{RP}^n)$, $n=2t+1$, at the prime 2, $\psi^k$ is $k^{t+1}$ on the torsion, because $\psi^k$ is the identity on $K^0(\mathbb{RP}^{2t})$ for odd $k$. In $\mathrm{KU}_n(\mathbb{RP}^{n+1})\cong\mathbb{Z}/2^{t+1}=\langle y'\rangle$ one has $y=2y'$
  and $x=-vy'$ with $v$ odd, which gives $2c\equiv v(1-k^{t+1})$ modulo $2^{t+1}$. A program confirmed $\psi^k\psi^l=\psi^{kl}$ for $t\le8$ and odd $k,l<40$, and that for $t\le12$ a fixed class exists exactly if $k^{t+1}\equiv1$ modulo $2^{t+1}$. The normalisation printed in the book fails the first test; its condition on $k$ is the same.
- **Snaith 1979**, page images: Table 6.2 (p. 26), Theorems 9.1.1 and 9.1.2 (p. 79), Problem 3 (p. 142). **Gepner–Snaith** (arXiv 0712.2817v3), page images: p. 2, Corollary 3.10 (p. 16), Theorem 4.17 (p. 23); p. 1 in the text layer. No proof was checked. That no such description of KO or KQ is known to us rests on two short searches.
- **Snaith 2005** (arXiv math/0203293v1), p. 2, page image: the definition of $w_{n+1}(\mathbb{Q})$. The proof in `why-24` is the standard one, written by us; a program compared $w_n$ with the denominator of $B_n/2n$ for all even $n\le30$ and found no $m$ between 25 and 3000 whose units all square to 1.

## Log, 2026-12-26 (Claude, the stems 85, 93, 94, 109 and 110; the push for new stems, `proofs/stems-push.md`)

Five new entries with `conclusion: atlas`: `classical_stable_pi_85`, `classical_stable_pi_93`, `classical_stable_pi_94`, `classical_stable_pi_109`, `classical_stable_pi_110`. No source states these
groups; each is the atlas's own argument, unrefereed, written up in `proofs/stems-push.md` §2 to §4 and §6. Konrad decided on 2026-12-26 that such results enter as
"concluded here". The cited statements were read at their locators by the readers of the push (background workers of one session, each with its own scripts), and
checked again by a second reader:

- Isaksen–Wang–Xu (2001.04511v3): Table 1, rows 85 and 93; Table 9, row (85, 6, 44); Table 17; Lemma 5.26 with its proof and Remark 5.27 (the lemma labels its class
  (85, 6, 45); the weight is 44, a misprint); Lemma 5.65; Lemma 5.83; Corollary 6.2; Proposition 7.16. Text layer, with the page images for the tables.
- Burklund–Isaksen–Xu (2408.00987v1): Proposition 3.29 and Remark 3.30 (p. 20).
- Wang–Xu (1601.02184v4): Corollary 1.10 and its proof (pp. 3–4): $\theta_5$ lies in the strictly defined bracket $\langle2,\theta_4,\theta_4,2\rangle$, by Moss's theorem.
  Read on 2026-12-26 in the text layer of the arXiv version; the Annals version was not compared.
- Belmont–Shimomura (2109.01059v2): Table 1, Lemmas 3.4, 4.3 and 5.6, Theorem 5.1 with its proof.
- Lin–Wang–Xu, the dataset: read by scripts from the archive logged on 2026-12-15; on 2026-12-26 the full record was fetched from the Zenodo API (record 14875701, the
  latest version of 14272279, checksums as given there); the files read before are byte-identical.
- **Our own steps.** All five arguments (§2 to §4 and §6 of the note). The $E_2$ terms at 3 from the atlas's table `adams-novikov-3`, checked against Belmont–Wang's data. The
  motivic groups from `motivic-c-large`, the groups of the cofibre of τ from `algnov`.
- **Stem 94.** Read for it: the proof of Lemma 6.26 of Isaksen–Wang–Xu (the shuffle), text layer; the dataset's rows for the sphere in the stems 92 to 95 and for the cofibre of η in 94 and 95.
  That $\Delta^3h_2c_1$ is not hit is `proofs/stem-bounds.md` §6. The $d_3$ in the cofibre of η was followed in the proof table back to a $d_3$ of the sphere, not computed again.
- **Not entered:** stem 86. Its argument needs that the class $\Delta^2t\cdot\bar h_1$ at (86, 15) survives in the Adams spectral sequence of the Moore spectrum; the full
  dataset leaves the differential $d_4$ on the generator at (87, 11) undetermined.

## Log, 2026-12-26 (Claude: Theorem C of Davies 2026 in stem 129)

- `davies_2026_corollary_4_4_gap`: now says that Theorem C fails at stem 129, by our own computation; Konrad approved the wording on 2026-12-26. Read: Belmont–Shimomura (2109.01059v2), Table 1 (p. 7) and Lemma 3.4 with
  its proof (p. 8), text layer. **Our own step**, unrefereed: nothing of filtration at least 4 survives in stem 129 at the prime 3 (`proofs/stems-push.md` §7). Weakest input: $\pi_{96}$ has no 3-primary part (Ravenel,
  Table A3.4), through the proof of Lemma 3.4.

## Log, 2026-12-26 (Claude: stem 86, and the orders at 2 in the stems 95, 96, 98 and 108)

Five new entries with `conclusion: atlas`: `classical_stable_pi_86`, which supersedes `classical_stable_pi_86_iwx`, and `classical_stable_pi_95_two_primary_order`, `..._96_...`, `..._98_...`, `..._108_...`. No source states
these values. Each argument is ours and unrefereed, written by one instance of Claude and then read by a second one with programs of its own and the task to refute it; the text in `proofs/stems-push.md` §§10 to 13 is the version after that. Konrad decided on 2026-12-26 that they enter.

- **Andrews–Miller** (arXiv 1710.08018v1), Theorem 8.1 (p. 15) and the start of its proof, text layer: the η-inverted homotopy of the ℂ-motivic sphere is $\mathbb F_2[\eta^{\pm1},\sigma,\mu_9]/(\sigma^2)$. Used in stem 98 for $\sigma\mu_9^{10}\ne0$ in stem 97, weight 54. The journal version was not compared.
- **Isaksen–Wang–Xu** (arXiv 2001.04511v3), text layer: Lemma 5.31 (p. 42), Theorem 5.68 (p. 50), Lemmas 5.76 and 5.78 with their proofs (p. 52), Theorem 7.14 (p. 68), Lemma 7.47 (p. 74), Lemma 7.144 (p. 90). In the proof of Lemma 5.78 the condition of Moss's theorem on crossing differentials is not discussed.
- **Lin–Wang–Xu**, arXiv 2412.10879v2, Theorem 6.1 with Remark 6.5 (pp. 31–32), text layer: the Generalized Leibniz Rule with its conditions on crossings. As printed it does not cover the row 2411536 of their Table of Proofs; `proofs/stems-push.md` §11 closes this.
- **The dataset** (Zenodo 14875701) and the tables of the cofibre of τ (Zenodo 6987227): read by scripts, for the sphere, the cofibres of 2, η and ν, and the proof rows named in the entries. The multiplications by η on the cofibre of τ in stems 95 to 98 agree with `algnov groups 98 8 62`.
- **Our own steps**: all of §§10 to 13. The weakest input of each is named there: Lemma 5.78 for 86, the row 2528046 for 95 and 96, the premises of the row 2411536 for 98, the row 2419585 for 108. The blind test for 95 and 96 is thin.
- **Behrens–Hill–Hopkins–Mahowald**: the cells for 96, 98 and 108 of `bhhm_coker_j_two_primary_stems_96_122` moved into the new entries, as subgroups that are contained; read on 2026-12-05, not again.
- **A consequence**: $h_3\Delta_1g_2$ is a permanent cycle, so the range in stem 102 is $2^9$ at both ends.
- The log above, "Not entered: stem 86", is overtaken by this one.

## Log, 2026-12-26 (Claude: the ranges in the stems 116, 119, 120, 127 and 128)

`data/ext/stem-ranges-lwx-2.json`, no entry. Ours and unrefereed; the argument is `proofs/stems-push.md` §18. Konrad decided on 2026-12-26 that these ranges enter, in stem 120 with the lower end 4.

- **Read by three instances of Claude**, the second and third with the task to refute and with programs of their own: the exclusions by weight, the two permanent classes in stem 128 and the one in 120, the $d_4$ on $d_0x_{107,12}$. The third reading is `proofs/stems-second-reading-116-128.md`. The lower end $2^4$ in stem 120, from $\bar\kappa^6\ne0$, had its first proof there (§6); one more instance has read it, without checking the table entries again.
- **Behrens, Hill, Hopkins and Mahowald** (arXiv 1708.06854v4), Proposition 12.1: read before for the table `bhhm_coker_j_two_primary_stems_96_122`, not again.
- **The data set of Lin, Wang and Xu** (Zenodo 14875701) and, for stem 116, `algNovikov-machine.csv` of Isaksen, Wang and Xu (Zenodo 6987227): read by scripts.
- **Not confirmed by a published table**: four entries of the atlas's table of the cofibre of τ, named there.

## Log, 2026-12-26 (Claude: the stems 96, 102 and 108, and the order at 2 in stem 101)

Four new entries with `conclusion: atlas`: `classical_stable_pi_96` and `classical_stable_pi_108`, which supersede the entries for the orders there, `classical_stable_pi_102`, and `classical_stable_pi_101_two_primary_order`. No source states these values. Each argument is ours and unrefereed, written by one instance of Claude
and read by a second one with programs of its own and the task to refute it; `proofs/stems-push.md` §§14 to 17 is the version after that. Konrad decided on 2026-12-26 that they enter.

- **Isaksen–Wang–Xu** (arXiv 2001.04511v3), Table 5, row (95,5,50) (p. 109), text layer: $h_6d_1$ detects $\langle\kappa_1,2,\theta_5\rangle$. Used in stem 96.
- **Their data for the cofibre of τ** (Zenodo 6987227), `algNovikov-Einfty.csv`: in stem 96, weight 50, a hidden 2-extension from filtration 8 to 15, and one from 15 to 16. The atlas's `algnov` has the same. The $\mathbb{Z}/8$ in stem 96 rests on this value; without it three groups remain possible.
- **Ravenel**, second edition, Table A3.4 (p. 369) and Table A3.5 (p. 370), text layer: at 3 nothing in stem 96, $\beta_1^2\beta_{6/3}$ and $\beta_1x_{92}$ in 102, $\beta_2\beta_{6/3}$ in 108, all of order 3; at 5 nothing in the three stems. Theorem 7.5.3 ends at 106; for 108 the atlas's own table of the Adams–Novikov spectral sequence leaves the same order.
- **The dataset of Lin, Wang and Xu** (Zenodo 14875701): read by scripts, for the sphere, the cofibres of 2, σ and $\theta_5$, and complexes of three and four cells. For stem 101 the value of their map from the cofibre of σ was computed from their file.
- **Adams 1966**, Theorem 1.1 (p. 21): the cell for 96 of `adams_image_of_j_stems_91_124` moved into the new entry; read on 2026-12-04, not again.
- **Our own steps**: all of §§14 to 17, with the weakest input of each named there. No known stem tests the passage from the cofibre of τ for the factor 2.

## Log, 2026-12-26 (Claude, Opus 5.6): ℝ, ℂ and $C_2$, Harris, Toda at 3, reasons to stem 80, efforts

Each argument of our own named here was read by a second instance of Claude with the task to refute it; nobody has refereed any of them.

- **`r_stems_adams_8_11`, second reading.** Belmont–Isaksen, arXiv 2001.03606v1, Tables 9 to 16 (pp. 32–35) rendered; §§3, 8, 9 in the text layer. Isaksen–Wang–Xu, arXiv 2001.04511v3, Definition 2.10 and Lemma 6.6, text layer. Two arguments repaired (rule 5, step b), no value changed. Our steps: all of `proofs/ext-r-groups.md`.
- **`c_motivic_stems_23_to_30_high_weights`, `c_motivic_elements_21_to_30`** and four relations: the tables, theorems and lemmas of Isaksen (arXiv 1407.8418v2) and Isaksen–Wang–Xu (arXiv 2001.04511v3) that `proofs/c-motivic-stems-23-to-30.md` lists. Groups, orders, realizations and τ-multiples are ours. The second reader computed the 19 groups before opening the argument.
- **Ext over $C_2$** (`data/ext/c2-2.json`): the splitting, Guillou–Hill–Isaksen–Ravenel, arXiv 1708.09568v2, Proposition 2.2 (pp. 7–8), rendered; convergence, Hu–Kriz, Topology 40 (2001), Corollary 6.47 (p. 386), rendered. `guillou_isaksen_table_11_3_p_h1`: Guillou–Isaksen, arXiv 2404.14627v1, Table 11.3 (p. 48) and Table 8.3 (p. 30), rendered.
- **Four families `kmxz_ko_image_…`**: arXiv 2612.32689v1, Theorem 1.1, Propositions 3.3 and 3.4 with Tables 4 and 5, rendered; compared with 54 groups over $C_2$ and 32 over ℝ, no contradiction. Not refereed; the lower bounds do not depend on it, by our proof in `proofs/c2-lower-bounds-ko.md`.
- **Three families `quigley_v1_periodic_…`**: arXiv 1904.12996v2, Proposition 5.5, Definitions 5.6 and 5.7, Corollary 5.8 (pp. 23–24), rendered.
- **`galaz_garcia_144_periodic_z3_s23`**: arXiv 2612.23477v1, Theorem 4.3 (p. 30) with §7, Corollary 8.1, Lemma 8.2, proof of Theorem A (pp. 51–54), Appendix B (pp. 67–69), rendered; §§5–6 and Appendices A, C, D not read in full; programs not run. Not refereed.
- **Harris**, Ann. of Math. 74 (SHA-256 begins `c2ddf5c9a7549b23`), pp. 407–413, rendered, the proofs not checked: (1) to (3), and that $\pi_i(\operatorname{Sp}(m))$ is, away from 2, the part of $\pi_i(\operatorname{SU}(2m+1))$ fixed by complex conjugation (pp. 411, 413). Harris, Ann. of Math. 76 (`eb0e2e6dea632328`), Theorem 1, p. 295.
  Ôguchi 1964, Theorems (6.6), p. 96, and (6.11), p. 98; Lundell 1992, p. 256. Our steps: `su_5_6_degrees_20_to_22_integral`, `su_7_9_11_odd_part`, `sp3_degree_29_odd_part`, `so_degrees_28_29_odd_part`.
- **Toda 2003** (SHA-256 begins `43f6d32f0313`), Theorem 2.1 and (2.1.7) (p. 5), (2.1.2), (2.1.3) (p. 4), Proposition 2.1 (p. 7), Proposition 4.5 (p. 36), Theorem 4.2 (p. 37), Theorem 6.4 to table 6.5 (pp. 70–74), rendered; **Ravenel**, second edition online (`f3a092a9ba02c5df`), Theorem 1.1.13 (p. 5) and Table A3.4 (p. 369), rendered.
  Entered: `unstable_elements_3_primary_stems_80_to_92`, `toda_2003_3_primary_s17_s18_stem_77` with four generators, and the erratum `toda_2003_table_6_5_cell_17_77`; all three our conclusions.
- **Notes `two_primary_outside_j_36_to_38` to `_79_and_80`**: Isaksen–Wang–Xu v3, Tables 10, 14, 15, 18, 21, 24 and the lemmas cited in chapters 6 and 7; Kochman 1990, pp. 155, 160, 218, 246, 299, 300, 304; Barratt–Jones–Mahowald p. 543; Wang–Xu 2017 v4 pp. 54, 55, 61; Li–Shi–Wang–Xu v2 pp. 2–3; Burklund–Xu v3 pp. 2–3; Bruner–Rognes pp. 339, 499–501, rendered.
  `isaksen_wang_xu_2023_chapter_7_misprints`: arXiv v3, pp. 72, 79, 92 against pp. 123 and 127, rendered; the published version was not compared.
- **`unstable_last_page_groups_stems_36_45`**: Baer's data set v1.0.0 (Zenodo 22820890, MD5 `1d501100316a642bf522ffec308ee774`), its last page read by `scripts/stems/unstable_groups.py`; arXiv 2609.23984v1, section "Higher differentials", read in the TeX source of the data set. The step to the groups is our own argument, read a second time; the program and the proof chains were not checked.
- **`baer_orders_narrowed_stems_36_50`**: Baer's twelve ranges read in Tables 2 and 3 of arXiv 2609.23984v1, rendered; the narrowing is our own argument, repeated by `tests/test_baer_counting.py`.
- **Efforts**: 46 partly unconfirmed records read again on their public pages, 39 settled; open pull requests to mathlib as of that day; two of the four new records unconfirmed (reasons in their notes).

## Log, 2026-12-26 (Claude: a table of Mahowald invariants)

- Erratum `zhang_zhang_2026_table_1_filtrations`. **Zhang–Zhang** (arXiv 2510.05062v2): Table 1, p. 3 on the page image; Definition 2.3 (p. 5) and Proposition 3.1 (p. 9), text layer. **Behrens**, Some root invariants at the prime 2 (arXiv math/0507183v2), §10, p. 29, text layer: $r$ for $Ph_1^2$, $h_0^3h_4^2$ for $Ph_2$. The comparison of filtrations is ours. Not checked: the other rows, and the right entry for $\eta^2\rho_{15}$.

## Log, 2026-12-26 (Claude: the addendum to Mahowald's bo-resolutions)

- Technique `bo_resolution`: its note quoted the bound $6s>t+12$ of Mahowald's Theorem 1.1(c) of 1981. The addendum (Pacific J. Math. 111, 1984, PDF from Mathematical Sciences Publishers; p. 118 on the
  page image, pp. 117–119 in the text layer) corrects part (c): for $s>1$ classes of Adams filtration 0 or 1, and $E_\infty^{s,t}=0$ for $6s>t+14$ (Theorem 3, p. 119). Theorem 6.3 is proved again there
  (pp. 118–119). The slope $1/5$ and the statement on $v_1$-periodic classes stay. The proof of the vanishing line (pp. 119–123) was not checked.

## Log, 2026-12-26 (Claude: SO(n) in degrees 30 to 36, after Mahowald)

- Table `mahowald_1967_so_metastable`, 99 cells. Read on the page images: Mahowald, *On the metastable homotopy of $O(n)$* (Proc. AMS 19, 1968), p. 639, Theorem 2; *The metastable homotopy of $S^n$* (Memoirs AMS 72, 1967), pp. 5, 6, 7 and 12. The theorem prints
  $\pi_{q-1}(V_{2n,n})$; the exact sequence gives $\pi_{q+1}$, and so does p. 5 of the memoir, which speaks of $BSO(n)$. In Table 4.1, row 8, column 8, the page has "5²", read as $2^5$; $\pi_{q}(\operatorname{SO}(24))$ in degree 31 rests on it, and the groups of degree up to 29 do not test this place.
- **Our own steps**, unrefereed: the odd components (sketch of the table), and putting the parts together.
- **Compared:** `tests/test_mahowald_so_table.py`: the rows 0 to 14 against all groups of $\operatorname{SO}(n)$, $n\geq13$, to degree 29, integral and 2-primary; the validator's exact-sequence checks. Two independent copies of the rows agree.
- **Not entered:** the rows 15 to 29 and the places with letters (`TODO.md`, the groups acting on spheres).

## Log, 2026-12-27 (Claude: SO(n) in degrees 30 to 36, by a computation)

- Table `so_metastable_stunted_projective`, 18 cells, and erratum `mahowald_1967_table_4_1_extensions`. Read on the page images: Mahowald 1967, pp. 5 to 7 and 50 (Table 4.1, Propositions 4.1 and 7.5); Mahowald 1968, p. 639. Ravenel 2003, Theorems 1.5.15 and 1.5.16 (pp. 30–31), in the text layer; read on the page image before.
- **Our own**, unrefereed: the 2-primary groups of $P_n$ (`proofs/stunted-projective-groups.md`), the odd parts as before. The $K$-theory of step 5 is derived there from the Thom isomorphism; Adams's paper on vector fields was not opened.
- **Compared:** with Mahowald's rows 0 to 17, with three groups of the $C_2$-equivariant sphere from Guillou and Isaksen's charts, with an independent resolution for the dimensions of Ext (`tests/test_stunted_projective.py`).
- **A value of the atlas changed:** $\pi_{31}(\operatorname{SO}(18))$ is $\mathbb{Z}\oplus(\mathbb{Z}/2)^3$; Mahowald's row 14, column 2 (p. 6, page image) has $2^2$. Proved twice (steps 15 and 17), part (c) of the erratum. In `gi_c2_stable_stems` the cell $(14,14)$ belongs to the same column and agrees with our order.
- **Second reading** (Claude): Ext by another program (2926 dimensions, no difference), the six groups of degree 30 and the four arguments by hand anew (steps 17 to 19); pp. 5 to 7 of the memoir on the page images.
- **The letters** A, B, C of the table are not used. In degree 30 the entries are the computed groups.

## Log, 2026-12-26 (Claude: three essays after Mahowald)

- **The root invariant** (new essay). Read: Behrens (Geom. Topol. Monogr. 10, 2007), Theorem 4.1 and Definition 4.2 (p. 9), the values on p. 10, p. 23 and Theorem 11.1 (p. 30) on page images; Mahowald–Ravenel 1987, §8, on page images of the second author's file. Ours: the computation of $R(2)$, the comparison of
  $R(2^i)$ with the rows 0 to 8 of Mahowald's Table 4.1, and the names $\mu$, $\zeta$ for Behrens's $\bar\alpha_5$, $\bar\alpha_{6/2}$. Mahowald–Ravenel print the bound $m\geq2n+1$; their own example $R(\nu)=\sigma$ has $n=3$, $m=5$. The essay does not use the bound.
- **Exponents**, section on $\operatorname{Sp}(n)$. Read: Bendersky–Davis–Mahowald 1995, pp. 320 and 321 on page images, p. 369 in the text layer. The comparison with 20 groups is ours (`tests/test_symplectic_v1_periodic.py`).
- **Kervaire invariant one**, two additions. Read on page images: notes of a talk by Mahowald and Goerss (2010), pp. 8 and 9; Cohen–Jones–Mahowald 1985, pp. 101 and 118. The table of the spheres of origin has no proof in the talk; Crabb–Knapp, named there, was not read.

## Log, 2026-12-26 (Claude: after works of J. F. Adams)

- **Brackets in the image of J** (`image-of-j`). Read on page images: Adams, *On the groups J(X). IV* (Topology 5, 1966), pp. 41, 44, 45 and 53–56. The ten examples recomputed from Theorems 11.1 and 11.5 with Corollaries 11.6 and 11.7 (`tests/test_image_of_j_brackets.py`): nine agree, the first example of Theorem 11.5 does
  not (`adams_1966_bracket_j3_2j3_12`, ours). The proofs were not read. The correction in Topology 7 (1968), p. 331, was not to be had. That $\langle\nu,8,\nu\rangle=8\sigma$ follows from the formula is our step.
- **The edge of the chart** (`/ext/classical/#edge`). Read: Adams's lectures of 1961 (Lecture Notes in Mathematics 3, 1964), pp. 55, 61 and 62 on page images, where the edge is stated without proof; Ravenel 2003, Theorem 3.4.5(a) (p. 87), text layer, with a proof that leaves details to the reader. Both forms agree. Compared with the large table in the filtrations 1 to 90 (`tests/test_ext_edge.py`).
- **Segal's conjecture** (new essay, and a paragraph in the history). Read: Adams 1982, pp. 202–204, and the Bourbaki exposé 645, p. 258, on page images; Carlsson 1984, pp. 189–190, text layer. Ours: which torsion the completion removes, and the comparison of the groups for $n=1,\dots,11$ with column 1 of Mahowald's Table 4.1 (`tests/test_segal_weight_zero.py`).
- **Two corrections**: `adams_1966_bracket_j3_2j3_12` and `adams_1964_lectures_d3_h2h4`, both concluded by us. The edition of 1969 of the lectures was not seen.

## Log, 2026-12-26 (Claude: after works of Dennis Sullivan)

- **Bundles of lattices** (`why-24`). Read on page images: Sullivan, C. R. Acad. Sci. Paris 281 (1975), pp. 17–18. That the real Euler class vanishes is proved there; $a_ne_n=0$ is a remark without a proof. The proof in the essay is ours and not refereed. That $a_n$ is the denominator of $B_n/2n$ was computed for even $n\leq20$. The order 12 for $n=2$ is the standard fact that the Euler class generates $H^2(\operatorname{SL}_2(\mathbb{Z});\mathbb{Z})$; no source was read for it.
- **Smooth and piecewise linear structures** (`exotic-spheres`). Read on page images: Sullivan, *Triangulating and smoothing …* (1996 edition of the notes of 1967), p. 70; *Genetics …* (1974), p. 24. The column $\pi_i(G/O)$, $i\leq19$, recomputed from the table of the stems, and the orders of $\Theta_i$ (`tests/test_sullivan_tables.py`).
- **The primes** (`exotic-spheres`). Read on the page image: *Geometric topology* (2005), p. 232. That the primes are those that divide the orders of $bP_{4k}$, $2\leq k\leq(p-1)/2$, is ours; compared for all odd $p\leq107$.
- **Loop spaces** (`odd-primes`). Read: *Geometric topology*, pp. 103–104 on page images, p. 105 in the text layer. The table lists the primes $p\equiv1$ modulo $n$.
- **Maps of degree $d$** (`from-unstable-to-stable`). Read on page images: *Geometric topology*, p. 34; Toda 1962, pp. 42–43 ((5.5) to (5.7), (5.8), Proposition 5.8). The formula for $\nu_4$ is Toda's (*Some relations in homotopy groups of spheres*, 1952, Corollary (4.4), p. 77, read on the page image); the short derivation is ours. It gives Frank's example.

## Log, 2026-12-26 (Claude: after works of Hirosi Toda)

- **Generators for three Lie groups** (`su_elements_to_23`, `sp_2_elements_to_23`). Read on page images: Mimura–Toda 1964, pp. 217, 219, 224, 226–227, 232–235, 238–240, 245–246. The boundary maps of Proposition 3.2 typed in from the page; from them the kernels, cokernels and orders in the degrees 8 to 23 were computed again and agree with every listed generator (`tests/test_lie_group_elements.py`). The relations (4.1), (5.1), (6.2), which decide the extensions, are the paper's; not computed again. Five misprints: `mimura_toda_1964_generators`.
- **The map $\Delta$ and the composites, stems 1 to 7** (`unstable_elements_stems_1_to_7`). Read on page images: Toda 1962, pp. 38–50. The signs are the paper's $\pm$, dropped. Exactness computed (`tests/test_unstable_boundary.py`).
- **Products and brackets of stable elements** (23 relations). Read on page images: the places named in the relations; the degrees and the coefficients in the essays are tested (`tests/test_toda_brackets_odd.py`).
- **First spheres at the prime 3** (`odd-primes`). Read on page images: Toda 1967, pp. 841–842 (a list whose proof is deferred), Toda 2003, p. 3. Compared with our tables of generators, which come from Toda's papers too: all ten classes and all three relations agree (`tests/test_three_primary_births.py`).
- **The mod 3 Hopf invariant** (`hopf-fibrations`). Read on page images: Toda 1958 II, pp. 146–147 and 155–156; Nakaoka–Toda 1954, pp. 9 and 12. The proofs were read only for Proposition 2.5. **Ours:** which elements the triple products on $S^4$ and $S^6$ are.

## Log, 2026-12-26 (Claude: Sp(2) and SU(4) in degrees 30 to 36)

- Read as rendered: Mimura–Toda 1964 (SHA-256 begins `775ff7c84e1d51d4`), Lemma 2.3 (p. 220) and p. 239 with (5.2), the splitting of $\operatorname{Sp}(2)$ at every $p\geq5$; Harris 1961, (1) (p. 407); Toda 2003 (`43f6d32f0313`), pp. 4, 5, 7–10, 42, 48, 51, 60. The proofs in Toda's report were not checked.
- **Our own steps**, unrefereed: steps 2 to 9 at 3 of `sp2_degrees_30_to_36_integral`, and `su4_degrees_30_to_36_integral`, `sp3_degrees_30_to_35_odd_part`. A second instance of Claude read them again and found a second proof for the degrees 30 and 31. Degree 36 has one proof.
- **Compared:** `tests/test_sp2_odd_parts.py`: the 3-primary orders in degrees 8 to 29 come out as known.

## Log, 2026-12-26 (Claude: nine groups at 3, stems 76, 77 and 79)

- Read as rendered: Toda 2003 (`43f6d32f0313`), pp. 4–74; Thompson 1990, (2.1) and Theorem 1.3 (p. 537), pp. 538–539, 552; Behrens 2012 (arXiv v2), p. 38; Ravenel, second edition online, Table A3.4 (p. 369), Theorem 7.5.3 (pp. 278–279), p. 281.
- **Ours**, unrefereed: `toda_2003_3_primary_s5_to_s8_stems_76_77`, `toda_2003_3_primary_s4_to_s6_stem_79` and the erratum `toda_2003_theorem_6_4_cell_5_79`. Three instances of Claude read the argument one after the other; the second replaced a quoted step of Toda (the extension on $S^5$) by a proof, the third proved the step on the top cell, which the literature states at 2 only. The orders of Proposition 6.3 are Toda's.

## Log, 2026-12-26 (Claude: stable stems over C₂ from ℝ)

- `c2_stems_adams_8_11`. Read as rendered: Belmont–Guillou–Isaksen, arXiv 2001.02251v1, Theorem 1.1 (p. 2), Proposition 4.2 (p. 8); Heller–Ormsby, arXiv 1401.4728v3, Proposition 2.8 and Lemma 2.9 (p. 9). Our steps: that both completions are the 2-completion, and the groups over $\mathbb{R}$, which were not derived again. A second instance of Claude recomputed the 24 groups from the last page.
- `mahowald_1967_table_4_1_three_entries`. Table 4.1, rows 13 to 24 in the columns 3 and 4, and the entries $(14,10)$, $(21,6)$, as rendered. Calculation in `tests/test_c2_stems_from_r.py`; a second argument for the two extensions in `proofs/ext-r-groups.md`, §8.

## Log, 2026-12-26 (Claude: reasons in the stems 81 to 92, p-adic fields, comparisons)

- Notes `two_primary_outside_j_81_and_82` to `_91_and_92`, `two_primary_stem_71_order_8`, and changes in `_45_and_46`, `_71_to_73`. Read as rendered: Isaksen–Wang–Xu v3, pp. 54, 64, 74, 75, 81, 90, 117–119, 125, 131, 132, 134; Burklund–Isaksen–Xu v1, pp. 3, 9, 14, 18, 19; Xu v1, p. 6; Carrick–Davies v2, pp. 19–20; Behrens–Hill–Hopkins–Mahowald v4, p. 45. Products in Ext by a program from the data of Lin, Wang and Xu. A second instance of Claude read the notes against the pages.
- Base `p_adic_field`, `finite_cd_level_4`. Scharlau 1985, Chapter 6, Theorem 4.2 with its proof (pp. 217–218): forms of dimension $\geq5$ are isotropic; applied to $\langle1,1,1,1,1\rangle$ (our step), $-1$ is a sum of four squares. Ormsby–Østvær, arXiv 1310.2970v2, pp. 1, 3; Ormsby–Röndigs, arXiv 1906.11670v2, Corollary 4.9 (p. 12), for the seven cells of `or_eta_periodic_witt`.
- Adams $d_2$ against Zenodo 8021736, stems 1 to 112 (`scripts/tables/ext_d2_compare.py`): 898 bidegrees equal, 0 different, 154 compatible in part, 186 not decided by us.
- OEIS A048648, revision 48 with its b-file (`tests/test_stem_orders_oeis.py`): 81 of 83 orders agree; 70 and 71 are twice ours. The b-file is partly made from the same sources, so this is not an independent check.
- Efforts: the nine partly unconfirmed records read again, eight settled; open pull requests and roadmap files as of that day.

## Log, 2026-12-26 (Claude: unstable groups over C₂, and two papers)

- `c2_unstable_split_groups`, `c2_unstable_projective_groups`, two rules and one family. Read as rendered: Bredon 1968, pp. 286–289 (p. 291 as text); Toda 1962, pp. 31, 39–50 (Propositions 5.1 to 5.15). **The splittings are our own argument**, unrefereed (`proofs/c2-unstable-splitting.md`). A second instance of Claude derived them again and recomputed all 284 cells with a program of its own.
- Guillou–Hill–Isaksen–Ravenel, arXiv 1708.09568v2, pp. 33–38, as rendered: `beyond_ko_c2_homotopy_ring`, `ghir_2020_remark_11_27_order`. Belmont–Isaksen–Kong, arXiv 2204.05937v1, pp. 4–5, as rendered: `c2_v1_periodic_stems`. Balderrama, arXiv 2103.13895v3, Table 1 (p. 22), as rendered. The published versions were not compared.

## Log, 2026-12-26 (Claude: the Adams spectral sequence over C₂)

- `c2_stems_adams`, `data/ext/c2-adams-2.json`. Guillou–Isaksen, arXiv 2404.14627v1, read as rendered: Propositions 3.6, 3.7 (p. 10), 8.1 (p. 27), 11.4 (p. 45), Theorems 11.7 (p. 46), 11.10 (p. 49), 11.14 (p. 51), §12 (p. 52), 12.6 with Table 12.1 (pp. 54–55), 13.1 with Table 13.1 (pp. 57–58), 13.11 with Table 13.2 (p. 60), Figure 14.5 (pp. 91–98): statements, proofs only in part. Landweber 1969, Theorem 2.2 (pp. 125–126), from the earlier reading; Heller–Ormsby, arXiv 1401.4728v3, Lemma 2.9.
- **The groups are our conclusion**, unrefereed. A second instance of Claude found all 15 right, with a second proof (`proofs/ext-c2-groups.md`, §7); $(20,15)$, $(21,15)$ and $(22,16)$ have a proof by elements on cells (§8 E there), without step (d) of `proofs/ext-r-groups.md`.
- `guillou_isaksen_table_12_1_c_0`: Tables 12.1 (p. 55) and 13.2 (p. 60), as rendered.

## Log, 2026-12-26 (Claude: after works of Frederick R. Cohen)

- **Braids** (`braids`). Read on page images: Cohen–Wu, arXiv math/0409307v1 (`ba60c64c1f84e64a`), p. 10; Cohen–May–Taylor 1981 (`89522e7e42af14fe`), pp. 99, 101, 102, 104; Cohen–Lada–May (`26e48725614cbc2d`), pp. 235, 346–349. In the text layer: Cohen–Wu 2008, arXiv 0904.0783v1 (`7915663480a7ef4b`), pp. 169, 179–184, 187–188. The exact sequence: Berrick–Cohen–Wong–Wu 2006, Theorem 1.2, read with pp. 265–270 and 313–322 in the published version; its proof was not checked. **Ours:** that $[x_2,x_1]=(\sigma_2^{-1}\sigma_1)^3$, computed with Artin's action; the rank 5 of the level 4 subgroup; the count by powers of 2 (`tests/test_braids.py`).
- **Degree 2 on odd spheres** (`from-unstable-to-stable`). Read: Cohen–Johnson, arXiv math/0509533v1 (`378748258e0b5e4b`), pp. 1–4; on page images Toda 1962, pp. 43, 44, 63, 64, 107; (7.17), p. 70, from earlier notes. **Ours, unrefereed:** doubling up to stem 32. It rests on the generators, suspensions and Hopf invariants of the element tables; Hopf invariants that a source gives only up to other terms matter only where the suspension is injective, or lie in the same case (`tests/test_cohen_tables.py`).
- **Moore spaces, bundles** (`exponents`). Read: Cohen–Moore–Neisendorfer 1979 (*Torsion*, `f35e469ce70cef3c`), pp. 121–123; Amelotte–Cohen–Luo, arXiv 2111.03944v1 (`40c1a7d868afb148`), pp. 1, 20; F. Cohen–R. Cohen–Kuhn–Neisendorfer 1983 (`c3f2083adf7a652e`), pp. 47–48. **Ours:** the groups left of $\pi_7(S^4)$ in $P^5(d)$. For $P^5(4)$ Amelotte–Cohen–Luo show an element of order at least 8; why it generates a summand was not followed.
- **$\operatorname{SL}_2(\mathbb{Z})$** (`odd-primes`). Read: Callegaro–Cohen–Salvetti, arXiv 1204.5390v1 (`cfef38c12e2aba37`), pp. 8, 10, 38. The torsion at 5 and 7 was computed again up to degree 40.
- **Seven errata**: Berrick–Cohen–Wong–Wu, p. 318; the places above, and arXiv 1207.5652v1 (`0117d44a90eb57b4`), p. 7; Cohen's lectures, version of 2013 (`1f94115537f2a1b9`), pp. 62–63. The arguments are ours. No printed version was compared.
- **Open problems**: Selick 1983 (`7dde3f99768bcc65`), pp. 431–432, on the page image; arXiv 2612.21217v2 (`8d8cf74aaf5ac907`), pp. 1–3, and 2612.21622v1 (`b490a74462a3f26d`), pp. 1–2, in the text layer. No proof was checked.

## Log, 2026-12-26 (Claude: after works of Haynes Miller)

- **Five errata.** Read on page images: Miller 1981, *Relations* (`2f94bf4110a424f1`), pp. 293–295, 301, 306; Dwyer–Miller–Wilkerson 1992 (`acedc1187deff751`), p. 31; Miller 1985, *Stable splittings* (`2f0efb41895fba95`), p. 411; Ravenel 2003, online edition, pp. 30–31. Andrews–Miller, author's version of October 2017 (`d836e5a6fe7e84ef`), p. 18, says that Lemma 6.7 is not correct as stated; what is wrong in it was not examined.
  **Ours, unrefereed:** the counterexample $b_{1,0}$ to Corollary 4.10; the count of reflection groups in Theorem 1.8. The two groups with octahedral image were found by a computer among the subgroups generated by two or three reflections; the monomial ones are tested (`tests/test_miller_works.py`). No later correction by the authors was looked up, except for Lemma 6.7.
- **Two older errata** have a second source, handwritten notes of an MIT seminar of 1965 (`9bf685a8c8e46732`), pp. 44, 46, 47 of the scan.
- **Vector fields** (`from-unstable-to-stable`). Read: Ravenel 2003, Theorems 1.5.15 and 1.5.16, pp. 30–31, on the page image; Miller–Ravenel 1993, typescript, in the text layer. Both report theorems of James, Toda and Adams, whose papers were not read for this. The table is from our tables of generators.
- **Inverting $h_1$** (`eta-is-not-nilpotent`). Read: Andrews–Miller, Corollary 9.2.2, p. 18, and Theorem 9.4.1, p. 25. The comparison with our table is ours and is tested.
- **The Sullivan conjecture** (`segals-conjecture`). Read: Miller 1984 (`0c42385e54553248`), pp. 39, 77–78; the typed talk of 1983 (`977a1f514de66a3b`), p. 4, for Zabrodsky's formula and for McGibbon and Neisendorfer, whose papers were not read. **Ours:** $[\mathbb{CP}^\infty,S^m]$.
- **The root invariant**. Read: Miller 1990 (`6487a685d4981171`), pp. 211–212. The paper of Jones was not read. The table of the essay is tested against the bound.
- **The circle transfer** (`image-of-j`). Read on page images: Miller 1982 (`1b75b15b092d34d9`), pp. 438–441, 448. **Ours:** the stems $8k+3$.
- **The odd edge** (`odd-primes`). Read: Miller 1981, Theorem 8.10, p. 306, on the page image; Harper–Miller 1982 (`2e7f0fe55374c12e`), pp. 319–321. The edge is tested in the eight tables.

## Log, 2026-12-27 (Claude: after works of Daniel Quillen)

The checksums are the first 16 digits of SHA-256. The notebooks are scans of handwriting without a text layer; every page named was read on the page image.

- **K-theory of the integers** (`image-of-j`). Read: the letter of 26 July 1972, notebook 1972-6 (`97bcc71c6bcf3624`), pp. 49–55, in full; *Cohomology of groups* (`8e2649486d0dd6e4`), pp. 50–51; Mitchell 1994 (`3c4315e7b40cfaee`), pp. 182–183; Weibel, Chapter VI (`efca16d77ed59873`), pp. 7 and 60 on page images, pp. 55 and 61 in the text layer. The letter as printed in LNM 551 was not compared. Browder, Waldhausen 1982 and Lee–Szczarba are cited from Mitchell. **Ours:** the table of the finite fields (`tests/test_quillen_works.py`).
- **Permutations** (`permutations`). Read: Epa–Ganter, arXiv 1605.09192v1 (`70fbdb0d46db2898`), pp. 17 and 21 on page images, pp. 2 and 16 in the text layer; Segal 1971, p. 62; notebooks 1970-7 (`75d717e6d956d9aa`), p. 7, and 1972-8 (`8661d192e3e0ab63`), pp. 9 and 46. Hausmann 1978, the source of Lemma 5.3, was not read. **Ours:** the commuting permutations as $\eta^2$ (the commutator pairing of the double cover), the classes of the subgroups, and $5\nu$ for Poincaré's sphere, by the degrees of coverings. The group, its map to $A_4$ and the orders of its subgroups are computed in the test.
- **Heights** (`the-chromatic-picture`, `history`). Read: notebooks 1969-2 (`ed0754150ab71a5d`), p. 38, and 1969-5 (`ed4aacaffa0a0008`), pp. 1–10. The four coefficients are computed again. Whether these sheets have been discussed in print was looked for once and not found.
- **Algebraic cobordism** (`history`). Read: notebook 1969-12 (`0f9d19c106ea173c`), pp. 1, 2 and 18; Levine, arXiv math/0304206v1 (`61766e19ae811c03`), pp. 1–3, in the text layer. The comparison of the two is ours.
- **Spinors** (`from-unstable-to-stable`). Read: Quillen 1971 (`b8be486423d10df3`, the whole volume), pp. 210–211. The fields from the Clifford algebra are the usual argument, written out by us; the numbers are tested.
- **Loops and Witten's table** (`bott-periodicity`). Read: notebooks 1975-1 (`a9ec1285a79c3d4d`), p. 28, and 1983-14 (`336b9c7f45b3824d`), pp. 16–18; Zhu, arXiv 1603.05593 (`86fbada481347c63`), p. 21 on the page image; Lam, arXiv 0906.0385v1 (`4e8723018109f4f5`), pp. 1–3, in the text layer. **Ours:** the formula for the dimensions of the cells, compared with the homology for $n\leq5$ to dimension 12; that the rows of Witten's table are Bott's, shifted by 2. Witten's papers were not read.
- **One erratum** (`weibel_kbook_k_groups_of_z`). The author's list of errata was not to be had: its address answers "not found".
## Log, 2026-12-27 (Claude: the stable stems 105 and 106, short lists for 95, 98 and 101)

- **Read by scripts:** the rows of the data set of Lin, Wang and Xu named in the entries, for the sphere and the cofibres of 2, η, ν and σ. **Read in the text layer:** Ravenel 2003, Tables A3.4 and A3.5, pp. 369–370, for stem 105.
- **Ours, unrefereed:** the group in 105, the $\mathbb{Z}/4$ in 106, the lists, and five ranges (`proofs/stems-push.md` §§18 to 21). A second instance of Claude built each argument again with a program of its own. For 105 it replaced the last step by a shorter one. The reduction of stem 98 to three differentials holds in one direction only and is used in that direction.
## Log, 2026-12-27 (Claude: motivic nilpotence)

- `motivic_nishida_nilpotence`, `proofs/motivic-nilpotence.md`. Read as rendered: Hornbostel, arXiv version 4, pp. 5, 9; Balderrama, arXiv 2604.12679v1, pp. 11–12; Stahn, version 2, pp. 16–18; Bachmann–Hoyois, version 5, pp. 24 (Corollary 5.13), 95; Mattis–Tubach, arXiv 2511.09476v2, p. 12. Read as text only: Gepner–Heller, version 1, pp. 4, 37–38; Gheorghe, version 1, Proposition 1.2; Gheorghe–Wang–Xu, version 3, pp. 3–4.
- **The three theorems of the note are ours**, unrefereed; a second instance of Claude found no gap. Krause's thesis (Bonn 2018), which may contain the counterexample, was not read.

## Log, 2026-12-27 (Claude: unstable groups over $C_2$, $b>q$)

- `c2_unstable_above_groups`. Read as rendered: Toda 1962, pp. 41–45; Paechter 1956, pp. 249–250, tables (a) to (f). **The groups are our own argument**, unrefereed; Paechter's tables are a comparison. A second instance of Claude computed 133 cells before seeing the table and confirmed all 176 of the first version; it added seven, which a third reading confirmed.

## Log, 2026-12-27 (Claude: unstable groups by comparison; $E_7$ and $E_8$ at 5 and 7; the 3-primary stem 101)

- `unstable_compared_groups_stems_34_49`. Baer's data set v1.0.0 (Zenodo 22820890), last page and maps, read by `scripts/tables/unstable_comparison.py`; James 1957, Corollary 1.22 (p. 80), as rendered. **The step to the groups and the exclusion of differentials after $d_8$ are ours**, unrefereed. A second instance of Claude found the same 32 groups with a program of its own, before it saw them; its blind test on 403 known cells had no wrong answer. Baer's proofs and program were not checked.
- `mimura_nishida_toda_1977_e7_p_geq_5`, `mimura_nishida_toda_1977_e8_p_geq_7`. Mimura–Nishida–Toda 1977: Theorem 8.1 (p. 668), Propositions 6.3 (p. 650) and 6.6 (p. 654), Lemma 10.2 (p. 678), Theorem 3.5 (p. 640), as rendered. All 117 cells were computed again. **Ours:** $\mathbb{Z}/49$ in $\pi_{38}(E_7)$, $\mathbb{Z}/343$ in $\pi_{50}$ and $\pi_{62}$ of $E_8$, and that $\pi_i(E_8)$ has no 5-torsion for $23\leq i\leq28$; each has a second proof by another instance of Claude.
- `nakamura_1975_three_primary_stem_101`. Nakamura 1975, Tables A (pp. 7–9) and B (pp. 17–18); Aubry 1984, pp. 45–51; Ravenel 2003, Table A3.5, pp. 371–373, and Theorem 7.5.3; as rendered.
- Hauschild 1977, pp. 279–289, as rendered: the splitting for $b\leq q$, Satz 3.4 with Bemerkung 3.5 b), which has no proof there.
- Davis–Theriault 2008, Table 1 (p. 198); Mukai 2008, Tables 1 and 2 (pp. 356–357), as rendered. As text only: Miyauchi–Mukai, arXiv 2606.12046v1, pp. 1–2; Nishimura, arXiv 2611.29239v1, pp. 1–3.

## Log, 2026-12-27 (Claude: $\operatorname{SU}(n)$ at 2 and Bendersky–Davis; nonzero groups of odd spheres)

- Bendersky–Davis 1992, pp. 465, 466, 468–470, 482, 489–493, as rendered: Theorem 1.1, Propositions 2.2, 5.2, 5.4, 5.5, Corollary 5.3, the table on p. 493; computed again in `tests/test_su_v1_periodic.py`. Davis–Sun, arXiv math/0508083v5, p. 15 as rendered.
- `mahowald_1982_theorem_1_5_range`. Mahowald 1982, pp. 65–70, 98–100, 106–108, as rendered, and the correction of 1984, which does not name the theorem. Toda 1962, pp. 186–187, as rendered.
- `mahowald_image_of_j_nonvanishing`. **The proof for the whole range is ours**, unrefereed. Another instance of Claude read it step by step and computed $KO_*(\mathbb{RP}^{2m})$ a second way (Adams 1965, p. 165). Adams 1966, pp. 65–69, and Toda 1962, pp. 31, 42, 48, 49, 56, as rendered. The papers of Snaith and Kuhn, and Mori, Corollary 5.12, were not read.

## Log, 2026-12-27 (Claude: after works of Ioan James)

The checksums are the first 16 digits of SHA-256.

- **Multiplications** (`hopf-fibrations`). Read on page images: *Multiplication on spheres* I (`cb112a14c6f73e23`), pp. 192–194, and II (`344d0d2ee8ae40c9`), pp. 545, 546, 548, 549. The number 120 is the order of our $\pi_{14}(S^7)$; James does not print it. **Ours:** the difference $\pm(2m-1)\omega$ between $xy$ and $yx$, and the row of orders.
- **Two points change places** (`kervaire-invariant-one`). Read: *The topology of Stiefel manifolds* (`bd36e04986106e0a`), pp. viii, 10, 139 and 140 on page images, pp. 141–142 in the text layer; Selick 1983, p. 432, read before. **Ours:** the arguments for $S^2$, $S^6$ and the odd dimensions, and the table, which combines James, Selick and Hill–Hopkins–Ravenel.
- **Words, the Hopf construction** (`from-unstable-to-stable`). Read on page images: *Reduced product spaces* (`2eab856ed3d7df71`), pp. 176–178; *On the suspension sequence* (`bd24035ac11ce7f1`), pp. 95–98. **Ours:** the case $n=2$, $r=6$ as a proof that the bound of Theorem 7.7 is sharp: $\alpha\in\pi_5(S^2)$ is a multiple of $\eta_2\circ\eta_3\circ\eta_4$, so $[\alpha,\iota_2]=[\eta_2,\iota_2]\circ\eta_4\circ\eta_5$, and $[\eta_2,\iota_2]=0$. The last equation is the known result of Hilton and Whitehead, from memory; their paper was not read.
- **Vector fields over $\mathbb{C}$ and $\mathbb{H}$**. Read in the book on page images: pp. 38, 65, 70, 76. Atiyah–Todd, Adams–Walker and Sigrist–Suter are cited from it and were not read. The numbers $b_k$ and $c_k$ are computed again (`tests/test_james_works.py`); that $b_k$ is the smallest $n$ with whole coefficients is tested for $k\leq4$.
- **Commutators and James numbers** (`bott-periodicity`). Read in the book on page images: pp. 123, 153, 38. **Ours:** the proof that $\pi_{2n+4}(\operatorname{SU}(n))$ has the order $(n+2)!/U$; it is compared with our two formulas for $3\leq n\leq50$.
- **Three errata.** `james_1971_lemma_5_5`: *Products between homotopy groups* (`f43ade1c6377b5bf`), p. 340, and the book, p. 106; `james_1976_preface_dimension`: the book, pp. viii and 141; `james_1976_barratt_mahowald_range`: the book, p. 93. The counterexamples are ours. Whether James or others corrected them later was not looked up.

## Log, 2026-12-27 (Claude: after works of Andrei Suslin)

The checksums are the first 16 digits of SHA-256. The Russian papers were read in the originals; the translations in the texts are ours.

- **K-theory of fields** (`image-of-j`). Read on page images: *Algebraic K-theory of fields* (`6cf738d9ede25a87`, the volume), pp. 230, 232, 235, 237; Merkurjev–Suslin, *The group $K_3$ for a field* (`bc7df4efcf73449b`), pp. 523, 540, 542–544. **Ours:** the images of $\nu$ in $K_3(\mathbb{R})$ and $K_3(\mathbb{C})$, from the table and $K_3(\mathbb{Z})=\mathbb{Z}/48$; the numbers $w$ of quadratic fields, computed for $n<500$ (`tests/test_suslin_works.py`).
- **Unimodular rows** (`vector-bundles`, and four entries `msl_…`). Read on page images: *On stably free modules* (`fb0309abff5d3286`), pp. 537, 539, 547–549; the lecture of 1978 (`cb90bec860dab4d6`, the volume), pp. 326, 327; *Homology of $\operatorname{GL}_n$* (`4080b087bff4d884`), pp. 188, 200. **Ours:** the necessity of $r!$ by $\pi_{2r}(\operatorname{SU}(r))$. The preprint of 2026 on the conjecture was read for another entry, not again.
- **The sheaf $\mathbf{S}_n$**: the description now says that the case $n=3$ is Milnor's conjecture in degree 3 (Suslin 1984, Proposition 4.5) and was proved in 1990 (Proposition 11.10 of Merkurjev–Suslin, "for any field").
- **Bloch group** (`permutations`). Read on page images: *$K_3$ of a field and the Bloch group* (`9a49173498aaaa40`), pp. 181, 183, 192–194, 197, 198. The picture with tetrahedra is common knowledge and not from the paper.
- **Homology of $\mathbb{G}_m$, $\tau$** (`what-tau-is`). Read on page images: Suslin–Voevodsky 1996 in the preprint (`2c7671dbd48077f2`), pp. 6, 29; *Voevodsky's proof of the Milnor conjecture* (`d747feb1a0391106`), pp. 184, 186. **Ours:** the case of $\mathbb{G}_m$ from Theorem 3.1, and the reduction modulo $n$.
- **Two curves** (`why-quadratic-forms`). Read on page images: Suslin–Voevodsky 2000 in the preprint (`9f8d18123fe35352`), pp. 25, 26. The two polynomials are computed again.
- **$\{-1\}^4$** (`eta-is-not-nilpotent`). Read: the lecture of 1986, p. 232, footnote 2. **Ours:** that $\eta^4=0$ is the reason.
- **Two errata**: `suslin_1977_forms_i_r`, `suslin_1999_two_formulas`. Both are computed again. (A third, on a transfer for Bloch groups in the lecture of 1987, was wrong and is deleted: the section assumes that all fields contain an algebraically closed subfield.)

## Log, 2026-12-27 (Claude: after works of Vladimir Voevodsky)

The checksums are the first 16 digits of SHA-256.

- **Strict groupoids** (`hopf-fibrations`, `history`, erratum `kapranov_voevodsky_1991_strict_groupoids`). Read on page images: Kapranov–Voevodsky (`d5042087c6239375`), p. 45; Simpson (`beccaa785dae828f`), pp. 16–18. The proof of Simpson's Proposition 5.3 was not read. That going around twice gives $[x,y]$ is common knowledge, not from these papers.
- **Steenrod squares over a field** (`what-tau-is`, erratum `voevodsky_2003_adem_relations`). Read on page images: *Reduced power operations* (`b23a099d5fe77ef9`), pp. 34, 36, 46, 53, and p. 2 in the text; Riou (`05426ec4b5654718`), p. 40, and p. 2 in the text. **Ours:** the test on products of $H^{*,*}(B\mu_2)$ (`tests/test_voevodsky_works.py`), for $a+b<10$ and five factors.
- **Seventeen conjectures** (`slices-and-lines`). Read on page images: *Open problems* (`76acf314f67553b4`), pp. 11, 22, 28, 31; the other pages by a helper. Hoyois (`7f35ebaccf2172d9`), p. 34; Levine (`5f268002b5ec36a7`), Theorems 6.4.2 and 7.4.2 in the text, without their proofs. That they are Voevodsky's Conjectures 7 and 16 is our reading.
- **Two more errata**: `morel_voevodsky_1999_example_2_20` (`170d4a97b4ac3d0b`, p. 113), `voevodsky_2002_filtration_of_gw`.
- **The sign in 1996** (`the-motivic-sign`). Read on the page image: *The Milnor conjecture* (`3e97acb126cc3b23`), p. 29.
- **The zero slice**: Theorem 6.6 of the paper of 2004 (`ee84d52217938f15`) read in the text; the note in `voevodsky_zero_slice` says so now.

## Log, 2026-12-27 (Claude: after works of Tammo tom Dieck)

The checksums are the first 16 digits of SHA-256.

- **Degrees with symmetry** (new essay, erratum `tom_dieck_petrie_1978_congruences`). Read on page images: tom Dieck–Petrie (`10c7890ec4b190bc`), pp. 273, 275, 277–279, 285–287; the lecture of 1986 (`0375d371245a73ed`), pp. 616, 617. **Ours:** the congruences computed again from tables of marks for $C_2$, $S_3$, $A_5$, and the orders of the Picard groups (`tests/test_tomdieck_works.py`); the stable maps $L\to L^k$; the count of the degree in the map of degree 1. Dress's paper on solvable groups was not read. That the group in Example 2 contains $\mathbb{Z}/2$ is stated there without proof.
- **Heights from symmetries** (`the-chromatic-picture`). Read on page images: *Kobordismentheorie klassifizierender Räume* (`4ec4b8693f523360`), pp. 31–33, without the proofs. **Ours:** the action on $\mathbb{CP}^{p-1}$, and that it can serve as $m_1$.

## Log, 2026-12-27 (Claude: after works of Shôrô Araki and Graeme Segal)

The checksums are the first 16 digits of SHA-256.

- **A table inside a larger one** (`degrees-with-symmetry`). Read on page images: *Idempotents of Burnside rings* (`46d7bbae545e8776`), pp. 1193, 1194, 1210, 1211. **Ours:** that the sign representation carries the whole table of $C_2$-equivariant stems; degree 0 for $\Sigma_5$ computed in `tests/test_araki_works.py`. That $\Sigma_6$ has these perfect subgroups was not computed again.
- **Dividing the sphere by q** (`toda-brackets`). Read on page images: Araki–Toda I (`2354f66ad31de1d9`), pp. 75, 94, 97, 114, 115; II (`450766eac057c1d2`), pp. 82, 88, 91, 107. The orders in Theorem 4.1 computed again for $q\leq48$ from the stems 0 to 3. The group structures and the counts of products were not.
- **What the completion forgets** (`segals-conjecture`). Read on the page: *The representation ring* (`5faf3aee1a87722f`), p. 125, in the text. **Ours:** the element $e$ for $A_5$, the character for the cyclic group with 6 elements. Atiyah's theorem is quoted as common knowledge.
- **Copies instead of additions** (`permutations`). Read on page images: McDuff–Segal (`0aec469720328093`), pp. 283, 284.
- **Two errata**: `segal_1971_rational_groups`, `segal_1971_units_of_profinite_integers` (`8e2649486d0dd6e4`, p. 61, on the page image). The page of Greenlees–Quigley was read earlier for the atlas. The note in `segal_rational_c2_finite` names the first; its statement stays true.

## Log, 2026-12-27 (Claude: after works of Friedhelm Waldhausen)

The checksums are the first 16 digits of SHA-256.

- **Matrices over the sphere** (new essay). Read on page images: Waldhausen 1987 (`e29a0440e5dc6fca`), pp. 392, 393; Bökstedt–Waldhausen (`aa77db82039610db`), pp. 418–425; *Operations* (`1349171cde60ed28`), pp. 390–392, 399, 400, 407–409; the lecture of 1982 (`5cb14543a3fb5788`), pp. 173–180, 192–194; Rognes 2002 (`e0a029862d422c45`), p. 915. Read in the text: Rognes 2003 (`8ec674a34ca3e8d8`), pp. 173, 174, 178–180; Blumberg–Mandell (`225a4a350a37aea4`), Theorem 1.2. No proof was checked. **Ours:** the joint table; the 3-part agrees with Rognes's Example 4.8, the 5-part comes from the formula of Theorem 4.7 there (`tests/test_waldhausen_works.py`); that $k\geq11$ is enough for the loop of concordances.
- **The image of J in K-theory** (`image-of-j`, reference `Waldhausen1982Manifold`). Read on page images: `b4c42298d990fd4e`, pp. 23, 24.

## Log, 2026-12-27 (Claude: after works of Stefan Schwede, Nicholas Kuhn and Heinz Hopf)

The checksums are the first 16 digits of SHA-256.

- **From the sphere to the integers** (new essay). Kuhn, *The Whitehead conjecture …* (`66e704292557ceee`), pp. 1–6, on page images; *Goodwillie towers …* (`a86fc5897753d9c0`), Theorem 6.7, in the text; Schwede, *Equivariant properties …* (`d0a9a343f6402fe1`), pp. 1–3 and 25–31, in the text. No proof was checked. **Ours:** the orders up to stem 10, from Ext and without looking for differentials; the alternating sum of ranks in the stems 1 to 16; the groups for $A_4$ and $\Sigma_5$, computed twice independently (`tests/test_kuhn_works.py`, `tests/test_schwede_works.py`). Nothing was read by Dold–Thom, Goodwillie or Behrens; they are named after these texts and common knowledge.
- **Dividing the sphere by q** (`toda-brackets`, two paragraphs). Read on page images: Schwede (`92029c961d27c280`), pp. 18, 45; Muro–Schwede–Strickland (`61a635f14e46d775`), p. 8, and pp. 1–2 by a helper. The vanishing of the $p$-parts on p. 18 was compared with our stems for $p=3,5$.
- **Exotic spheres with a symmetry** (`exotic-spheres`, erratum `kuhn_quigley_wang_2026_parity`). Kuhn–Quigley–Wang (`3a4755192b89d81b`, version 1), pp. 1–8, 30, 31, 36, 37, in the text. A preprint; no proof was checked.
- **Two open problems**: `curtis_conjecture` (`995055a3e9fa6a00`, p. 8), `kuhn_binary_digits_ext` (`4e358102730b85ca`, p. 438). A short search on 2026-12-27 found no solution of either.
- **Linked circles** (`hopf-fibrations`, errata `hopf_1931_product_theorem`, `hopf_1930_negative_powers`, a citation in `classical_degree`). Read on page images: Hopf 1931 (`3b44afbdd530e77b`), pp. 637–642, 653, 654, 657–659, 662–665; 1926 (`335f65566c1dd59b`), pp. 215–219; 1930 (`305c2506ae606578`), p. 85. **Ours:** that every map $\mathbb{CP}^2\to S^2$ is trivial up to homotopy, as the answer to Hopf's question on p. 642.

## Log, 2026-12-27 (Claude: after works of Donald Davis and Mark Behrens)

The checksums are the first 16 digits of SHA-256.

- **The part that repeats** (new essay). Davis, *Computing $v_1$-periodic homotopy groups …*, in the author's DVI file (`f6d27cccbb03b5ea`), converted; the lines of its pictures are lost, the theorems are not. Read on page images: pp. 4, 6, 22, 23; in the text: pp. 3–7, 43, 44. The numbers of the theorems do not show in the conversion; they are taken from the references to them in the text. Davis–Sun (`98652668b9404600`), pp. 1–8, in the text. No proof was checked. **Ours:** the comparison with the tables, the stems from which the periodic part is present, the degrees in the last table, and the formula with $a-n$, which is our reading of Thompson's groups $J_i(B^{qn})$, tested in 486 cases (`tests/test_davis_works.py`).
- **How much room a projective space needs** (`vector-bundles`). Davis's table of immersions, rows $n\leq32$; *Immersions of RP^{2^e-1}* (`f1c788f37d1940e0`), pp. 1–2. The later literature was only searched.
- **Open problem** `davis_products_with_h`: *An infinite family …* (`7266da483d27e871`), pp. 145–148, on page images.
- **At the prime 3** (`the-root-invariant`). Behrens, *Root invariants in the Adams spectral sequence* (`c2ccd498f6a0527f`), pp. 4 and 45, on page images; Corollary 11.2 on p. 4. The proofs were not checked.
- **A congruence behind each class** (`odd-primes`). Behrens 2009 (`0e3dd22d8aeb5cef`), pp. 3, 4, 28; Behrens–Laures (`cf07b3c3033eff81`), pp. 9, 14–16. **Ours:** the explicit right side of the congruence at $p=5$ (`tests/test_behrens_works.py`).
- **Errata** `behrens_beta_with_large_index`, `behrens_2007_nu_cubed`: read on page images of the preprints (the second: `9f2513b98b11098d`, p. 30).
- **The Barratt–Mahowald conjecture** (`exponents`, the note `two_primary_exponents_of_odd_spheres`, erratum `selick_1984_barratt_mahowald_scheme`). Davis–Mahowald 1989 (`7bc62ff513e2fe81`), p. 49 on the page image, Theorem 1.1 in the text; Selick 1984, p. 97, on the page image again. A mistake of the atlas from 2026-12-04: Selick's scheme was entered without a second source. The largest orders on $S^{11}$ and $S^{13}$ are compared in `tests/test_davis_works.py`.

## Log, 2026-12-27 (Claude: after works of Kervaire, Milnor, Bruner and Baues)

The checksums are the first 16 digits of SHA-256.

- **Reading the class off a manifold** (`hopf-fibrations`). Kervaire 1956 (the volume: `f4866a03076f469e`), pp. 231 and 242 on page images, pp. 219–244 in a text made by OCR. For $d=1,3,7$ the identity with the Hopf invariant is proved on p. 242; for all odd $d$ it is announced in a footnote on p. 220. **Ours:** that the degree $c$ is 0 for the normal framing that belongs to a tangential one, and the table. The class of $SO(3)$ is $2\nu$ in the literature, which agrees.
- **The first examples** (`exotic-spheres`). Milnor 1956 (`8a4401c89e3ab156`), pp. 402 and 403 on page images, pp. 399–404 in the text. **Ours:** the computation modulo 28 with the $\hat A$-genus, and the count 16 and 11. The result is known (Eells–Kuiper 1962, not read).
- **One formula behind many differentials** (`reading-an-ext-chart`). Bruner 1984 (`1a7d793ca742c4e5`), all pages on images; Bruner–Nassau–Tilson (`872ec4e511a7006e`), pp. 3–5. **Ours:** the evaluation in the table.
- **At most three times the stem** (`the-root-invariant`) and the problem `bredon_loeffler_conjecture`. Bruner–Greenlees (`00cae5bd8580fe71`), pp. 289, 290, 294 and 295 on page images.
- **The same element with three discs** (`braids`). Baues–Mikhailov (`be95fe01004ca18d`), pp. 9–14 on page images. **Ours:** the example of degree $k$.
- **Not every table is the table of a space** (`hopf-fibrations`). Baues–Frankland (`0f87adfa55bc0f1c`), pp. 7, 16 and 17.
- **Erratum** `baues_jibladze_2004_missing_differential`: arXiv v1 (`6f71f925885087b9`), p. 17 on the page image. The erratum `mahowald_tangora_1967_table_1_1_2` now cites Bruner directly.
- **Minami's conjecture.** Benson–Li, Theorem 1.4 and Remark 1.1 (v1, p. 3), read again: the indices begin at $f_2$, $p_4$, $D_3(2)$ and $p'_4$. The entry had said "for all j".

## Log, 2026-12-27 (Claude: after works of Jie Wu, Mikhailov and Crabb)

The checksums are the first 16 digits of SHA-256.

- **Homotopy groups as commutators** (new essay). Bartholdi–Mikhailov, arXiv v3 (`09fc0e4aa4e77199`), pp. 1, 2, 13, 16 and 17 on page images; Wu, arXiv v3 (`85822e6fb970cc16`), pp. 31–32; Mikhailov–Passi–Wu (`2e659bd20fcc85e6`), p. 5; Mikhailov–Wu (`817148255d8c6503`), pp. 2 and 7; Ivanov–Mikhailov–Wu (`dd07df95bb2182c5`), pp. 1–2. **Ours:** the computations with the leading terms (`tests/test_wu_works.py`), which prove that the word of order 2 is not cheap. That the orders in the group are exactly 2 and 3 is the paper's.
- **Barratt's conjecture** (`exponents`, problem `barratt_order_of_the_identity`): three preprints, `a2ba8ce7d499bebe` pp. 1–3, `021dfa02500e399d` pp. 1–4, `a834a09a20307e6a` pp. 1–2. No proof was checked; the Lean code was not looked at.
- **Which groups suffice** (`from-unstable-to-stable`): Čadek–Crabb, arXiv v2 (`96563f48f59c214b`), pp. 2 and 3 on page images.
- **Errata** `wu_2009_words_for_eta`, `ivanov_mikhailov_wu_2017_normal_subgroup` (`6d3364bf5295261c`, pp. 2 and 16), `li_pan_wu_2023_quaternionic_cohomotopy` (`461695766388f19f`, p. 11), `cadek_crabb_2006_first_james_number`: on page images of the arXiv versions; the journal versions were not seen.
- `mahowald_1967_table_4_1_misprints`. Mahowald 1967, Table 4.1 (p. 6), as rendered; the entry at $k=8$, column 8, computed with `scripts/tables/stunted_projective.py` for $n=16$ and $n=24$.

## Log, 2026-12-27 (Claude: five $C_2$-stable groups by stunted projective spectra)

- `c2_stems_on_cells`. Isaksen–Wang–Xu, arXiv 2001.04511v3: Table 10, rows $(3,2)$ and $(16,9)$ (p. 116), Table 15, row $(23,6,13)$ (p. 125), Table 18, row $(21,5,11)$ (p. 127); Guillou–Isaksen, arXiv 2404.14627v1, Table 12.1 (p. 55); Beaudry et al., arXiv 2212.07858v3, Lemma 11.6 (pp. 54–55); Mahowald 1967, Table 4.1, rows 18, 19, 21, 22, 23 (p. 7) and p. 12, which agrees in all five places. All as rendered; statements only, except Lemma 11.6. Table 1 of Isaksen–Wang–Xu (p. 5): the second reader had only its text.
- **The groups are our conclusion**, unrefereed (`proofs/ext-c2-groups.md`, §8). A second instance of Claude derived all five before opening the argument and found no fault in its steps. The last page itself, which both use, is ours too.

## Log, 2026-12-27 (Claude: after works of Golasiński, Mukai, Theriault, Gray and Rezk)

The checksums are the first 16 digits of SHA-256.

- **Families of maps, and one point** (new essay). Golasiński–Mukai, arXiv v1 (`aafdcea834aec410`), pp. 1, 3–5, 7–10, 21, 28–35 on page images; Cutler–Theriault, arXiv v3 (`67a3f30eba776295`), pp. 1 and 3 on page images, p. 2 as text. The papers behind the numbers 12, 24, 40 and 120 were not read. **Ours:** the count along the EHP sequence and the comparison with the printed table (`tests/test_families_of_maps.py`), and $\pi_2$ of the gauge groups of $\mathrm{SU}(2)$.
- **Exponents**: Theriault, arXiv v1 (`32d1e9e955fca3e1`), pp. 1 and 3; Davis–Theriault (`f8703c302162f0aa`), pp. 196 and 198, all on page images. The remark on the stem $2p-3$ is ours; it agrees with the column of factors in the table.
- **A logarithm for units** (new essay). Rezk, arXiv v2 (`ff61acd0253e52cb`), pp. 1–3, 5 and 6; Rezk, arXiv v1 (`6cce80b85dad3463`), pp. 1–6 and 8, on page images. **Ours:** all numbers from the example by hand on (`tests/test_logarithm.py`), and the names of the modular forms, which rest on $E_4^3-E_6^2=1728\,\Delta$ and on the eigenvalues.
- **Errata** `golasinski_mukai_2004_g18_s10` (Toda, *Composition methods*, p. 155, on the page image; the argument is ours), `golasinski_mukai_2004_g34_s25`, `mahowald_1967_whitehead_product_eta_eta_sigma` (the memoir itself not looked at), `kaji_ohsita_theriault_2015_exponents` (`02d4145d825e6dbd`, pp. 17, 27 and 28), `rezk_2008_power_operations_signs`.
- **Spheres that are not spheres** (`the-chromatic-picture`): arXiv 2212.07858v3 (`b0a666c342de2c74`), pp. 2 and 3 on page images, p. 1 as text; arXiv 1210.7033 (`48d425364b669311`), p. 2. Erratum `goerss_2008_survey_adams_facts`: arXiv 0802.1006 (`d3d4c720d2bf4d1e`), pp. 8 and 44.
## Log, 2026-12-27 (Claude: odd parts after Imanishi and Oka)

- Imanishi 1967 (J. Math. Kyoto Univ. 7): pp. 221–223, 236–239, as rendered; Theorems 1 and 2 evaluated in `tests/test_imanishi_odd_parts.py`, 264 groups that the atlas had, none different.
- Oka 1969 (J. Sci. Hiroshima Univ. Ser. A-I 33): pp. 161–166, 180–183, 185–195, as rendered; Theorem 0.6 compared with Imanishi in 157 degrees; one misprint, p. 189. $\operatorname{SU}(5)$ in degrees 34 and 36 and $\operatorname{SU}(6)$ in 36 have only this theorem as a source at 3; its proof was not followed.
- Oka 1972 (Hiroshima Math. J. 2): pp. 99–100, Theorems A and B; Ravenel 2003, Table A3.4 (p. 369), has five of the seven brackets. Oka 1971, pp. 305–306, and Oka 1975 III, pp. 407–408, 432–437: nothing entered.
- Morisugi 1987 (J. Math. Kyoto Univ. 27): pp. 367–368; Lundell 1992, pp. 255–257. Our check sees orders only and does not settle $n\equiv6\pmod 8$.
- Shimomura 2000 (Hiroshima Math. J. 30): pp. 345–346, with Belmont–Shimomura, arXiv v2, p. 2. Mimura–Oda 1981 (J. Math. Kyoto Univ. 21): pp. 171–172, 182–186. Harris 1963 (Trans. AMS 106): pp. 174–175, nothing entered. Nomura 1980: skimmed only.
- **The steps of ours** ($\operatorname{SU}(6)$, $\operatorname{SU}(7)$, $\operatorname{Sp}(3)$, $\operatorname{Sp}(4)$, 22 cells of $\operatorname{SO}(n)$) are unrefereed. A second instance of Claude derived the 120 cells again with Adams operations and exact sequences before looking at the values: no difference; in a few cells at 3 only the order.

## Log, 2026-12-27 (Claude: unstable groups over $C_2$ beyond the metastable range)

- `c2_unstable_three_sphere_groups`, `c2_unstable_beyond_range_groups`. Toda 1962, pp. 40, 42, 43 and 61, as rendered. **The 159 groups are our own argument**, unrefereed; 59 cells known before agree with the program that gives the first table, the 64 cells of the second have no value from elsewhere.
- Two further instances of Claude read them. One wrote down 19 of the 95 cells of the first table before opening the proofs, all equal, and followed the proofs of the rest; 12 disagreements with a scratch check are faults or omissions of the check (§20). The other derived the 64 cells of the second table by another exact sequence: 62 equal; for one it had only the order, for one it had made a slip at 3. Both used the values of Toda and the stable groups of §11 as cited.

## Log, 2026-12-27 (Claude: after works of Crowley, Krannich, Galatius and Mathew)

The checksums are the first 16 digits of SHA-256.

- **Exotic spheres from families of discs** (new essay). On page images: Crowley–Schick–Steimle, arXiv 1612.04660v3 (`d22365237233209b`), pp. 1, 2, 8, 23 and 24; arXiv 2012.13634v1 (`9c26a21bfe2937be`), pp. 2 and 3; Krannich–Kupers–Mezher, arXiv 2509.19074v2 (`253cecac885fde63`), pp. 2–4; Krannich, arXiv 1902.10097v2 (`acf3ea9d4c15b2d7`), pp. 2, 4 and 14, and arXiv 1802.02609v2 (`252c9478873ca04d`), pp. 2 and 11; Galatius–Randal-Williams, arXiv 1407.4680v2 (`a5a9181aff5cc4cb`), p. 2. The papers of Burklund, Hahn and Senger behind the exception $n=11$ are cited through Krannich. **Ours:** both tables, from our stems (`tests/test_spheres_from_discs.py`), and the brackets written in $\pi_*(PL/O)$.
- **Exponents**: Mathew, arXiv 1501.07561v2 (`25dbb9c0c9f63531`), p. 4 on the page image. The comparison with all our stems (up to 127, where known) is a test.
- **Exotic spheres**: the number 15 of 27 from Crowley–Escher, arXiv math/0004147v1 (`11eb8f4369fe908d`), p. 1 on the page image; it is the result of Eells and Kuiper at second hand.
- **Erratum** `crowley_schick_gromoll_table_dimension_17`: both tables on page images (arXiv 1204.6474, p. 12: `1fa66d23c782b84c`).

## Log, 2026-12-27 (Claude: after works of Burklund, Senger, Stolz, Arone, Angeltveit and Szymik)

The checksums are the first 16 digits of SHA-256. All cited pages were read on page images, unless said otherwise.

- **How big are the stable stems?** (new essay). Burklund, arXiv 2203.00670 (`7b6c1919fd5f93ab`), pp. 2–5; Schlank's report for the congress of 2026 (`73cd9f80c3684d21`), pp. 434, 435, 447 and 448. **Ours:** both tables (`tests/test_how_big_are_the_stems.py`) and the remark that the two conjectures contradict each other.
- **Toda brackets**: Burklund, arXiv 2203.14787v2 (`22970ed6b856ce52`), pp. 1, 2, 6 and 7.
- **Exotic spheres from families of discs**, three passages: Kramer–Stolz (`7be746857129f274`), pp. 2–4; Senger–Zhang, arXiv v3 (`fba823a3a7e79e51`), pp. 1–3; Rosenberg–Stolz (`523a4e52245c277b`), pp. 3 and 4; Burklund–Senger, arXiv 2007.05127 (`71cdabe972e94f50`), pp. 3, 9 and 26. The papers of Eells–Kuiper, Wall and Frank were not read. **Ours:** the numbers of spheres without positive scalar curvature, and the agreement with the triangular numbers.
- **The chromatic picture**: Angeltveit, arXiv 2610.23215v1 (`d55f1e9aec13bb71`), pp. 1–3; a preprint, the proof was not checked; Toda 1971 and the two papers from OpenAI are cited through it.
- **Degrees with symmetry**: Angeltveit, arXiv 2109.04625v1 (`163e1db07267d486`), pp. 1 and 2; Szymik, arXiv 2002.04878 (`c098763f3be996f4`), p. 6. The numbers for $C_8$ and $C_{15}$ are ours.
- **Image of J**: Krause–Senger, arXiv 2409.20523v1 (`6738bba06ffbda6a`), p. 1. **Braids**: Arone, arXiv math/0505388v1 (`9738cde41c16e52e`), pp. 1–3; Arone–Ching, arXiv 1902.00803 (`435e351b554c07c9`), p. 16. The papers of Smale and Vassiliev are cited through Arone.
- **Errata** `burklund_senger_2020_coker_j_23` and `angeltveit_2021_rank_of_ro_cp`.

## Log, 2026-12-27 (Claude: after works of Balmer, Strickland, Randal-Williams and Lawson)

The checksums are the first 16 digits of SHA-256. All cited pages were read on page images.

- **The primes of the stable homotopy category** (new essay). Balmer–Sanders, arXiv 1508.03969v2 (`f10e30c697390648`), pp. 2–5; Balmer, arXiv 1912.08963 (`90e011ad76749c2d`), pp. 5 and 6; Barthel and five others, arXiv 1709.04828 (`b72215c0fe3c18d8`), pp. 3 and 5; Heller–Ormsby, arXiv 1608.02876 (`004197880c892cf4`), pp. 2, 3, 5, 6, 15–17 and 20; Balmer–Gallauer, arXiv 1906.02941 (`495ec7c46b33816a`), pp. 2, 3 and 5; Shepperson–Strickland, arXiv 1206.0137v2 (`61bb9f390354d05f`), pp. 1 and 2. The papers of Thornton and Freyd are cited through these. **Ours:** the column "what is counted", the example of the free set $C_p$, the table of supports, the count of 14 as a check (`tests/test_prime_ideals.py`).
- **Kervaire invariant one**: Keating–Randal-Williams, arXiv 2104.13154v2 (`55bbe6f08b6979ba`), pp. 1, 3, 4 and 6. The entry for $n=62$ is our combination with the preprint of Lin, Wang and Xu.
- **Exotic spheres from families of discs**: Gripaios–Randal-Williams, arXiv 2601.20828v1 (`f1559dddc0dbdc83`), pp. 1, 3, 4 and 8.
- **The chromatic picture**: Lawson, arXiv 1703.00935v2 (`170afff8d95b2c8f`), pp. 5–7; Lawson–Naumann, arXiv 1101.3897v3 (`635856f7e133183e`), pp. 3 and 48. Senger's theorem for odd primes is cited through Lawson. **Hopf fibrations**: Lawson, arXiv 1311.0796v1 (`716bc0138eb5c921`), pp. 2 and 6.
- **Erratum** `lawson_naumann_2012_series`, **problem** `freyd_generating_hypothesis`.

## Log, 2026-12-27 (Claude: a sharper count for the ranges of the stems 91 to 173)

- **`data/ext/stem-ranges-lwx-2.json`**, no entry: 19 lower ends rise, no upper end moves. No source was read again; the inputs are those of the logs above. The rule is in `proofs/stem-bounds.md` §6, ours and unrefereed. Two programs, written apart by the same instance of Claude, give the same 83 ranges.
- **A test corrected.** The blind test described there withheld differentials only, and so did not test the lower end. It now also calls permanent classes undetermined: 2640 cases to stem 90, none wrong.

## Log, 2026-12-27 (Claude: five differentials, ranges in the stems 113 to 115 and 124 to 127)

- **Read by scripts:** the rows of the data set of Lin, Wang and Xu named in `proofs/stems-push.md` §22, for the sphere, the cofibre of η and the complex CW_nu_eta_2 with its boundary map; the row of $D_{11}$ in the table of Isaksen, Wang and Xu for $C\tau$.
- **Ours, unrefereed:** the five differentials and the seven ranges. More than one instance of Claude read each differential; the exclusions by weights into stem 126 are from one program. Two programs, written apart, give the same ranges in all 83 stems.
## Log, 2026-12-27 (Claude: after works of Greenlees, Dugger and Hill)

The checksums are the first 16 digits of SHA-256. All cited pages were read on page images.

- **Kinds of commutativity** (new essay). Blumberg–Hill, arXiv 1309.1750v3 (`f8d9e0ab46c248cf`), pp. 1, 3, 4 and 26; Hill–Meng–Li, arXiv 2212.11250v1 (`e96d9c8d851b60c4`), pp. 1 and 2; DeMark and six others, arXiv 2604.00335v1 (`909b6e614fec9fc3`), pp. 1 and 7. Balchin–Barnes–Roitzheim is cited through these. **Ours:** the explanation with $x\cdot gx$, the lists for $C_4$ and $C_p$, and the counts for $S_3$, $C_6$ and Klein's group; `tests/test_kinds_of_commutativity.py` recounts the Catalan numbers up to $C_{16}$, not the pairs.
- **Degrees with symmetry**: Greenlees–Quigley, arXiv 2205.02382v2 (`a194a8044893218e`), pp. 4 and 7–11. The table for $S_3$ and the examples are ours (`tests/test_infinite_ranks.py`).
- **Hopf fibrations**: Dugger–Isaksen, arXiv math/0309197v1 (`1aac148dfff77785`), pp. 1 and 2, and arXiv math/0609301 (`69bba39b0b5de952`), pp. 3 and 6. The table is computed by us from the condition; the example with 3, 5 and 7 squares is ours.
- **The primes of the stable homotopy category**, the circle: Greenlees, arXiv 1706.07868 (`b8862273e2f99d30`), p. 4.
- **The motivic sign** and the problem `weights_and_the_motivic_sign`: Dugger–Dundas–Isaksen–Østvær, arXiv 2212.03938 (`cdc74f3a95a71e8e`), pp. 4 and 5.
- **Errata** `greenlees_quigley_2022_orientations`, `greenlees_2025_fixed_dimensions`, `hill_hopkins_ravenel_2017_nu_cubed` (arXiv 1502.07611v2, `e85c76f821445ea3`, p. 47).
## Log, 2026-12-27 (Claude: brackets through small complexes, stems 61 to 92)

- Notes `two_primary_outside_j_61_to_63` to `_91_and_92` (all but `_69_and_70`) and `two_primary_small_complexes_63_to_92`: rows of the dataset of Lin, Wang and Xu (files of February 2025), read by a program and not computed again; its `instructions.pdf`, pp. 4, 10, 13, 15; arXiv 2412.10879v2, p. 8; Isaksen–Wang–Xu v3, pp. 79, 110, 111, 116, 134; Bruner–Rognes, p. 339: as rendered.
- **The reading as brackets is ours**, unrefereed, and so are the arguments for the last entries in stems 74 and 88 and for a differential behind the bracket of $\Delta^2g_2$ (92). A second instance of Claude derived the rule again and found 20 brackets of Isaksen–Wang–Xu's Table 10 with it, none contradicted. For every bracket the tables, or for three of them Ext, were asked whether another element in the class of the last entry gives zero; none does. The bracket of $\Delta h_2^2A'$ rests on the machine rows alone.

## Log, 2026-12-27 (Claude: the symplectic groups after Mimura and Toda)

- `mimura_toda_1964_sp_3_4`, `sp_3_to_5_elements_to_24`, `mimura_toda_1964_symplectic_misprints`. Mimura–Toda, Homotopy groups of symplectic groups (1964), pp. 251–273, all as rendered, with the proofs: the table (p. 252), Theorem 2.2 (p. 256), §§3–5, Lemma 5.3. All 141 groups compared by a program. A second instance of Claude listed the generators again from pp. 256–268 before opening the entry: no difference.
- `sp_4n_plus_2_even`, `sp_4n_plus_2_odd`, `sp_4n_plus_3`, `sp_4n_plus_4_odd`. Harris 1963, the tables on pp. 174–175, as rendered; statements only, the proofs were not read.
- `oguchi_1964_5_2_epsilon`. Ôguchi 1964, pp. 66–67, 85–103 and 107, as rendered. **The corrected relations are our conclusion**, unrefereed; the second reader derived the same three first. An earlier paper of Ôguchi (1963), quoted there, was not available.

## Log, 2026-12-27 (Claude: recent motivic and chromatic papers)

The checksums are the first 16 digits of SHA-256. All cited pages were read on page images.

- **Families** `rondigs_eta_periodic_char2`, `rondigs_eta_periodic_char2_zero` and the rule `rondigs_eta_periodic_char2_negative`: Röndigs, arXiv 2610.03069v2 (`8f387a9449c17891`), Lemma 5.6 to Theorem 5.8, pp. 19 and 20. The theorem names the ring; the list by stems is ours. The proof compares with the complex numbers, where the generator of the polynomial part lies in stem 4 and not in stem 2; we did not follow this step in detail.
- **η is not nilpotent**: Isaksen–Kong–Li–Ruan–Zhu, arXiv 2504.16220v1 (`77bc9f0109c31236`), pp. 1, 2, 5 and 6. The weights for $k\leq10$ are compared with our table of Ext in `tests/test_periodic_classes.py`, by degree only. The remark on $d_2(e_0)$ is ours.
- **Toda brackets**, dividing by forms: Röndigs, arXiv 1910.00834v1 (`0add9c3358b6b17c`), pp. 9–11. The explanation with real points is ours.
- **From the sphere to the integers** and the problem `telescopic_convergence_of_the_sphere`: Blumberg–Mandell–Yuan, arXiv 2110.03733v2 (`815cef3839ab90c3`), pp. 2–4. The table of negative groups is ours, from the K-groups of the integers.
- **Errata** `isaksen_kong_2025_periodic_family`; `beaudry_2017_d3_alpha_family` (arXiv 1712.09083v1, `3d4c7649b82acff6`, p. 4).

## Log, 2026-12-27 (Claude: four-manifolds and the stems)

The checksums are the first 16 digits of SHA-256. The cited pages were read on page images, except Lin's, which were read as text.

- **Four-manifolds and the stems** (new essay) and the problem `eleven_eighths_conjecture`: Hopkins–Lin–Shi–Xu, arXiv 1812.04052v3 (`29e155791ad04ad5`), pp. 4–7 and 9; Bauer, arXiv math/0204267v1 (`ec6c4b2e329eb948`), pp. 1–3, 15 and 16; Bauer–Furuta, arXiv math/0204340 (`c47e295d56158811`), pp. 2 and 15; Kronheimer–Mrowka, arXiv 2001.08771v2 (`52924608416332dd`), pp. 1, 8, 12 and 13; Lin, arXiv 2003.03925v6 (`a8a5bc680e9b381b`), pp. 1–3. **Ours:** the formula $\bar x\,i\,x$, the comparison of the three bounds. `tests/test_four_manifolds.py`. From memory, not from a source: Rokhlin's theorem, and that the integer invariant of K3 is 1.
- **Erratum** `bauer_2004_four_summands`: the argument is ours.

## Log, 2026-12-27 (Claude: knots and the Steenrod square)

The checksums are the first 16 digits of SHA-256. The cited pages were read on page images, except p. 2 of the first paper and p. 1 of Seed's, which were read as text.

- **Knots and the Steenrod square** (new essay) and the problem `complex_projective_plane_in_a_knot`: Lipshitz–Sarkar, arXiv 1112.3932v6 (`6c996f6409ed6b55`), pp. 2 and 63, and arXiv 1204.5776v3 (`bad6f9461c277d32`), pp. 2 and 35–37; Seed, arXiv 1210.1882v1 (`1a82aeab0e990982`), pp. 1–3; Lawson–Lipshitz–Sarkar, arXiv 1505.00213v2 (`27dfee9b48d1cb68`), pp. 3 and 4; Lobb–Orson–Schütz, arXiv 1710.01798v2 (`c18f2185a219a471`), pp. 1, 47 and 48. **Ours:** the table of cells, the remark on $\nu$. `tests/test_knots.py` recomputes the two Jones polynomials and the squares on the pieces, not the squares on the knots.

## Log, 2026-12-27 (Claude: stems in physics)

- **Stems in physics** (new essay): Freed–Hopkins, arXiv 1604.06527 (SHA-256 `65899044c221d805`), pp. 4, 36, 69, 88, 91 and 92; Gaiotto–Johnson-Freyd–Witten, arXiv 1902.10249 (`9f5a9021103ff858`), printed pp. 6, 14, 17 and 18; all on page images. `tests/test_stems_in_physics.py` derives the table of phases from the table of bordism groups. **Ours:** that $k$ units of flux are $k\nu$, and the last section. From general knowledge, without a source read here: that $\eta$ and $\eta^2$ generate the Spin bordism groups in dimensions 1 and 2.

## Log, 2026-12-27 (Claude: counting lines)

- **Why quadratic forms**, counting lines: Kass–Wickelgren, arXiv 1708.01175v2 (SHA-256 `9552346bb6145452`), pp. 1–4; Srinivasan–Wickelgren, arXiv 1810.03503v3 (`57d6b72555b7d937`), pp. 1 and 2; on page images. The example over $\mathbb{Q}$ is ours; `tests/test_lines_on_a_cubic.py` compares all invariants of the forms.
- **Erratum** `kass_wickelgren_2021_rank`.
- **η is not nilpotent**: the explanation of the period 2 in characteristic 2 is ours.

## Log, 2026-12-27 (Claude: fair division)

- **Braids**, cutting a cake fairly: Blagojević–Ziegler, arXiv 1202.5504v3 (SHA-256 `ec7fde52521889e5`), pp. 1–3, 16 and 17, and Frick, arXiv 1502.00947v2 (`69c75795134dcf33`), pp. 1–3, on page images; Karasev–Hubard–Aronov, arXiv 1306.2741v2 (`82aee62a877a2b0d`), p. 1, and Akopyan–Avvakumov–Karasev, arXiv 1804.03057v14 (`f4432ce09060d67a`), pp. 1 and 2, in the text of the file. `tests/test_fair_division.py` recomputes the common divisors up to 199.

## Log, 2026-12-27 (Claude: stretching spheres)

- **How far must a sphere stretch?** (new essay) and the problem `small_dilation_of_homotopy_classes`: Guth, arXiv 1211.1057v3 (SHA-256 `ed44a4710c44391a`), pp. 1–3, 67 and 68; Berdnikov–Manin, arXiv 1912.00590v3 (`c85c1c2bb90126fa`), pp. 1–3; Chambers–Manin–Weinberger, arXiv 1611.03513v3 (`26fc2131771a8477`), pp. 2 and 3; all on page images. **Ours:** the example with $\eta$ and a map of degree $d$, and the count of 10 open elements in $\pi_6(S^3)$. Gromov's papers were not read; his results are cited from the three papers. `tests/test_stretching_spheres.py` compares the table with the theorems.
- **Erratum** `guth_2013_torsion_elements`.

## Log, 2026-12-27 (Claude: the 2-primary group in stem 101)

- **`classical_stable_pi_101_two_primary`**, `conclusion: atlas`; it supersedes the entry for the order. **Read by scripts:** the rows of the data set of Lin, Wang and Xu named there, for the sphere, the cofibre of 2 and the complex CW_2_eta_nu_sigma, and their files of the maps between them.
- **Ours, unrefereed:** the argument, `proofs/stems-push.md` §23. Two instances of Claude read it with the task to refute it and found no gap in the last version; the products with $h_3$ and $h_0^2h_5^2$ and the images in the complex were computed three times.
- **Not claimed:** the 3-primary part. Ravenel's Table A3.4 and Theorem 7.5.3 differ in this stem.
## Log, 2026-12-27 (Claude: second reading of the motivic passages)

Another session read the passages on counting lines, characteristic 2 and the motivic sign against the cited papers and recomputed the formulas. Changed after it: that all 27 lines of the Fermat cubic have $D=1$ is now proved in the text (our argument); the theorem on four lines has its hypotheses; the injectivity in degree 3 is cited as the atlas cites it elsewhere; the remark that the conjecture on weights fails over $\mathbb{C}$ rests on pp. 4 and 5 of Dugger–Dundas–Isaksen–Østvær, where $\tau\nu$ is the example.

## Log, 2026-12-27 (Claude: second reading of five new texts)

Two independent readers compared the essays on four-manifolds, knots, stems in physics and stretching spheres, and the section on fair division, with their sources, in the text of the files. About 30 places were changed. The main ones: in *Knots* the first of the two spectra is $\Sigma\mathbb{RP}^2\vee S^4$; in *Stems in physics* the relation of $\mathbb{Z}/16$ to free fermions is now marked as conjectural (Freed–Hopkins, Conjecture 9.70 and pp. 89–90), as is the group $\mathbb{Z}$ in the first row; in *Four-manifolds* the exceptions to the 10/8+4 bound are up to homeomorphism. The changed places were compared with the sources once more.

## Log, 2026-12-27 (Claude: second reading of twelve more essays)

Four independent readers compared twelve essays with their sources: *Degrees with symmetry*, *Kinds of commutativity*, *Prime ideals*, *Matrices over the sphere*, *From the sphere to the integers*, *Spheres from discs*, *The part that repeats*, *How big are the stems*, *A logarithm for units*, *Families of maps*, *Commutators* and *Permutations*. About 50 places were changed. Seen again on the page for this: Crowley–Schick–Steimle p. 24, Thompson pp. 537 and 552, Suslin p. 181; in the text of the file: Heller–Ormsby (arXiv 1608.02876v2) pp. 5 and 16, Blumberg–Mandell pp. 2–4, Blumberg–Mandell–Yuan pp. 1–2, Davis p. 22, Burklund pp. 3–5, Rezk, Bartholdi–Mikhailov pp. 1–2, Mikhailov–Wu pp. 1, 2 and 7. The other changes rest on the readers' reports.

The main ones: in dimension 7 all spheres come from $D^5$, at most 14 from $D^4$ and only the usual one from $D^3$ (each number was one too high); the essay on prime ideals pointed to another paper by the same authors of the same year; $K_8$, $K_{12}$ and $K_{16}$ of the integers are missing in the table of the K-theory of the sphere, and it now says so; the formula for the negative homotopy groups is for the localization at $p$, not the completion; Thompson's theorem in the stems $qa-2$ holds for $a>n+\nu(a)$, and the rule for the other $a$ is our reading of the tables; the logarithm sends Eisenstein series of *even* weight to zero; the relation behind the Bloch group is $x\otimes y=-y\otimes x$, not that of the exterior square.

## Log, 2026-12-27 (Claude: second reading of the passages added to 18 older essays)

Four independent readers compared the passages that are new in *Hopf fibrations*, *Toda brackets*, *Vector bundles*, *Bott periodicity*, *Exotic spheres*, *Braids*, *Image of J*, *Kervaire invariant one*, *Segal's conjecture*, *The chromatic picture*, *Odd primes*, *Reading an Ext chart*, *The root invariant*, *From unstable to stable*, *Exponents*, *What τ is*, *η is not nilpotent* and *Slices and lines* with their sources. About 45 places were changed. Seen again for this: Kervaire's thesis p. 220 (page), Behrens (arXiv 0804.0363v2) pp. 3–4, Bruner 1984 Theorem 3.4, Kuhn–Quigley–Wang Theorem 8.1 and Remark 7.4, Arone–Ching Theorems 3.5 and 3.17, Bachmann–Hopkins Theorems 7.2 and 7.3, Segal Proposition 3.10. The other changes rest on the readers' reports.

The main ones: that the semi-characteristic gives the Hopf invariant is proved in Kervaire's thesis for $d=1,3,5,7$ only, and is a conjecture there for the other odd $d$, with a proof announced in a footnote; the bound "at most three times the stem" for the root invariant is a conjecture at the prime 2, and fails at 3; the converse theorem of Behrens has two more hypotheses; by a theorem of Nave, which we know only from papers that cite it, there is no $V(4)$ at $p=7$; the slices of the sphere are known over fields with the characteristic inverted, and without that only by a recent preprint and a step of ours.

## Log, 2026-12-27 (Claude: second reading of the new errata and open problems)

Three independent readers went through the 42 new errata, tried to defend each author, and recomputed the corrected statement; a fourth compared the 12 new open problems and the entries on $\eta$-periodic stems in characteristic 2 with their sources. One erratum was wrong and is deleted (`suslin_1987_transfer_bloch`: the hypothesis on the first line of the section had been overlooked; page image, p. 237). In `suslin_1999_two_formulas` only the index remains: the characteristic number is that of the normal bundle, as in Voevodsky's preprint of 1996 (before Definition 3.5), and its sign is right. Corrected in our own corrections: the values in the rows AII and DIII of `kaji_ohsita_theriault_2015_exponents` (pp. 17 and 28 on page images), the place in `baues_jibladze_2004_missing_differential` (p. 17), the group elements in `greenlees_quigley_2022_orientations`, a page of Toda. Added: a fifth formula in `goerss_2008_survey_adams_facts` (p. 44), and the place in Mahowald's memoir (Theorem C and Table 2, pp. 3–4), which had been known only second-hand. The other errata were confirmed on the page and by recomputation, except where the entry says what was not seen. Six open problems have more exact statements or attributions.
## Log, 2026-12-27 (Claude: groups that rested on Mahowald's table of 1967)

- `c2_stable_pi_15_12`, `_16_12`, `_17_12`, `mahowald_1967_so_metastable`, `so_metastable_stunted_projective`. The basis is now our own computation of $\pi_{n+k}(P_n)$ (`proofs/stunted-projective-groups.md`, §§2, 3 and 6), unrefereed; Mahowald 1967, Table 4.1, is a confirmation. A second instance of Claude followed steps 20 to 25 (step 26 there), computed Ext again with the Λ-algebra in part of the range, and compared the differentials with 40 $C_2$-stems of the atlas. Not derived by hand: the differentials for $n=23$ to $37$. Guillou–Isaksen, Figure 14.5 (v1, pp. 95–97), as rendered.
- `mahowald_image_of_j_nonvanishing`: only the roles of the citations changed; nothing read anew.

## Log, 2026-12-27 (Claude: the last open groups at 3 of four classical groups)

- `su_5_6_degrees_31_35_odd_part`, `sp_3_4_degrees_33_34_odd_part`, `so_7_to_10_degrees_33_34_odd_part`. Imanishi 1967, p. 223, (1.1) to (1.3); Oka 1969, pp. 163, 188–190, (6.5), (6.7), (6.8)(i) to (viii): as rendered. Harris, Toda and Mimura–Toda were read earlier, not again.
- **The 16 groups are ours**, unrefereed. A second instance of Claude derived the 3-parts of the eight groups of $\operatorname{SU}$ and $\operatorname{Sp}$ before opening them, by K-theory in another basis and an unstable Adams $E_2$-term: no difference. Of the 125 agreements with groups that the atlas had, only 18 test the rule for $\beta$ classes; the same recipe agrees with Imanishi's theorems in 402 groups outside the atlas.

## Log, 2026-12-27 (Claude: what a source states after all, found while making `/new-results/`)

- Lundell 1992 (`1bf7c65a8b2f1c57`), pp. 258 and 260, on the page images: $\pi_{14}(\operatorname{SO}(n))$ for $n=10,11,12$ and $\pi_{15}(\operatorname{SO}(10))$ stand there. `so_degree_14`, `so_degree_15` and `su_7_9_11_odd_part` (Imanishi 1967, Theorem 1) are no longer marked as concluded by the atlas.
- `classical_stable_pi_90_lwx` is marked so now, as its note always said. `classical_stable_pi_101` puts the 2-primary part (ours) and Nakamura's 3-primary part together; no new reading.

## Log, 2026-12-27 (Claude, Opus 5.6): chromatic splitting at heights 3 and more

- **Beaudry–Schlank** (hexagon:2610.00138v1, 5 pp.): read in full, text layer. Theorem 1.1 (p. 2), 2.6 and 2.10. We followed the argument: the lemma on the filtration needs $p-1\nmid n$, which holds in the range because $p-1<n<2(p-1)$; $2(p-1)^2>n^2$ is the bound on $n$; $\beta_1^{16}$ lies in stem 608 and $\beta_1^5$ in stem 50. The inputs from Nave (2010) and
  Henn–Karamanov–Mahowald (2013) were not read. No conflict with Corollary B of Barthel et al.: at $n=p$ and $n=p=3$ its hypothesis $p-1\nmid n-1$ fails, and at larger $n$ the class is seen at height $p-1$, not $n-1$. Barthel et al. report the disproof as AI-generated, and a second AI-generated document that claims the strong form in coheight one for $p>h+1$, without judging them (Remark 5.1.6(5)). The paper of OpenAI on filtrations asserts less: no direct sum.
- **OpenAI**, github.com/openai/math at `0364b3e0`: *A rational obstruction …* (Theorem 1.1, Corollary 1.2, p. 2), *Filtered chromatic splitting …* (Theorem 1.1, p. 3), *Failure of finite assembly …* (Theorem 1.1, p. 2), *Counterexamples to weak chromatic splitting …* (introduction and the section on the kernels). Statements read, long proofs not checked, no Lean proof there, no review by a person found.

## Log, 2026-12-27 (Claude, Opus 5.6): smooth structures on the 4-sphere

- **The statement in Lean** (openai/math at `0364b3e0`, `lean/ComparatorChallenges/SmoothPoincare.lean`): read. It negates "every Hausdorff smooth 4-manifold, in Mathlib's sense, homotopy equivalent to the unit sphere of $\mathbb{R}^5$ is diffeomorphic to it"; permitted axioms `propext`, `Quot.sound`, `Classical.choice` (`SmoothPoincare.json`). `lean/docs/381.md`: the Lean proof differs from the papers. **Not built here.**
- **Sutherland** (math.mit.edu/~drew/exotic4sphere, version of 2026-12-08): summary and the section on the statements read. **manolesc/ExoticFourSphere** at `5845c7a2`: the README read; it says that those who post it do not claim to understand the write-up yet. Q. Ren (Stanford), a post of 5 December 2026: finds the statement right, and calls the second argument of OpenAI, by Khovanov homology, unverified.
- **Added by OpenAI on 12 December** (commit `2c4c41bc`, not mentioned in `lean/docs/381.md`, and after Sutherland's check, which is of `231fff3d`): `OAI.Geometry.SmoothPoincareClearing.smooth_dimension_four_false`, by Khovanov homology, and `OAI.Yamabe.family`, infinitely many pairwise non-diffeomorphic smooth structures with $\lVert R^-\rVert_2\geq c>0$ for every metric. Both are targets in `lean/formalization.yaml`. The files with the statements read, no `sorry` or `axiom` in them; the imports not checked, **nothing built here**, no outside check found.
- **Kervaire–Milnor** p. 504, page image: $\Theta_n$ is defined up to h-cobordism, and the table gives order 1 for $n=4$. The entry said "$\Theta_n=0$, that is, a unique smooth structure"; this is now claimed for $n\geq5$ only.
- **OpenAI**, *Polynomial monopole degrees …*: Theorem 1.1 (p. 2) read, proof not checked. **formal-conjectures** at `ca52fdd1`: `Poincare.lean` read again.

## Log, 2026-12-27 (Claude, Opus 5.6): a claimed proof of Curtis's conjecture

- **OpenAI**, *The Stable Hurewicz Image of the Sphere at Two* (openai/math at `0364b3e0`): Theorem 1.1 and Corollaries 1.2, 1.3 (p. 2) read; the list of dimensions agrees with ours. The last section, which derives the theorem from the lemmas, was followed line by line without finding a gap. **Not checked:** the lemmas on weights, on cones and on fourth powers, and Kuhn's lifting theorem, which bounds the Adams filtration by 2.
- **A test of the lemma that carries the weight** ("Algebra obstruction", on $\mathrm{Sq}^m\otimes v$ in $I\otimes_AM_k(n)$, $M_k(n)=\Sigma^nd_0^nD_k$), by our own program: linear algebra over $\mathbb{F}_2$ with the Milnor basis, for $k=1$ ($n\le10$, $m\le46$), $k=2$ ($n\le6$, $m\le44$) and $k=3$ ($n\le6$, $m\le46$). In the 64 cases that satisfy the hypothesis the tensor is nonzero only for $n=k=1$ and $m=2,4,8,16,32$, as the lemma says; in 496 cases with $m$ odd it is zero, as it says too. This is evidence in a small range, not a proof.
- No review by a person was found; the index oai-math-revised has no note by a person on this paper.

## Log, 2026-12-27 (Claude, Opus 5.6): the Kervaire classes at odd primes

- **Ravenel 2003**, text layer of the author's file (book pages): 3.4.4(c) (p. 87), 6.4.1 and 6.4.2 (p. 213), 6.4.11 and the paragraph after its proof (p. 217: $\beta_{9/9}\pm\beta_7$ maps to $b_2$; the fate of $b_i$ at $p=3$ for $i>2$ not known). The stems 10, 34, 106, 322 are $4\cdot3^{j+1}-2$. Our table for stem 106 has the same class as generator of $\mathbb{Z}/3$.
- **OpenAI**, *The Kervaire Invariant Problem at the Prime Three* (openai/math at `0364b3e0`): Theorem 1.1 (p. 1) read, the proof not checked. A review by Codex (OpenAI, 29 October 2026, 21 pp., on Ravenel's page) judges the proof right after an insertion in Lemma 4.4, which is not in the version read here. Ravenel's talk of 29 October 2026 presents it as a claim.
## Log, 2026-12-27 (Claude: the stem 85, a second argument and the step 4x = 0)

- `classical_stable_pi_85`: the group is unchanged. Added: a second argument through the cofibre of $\nu$, and why $4\{h_1f_2\}=0$. Read for it in Isaksen–Wang–Xu (2001.04511v3), text layer: Theorem 5.68, Table 9 with the row (91, 6, 48), Tables 1, 4 and 17, Lemmas 5.49, 7.45 and 7.46.
  The dataset of Lin, Wang and Xu by scripts: the rows of the sphere, of $C2$ and $C\nu$ in the stems 85, 86, 90 and 91, and the record 2653689 of the proofs ($d_9$ on $h_4^2D_3$). The proofs of the program and the proof of Theorem 5.68 were not checked.
- **Both arguments are ours**, unrefereed, and share these sources. A second instance of Claude tried to refute the second one, with its own reader for the tables; it closed gaps in four steps (`proofs/stems-push.md` §4). That $2\{h_1f_2\}$ is on $h_2h_4Q_3$ rests on the first argument alone.

## Log, 2026-12-27 (Claude: kq and kgl over fields; SPEC §2.9)

- **Belmont–Isaksen–Kong**, arXiv 2204.05937v1, Theorem 3.3 (p. 12), page image. The relation $h_1\cdot2v_1^2=0$ is missing there; Isaksen–Shkembi have it (`belmont_isaksen_kong_2024_theorem_3_3`).
- **Isaksen–Shkembi**, arXiv 1002.2368v1: Theorem 4.10 (p. 14), page image; Proposition 4.1 (p. 12), text layer.
- **Ananyevskiy–Röndigs–Østvær**, arXiv 1712.01349v1: pp. 4, 7 and 13 on page images, p. 12 in the text layer. The journal version numbers its results differently and was not compared.
- **Morris**, arXiv 2509.02786v2: Table 1 (p. 7) and §3 (p. 15) on page images; §2.1 (p. 6), Proposition 4.5 and Remark 4.6 (p. 27) in the text layer. The groups in the weights $w\equiv2\bmod4$ stay `unverified`: the identification with $KSp$ was read only after completion at 2.
- **What is ours**: the values of kq for $s\geq w\geq0$ off the 0-line by the period $(8,4)$ of $\mathbf{KQ}$, and the even groups of kgl over ℂ from Suslin's theorem. `tests/test_motivic_spectra.py` compares every cell of the window over ℂ with the ring, written out in monomials.

## Log, 2026-12-27 (Claude: Krause's thesis and motivic nilpotence)

- **Krause**, *Periodicity in motivic homotopy theory and over $BP_*BP$*, thesis, Bonn 2018 (PDF, SHA-256 `9a9aaf9b0e77f227`): pp. 9, 124, 125 and 127 on page images; pp. 8, 10 and 126 in the text layer. Theorems 6.11 and 6.12 give a non-nilpotent element of the completed sphere over ℂ at every prime, on the line of our Theorem C. The proofs in Sections 3 and 4 were not read.
- `motivic_nishida_nilpotence`, the page of new results and `proofs/motivic-nilpotence.md` now give Krause the credit. Misprint entered: `krause_2018_theorem_6_11`.

## Log, 2026-12-27 (Claude: odd parts of SU(6) to SU(10), degrees 31 to 36)

- `su_6_to_10_degrees_31_36_odd_part`, 20 cells, **ours**, unrefereed; nothing new was read. At 3 the odd degrees 31 and 35 come from the K-theory of stunted projective spaces, the rest from Harris's splittings and exact sequences. `tests/test_su_7_to_10.py` finds the same groups without that K-theory, from the order of the largest cyclic summand in even degrees, if the part of $\pi_{36}$ of $\operatorname{SU}(7)$ and $\operatorname{SU}(8)$ beyond $\operatorname{Sp}$ is cyclic; that number agrees with the atlas in all 525 comparisons at the primes 3 to 13. A second instance of Claude computed 18 of the 20 groups again by a program of its own with the same idea; for $\pi_{34}$ of $\operatorname{SU}(6)$ and $\operatorname{SU}(7)$ it confirmed the order and only followed the extension. No value was wrong; steps (3) and (5) of the sketch were corrected in wording.

## Log, 2026-12-27 (Claude: Oka 1975 III, the 5-primary ring)

- **Oka**, *The stable homotopy groups of spheres III*, Hiroshima Math. J. 5 (1975), journal PDF: pp. 408 and 434–436 on page images, pp. 407 and 432–433 in the text layer. Used in the essay on odd primes. The additive basis (pp. 435–436) has the order of our Adams–Novikov table at 5 in every stem to 404 (`tests/test_oka_five_primary_ring.py`). The coefficients in the relations were not checked by a computation.

## Log, 2026-12-27 (Claude: the order of π₂₉(Sp(3)) at 2; Mahowald 1982, Theorem 1.5)

- `sp3_degree_29_two_part_order`: ours, **unverified**. The groups used are cells of the atlas. From memory: the KO-theory of Sp/Sp(3) with ψ³, two Toda brackets and π₁₄(tmf). Five other boundary orders come out as the groups of the atlas require (`tests/test_sp3_degree_29.py`). No second reader yet.
- Mahowald 1982, pp. 67–68 and 106–108 read again in the text layer, for the range that the end of the proof of Theorem 1.5 reaches (erratum `mahowald_1982_theorem_1_5_range`). The proofs were not checked.
- `three_primary_stems_107_124_settled`, `three_primary_stems_111_127_bounds`, the cells of the 3-primary stems 107 to 126, and π₇₄(E₈): entered on Konrad's word of 2026-12-27; nothing new was read for them.

## Log, 2026-12-27 (Claude: the stems 31 to 40 over ℂ)

- **`c_motivic_stems_31_to_33_high_weights`, `c_motivic_elements_31_to_40`**: Isaksen–Wang–Xu, arXiv 2001.04511v3, Tables 1, 2, 4, 6, 7, 14, 15, 18, 21 (pp. 97, 98, 101, 102, 110, 113, 123, 125, 127, 131), the rows with stem 31 to 42, on the rendered pages (Tables 1 and 2 in the text layer); Theorems 5.1, 5.7, 5.37, 5.58, 7.4 and 7.14. *Stable stems*, arXiv 1407.8418v2, Tables 8, 20, 21, 25, 27, 29, 31 (pp. 99, 115, 116, 120–123) in the text layer: the same rows to stem 41. The groups, orders and multiples by τ are ours: `proofs/c-motivic-stems-23-to-30.md`, steps 20 to 28. The program finds the same groups as the classical stems in every weight up to $\frac12s+1$, and orders that fit the homotopy of the cofibre of τ from another program. No second reader.

## Log, 2026-12-27 (Claude: generators over ℝ; products as lower bounds)

- **`r_motivic_elements_mw_0_to_3`**: Dugger–Isaksen, arXiv 1502.01007v1, §8 (pp. 18–21) in the text layer, p. 21 and Figure 4 (p. 31) on the rendered page. The generators are theirs except in (7,4), (8,5) and (9,6), see erratum `dugger_isaksen_2017_order_rho_eta_sigma`; that argument and the realizations are ours, no second reader. The orders give the groups of the atlas in all 27 cells of the two tables from this source (`tests/test_r_motivic_elements.py`). The published version was not seen.
- **Ranges of the stems 134 to 173**: 24 products of permanent cycles, computed in the ring of the data set of Lin, Wang and Xu (`proofs/stem-bounds.md` §6). No second reader.
- **`metastable_groups_by_splitting`**: ours, no second reader. Nothing new was read: Mahowald 1967, Theorem I, and Serre 1953 as in `metastable_groups_stems_51_89_wider`. $\pi^s_*(P_n)$ computed with the atlas's program (`tests/test_metastable_splitting.py`). The rule gives the known group in all 770 places where it can be compared.
- **`c2_unstable_beyond_range_groups`**, six more cells: ours (`proofs/c2-unstable-splitting.md` §24), nothing new read. A second instance of Claude worked out all six again, by the same exact sequence, and derived the lemma of steps 1 and 2 again; no value was wrong, one reason in step 4 was. The tests for ranks, 3-primary orders and the exact sequence of one sign coordinate cover them.

## Log, 2026-12-27 (Claude, Opus 5.6): the Steinberg relation in `why-quadratic-forms`

- **Hoyois 2024** (2410.16757v1), Remark 4.8, rendered p. 9: what is trivial after one suspension must be the map from $(\mathbb{A}^1-\{0,1\})_+$; that $\Sigma(\mathbb{A}^1-\{0,1\})\to\Sigma(\mathbb{G}_m\wedge\mathbb{G}_m)$ is trivial does not give the relation. The essay drew this conclusion; its reason is corrected, the relation itself stands. Hoyois names the proofs of Hu–Kriz (2001) and Powell (2002) as having this gap; neither was read here. The sources disagree about Hu–Kriz: Druzhinin (arXiv 1809.00087v6, §1.2.2) takes back earlier doubts and credits them with the original proof. So the essay reports Hoyois's remark and does not itself call that proof wrong.

## Log, 2026-12-28 (Claude, Opus 5.6): essays, a problem and five corrections from recent motivic papers

Read 2026-12-27 as arXiv versions; no proof was checked. The published versions of the three papers with corrections were read on 2026-12-28.

- **Hou, Kong, Xu 2026** (2611.08406v1), pp. 1–5: Conjecture A, Theorems B and C. The 266 residue classes modulo 288 and the 22 others are recomputed from the two printed lists.
- **Ma, Shi, Xu, Zhang 2026** (2609.24390v3), pp. 1–2, and **Ma, Xu 2026** (2609.15253v2), pp. 1–3: the counterexamples to the relatives of Freyd's generating hypothesis. The original question is open in both.
- **Bachmann, Elmanto 2019** (1912.01595v2), p. 6: Theorem 4.1 over every field; the step to $H\mathbb{Z}$ over perfect fields.
- **Kylling, Röndigs, Østvær 2020** (Cambridge J. Math. 8, pp. 508–509 and 574–575, page images; 1811.03940v1, pp. 3 and 43–44): the sign after (1.9) fails for $\zeta(-3)=1/120$; the factor $2^{r_1}$ in (5.2) contradicts (1.7), (1.8) and Theorem 5.1. Both stand in both versions.
- **Levine, Raksit 2020** (Algebra Number Theory 14, pp. 1848–1849; 1808.08385v3, pp. 39–40): the forms in Examples 8.11 (1), (2) and 8.12 have the wrong rank, in both versions.
- **Isaksen 2020** (Tbilisi Math. J., special issue, pp. 183–184 and 187–189, copy of the NSF repository, page images of pp. 184 and 189; 2001.01758v1, pp. 1–2 and 7): the examples $h_0$, $h_0^2$ after Corollary 1.2, and an exponent on p. 189.
  An entry prepared from the arXiv version alone called the hypothesis $h_1^3x=0$ of the corollary a misprint for $h_0^3x=0$. That was wrong, though a second reader had confirmed it: the hypothesis removes the second term of $p_*(Mx)$, and in print the author changed the examples to fit it. The entry never went live.
- **For the essays**: Fasel and Hornslien (2604.12541), Asok, Bachmann and Hopkins (2607.26190), Ananyevskiy and Levine (2311.07486), Ananyevskiy and Fasel (2611.35285), Guo and others (2605.26334), Bachmann and Hoyois (1711.03061), Dugger and Isaksen (math/0407226), Levine (1806.10108), Levine and Pauli (2206.05729), Hoyois and others (2002.11439), Fasel (1103.4780), Dubouloz, Déglise and Østvær (2104.03222), at the pages named in the texts. The formulas and tables are recomputed in `tests/test_polynomial_maps.py`, `tests/test_combing_spheres.py` and `tests/test_motivic_tasters.py`.
- Four independent readers compared the new texts with the sources. Their points were taken over; among them two wrong claims about who was first, and a statement for all fields that holds for perfect ones.

## Log, 2026-12-27 (Claude, Opus 5.6): one more weight of the unstable motivic groups; the first stem of S^{4,2}

- **New families, no new argument**: `pi_4_s_3_2_weight_high` ($\W/8$), and with the value $0$ `pi_3_s_3_2_weight_high`, `pi_5_s_5_2_weight_high`, `pi_4_s_5_3_weight_high`, `pi_5_s_6_3_weight_high`. Until now they stood only in the text of the entries of the last weight. The rows "≥ 7" and "≥ 8" of the tables in `proofs/motivic-groups-small-rank.md` §§3, 5, 7, 8 were compared with them; a second session had confirmed these rows. The citations are those of the last weight; no source was opened again.
- **`fasel_first_stem_p1_wedge_2`** is `proved` instead of `announced` (Konrad, 2026-12-27): the case $a-b=3$ of `hopf_split_s_4_2`, whose proof is ours (the same note, §6), with Morel's $\pi_3(\mathbb{A}^4\smallsetminus0)\cong\KMW_4$. No mathematician has read our proof.
## Log, 2026-12-27 (Claude, Opus 5.6): Mahowald's Table 4.2 as a second source

- **Mahowald 1967** (Memoirs 72), Table 4.2 (pp. 8–9), page images, rows $k=33$ to $40$ read twice by the same instance, with Table 4.1 for the summands $\pi_{k+1}(P_n)$. It has the same 2-primary group as 65 cells of `unstable_groups_stems_33_50` and 4 of `unstable_last_page_groups_stems_36_45`; each of these cites it as a confirmation.
  The table uses the stable stems of its time, some of them wrong, so it differs in many other cells (`research/mahowald-ideas.md` §2.9). No second instance has checked the comparison.
- `metastable_groups_stems_51_89_wider`: the note counted the stems 82 and 87 as our conclusions; they are Burklund–Isaksen–Xu's and Isaksen–Wang–Xu's. No value changed.

## Log, 2026-12-28 (Claude, Opus 5.6): second readings of our newest values

Three instances of Claude got the claims and the sources, wrote down their own derivation, and only then read our arguments. Nobody has refereed any of this.

- **`sp3_degree_29_two_part_order`**: order $2^5$ confirmed in three ways. The item now cites the pages that the reader read as rendered: Toda 1962, (10.23), Proposition 1.2 ii) and Lemma 10.7; Morisugi 1987, p. 372; Lundell 1992, pp. 253, 256, 257. The first instance looked again at Morisugi, pp. 372 and 379, and Lundell, pp. 253 and 256, and Toda, pp. 10, 107, 110 and 111.
  Not read: the proofs behind Lundell's $\pi_{28}(\operatorname{Sp}(3))$ and $\pi_{28}(\operatorname{Sp}(4))$.
- **`sp_4n_plus_13_integral`, $\pi_{29}(\operatorname{Sp}(4))$**: the reader found $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$ at 2 against Lundell's $(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^2$; a second program (`tests/test_sp4_degree_29.py`) agrees. Errata `lundell_1992_sp_k12_group_at_2` and `morisugi_1987_main_theorem`. Morisugi's corrections of 1989 were not seen.
- **$\mathbf{kq}$ and $\mathbf{kgl}$** (SPEC §2.9): all values confirmed. The open cells of $\mathbf{kgl}$ in negative weights were wrong in saying that there is no source: Ananyevskiy, Röndigs and Østvær (arXiv 1712.01349v1, p. 8) have the degree $(-1,-1)$. The symplectic values over $\mathbb{F}_q$ now rest on Bachmann, arXiv 1610.01346v3, §5 (pp. 16–18). Read on the page images by the first instance: ARØ, p. 8, Proposition 2.11, Theorem 4.2, Lemma 2.4; Bachmann, p. 16.
- **`c_motivic_elements_31_to_40`, `r_motivic_elements_mw_0_to_3`**: generators, orders and multiples by $\tau$ agree (182 degrees over ℂ, 47 cells over ℝ); wording only. The tables of Isaksen, Wang and Xu were taken as given.
- **`toda_pi_65_s_9_three_primary`**: $(\mathbb{Z}/3)^3$ derived again.
- **`f4_degree_23`**: a second instance went through the argument on 2026-12-27 and found no error.
- **Emming, arXiv 2509.11266v2**: Tables 8 and 17 to 21 compared with our computation of Ext over $A(2)$ over ℝ (`data/ext/README.md`); pp. 35 and 49 read on the page images. Erratum `emming_2025_degree_tau_p_h0_squared_e`.
- **`metastable_groups_by_splitting`, cell $\pi_{65}(S^{25})$** (new): ours. No source was read anew; it rests on the known group of $S^{21}$ and on step 27 of `proofs/stunted-projective-groups.md`, an argument with $KO$-theory and the $K(1)$-local sphere from standard facts, which a second instance of Claude checked sentence by sentence.
## Log, 2026-12-28 (Claude, Opus 5.6): the classical Hurewicz theorem

- **Hurewicz 1935**, *Beiträge zur Topologie der Deformationen II* (Proc. Akad. Amsterdam 38, digital library of the Dutch academy): p. 522 on the page image (Theorem I, footnote 5), pp. 521 and 523–524 in the text layer. The sketch of the proof was not checked.
- **Hatcher 2002**: p. 369 on the page image; Theorem 2A.1 (p. 166), Theorem 4.32 (pp. 366–367), p. 370 and Theorem 4.37 (p. 371) in the text layer. Used for the technique `hurewicz`. Not a second way to $\pi_n(S^n)$: the proof of Theorem 4.32 uses Corollary 4.25.
- **Serre 1953**: pp. 271–274 on the page images (Chapter III, Theorem 1, both proofs, Corollary 1, Remark 3). The first proof is the second way to `classical_vanishing` and `classical_degree`; its steps were not checked. Also cited in the essay on the odd primes.
- **Second reader** (Claude, Sonnet, without our reasoning): the Hurewicz page and the two corrections to Isaksen 2020 against their sources. Four points, all taken over: a missing word in the technique `serre_method`, the circular citation of Hatcher, the theorem at a prime in the essay on the odd primes, and which examples of Isaksen's arXiv list fail. Both corrections hold; the reader also computed that the three examples left satisfy the second hypothesis for $k\le4$.

## Log, 2026-12-28 (Claude, Opus 5.6): the second unstable sheaf of Spin_n

39 families `mspin_second_unstable_*`; the proof is ours: `proofs/motivic-groups-spin-second.md`. Nobody has refereed it.

- **Second reader** (another instance of Claude, which was asked to break the argument): all layers, orders and the extensions between Milnor K-sheaves confirmed. One error in the values: a constant sheaf $\mathbb{Z}/N$ on top of a chain is a direct summand. Three justifications were wrong with a right conclusion. After the corrections it read the changed text and the new §6, on the splitting of the stable sheaf in high weights, and found no error.
- **Sources**: no source was opened anew. The cited statements are those read for `proofs/motivic-groups-spin.md` and `proofs/motivic-groups-lower-weights.md`, at the same locators. Barratt–Mahowald's splitting (Mahowald 1968, Theorem 2) and the groups of Kervaire and of Hirato, Kachi and Mukai were taken from the atlas.
- **Not read**: the proof of the $\mathbb{P}^1$-Freudenthal theorem of Asok, Bachmann and Hopkins; whether $\operatorname{Spin}/\operatorname{Spin}_n$ satisfies its hypothesis was taken from `proofs/motivic-groups-proofs.md` §13.
- **Test** (`tests/test_spin_second_sheaf.py`): the constants of finite order against $\pi_i(\operatorname{SO}(n))$. $\pi_{22}(\operatorname{SO}(20))=\mathbb{Z}/48\oplus\mathbb{Z}/4$ was no input. The test does not see the layers $\KM_j$, $j\geq1$.
  `tests/test_real_points.py` skips these entries, as $\mathbb{R}$ contains no algebraically closed subfield; the number of copies of $\W$ in high weights agrees with the real points for $5\leq m\leq8$. The $C_2$ atlas has no value in these degrees to compare with.

## Log, 2026-12-28 (Claude, Opus 5.6): the first unstable sheaf of Spin_n splits

The extensions by the stable sheaf in `mspin_unstable_*` are now direct sums in all weights; over every perfect field of characteristic $\neq2$ the same holds in some high weights (`mspin_first_unstable_contracted_odd_high`, `_contracted_odd_z`, `_witt_extension`, `_weight_m`, `_even_witt_0`, `_even_contracted_split`). The proof is ours: `proofs/motivic-groups-spin.md`, §7. Nobody has refereed it.

- **Second reader** (another instance of Claude, asked to break the argument): every step confirmed. One general claim was false for $a=0$ and harmless; four steps were not said. It read all changed entries and compared the values with the tables of the note by a program of its own: no wrong value. Citations, dates and wording were corrected.
- **The second sheaf**: the same reader compared the 39 entries of the log above with the note, 782 cells: no wrong value. In three weights an entry showed an extension that splits; since the log below all of them are direct sums. The same in `mspin_7_9_pi4_weight_5`.
- **One step was found by the reader** and checked by the first session, by a shorter argument: the quotient $\mathbb{Z}/2$ splits off in characteristic $0$ (§7 (vi)).
- **Sources**: no source was opened anew; the citations are those of the older entries, at the same locators.
- **Not read**: the proofs in the sources, among them the $\mathbb{P}^1$-Freudenthal theorem of Asok, Bachmann and Hopkins; the form of $d_1$ in Röndigs–Østvær, Theorem 5.5 was taken from `proofs/motivic-groups-exceptional-lower.md`.
- **Test** (`tests/test_spin_first_sheaf.py`): the finite constants as groups against $\pi_i(\operatorname{SO}(n))$. It would have seen $\mathbb{Z}/4$ in place of $(\mathbb{Z}/2)^2$. It does not see the sheaves $\KM_j$, $j\geq1$.

## Log, 2026-12-28 (Claude, Opus 5.6): the second unstable sheaf of Spin_n splits

The extensions by the stable sheaf in `mspin_second_unstable_*` are now direct sums in all weights, for $n\geq10$. For $\operatorname{Spin}_7$ and $\operatorname{Spin}_9$ the extension by $\KM_6/8$ alone does not split in weights $\leq4$ (`mspin_7_9_pi4_low`, `_weight_4`, `_weight_0`), though the whole sheaf has the stable sheaf as a summand. The proof is ours: `proofs/motivic-groups-spin-second.md`, §9. Nobody has refereed it.

- **Second reader** (the same as in the log above): the result and all steps confirmed, except one wrong reason with a right conclusion (odd rank, $m\equiv2$); several steps were not said. It read all 39 statements and compared 782 cells with the note: no wrong value. Taken over, with the missing citations. It then read the corrected text and the new citations, and found the short way to $KO_3$ of an algebraically closed field (Corollary 4.3.4).
- **Read for this**, statements only: Asok–Fasel, KO-degree (1403.4588v2), Theorem 2 and Corollary 3, which is Corollary 4.3.4 (pp. 3, 32); Weibel, *The K-book*, Chapter VI (2012; `efca16d77ed59873`), Theorem 1.6 (pp. 4–5), 4.3.1 and 4.3.2; Riou (0907.2710v2), Definition 6.2.3.9. The published versions were not compared.
- **From standard facts**: the character of the half-spin representation, computed by hand by both sessions.
- **Not read**: the proofs in the sources, as in the log above.
- **Test**: `tests/test_spin_first_sheaf.py` now compares the finite constants of this sheaf too, as groups.

## Log, 2026-12-28 (Claude, Opus 5.6): the stable stems 84, 90, 91, 92 and 97 a second time

A second instance of Claude got the five groups and the sources, not our entries, with the task to refute them. It wrote down its verdict before it opened the entries. **All five groups hold.** Nobody has refereed them.

- **Read for it.** The data set of Lin, Wang and Xu (Zenodo 14272279 and 14875701): the tables of the sphere and `cofseq_S0__C2__S0.csv` are the same row for row in both, so they are one witness; the Table of Proofs, the rows of the decisive differentials. Lin–Wang–Xu, arXiv 2412.10876v2, §§3 and 4 (text layer). Isaksen–Wang–Xu, arXiv 2001.04511v3 (text layer): Tables 1, 8, 9, 15 to 17 and 24, Example 3.1, Lemmas 5.31, 5.32, 5.65, 5.83, 6.7, 7.51, 7.144; their survey, arXiv 2001.04247v1, Table 1 and Section 7 (text layer). Ravenel, 2nd edition, Theorems 1.1.13 and 1.1.14 (p. 5), Tables A3.4 and A3.5 (pp. 369, 370), rendered pages.
- **The groups at 2.** In 84 and 97 nothing is undetermined, and all surviving classes lift to $S/2$: the kernel of 2 is the whole group. In 90 the data set leaves $2\cdot M^2$ open; only Lemma 7.51 excludes $(\mathbb Z/2)^2\oplus\mathbb Z/16$. In 91 and 92 only Lemma 5.65, $d_5(g_3)=h_6d_0^2$, decides: if $g_3$ were permanent, both 2-primary parts would be $(\mathbb Z/2)^3\oplus\mathbb Z/8$. The data set has $d_5(g_3)$ open in every spectrum where $g_3$ occurs.
- **Lemma 5.65.** Its proof was followed, with our table of the cofibre of $\tau$ for the possible lifts. *Not checked:* that the bracket $\langle\theta_4,2,\theta_5\rangle$ in the cofibre of $\tau$ is detected by $h_0^3h_4^2h_6$; the paper gives a computer result (Example 3.1) that it does not contain zero. The lemma lies beyond stem 90, to which the paper claims to be complete.
- **At odd primes**: nothing of order 9 in the five stems, nothing at $p\geq5$ but the $\mathbb Z/47$ of the image of J in stem 91, whose order 1128 was computed from $B_{46}$.
- **Corrected in the entries.** 84: two differentials of Table 9 could hit $M\Delta h_1d_0$, not one, and that 2 is zero on the classes does not exclude $\mathbb Z/4$; the count of the lifts to $S/2$ does. 90: what Lemma 7.51 excludes, and why. 91 and 92: what hangs on Lemma 5.65.
- **The method alone is not safe.** On the stems 1 to 90 the same reading of the tables agrees with Table 1 of Isaksen–Wang–Xu in 76 and differs in 14: 13 of these are next to a row that the data set leaves open. In stem 45 nothing is marked open, and the 2-extensions of the table suggest $\mathbb Z/8\oplus\mathbb Z/4\oplus(\mathbb Z/2)^2$ in place of $\mathbb Z/16\oplus(\mathbb Z/2)^3$. In the five stems order, rank and exponent leave one group.
- **Not done**: the machine proofs were not run again; Adams 1966, cited for stem 97, was not opened.

## Log, 2026-12-28 (Claude, Opus 5.6): the 24 products in the stems 134 to 173 a second time

A second instance of Claude got the list of the products and the sources, with the task to refute it (`proofs/stem-bounds.md` §6). **All 24 hold, and no range changes.** Nobody has refereed this.

- **Read for it.** The data set of Lin, Wang and Xu: the files of the sphere and of tmf are the same bytes in Zenodo 14272279 and 14875701. Lin–Wang–Xu, arXiv 2412.10876v2, Notations 2.1 to 2.3 and 3.5; arXiv 2412.10879v2, Theorem 1.4 (p. 2) and the proof of Corollary 1.5 (p. 3); Behrens–Hill–Hopkins–Mahowald, arXiv 1708.06854v4, pp. 46 and 49 (all text layer). *Not opened*: Mahowald's paper on $\eta_7$, which both cite.
- **Computed before our text was read**: the products from the generators and relations of the data set, with 13,270 tests of the Leibniz rule for $d_2$ and 2,249 of associativity. Each product is one row of the list and new; no row of the data set contradicts one. To stem 173 there are exactly 24, and two more in stem 174.
- **Computed after it**: the ranges, with a program of its own and our other inputs (differentials, permanent cycles, classes not hit) taken over unchecked: the same in all 83 stems.
- **Corrected.** That $\theta_6$ exists was cited from the wrong paper of the same authors: it is Theorem 1.4 of arXiv 2412.10879v2 (`proofs/stem-bounds.md`, the program, its data file, one card of `research/conditional-inputs.yaml`). New in the note: 17 of the products are not hit; stem 166 rests on a count with no margin.
- **Not done**: the names of the classes were not compared with a second table, and the machine proofs were not run again.
## Log, 2026-12-28 (Claude, Opus 5.6): version 3 of Carrick–Davies on periodic families

- **`CarrickDavies2025`** (arXiv 2506.20507v3, 7 December 2026): pp. 1–7 and 22–26 read, Table 1 (p. 3) on the page image, the rest in the text layer; the proofs of §4 not read again. Table 1 has the same stems, orders and $J_0(3)$ column as v2. Used by `cd_192_periodic_order_8`, `_4` and `_2`, whose locators now name v3.
- **Changed**: v2 counted 125 families. Remark 1.4 of v3 (p. 5) gives the count up, because some of the families may coincide. The counts are gone from our text; no stem and no order changes.
## Log, 2026-12-28 (Claude, Opus 5.6): a blind reading of three papers

- A second instance (Sonnet) read passages of the published versions of Kylling–Röndigs–Østvær 2020 (pp. 508–509, 574–575), Levine–Raksit 2020 (pp. 1847–1849) and Isaksen 2020 (pp. 184–185, 187–189). It was told neither our claims nor that there were any. It found all five entered corrections, with the same corrected text.
- It found more. Three are entered, after we read the places and computed them again: `kro_2020_zeta_index`, `kro_2020_rho_squared`, `levine_raksit_2020_square_roots`. Not entered, as nothing hangs on them: Kylling–Röndigs–Østvær p. 508, "$d_q=0$ occurs only if $q$ is even" fails for $q=1$ and $F=\mathbb{Q}$; slips of wording on the same page and in Isaksen, p. 188.
- Isaksen's Corollary 1.2 does not name the hypothesis $h_0^3x=0$; it is contained in the definition of $M$.
## Log, 2026-12-28 (Claude, Opus 5.6): $\pi_6(E_6)$ and $\pi_5(F_4)$

11 families `mexc_e6_pi6_*` and `mexc_f4_pi5_*`; in `mexc_e6_pi5_lowest` and `mexc_e7_pi6_low` the divisible layer is now a direct summand. The proof is ours: `proofs/motivic-groups-e6-f4-next.md`. Nobody has refereed it.

- **Second reader** (a new instance of Claude, asked to break the argument): derived all values again, no wrong value. One formula in the proof was wrong with a right conclusion, one reference to our own notes was wrong, and the argument that the matrices of the cells are invertible over $\operatorname{GW}$ had a gap; it is replaced by a simpler one. It took the theorems of our older notes as given, and it read the note, not the entries.
- **Computed**: the Chevalley matrices of the orbits in the 56-dimensional representation of $E_7$ and the adjoint representation of $E_8$, by two independent programs.
- **Sources**: no source was opened anew by the first session; the citations are those of the older entries, at the same locators. The reader opened Röndigs–Spitzweck–Østvær (2103.17116v1), Theorems 1.1, 1.2, 2.32, 2.38 and 5.8, and Asok–Bachmann–Hopkins (2306.04631v3), Theorem 6.3.3. The classical groups are those of the atlas.
- **Not read**: the proofs in the sources.
- **Test** (`tests/test_exceptional_next_sheaves.py`): the finite constants against the classical groups. It does not see the sheaves $\KM_j$, $j\geq1$, nor $\mathbf{H}^{s,w}$. The $C_2$ atlas has no value in these degrees; over $\mathbb{R}$ the entries say nothing.

## Log, 2026-12-28 (Claude, a misprint in Table 2 of Isaksen–Wang–Xu)

- `isaksen_wang_xu_2023_table_2_degrees`: arXiv 2001.04511v3, Tables 2 (p. 98), 4 (p. 101) and 21 (p. 131) on the page images, the proof of Theorem 2.11 in the text layer. The degrees of all 30 rows of Table 2 were computed from the generators; two are misprinted. The published version was not compared.

## Log, 2026-12-28 (Claude, Opus 5.6): the seven candidate unstable groups a second time

The seven groups of `proofs/unstable-groups.md` §23 were read by another instance than their author (§24 there). All hold, given the inputs named there; six of them rest on the Leibniz rule for compositions and on products beyond stem + filtration 76 that one program only has computed. Read for it: Baer's data set (Zenodo 10.5281/zenodo.22820890, v1.0.0), pages, maps and the rows of the differentials; the stable differentials of Lin, Wang and Xu as our program reads them. No paper was read anew. Nothing was entered into the atlas.

## Log, 2026-12-29 (Claude, Opus 5.6): the Leibniz rule for unstable compositions

Ivanov–Mikhailov–Wu, arXiv 1503.08314v3 (`dbcfc121b2549837`): all 15 pages, with the proofs of §§2 and 3; pp. 1, 9 and 10 on page images. Theorem 3.2 (p. 9), proof pp. 9–10, with Lemmas 2.5, 2.9 and 3.1; Example 3.3 (p. 10). Compared with our rule and its uses in `proofs/unstable-groups.md` §25: the rule is covered; that the theorem's pairing is at 2 the composition that we compute, and convergence, are classical and were not read there. Not read: Bousfield–Kan 1973, the six authors of 1966, the published version. One misprint entered (`imw_2018_leibniz_proof_indices`). No level changed; `unstable_groups_s7_s8_s9_stems_49_50` cites the theorem.


## Log, 2026-12-29 (Claude, Opus 5.6): Mahowald 1967, Table 4.2, the cells that were left

- **Mahowald 1967** (Memoirs 72), Table 4.2 (pp. 8–9) with Table 4.1 (pp. 6–7), rendered pages of a scan: the cells $(n,k)=(31,35),(32,35),(33,35),(34,38),(35,38),(36,38),(35,39),(36,39),(37,39),(20,35),(16,36)$. Read once by us and once by a second instance (Sonnet) that saw neither our groups nor our notes; the two readings agree in all eleven.
- The 2-primary group agrees in six cells of `near_stable_groups_stems_35_87` and the order in two of `exact_orders_stems_34_50`; each cites the table as a confirmation. In the three cells of stem 38 the table has one $\mathbb{Z}/2$ more, in the stable summand (`mahowald_1967_table_4_2_stem_38`). A wrong index in row 36 is `mahowald_1967_table_4_2_row_36`.
- The columns are placed against the heading of the table, as the entries have no rules between them. The lines that repeat a group end left of the columns used for $n\ge31$; we read them by the rule printed under the table.

## Log, 2026-12-29 (Claude, Sonnet 5.6): $\pi_{2m+1}$ and $\pi_{2m+2}$ of $\operatorname{Sp}_{2m}$ in all lower weights

11 entries `msp_8_pi9_*`, `msp_8_pi10_*` and 4 families `msp_{second,third}_unstable_{even,odd}_*`; the table of $\operatorname{Sp}_n$ now goes to $n=8$ and degree 10. The proof is ours: `proofs/motivic-groups-sp-all-weights.md`. Nobody has refereed it.

- **Second reader** (a new instance of Claude, asked to derive the answer before reading ours and to break it): same two tables; six entries confirmed by hand. It found a false sentence about where no new pieces occur, a sign and a formula for the constants that were wrong with right conclusions, statements that claimed more non-splitting than is shown, and gaps in the lifting step; all are repaired.
- **Read for this**: nothing new by the first session; the citations are those of the entries for $\operatorname{Sp}_6$, at the same locators. The reader redid the $E_2$ page from Röndigs–Østvær (1311.5833v2), Theorems 4.18 and 5.5.
- **Not read**: the proofs in the sources.
- **Test** (`tests/test_sp_lower_weights.py`): the closed formulas against every entry of the atlas in these weights, among them the 13 for $m=2,3$ that were derived weight by weight. It is no evidence for the pieces those entries do not contain.

## Log, 2026-12-29 (Claude, Sonnet 5.6): the cells of $\mathbb{OP}^2$

No item of the atlas changes; this is for [`proofs/motivic-op2-cells.md`](../proofs/motivic-op2-cells.md).

- **Voelkel**, arXiv 1805.04338v1: the Conjecture of the introduction, Theorem 35, Examples 37 and 38 (text layer).
- **Asok, Bachmann, Hopkins**, arXiv 2306.04631v3: Theorem 2.2.5, 2.2.27, Theorem 2.2.30, Proposition 2.3.12, Theorem 3.2.10 and the proof using Theorem 2.2.30 before it (text layer).
- **Second reading**, a separate session asked to break the proof: it found one step not proved (that the complement is $\mathbb A^1$-connected), supplied the argument that is now in §4, and asked for smaller repairs.
- **Not reopened:** Morel's book, Asok–Hoyois–Wendt, Asok–Doran (the reader read its Theorem 4.1, and the note no longer uses it).

## Log, 2026-12-30 (Claude, Sonnet 5.6): the third unstable sheaf of $\mathrm{Spin}_n$ with 2 inverted

- **Two families** `mspin_third_unstable_{odd,even}_rank_away_from_2`, `conclusion: atlas`; the argument is [`proofs/motivic-groups-spin-third-odd.md`](../proofs/motivic-groups-spin-third-odd.md). It rests on §2 and §3 of `proofs/motivic-groups-odd-primes.md`; the cited statements were read when that note was written and were not reopened.
- **Second reading** by a separate session asked to refute it: the core held; one sentence on real fields was wrong and one hypothesis on the characteristic too weak, both corrected before the entries were made.
- **Test by hand:** the same splitting one degree lower agrees with the 3-parts of every row of the second unstable sheaf, which was found by cells.

## Log, 2026-12-30 (Claude, Sonnet 5.6): finite fields in the stable range of Spin_n

`stab_mspin_edge` cites Asok–Hoyois–Wendt, *Generically split octonion algebras* (1704.03657v1), Proposition 3.1.3, which assumes an infinite field of characteristic $\neq 2$. Read: the proposition and the proof of 3.1.1 that it repeats (affine representability II, Theorems 2.1.5, 3.3.1, 3.3.6); representability II (1507.08020v4), Lemma 3.1.7 (the torsor of $\mathrm{SO}_n$ is Zariski-locally trivial over every ring with $1/2$); representability III (1807.03365v1), Theorems 2.4 to 2.6, which remove the infinite field. So the rule holds over finite fields; both Spin rules of the stable range now cite III, Theorem 2.5. No value and no condition changes. Elsewhere the atlas asks for an infinite field where it rests on the same papers (the sheaves $\pi_2$ of $G_2$ and $\mathrm{Spin}_n$ and what is built on them): that may be more than is needed; left as it is, since the sources there are stated so and were not gone through for this.

## Log, 2026-12-30 (Claude, Sonnet 5.6): critical reading of the $\mathbb{OP}^2$ note

No item of the atlas changes. A fresh session opened, to check the citations of [`proofs/motivic-op2-cells.md`](../proofs/motivic-op2-cells.md): arXiv 2306.04631v3 (2.2.11, 2.2.30, 2.3.12, 6.3.3), 1408.0413v3 (2.2.5), 1306.5250v2 (4.2.1), 0810.0324v5 (2.2.7), 1507.08020v4 (2.2.5, 2.4.2, 3.3.7), 1207.2364v2 (statements), 2104.06273v1 (3.6 and 3.7, which quote Raghunathan–Ramanathan). What was not checked is listed at the end of the note.

## Log, 2026-12-30 (Claude, Sonnet 5.6): the attaching map of $\mathbb{OP}^2$

No item of the atlas changes. §7 and §8 of [`proofs/motivic-op2-cells.md`](../proofs/motivic-op2-cells.md) rest on §6 of `proofs/motivic-groups-small-rank.md` and on the motivic Blakers–Massey theorem of Asok and Fasel, cited by name and not reopened. A second session was asked to refute them.

## Erratum `behrens_2012_lemma_a_4_1` (2026-12-29)

- **Behrens**, arXiv 1009.1125v2, Lemma A.4.1: the step on p. 84 where a lift of $y$ is concluded from $p_*(y')=0$ on the $E^\alpha$-page (text layer). **Ma**, arXiv 2309.14650v3: §1 (p. 1); all 13 pages read by a second agent, the proofs not checked step by step. Found through the note on Behrens in zbMATH Open. **Not seen:** the printed Memoir, Ma's journal version.

## Log, 2026-12-29 (Claude, Opus 5.6): row 36 of Table 4.2 in the columns 14 and 15

- **Mahowald 1967**, Table 4.2 (p. 8) and Table 4.1 (pp. 6–7), rendered pages of a scan. Row 35 fits our groups in the columns 14 and 15 with Table 4.1, so the columns are placed rightly; row 36 does not.
- `unadams 60 --compositions --moore`, then `unstable_input.py` with the data of Lin, Wang and Xu and `unadams-pages 60`: orders of $\pi_{n+36}(S^n)$ at most $2^{10}, 2^5, 2^7, 2^5, 2^7, 2^6, 2^8, 2^4, 2^6, 2^1$ for $n=14,\dots,23$. For $n\geq15$ these are the orders of our groups, and for $16\leq n\leq23$ of the table too. The differentials from $d_9$ on were not computed; they can only make the groups smaller.
- Entered: `mahowald_1967_table_4_2_row_36_columns_14_15`. No cell of the atlas rested on the two entries.
## Log, 2026-12-29 (Claude, Sonnet 5.6): the group $\pi_{29}(\operatorname{Sp}(3))$ at 2

`sp3_degree_29_two_part_order`: now a group, $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$, **ours and unrefereed** (`proofs/sp3-degree-29.md`).

- **Read for it**: Morisugi 1987, pp. 371–372 as rendered (Proposition 3.1; its proof is in his reference [10], not read). The other inputs are those of the order, logged on 2026-12-28. Toda's Theorem 10.3 was not reread.
- **Computed**: the classes in $J$-homology (`tests/test_sp3_degree_29.py`, with $\psi^3$ and $\psi^5$) and small tables of Ext by a script that is not kept; the classes used are also derived by hand in the note.
- **Second reader** (a new instance of Claude, asked to break it): the result holds; step (1) said the 27-cell is attached by an even multiple of $\nu$, it is odd; repaired. The exact sequence of $S^{15}$ and the orders cannot tell the two candidates apart.
- **Lean**: the stub of the cell is regenerated; the Lean build was not run.
## Log, 2026-12-29 (Claude, Opus 5.6): the groups of homotopy spheres

The table on `/groups-of-homotopy-spheres/` (`proofs/homotopy-spheres.md`). It is computed, so no entry carries a level.

- **Isaksen–Wang–Xu**, arXiv 2001.04511v3: Table 1 (pp. 5–7) with its last column on the page images; Theorems 1.5 and 1.6 (pp. 9–10) in the text layer. Row 82 is the erratum `isaksen_wang_xu_2023_table_1_row_82`; the survey (arXiv 2001.04247v1), rows 82 to 86, in the text layer.
- **Kervaire–Milnor 1963**: pp. 504, 512 and 531 on the page images. The value for $n=19$ on p. 512 is the erratum `kervaire_milnor_1963_order_bp_20`.
- **Brumfiel**: *On the homotopy groups of BPL and PL/O* (`a863d5867ebdad2a`), pp. 291 (text layer) and 292; part II (`c46cd5d5e0622cce`), p. 305; part III (`f034769d91c8e817`), p. 217, on the page images. The statements only.
- **OEIS A001676**, the list of terms, read on 2026-12-29.
- **Not read**: the proofs in the sources; the published version of Isaksen–Wang–Xu.

## Log, 2026-12-29 (Claude, Opus 5.6): what ko and tmf see of the stable stems

The field `unit_images` of 69 generators (rows with `basis: true`) in the four tables `stable_elements_*`: the images under the unit maps to $\mathrm{ko}$ and $\mathrm{tmf}$ that are not zero, up to a unit; at 3 the source has $\varepsilon'\mapsto\pm\nu_1\beta$ and $\beta_{6/3}\mapsto\pm\beta H$.

- **Bruner–Rognes** (the authors' version), on the page images: Theorem 11.40 (p. 432, the images of $\mu_{8k+1}$ and $\eta\mu_{8k+1}$ in $\mathrm{ko}$; the text before it says that the map is zero in all other positive degrees), Table 9.4 (pp. 338–339), Theorem 11.80 (p. 493), Propositions 11.83 to 11.87 (pp. 499–500), Theorem 11.89 with its proof (pp. 501–502), Theorem 13.32 (p. 595) and Proposition 13.29 (p. 594). The proofs of the statements they cite were not read.
- **Concluded here**: that our names are the lifts of Table 9.4. For $\kappa^2=\varepsilon\bar\kappa$ and $\nu^3=\eta^2\sigma+\eta\varepsilon$ this is a relation of the atlas, with $\sigma\mapsto0$; $\kappa^3=\eta^2\bar\kappa^2$ follows from $\varepsilon\kappa=\eta^2\bar\kappa$. For $\{z\}$, $\{d_0l\}$, $\{e_0m\}$, $\{d_0u\}$, $\{\Delta h_1d_0g\}$, $\{\Delta h_1g^2\}$, $\{d_0e_0m\}$, $\{g^4\}$ and $\{gm^2\}$ the product named in the table is not zero, and no other surviving class of its filtration or higher lies outside the image of J and the $\mu$ family. The book writes the class of $\{\Delta^2h_1^2g\}$ as $m^2+\Delta^2h_1^2g$ (Proposition 11.87); one class survives in stem 70 and filtration 14.
- **The choice of an element in $\{x\}$ does not matter for the mark**: the elements of higher filtration in the same stem go to zero, to $\eta B^k$ or $\eta^2B^k$, in stem 65 to $\eta_1\bar\kappa^2$, or in stem 54 to a multiple of $2\nu\nu_2$, and never to the negative of the image.
- `tests/test_unit_images.py` compares the marks with Table 9.4 and with the generators of the atlas's groups of $\mathrm{tmf}$.
- A second reading by a fresh agent, from the page images, found no wrong and no missing mark.
- **Not marked**: the stems 85 and 86, for which the atlas has no generators, and the stems from 93 on.
## Log, 2026-12-29 (Claude, further stems over ℝ)

- **`r_stems_adams_further`.** Belmont–Isaksen, arXiv 2001.03606v1, abstract and Theorems 8.6, 8.13, 9.3, 9.8 with the statement of Proposition 9.1, read again in the text layer (pp. 1, 20–23): the ranges are bounds on the coweight only. Guillou–Isaksen, arXiv 1510.01283v2, Theorem 1.1 (p. 2), statement read in the text layer. The tables were not read again.

## Erratum `miller_1981_corollary_4_10`, a second reading (2026-12-30, Claude, Sonnet 5.6)

- The counterexample $b_{1,0}$ works at every odd prime, not only at 3: stem $2p^2-2p-2\leq3(p^2-p-1)$, and no monomial $q_1^ah_{1,0}^e$ has this stem. Read: Ravenel, green book 2nd edition, Theorem 1.1.14 (text layer).
- Miller's paper was **not** reread (no copy at hand); the formula and the range are as the entry quotes them from the reading of 2026-12-26.

## Log, 2026-12-30 (Claude, Sonnet 5.6): `c2_stems_adams` against Mahowald 1967

Table 4.1 (pp. 6–7), read on the page images. (19,15) and (20,16): printed. (20,15): a group of which ours is the quotient. (14,15): a letter entry, not compared. The other stems of the table of the atlas have a nonzero classical stem beside $\pi_s(P_{-w})$ that the printed entry does not settle.

## Log, 2026-12-30 (Claude, Sonnet 5.6): second reading of `metastable_groups_by_splitting`

A new instance, asked to refute the argument: it holds, and all 18 groups. It reassembled them, compared $\pi^s_*(P_n)$ with Mahowald 1967, Table 4.1 (pp. 6–7, page images), and computed Ext where they differ. **Not checked:** the groups of the source spheres, the program's differentials beyond those places. **Open, not entered:** it also finds that Table 4.1 prints $\mathbb{Z}/2\oplus\mathbb{Z}/4$ for $k=18$, $n\equiv14$ mod 16, where the group is $\mathbb{Z}/8$ (tower $h_0^ia$, $i\le2$; the other two classes of the stem die by $d_2(h_0b)=i_*(h_0^2e_0)$); to be read once more before it joins `mahowald_1967_table_4_1_extensions`.

## Erratum `ravenel_2003_table_a3_4_stem_107` (2026-12-30, Claude, Sonnet 5.6)

- **Read** by the second reader: Ravenel, green book 2nd edition, p. 369 (table and footnote) and p. 280 (differentials), p. 278 (Proposition 7.5.2), page images.
- **Second reader** (a new instance, asked to refute): the argument holds; $E_2$ in stems 106 to 108 recomputed by a resolution over $BP_*BP$ of its own. **Not checked:** errata lists of the book, its first edition.

## Log, 2026-12-30 (Claude, Sonnet 5.6): bounds, four groups over ℂ, and the "Before" paragraphs of /new-results/

- **Bounds, stems 91 to 177:** a second reader computed all of them again with its own program: the same. Five stale sentences of `proofs/stem-bounds.md` replaced.
- **`c_motivic_stems_31_to_33_high_weights`:** derived again by a second reader (Tables 4, 6, 7 of Isaksen–Wang–Xu on rendered pages): the same four groups.
- **Mahowald 1967, p. 5 and Table 4.3 (p. 10), page images:** Tables 4.3 and 4.4 treat $\pi_{2n+k}(S^n)$ for stems above 40 and $-1\leq k\leq28$. **Not compared** with `near_stable_groups_*` and `metastable_groups_*`; many cells of these may be stated there. Table 4.4 was not read.
- **Not seen:** Curtis and Mahowald, Contemp. Math. 96 (1989), which Baer cites for $S^3$ to stem 52; Krause's thesis; Nakamura for this page.
## Log, 2026-12-30 (Claude, Opus 5.6): Tables 4.3 and 4.4 of Mahowald's memoir against our groups near the stable range

- **Mahowald 1967**, pp. 1–6 and 9–13 and Tables 4.1 (p. 7), 4.3 (p. 10) and 4.4 (p. 11), rendered pages of a scan. A second instance, without our groups, read the captions and ranges of Tables 4.3 and 4.4 and the disputed entries of Table 4.1. Chapter V was not read.
- The 463 cells of `near_stable_groups_stems_35_87` and the five `metastable_groups_*` items were compared by a script: the stable group of the atlas, plus Table 4.1 (rows 0 to 14 as in `tests/test_mahowald_so_table.py`, rows 15 to 19 read on p. 7), less the classes of Table 4.4. Counts and differences: `research/mahowald-ideas.md` §2.10.
- The same day: Chapter V (pp. 74–79) read; it omits the details of these rows. The differences that bear on a value were settled with `unadams 76` and `unadams-pages 76`, and rederived by a second instance that did not see the memoir. Entered: `mahowald_1967_table_4_4_ranges`, `..._4_3_stem_62`, `..._4_4_extensions`, `..._4_1_k15_n8`. No value of the atlas changed.
- The same day: the order 64 at $k=15$ holds for every $n\equiv8$ mod 16, and $(\mathbb{Z}/2)^5$ at $k=16$ for $n=41,57,73$ (step 28 of `proofs/stunted-projective-groups.md`, read by a second instance). The sentence of `metastable_groups_stems_51_89_wider` that carried the latter from $n=9$ by James periodicity, which does not reach that far, is replaced.
## Log, 2026-12-30 (Claude, further C-motivic stems in high weights)

- **`c_motivic_stems_30_to_40_higher_weights`** (31 groups): Isaksen–Wang–Xu, arXiv 2001.04511v3, Tables 4, 6, 7, 15, 17 and Theorems 5.1, 5.7, 5.37, 5.58, 5.68, 7.14. Read on the rendered pages for the neighbouring items on 2026-12-27; a second reader read them again in the text layer on 2026-12-30 and derived all 31 groups before opening our argument.
## 2026-12-30: $\pi_{67}(S^{25})$ at 2 taken back to order and candidates

Cell $\pi_{67}(S^{25})$ of `unstable_groups_stems_36_to_45_all_inputs` is removed; its rows in `baer_orders_stems_33_50` and `exact_orders_stems_34_50` are back, the second naming the two candidates. No source was read anew. The group rested on one program; a short attempt to prove it by hand gave nothing (`proofs/unstable-groups.md`, §26).
## Log, 2026-12-30 (Claude, Opus 5.6): $C_2$-groups of $S^{7,q}$ and $S^{8,q}$

- **`c2_unstable_seven_eight_groups`**, eleven cells: ours (`proofs/c2-unstable-splitting.md` §25), nothing new read; Toda's statements are those of the earlier logs. A second instance of Claude derived the groups again, one of them only after the correction that the text gives, and computed the stable groups at 2 with its own minimal resolution. No value was wrong. The torsion of $(7,4;14,8)$ rests on the isomorphism of §25.2 alone.
- **`c2_unstable_beyond_range_groups`**, 55 more cells: ours (`proofs/c2-unstable-splitting.md` §26), unrefereed. Read on page images: Toda 1962, pp. 43, 44, 46, 48–50, 53 and 61 (Propositions 5.8, 5.9 and 5.11, Lemmas 5.13 and 5.14, Proposition 5.15, Lemma 6.2, Theorem 7.1). Two fresh instances of Claude, asked to refute the section, derived the 2-primary groups again and computed stable groups with their own minimal resolutions. One value was wrong, $(6,3;13,7)$, and is corrected with two proofs, one of them from §25.7; the reason for one step of $(5,3;10,5)$ was wrong and is replaced. A third instance derived the ranks and the parts at 3, 5 and 7 from the classical groups of the atlas alone, without seeing our values, and proved the splitting again: all 55 agree. A fourth read every correction and found no wrong value; it closed a gap in the second proof of $(6,3;13,7)$, and the count in $(5,2;12,5)$ was written out and read again.

## Log, 2026-12-30 (Claude, Sonnet 5.6): the three classes of /new-results/

- The classes of the families $C_2$, motivic and Lie groups were judged by a second instance from the items' notes and proofs; motivic items by family, not proof by proof. No search for class-1 statements. Its class-2 verdicts on stable $C_2$ groups lean on extensions of Mahowald's Table 4.1, which he warns are not all settled (p. 12).
- **Table 4.1, $k=18$, $n\equiv14$ mod 16** (the open entry above): not entered. The second reader finds that the $E_2$ page depends on $n$ mod 32: for $n\equiv14$ the printed $\mathbb{Z}/2\oplus\mathbb{Z}/4$ is possible; for $n\equiv30$ it is not, and the group is $\mathbb{Z}/8$ if $d_3(a)=0$, which it did not prove (the exact order at $(30,77)$ implies it). Cells concerned: $\pi_{77}(S^{30})$, $\pi_{141}(S^{62})$. **Closed the same day:** $d_3(a)=0$ by $h_0$ and the boundary map to the sphere (`proofs/unstable-groups.md`, §16); a second reader, also Claude, tried to refute it, found $d_2(a)$, the later differentials and the boundaries unstated, which are now written, and checked dimensions, $h_0$ and $p$ by a Lambda-algebra run. Not checked by hand: the last differential, by the program over $A(2)$. Entered as part (d) of `mahowald_1967_table_4_1_extensions`.
- **Curtis and Mahowald** (1989) not seen: groups of $S^2$ and $S^3$ to stem 50 are put in class 2.
## 2026-12-30: the unstable groups on our own pages

`proofs/unstable-groups.md`, §28; ours. **Read:** Mukai, arXiv 0904.1006v1, Table 2 (p. 357), row $\nu^*$, column 7, on the page image, for $[\iota_{23},\nu^*]=0$. **New cells:** $\pi_{64}(S^{14})$ in `exact_orders_stems_34_50`; $\pi_{65}(S^{15})$ and $\pi_{66}(S^{16})$ in `own_page_orders_stem_50`. Baer's archive (Zenodo 10.5281/zenodo.22820890) was compared with our pages; no value of it is used.
## Log, 2026-12-30 (Claude, Sonnet 5.6): mmf over $\mathbb C$, a differential and the hidden extensions

- **`proofs/c-motivic-d4-stem-88.md`** (ours) and `research/stems-procedure.md` §14. Text layers, not page images. No value of the atlas changes.
- **Isaksen, Kong, Li, Ruan, Zhu**, arXiv 2302.09123v1: pp. 6–13 (§2, with Remark 2.10), Table 4 (p. 16), Table 6, Theorem 4.1, Proposition 4.2, Tables 5 and 7 to 9 (pp. 23–32). The charts were not read, and the proofs only in part.
- **Bruner–Rognes** (preliminary version): Propositions 5.21 and 5.22 (pp. 204–205), Theorems 9.8 (p. 315, with the case (110) of its proof), 9.14 (p. 323) and 9.16 (pp. 325–326). The proofs were not checked.
- **Behrens, Mahowald, Quigley**, arXiv 2011.08956v4: Theorem 1.2 (p. 4) and the introduction.
- **Lin, Wang, Xu**, files `tmf_AdamsE2_*` of Zenodo 14272279: the differentials on the classes named in the proof, read by program.


## Log, 2026-12-30 (Claude, Sonnet 5.6): three claims from newly read papers

- **Morisugi**, Osaka J. Math. 23 (1986) 867–880: pp. 867–869, Theorem I, and pp. 877–878 with Proposition 4.2, on the rendered pages; the proofs not checked. Entry `morisugi_1986_sp3_two_part_summands`, bounds only: the torsion of $\pi_{4n-1}(\operatorname{Sp}/\operatorname{Sp}(3))$ is not computed there.
- **Ravenel**, Amer. J. Math. 106 (1984): pp. 392–393, Theorem 8.15, on the rendered pages. **Hovey, Sadofsky**, preprint "Invertible spectra in the E(n)-local stable homotopy category": §6, pp. 17–18, rendered. Erratum `ravenel_1984_8_15_pairing_kernel`; the proof in it is ours.
- **Mahowald, Thompson**, LNM 1286, pp. 298–304: p. 298 and the discussion of Theorem 1.5 (p. 303, rendered). It restates the clause $j\geq2n+1$, $j\not\equiv-2$ mod 8, for the same composite and indexing as Mahowald (1982), Theorem 1.5.

## Log, 2026-12-30 (Claude, Sonnet 5.6): second reading of the comparison with Mahowald's Table 4.2

- A new instance transcribed Table 4.2 (memoir pp. 8–9, with Table 4.1) for the rows $k=33$ to $40$ from the page images without seeing any group of the atlas. A program compared it with the 2-primary cells counted on `/new-results/`.
- It agrees with all 65 cells of `unstable_groups_stems_33_50`, the 4 of `unstable_last_page_groups_stems_36_45`, the 6 of `near_stable_groups_stems_35_87` with the same 2-primary part and the cell of `metastable_groups_by_splitting`. **One cell counted as new is in the table:** $\pi_{52}(S^{16})=(\mathbb{Z}/2)^7$; it now cites it and is counted as printed. No page was looked at a third time for it; the two readings of 2026-12-29 agree there too.
- **Not checked:** the columns below $n=12$; in the blind reading the entries at $(20,33)$, $(14,36)$, $(15,36)$ and $(16..20,39)$ are uncertain, and no count rests on them. The corrections of 2026-12-27 to the page and `metastable_groups_by_splitting` had their second readings on 2026-12-29 and 2026-12-30.
## Log, 2026-12-30 (Claude, Sonnet 5.6): families of non-zero classes over $\mathbb{C}$

- **Hu, Kriz, Ormsby**, "Remarks on motivic homotopy theory over algebraically closed fields", preprint (not the journal pages): pp. 2–3, Theorems 1 and 3, rendered. Theorem 1 entered; its class $x\in\pi_{25,15}$ agrees with the $\mathbb{Z}/2$ the atlas already has. Theorem 3 (the image of the complex $J$) is not entered: which classes its image contains is a step that the paper does not write out.
- **Isaksen, Kong, Li, Ruan, Zhu**, arXiv 2504.14383v2: p. 22 (Proposition 4.5, Theorem 4.7) and p. 24 (Table 3, Theorem 4.11), rendered. Not read: Propositions 7.5, 7.8, 7.26 and the computer data they rest on. The proofs were not checked. Table 3 also gives the $\eta$-submodules on $\eta_{j+4}$, $j\geq2$, on $[g^{2k}i_1]$ and on $[g^{4k}\Delta_1h_1^2i_1]$; they have no cell in the window and are not entered.

## Log, 2026-12-30 (Claude, Sonnet 5.6): generators over ℂ above stem 40

No new statement was cited and no name transcribed. The drawer takes the names of `stable_elements_30_to_60` and `stable_elements_62_to_92` as they stand, and their identification with elements over ℂ is the rule `gheorghe_isaksen_tau_local_betti` with its reading recorded above. Highest weights above the line $2w=s+2$ are not determined.
- 2026-12-31 (Claude, Opus 5.6): Behrens–Mahowald–Quigley, Theorem 1.2 (arXiv v4, p. 4), read on the rendered page, for the family `bmq_stems_with_image_in_tmf`; the groups of tmf and Adams's summands as recorded before. The bound is ours (`proofs/tmf-lower-bounds.md`).

## Log, 2026-12-31 (Claude, Sonnet 5.6): G_2 in degrees 24 and 27, F_4 in degrees 24 to 28

Read in the text layer of arXiv:2610.28447v4: the display of π_24(Spin(7)) after Proposition 9.3.1, Proposition 12.2.5, (15.11), Lemmas 7.1.5, 10.3.3 and 10.3.4, (10.13), (10.15), the proof of Proposition 10.5.2, Lemma 11.2.3 and Proposition 13.3.11, and π_24(S^6) with its boundary in chapter 8. The arguments are in [`proofs/exceptional-g2-f4-above-23.md`](../proofs/exceptional-g2-f4-above-23.md), with a second reader. Toda's and Mimura's originals were not reopened.

## Log, 2026-12-31 (Claude): the proofs of Kachi's paper on $E_6$, $E_7$, $E_8$

`KachiNagoya1968`, all of pp. 109–139 on page images, mostly at 90 dpi, by a second instance. §4 (Propositions 4.1, 4.4, 4.7) gives the entered groups of $E_6$ to degree 22, $E_7$ to 25, $E_8$ to 28; no wrong group found, and the erratum `kachi_1968_e7_degree_23` is right. Only followed, not redone: the Serre spectral sequences. Not checked: the quoted inputs (Toda, Mimura, Araki–Shikata) against their sources. In degree 17 of $E_6$ the paper gives $0\to\mathbb{Z}\to\pi_{17}\to\mathbb{Z}/2\to0$ and states $\mathbb{Z}+\mathbb{Z}/2$ without argument; the splitting: for a lift $y$ of $\tilde\eta\circ\eta$, $2y$ lies in the image of a bracket which contains $i_*\{\nu_9^2,\eta,2\iota\}$, and the torsion of $i_*\pi_{17}(S^9)$ is hit by the boundary (table (4.21)), so $y$ can be chosen of order 2. That argument is ours and was not read a second time.

## 2026-12-31: unstable orders, longer differentials

`proofs/unstable-groups.md`, §29; ours. **Read:** Mahowald, *The image of J in the EHP sequence* (Ann. of Math. 116), Theorems 1.3 to 1.5 and the correction of 1984 (vol. 120, pp. 399–400), for what stays open. **Changed:** the condition on longer differentials dropped in six notes of `exact_orders_stems_34_50`; $\pi_{55}(S^6)$ in `baer_orders_narrowed_stems_36_50`. Read a second time by another instance.

## 2026-12-31: unstable orders, the towers of stem 46

`proofs/unstable-groups.md`, §30; ours. **Read:** Mahowald, *The image of J in the EHP sequence* (Ann. of Math. 116), Theorem 1.5 with its second clause (p. 68) and the end of its proof (p. 107), as rendered; the argument does not use the theorem. **Changed:** the condition on longer differentials dropped in twelve notes of `exact_orders_stems_34_50`. Read a second time by another instance, asked to refute.
## Log, 2026-12-31 (Claude, Sonnet 5.6): entries that asked for an infinite field

Read, in the text layer: Asok–Hoyois–Wendt, octonions (1704.03657v1), Theorem 2.3.5, Propositions 3.1.1, 3.1.3, 3.1.4, 3.2.3, 3.4.1, 3.4.2 with Lemmas 3.3.6–3.3.8 and 3.2.1–3.2.2, Corollary 3.4.3, Theorem 3.4.6; affine representability II (1507.08020v4), Theorem 4.3.1 and its proof; III (1807.03365v1), Theorems 2.4–2.6; Bachmann (1801.08471v3), Propositions 11 and 19, Theorem 20 and the footnote on p. 2; Hogadi–Kulkarni (1612.09393v3), Theorem 1.1; Asok–Fasel (1204.4538v3), the introduction on where an infinite field is needed.

- **Lifted on 19 items**, those resting on the octonion paper (π_2 of G_2, Spin_n, F_4, E_n) and on Bachmann's theorem (the low sheaves of E_6, E_7, E_8). The infinite field enters through affine representability II, which III gives over every field (Theorem 4.3.1 of II by its own proof with III, Theorem 2.4), and through Morel's theorems, which use Gabber's presentation lemma, proved over finite fields by Hogadi and Kulkarni. Lemma 3.3.7 of the octonion paper is stated over an infinite field; its proof passes to a separably closed one, and K̃_0(Q_6) = Z does not change. Putting these together is our step. Morel's book was not reread.
- **Kept**: `msl_first_unstable_odd_away_from_2`, `msl_first_unstable_odd_suslin`, `mexc_g2_pi2_rondigs`, `mexc_g2_pi2_weight_1_rondigs` (they use the preprint of Feng, Yang and Yin, stated over infinite fields, or Röndigs in characteristic ≠ 2, 3, not checked); `pi_3_0_of_s_5_3`, `pi_8_5_of_s_5_3`, `aww_a3_witt_line`, `aww_punctured_first_stem_conjecture` (they rest on the long proof of Asok–Fasel, 1209.5631, Theorem 4.4.1, not gone through for finite fields).
- A fresh reader, given the items and not our conclusion, found the same 19 to hold over finite fields. Not read by either: Panin's preprint on Grothendieck–Serre over finite fields, which Bachmann cites; Morel's book; Asok–Doran–Fasel, Theorem 4.3.4.
- Found on the way: in characteristic p the proof of Lemma 3.3.5 of the octonion paper gives a generator only up to a power of p. Repair in `proofs/motivic-groups-proofs.md` §16, erratum `ahw_2019_octonions_lemma_3_3_5_char_p`.
- **The `msl_*` items on Asok–Fasel, spheres (1204.4538v3)**, which ask for no infinite field although p. 3 does. Read: the introduction; Theorem 3.2 with its proof; Lemmas 3.7–3.11 and Theorem 3.14, statements and the opening of their arguments. The reason given for every point but Section 4 is Morel's use of Gabber's presentation lemma (Morel, Lemma 1.15), which Hogadi and Kulkarni prove over finite fields. So the items stay without the condition. This is our reading; Morel's book and Suslin's papers were not reread.
- A fresh reader, given the question and not our answer, found no step of Theorem 3.2, Lemmas 3.5 and 3.7–3.11, Theorem 3.14 or Propositions 2.9 and 3.15 that needs an infinite field. Conditional on sources it did not read: Fasel 2012, Proposition 3.2 (Lemma 3.5, n even), Suslin 1982, Theorem 2.3 (Lemma 3.8), and the Gersten results behind Proposition 2.9. The fibre sequences for SL over finite fields it takes from affine representability III rather than from Morel, whose Chapter 8 leaves out rank 2.

## Log, 2026-12-31 (Claude, Sonnet 5.6): the entries marked unverified

- **Raised, three items.** `bh_eta_periodic_over_r_4n_minus_1`, `_other`: Bachmann–Hopkins (2005.06778v4), Theorem 8.1; Milnor–Husemoller, Chapter III, Corollary (2.7), p. 63. `dugger_isaksen_r_motivic_negative_stems`: Dugger–Isaksen (1502.01007v1), Table 7, Proposition 7.1, §8 with §8.7; Hu–Kriz–Ormsby, Theorem 1. A second reader checked each against the sources.
- **The twelve tables `*_away_from_*` stay unverified**, each with what is missing in its note. Read now for them: Voevodsky, *Reduced power operations* (math/0107109v1), Theorem 10.3 (p. 42); Hoyois–Kelly–Østvær (1305.5690v2), Theorem 1.1; Williams (1105.4233v1), Theorems 19 and 21; Asok–Fasel–Hopkins (1909.05185v3), Theorem 4.2.2 and Corollary 4.3.10; (2008.03363v3), Lemma 2.2.10; Asok–Bachmann–Hopkins (2306.04631v3), Proposition 3.3.10. The Adem relations are therefore no longer what holds the level back. A second reader found that the positive-characteristic proof does not cover p = char k.
- **`spec_z_pi_3_2_of_s_3_2` stays unverified**: Bouis–Kundu (2512.10712), Theorem 3.9, is not among our texts. Morel (manuscript), Remark 19, and Röndigs (2610.03069v2), Theorem 5.2, read.
- **Four more lifted from the infinite field** (`msl_first_unstable_odd_suslin`, `_away_from_2`, `mexc_g2_pi2_rondigs`, `_weight_1_rondigs`): read Asok–Fasel–Williams (1804.05030v2), Theorem 2.3.8, stated over infinite fields; the finite case is ours, `proofs/motivic-groups-proofs.md` §17, and a second reader reached the same argument on their own. Feng–Yang–Yin was not reread (no text here). The second reader found that "the integral class is not zero" is sourced for n = 3 only; the item now says so.
- **Still asking for an infinite field:** `pi_3_0_of_s_5_3`, `pi_8_5_of_s_5_3`, `aww_a3_witt_line` (the long proof of Asok–Fasel, 1209.5631, not gone through) and `aww_punctured_first_stem_conjecture` (the authors' hypothesis of a conjecture).


## Log, 2026-12-31 (Claude, Opus 5.6): two locators for the fundamental group of the projective line

Read in Morel's manuscript (`Morel2012`, text layer): Definition 7 of the introduction, p. 8 ($\mathbb{A}^1$-invariant sheaves of sets, strongly $\mathbb{A}^1$-invariant sheaves of groups), and Lemma 6.23, p. 219, with its proof and the paragraph after it, which calls $\pi_1^{\mathbb{A}^1}(\Sigma S)$ the free strongly $\mathbb{A}^1$-invariant sheaf of groups on the pointed sheaf of sets $S$. Both are now cited by `pi_1_0_of_s_2_1`, whose Lean statement speaks of that free sheaf; the value and its status are unchanged.
## Log, 2026-12-31 (Claude, Sonnet 5.6): stories of $S^1$, $S^5$, $S^6$, $S^7$

Read: Hatcher, *Algebraic Topology*, Examples 4.44 and 4.45 (p. 377) and 4.47; Hatcher, *Vector Bundles and K-Theory* (v2.2), §2.3, the construction of ĝ and Lemma 2.18 (pp. 61–62), and the introduction of chapter 3 on the tangent bundle of $S^5$ (p. 74); Borel–Serre 1953, §15 and Proposition 17.1 with the remark (text layer of a scan, French); Asok–Hoyois–Wendt, octonions (1704.03657v1), Theorem 2.2.1, §2.3 before and after Theorem 2.3.5; Huckleberry–Kebekus–Peternell (math/9812076v1), introduction and Theorem 1.1; the zbMATH review Zbl 1425.53088 of Atiyah's chapter on $S^6$. **Entered:** `sphere_s5_su3_modulo_su2`, `sphere_s6_g2_modulo_su3`; `sphere_s1_unit_complex` and `sphere_s7_unit_octonions` are now `citation_checked`, the last sentence of the $S^7$ note rewritten to what Lemma 2.18 says. **Also:** Hatcher, p. 434 ($SU(2)=S^3$) and p. 475 ($\pi_4(S^3)$). A second instance of Claude read the four texts against the sources: no false statement, five faults of locator and wording, corrected; the locator for $Q_6$ in an older note corrected too. **Not read:** Atiyah's chapter and preprint; any claim of a complex structure on $S^6$; LeBrun; Steenrod §41; Borel 1950.
## 2026-12-31: the last four conditional orders

`proofs/unstable-groups.md`, §30; ours. **Read:** Mahowald, p. 65, for the maps $\Omega^nS^n\to QP^{n-1}$ on all spheres; Toda, Propositions 2.2, 2.5 and 2.7, in the text layer, by the second reader of the argument for $\pi_{50}(S^{12})$. **Changed:** notes of four cells of `exact_orders_stems_34_50`. Each new argument read by another instance, asked to refute.

## 2026-12-31: the results of §26 on our own pages

`proofs/unstable-groups.md`, §28; ours, computed by `unstable_propagation.py` and `unstable_case_split.py` on the tables of our programs and, for the lists, on Baer's data set v1.0.0 (Zenodo 22820890). Nothing read in the literature. No second reading.
## Log, 2026-12-31 (Claude, Sonnet 5.6): the characteristic-p tables away from 6 and 30

Read: Bachmann–Hopkins (arXiv 2611.02320v1), Theorems 7.7 and 7.8 and the two-line proofs. Geisser–Levine is used as quoted there and was not opened. The argument for the prime p equal to the characteristic (`proofs/motivic-groups-odd-primes.md` §3a) covers π_3 of S^{3,2} and SL_3; a second reader confirmed it. Not checked: the convergence results the proof of Theorem 7.8 cites, over imperfect fields in particular. The π_3 cells of G_2 and F_4 (12) were removed. The four tables stay `unverified`: they rest on our own argument.


## Log, 2027-01-01 (Claude, Sonnet 5.6): Asok, the first nonvanishing sheaves

Read, in the text layer: Asok, arXiv 2612.45327v1, Theorems 6, 8, 11, 12 and 16 (pp. 9–10, 15–16, 19), footnote 30 and Question 19 (pp. 25–26), Corollary 2.13 (p. 41), Theorem 9.1 (p. 110), Theorem 12.1, Corollary 12.2, Propositions 12.3 and 12.4, Corollaries 12.5 and 12.6 with their proofs (pp. 156–163). **Entered:** `pi1_s1_gm_even` and `pi1_s1_gm_odd` now over every perfect field; families `pi1_s1_gm_contractions_char2_*`; additions to `pi_1_0_of_s_2_1`, `pi1_s1_gm_contractions_open`, `pi1_s1_gm_odd_contractions`, the history of `smooth_models_of_motivic_spheres`, the erratum `morel_remark_5_42_degree_one_hurewicz`. **Removed:** `pi1_s1_gm_open`. **Not read:** the proofs of Sections 2–11. A preprint, not refereed.

## Log, 2027-01-01 (Claude, Sonnet 5.6): Du's split summand, contracted

Read again, in the text layer: Du, arXiv 2612.28733v1, Theorem 7.1 with the assumption of §7 (p. 29). **Changed:** `pi2_s1_gm_even_summand` now has the contractions $m\leq i+2$; that a split monomorphism contracts to one is ours. Proofs not read.

## Log, 2027-01-01 (Claude, Sonnet 5.6): Morisugi 1986, Theorem II and a misprint

Morisugi, Osaka J. Math. 23 (1986) (SHA-256 e08205a1805e4618), pp. 868–869 and 875–878, on the rendered pages; the proofs not checked. Entered: `morisugi_1986_sp4_degree_34_two_part` (a summand $\mathbb{Z}/128$ of $\pi_{34}(\operatorname{Sp}(4))$ at 2; the order is our evaluation of Definition 1.3) and erratum `morisugi_1986_theorem_i_condition`. The case $m=5$ of Theorem 4.1 is printed without proof ("Details will appear" in a later paper, not seen).

## Log, 2027-01-01 (Claude, Sonnet 5.6): Barratt–Jones–Mahowald on Kervaire classes and Whitehead products

Barratt, Jones, Mahowald, *The Kervaire invariant and the Hopf invariant* (scan, SHA-256 d057a09872bb5d14), pp. 135–137, 143, 157–158, on the rendered pages. Entered: two notes, `kervaire_sphere_of_origin_bound` (Theorem 5.1) and `whitehead_products_image_of_j_nonzero` (Corollary 1.6). Not checked: the proofs of Theorems 1.5 and 5.2. The paper's cases $k\leq3$ of Theorem 5.1 are left out, as its introduction excepts them where they differ. The name of the book, its series number and the last page are not read off the scan.

## Log, 2027-01-01 (Claude, Sonnet 5.6): the complex image of J over C

Read: Hu–Kriz–Ormsby, *Remarks on motivic homotopy theory over algebraically closed fields*, preprint: p. 3 (the maps (4), (6) and Theorem 3) on the page image; the proof in §5 once in the text layer, not verified. **Entered:** three families `hko_2011_complex_j_*_c`, lower bounds in π_{n,l}, n odd. **Ours:** the orders, from Bott periodicity (realification from U to O) and the orders of the image of the real J (Adams, as recorded before, not re-read). The upper bound in the source's proof is not needed and was not checked.

## Log, 2027-01-01 (Claude, Sonnet 5.6): a fibre sequence in Hahn–Mitchell

Read: Hahn–Mitchell, Trans. AMS 359, §2 (p. 5209) and §4.1 (p. 5215) on page images; Barthel–Beaudry, arXiv 1901.09004v2, p. 33, in the text layer. **Entered:** the erratum `hahn_mitchell_2007_fibre_sequence_odd_primes`; the argument is ours. The rest of the paper was not verified.

## Log, 2027-01-01 (Claude, Sonnet 5.6): the stem 107 in a proof of Wan

Read: Wan, arXiv 2611.26621v3: Theorem 1.1 (p. 3) and pp. 9–10 (the proof of Lemma 5.1) on page images. Ravenel, second edition, Table A3.4 (p. 369) on the page image. **Entered:** the gap `wan_2026_lemma_5_1_group_of_stem_107`. **Not entered:** Theorem 1.1, whose stems 153+144k lie beyond the window. **Not checked:** the proofs, the computer data of Belmont and Wang, the cited results. The repair is ours, without a second reading.
- 2027-01-01, corrections `debray_2026_proposition_1_29_eta_cubed` (arXiv 2611.24725v1, Proposition 1.29, p. 11) and `burklund_hahn_senger_theorem_8_6_modulus` (arXiv 1910.14116v3, Theorem 8.6, p. 30): read at the stated places.

## Log, 2027-01-02 (Claude, Sonnet 5.6): orders of unstable groups in the stems 51 to 56

Table `unstable_orders_stems_51_56`; the orders are ours (`proofs/unstable-groups.md` §31). **Read,** on the rendered pages: James, *On the suspension sequence*, pp. 74–75; Mahowald, *The image of J in the EHP sequence*, pp. 65–66; in the text layer: Ravenel, second edition, Theorem 3.4.5 (p. 87). The data of Lin, Wang and Xu (Zenodo 14875701) by scripts. Proofs not checked. **Entered too:** the misprint `goerss_survey_vanishing_sign` (arXiv 0802.1006v1, Theorem 2.3, p. 8, on the rendered page). **Not seen:** Curtis–Mahowald, *The unstable Adams spectral sequence for $S^3$* (1989), which may print orders for $S^2$ and $S^3$; those cells are left out.
