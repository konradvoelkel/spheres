# Plan: Lean statements for the items that have none

Counted from the generator on 2026-12-27: 7715 items have a statement, 706 have none. Eleven packages give 500 of them one; 206 stay without, for the reasons at the end.
The current list with a reason for each item is in `build/lean.json` under `skipped`, and on the site under "Lean → Statements".

The order puts first what gives many statements for little new theory. A package is finished when its definitions are complete (no `sorry`, no axiom, no placeholder), when small lemmas about them are proved, when a reader who has not seen our reasoning has compared them with the sources, and when the generated statements say what the entries say. The statements themselves may stay `sorry`.

Package 2 needs even less theory than package 1. It comes second because almost all of its items have an open value: the site counts them apart from the missing statements.

| | Package | Items | New theory | Size | Risk |
|---|---|---|---|---|---|
| 1 | Split $F_4$, $E_6$, $E_7$, $E_8$ | 64 | none: TauCeti has the Chevalley groups | done | |
| 2 | Known orders, and other renderings | 182 | none | done | |
| 3 | Maps between split groups | 10 | small | done | |
| 4 | Complex realization of split groups | 8 | medium | done | |
| 5 | Groups with an involution | 27 | medium | done | |
| 6 | Cokernel sheaves of the first unstable groups | 13 | medium | done | |
| 7 | Motivic cohomology sheaves | 114 | large | done | |
| 8 | $K^{\mathrm{ind}}$ and its relatives | 31 | medium | done | |
| 9 | $KO$, $KU$ and the $K(1)$-local sphere | 35 | large | large | medium |
| 10 | Maps after completion, and the stable $J$ | 16 | medium | large | high |
| 11 | Single symbols | 6 | with named hypotheses | small | medium |
| | Stay without a statement | 206 | | | |

Only these depend on each other: 4 uses the groups of 1 and some maps of 3; the four `Klow` items of 8 use 7 and the motivic spectral sequence; `ormsby_padic_stem_minus_two` in 11 uses 7. Everything else can be done in another order.

## The packages

### 1. Split $F_4$, $E_6$, $E_7$, $E_8$ (64): done

Built on 2026-12-27: `lean/AtlasOfSpheres/Theory/Motivic/MotivicExceptional.lean`, which says what is proved and what is not; `Interface/MotivicGroups.lean`. The generator now counts 7779 statements and 642 items without one, 177 of these with an open value.
Another 17 items about split exceptional groups also need a symbol or a map of the packages 3, 4, 6, 7 or 8.

### 2. Known orders, and other renderings (182): done

Built on 2026-12-27. SPEC §8.3 has the rules. The generator now counts 7961 statements and 460 items without one, 4 of these with an open value.

- **Orders (171):** $G\otimes\mathbb{Z}_2$ has $2^e$ elements, $e$ known or in a range. The group stays open. The stems 96, 98 and 108 had a statement for another bound before, and it now has the order too. `Theory/Foundations/PadicTensor.lean` proves that for a finite group this number is the order of the 2-primary part.
- **Direct sums of homotopy sheaves (4), bounds on sheaves of groups (2):** `Theory/Motivic/SheafProducts.lean`.
- **$K^{MW}_n/12h$ (3):** `KMWMod12h`, beside `KMWMod6h`.
- **An extension inside a bound (1), a section of the fixed-point map (1):** only the generator.

### 3. Maps between split groups (10): done

Built on 2026-12-27. The generator now counts 7971 statements and 450 items without one, 4 of these with an open value.

- **The spin groups:** `Theory/Motivic/SpinCoincidences.lean`, `SpinCoincidenceSix.lean` and `SplitG2Spin.lean` have $SL_2\cong\operatorname{Spin}_3$, $Sp_4\cong\operatorname{Spin}_5$, $SL_4\cong\operatorname{Spin}_6$ and $G_2\to\operatorname{Spin}_7$ over every ring; `MotivicSpinStable.lean` has the stable $\operatorname{Spin}$. So `msl_in_mspin_iso` and `msp_in_mspin_iso` are proved.
- **Evaluations:** `MotivicEvaluation.lean`. The target is $\mathbb{A}^n\smallsetminus0$ or the quadric $q=1$, and the statement says that it can be identified with $S^{p,q}$. The punctured plane is $S^{3,2}$ (`Theory/Motivic/PuncturedPlane.lean`, proved on 2026-12-31): a pointed space maps to both by A¹-equivalences, over every quasi-compact and separated base, so there is a `PiZigzag`. The same identification for $\mathbb{A}^n\smallsetminus0$ with $n\ge3$ and for the quadrics is not proved; $\mathbb{A}^n\smallsetminus0$ is the next one, by the same gluing and induction on $n$. The statements of the evaluation items still say only that an identification exists.

### 4. Complex realization of split groups (8): done

Built on 2026-12-28; `lean/DEFINITIONS.md` §9 has the maps. The generator now counts 8046 statements and 471 items without one, 4 of these with an open value, on the data of v0.11.0.

- **The maps:** `Theory/Realization/GroupRealization.lean` realizes a motivic space $U\mapsto G(\mathcal{O}(U))$ for a continuous map $G(\mathbb{C})\to K$. The maps to $\operatorname{SU}(n)$, $\operatorname{Sp}(n)$, $\operatorname{SO}(n)$ and the compact $G_2$ are the unitary factors of the polar decomposition (`CompactRetraction.lean`, `SpinRetraction.lean`, `G2Retraction.lean`). None of them is a hypothesis.
- **The kernel:** five items say that it is uniquely divisible, and so do their statements (`UniquelyDivisible`).
- **Not proved:** that $G(\mathbb{C})$ has the homotopy type of the compact group, except for $SL_n$ (TauCeti); that the map of $SL_2$ agrees with the realization of $S^{3,2}$.

### 5. Groups with an involution (27, done)

Built on 2026-12-28; `lean/DEFINITIONS.md` §3 has the definitions. The generator now counts 8073 statements and 444 items without one, 4 of these with an open value.

- **$\operatorname{Spin}(n)$:** the involution lies over the conjugation by a diagonal matrix with $\lfloor n/2\rfloor$ signs $-1$ (`EquivariantSpin.lean`).
- **$G_2$ to $E_8$:** one antilinear map of the complex octonions, whose fixed points are the split octonions, gives all five involutions (`EquivariantExceptional.lean`). The dimensions of the fixed Lie algebras are 6, 24, 36, 63, 120 (`lean/numerics/split_involutions.py`), which alone picks out the split form.
- **The stable groups** are colimits (`EquivariantGroupsStable.lean`). `c2spin_stable_weight_0`, whose region is the row $n=\infty$, is stated on the stable group.
- **Existence only:** `c2su_in_c2spin_iso` and `c2sp_in_c2spin_iso` say that an isomorphism of groups with involution exists; none is constructed.
- **Weaker than the entry:** `c2spin_4_splitting` and `c2spin_8_splitting` leave out the cells with $a=b$, where Lean has only a pointed set. `c2spin_pi1` and `c2spin_connected` are stated for finite $n$, not for the row $n=\infty$.
- **Not proved:** what the fixed groups of $\operatorname{Spin}(n)$ and of $G_2$ to $E_8$ are, and that the compact groups with involution are the complex points of the split groups.

### 6. Cokernel sheaves of the first unstable groups (13, done)

Built on 2026-12-28; SPEC §8.1 and §8.3 have the definitions. The generator now counts 8086 statements and 431 items without one, 4 of these with an open value.

- **The cokernels:** $\mathbf{S}_n$, $\mathbf{T}_n$, $\mathbf{D}_m$ and $\mathbf{D}'_m$ are cokernels of $\pi_i(G)\to\pi_i(G/H)$, like $\mathbf{T}'_n$ (`FirstUnstableSheaves.lean`), so no Chern class or boundary map is needed. Contraction is a functor of sheaves (`Contraction.lean`).
- **The unit $K^{MW}_4\to GW^4_4$** is not constructed. The statement asks for a homomorphism whose contraction is an isomorphism, which fixes the cokernel.
- **$\mathbf{P}_n$** has its universal property on $\mathbb{G}_m^{\wedge n}$, its abelianization and its nilpotence class (`GmSmashFree.lean`).
- **Weaker than the entry:** `pi1_s1_gm_even` and `pi1_s1_gm_odd` do not describe $\gamma_2$ and $\gamma_3$ by Milnor–Witt K-theory, nor say that $\gamma_2$ has exponent $2$ (even $n$) or that some commutators have infinite order (odd $n$). The items with $\mathbf{T}_n$ do not say that it is the fibre product of $\mathbf{I}^n$ and $\mathbf{S}_n$, those with $\mathbf{S}_n$ not that it is a quotient of $K^M_n/(n-1)!$, and those with $\mathbf{D}_m$ and $\mathbf{D}'_m$ not which K-theory sheaves they are quotients of. `msl_first_unstable_odd` does not say that the sequence does not split for $n=3$. As for every extension in the atlas, the statement is that a short exact sequence exists, not that its maps are the stabilization maps.
- **Moved to package 8:** `mexc_g2_pi2`, whose value also has $K^{\mathrm{ind}}_3$.

### 7. Motivic cohomology sheaves (114, done)

Built on 2026-12-28; `lean/DEFINITIONS.md` §3 has the definition, [motivic-cohomology-sheaves.md](motivic-cohomology-sheaves.md) the reasons for it. The generator now counts 8278 statements and 306 items without one, 4 of these with an open value.

- **The definition:** Grayson's complexes of projective modules with commuting automorphisms, not the finite correspondences of the sources (Konrad's decision). Suslin's theorem connects the two; it is named, not proved and not assumed.
- **Items:** those with `Hsheaf`, `Hsheaf3`, `Hsheaf5`, `Hsheaf7` and the two with `Hmot`, the group over the base field.
- **Proved:** $\mathbf{H}^{s,w}=0$ for $s>w$; over $R[\Delta^1]$ a class with the ends $[R;ab]$ and $[R;a]+[R;b]$.
- **Not proved:** $\mathbf{H}^{0,0}=\mathbb{Z}$, $\mathbf{H}^{1,1}=\mathbb{G}_m$, $\mathbf{H}^{w,w}=\mathbf{K}^M_w$, and that contraction lowers both degrees by one.
- **Weaker than the entry:** 44 entries and families and one table, listed by kind in [lean-weaker-statements.md](lean-weaker-statements.md).

### 8. $K^{\mathrm{ind}}$ and its relatives (31, done)

Built on 2026-12-28; SPEC §8.1 has the definition. The generator now counts 8155 statements and 418 items without one, 4 of these with an open value.

- **The definition:** $\mathbf{K}^{\mathrm{ind}}_n$ is the cokernel of $\mathbf{K}^M_n\to\mathbf{K}^Q_n$. A cokernel depends only on the image, here the subgroup generated by the products of $n$ units (`UnitSymbols.lean`). So the Steinberg relation, which this plan had asked for, is not needed: with multilinearity it says that the products come from $\mathbf{K}^M_n$, not what they generate. It is neither proved nor assumed.
- **The product with a unit** $a$ comes from the automorphism $a$ of the identity functor of the free modules, which gives a homotopy from the identity of $BQ$ to itself (`SelfHomotopy.lean`).
- **Proved:** the products are natural in the ring, additive on $K_n$ for $n\ge1$, and zero for the unit $1$; $\mathbf{K}^Q_n\to\mathbf{K}^{\mathrm{ind}}_n$ is an epimorphism.
- **Not proved:** that the product is the one of the ring $K_*$ up to sign, that it is multiplicative in $a$, that Morel's sheaf $\mathbf{K}^M_n$ is generated by symbols on stalks (Kerz), that $\mathbf{K}^{\mathrm{ind}}_n=0$ for $n=1,2$, and that the contraction of $\mathbf{K}^{\mathrm{ind}}_3$ is $0$.
- **Weaker than the entry:** `msl_second_unstable_wm2_even_not_8`, `_5_mod_8` and the same two of `msl_second_unstable_low` do not say that the extensions do not split. `mexc_g2_pi2` leaves out the epimorphism $K^M_4/3\to\mathbf{S}_4/3$, and has $\mathbf{S}_4$ only as a cokernel. `mspin_pi2` is about finite $n$.
- **The four items with `Klow`** (2026-12-29): no spectral sequence is built. `IsKLow` asks of the summand that it is divisible and that $0\to\mathbf{H}^{n-2,n-1}\to\mathbf{K}^{\mathrm{ind}}_n\to D\to0$ is exact for some maps; the statement binds such a sheaf. Each of the four says less than its item (`lean_weaker`). To say what the item says one needs the filtration itself, by the slice tower of $\mathbf{KGL}$ or by Grayson's tower; neither is in Lean.

### 9. ko, ku and the $K(1)$-local sphere (35, done)

Built on 2026-12-29; `lean/DEFINITIONS.md` §1 has the definitions.

- **The definitions:** spectra, not the groups $\widetilde{KO}(S^k)$, because the unit maps need them. ko and ku by Segal's orthogonal lines with labels in a sphere; the $K(1)$-local sphere by its universal property. The fibre of $\psi^g-1$, which this plan had asked for, is not needed, and no theorem has to be assumed.
- **Proved:** the sphere spectrum has the stable stems as homotopy groups; the groups of the $K(1)$-local sphere and the unit map do not depend on the localization chosen.
- **Not proved:** that a localization exists (Bousfield), Bott periodicity, and every homotopy group.
- **Weaker than the entry:** `spectra_connective`, which leaves out tmf, and those listed in [lean-weaker-statements.md](lean-weaker-statements.md).
- **Not in this plan:** the items of the atlas of motivic spectra ($\mathbf{kq}$, $\mathbf{kgl}$), which are newer; they have no statement.

### 10. Maps after completion (14), and the stable $J$ (2, done)

- **Items:** `dugger_isaksen_*`, `heller_ormsby_p_complete_*`, `bgi_*`, `stahn_tau_local_betti_*`, `gheorghe_isaksen_tau_local_betti` (14); `j_so_injective`, `j_so_surjective`.
- **Done (2026-12-29):** the 14 realization items are stated on completed spheres, through the right adjoint of realization (`lean/DEFINITIONS.md` §9); `j_so_injective` and `j_so_surjective` with `JSuspension.stableJHom`. The four τ-local items say less than the entry: multiplication by $\tau$ is not stated.

### 11. Single symbols (6, 4 done)

Built on 2026-12-29; SPEC §8.1 and §2.8 have the readings. No statement got a hypothesis.

- **Done:** `rondigs_eta_periodic_char2`, by a Witt sheaf of symmetric bilinear forms that needs no assumption on $2$; `dfjk_rational_stems_fields`, since the vocabulary defines `KadamsQ` as rational motivic cohomology; `dfjk_rational_stems_spec_z`; `ormsby_padic_stem_minus_two`, with the motivic cohomology group completed $2$-adically.
- **Left:** `rondigs_spec_z_first_stem`, `rondigs_char2_first_stem`. Their $\mathbf{kq}$ is built on homotopy symmetric forms (Calmès–Harpaz–Nardin), which Lean does not have. A named hypothesis does not help: it would have to say which spectrum is meant.

### 12. The motivic spectra $\mathbf{kgl}$ and $\mathbf{kq}$ (38)

**Items.** $\mathbf{kgl}$: 11 families (general field 5, $\mathbb{F}_q$ 2, $\mathbb{C}$ completed at 2 2, one of them the open cells) and 6 vanishing rules. $\mathbf{kq}$: 16 families (general field 7, one known only up to extensions; $\mathbb{F}_q$ 6; $\mathbb{C}$ completed 3), 7 vanishing rules and the map rule `forgetful_kq_rank`.

**Notions.**

| Notion | In `Theory/` | To do |
|---|---|---|
| $\mathbf{KQ}$ | `HermitianKSpectrum.lean` (for $2$ invertible) | nothing |
| very effective cover | `VeryEffectiveCover.lean`, any spectrum; $\mathbf{kq}$ is `PiKQ` | nothing |
| $\mathbf{KGL}$ | none | the same construction without forms: levels $U\mapsto K(\mathcal{O}(U)[\Delta^\bullet])$ (complexes of based free modules, Waldhausen's $wS_\bullet$), bonding by the Bott complex |
| $\mathbf{K}^{\mathrm{Q}}$, $\mathbf{K}^{\mathrm{M}}$, $\mathbf{K}^{\mathrm{MW}}$, $\mathbf{GW}$, $\mathbf{W}$, $K$ of $\mathbb{F}_q$ | real definitions | nothing |
| completion at 2 of a spectrum | `IsCompletion` of `MotivicCompletion.lean`, used so far for the sphere | the same for $\mathbf{kq}$, $\mathbf{kgl}$ |
| homotopy symmetric forms, slices | none | not needed for any of these items over fields of characteristic $\neq2$ |

**No definition contains a hard theorem.** $\mathbf{KGL}$ and $\mathbf{KQ}$ are constructions with a bonding map; that they are the spectra of the literature (that they are $\Omega$-spectra, that the $K$-theory of free modules over the algebraic simplices is the right one) is our argument, as the file headers say, and no statement assumes it. The covers are built from cells; that they are the covers of Spitzweck and Østvær is our argument too. All the content is in the statements. $\mathbf{kq}$ in characteristic $2$ (`rondigs_char2_first_stem`) and over $\mathbb{Z}$ would need the forms of Calmès, Harpaz and Nardin; no item of this package is there.

**Order.** (1) $\mathbf{KGL}$; (2) the generator: cells of the two spectra, the items over fields; (3) $\mathbb{F}_q$; (4) completed items over $\mathbb{C}$; (5) the forgetful map $\mathbf{kq}\to\mathbf{kgl}$.

**Done 2026-12-30.** 35 items stated (`MotivicSpectra/Families.lean`, `Rules.lean`); `AlgebraicKSpectrum.lean` is new, completions of a spectrum are `SpectrumCompletion` in `Interface/Motivic.lean`. Without a statement: `forgetful_kq_rank`, and `unit_kq_zero_line` of the map `unit_kq` (not in the 38). `kgl_negative_weights_open` and `kq_first_line_negative` are open values. Neither map was built.

- **The forgetful map does not come level by level** (looked at on 2026-12-31). A space of $\mathbf{KQ}$ is built from the homotopy fibre of $|(wR_\bullet)_h|\to|wS_\bullet|$, a space of $\mathbf{KGL}$ from $\Omega|wS_\bullet|$. A point of the fibre has a path to zero from one half of its flag only; to get a loop one needs the path from the other half, its dual. That takes a duality on $|wS_\bullet|$ and the homotopy of the edgewise subdivision. The Bott functor commutes with the duality only up to a natural isomorphism (`FormFunctor` carries the comparison of duals), so the squares with the structure maps would commute up to homotopy, and a map of spectra here commutes strictly. No hard theorem is involved; it is a construction of its own. A second model of $\mathbf{KGL}$ from hyperbolic forms meets the same isomorphism and would need a comparison with $\mathbf{KGL}$.
- **The unit map** is strict by nature: a symmetric form of rank one, preserved on the nose by base change, gives level 0, and the structure maps give the other levels. It was not built. It would give `unit_kq_zero_line`. Seven items carry `lean_weaker`: they name generators or a map.

## What stays without a statement (206)

- **Topological modular forms (199):** `tmf_integral` (192 cells), `tmf_two_primary`, `tmf_three_primary`, `unit_tmf_*` (4), `tmf_to_ko_onto`. The definition of $tmf$ rests on the theorem of Goerss, Hopkins and Miller. To name a spectrum "tmf" without that construction would be a placeholder.
- **Open values (4):** `spec_z_pi_3_2_of_s_3_2`, `pi1_s1_gm_open`, `yang_2026_so_28_n11`, `abh_s3_first_stem_desuspends`. The entry gives no value and no bound in its data; what is known is in the prose.
- **`afh_rational_*` (2):** a localization of a sheaf that is not abelian (decision 36).
- **`spin9_f4_iso` (1):** needs the stabilizer of a point of $\mathbb{OP}^2$ as $\operatorname{Spin}(9)$: several thousand lines for one item.
