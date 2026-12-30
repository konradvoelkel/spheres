# Lean statements that say less than their item

2026-12-22. The list, and the note on the page (§3, built). The entry `classical_stable_pi_126_theta6` was the
occasion: its Lean statement said only that $\pi^s_{126}\neq0$, which already follows from the $3$-primary class of
`classical_stable_pi_126_three_primary_beta_9_4`. It now says that some element does not have mod 2 Adams filtration $\geq3$
(`lean/AtlasOfSpheres/Theory/Classical/AdamsFiltration.lean`; the file explains in words why this is the survival of $h_6^2$).

## 1. How the list was made

The generator writes `Nontrivial G` for the bound `nonzero`, "there is an injective homomorphism $A\to G$" for `contains` and "a surjective one"
for `surjects_onto`. All statements of these shapes were compared with title and text of their items. Items whose value is a whole group are not in
the list: there the text often names generators too, but the statement gives the value.

## 2. The items

**A particular class is named, Lean says only that a group is nonzero or contains a cyclic group.**

| Items | What Lean leaves out | A faithful statement needs |
|---|---|---|
| `classical_stable_pi_62_theta5` | that the element of order 2 is a $\theta_5$ | nothing new: `∃ x : StableStem 62, 2 • x = 0 ∧ ¬ StableStem.AdamsFiltrationAtLeast 2 3 x` (in stem 62 the lines 0 to 2 hold only $h_5^2$) |
| `classical_stable_pi_125_nonzero` | the class $\bar\kappa^4\{w\}$, and that it is not in the image of $J$, which the title says | the title can be said now: an element outside the range of `JSuspension.stableJHom 125` (`lean/AtlasOfSpheres/Theory/Groups/JStableHom.lean`); the class needs products and $w$ |
| `classical_stable_pi_126_two_primary_coker_j_kervaire_zero`; the 13 cells of `bhhm_coker_j_two_primary_stems_96_122` | not in the image of $J$; Kervaire invariant 0 | "not in the image of $J$" can be said now, as above; in stem 126 invariant 0 is filtration $\geq3$, in the other stems it is no condition |
| `classical_stable_pi_{96,98,108}_two_primary_order` | $\eta_6\{d_1\}$, Adams's class, $\eta_6\{g_2\}$, not in the image of $J$; for 96 also the summand from the image of $J$ | "not in the image of $J$" can be said now, as above; the classes need the Adams spectral sequence |
| `classical_stable_pi_112_three_primary_coker_j` | $\beta_{6/3}\beta_1^3$, not in the image of $J$ | the second part can be said now, as above; the class needs the $\beta$ family |
| `classical_stable_pi_{110,114,118,122,126}_three_primary_beta_*` (5) | the class $\beta_{9/j}$ | the Adams–Novikov spectral sequence, or a filtration by $BP$-homology like the one by mod $p$ homology |
| `mrw_beta_family_nonzero`, `mrw_alpha1_beta_products_nonzero` | $\beta_t$, $\alpha_1\beta_s$; that $p$ does not divide $\beta_t$ | Toda's construction of $\beta_t$ by self-maps of cofibres; products |
| `toda_1960_alpha_p3` to `_p37` (11) | $\alpha_j(n)$, a suspension of an element born on $S^3$ | "is a suspension from $S^3$" can be said with `sphereSuspensionHom`; $\alpha_j$ itself needs Toda brackets |
| `adams_image_of_j_summand`; the cells of `adams_image_of_j_stems_91_124` | that the subgroup is the image of $J$, and a direct summand (four cells give an injection and a surjection, not one splitting the other) | both can be said now, with `JSuspension.stableJHom`; for the $\mu_k$ in the table only the summand |
| `c2su_stable_z`, `c2su_stable_z2`, `c2spin_4_splitting`, `c2spin_8_splitting` | the cells with $i=0$ ($a=b$), where Lean has only a pointed set and the statement assumes $a-b\geq1$ | the group structure from the multiplication of the group |
| `pi1_s1_gm_even`, `pi1_s1_gm_odd` | $\gamma_2$ and $\gamma_3$ of $\mathbf{P}_n$ in terms of Milnor–Witt and Milnor K-theory; the exponent of $\gamma_2$, and commutators of infinite order | the subsheaves of the lower central series, and products on `KMWSm` for the relation |
| `msl_first_unstable_{even,odd}`, their contractions; `mspin_first_unstable`, `mspin_first_unstable_even`, their contractions | that $\mathbf{T}_n$ is a fibre product and $\mathbf{S}_n$ a quotient of $K^M_n/(n-1)!$; of which sheaves $\mathbf{D}_m$ and $\mathbf{D}'_m$ are quotients; for $\operatorname{SL}_3$ that the sequence does not split | the first homotopy sheaves of $\operatorname{SL}_n/\operatorname{SL}_{n-1}$ and of the Stiefel varieties as K-theory sheaves; the last can be said now |
| `bbq_192_periodic_not_tmf_detected`, `bbq_192_periodic_tmf_detected_simple_torsion`, `cd_192_periodic_order_{2,4,8}`, `hm_kappa_bar_192_periodic` | the image in $\pi_*\mathit{tmf}$; the periodicity | $\mathit{tmf}$ and its unit map |
| `bq_192_periodic_simple_eta_torsion` | $\eta x=0$; the image in $\pi_*\mathit{tmf}$ | products in the stable stems; $\mathit{tmf}$ |
| `andrews_eta_4_c`; `andrews_w1_periodic_*_c` (6) | $\eta_4$, $P^n(\nu)$ and the others | the motivic Adams–Novikov spectral sequence; self-maps |
| `quigley_v1_periodic_*` (5) | $v_1^{4i}\eta$ and the others | the motivic Adams spectral sequence; self-maps |
| `classical_stable_pi_51`, `classical_stable_pi_60`, `hornbostel_pi_9_5_c` | that the subgroup is the whole $2$-primary part; the generators | the $2$-primary part can be said now, by tensoring with $\mathbb{Z}_2$ as other entries do |

**A particular map is named, Lean says only that some injective or surjective map exists.**

| Items | The map |
|---|---|
| `levine_weight_zero_faithful`, `zargar_weight_zero_away_from_p` | the constant functor $c$ |
| `rondigs_z_p_first_stem` | the unit map to $\mathbf{kq}$ |
| `pi1_s1_gm_contractions_open` | the contracted Hurewicz map |
| `pi1_s1_gm_odd_contractions` | the projection of Du's central extension; Lean also leaves out its summand $2\mathbf{K}^M_{2i-b}$ and its kernel |
| `abh_s2_first_stem_char0` | the suspension, whose kernel the text names; that the extension *is* the first stem of $S^{3+d,d}$ (Lean has two separate surjections) |
| `c2_fixed_points_split_below_target` | the map and its section are in Lean; the kernel and the formula for $b=1$ are not |
| `mspin_4_splitting`, `mspin_8_splitting` | an isomorphism of schemes; Lean has isomorphisms of the homotopy sheaves, for each $(a,b)$ by itself, like every direct-sum rule |
| `eval_mspin_split` | a section of the map of spaces; Lean has, for each $(a,b)$ by itself, that the map is onto and for $a>b$ a homomorphism that is a section |
| `mexc_g2_pi2` | the epimorphism $K^M_4/3\to\mathbf{S}_4/3$, an isomorphism after two contractions; $\mathbf{S}_4$ is in Lean only as a cokernel |
| `stab_mspin_iso`, `stab_mspin_pi2`, `eval_msl_2_iso`, `eval_msp_2_iso`, `msl_in_mspin_iso`, `msp_in_mspin_iso`, `mg2_in_mspin_iso` | an isomorphism of sheaves; Lean says bijective on the sections over the base field, as for `stab_msl_iso`. For `msl_in_mspin_iso` and `msp_in_mspin_iso` the sheaves are proved isomorphic too (`isPiEquivalence_motSLInSpinMap`, `isPiEquivalence_motSpFourSpin`) |

**The text says that an extension does not split, Lean says only that the group is an extension**, as the value in the data does: `mexc_e6_pi5_low`, `mexc_f4_pi4_low`, `s_p_2_first_stem_low`, `msl_second_unstable_{wm2,low}_{even_not_8,5_mod_8}` (the first three found on 2026-12-27
when they got their statements; the other extensions of the atlas were not gone through). A faithful statement needs "no exact sequence with these ends and this middle has a section".

**ko, ku and the $K(1)$-local sphere, the stable $J$, and single symbols** (packages 9 to 11 of `lean-missing-statements.md`, 2026-12-29).

| Items | What Lean leaves out | A faithful statement needs |
|---|---|---|
| `spectra_connective` | tmf | the spectrum tmf |
| `complexification_twice` | that the image is all of $2\pi_{8j+4}(\mathrm{ku})$ | can be said now: the image has index 2; the property `image_in` of a map rule only means "lies in" |
| `k1_free_degrees` | the primes $p\geq11$ | can be said now, as a family over $p$; a table has single cells |
| `unit_ko_mu`, `unit_ku_zero_stem`, `complexification_iso` | that the map is zero in the other degrees | can be said now, as further map rules |
| `unit_ku_zero_stem`, `unit_k1_{3,5,7}_zero_stem` | that the map is a homomorphism of unital rings | the products on these spectra |
| `unit_k1_2_low` | that $\eta$ is not zero in $\pi_1(\mathrm{KO})$ | the map $L_{K(1)}\mathbb{S}\to\mathrm{KO}^\wedge_2$ |
| `unit_k1_{3,5,7}_onto` | that the $p$-primary image of $J$ is mapped isomorphically | can be said now, with `JSuspension.stableJHom` |
| `j_so_injective`, `j_stable_injective` | that the image is a direct summand | can be said now: a homomorphism back |
| `ormsby_padic_stem_minus_two` | that the group is cyclic of order $w_{m+1}$ | can be said now, with the term for the residue field of `ormsby_padic_hz_quotient`; the value in the data is $H^{2,m+2}$ |
| `rondigs_eta_periodic_char2` | the ring $W[\eta^{\pm1},\tilde\alpha,\sigma]/(\sigma^2)$ and its generators | the product on the η-periodic stems |
| `msl_third_unstable_low_*` (4) | which sheaf $\mathbf{K}^{\mathrm{low}}$ is, and that the extensions do not split | the weight filtration of $K$-theory as sheaves |
| `bgi_iso`, `gheorghe_isaksen_tau_local_betti` | that the range is sharp | that the map is not an isomorphism at the named degrees; for Gheorghe–Isaksen also the classes $P^kh_1^4$ |
| `gheorghe_isaksen_tau_local_betti`, `stahn_tau_local_betti_*` (3) | that multiplication by $\tau$ is an isomorphism on the region | $\tau$ as a class of $\pi_{0,-1}$ of the completed sphere, and its product with the homotopy groups |

**The items with the sheaves $\mathbf{H}^{s,w}$ of motivic cohomology** (package 7 of `lean-missing-statements.md`, 2026-12-28). All 114 statements mean their item only through Suslin's theorem that Grayson's complexes are
Suslin–Voevodsky's (`lean/DEFINITIONS.md` §3); this is said here and in SPEC, not at each item. Besides, 44 entries and families and one table have texts that say more than Lean, and carry a note: that extensions do not split (as above); that $\mathbf{H}^{s,w}$, $s\le0$, is
uniquely divisible, or divisible; that a Whitehead square generates a layer (`pi_5_s_6_3_weight_{0,1}`); that a projection is the stabilization map (`mspin_second_unstable_even_rank_*_low`); that the isomorphisms come from one map
(`mexc_e_low_degrees`); that the sheaf is the first stem of $\mathrm{kq}$ (`mexc_e7_pi6_low`); that the injection is the kernel of the unit map (`rso_second_stem_kernel`); what $H^{1,2}(\mathbb{F}_q)$ is (`ormsby_ostvaer_finite_field_first_stem`). Both can be said now: uniquely divisible as "multiplication by $n$ is an isomorphism" for all $n\ge1$, divisible as "is an epimorphism".

**The statement is a bound, and the text has more** (two or more alternatives for the $2$-primary part): `classical_stable_pi_{70,71,82,83,84,85,86,87,90}_iwx`, and, with the order in Lean, `classical_stable_pi_{95,98,101}_two_primary_order`
(four, two and two groups; the alternatives can be stated now, but the data have them only in words).

**The same shape, nothing missing**: `imw_s2_s3_nonvanishing`, `imw_s2_s3_contains_z3`, `imw_s2_s3_contains_z15`, `mahowald_image_of_j_nonvanishing` (they claim no more than
that the groups are nonzero or contain $\mathbb{Z}/n$).

**Motivic spectra** (2026-12-30): the statement gives the group, the text also names generators (`kq_c_free`, `kq_c_eta_tau`, `kq_c_eta_towers`, `kgl_c_even`, `kgl_c_even_negative`) or the maps that give the isomorphism (`kq_zero_line`, `kq_witt_shift`).

## 3. The note on the page

Built on 2026-12-27 on Konrad's word: the field `lean_weaker` (SPEC §8.3), set on all items of §2 and on those with the same shapes that were found with it, and `tests/test_lean_weaker.py`. None of the statements is proved today (`lean/proved.txt`).

What is left, the faithful statements themselves, in this order: $\theta_5$ and the $2$-primary parts, which need no new notion; then the items about the image of $J$ (38 statements), for which
`JSuspension.stableJHom` is there. `scripts/atlas/lean_maps.py` still refuses the map rules of `stable_j_homomorphism` with the reason "has no Lean
definition yet"; that is to be looked at in the same step.
