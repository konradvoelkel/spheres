# Plan: Lean statements for the items that have none

Counted from the generator on 2026-12-27: 7715 items have a statement, 706 have none. Eleven packages give 500 of them one; 206 stay without, for the reasons at the end.
The current list with a reason for each item is in `build/lean.json` under `skipped`, and on the site under "Lean → Statements".

The order puts first what gives many statements for little new theory. A package is finished when its definitions are complete (no `sorry`, no axiom, no placeholder), when small lemmas about them are proved, when a reader who has not seen our reasoning has compared them with the sources, and when the generated statements say what the entries say. The statements themselves may stay `sorry`.

Package 2 needs even less theory than package 1. It comes second because almost all of its items have an open value: the site counts them apart from the missing statements.

| | Package | Items | New theory | Size | Risk |
|---|---|---|---|---|---|
| 1 | Split $F_4$, $E_6$, $E_7$, $E_8$ | 64 | none: TauCeti has the Chevalley groups | done | |
| 2 | Known orders, and other renderings | 182 | none | small | low |
| 3 | Maps between split groups | 10 | small | medium | low |
| 4 | Complex realization of split groups | 8 | medium | medium | medium |
| 5 | Groups with an involution | 27 | medium | large | medium |
| 6 | Cokernel sheaves of the first unstable groups | 14 | medium | medium | medium |
| 7 | Motivic cohomology sheaves | 108 | large | very large | high |
| 8 | $K^{\mathrm{ind}}$ and its relatives | 30 | medium, after 7 for four items | medium | high |
| 9 | $KO$, $KU$ and the $K(1)$-local sphere | 35 | large | large | medium |
| 10 | Maps after completion, and the stable $J$ | 16 | medium | large | high |
| 11 | Single symbols | 6 | with named hypotheses | small | medium |
| | Stay without a statement | 206 | | | |

Only these depend on each other: 4 uses the groups of 1 and some maps of 3; the four `Klow` items of 8 use 7; `ormsby_padic_stem_minus_two` in 11 uses 7. Everything else can be done in another order.

## The packages

### 1. Split $F_4$, $E_6$, $E_7$, $E_8$ (64): done

Built on 2026-12-27: `lean/AtlasOfSpheres/Theory/Motivic/MotivicExceptional.lean`, which says what is proved and what is not; `Interface/MotivicGroups.lean`. The generator now counts 7779 statements and 642 items without one, 177 of these with an open value.
Another 17 items about split exceptional groups also need a symbol or a map of the packages 3, 4, 6, 7 or 8.

### 2. Known orders, and other renderings (182)

- **Orders (171):** the 2-primary group has order $2^e$, or an order between two powers of 2 (`baer_orders_stems_33_50`, `exact_orders_stems_34_50`, `baer_orders_narrowed_stems_36_50`, `classical_stable_pi_95/101/105_two_primary_order`). The generator does not read `bounds.order`. To state: the cardinality of $G\otimes\mathbb{Z}_{(2)}$, with finiteness, since `Nat.card` of an infinite type is 0. The group stays open; the statement claims only the order.
- **Direct sums of homotopy sheaves (4):** `hopf_split_s_4_2`, `hopf_split_s_8_4`, `mspin_4_splitting`, `mspin_8_splitting`. For the last two the degrees 0 and 1 must be read as sheaves of sets and of groups.
- **$K^{MW}_n/12h$ (3):** `s_p_2_first_stem_*`; the cokernel of the multiplication by $12h$.
- **Bounds (3):** `pi1_s1_gm_contractions_open`, `pi1_s1_gm_odd_contractions` (an epimorphism from a sheaf of groups), `abh_s2_first_stem_char0` (an extension inside a bound).
- **`c2_fixed_points_split_below_target` (1):** the map is a homomorphism only for $a-b\ge1$; the lowest degree has to be stated for pointed sets.
- **How to see that it is right:** for a group that is in the atlas with its value, the order statement follows from the value (a lemma); $12h$ maps to 24 under the rank.

### 3. Maps between split groups (10)

- **Items:** `stab_mspin_iso`, `stab_mspin_edge`, `stab_mspin_pi2`, `eval_msl_2_iso`, `eval_msp_2_iso`, `eval_mspin_split`, `msl_in_mspin_iso`, `msp_in_mspin_iso`, `mg2_in_mspin_iso`, `mg2_in_mspin_onto`.
- **Missing:** the stable split $\operatorname{Spin}$ as a colimit; the exceptional isomorphisms $SL_2\cong\operatorname{Spin}_3$, $Sp_4\cong\operatorname{Spin}_5$, $SL_4\cong\operatorname{Spin}_6$; $G_2\to\operatorname{Spin}_7$; the evaluations at a vector; and in the generator the maps out of sheaves of sets.
- **How to see that it is right:** the maps are group homomorphisms, natural in the ring, and composed with $\operatorname{Spin}_n\to SO_n$ they are the known representations.

### 4. Complex realization of split groups (8)

- **Items:** `sl_unstable_betti_divisible`, `sp_unstable_betti_divisible`, `g2_unstable_betti_divisible`, `spin_7_8_unstable_betti_divisible`, `s_3_2_unstable_betti_divisible`, `complex_msl_iso`, `complex_msp_iso`, `complex_mexc_g2_iso`.
- **Missing:** the realization of a homotopy class with values in $G(\mathbb{C})$, and the equivalence of $G(\mathbb{C})$ with the compact group.
- **Risk:** that the compact group is a deformation retract is a theorem (the polar decomposition). For $SL_n$ and $Sp_{2n}$ it can be proved; for $\operatorname{Spin}$ and $G_2$ the statement should go to $G(\mathbb{C})$ itself, or carry the retraction as a named hypothesis.
- **How to see that it is right:** on $SL_2$ it agrees with the realization of $S^{3,2}$, which exists.

### 5. Groups with an involution (27)

- **Items:** the 21 of `c2_spin` and `c2_exceptional`, `stab_c2su_*` and `stab_c2sp_*` (4), `c2su_in_c2spin_iso`, `c2sp_in_c2spin_iso`.
- **Missing:** the involution of the split form on the compact $\operatorname{Spin}(n)$, $G_2$, $F_4$, $E_6$, $E_7$, $E_8$, and the stable groups as colimits. The compact groups and `GroupInvolution` exist. The stable $SU$ and $Sp$ are the easy start.
- **How to see that it is right:** for $\operatorname{Spin}(n)$ it lies over conjugation by a diagonal matrix with $\lfloor n/2\rfloor$ signs $-1$; for the others the dimension of the fixed Lie algebra is 6, 24, 36, 63, 120, which alone picks out the split form.
- **Risk:** for $E_6$ to $E_8$ that count is a calculation in large matrices.

### 6. Cokernel sheaves of the first unstable groups (14)

- **Items:** those with `SAF`, `SAFc`, `TAF`, `TAFc`, `Tprimec`, `DWendt`, `DWendtc`, `DWendtp`, `DWendtpc` and `CokUnitGW44`, and `pi1_s1_gm_even`, `pi1_s1_gm_odd` (`Pdu`).
- **Missing:** cokernels of named maps, and their contractions. The maps of Asok–Fasel are Chern classes from $K$-theory sheaves; `CokUnitGW44` needs the unit $K^{MW}_4\to GW^4_4$; the ones for $\operatorname{Spin}$ need boundary maps of fibre sequences. `Pdu` is the free strongly $\mathbb{A}^1$-invariant sheaf of groups on $\mathbb{G}_m^{\wedge n}$, to be stated by its universal property.
- **Risk:** a cokernel "of the map" is the wrong sheaf if the map is another one. Where the source only proves an exact sequence, state the exact sequence.

### 7. Motivic cohomology sheaves (108)

- **Items:** `Hsheaf` (54), `Hsheaf5` (44), `Hsheaf3` (8), and the two items with `Hmot`.
- **Missing:** the sheaves $\mathcal{H}^{s,w}$ with coefficients $\mathbb{Z}$, $\mathbb{Z}/3$, $\mathbb{Z}/5$. Two honest definitions: Suslin–Voevodsky's complexes $\mathbb{Z}(w)$ from finite correspondences, which neither mathlib nor TauCeti has; or Bloch's cubical higher Chow groups, for which TauCeti has cycles, faces, degeneracies and flat pullback. The second is much nearer but is functorial only for flat maps, so it would give sheaves on smooth schemes with flat morphisms, as for our $K^M$.
- **Not allowed:** to define them as slices, as homotopy of a spectrum, or by étale cohomology. Each of these hides a theorem (Levine, Voevodsky, Beilinson–Lichtenbaum).
- **How to see that it is right:** $\mathcal{H}^{0,0}=\mathbb{Z}$, $\mathcal{H}^{s,0}=0$ for $s\ne0$, $\mathcal{H}^{1,1}=\mathbb{G}_m$, $\mathcal{H}^{s,w}=0$ for $s>w$, and $\mathcal{H}^{w,w}(F)=K^M_w(F)$ on fields.
- **First step:** a note that compares both ways, for Konrad to decide.

### 8. $K^{\mathrm{ind}}$ and its relatives (30)

- **Items:** 26 with `Kind`, the cokernel of $K^M_n\to K^Q_n$; four with `Klow`.
- **Missing:** the map from Milnor to Quillen $K$-theory, so products on our $K$-theory of rings, or at least the products of units. `Klow` also needs pieces of the motivic spectral sequence and so package 7.
- **How to see that it is right:** the map is an isomorphism for $n=0,1$ and sends $\{a,b\}$ to the known Steinberg symbol for $n=2$.
- **Risk:** to define the map only by its values on symbols hides that it respects the Steinberg relation, which has to be proved.

### 9. $KO$, $KU$ and the $K(1)$-local sphere (35)

- **Items:** `ko_*`, `ku_*`, `complexification_*`, `spectra_connective`, `k1_*` and the maps `unit_ko_*`, `unit_ku_*`, `unit_k1_*`.
- **Missing:** the spectra. TauCeti has symmetric spectra, Ω-spectra and topological $K$-theory of compact spaces, but no spectrum $KO$. The groups can be defined without one: $\pi_k(ko)=\widetilde{KO}(S^k)$ for $k\ge0$. The $K(1)$-local sphere is the fibre of $\psi^g-1$ on $KO_2$ or $KU_p$; that this fibre is the localization is a theorem and would have to be a named hypothesis. The unit maps can be given by the $e$- and $d$-invariants or by a ring spectrum; the second is honest.
- **How to see that it is right:** $\pi_0$ and $\pi_1$ by hand, and the Bott map.

### 10. Maps after completion, and the stable $J$ (16)

- **Items:** `dugger_isaksen_*`, `heller_ormsby_p_complete_*`, `bgi_*`, `stahn_tau_local_betti_*`, `gheorghe_isaksen_tau_local_betti` (14); `j_so_injective`, `j_so_surjective`.
- **Missing:** a map between completions that exist on both sides, and $\tau$ for the four τ-local ones. For $J$, only the place of `JStableHom.lean` in the generated statements.
- **Risk:** completion is not a tensor product in general. The sphere has to be completed, not its homotopy groups.

### 11. Single symbols (6)

- `rondigs_spec_z_first_stem`, `rondigs_char2_first_stem` (`pi_kq` where 2 is not invertible), `dfjk_rational_stems_fields` (`KadamsQ`), `dfjk_rational_stems_spec_z`, `rondigs_eta_periodic_char2` (the sheaf $W$ in characteristic 2), `ormsby_padic_stem_minus_two`.
- The way is decision 24: the theorem that the definition would hide becomes a named hypothesis of the statement.

## What stays without a statement (206)

- **Topological modular forms (199):** `tmf_integral` (192 cells), `tmf_two_primary`, `tmf_three_primary`, `unit_tmf_*` (4), `tmf_to_ko_onto`. The definition of $tmf$ rests on the theorem of Goerss, Hopkins and Miller. To name a spectrum "tmf" without that construction would be a placeholder.
- **Open values (4):** `spec_z_pi_3_2_of_s_3_2`, `pi1_s1_gm_open`, `yang_2026_so_28_n11`, `abh_s3_first_stem_desuspends`. The entry gives no value and no bound in its data; what is known is in the prose.
- **`afh_rational_*` (2):** a localization of a sheaf that is not abelian (decision 36).
- **`spin9_f4_iso` (1):** needs the stabilizer of a point of $\mathbb{OP}^2$ as $\operatorname{Spin}(9)$: several thousand lines for one item.
