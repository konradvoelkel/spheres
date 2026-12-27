# The data

`atlas.yaml` is the one source of the site and of the Lean statements; its format is in [`SPEC.md`](../SPEC.md) §2 and §13, how to change it in
[`CONTRIBUTING.md`](../CONTRIBUTING.md). `ext/` has the tables of Ext and of the stems ([`ext/README.md`](ext/README.md)).

Every item cites its own sources. This page says, for the tables where it is not obvious, which work stands behind which part. A bare § is a section of `SPEC.md`.

## Rationalized values (SPEC §13.20)

- **Data**: Déglise–Fasel–Khan–Jin's rational stems (motivic stable); Serre's groups on both classical atlases, $\mathbb{Q}$ at $\pi_n(S^n)$ and, for $n$ even, $\pi_{2n-1}(S^n)$,
  $0$ elsewhere (`serre_rational_*`). So every classical cell has a value in the ℚ view, and W068 checks every integral value against Serre.

## Completion at η, and base rules (SPEC §13.29)

- **Data.** `bbx_alg_closed_char0_from_c` ($\mathbb{C}\to$ algebraically closed fields of characteristic $0$, 2-complete; Bachmann–Burklund–Xu, Theorem 8.3, with Hu–Kriz–Ormsby, and the proof of Wilson–Østvær's Lemma 6.4),
  `bbx_alg_closed_eta_from_c` ($\mathbb{C}\to$ algebraically closed fields of characteristic $\neq2$, $(2,\eta)$-complete) and `wo_alg_closed_char_p_from_c` ($\mathbb{C}\to$ algebraically closed fields of characteristic $p>2$,
  2-complete for $s\geq w\geq0$; Wilson–Østvær, Theorem 6.6). None at an odd prime: the atlas holds no $\ell$-complete values over $\mathbb{C}$ for odd $\ell$ that are not already stated over every perfect field.

## The groups acting on spheres (SPEC §13.34)

- **Beyond the stable range.** $\pi_{2n}$ to $\pi_{2n+6}$ of $\operatorname{SU}(n)$ and $\pi_{4n+2}$ to $\pi_{4n+8}$ of $\operatorname{Sp}(n)$ are families in $n$, with orders in `factorial` and `gcd24` (§2.3); the last of them after Mimura's
  survey (Handbook of Algebraic Topology, 1995, p. 971), which states them without proof. For $\operatorname{Sp}(n)$, $\pi_{4n+2}$ to $\pi_{4n+4}$ come from Harris (1963) and Mimura and Toda (1964), who also compute $\operatorname{Sp}(3)$ to degree 23 and $\operatorname{Sp}(4)$ to degree 24. Kervaire's groups $\pi_{n+r}(\operatorname{SO}(n))$, periodic in $n$ modulo 8, are written out as cells. The next groups, to $\pi_{2n+9}$ of $\operatorname{SU}(n)$ and $\pi_{4n+16}$ of $\operatorname{Sp}(n)$, are cells after Lundell's tables (1992), whose formulas in $n$ `tests/test_lundell_tables.py` evaluates. Where two sources have a cell, the earlier table has it and cites the later one as confirmation.

## The exceptional groups (SPEC §13.37)

- **Values.** Mimura (1967) to degree 22 for $G_2$ and 21 for $F_4$; degree 23 settles his two open extensions, for $G_2$ by Miyauchi–Mukai–Ohara, for $F_4$ by an argument of the atlas's own, written out in `f4_degree_23`; $\pi_{22}(F_4)$ after Kachi–Mimura (1999).
  $E_6$, $E_7$, $E_8$ at the prime 2 after Kachi (1968), $i\le22$, $25$, $28$, with $E_7$ in degree 23 after his Proposition 4.4 (his table has a misprint, erratum `kachi_1968_e7_degree_23`); the primes from 5 on in §13.41. Put together, the parts give the integral groups of $E_6$ to degree 22, $E_7$ to 25 and $E_8$ to 28 (`e6_`, `e7_`, `e8_integral_from_primary_parts`).

## Primes inverted: the bases `p_geq_5`, `p_geq_7` and `p_geq_11` (SPEC §13.41)

- **Data.** `mimura_toda_1970_p_geq_5` ($F_4$, $E_6$; every row recomputed from the factors of Table 1) and `mimura_toda_1970_p_geq_11` ($E_7$, $E_8$, without degree 74 of $E_8$: erratum `mimura_toda_1970_table_6_e8_degree_74`). $E_7$ and $E_8$ are not quasi $p$-regular at 5 and 7. There the splittings of Mimura–Nishida–Toda (1977) into factors of $\operatorname{SU}(n)$ give `mimura_nishida_toda_1977_e7_p_geq_5` and, on the base `p_geq_7`, `mimura_nishida_toda_1977_e8_p_geq_7`; the homology of $E_8$ has torsion at 5, so it has no value on `p_geq_5`.

## The unstable groups: generators (SPEC §13.53)

- **At 2** (base `two_primary`), on $S^2$ to the first stable sphere $S^{k+2}$:

  | Table | After |
  |---|---|
  | `unstable_elements_stems_1_to_7`, `unstable_elements_stems_8_to_13`, `unstable_elements_stems_14_to_19` | Toda, Chapters V to VII, X and XII; where he leaves a relation or the single summands open, Mimura and Toda (1963) for $\kappa_7$ and Yang, Hirato, Lee, Miyauchi, Mukai and Ohara (2026, Tables A.2.1 and B.1.9) for the rest |
  | `unstable_elements_stems_20_to_22` | stem 20 Mimura and Toda (1963), 21 and 22 Mimura (1965) |
  | `unstable_elements_stems_23_to_24` | Mimura, Mori and Oda (1975), with relations of Oda (1979) |
  | `unstable_elements_stems_25_and_26`, `unstable_elements_stems_27_and_28`, `unstable_elements_stems_29_and_30`, `unstable_elements_stem_31` | Oda (1979), compared with Yang et al. (2026); in stem 31 the two groups he left open after Inoue and Mukai (2012) |
  | `unstable_elements_stem_32` | Oda for $n\leq8$, Miyauchi and Mukai (2017) from $n=9$ on |
  | `unstable_elements_stem_33_low_spheres` | to $S^9$ only, where the groups are known with their generators; without the suspensions out of $S^9$ (the page says "not listed") |

- **At odd primes** (base `integral`, completed at the prime, so that E098 compares them with the values): `unstable_elements_3_primary_stems_1_to_19` after Toda's Chapter XIII, even spheres by his splitting (13.1), with the Whitehead products as names; five groups of order 3 on odd spheres
  have no named generator there and have the names $\alpha^*_4$, $\alpha^*_5$ of Toda (2003). `unstable_elements_3_primary_stems_20_to_32` and `unstable_elements_3_primary_stems_33_to_45` after the diagrams of Toda (2003). `unstable_elements_5_primary_stems_1_to_42` and its siblings for 7, 11, 13, 17 and 19 after Toda (1965). A class without a
  name in the source that he describes as an image of $P$ is called $P(Q^m(\xi))$, and the test compares its degree with $m$ and $\xi$. Multiples and double suspensions are known up to a unit; the generators are chosen so that they hold exactly.
- **At 3 in the stems 46 to 79**: `unstable_elements_3_primary_stems_46_to_55`, `unstable_elements_3_primary_stems_56_to_70` and `unstable_elements_3_primary_stems_71_to_79` after Theorems 5.4 to 6.4 of Toda (2003). In the stems 58, 62, 66, 70, 74 and 78 the classes of his diagrams stand
  beside the unstable alpha family and are fixed up to multiples of its elements of order 3. Six labels misprinted in the diagrams are in the erratum `toda_2003_labels_of_classes`.
- **At 3 in the stems 80 to 92**: `unstable_elements_3_primary_stems_80_to_92`, only the spheres in the stable range at 3, $S^n$ with $k<2n$ for $n$ odd and $k<2(n-1)$ for $n$ even. The generators are those of the stable stems, after Table A3.4 of Ravenel (2003), and Whitehead products with elements of
  lower stems. No source we know lists them; the table is our conclusion from Theorem 2.1 of Toda (2003) and his splitting of 1962.
