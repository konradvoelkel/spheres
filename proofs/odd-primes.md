# The odd primes 3 to 23: the same computation as at 2?

> 2026-12-23. The question is Konrad's. §1 answers it, §2 is the program and its checks at 3 and 5, §3 says what these two primes give the atlas,
> §6 is about all primes to 23. **Built** (Konrad, 2026-12-23): the tables and the pages `/ext/odd/` (SPEC §6.3). Nothing has entered
> `data/atlas.yaml`; the program is [`oddnov`](https://github.com/konradvoelkel/oddnov), a small separate one, public since 2026-12-23. Open: §5.

How sure each statement is: **read** = read at the locator; **measured** = computed on 2026-12-23; **ours** = an argument of this note, refereed by nobody.

## 1. Does it make sense?

**Yes, but it is a different and smaller task.** Three programs at 2 become one at odd $p$, the Adams spectral sequence has no motivic part worth computing, and at $p=3$ others have
computed the same $E_2$ term before. What is left to do is the Adams–Novikov differentials, which no program of this kind computes.

| Expected | Found |
|---|---|
| Over ℂ the motivic dual Steenrod algebra is the classical one ⊗ $\mathbb F_p[\tau]$, and Ext is $\mathbb F_p[\tau]$-free | Right (read: Wang–Zhang, arXiv 2305.12630v1, Propositions 2.1 and 2.3, p. 4–5). So `cmot` has no counterpart. The weight is $(t-k)/2$, with $k$ the number of $\tau_i$ (Lemma 3.4) |
| The Cartan–Eilenberg spectral sequence collapses by that grading | Right (read: Ravenel, *Complex Cobordism*, 2nd ed., Theorem 4.4.3 (d) and proof, pp. 129–130), without extensions |
| So the Adams $E_2$ and the algebraic Novikov $E_2$ are the same groups | Right (read: Ravenel, Theorem 4.4.4, p. 130; his $E_1$ is the $E_2$ here) |
| The algebraic Novikov spectral sequence is the motivic Adams spectral sequence of the cofibre of τ | Right at every prime (read: Gheorghe–Wang–Xu, arXiv 1809.09290v3, Theorem 1.17) |
| The Adams–Novikov spectral sequence is sparse, the first differential is $d_{2p-1}$ | Right (read: Ravenel, Proposition 4.4.2, p. 128): $r\equiv1$ mod $2p-2$, so $d_5,d_9,\dots$ at 3 and $d_9,d_{17},\dots$ at 5 |
| Ravenel's tables: $p=3$ to stem 108, $p=5$ to 1000 | Right for the tables A3.4 and A3.5 (pp. 369–370 ff.). His Theorem 7.5.3 for $p=3$ ends at 106, and he calls that range not new (p. 225) |
| $p=3$ could give new information, $p=5$ is mainly a check | **Only in part.** The $E_2$ term at 3 is computed to stem 158: Belmont and Wang, with Wang's program changed to $p=3$ (`ebelmont/ANSS_data`; Belmont–Shimomura, arXiv 2109.01059v2, §3). Not new, then, but a blind check for us |

**What does not carry over from 2.** At 2 the cofibre of τ says much about the sphere, because Ext over ℂ has τ-torsion and the Adams differentials are rich. At odd $p$ Ext is
τ-free, and Adams and algebraic Novikov differentials agree only in a range (read: Wang–Zhang, Theorem 1.5, with $s<2p-2$, $r+k\le2p-2$). Beyond it the Adams spectral sequence contains
the Adams–Novikov differentials as well: for $p\ge5$, $d_{2p-1}(b_n)=h_0b_{n-1}^p$ is not zero although the algebraic one is (read: Wang–Zhang, (1.3), (1.4)). Ravenel puts it more
strongly: at odd primes the Adams $E_2$ sheds no light on the Adams–Novikov spectral sequence (p. 128).

**What forces Adams–Novikov differentials.**

- Toda: $d_{2p-1}(\beta_{p/p})=a\,\alpha_1\beta_1^p$, $a\ne0$ (read: Ravenel, Theorem 4.4.22, p. 137), because $\alpha_1x^p=0$ for $x$ of order $p$. It follows that $\beta_1^{p^2-p+1}=0$ (p. 137 f.). At 3 already $\beta_1^6=0$, by $d_9(\alpha_1\beta_4)=\beta_1^6$ (p. 280).
- Linearity: $\alpha_1$, $\beta_1$, $\beta_2$, $\beta_5$, $\beta_{6/3}$ and others are permanent, and $d_r(mx)=m\,d_r(x)$. One differential gives whole $\beta_1$-towers of them.
- Relations in Ext: two factorizations of the same class compare differentials, up to a unit.
- Sparseness and filtration. Line 1 is the image of $J$ and survives.

**What does not.** Which of several classes supports a differential, survival of a class in low filtration, hidden extensions by $p$, and new families need Toda brackets, tmf or finite complexes. Without them
$E_2$ minus the known differentials is **only an upper bound**.

**Newer than Ravenel at 3, beyond stem 108:** $\beta_{9/j}$ for $j\le8$ survives (Belmont–Shimomura, Theorem 5.1, already in the atlas), three differentials near stem 143 (their Lemma 3.5), products with
$\beta_1$ in 144-periodic families (Davies, arXiv 2511.02324v2; read in part) and a class in stem 153 (Wan, arXiv 2611.26621v3; read in part). No odd-primary Ext tables of Nassau were found; his page of charts could not be opened.

## 2. The prototype

**A separate program, not a parameter of `algnov`.** The generators sit in degrees 1, 4, 13, 40 (units of $2p-2$) instead of 1, 3, 7, 15, 31, 63, so matrices are small and none of the machinery of `algnov` for size
(threads, blocks, bits) is needed. There are no signs: everything is in even degrees. The method is that of `algnov`: integers modulo $p^R$ in the coordinates of the logarithm, filtration by powers of $I$.

One simplification (ours): in these coordinates the matrix of the differential in degree $t$ modulo $p$ *is* the matrix of the resolution over $P=BP_*BP/I$. So the minimal resolution, its lift and the
differentials come out of one pass, degree by degree, and no Milnor product is computed. About 1,050 lines of Rust without dependencies.

It computes: $E_2$ and all differentials of the algebraic Novikov spectral sequence, the groups $\mathrm{Ext}_{BP_*BP}$ (the Adams–Novikov $E_2$), and products by $p$ and by any permanent class.

| Check | Result (measured) |
|---|---|
| Ranks of the Adams $E_2$ against `sseq`, an independent program | $p=3$, stem ≤ 120, filtration ≤ 45: 5,520 bidegrees; $p=5$, stem ≤ 200, filtration ≤ 40: 8,200; no difference |
| $p=3$ against Belmont–Wang, classes and differentials; compared after our run | no difference below filtration 38, where their run was cut off, in all their degrees (stem + $s$ ≤ 184) |
| $dd=0$, chain maps, values in $BP_*$, line 1 = image of $J$ | asserted in every run |
| Groups in two ways, from the classes and from elementary divisors | equal wherever the digits allow both |
| Other precision ($3^{24}$ for $3^{35}$, $5^{18}$ for $5^{24}$) | same output |

**From $E_2$ to the stems.** A script takes *published* differentials, multiplies them by the permanent classes, and checks that each is well defined. It finds none itself.

- $p=3$: eight published differentials leave exactly the length of coker $J$ of Ravenel's Table A3.4 in **every stem from 1 to 108 but 107**. Four of them, of the stems 34, 57, 58 and 61, suffice to stem 87.
- $p=5$: five differentials leave exactly his Table A3.5 in **every stem from 1 to 404**.
- With the image of $J$, the values of the atlas agree in all 103 stems (to 106) and 123 stems (to 126) that it has.

This is a test of $E_2$ and of the products, not a new proof of the differentials: some were first inferred from the same tables. Their consistency is a real test, though. At $p=5$, 1 of 64 choices of units
is consistent with the products; at $p=3$ the sign of $d_5(x_{96})$ is forced by that of $d_5(\eta_3)$.

**Stem 107 at $p=3$.** Table A3.4 (p. 369, read on the page image) lists two elements of order 3, $\gamma_2\beta_2$ and $\beta_2x_{81}$. Both have filtration at least 5. $E_2$ has $\mathbb Z/3$ in filtration 5, one in 13 and one in 17
(Belmont–Wang's data have the same one class in filtration 5). The class in 13 is $\beta_1^5\eta_1$ ($\eta_1$ in stem 57, Theorem 7.5.3), and $d_5$ of it is $\beta_1^8\beta_2\neq0$; the class in 17 is $\alpha_1\beta_1^7\beta_{3/3}=\pm d_5(\beta_1^5\beta_4)$.
So **coker $J$ at 3 in stem 107 has order at most 3**, and the two elements of the table are dependent (ours; it rests on $d_5(\eta_1)$ and $d_5(\beta_4)$, Ravenel p. 280, and on the computed products).
The class $c$ in filtration 5 is, up to a unit, $\beta_2g$ for a class $g$ of stem 81, filtration 3: in the computation `oddnov 3 29 0 26.2` read with `stems.py`, $c$ is `v3^1.[5;15;0]`, $g$ is `v3^1.[3;8;0]`, $\beta_2$ is `[2;7;0]` and $\beta_2g=7c$. Both factors are permanent: the only possible target of a $d_5$ on $g$, the class `[8;22;0]` in $(80,8)$, supports a $d_5$ itself into $(79,13)$, `[13;23;0]`, and $\beta_1^8$ is gone after $d_9$. Nothing can hit $c$ (a source would have filtration 0). So the order is 3. Theorem 7.5.3 ends before this stem. Wan uses the order $3^2$ from the table to conclude that the class in filtration 13
survives (v3, p. 10 f.); that step does not hold. The later steps use of it only that $c$ survives with a representative of order 3, which holds (`ravenel_2003_table_a3_4_stem_107` and the correction to Wan's Lemma 5.1).
A second reading (2026-12-30) confirmed the argument with a resolution of its own; the correction is entered (`ravenel_2003_table_a3_4_stem_107`).

**Stem 101.** Table A3.4 has two elements of order 3, Theorem 7.5.3 leaves one of them out. The computation leaves $(\mathbb Z/3)^2$ there, all in filtration 7, and 3 in stem 100. Nakamura (1975, Table B) has $(\mathbb Z/3)^2$ too, and the atlas enters it from there.

## 3. What it gives the atlas

| Stems | $p=3$ | $p=5$ |
|---|---|---|
| Reproduced | 1–106, 108 | 1–404 |
| Corrected | 107 | – |
| Upper bound where the atlas has nothing | 101, 107, 108 and from 109 on; to 158 below | from 127 on; Ravenel has the groups to 1000 |
| Actual groups need | the differentials beyond 108 and extensions | transcription of Table A3.5, with this as a check |

Upper bounds at $p=3$: the length of coker $J$ (the exponent of 3 in its order), after the published differentials to stem 108 and their multiples. The image of $J$ is to be added in the stems $4t-1$. The three differentials of Belmont–Shimomura near stem 143 are not used.

| | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| 100 | | | | | | | | | | 3 |
| 110 | 2 | 2 | 3 | 1 | 1 | 1 | 2 | 3 | 2 | 3 |
| 120 | 2 | 2 | 4 | 1 | **0** | 1 | 2 | 2 | 1 | 4 |
| 130 | 4 | 1 | 3 | 3 | 1 | **0** | 1 | 2 | 3 | 1 |
| 140 | 2 | 4 | 2 | 2 | 2 | 1 | 2 | 1 | 1 | 2 |
| 150 | 1 | 2 | 2 | 4 | 2 | **0** | 3 | 2 | **0** | |

Settled by this, as far as the inputs hold:

- Stems 124 and 158: the 3-primary part is 0. Stems 135 and 155: it is the image of $J$ alone.
- Stem 114: the bound is 3 and $\beta_{9/7}\ne0$ is there (entry `classical_stable_pi_114_three_primary_beta_9_7`), so the 3-primary part is $\mathbb Z/3$.
- Stems 101, 107, 108: orders $3^2$; $3$ beside the image of $J$, $\mathbb Z/81$; $3$. For 107 see §2. That nothing more dies in the other two (added 2026-12-25; it rests on the published differentials of our table):
  in stem 101 both classes have $s=7$. Stem 102 has classes in $s=6$ and 14 only, so nothing hits them. In stem 100 the class in $s=12$ supports a $d_5$ and is no target, and the one in $s=20$, $\beta_1^{10}$, is gone after $d_9$, while a differential
  from $s=7$ to it would be a $d_{13}$. In stem 108 the class has $s=4$, and a source in stem 109 would have $s<0$. In stem 107 the class in $s=13$ supports a $d_5$, and the one in $s=17$ is hit by a $d_5$.

## 4. Proposal (1 and 2 are built, for all primes to 23; 3 is built to stem 126, as far as the grid goes: `three_primary_stems_107_124_settled`, `three_primary_stems_111_126_bounds`; 4 to 6 wait for Konrad)

1. **Tables** in `data/ext/`: `adams-novikov-P.json`, each with groups, products by $\alpha_1$ and $\beta_1$, the published differentials with their sources, and what is left.
   The $E_2$ term at 3 credits Belmont and Wang.
2. **A page** `/ext/odd/`: one chart per prime. One statement at its top: why there is no motivic page at odd primes.
3. **Bounds** for the 3-primary part in the stems 109 to 158, as for the 2-primary part, and the values of §3 with the mark of SPEC §5.6. This is the open item in `TODO.md`.
4. **Table A3.5 to stem 1000** as entries from Ravenel, compared with the program first.
5. **One entry for `/corrections/`**, after a second reading: Theorem 4.4.20 at $p=3$ in its last degree (§6). (Table A3.4, stem 107, is entered.)
6. The program: published beside `algnov`, or a folder there.

## 5. Open

- The differentials at 3 beyond stem 108, one by one, as was done at 2: Belmont–Shimomura's three, the families of Davies, comparison with tmf at 3. This is the actual mathematics, and would sharpen the table of §3.
- Hidden extensions by 3: the bounds are orders, not groups.
- The papers of Davies and Wan were read in part only.
- Older computations: Tangora's at 3 and Oka's were not read. Nakamura (1975) agrees in stem 101, order $3^2$, and in every stem to 103 but 75, where an extension is missing. Aubry (1984) agrees at 5 with §2 to stem 404, and from there to 759 with Ravenel's table but for the stems 724 and 728 and those that have a question mark in Aubry's table (684, 685, 722, 723: whether $\gamma_3$ exists; Ravenel, Theorem 7.6.1, says no). In 583 Ravenel's table has a misprint for 584.
- Which of the points 4 to 6 of §4 to build is Konrad's decision.

## 6. The primes 7 to 23

**Has nobody done this before?** Partly. For $p\ge5$ the groups are published below stem $(3p^2+4p)q$, $q=2p-2$:

- Toda computed the $p$-primary part for stems $\le(p^2+2p)q-4$, Aubry for $p\ge5$ all of it below $(3p^2+4p)q$ (read: the report in Bruner–Rognes, *The Adams Spectral Sequence for Topological Modular Forms*,
  preliminary version, p. 464; and Aubry, Math. Z. 185 (1984), 45–91, p. 46).
- Ravenel has all lines of $E_2$ up to $(p^2+p)q$ in closed form (read: Theorem 4.4.20, p. 134) and $p=5$ to stem 1000.
- A machine table for $p\ge7$ was not found (searches of 2026-12-23). That is no proof that there is none.

So a table is new only beyond $t=3p^2+4p$, and there it gives $E_2$ with its products, not the groups. The pages say at each prime how far each range goes.

**What holds for every odd $p$** and serves as a check at each: line 1 (Ravenel, Theorem 5.2.6 (a)), line 2 (Miller–Ravenel–Wilson, Theorem 2.6), all lines up to $(p^2+p)q$ (Theorem 4.4.20). In that
range the only differentials are Toda's $d_{2p-1}(\beta_{p/p})=a\,\alpha_1\beta_1^p$ and its product with $\beta_1$ (read: pp. 134–137). Beyond it the first differentials that are not multiples of a known one have to come from elsewhere,
so there the order of a group is only bounded by $E_2$.

**Theorem 4.4.20 is wrong at $p=3$ in its last degree.** It lists $\beta_1\beta_{3/2}\ne0$ in stem 48, filtration 4. The computation gives 0, and Ravenel says himself in §7.5 (p. 279 f.) that this product is a coboundary.
At all other degrees and primes the computation agrees with the theorem.

**Precision.** The program works modulo $p^R$ and sees an algebraic Novikov differential $d_r$ only if $R$ is larger than its length. At $p\ge7$ there are differentials of length $p$ from $t=p^2+3p+1$ on. The first version, with one
machine word, had $R<p$ from 17 on and missed them **without any other check failing** but Theorem 2.6. The program now uses several words ($R\ge2p+2$) and stops when two classes are so far apart that a differential
between them would not be seen.

**A second program.** The ranks of the Adams $E_2$ term, that is all classes and all algebraic Novikov differentials counted by place, agree with `sseq` in its Adem basis (measured 2026-12-23; its Milnor
basis stops with an index error at $p\ge7$). Compared, stem and filtration up to: 5: 700, 80; 7: 1530, 60; 11: 3300, 30; 13: 5200, 32; 17: 1700, 45; 19: 2200, 45; 23: 3200, 45. No difference in any place. At 7, 11 and 13 this includes
differentials of length $p$. It says nothing about products and group extensions.

**The algorithm.** With $\eta_R(\ell_1)=\ell_1+t_1$ the differential on $\ell_1^aE$ is $\sum_i\binom ai\ell_1^i\varphi_{a-i}(E)$, so only monomials without $\ell_1$ need the right unit. This and storing boundaries as runs under multiplication by
$v_0=p$ made the program fast enough: $p=23$, $t\le620$ took 35 s and 0.64 GB on one thread, where the first version needed 3.4 GB to $t=600$.

**Ranges** (measured 2026-12-23: 2 threads, at most 4 minutes and 3.5 GB of memory per run; the forecast is a power law through these runs, for an hour and 32 GB):

| $p$ | groups published to stem | table complete to stem | last run | forecast |
|---|---|---|---|---|
| 3 | 108 ($E_2$ to 158) | 231 | 125 s, 1.5 GB | 390 to 420: wrong, see "The prime 3 to stem 321" |
| 5 | 999 | 864 | 138 s, 1.7 GB | 1,250 to 1,350 |
| 7 | 2,099 | 2,176 | 148 s, 2.6 GB | 3,100 |
| 11 | 8,139 | 6,538 | 80 s, 2.2 GB | 10,000 |
| 13 | 13,415 | 10,322 | 127 s, 3.3 GB | 14,900 |
| 17 | 29,919 | 18,298 | 124 s, 3.2 GB | 26,000 |
| 19 | 41,723 | 23,688 | 132 s, 3.2 GB | 34,000 |
| 23 | 73,875 | 35,698 | 125 s, 3.0 GB | 56,000 |

Time grows like $T^7$ to $T^9$, memory like $T^5$ to $T^7$. From 7 on the memory is the limit, and two threads are enough to fill 32 GB in about an hour. So 17, 19 and 23 stay inside the published range either way.
At 3, 5, 7, 11, 13 a longer run would go beyond it. The longer tables were checked as the short ones: lines 1 and 2 and Theorem 4.4.20 in the whole range, `sseq` as above, and equality with the shorter outputs.

**Less memory** (2026-12-23, after the runs above). A product into degree $t$ needs only the degrees $t$, $t-1$ and $t-p$. The program now goes through the degrees once and keeps from older ones only the values that define the
resolution and the two maps. Same output byte for byte in eight cases, about a third of the memory, and the same processor time ($p=11$, $t\le220$: 7.0 and 7.1 s, 190 and 75 MB). So the memory column of the forecast is too
pessimistic; a new one needs measurements on a quiet machine. A further saving, not built: the products by $\alpha_1$ and $\beta_1$ in two runs.

**Longer runs** (2026-12-23, Konrad's stems, with the version of the section above; 2 threads, beside other work). $p=3$: $t\le78$, stem 261, 318 s, 2.1 GB. 5: $t\le137$, stem 1,046, 676 s, 3.6 GB.
11: $t\le416$, stem 8,262, 506 s, 2.9 GB. 17: $t\le670$, stem 21,390, 408 s, 1.3 GB. 19: $t\le765$, stem 27,492, 298 s, 1.1 GB. 23: $t\le965$, stem 42,418, 354 s, 1.3 GB. These are the tables on
the site now, but for 3 (next paragraph; 7 and 13 are those above). All agree with the shorter tables on the common range and pass lines 1 and 2 and Theorem 4.4.20; `sseq` was compared only on the ranges above. The stem bounds are
unchanged (they cover the published ranges only).

**The prime 3 to stem 321** (2026-12-27 and 28, commit `51a534e`, 30 digits, 8 threads, no other long computation running). The table on the site is the run to $t=96$.

| $t\le$ | groups complete to stem | products to stem | time | memory |
|---|---|---|---|---|
| 78 | 261 | 261 | 177 s | 2.6 GB |
| 90 | 301 | 301 | 813 s | 7.0 GB |
| 96 | 321 | 321 | 1,674 s | 13.5 GB |
| 106, stopped | 348 ($t\le104$) | none | 3,369 s | at least 12.9 GB (its last report, at $t=96$) |

- **Checked.** The run to 78 is byte for byte the one behind the earlier table. Each longer run has every line of the shorter ones in their range and no other there (the stopped one without products). Lines 1 and 2 agree with the theorems in every
  degree, Theorem 4.4.20 as far as it goes, to stem 48. No second program was compared beyond stem + s = 184 (Belmont–Wang).
- **Digits.** The run to 106 stopped with "R is too small" after it had written the groups to $t=104$ and before any product. So 30 digits, the most that fit in one machine word, are enough to $t=96$ and too few for a product in the degrees 97 to 104. Longer
  numbers need two words.
- **The forecast was wrong.** It promised stem 390 to 420 in an hour with 32 GB. From $t=78$ to 90 the time grew like $T^{10.6}$ and the memory like $T^{6.9}$, the time faster than the $T^7$ to $T^9$ above. Stem 400 needs $t$ about 120: by these powers 5 hours and about
  60 GB with one word, and more with two. The program cannot save its state and go on; the products by $\alpha_1$ and $\beta_1$ in two runs would save memory. The forecasts for the other primes come from the same kind of fit and may be too good as well.

**Larger primes** (2026-12-23, Konrad asked for 29 to 47). Runs to $t=128$ at 29, 31, 37, 41, 43, 47 take a twentieth of a second each and agree with `check_formulas.py` in every line; they lie far inside
Toda's range ($(p^2+2p)q-4$) and Aubry's ($(3p^2+4p)q$), so nothing is new and nothing is published. At 47 the default $R=2p+2$ needs 9 words, more than the program has; $R=40$ suffices below $t=128$.
The cost to the end of Aubry's range is a guess (on `/ext/odd/#larger`): runs to $t=p^2+2p$ measured at 11 to 29 (at 29: 64 s, 120 MB, one thread), extrapolated in $t$ with the exponents 7 to 8 (time) and
5 to 6.5 (memory) of 17 to 23, beyond 29 in $p$ with 4.7 and 3.2 (measured between 17 and 29); times 1.8 and 0.55 for the products in two runs. It agrees with the forecasts from the longer runs at 17, 19, 23 within their spread.
