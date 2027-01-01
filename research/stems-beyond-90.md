# The stable stems beyond 90: what the atlas's programs would have to compute

> **Plan, revised 2026-12-22 (night).** Decided by Konrad: three stages with files between them (§2), and that the revised plan is handed out as
> jobs (§5). Open for him: §6. Changed against the version of the same evening: the join of the two bases is done (§1); `algnov` does have
> products, by the $h_i$; it reads the stored resolution of `cmot`, not only a table; the top cell of the cofibre says something about the sphere
> too (§4). The rules of the step to the sphere, with their proofs, are in `proofs/tau-multiples.md` §9.

How sure each statement is: **measured** = run on this machine on 2026-12-22; **read** = read at the locator given; **standard** = a known theorem
whose locator is still to be looked up; **ours** = an argument of this plan, checked by nobody.

## 1. Where the atlas stands (measured)

| | Range | Program |
|---|---|---|
| Ext over $A_{\mathbb C}$ at 2: weights, τ-torsion orders, products by $h_0,\dots,h_7$ | stem + filtration ≤ 269 (2026-12-26): over $\mathbb C$ complete to stem 134, classically to 178 | `cmot` |
| Products by any class and threefold Massey products, for the sphere and for $C\tau$, and the maps $i$, $p$ between the two | built; tested to stem + filtration 100 | `cmot_products`, in the fork |
| Adams differentials of $C\tau$, as ranks | stem ≤ 180 | `algnov` |
| The same between named classes, with products by the $h_i$ | stem ≤ 120, filtration ≤ 40 | `algnov`, not published |
| The join: an isomorphism between the two programs' $E_2$ of $C\tau$, by a chain map of resolutions | stem + filtration ≤ 160, 18,224 degrees; carried on along the $h_i$, every class through stem 112 is settled, 251 are open in the stems 113 to 120 | `algnov chain-map`, not published |
| Upper bounds for the 2-primary stems | 91 to 177 | `scripts/tables/ext_bounds.py` |

The 13 published names that did not fit the join are explained. Three rows of the published tables remain, and are on `/dissent/`.

So the input is complete to stem 112, and no longer run is needed for what follows. The step from $C\tau$ to the sphere is built as far as §5 says.

## 2. Three stages

| Stage | What | Where |
|---|---|---|
| 1 | Ext over $A_{\mathbb C}$ and of $C\tau$, products, brackets, the maps $i$ and $p$ | `cmot`, Rust, the fork of `sseq` |
| 2 | the differentials of $C\tau$, written in the basis of stage 1 | `algnov`, Rust |
| 3 | from $C\tau$ to the sphere: what is forced, what is open; the bounds | the atlas, Python |

Not one program: stage 3 is rerun whenever an argument changes, and must not cost a resolution. Every file names its program, commit and range.

**`algnov` adapts to `cmot`**, because all products and both maps live in the basis of `cmot`, and because the join already runs that way: it reads
the stored resolution of `cmot` (`res.bin`) and compares it modulo τ with its own. `cmot` learns nothing about $BP_*BP$. Stage 3 reads tables only.

## 3. The tables between the stages

A class is (stem, filtration, weight, index), the index being the one of stage 1. A sum of classes is a list of indices.

| Table | Written by | Columns |
|---|---|---|
| classes of the sphere | 1 | class, τ-torsion order, name if there is one |
| classes of $C\tau$ | 1 | class |
| maps | 1 | $i$ or $p$, class, image as a sum |
| products | 1 | factor, class, product as a sum, power of τ; for the sphere and for $C\tau$ |
| differentials of $C\tau$ | 2 | page, source, target (both sums), and up to what each is determined |
| permanent cycles of $C\tau$ | 2 | sum, and the range in which this is known |

Stage 1 owns the format. A degree that was not computed must be told apart from a degree that is zero.

## 4. From $C\tau$ to the sphere

$S^{0,-1}\xrightarrow{\tau}S^{0,0}\xrightarrow{i}C\tau\xrightarrow{p}S^{1,-1}$. Two things are forced:

- **Bottom cell** (naturality). Let $x$ survive to $E_r$ of the sphere, and let $\bar x=i_*x$ have $d_r(\bar x)\neq0$. Then $d_{r'}(x)\neq0$ for some
  $r'\leq r$. If $r'=r$, then $i_*d_r(x)=d_r(\bar x)$ on $E_r(C\tau)$. If $r'<r$, then $i_*d_{r'}(x)=0$ on $E_{r'}(C\tau)$: the target is divisible by τ
  up to targets of shorter differentials of $C\tau$.
- **Top cell** (read: Ravenel, *Complex Cobordism*, 2nd ed., Theorem 2.3.4, p. 54, for ordinary spectra; we know no source that states it over $\mathbb C$, see the top of `proofs/tau-multiples.md`). $p$ raises the filtration by one and commutes with the differentials, so $d_r(y)=z$ gives
  $d_r(p_*y)=p_*z$ on $E_r$ of the sphere, which can be zero there.

Not forced: the length $r'$; the target modulo τ; hidden τ-extensions; and what the literature settles by Toda brackets and ad hoc arguments. The step
as a whole is not an algorithm. Its bookkeeping is one: products and the Leibniz rule, linearity over τ, and exactness of the sequence cut the
possibilities down, and the rest is a list.

For a bound none of this is needed: a differential out of stem $n$ ends in stem $n-1$, whatever its length.

## 5. The jobs

Done on 2026-12-22:

- **A.** Stage 1 writes its tables: `cmot_tables` in the fork. Classes, maps and products by the $h_i$ to stem + filtration 232, since 2026-12-23 to 240 and since 2026-12-26 to 269; products by the other classes to 232.
- **B.** Stage 2 writes the differentials of $C\tau$ in the basis of stage 1, through stem 112, and proves for which classes all differentials
  vanish: every one through stem 95, all but one through stem 103.
- **C.** Stage 3, the transport: `scripts/stems/cofibre_transport.py`, the blind test `scripts/stems/cofibre_blind_test.py`, and the published differentials as a
  separate layer, `scripts/stems/cofibre_published.py`.

**The blind test.** The published differentials of the sphere (Isaksen, Wang, Xu, through stem 90) are no input of C. Of their 461 differentials whose
source can be named, C forces 386 sources to support one; all 275 targets that can be compared agree. Of their 565 named survivors C forces 253. There
is no contradiction (measured).

**The ledger** (measured 2026-12-23, stems to 112, generators of Ext over $\mathbb C$ and their τ-multiples): 10,293 support a differential, 10,030 are permanent
cycles, 2,487 are open. The steps from 6,171 open ones to this, and the two faults corrected on the way (sums of classes in the rule for ker $i$; open places of the
cofibre's table read as zero), are in `proofs/tau-multiples.md`. The cofibres of 2, η and ν modulo τ and longer tables of $C\tau$ leave 2,221 of them open (§6 there), products by permanent cycles 1,654 (§7 there), and
the rules E and K 1,071 (`proofs/hidden-extensions.md` §4): 12 in the stems to 59, 284 to 90, 775 to 112. The last number includes 14 verdicts from stem 108 on that were taken back. Complete tables of the cofibres to stem 115, a theorem of Andrews and Miller on long differentials, and the targets of known deaths leave 906 (§5 there): 9, 252 and 645. The count of the blind test above is from before the second correction. No bound of
`data/ext/stem-bounds-2.json` was changed.

**Stem 91 is settled**, not by our programs but by published tables: `classical_stable_pi_91_lwx`, from the data set of Lin, Wang and Xu and Lemma 5.65 of Isaksen, Wang
and Xu.

**The stems 92, 97 and the 2-primary parts of 109 and 110** are settled in the same way, and, since 2026-12-26, the groups in 86, 93, 94, 96, 102 and 108 (`proofs/stems-push.md`); for the others up to 173 there is a range (`data/ext/stem-ranges-lwx-2.json`).

**One open factor 2.** Stem 109 had one and is settled (2026-12-23): $d_5(D_{11})$ is not zero, because it is not zero on the cofibre of τ, in the table of Isaksen, Wang and Xu and
in ours; so `classical_stable_pi_109_two_primary_lwx`, and at most $2^4$ in stem 108. **Stem 94** had one too and is settled (2026-12-26):
$h_2g_3$ ($d_{11}$) and $h_1x_{94,8}$ ($d_7$) do not hit $\Delta^3h_2c_1$, so the order is $2^7$. The argument is a comparison with motivic homotopy, ours and unrefereed (`proofs/stem-bounds.md` §6); the group is concluded in `proofs/stems-push.md` §6. **Stem 105** likewise (2026-12-26): $C_1$ is a permanent cycle, by a lift to the cofibre of σ, so the order is $2^6$; ours and unrefereed (`proofs/stem-bounds.md` §6). **The stems 95, 96, 98, 102 and 108** too (2026-12-26): $\Delta_1g_2$ is a permanent cycle, $d_8(M_1h_2)$ and $d_4(h_0x_{108,6})$ are not zero; ours and unrefereed (`proofs/stems-push.md` §§11 to 13); the groups in 96, 102 and 108 are concluded there too (§§15 to 17). **Stem 101** as well: $x_{101,7}$ is a permanent cycle, so the order is $2^7$ (§14 there, ours and unrefereed). In the other two the ledger decides nothing. The data set (its version of 2025-02-15 is the latest) leaves
these questions; names from it. "Or permanent": no other differential is left.

| Stem | Open | What we know |
|---|---|---|
| 104 | $d_6$ on $h_0h_3x_{97,7}$ (104,9), or permanent; the target is in stem 103 | the only target: $e_0g\,x_{66,7}$ (103,15); a longer one would go into the image of J |
| 123 | $d_{12}$ on $x_{123,9}+h_0x_{123,8}$, or permanent; the target is in stem 122 | $C\tau$ cannot see it, and no product or Massey product computed so far contains the source (`proofs/stems-push.md` §30); Lin–Wang–Xu study this class in the proof of their theorem on $h_6^2$ |

**Which lengths are left** (2026-12-25). A target must be a permanent cycle that no shorter differential hits. In the data set there are few above each source, all in the table. In stem 101 tmf excludes one more, as it did in 105: all classes of
the source bidegree go to 0 in $\mathrm{Ext}_{A(2)}$, so the value of the differential must go to 0 on that page of tmf; but the classes in (100,20), which is $g^5$, and in (105,21) go to classes of tmf that are never hit. All
sources go to 0, and so do the targets that are left, so tmf says nothing more. No paper we have read decides one of the two that are left.

**What the method of stem 105 gives** (2026-12-26, ours).
*104:* $h_0h_3x_{97,7}$ becomes permanent in the cofibre of η, but we know no product or bracket for the lift, so nothing about its image in stem 102. *101:* the method does not start, because $x_{101,7}$ is not known to be permanent in the cofibre of 2, η, ν or σ; what settles it is the class $D_{11}$ of stem 109 (`proofs/stems-push.md` §14). *123:* Lin, Wang and Xu (arXiv 2412.10879v2, Fact 7.13) state only that the class survives to $E_{12}$ and is not hit; what they use is a class in the synthetic sphere modulo $\lambda^9$, which exists either way.

**The stems 94 to 127** (2026-12-26). The range for the exponent of 2 in the order, and the differentials that keep it open. Classes are written with their (stem, filtration) and with the pages on which they could hit a class that is left in the data set; each of them may also be permanent, except where it says something else.
Two targets of the same filtration are not told apart. Of the differentials into the stems 116, 119, 120 and 127, the third column leaves out those that the weights over ℂ exclude (`proofs/stems-push.md` §18; ours, unrefereed); in 120 those onto $g^6$ (120,24) are still listed, though they are excluded as well. The last column and the other rows do not use this. In 94, 96, 102, 105 and 108 the group is concluded too, and in 101 its 2-primary part (`proofs/stems-push.md` §§6, 15 to 17, 19, 23). In 112, 113 and 121 a differential is known from `proofs/stems-push.md` §18, in 113 to 115 and 124 to 126 five more from §22.
The lower ends count each target once, also where several classes of the last column share too few of them (`proofs/stem-bounds.md` §6, 2026-12-27): so more classes survive than a row seems to say in 100, 107, 117, 121, 126 and 127. In 117, 121 and 127 this uses `proofs/stems-push.md` §18. The weights also exclude every differential of the table onto $x_{126,17}$ and $x_{126,18}$ (§22), which the third column of 126 still lists.

| Stem | Exponent | Undetermined classes of the next stem, and what they could do here | Undetermined classes of this stem |
|---|---|---|---|
| 94 | 7 | none | none |
| 95 | 16 | none | none |
| 96 | 10 | none | none |
| 97 | 7 | none | none |
| 98 | 6 | none | none |
| 99 | 9 to 12 | $h_0 h_4 c_3$ (100,5): $d_{4}$, $d_{5}$, $d_{6}$, $d_{8}$, $d_{11}$, $d_{13}$; $x h_6$ (100,6): $d_{7}$, $d_{10}$, $d_{12}$; $h_1 x_{99,7}$ (100,8): $d_{10}$; $h_3 x_{93,8}$ (100,9): $d_{9}$ | $M_1h_2$ (99,7): supports a $d_7$ or a $d_8$ |
| 100 | 6 to 9 | none | $h_0 h_4 c_3$ (100,5): $d_{4}$, $d_{5}$, $d_{6}$, $d_{8}$, $d_{11}$, $d_{13}$; $x h_6$ (100,6): $d_{7}$, $d_{10}$, $d_{12}$; $h_1 x_{99,7}$ (100,8): $d_{10}$; $h_3 x_{93,8}$ (100,9): $d_{9}$ |
| 101 | 7 | $d_0 x_{88,26}$ (102,30): supports a $d_4$ (the data set has its target as hit) | none |
| 102 | 9 | none | $d_0 x_{88,26}$ (102,30): supports a $d_4$ (the data set has its target as hit) |
| 103 | 8 to 9 | $h_0 h_3 x_{97,7}$ (104,9): $d_{6}$ | none |
| 104 | 6 to 7 | none | $h_0 h_3 x_{97,7}$ (104,9): $d_{6}$ |
| 105 | 6 | none | none |
| 106 | 4 to 6 | $h_0 h_4 g_3$ (107,6): $d_{6}$, $d_{9}$; $x_{107,7}$ (107,7): $d_{5}$, $d_{8}$; $\Delta h_6g$ (107,9): $d_{6}$ | none |
| 107 | 7 to 9 | $h_0 x_{108,6}$ (108,7): supports a $d_4$, onto $h_0^2\Delta h_6g$ | $h_0 h_4 g_3$ (107,6): $d_{6}$, $d_{9}$; $x_{107,7}$ (107,7): $d_{5}$, $d_{8}$; $\Delta h_6g$ (107,9): $d_{6}$ |
| 108 | 3 | none | none |
| 109 | 6 | none | none |
| 110 | 12 | none | none |
| 111 | 14 to 16 | $x_{112,8}$ (112,8): $d_{8}$, $d_{9}$, $d_{11}$; $x_{112,10}$ (112,10): $d_{6}$, $d_{7}$, $d_{9}$ | none |
| 112 | 7 to 9 | none; $d_6(x_{113,10})\neq0$ | $x_{112,8}$ (112,8): $d_{8}$, $d_{9}$, $d_{11}$; $x_{112,10}$ (112,10): $d_{6}$, $d_{7}$, $d_{9}$ |
| 113 | 7 to 8 | $x_{114,6}$ (114,6): supports a $d_5$; $h_1 x_{113,9}$ (114,10): $d_{8}$, $d_{9}$, $d_{10}$; $x_{114,12}$ (114,12): supports a $d_5$ | none |
| 114 | 6 to 8 | $D_1 h_6$ (115,6): supports a $d_4$; $h_2 x_{112,7}$ (115,8): $d_{6}$, $d_{8}$, $d_{9}$, $d_{11}$, $d_{12}$ | $x_{114,6}$ (114,6): supports a $d_5$; $h_1 x_{113,9}$ (114,10): $d_{8}$, $d_{9}$, $d_{10}$; $x_{114,12}$ (114,12): supports a $d_5$ |
| 115 | 12 to 13 | none | $D_1 h_6$ (115,6): supports a $d_4$; $h_2 x_{112,7}$ (115,8): $d_{6}$, $d_{8}$, $d_{9}$, $d_{11}$, $d_{12}$ |
| 116 | 8 to 9 | $h_2 x_{114,6}$ (117,7): $d_{10}$; $x_{117,10}$ (117,10): $d_{7}$ | none |
| 117 | 5 to 10 | $x_{118,10}$ (118,10): $d_{7}$, $d_{9}$, $d_{32}$; $x_{118,11}$ (118,11): $d_{6}$, $d_{8}$, $d_{31}$; $h_1 x_{117,11}$ (118,12): $d_{5}$, $d_{7}$, $d_{30}$; $d_0 x_{104,34}$ (118,38): $d_{4}$ | $h_2 x_{114,6}$ (117,7): $d_{10}$, $d_{13}$, $d_{14}$; $x_{117,10}$ (117,10): $d_{7}$, $d_{10}$, $d_{11}$ |
| 118 | 5 to 13 | $x_{119,10}$ (119,10): $d_{4}$, $d_{5}$, $d_{6}$, $d_{8}$, $d_{9}$, $d_{10}$, $d_{12}$, $d_{28}$; $h_0^2 x_{119,11}$ (119,13): $d_{5}$, $d_{6}$, $d_{7}$, $d_{9}$, $d_{25}$; $g x_{99,9}$ (119,13): $d_{5}$, $d_{6}$, $d_{7}$, $d_{9}$, $d_{25}$; $h_1 x_{118,12}$ (119,13): $d_{5}$, $d_{6}$, $d_{7}$, $d_{9}$, $d_{25}$ | $x_{118,10}$ (118,10): $d_{7}$, $d_{9}$, $d_{32}$; $x_{118,11}$ (118,11): $d_{6}$, $d_{8}$, $d_{31}$; $h_1 x_{117,11}$ (118,12): $d_{5}$, $d_{7}$, $d_{30}$; $d_0 x_{104,34}$ (118,38): $d_{4}$ |
| 119 | 8 to 14 | $x_{120,12}$ (120,12): $d_{5}$, $d_{8}$, $d_{10}$, $d_{11}$; $x_{120,14}$ (120,14): $d_{6}$, $d_{8}$, $d_{9}$ | $x_{119,10}$ (119,10): $d_{4}$, $d_{5}$, $d_{6}$, $d_{8}$, $d_{9}$, $d_{10}$, $d_{12}$, $d_{28}$; $h_0^2 x_{119,11}$ (119,13): $d_{5}$, $d_{6}$, $d_{7}$, $d_{9}$, $d_{25}$; $g x_{99,9}$ (119,13): $d_{5}$, $d_{6}$, $d_{7}$, $d_{9}$, $d_{25}$; $h_1 x_{118,12}$ (119,13): $d_{5}$, $d_{6}$, $d_{7}$, $d_{9}$, $d_{25}$ |
| 120 | 4 to 7 | $h_1 x_{120,11}$ (121,12): $d_{8}$, $d_{12}$; $h_0^2 x_{121,11}$ (121,13): $d_{7}$, $d_{11}$; $x_{121,14}$ (121,14): $d_{6}$, $d_{10}$; $h_1 x_{120,14}$ (121,15): $d_{9}$; $h_4 x_{106,14}$ (121,15): $d_{5}$, $d_{9}$; $d_0 x_{107,12}$ (121,16): supports a $d_4$ | $x_{120,12}$ (120,12): $d_{5}$, $d_{8}$, $d_{10}$, $d_{11}$; $x_{120,14}$ (120,14): $d_{6}$, $d_{8}$, $d_{9}$ |
| 121 | 7 to 9 | $h_1 x_{121,7}$ (122,8): $d_{6}$, $d_{7}$, $d_{8}$, $d_{9}$ | $h_1 x_{120,11}$ (121,12): $d_{8}$, $d_{9}$, $d_{12}$; $h_0^2 x_{121,11}$ (121,13): $d_{7}$, $d_{8}$, $d_{11}$; $x_{121,14}$ (121,14): $d_{6}$, $d_{7}$, $d_{10}$; $h_1 x_{120,14}$ (121,15): $d_{6}$, $d_{9}$; $h_4 x_{106,14}$ (121,15): $d_{5}$, $d_{6}$, $d_{9}$ |
| 122 | 5 to 7 | $x_{123,9} + h_0 x_{123,8}$ (123,9): $d_{12}$ | $h_1 x_{121,7}$ (122,8): $d_{6}$, $d_{7}$, $d_{8}$, $d_{9}$ |
| 123 | 5 to 6 | none | $x_{123,9} + h_0 x_{123,8}$ (123,9): $d_{12}$ |
| 124 | 6 to 7 | $h_5 x_{94,8}$ (125,9): is hit by the $d_3$ on $x_{126,6}$; $h_0^2 x_{125,9,2}$ (125,11): $d_{5}$, $d_{8}$, $d_{12}$ | none |
| 125 | 2 to 4 | $x_{126,6}$ (126,6): supports a $d_3$; $h_1 h_6 [H_1]$ (126,7): $d_{18}$; $h_6 (C'+X_2)$ (126,8): $d_{17}$; $x_{126,8,4} + x_{126,8}$ (126,8): $d_{6}$, $d_{17}$; $x_{126,17}$ (126,17): $d_{8}$; $x_{126,18} + e_0 x_{109,14,2}$ (126,18): $d_{7}$; $x_{126,21}$ (126,21): supports a $d_4$ | $h_5 x_{94,8}$ (125,9): is hit by the $d_3$ on $x_{126,6}$; $h_0^2 x_{125,9,2}$ (125,11): $d_{5}$, $d_{8}$, $d_{12}$ |
| 126 | 5 to 8 | $x_{127,6}$ (127,6): $d_{4}$, $d_{5}$, $d_{11}$, $d_{12}$, $d_{15}$; $h_1 x_{126,6}$ (127,7): $d_{10}$, $d_{11}$, $d_{14}$; $x_{127,7,2} + x_{127,7}$ (127,7): $d_{3}$, $d_{4}$, $d_{10}$, $d_{11}$, $d_{14}$; $h_2 x_{124,7}$ (127,8): permanent | $x_{126,6}$ (126,6): supports a $d_3$; $h_1 h_6 [H_1]$ (126,7): $d_{18}$; $h_6 (C'+X_2)$ (126,8): $d_{17}$; $x_{126,8,4} + x_{126,8}$ (126,8): $d_{6}$, $d_{17}$; $x_{126,17}$ (126,17): $d_{8}$; $x_{126,18} + e_0 x_{109,14,2}$ (126,18): $d_{7}$; $x_{126,21}$ (126,21): supports a $d_4$ |
| 127 | 18 to 24 | $h_2 x_{125,5} + h_0 x_{128,5}$ (128,6): $d_{5}$, $d_{9}$, $d_{10}$, $d_{12}$; $x_{128,6,2}$ (128,6): $d_{5}$, $d_{9}$, $d_{10}$, $d_{12}$; $h_0^2 x_{128,5}$ (128,7): $d_{9}$, $d_{11}$; $h_2 h_6 [H_1]$ (128,7): $d_{9}$, $d_{11}$; $h_0 h_3 D_2 h_6$ (128,9): $d_{9}$; $h_0 x_{128,10,2}$ (128,11): $d_{7}$; $h_5 x_{97,10}$ (128,11): $d_{7}$ | $x_{127,6}$ (127,6): $d_{4}$, $d_{5}$, $d_{11}$, $d_{12}$, $d_{15}$; $h_1 x_{126,6}$ (127,7): $d_{10}$, $d_{11}$, $d_{14}$; $x_{127,7,2} + x_{127,7}$ (127,7): $d_{3}$, $d_{4}$, $d_{10}$, $d_{11}$, $d_{14}$; $h_2 x_{124,7}$ (127,8): permanent |

**Stems 113 and 114: what is left.** Nothing open here is settled. $(n,s)$ is stem and filtration; rows are read in the classical table of Lin, Wang and Xu, products are computed from their relations.

- *113* has one open question: is $d_8(h_1x_{113,9})=x_{113,18,2}$, (114,10) → (113,18)? That $d_9$ and $d_{10}$ vanish is ours (`proofs/stems-push.md` §22). If it is zero, the exponent is 8 in 113 and 7 or 8 in 114; if not, 7 in 113 and 6 or 7 in 114.
- *Two readings of this $d_8$* (ours, unrefereed). $h_1x_{113,9}=h_2x_{111,9,2}$, and the two factors have $d_5(x_{113,9})=g\,x_{92,10}$ and $d_5(x_{111,9,2})=h_2x_{107,13}$ with $x_{107,13}$ permanent. So the value is at the same time what $\eta$ makes of the boundary of a lift of $x_{113,9}$
  and what $\nu$ makes of the boundary of a lift of $x_{111,9,2}$. The leading terms agree: $\eta\bar\kappa\{x_{92,10}\}$ and $\nu^2\{x_{107,13}\}$ both belong to the class $h_2^2x_{107,13}=h_1g\,x_{92,10}$ of $E_2$, which is $d_3(g\,x_{94,8})$. The question is one about an extension hidden below this class, by three filtrations, which also sees the higher terms of the two boundaries.
  A computation of $\nu^2\{x_{107,13}\}$ together with those terms would decide it, and so would a complex or a bracket that sees $\eta$ on the boundary of $x_{113,9}$. We have neither. In the cofibre of η the image of $x_{113,18,2}$ is hit by a $d_3$ (LWX), so that cofibre gives no condition.
- *114* depends on the same $d_8$, and on $h_2x_{112,7}$ (115,8): $d_6$ onto $Q_2^2$ (114,14), $d_8$ onto $h_0x_{114,15}$ (114,16), $d_9$ onto $h_0h_2g\,x_{91,11}$ (114,17), or longer. $x_{112,7}$ has a $d_2$, so $h_2x_{112,7}$ is no product of cycles, and we know no complex that decides it. A weight argument that leaves only these three is computed and not refereed.

Later, in this order, and not started: the ledger decides which are worth it.

1. Lower bounds from products of known families; the image of $J$ and the image in tmf are in use since 2026-12-26 (`proofs/stem-bounds.md` §6). Upper and lower bound together fix the order of a group.
2. Moss's theorem: checking its hypothesis on crossing differentials for a given Massey product, from the ledger of C.
3. Hidden extensions, which stand between the order of a group and the group.
4. Longer runs of `cmot` or `algnov`, or the prime 3.

## 6. For Konrad

Decided 2026-12-23 (SPEC §5.6): a value that only our own programs have computed may enter the atlas, marked as computed here and not checked against
the literature. The mark is still to be built, with the first such value. Open: whether the ledger gets a page of its own beside the bounds.

## 7. Examined and not used

- [SpectralSequences/sseq#289](https://github.com/SpectralSequences/sseq/pull/289) is about the *algebraic* τ-Bockstein spectral sequence, from $\mathrm{Ext}$ of $C\tau$ to $\mathrm{Ext}$ of
  the sphere. The atlas has its result already, as the decomposition over $\mathbb F_2[\tau]$ in `cmot_table.py`. It is not the step of §4.
- [SpectralSequences/sseq#290](https://github.com/SpectralSequences/sseq/pull/290) and [#319](https://github.com/SpectralSequences/sseq/pull/319): the fork has its own products, with the idea of the second.
- Classical brackets reproduce eleven published ones. They do not help beyond stem 90, where the question is motivic.
