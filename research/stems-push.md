# A push for new stable stems (2026-12-26)

**State:** done. Six whole groups are argued, each by our own unrefereed argument on printed sources, the tables of Lin–Wang–Xu (LWX)
and Isaksen–Wang–Xu (IWX), and our own tables. Konrad decided on 2026-12-26 that they enter as "concluded here"; 85, 93, 94, 109 and 110 are
in the atlas since then. 86 is not: the full LWX data leave its deciding differential open (§5). The detailed reports,
code and runs are local (shared notes of the push, and `caches/stems-push/` on the larger disk), not in the repository.

Konrad asked (2026-12-26) for ten routes worked in parallel, then five, then two, then one merge, with the goal of at least one stable
stem nobody has settled. Workers were background agents of one session (the app refused separate sessions over Remote Control).

## 1. Result

| Stem | Group | Rests on | Checked by |
|---|---|---|---|
| 93 | $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^4\oplus\mathbb{Z}/9\oplus\mathbb{Z}/5\oplus\mathbb{Z}/7$ | §2 | a second worker, own readers |
| 109 | $(\mathbb{Z}/2)^4\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/3)^3$ | §3 | two further workers |
| 110 | $(\mathbb{Z}/2)^8\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/3)^2$ | §3 | two further workers |
| 85 | $(\mathbb{Z}/2)^5\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/3)^2$ | §4 | a second worker; no blind test of the mechanism |
| 94 | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5\oplus(\mathbb{Z}/3)^2$ | §6 | a second worker, own readers; the order also by another session |
| 86 | $(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/8)^2\oplus\mathbb{Z}/3\oplus\mathbb{Z}/5$ | §5 | one LWX row; one differential in $C2$ to confirm |

Nothing at $p\ge5$ beyond what the table shows. In 85 and 86 the published sources (IWX v3, Table 1) leave two groups each; 93 had its order
($2^8\cdot3^2\cdot5\cdot7$) and an open extension; 109 and 110 had their 2-primary parts in the atlas (our conclusions from LWX) and no
3-primary group in print.

Also reduced to one question each (§6): 98, 101, 104, 108; the order in stem 105 is settled ($2^6$, `stem-bounds.md` §6, ours). A 3-primary table for 111 to 158 and a gap in a 2025 paper at stem 129 (§7).

## 2. Stem 93
- 2-primary: LWX leave no differential open; eight classes survive (filtrations 5, 10, 11, 13 three times, 14, 15).
- **The $\mathbb{Z}/16$ (print):** Burklund–Isaksen–Xu, arXiv 2408.00987v1, Prop. 3.29 and Remark 3.30 (p. 20): a hidden 2-extension from
  $h_0^4\Delta h_2^2h_6$ (93,11) to $P^2h_6d_0$ (93,13), the class that starts the known $\mathbb{Z}/8$ through 13, 14, 15.
- **$2x=0$ for $x$ detected by $h_1g_3$ (ours):** take $x\in\langle\theta_4,2,\theta_5\rangle$. By the shuffle of IWX Prop. 7.16 with
  Cor. 6.2, $2x=\langle2,\theta_4,2\rangle\theta_5=\eta\theta_4\theta_5$, and $\theta_4\theta_5$ is divisible by 2 (IWX Lemma 5.83), so $2x=0$.
  That $x$ is detected by $h_1g_3$: IWX Lemma 5.65 ($h_0^3h_4^2h_6$ detects the bracket in $C\tau$) bounds its filtration by 6; the
  indeterminacy of the bracket in $C\tau$ is handled by $\pi_{31,16}(C\tau)=\langle i(\rho_{31})\rangle$; in filtration $\le6$ only
  $\tau h_1g_3$ (weight 48) survives (our motivic table).
- The other classes of filtration 10, 13, 13 have order 2 in LWX (rows iC = 2 of `cofseq_S0__C2__S0.csv`). $\mathbb{Z}/32$ is also excluded
  by our groups of $C\tau$ (`algnov`, to stem 100): $\pi_{93,48}(C\tau)/\tau=\mathbb{Z}/2\oplus\mathbb{Z}/16$.
- Odd part: the atlas entry (Ravenel, citation checked).
- **The θ₅ point** (closed 2026-12-26): Wang–Xu, arXiv 1601.02184v4, Cor. 1.10 (pp. 3–4): θ₅ lies in the strictly defined bracket
  $\langle2,\theta_4,\theta_4,2\rangle$ (Moss's theorem on $\langle h_0,h_4^2,h_4^2,h_0\rangle=h_5^2$). Every element of that bracket has order 2,
  since $\pi_{62}$ at 2 is $(\mathbb{Z}/2)^4$ (LWX).

## 3. Stems 109 and 110
- 2-primary: the atlas entries `classical_stable_pi_109_two_primary_lwx` and `..._110_two_primary_lwx`, re-derived twice from the raw LWX
  rows. $d_5(D_{11})\ne0$ from IWX's algebraic Novikov row DD11 $\to\Delta h_1h_6g$. For 110, $(\mathbb{Z}/2)^9\oplus\mathbb{Z}/8$ is
  excluded by tmf: $\bar\kappa\{w\}^2$ is detected by $g\beta^6\ne0$ in LWX's tmf tables (and by our own reducer for $\mathrm{Ext}_{A(2)}$,
  which matches LWX's tmf $E_2$ in all 640 bidegrees of stems 100 to 115, $s<40$).
- 3-primary (Adams–Novikov): printed differentials (Ravenel p. 280 and Theorem 7.5.3; Belmont–Shimomura, arXiv 2109.01059v2, Table 1,
  Lemmas 3.4, 4.3, 5.6, Theorem 5.1) and $E_2$ from `oddnov`, rechecked on Belmont–Wang's independent data.
  109: $E_\infty$ of order $3^3$ in filtrations 3 (two classes) and 7; no hidden extension, by the sequence of $S/3$ and $3\alpha_1=0$.
  110: $(\mathbb{Z}/3)^2$; the class (110,6) survives by two independent reasons.
- Not independent of each other: all three derivations use the same printed differentials.

## 4. Stem 85
- Open in print: one hidden 2-extension, $2\{h_1f_2\}=\{h_2h_4Q_3\}$ (IWX Table 17); with it $(\mathbb{Z}/2)^5\oplus(\mathbb{Z}/4)^2$, without $(\mathbb{Z}/2)^7\oplus\mathbb{Z}/4$.
- **Argument (ours):** the proof of IWX Lemma 5.26 together with LWX's $d_9$ on $x_{85,6}+h_0^3c_3$ forces the $\mathbb{C}$-motivic class
  $h_1f_2$ (weight 45) to die; the element in question is detected by $\tau h_1f_2$ (weight 44), and its image in $C\tau$ by $h_0^3c_3$.
  In motivic Ext, $h_0\cdot h_0^3c_3=\tau^2h_2h_4Q_3$. Then a Toda bracket $\langle p_\tau,A,2\rangle$, the geometric boundary theorem for
  $C2\to C2/\tau$ ($\mathrm{Ext}(C2)$ at (86,6,44) holds only τ-multiples, so the boundary is $\tau\,i(b)$), and that $\tau\,i(h_2h_4Q_3)$ is
  permanent and not hit in the motivic Adams spectral sequence of $C2$. Betti realization gives the classical extension.
- Consequence: IWX Table 23 at (85,5,44): $\nu\alpha$ is detected by $h_1x_{87,7}+\tau^2g_2^2$.
- **Weak points:** the bracket of Lemma 5.26 is taken from print; the two analogous known cases (stems 66, 86) do not meet the hypothesis,
  so the mechanism has no positive blind test.
- **Blind test (worker c3, 2026-12-26; ours, computed):** the mechanism stated as a rule with checkable hypotheses (a hidden value $c$ in $C\tau$
  with $h_0c=\tau^ky$, $k\ge1$; the lift to $C2/\tau$; $\tau^{k-1}i(y)$ permanent and not hit in the motivic spectral sequence of $C2$; $\tau^ky\ne0$
  in $E_\infty$). A complete search to stem 90 finds four places where it could fire: (66,8,35), (85,5,44), (86,12,47), (90,18,49). In 66 and 86
  the condition on $C2$ fails (a $d_3$ derived from our $C2/\tau$ tables), in 90 the target is a boundary; so the rule is silent there, as the
  known groups require. No case refutes it, but only 85 meets all hypotheses: there is still no positive test. Lemma 5.26 is used correctly.
  IWX print the weight 45 also in Table 6 (p. 112).

## 5. Stem 86
- One extension is open: $2\{h_1x_{85,6}\}$ (row `2,86,7,0,[NULL],9997` of the LWX cofibre-sequence file).
- LWX's machine row (86,14)[1] (a hidden $i$-extension of jump 1 into $C2$) closes it, which gives the first group of IWX Table 1.
  The only killers of the class in $C2$ that this needs to survive: $d_4$ on the lift of $g\,x_{66,7}$ at (87,11), and $d_{10}$ on
  $h_4h_6v_4$ at (87,5). LWX's $C2$ table chooses $d_4=0$; $d_4\ne0$ would give $(\mathbb{Z}/2)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/8)^2$.
  **Update 2026-12-26, with the full LWX data:** `C2_AdamsE2_ss.csv` does not settle it. The generator at (87,11)[0] (the lift of $g\,x_{66,7}$)
  has level 9996 with target `[NULL]` (survives to $E_4$, fate undetermined), and the proof table has for it only rows with $r=2,3$; the class
  (86,15)[0] has level 9000, which does not exclude being hit by an undetermined source (as for the targets of $d_5(D_{11})$ in stem 109).
  $h_4h_6\cdot v_4$ at (87,5) has level 9000, so the $d_{10}$ question is closed. Whether the row (86,14)[1] presupposes the survival is open;
  a worker of the computation round (c1) examines it. Stem 86 stays out of the atlas until then.
  **c1 (2026-12-26): not decided.** The row (86,14)[1] is conditional on $\Delta^2t\cdot\bar h_1$ not being a boundary (LWX Thm 6.12, Cor. 6.23).
  Reduction (ours): the class survives iff $\tilde\eta\{\Delta^2t\}=i_*\langle2,\eta,\{\Delta^2t\}\rangle$ has Adams filtration exactly 15 in
  $\pi_{86}(C2)$, iff $\eta\{\Delta^2x\}\notin2\pi_{86}$; by IWX Thm 7.14 the other case is their open Table 17 entry (86,7,45),
  $2\{h_1x_{85,6}\}=\eta\{\Delta^2x\}+4\{h_2gh_6\}$. Both outcomes, $(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/8)^2$ and $(\mathbb{Z}/2)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/8)^2$,
  give consistent pages. Leibniz, naturality along every usable LWX map, the engine's assume-and-refute and the weights decide nothing.
  LWX's data keep $j B_4$ (86,16) alive with a 2-extension onto it, while IWX Lemma 5.78 kills it.
  *Corrected:* IWX's Table 17 lists two possible targets for (86,7,45), $\tau\Delta^2h_2^2d_1$ and $Ph_1h_6d_0$. The first is $h_1\Delta^2x$, so the
  other case may be $2\{h_1x_{85,6}\}=\eta\{\Delta^2x\}$ without the second term, and to exclude $Ph_1h_6d_0$ is not enough.
  **c6 (2026-12-26): not decided, with a smaller question.** With the basis files rebuilt (§9), every LWX map into or out of $C2$ that can be
  used fits both outcomes, $C2\wedge C2$ included. In Ext, $h_1\Delta^2x=h_2^2\Delta^2d_1=g(B_5+D_2')$ (computed twice, with two readers), so
  $\eta\{\Delta^2x\}=\nu^2\{\Delta^2d_1\}=\bar\kappa b$ with $b\in\pi_{66}$ detected by $B_5+D_2'$ (ours; it needs that nothing in stem 86 survives
  above filtration 14, for which $jB_4$ must die as in IWX and $d_0x_{72,18}$, open in LWX, as well). **The question left: is $\nu^2\{\Delta^2d_1\}$
  divisible by 2?** If not, the group is $(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/8)^2$; if so, $(\mathbb{Z}/2)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/8)^2$. Not tried: a bracket for
  $b$; multiplication by 2 on the cofibre of $\tau^2$.
- **How to read the cofibre-sequence file** (calibrated on stems 0, 1, 3, 7): rows iC = 0: level $r$ small means $x=2y$ with filtration
  jump $r$; level $10000-r$ means $i(x)\ne0$ in $C2$ with jump $r$. Rows iC = 2: small level means $2x=0$; level $10000-r$ means $2x\ne0$
  with jump $r$; `[NULL]` means the target is undetermined. **A row of jump 0 for iC = 0 only states the algebraic image** and does not
  exclude a hidden 2-extension onto the class (it occurs on $\Delta^3h_2c_1$ in stem 94, where such extensions are open). Our first check
  of stem 86 made this mistake.

## 6. Reduced to one question
| Stem | 2-primary | The question |
|---|---|---|
| 94 | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$ (published range of the order $2^6$–$2^7$) | settled below; whether $y_{94,10}$ (= $e_5\in\mathrm{Ext}^{6,100}_{BP_*BP}$) is a permanent cycle stays open and is not needed |
| 98 | $2^6$ or $2^7$ | $M_1h_2$: permanent, $d_7$ to $e_0gA$, or $d_8$ to $h_0^3h_3x_{91,11}$ |
| 101 | $2^6$ or $2^7$ | $d_9(x_{101,7})=g\Delta^2d_1$? zero if $g^2\Delta^2d_1$ (120,20) survives to $E_9$ |
| 104 | $2^6$ or $2^7$ | $d_6(h_0h_3x_{97,7})=e_0g\,x_{66,7}$? |
| 105 | $2^6$ | settled: $d_{12}(C_1)=0$ (`stem-bounds.md` §6, ours, unrefereed); the group is open |
| 108 | $2^3$ or $2^4$ | $d_4(h_0x_{108,6})=h_0^2\Delta h_6g$? (= motivic $d_3(x_{108,7})=\tau h_1g_2H_1$) |

**Stem 94 (worker c5, 2026-12-26; ours, unrefereed; in the atlas as `classical_stable_pi_94`):** $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$ at 2, without
deciding $y_{94,10}$ (the reduction above is sufficient, not necessary). The element $D$ on $\Delta^3h_2c_1$ maps to 0 in $C\eta$ (LWX's $d_3$
there, proof rows 1252527–1252531), so $D=\eta z$; the $\eta$-rows force $D=\eta^2u$ with $u$ on $x_{92,12}$ and $2u=0$; then
$\eta^2u=\langle2,\eta,2\rangle u=2\langle\eta,2,u\rangle$. Blind test: ten cases to stem 96, no contradiction. The weakest point is $D\ne0$ (the order
$2^7$, below). The row `0,94,16,0,0,10000` of the cofibre file states only an algebraic image (§5).
**Checked (worker v3, 2026-12-26, own readers):** steps 1 to 4 hold; step 1 rests on LWX's machine $d_3$ in $C\eta$, traced four levels back
to undetermined-free premises, with one link, $d_3$ on (115,17)[5] of the complex
CW_2_A_eta, without a proof row of its own. That link is closed: with the basis file rebuilt from the relations (§9) the class is $x_{115,17}$ on
the bottom cell and its target $g\cdot\Delta^3h_2c_1$, so it is the image of the $d_3$ of the sphere, which has a proof row (249237). So the group question is exactly the order question: $D\ne0$ gives $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$, $D=0$ gives
$(\mathbb{Z}/2)^6$. Both derivations of $D\ne0$ need that $i(\Delta^2h_1^2g_2)$ at (94,14,50) survives in the spectral sequence of $C\tau$,
which our `algnov` table says, and so do IWX's machine data (Zenodo 6987227): `algNovikov-E2.csv` has one class at (94,14,50),
$\Delta^2h_1^2g_2$, without a differential, and `algNovikov-Einfty.csv` keeps one class there (line 957, named $h_1^2x_{92,12}$, which our first readers missed
under that name; line 950 gives $y_{94,10}$ a hidden $h_0$-extension onto it, as in $2e_5$). So the order does not rest on our table alone. A third derivation of the order $2^7$, by another session
without this push's reports, is in `stem-bounds.md` §6. Konrad decided on 2026-12-26 that the stem enters as concluded here.

**Massey products (worker c2, 2026-12-26; computed and ours):** our own program (`res.cpp` in the work folder of c2: minimal resolution
over $A$, chain maps, products, threefold Massey products with indeterminacy; to $t\le116$, $s\le7$ in 18 minutes and 0.75 GB; Ext agrees
with LWX in every bidegree checked; IWX Table 3 and Adams' symmetric products reproduced). LWX's proof table leaves exactly the five
differentials of the table undetermined. Results, all conditional:
- 105: $C_1=\langle h_3,h_2,h_2g_3\rangle$ with zero indeterminacy, so by Moss $C_1$ is permanent and the order is $2^6$, if $h_2g_3$ is permanent
  (follows if $\Delta^3h_2c_1$ survives, w3) and some $Y$ detected by $h_2g_3$ has $\nu Y=0$ (open: hidden ν-extensions onto $e_0gA$ or $h_0^3h_3x_{91,11}$).
- 98: $\langle h_2,h_1,h_1^2g_3\rangle=M_1h_2$ modulo $th_6$, zero indeterminacy, so $M_1h_2$ is permanent and the order is $2^7$, if $ph_6$ (96,5)
  supports no differential (LWX leave $d_{11}$, $d_{14}$ open) and $\eta C=0$ for some $C$ detected by $h_1^2g_3$.
- 108: $h_0x_{108,6}=\langle h_1,h_0,C_1\rangle$, but the determined $d_4(h_4g_3)$ crosses $h_0C_1$, so Moss does not apply. 101, 104: nothing.

The order $2^7$ in 94 rests on $d_2(95.10.2)=\tau\cdot94.12.1$ over $\mathbb{C}$ (LWX, our `cmot` and `algnov` tables), with a second
derivation by a hidden τ-extension. Long differentials into the image of J in 104, 105, 108 are excluded via Bruner–Rognes
(arXiv 2105.02601v3, Remarks 1.3, 1.4, quoting Davis–Mahowald; not read).

## 7. The prime 3 beyond 110
- A ledger for the Adams–Novikov spectral sequence at 3 gives the 3-primary group of every stem 111 to 158 except 129 (e.g. 141:
  $\mathbb{Z}/27$; 0 in 124, 128, 132, 142, 150, 152, 158). Blind test from inputs to stem 60: 99 of 106 stems agree with Ravenel's table,
  none differs. Some signs were fixed by consistency. Only whole stems where the 2-primary part is known, so none beyond 110.
- **Stem 129:** our ledger gives $\mathbb{Z}/3$; Davies (arXiv 2511.02324, Theorem C, Prop. 4.7) implies more. His proof of Cor. 4.4 uses
  $\beta_{\ldots,i+2}=3\beta_{\ldots,i+1}$, where $3\beta_{\ldots,i+2}=\beta_{\ldots,i+1}$ holds; at stem 130 $\beta_1\beta_{9/3,2}=-\beta_4\beta_{6/3}$
  and his own detections give an image $\pm\beta\Delta^5\ne0$ in TMF/τ, so Cor. 4.4 fails there. One step of ours (the death of (129,11)) is
  not yet rechecked. Ours, unrefereed; it concerns a published paper, so it needs care before anyone says it.
- **Rechecked (worker c4, 2026-12-26; ours, computed with its own readers on `oddnov` and on Belmont–Wang's data, 536 products agree):**
  the 3-primary part of $\pi_{129}$ is $\mathbb{Z}/3$, generated by $\alpha_1\beta_{9/4}$; $E_\infty(129,s)=0$ for $s\ge4$. Chain 2 holds
  ($E_2(129,11)$ has rank 2; it needs only $d_5(x_{96})$ from Belmont–Shimomura Lemma 3.4, p. 8). For chain 1 the product
  $\beta_1\beta_{9/3,2}=-\beta_4\beta_{6/3}$ had to be computed: $E_2(140,4)$ has rank 2 (noted by the mother session), and the argument by
  filtration alone does not show the product is nonzero. So Davies' Theorem C (1.3) at $t=s=w=0$ **fails at stem 129, by our own computation**; the
  same reversed sentence stands in Carrick–Davies 2410.02564v3, Prop. 3.34 (p. 29), whose statement is unaffected. Only stems
  $\equiv130\pmod{144}$ can be affected; stem 273 is open. With `oddnov` to $t\le80$ (27 minutes, 3.4 GB) all six products of (1.3) there are
  multiples of one class $L$ of $E_2(273,7)$ (rank 4), and $d_5(\beta_{18/3,2})=\pm L+\lambda K$, where $K$ spans the kernel of $\beta_1$; $\lambda=0$ iff
  $d_5(\alpha_1\beta_{18/3,2})=0$, which is open. Even $\lambda=0$ would only move the products to filtration $\ge11$, where $E_2(273,s)\ne0$. Cor. 4.4 fails in
  stem 274 too: $\beta_1\beta_{18/3,2}=-\beta_4\beta_{15/3}\ne0$ in $E_2(284,4)$ (computed) goes to $\pm\beta^2\Delta^{11}\ne0$ in TMF/τ by his Prop. 3.10 and 3.11. The weakest input is $\pi_{96}=0$ at 3
  (Ravenel, Table A3.4, read in a transcription).
- The atlas's table `adams-novikov-3.json` has bounds from a run with products by $\beta_2,\beta_5,\beta_{6/3}$, which the file does not describe.

## 8. What failed
Toda brackets by search (0 of 7 known cases found); a new complex for one class (LWX have all 2- to 4-cell complexes); tmf decides no open
differential (it excludes 17 targets); the assume-and-refute layer on the engine (works, blind test clean; settles a few motivic classes
below 90, nothing in 91 to 96); the cofibre of σ (§12 of `several-spectra-plan.md`).

## 9. Fetched (2026-12-26)
LWX's full record (Zenodo API, record 14875701 = latest version of 14272279; `kervaire_csv.rar`, `proofs_csv.rar`, `instructions.pdf`, md5
as listed) and the papers Wang–Xu 1601.02184, Carrick–Davies 2410.02564 and 2506.20507, Davis–Mahowald 1989, on the larger disk under
`caches/stems-push/` (not in the repository). A computation round of five workers (c1 to c5: §5, §6, §4, §7 and stem 94) runs on them.

**Empty files of the record.** 24 of the 437 files are empty, among them the bases of $C2\wedge C2$, $C2\wedge C\eta$ and CW_2_A_eta. A basis can be rebuilt
from the relations: the monomials (class of the sphere times generator) that no leading term divides, ordered by falling generator, then by the index of the
class of the sphere. Up to stem + filtration 110 this gives the published basis of $C2$ (1133 bidegrees) and $C\nu$ (1529) with the same order; for $C2\wedge C2$
the dimensions fit its table of differentials in all 1551 bidegrees to 112, for CW_2_A_eta in all 2441 to 134. In $C2\wedge C2$ the image of the generator at
(87,11) has an open $d_4$ too, so naturality into it does not decide stem 86.
