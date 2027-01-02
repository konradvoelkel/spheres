# A push for new stable stems (2026-12-26)

**State:** done. Ten whole groups are argued, each by our own unrefereed argument on printed sources, the tables of Lin–Wang–Xu (LWX)
and Isaksen–Wang–Xu (IWX), and our own tables. Konrad decided on 2026-12-26 that they enter as "concluded here"; 85, 93, 94, 109 and 110 are
in the atlas since then. A later round the same day settled the group in 86 (§10) and the 2-primary orders in 95, 96, 98 and 108 (§§11 to 13), the order in 101 and the groups in 96, 102 and 108 (§§14 to 17), and narrower ranges in 116, 119, 120, 127 and 128 (§18), again ours and unrefereed;
Konrad decided on 2026-12-26 that these enter too. On 2026-12-27 came the group in 105 (§19), a $\mathbb{Z}/4$ in 106 (§20), short lists for 95, 98 and 101 (§21) and five more ranges (end of §18), also with his word. The detailed reports,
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
| 86 | $(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/8)^2\oplus\mathbb{Z}/3\oplus\mathbb{Z}/5$ | §10 | a second worker, own readers; it repaired three steps |
| 96 | $\mathbb{Z}/8\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^3$ | §17, order §13 | a second worker, own readers; it repaired two steps. The weakest of the table |
| 102 | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^7\oplus(\mathbb{Z}/3)^2$ | §16, order §13 | a second worker, own readers; it replaced one step |
| 108 | $(\mathbb{Z}/2)^3\oplus\mathbb{Z}/3$ | §15, order §12 | a second worker, own readers |
| 105 | $(\mathbb{Z}/2)^6$ | §19, order `stem-bounds.md` §6 | a second worker, own program; it shortened the last step |

Nothing at $p\ge5$ beyond what the table shows. In 85 and 86 the published sources (IWX v3, Table 1) leave two groups each; 93 had its order
($2^8\cdot3^2\cdot5\cdot7$) and an open extension; 109 and 110 had their 2-primary parts in the atlas (our conclusions from LWX) and no
3-primary group in print.

The order at 2 and a short list of groups: 95 ($2^{16}$), 98 ($2^6$), §§11, 13 and 21. The group at 2: 101, §§14 and 23. Still reduced to one question (§6): 104. A 3-primary table for 111 to 158 and a gap in a 2025 paper at stem 129 (§7).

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
- **A test in $C\nu$, and a second argument for the group (2026-12-27; ours, unrefereed; a second instance of Claude tried to refute each step).** The question came from a reader (submissions 3 and 4).
  Classes over $\mathbb{C}$ are written (stem, filtration, weight). Let $T=f_2\cdot h_1[1]$ in $\mathrm{Ext}(C2)$ at (86,5,45), a lift of $h_1f_2$, and $z=\Delta h_2^2[B_4]=M\Delta h_1g$ at (90,15,49).
  1. *The map.* $\eta$ on the 4-cell of $C\nu$ extends over $C2$, as $\pi_5(C\nu)=\mathbb{Z}/2$. This map $f$ has stem 5, weight 3 and filtration 1, and sends $T$ to $f_2\cdot h_0h_2[4]=h_4^2D_3[0]$ at (91,6,48) (computed; LWX's proofs use the same map).
  2. *The target.* In the sphere $d_9(h_4^2D_3)=z$ (LWX), over $\mathbb{C}$ $\tau z$. In $\mathrm{Ext}(C\nu)$ $gMg\cdot h_1[4]=z[0]+h_0^3M^2[0]$, and $h_0^3M^2[0]$ is hit by a $d_2$. So $f$ sends $gMg[0]$ to $z[0]$ from $E_3$ on.
  3. *Nothing kills $\tau z[0]$ earlier in $C\nu$ over $\mathbb{C}$.* A source has stem 91, weight 48 and filtration 7 to 13. $x_{87,7}[4]$ has weight 47 and is none. $\Delta h_1H_1[4]$ has a $d_2$, as $d_2(\Delta h_1H_1)=\Delta h_1B_7$ over $\mathbb{C}$. The lift of $\tau^2gQ_3$ (91,9)
     is the image under $f$ of a class of $C2$ at (86,8), whose $d_6$ cannot be $\tau^3Mg^2[0]$. The others come from classes of the sphere, support a $d_2$, or are permanent.
  4. *So $T$ is not permanent:* it supports a $d_r$ with $r\leq9$. In the degrees that are possible only $\tau Ph_1x_{76,6}[0]$ ($r=6$) and $\tau^3Mg^2[0]$ ($r=9$) are left. $\tau h_2h_4Q_3[0]$ ($r=2$) is excluded by $d_2(f_2)=0$, τ-torsion because $T$ is permanent
     in $C2/\tau$, the top cell by IWX, Theorem 5.68 with Table 9, and Lemma 5.49. Both values are alive classically, so $T$ is not permanent classically either.
  5. *No element on $h_1f_2$, or on $h_1f_2+h_2c_1h_6$, has order 2.* It would lift to $C2$, on $T$ up to permanent classes, or lower on $h_1c_3[0]$ (86,4). In the second case subtract the lift of an element of order 2 on $h_2h_4Q_3$ (IWX, Lemma 7.45), which is on the same class.
  6. *The group.* The order is $2^9$, and $2\{\Delta^2x\}$ is on $h_0\Delta^2x$. IWX, Table 1, with this order leaves $(\mathbb{Z}/2)^5\oplus(\mathbb{Z}/4)^2$ and $(\mathbb{Z}/2)^7\oplus\mathbb{Z}/4$; the second would have an element of order 2 on $h_1f_2$. So it is the first. ∎

  *What this shows and what not.* The group is confirmed by a second argument, without the bracket of Lemma 5.26. It does not say on which class $2\{h_1f_2\}$ is: IWX, Table 17, allow $h_2h_4Q_3$, $Ph_1x_{76,6}$ and $Mg^2$; $h_2h_4Q_3$ rests on the first argument alone.
  The sources are not disjoint: both use LWX, IWX and our tables modulo τ, and the order $2^9$ needs LWX's $d_9$ on $x_{85,6}+h_0^3c_3$.
  *The test itself.* An earlier version of this item expected $d_{10}(T)$ on $D[1]$, $D=x_{84,15}+x_{84,15,2}$, and concluded that $z[0]$ must be hit early in $C\nu$ or the first argument is wrong. That does not follow: $d_9(T)=gMg[0]$ fits both, with $2\{h_1f_2\}$ on $h_2h_4Q_3$ up to
  an element on $gMg$. Whether classically $d_8(x_{87,7}[4])$ or $d_5(\Delta h_1H_1[4])$ is $z[0]$ stays open; neither argument needs it.
  *Weak points:* the $d_9$ on $h_4^2D_3$ is from LWX's program alone (IWX leave it open); step 3 is a list of classes by weight from our tables; IWX's theorem on the differentials was not proved again.
- **A product by σ from stem 72 to stem 79, and what it does not say about stem 85 (2026-12-29; ours, computed, unrefereed; a second instance of Claude tried to refute both parts).** In the group of the cofibre of τ in (72, weight 38),
  Novikov filtration 4 (`algnov groups`), σ times each of the 8 elements of Adams filtration exactly 8 has Adams filtration exactly 10 in (79, weight 42), on the one class there, $h_1x_{78,9}=h_2x_{76,9}$. So over $\mathbb{C}$ $\sigma\gamma$ is on $h_1x_{78,9}$
  for each $\gamma\in\pi_{72,38}$ on $h_4Q_2+h_3^2D_2$: it has filtration at most 10 by the image, and at least 10 because $\tau h_1^3x_{76,6}$, alone in filtration 9, is hit by $d_4(h_0e_2)$ (IWX, Lemma 5.46). IWX, Table 24, do not list this product;
  they reach the same class by $\eta_4$ from stem 63.
  *Stem 85.* Let $x=x_{85,6}+h_0^3c_3$. In the notation above, a $d_6(T)=h_1x_{84,10}[0]$, with $h_1x_{84,10}=Ph_1x_{76,6}$, would not decide on which class $2\{h_1f_2\}$ is, like $d_9(T)=gMg[0]$: $h_2h_4Q_3=h_0x$ is zero in $\mathrm{Ext}(C2)$, and $x$ lives
  until its $d_9$. Modulo filtration 15 there would be an element $y$ on $Ph_1x_{76,6}$ with $2\{h_1f_2\}=y$ up to higher filtration, or $2\{h_1f_2\}=2X+y$, with $X$ a lift of $x$ and so on $h_2h_4Q_3$. The group is known without this, by the steps 5 and 6 above.
  The question came from a reader (submissions 5 and 6), who found the same product with Wang's MinimalResolution and reports that the program of LWX deduces $d_6(T)$ from it; we have not repeated that run.
- **The step $4\{h_1f_2\}=0$:** an element of order 8 is excluded by IWX, Table 1, and by an argument of ours in `research/conditional-inputs.md`, card `x-85`.

## 5. Stem 86: what was tried first
The group is argued in §10; what stands here is the way to it, and how to read the data.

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
| 98 | $2^6$ | settled: $M_1h_2$ hits $e_0gA$ ($d_7$) or $h_0^3h_3x_{91,11}$ ($d_8$), one class in either case (§11, ours, unrefereed); two groups are left (§21) |
| 101 | $2^7$ | settled: $d_9(x_{101,7})=0$ (§14, ours, unrefereed); two groups are left (§21) |
| 104 | $2^6$ or $2^7$ | $d_6(h_0h_3x_{97,7})=e_0g\,x_{66,7}$? |
| 105 | $2^6$ | settled: $d_{12}(C_1)=0$ (`stem-bounds.md` §6, ours, unrefereed); the group in §19 |
| 108 | $2^3$ | settled: $d_4(h_0x_{108,6})=h_0^2\Delta h_6g$ (§12, ours, unrefereed); the group in §15 |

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
- 98 (the condition fails, by §11): $\langle h_2,h_1,h_1^2g_3\rangle=M_1h_2$ modulo $th_6$, zero indeterminacy, so $M_1h_2$ is permanent and the order is $2^7$, if $ph_6$ (96,5)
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
below 90, nothing in 91 to 96); the cofibre of σ (§12 of `research/several-spectra-plan.md`).

## 9. Fetched (2026-12-26)
LWX's full record (Zenodo API, record 14875701 = latest version of 14272279; `kervaire_csv.rar`, `proofs_csv.rar`, `instructions.pdf`, md5
as listed) and the papers Wang–Xu 1601.02184, Carrick–Davies 2410.02564 and 2506.20507, Davis–Mahowald 1989, on the larger disk under
`caches/stems-push/` (not in the repository). A computation round of five workers (c1 to c5: §5, §6, §4, §7 and stem 94) runs on them.

**Empty files of the record.** 24 of the 437 files are empty, among them the bases of $C2\wedge C2$, $C2\wedge C\eta$ and CW_2_A_eta. A basis can be rebuilt
from the relations: the monomials (class of the sphere times generator) that no leading term divides, ordered by falling generator, then by the index of the
class of the sphere. Up to stem + filtration 110 this gives the published basis of $C2$ (1133 bidegrees) and $C\nu$ (1529) with the same order; for $C2\wedge C2$
the dimensions fit its table of differentials in all 1551 bidegrees to 112, for CW_2_A_eta in all 2441 to 134. In $C2\wedge C2$ the image of the generator at
(87,11) has an open $d_4$ too, so naturality into it does not decide stem 86.

## 10. Stem 86: the group (2026-12-26; ours, unrefereed)

**Claim.** The 2-primary part is $(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/8)^2$; so the first of the two groups of §5. Written by one instance of Claude, repaired by a second one whose task was to refute it; the
text below is the repaired version. The order $2^{10}$ and all other extensions are those of Isaksen–Wang–Xu (IWX, arXiv 2001.04511v3).

*Notation for §§10 to 13.* $S$ is the 2-complete $\mathbb C$-motivic sphere, $\pi_{n,w}$ stem and weight, $i:S\to C\tau$ and $p:C\tau\to S^{1,-1}$ the maps of the cofibre of τ, $F^s$ the Adams filtration. "Our tables" are `data/ext/motivic-c-large.csv.gz` and the
tables of $C\tau$ from `algnov`; products in $\pi_{*,*}(C\tau)$ are those of `algNovikov-machine.csv` (Zenodo 6987227), where they were needed compared with `algnov groups 98 8 62`. A class $n.s.k$ is class $k$ in stem $n$, filtration $s$ of our table.

Let $\alpha\in\pi_{86,45}$ be detected by $\tau h_1x_{85,6}$ and $\beta=\eta\{\Delta^2x\}$ (filtration 14). The question is whether $\beta$ is divisible by 2.

1. *$2\alpha$ is a multiple of a bracket.* $F^7\pi_{86,45}(C\tau)$ lies in $\eta\,\pi_{85,44}(C\tau)$ (computed). Write $i(\alpha)=\eta\xi$, $q=p(\xi)\in\pi_{84,45}$. Then $\tau q=0$ and $\eta q=0$. The classes of $\pi_{84,45}$ below filtration 11 that live in this weight, $\tau h_2c_1H_1$ and $Px_{76,6}$,
   are free of τ-torsion, so $q\in F^{11}$. By juggling, $2\alpha\in\langle\tau,q,\eta\rangle2=\tau\langle q,\eta,2\rangle$, up to $2\tau\pi_{86,46}$.
2. *$q=0$ or $q=\bar\kappa\rho$*, where $\rho\in\pi_{64,34}$ is detected by $h_2A'$ and $\eta\rho=0$. In $F^{11}\pi_{84,45}$ there are only $\tau h_2gA'$, $P^2h_1^5h_6$ and $M\Delta h_1d_0$; the last two do not occur, because η does not kill them (for $M\Delta h_1d_0$ by IWX, Theorem 5.68(1) with Lemma 5.76).
   $\pi_{63,35}=0$, so ρ can be chosen with $i(\rho)=\nu A'$. Then $i(\eta\rho)=0$, so $\eta\rho$ is 0 or detected by $\tau B_{23}$, $\tau h_2B_{22}$ or a class of (65,13). The first two are excluded by $\nu\eta=0$, since $h_2\cdot h_2B_{22}=h_0h_2B_{23}$ and $h_2\cdot\tau B_{23}$ survive in these weights; the third by the
   table of $C\eta$ of Lin–Wang–Xu (LWX), where a class over $h_2A'$ in (66,7) is permanent.
3. *$\langle\rho,\eta,2\rangle$ is small.* Let θ be an element. $i(\theta)\in\langle A'\nu,\eta,2\rangle$, which contains $A'\langle\nu,\eta,2\rangle=0$, as $\pi_{5,3}=0$, and has no indeterminacy; so $\theta=\tau\theta'$. In $C\eta$, with $\tilde\rho$ over ρ and $\tilde2\in\pi_2(C\eta)$ over 2, the image of θ is $2\tilde\rho-\tilde2\rho$, of filtration at least 9.
   So θ is not detected by $\Delta_1h_3^2$ or $h_0x_{66,7}$, whose images in $C\eta$ survive. Of weight at least 36 there remain $\tau h_1B_{23}$ (11) and $\tau^2d_0e_0m$ (15): classically $\theta\in F^{11}$.
4. *$\bar\kappa\theta=0$ classically*, because it lies in $F^{15}\pi_{86}=0$. For this two classes must die. $d_0x_{72,18}$ (86,22): $h_1$ times it is (87,23)[0], on which LWX have a $d_4$ that is not 0; so $d_4(d_0x_{72,18})\ne0$. $jB_4$ (86,16): **IWX, Lemma 5.78**, $d_6(\tau\Delta h_1H_1)=\tau M\Delta h_0^2e_0$.
5. *Conclusion.* So $2\alpha\in2\tau\pi_{86,46}$, which is generated by $2\delta$ with δ detected by $h_2h_6g$ (or by $h_2h_6g+h_1^2f_2$, if $h_1^2f_2$ does not survive in weight 46); $2\alpha=2k\delta$ with $k$ even, and $\alpha'=\alpha-k\delta$ has order 2. The generators have the orders 2 ($h_4h_6c_0$; IWX, Lemma 7.47), 2 ($h_1^2f_2$),
   8 (δ), 2 ($\alpha'$), 8 ($h_0^3h_6i$), 2 (β), with product $2^{10}$: the sum is direct.

*What it does not say.* $\alpha'$ is detected by $h_1x_{85,6}$ or by $h_1x_{85,6}+h_0h_2h_6g$. The second possible target in IWX's Table 17, $Ph_1h_6d_0$, stays open for the element on $h_1x_{85,6}$ itself; the group does not depend on it.

*Weak points.* (a) Lemma 5.78. LWX leave its differential open, and the crossing condition of Moss's theorem is not discussed in its proof. Without it the order would be $2^{11}$ and the group open. (b) The blind test on eight known cases of this shape to stem 87 gave four right answers, four without an answer and none wrong; all four right ones say that there is
no extension, so the method has not yet found one that exists. (c) LWX's tables fit both groups.

## 11. Stem 98: the order $2^6$ (2026-12-26; ours, unrefereed)

**Claim.** $M_1h_2$ (99,7) supports a differential: $d_7$ onto $e_0gA$ (98,14) or $d_8$ onto $h_0^3h_3x_{91,11}$ (98,15). Which one is open. LWX leave 7 permanent classes in stem 98 and only $M_1h_2$ open; so the order is $2^6$. Read by a second instance with the task to refute it, which repaired steps 4 and 5.

Let $X=h_0^2x_{100,10}$ (100,12) in weight 54, and $M\in\pi_{99,53}(C\tau)$ detected by $M_1h_2$.

1. *$\eta M$ contains $i(X)$*: the machine table; and independently `algnov`'s table of $C\eta$ modulo τ, where the lift of $M$ to the top cell, in (101,7), has a $d_5$ to the image of $X$.
2. *$X$ of weight 54 supports a $d_4$, onto $M^2h_1c_0$* (99,16). LWX have $d_5(X)=Ph_1M^2$ (99,17) classically (proof row 2411536). In weight 54 the group (99,17) is 0, so if $d_2$, $d_3$, $d_4$ of $X$ were 0 there, so would $d_5$ be, also classically. The $d_2$ and $d_3$ are 0. The printed Generalized Leibniz Rule (arXiv 2412.10879v2, Theorem 6.1)
   does not cover the row, because $h_2x_{96,15}$ crosses; this crossing has weight 52 and would give a classical $d_4$ that is not there.
3. *If $W\in\pi_{100,54}(C\tau)$ is detected by $i(X)$, alone or with $i(100.12.1)$, then $p(W)$ is detected by 99.14.0* $=h_1^5h_6d_0e_0$: otherwise $p(W)\in F^{17}$, and $W$ would lift to the sphere modulo the 17th stage of the Adams tower, against step 2.
4. So $\eta p(M)=p(\eta M)$ is detected by 99.14.0, and $p(M)\ne0$ lies in filtration 7 to 13 of $\pi_{98,54}$, where only 98.10.0 $=D_1h_3^2d_1$ and 98.13.0 $=h_1^4h_6d_0e_0$ live. With the classes $N$ and $K$ of filtration 9 and 10 in $\pi_{99,53}(C\tau)$ one finds elements in the image of $p$ on both.
5. $M^2$ detects $\theta_{4.5}^2$ (IWX, Lemmas 5.31 and 7.144), so $h_0^3h_3x_{91,11}=M^2c_0$ is permanent, detecting $b=\epsilon\theta_{4.5}^2\in\pi_{98,53}$ if it is not hit. In $C\tau$ it is hit, by a $d_5$ on $h_2^2x_{93,8}$ (two tables). So $i(b)$ is 0 or the class of filtration 51. That one goes under $p$ to $\sigma\mu_9^{10}\in\pi_{97,54}$, which is not 0 by
   **Andrews–Miller, arXiv 1710.08018v1, Theorem 8.1** (p. 15): $\pi_{*,*}(\eta^{-1}S)=\mathbb F_2[\eta^{\pm1},\sigma,\mu_9]/(\sigma^2)$. As $pi=0$, $i(b)=0$ and $b=\tau c$. After subtraction of elements that τ kills (step 4), $c$ is detected by 98.14.1, and then τc by $e_0gA$ in filtration 14, or has filtration at least 16. Both contradict filtration 15.
6. So $M^2c_0$ or $e_0gA$ is hit. LWX leave only $M_1h_2$ as a source: one class dies in either case, and the order is $2^6$.
   *Which one is open.* LWX's row 2052743, from the cofibre of 2, excludes only a $d_7$ onto $x_{98,14}$, alone or with $e_0gA$: the image of $e_0gA$ in $C2$, (98,14)[2], is hit there by a $d_3$ on (99,11)[1], so $C2$ does not see a $d_7$ onto $e_0gA$. In $C\nu$ the image of $M_1h_2$ is permanent, so the class that is hit in the sphere is hit there by a shorter differential, and LWX leave only $x_{99,9}[0]$ as its source: $d_5$ onto $e_0gA[0]$, or $d_6$ onto $M^2c_0[0]$.
   An earlier version of this step concluded the $d_8$ from the row; that was wrong.

*Weak points.* (a) The two machine rows behind $d_5(X)$: $d_3(h_0x_{97,10})$ and $d_3$ on (100,14)[0] in $C\nu$ (proof rows 293060 and 1978910). (b) The blind tests of single steps gave few firm answers, all right.
*What would refute it:* $x_{101,8}[0]$ permanent or with another differential than $d_4$ onto $X[0]$ in the complex CW_eta_nu; or $x_{99,9}[0]$ hitting neither $M^2c_0[0]$ ($d_6$) nor $e_0gA[0]$ ($d_5$) in $C\nu$. LWX leave all this open.

## 12. Stem 108: the order $2^3$ (2026-12-26; ours, unrefereed)

**Claim.** $h_0x_{108,6}$ (108,7) is not a permanent cycle. LWX leave four permanent classes in stem 108, one of which $D_{11}$ (109,5) kills (IWX's table of $C\tau$), and only $h_0x_{108,6}$ open. So the order is $2^3$.

**Lemma.** Let $a\in\mathrm{Ext}(S)$ have $d_2(a)=b$, with $h_0b=0$, and let $x=h_0a$. If $x$ is a permanent cycle, then some class $z\in\mathrm{Ext}(C2)$ over $b$ is a permanent cycle.

*Proof.* Let $S_k$ be the Adams tower and $s$ the filtration of $a$. Lift $a$ to $\tilde a\in\pi(S_s/S_{s+2})$ with boundary $y\in\pi(S_{s+2})$ detected by $b$. Multiplication by 2 factors through $m:S_k\to S_{k+1}$. So $m(\tilde a)\in\pi(S_{s+1}/S_{s+3})$ is detected by $x$ and has the boundary $m(y)\in\pi(S_{s+3})$. If $\xi\in\pi(S_{s+1})$ is detected by $x$, then
(after a change of ξ by a boundary) $m(\tilde a)-\xi$ comes from $h\in\pi(S_{s+2}/S_{s+3})$. So $m(y)$ is the boundary of $h$, and its image $2y$ in $\pi(S_{s+2})$ is 0. Hence $y$ lifts to $\pi(C2\wedge S_{s+2})$, and the lift is detected by a class over $b$. ∎

*Application.* $a=x_{108,6}$ has $d_2(a)=h_0x_{107,7}=b$ (LWX), $h_0b=0$. $\mathrm{Ext}(C2)$ in (108,8) has dimension 1, so $z$ is unique. In $\mathrm{Ext}(C2)$ one has $h_2z=i(x_{111,9,2})$. In the sphere $d_5(x_{111,9,2})=h_2x_{107,13}$ (LWX, proof row 2419585), and the image of this target in $C2$ is not hit earlier. So $h_2z$ is not permanent, and
neither is $z$; LWX also have $d_5(z)$ directly (row 2434786). By the lemma $h_0x_{108,6}$ is not permanent. That the differential is $d_4$ onto $h_0^2\Delta h_6g$ (107,11) follows over $\mathbb C$, where a second, longer argument through $C\tau$ gives the same.

*Tests.* The lemma for 2, η, ν and σ on all classes to stem 90: 334 cases in which $x$ is permanent, and never a contradiction; 134 in which it says that $x$ dies, all right. To stem 126 it contradicts no row of LWX, and $h_0x_{108,6}$ is the only class open there that it decides. About 550 further cases were not evaluated. LWX's own rules are close to the lemma, so
the agreement is less independent than it looks.

*Weak point.* The machine row $d_5(x_{111,9,2})=h_2x_{107,13}$. *What would refute it:* $d_3(h_3x_{99,7}[2])=0$ in $C\eta$, which LWX leave open.

## 13. Stems 95 and 96: the orders $2^{16}$ and $2^{10}$ (2026-12-26; ours, unrefereed)

**Claim.** $x=\Delta_1g_2$ (96,8) is a permanent cycle. With $h_2g_3$, $h_1x_{94,8}$ and $ph_6$ (`stem-bounds.md` §6) nothing is open any more in these stems: 16 classes in stem 95, 6 of them the image of J, and 10 in stem 96. Read by a second instance with the task to refute it.

LWX leave $d_3$ into (95,11), $d_8$ into (95,16) and $d_{11}$ into (95,19). Let $A=h_2x_{92,10}$ and $B=h_0x_{95,10}$ in (95,11); $\hat x\in\pi_{96,50}(C\tau)$ detected by $i(x)$.

1. *If $d_3(x)=0$, then $x$ is permanent.* $p(\hat x)$ has weight 51. In filtration 11 it cannot be on $A$, $B$ or $A+B$, since τ times it would have to be hit. In 12 to 19 there is nothing permanent of this weight that survives: 95.12.0 and 95.14.1 are hit; τ·95.16.1 is classically $\Delta h_2^2Mg$, which supports a $d_4$; $\tau^5g^3m$ supports a $d_4$ over $\mathbb C$, from $d_4$ on $g^2m$. So $p(\hat x)\in F^{20}$. The only possible crossing, 96.6.0, has
   no target. So $d_8$ and $d_{11}$ are 0. As $h_2x$ is permanent and $h_2A\ne0$ survives to $E_3$, $d_3(x)$ is 0 or $\tau B$.
2. *Assume $d_3(x)=\tau B$.* Then $b=p(\hat x)$ is detected by $B$, and $\eta\,i(b)\ne0$ in filtration exactly 13: in `algnov`'s table of $C\eta$ modulo τ a $d_3$ says that η times an element on $i(B)$ is this class; the σ-products of the machine table say the same.
3. $h_1x$ is permanent in weight 51; let $z$ be detected by its τ-free part 97.9.1. Then $i(z)=\eta\hat x+\delta G+h$ with $\delta\in\{0,1\}$, $G$ the class of filtration 11 in $\pi_{97,51}(C\tau)$ and $h$ in filtration 51. Apply $i\circ p$: $0=\eta\,i(b)+\delta\,ip(G)$ up to filtration 51. So $\delta=1$.
4. In $\pi_{98,52}(C\tau)$ the element $\eta^2\hat x$ is 0 up to filtration 52, and $\eta G$ has filtration 12 (both tables, for every choice of $\hat x$ and $G$). So $i(\eta z)$ has filtration exactly 12.
5. Therefore $\eta z$, up to τ times an element on 98.10.1, is detected by τ·98.11.1, classically $h_2x_{95,10}$: nothing else of weight 52 in filtration 9 to 12 survives, and in $F^{13}$ the image would have higher filtration.
6. The image of $h_2x_{95,10}$ in $\mathrm{Ext}(C\eta)$ is not 0, and nothing hits it. So $\eta z$ has a nonzero image in $\pi_{98}(C\eta)$, but the composite $S\xrightarrow{\eta}S\to C\eta$ is 0. Contradiction; so $d_3(x)=0$.

*A consequence.* $h_3\Delta_1g_2$ (103,9) is a product of permanent cycles. It was the only open class that could hit something in stem 102, so the order there is $2^9$, and the lower end in stem 103 rises to $2^8$. `scripts/tables/ext_published_ranges.py` counts with it.

*Weak points.* (a) In step 6 the critical source is $x_{99,7}[0]$ in (99,7) of $C\eta$. That its $d_4$ does not hit $h_2x_{95,10}$ is a machine row of LWX (2528046, with 207627 and 2467966 behind it); equivalently, η times an element detected by $d_0gh_6$ is not detected by $h_2x_{95,10}$. We followed the rows and found no fault, but have no proof of our own.
(b) The permanence of 97.9.1 over $\mathbb C$ is from our engine. (c) The blind test is thin: two known cases right, none wrong, the others without an answer, and no known case to stem 90 reaches a verdict through the steps 4 to 6. (d) If $ph_6$ were not permanent, the orders would be $2^{15}$ and $2^9$.
*What would refute it:* a $d_3$ on $i(\Delta_1g_2)$ in $C\nu$ or $C\sigma$, or on $h_3\Delta_1g_2$ in the sphere. LWX leave these open.

## 14. Stem 101: the order $2^7$ (2026-12-26; ours, unrefereed)

**Claim.** $x_{101,7}$ (101,7) is a permanent cycle. LWX leave six permanent classes in stem 101 and only $x_{101,7}$ open ($d_9$ onto $g\Delta^2d_1$); so the order is $2^7$, and $g\Delta^2d_1$ survives in stem 100. Read by a second instance with the task to refute it. None of §§10 to 13 is used.

Let $i:S\to C\sigma$ and $q:C\sigma\to S^8$ be the maps of the cofibre of σ. $(n,s)[k]$ is class $k$ of LWX's table.

1. *$D_{11}$ (109,5) is not permanent*: its $d_5$ contains $h_1\Delta h_6g$, because it is not zero in $C\tau$ (§3). The class $h_0h_3x_{101,8}$ of the same place survives.
2. *$i(D_{11})$ is a permanent cycle in $C\sigma$.* $d_2$ to $d_4$ vanish by naturality. $d_5$: both classes of (108,10) are multiples of $h_3$. $d_6$ has no target left. $d_7$ and $d_8$: $i(D_{11})$ is the image of $z=(115,5)[0]$ of LWX's complex CW_eta_nu_sigma, and $d_7(z)=d_8(z)=0$, if $d_4(z)$ does not contain $x_{114,9}[0]$.
   $d_{11}$ onto the class $t$ of $g\Delta^2d_1$ on the top cell: a map $f$ from $C\sigma$ to a suspension of CW_nu_sigma takes $i(D_{11})$ to 0 and $t$ to $(115,17)[1]$ (computed from LWX's map file), and that class is not hit by any $d_r$ with $r\le10$. $d_{15}$ onto $g^5$: excluded by tmf. The other places are empty on the page in question.
3. *A nonzero element of $\pi_{101}$ killed by σ.* Let $\hat x\in\pi_{109}(C\sigma)$ be detected by $i(D_{11})$ and $w=q(\hat x)$; so $\sigma w=0$. If $w$ were 0, $\hat x$ would come from $\pi_{109}(S)$, from an element of filtration at most 5. There is only $D_{11}$, against step 1. The same holds after a change of $\hat x$ by anything of filtration above 5.
4. *Only $x_{101,7}$ can carry it.* The surviving classes of stem 101 are $h_1xh_6$ (7), $h_1^2x_{99,7}$ and $h_0x_{101,8}$ (9), $g_2Q_2$ (11), $g^2A$ (14), $h_2x_{98,14}$ (15). All but $h_0x_{101,8}$ are under $q$ the image of a permanent class of $C\sigma$ of filtration above 5, so they can be subtracted from $w$ one after another;
   and $h_0x_{101,8}$ cannot lead $w$, because $h_3h_0x_{101,8}=h_0h_3x_{101,8}$ survives. So $w$ is detected by $x_{101,7}$ or $x_{101,7}+h_1xh_6$, and as $h_1xh_6$ is permanent, so is $x_{101,7}$. ∎

*Tests.* The form "the class dies, its image in the cofibre of 2, η, ν or σ is permanent, nothing survives in lower filtration": to stem 90 it names the class 24 times, all rightly, and is silent 26 times. Without the condition on lower filtration it was wrong 15 times; $D_{11}$ satisfies it.

*Weak points.* (a) That $d_4(z)$ does not contain $x_{114,9}[0]$ rests on one machine row of LWX (2412585, by their Generalized Leibniz Rule) and the $d_4$ in CW_2_eta behind it. We have no second proof. (b) The lift of $g_2Q_2$ to $C\sigma$ is a machine result (rows 2073552 to 2073582). (c) $d_5(D_{11})\ne0$ comes from two machine tables of $C\tau$, that of Isaksen–Wang–Xu and ours.
*What would refute it:* another differential than $d_5((109,7)[1])=(108,12)[1]$ in $C\sigma$, which LWX leave open.

## 15. Stem 108: the group $(\mathbb{Z}/2)^3\oplus\mathbb{Z}/3$ (2026-12-26; ours, unrefereed)

**Claim.** The 2-primary part, of order $2^3$ by §12, is $(\mathbb{Z}/2)^3$. Read by a second instance, as are §§16 and 17.

If every class of $E_\infty$ detects some element of order 2, these elements generate the group, by induction on the filtration, and as it is abelian every element has order at most 2. A permanent class of $C2$ on the top cell over $x$ gives an element of order 2 on $x$. In stem 109 of $C2$ there are such classes, permanent in LWX's table with all differentials decided:
$h_4g_3\langle h_1[1]\rangle$ (109,6) over $h_1h_4g_3$ (108,6); $h_3^2x_{95,7}[0]$ (109,9) over $h_0h_3x_{101,8}$ and $\Delta h_6g\langle h_1[1]\rangle$ (109,10) over $h_1\Delta h_6g$, the two classes of (108,10), so that it does not matter which combination $D_{11}$ kills; $x_{107,12}\langle h_1[1]\rangle$ (109,13) over $h_1x_{107,12}$ (108,13).
The number of classes of $C2$ in stem 109 agrees: $8=5+3$, with $\pi_{109}=(\mathbb{Z}/2)^4\oplus\mathbb{Z}/4$ at 2.

*Odd part.* $\mathbb{Z}/3$, generated by $\beta_2\beta_{6/3}$ (Ravenel, Table A3.4, p. 369); his Theorem 7.5.3 ends at 106, and our table of the Adams–Novikov spectral sequence leaves the same order (`odd-primes.md` §3). Nothing at $p\ge5$.

*Weak point.* The order (§12). *What would refute it:* a differential on one of the lifts.

## 16. Stem 102: the group $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^7\oplus(\mathbb{Z}/3)^2$ (2026-12-26; ours, unrefereed)

**Claim.** The 2-primary part, of order $2^9$ by the consequence in §13, is $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^7$. The nine classes have the filtrations 6, 8, 8, 10, 10, 12, 13, 13, 17. Let β be an element of stem 95 detected by $h_1x_{94,8}$ (95,9), and $A=h_2x_{92,10}$, $B=h_0x_{95,10}$ in (95,11).

1. *$2\beta$ is detected by $B$, for every β.* If an element on $b$ has twice itself in $F^k$, some lift of $b$ to $\mathrm{Ext}(C2)$, in filtration $s$, survives to $E_{k-s}$, and its next differential is the image of the class of $2\beta$. The lift here is $(96,9)[0]=x_{94,8}\langle h_1[1]\rangle$, with $d_2=0$ and $d_3=h_1x_{92,10}\langle h_1[1]\rangle\ne0$.
   Elements of $\pi_{96}(C2)$ of lower filtration over β begin on the bottom cell, with permanent classes, and can be subtracted. So $2\beta\ne0$ has filtration 11. $A$ has a nonzero image in $\mathrm{Ext}(C2)$, so with $A$ or $A+B$ the lift would have a $d_2$.
2. *$\sigma\beta$ has order 4.* It is detected by $h_1h_3x_{94,8}$ (102,10), and $2\sigma\beta$ by $h_3B$ (102,12), which is not zero and not hit: the only sources, $x_{103,7}$ and $h_3\Delta_1g_2$, are permanent (`stem-bounds.md` §6 and §13). Twice an element of stem 95 of filtration 11 or more is twice an element of the image of $J$, so $4\beta=2j$, and $2\sigma j$ has filtration at least 45, where $\pi_{102}$ is 0.
3. *Every other class detects an element of order 2.* For the filtrations 6, 8, 8, 10, 12 and 17 LWX's table has permanent lifts to $C2$. Let $a$ be detected in filtration 13. Then $2a$ could only be on (102,17). But $h_2$ times that class is $h_0^2P^2jh_6$ (105,18), which survives, so $2\nu a$ would have filtration exactly 18;
   and $\nu a\in F^{14}$, while stem 105 has nothing in the filtrations 14 to 17, so $\nu a\in F^{18}$ and $2\nu a\in F^{19}$. Contradiction.
4. So $2\pi_{102}$ is generated by $2\sigma\beta$ and has order 2. With the order $2^9$ this is the group.

*Odd part.* $(\mathbb{Z}/3)^2$, generated by $\beta_1^2\beta_{6/3}$ and $\beta_1x_{92}$ (Ravenel, Table A3.4). Nothing at $p\ge5$.

*Weak points.* That $h_1x_{94,8}$, $x_{103,7}$ and $h_3\Delta_1g_2$ are permanent cycles, all three by arguments of ours. If one of the last two were not, a class of stem 102 would be hit. *What would refute it:* a differential onto (102,12).

## 17. Stem 96: the group $\mathbb{Z}/8\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^3$ (2026-12-26; ours, unrefereed)

**Claim.** This is the group, of order $2^{10}$ (§13); there is no odd torsion. The classes are $ph_6$ (5), $h_0ph_6$ (6), $\Delta_1g_2$ and $h_1\Delta h_1h_3h_6$ (8), one in 12, $h_0$ times it (13), $x_{96,15}$ (15), $h_0x_{96,15}$ (16), $h_1P^3c_0h_6$ (17) and the image of $J$ (47). Of the results of this section the one with the weakest support.

1. *An element δ on $\Delta_1g_2$ has $4\delta\ne0$.*
   - *Transfer.* Let $\delta\in\pi_{n,w}(S)$ have filtration $s$, and let $i(k\delta)\in\pi_{n,w}(C\tau)$ be nonzero of filtration $t$. Then $k\delta$ has filtration at most $t$. If $E_\infty$ of the sphere over $\mathbb{C}$ has no τ-torsion class in degree $(n,w)$ and the filtrations $s+1$ to $t$, then $k\delta$ is not killed by a power of τ, and $k$ times the classical element is not zero.
   - *The lift.* $\Delta_1g_2$ is permanent over $\mathbb{C}$ in its own weight 50: §13 excludes the $d_3$ there, and in weight 51 nothing of stem 95 is left for the longer ones but a class of filtration 51, which is removed by a change of $\hat x$. So $i(\delta)=\hat x$.
   - *The torsion.* In (96, weight 50) and the filtrations 9 to 16 there are on $E_\infty$ exactly the four classical classes in 12, 13, 15 and 16; none is τ-torsion. Every classical element on $\Delta_1g_2$ is the realization of one of weight 50, up to the image of $J$, which has order 2.
   - *The computed value.* **In $\pi_{96,50}(C\tau)$, $2\hat x$ is detected by $x_{96,15}$ and $4\hat x$ by $h_0x_{96,15}$**: `algNovikov-machine.csv` and `algNovikov-Einfty.csv` of Isaksen–Wang–Xu, and our `algnov`, in which all 32 elements over $\hat x$ have order 8.
2. *Where it goes.* $2\delta$ cannot be on the class in 12, since η times that class is not zero (97,13). If it is on the one in 13, change δ by an element on 12. Then $2\delta$ is on (15), $4\delta$ on (16), and $8\delta=0$, because neither the class in 17 nor the image of $J$ is divisible by 2 (by step 3).
3. *Six summands.* $C2$ has 13 permanent classes in stem 97, none of which can be hit, and the open class $x_{97,7}[0]$ over $\Delta_1g_2$, which by step 1 is not permanent. $\pi_{97}=(\mathbb{Z}/2)^7$, so $\pi_{96}$ has rank $13-7=6$, and $2\pi_{96}$ has order $2^4$, detected in 6, 13, 15 and 16.
4. *$4\pi_{96}$ has order 2.*
   - For $z$ on the class in 12: $2z$ is on 13, where an element of order 2 lies, so $4z\in2F^{15}=\{0,4\delta\}$.
   - For $x$ on $ph_6$: over $\mathbb{C}$ choose $X\in\pi_{96,50}$ with $2i(X)=0$. Then $2X=\tau X'$ with $X'$ of weight 51, where filtration 8 is empty, and $X'$ is on $h_1h_6d_1$. Let $\alpha_6\in\langle\kappa_1,2,\theta_5\rangle$ be detected by $h_6d_1$ (Isaksen–Wang–Xu, Table 5). Then classically $2X=\eta\alpha_6+cz+F^{13}$.
     Now $\eta\alpha_6=\langle\eta,\kappa_1,2\rangle\theta_5$ lies in $\pi_{34}\theta_5$, and $\eta\,\pi_{34}\theta_5\subset F^{14}$ by LWX's table of the cofibre of $\theta_5$. As $2\eta=0$, multiplication by η gives $0=c\,\eta z$ modulo $F^{14}$, and $\eta z$ is on (97,13). So $c=0$, and $4X\in2F^{13}=\{0,4\delta\}$.
5. Rank 6, order $2^{10}$ and $4\pi_{96}=\mathbb{Z}/2$ leave $2\pi_{96}=\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$, and so $\pi_{96}=\mathbb{Z}/8\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^3$.

*Weak points.* (a) The computed value in step 1. **Without it three groups remain possible:** the one claimed, $(\mathbb{Z}/4)^3\oplus(\mathbb{Z}/2)^4$ and $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$. We have no direct proof of what it is equivalent to, $d_8(x_{97,7}[0])=x_{96,15}[0]$ in $C2$, which LWX leave open.
(b) The order (§13). (c) The transfer gives 26 right answers and no wrong one for hidden extensions by η, ν and σ to stem 90 and is silent in 266 cases; for the factor 2, which is used here, all nine cases are silent. *What would refute it:* $x_{97,7}[0]$ permanent in $C2$, or a τ-torsion class of (96, weight 50) that the tables miss.

## 18. Narrower ranges in the stems 116, 119, 120, 127 and 128 (2026-12-26; ours, unrefereed)

**Claim.** The exponent of 2 in the order is 8 to 9 in stem 116, 8 to 14 in 119, 4 to 7 in 120, 15 to 24 in 127 and 6 to 20 in 128. A second and a third instance of Claude read the argument with the task to refute it, each with a program of its own; the reading of the third, with its program: [`stems-second-reading-116-128.md`](stems-second-reading-116-128.md). The lower end 4 in stem 120 had its first proof there and has been read once more, without a new check of the table entries it uses.

**The rule.** Let $F^v\subseteq\mathrm{Ext}$ be the image of $\mathrm{Ext}_{\mathbb C}$ in weight $v$; it grows when $v$ falls. If a classical class $z$ lifts to a class of weight $v$ over $\mathbb C$ that lives to $E_r$, then $d_r(z)\in F^v$ modulo what shorter differentials hit, by naturality.
If moreover no differential of $C\tau$ shorter than $d_r$ arrives at the target in weight $v$, and the lift is a multiple of τ or $C\tau$ has no $d_r$ on it, then the value over $\mathbb C$ is $\tau y'$, so $d_r(z)\in F^{v+1}$. A target whose weight is exactly $v$ is then excluded.
The lift can lose weight on the way: at each earlier page by the order of the τ-torsion at the target of $d_m$ in weight $v$, and by the weight of the sources of earlier boundaries there. After each loss the condition on these sources is checked again for the smaller weight.

**What it excludes.**

| Stem | No undetermined differential hits | because |
|---|---|---|
| 116 | (116,20), (116,21) | weight 60; the lifts from (117,7) and (117,10) keep weight 60 |
| 119, 120 | $h_0x_{119,22}$ (119,23), from (120,16) | weight 62; it was the last target of $h_4x_{105,15}+h_3^2x_{106,14}$, which is therefore permanent |
| 120 | $h_1x_{119,20}$ (120,21) | weight 62 |
| 127, 128 | $h_1x_{126,17}$ (127,18), from (128,12); $h_1x_{126,18}$ (127,19); (127,21) | weights 66, 66, 65; so $[H_1]x_{66,7}$ and $x_{128,12}$ (128,12) are permanent |

**Stem 120, the other two steps.** $d_4(d_0x_{107,12})=x_{120,20}$, perhaps plus $h_0^2d_0x_{106,14}$: in the cofibre of 2, and also in that of σ, the image of $d_0x_{107,12}$ has a $d_4$ onto the image of $x_{120,20}$, which is not hit before. This lowers the upper end to 7.
And $g^6$ (120,24) is not hit: $\bar\kappa^6\ne0$ (Behrens, Hill, Hopkins and Mahowald, Proposition 12.1). If $g^6$ were hit, $\bar\kappa^6$ would have filtration at least 25, where only the image of $J$ (120,59) is left; an element detected there is not zero in the $K(1)$-local sphere, but $\pi_{20}L_{K(1)}S=0$. This gives the lower end 4.

**Tests.** The rule allows all 653 known differentials $d_r$, $r\ge3$, to stem 130. 370 of them would notice a rule that claims one weight more, and 252 a rule without the loss from torsion; the loss from boundaries is tested by three only. The data set does not use $C\tau$ or weights as an input.

*Weak points.* (a) Four entries of our own table of $C\tau$ (`algnov`), at (119,23), (120,21), (127,18) and (127,19) in the weights 62 and 66, have no published table to compare with. Without them the exponent would be 2 to 7 in stem 120 and 14 to 24 in 127, and 119 and 128 would keep the old ranges; 116 does not use them. The known differentials force 370 arrivals in that table, and none is missing.
(b) The $d_4$ in the cofibres of 2 and σ are machine rows of LWX.
*What would refute it:* a differential onto one of the classes of the table.

**Added on 2026-12-27** (Konrad's word of that day; ours, unrefereed, read by a second instance of Claude with a program of its own): 7 to 9 in stem 112, 7 to 10 in 113, 3 to 9 in 121, 16 to 24 in 127 and 9 to 20 in 128. The sharper count of the same day (`stem-bounds.md` §6) gives 5 to 10 in 117, 7 to 9 in 121 and 10 to 20 in 128 from the same inputs.
- *112, 113.* In the complex CW_2_A_eta of LWX $d_6(x_{113,10})$ contains $x_{112,16}$. So $x_{113,10}$ supports a differential, and each of the two stems loses a class at the upper end.
- *121.* $d_4(d_0x_{107,12})$ contains $x_{120,20}$ (above), so $d_0x_{107,12}$ (121,16) does not survive: the upper end falls to 9.
- *128, lower end.* Both classes of (128,11) are permanent: the rule excludes $d_7$ onto $h_1x_{126,17}$ and $d_8$ onto $h_1x_{126,18}$ (weights), and $d_{10}$ onto (127,21). In $C\tau$ no differential arrives at $x_{128,18}$ (weight 65), $x_{128,20}$ and $h_1x_{127,16}$ (weight 66), so stem 129 does not hit them. The count then gives $2^9$.
- *127, lower end.* $x_{127,16}$ (127,16) has weight 65 and is not hit for the same reason: $2^{16}$.
- **Weak point:** without the table of $C\tau$, which in these stems is ours alone, only $2^8$ and $2^{15}$ are left. The rule was tried on 499 known differentials; none violates it, and 325 of them would show an error of one in the weight. The details are in [`stems-second-reading-116-128.md`](stems-second-reading-116-128.md) §§6 and 7.

## 19. Stem 105: the group $(\mathbb{Z}/2)^6$ (2026-12-27; ours, unrefereed)

**Claim.** $\pi_{105}^s\cong(\mathbb{Z}/2)^6$. The order at 2 is that of `stem-bounds.md` §6. $K$ is the kernel of $\pi_*S\to\pi_*L_{K(1)}S$, an ideal and here a complement of the image of $J$. $E_\infty$ in stem 105: filtrations 10, 18, 18, 21, and 52, 53 for $J$. $\{x\}$ is an element detected by $x$.

1. **$\sigma u$ has filtration 10.** Let $u\in K_{98}$ be detected by $h_2x_{95,7}$ (98,8). In $C\sigma$ the class over it, (106,8)[1], has $d_2=i(g_2(A+A'))$. So $\sigma u$ is detected by the surviving class of (105,10); the ambiguity $h_3^2x_{91,8}$ does not matter.
2. **$2\sigma u=0$.** $2\nu u=0$, since all of $F^9\pi_{101}$ over $h_2^2x_{95,7}$ is generated by elements of order 2 (lifts to $C2$). But $\nu\{h_2x_{95,10}\}$ is detected by $g^2A$ (101,14), by a $d_3$ in $C\nu$, and $\nu\{x_{98,14}\}$ by $h_2x_{98,14}\neq0$.
   So $2u$ is 0 or $e=\bar\kappa\{e_0A\}$, up to an element of filtration 15 that $\sigma$ kills. And $\sigma\bar\kappa\in K_{27}=0$.
3. **Nothing is divisible by 2.** $2\pi_{105}=2F^{18}$ is 0 or generated by an element $w$ on $g^3\Delta h_1g$ (105,21). Now $z=\sigma u$ has order 2, so it lifts to $\pi_{106}(C2)$; the lift can only be detected by $g_2[H_1][0]$ (106,9), after subtracting a multiple of $i\{C_1\}$. So this class is permanent. It and $i(C_1)$ were the only classes of stem 106 in $C2$ with an open differential.
   So $i(g^3\Delta h_1g)$ is not hit, $i(w)\neq0$, and $w$ is not divisible by 2. Hence $2\pi_{105}=0$.
4. **Odd primes.** Nothing: Ravenel's Tables A3.4 (p. 369) at 3 and A3.5 (p. 370) at 5 have no entry in stem 105; at 7 to 23 the $E_2$ page of our tables is 0 there; for $p\geq11$ the cokernel of $J$ begins in stem $2p(p-1)-2\geq218$; 106 is not divisible by 4, so there is no image of $J$ at an odd prime.

The group of stem 98 and §11 are not used. **Checked:** a second instance of Claude built the proof again with a program of its own and could not refute it; the last step is its shorter version.
Lin, Wang and Xu have the image of $g_2[H_1][0]$ permanent in CW_2_eta, which agrees. The two kinds of step were tried on 35 cases up to stem 90: never against the known group, 3 open; the cases are not independent of the data. **Weakest points:** $C_1$ is a permanent cycle by an argument of ours, and the rows in $C2$, $C\nu$ and $C\sigma$ are machine results that we did not prove again. A differential on $g_2[H_1][0]$ in $C2$ would refute it.

## 20. Stem 106 contains $\mathbb{Z}/4$ (2026-12-27; ours, unrefereed)

The only class of $C2$ over $C_1$ (106,6) is (107,6)[0], with $d_2=i(h_3x_{99,7})$, and $\mathrm{Ext}$ is 0 in (106,7). So $2\{C_1\}$ is detected by $h_3x_{99,7}$ (106,8). Nothing hits this class: $d_4$ on (107,5) goes to $h_0h_3x_{99,7}$, and (107,6) is open only from $d_6$ on.
So $\{C_1\}$ has order at least 4, and the group contains a $\mathbb{Z}/4$. A second instance of Claude read it. **Weakest point:** $C_1$, as in §19. The order stays $2^4$ to $2^6$.

## 21. Short lists for 95, 98 and 101 (2026-12-27; ours, unrefereed)

At 2, given the orders of §§11, 13 and 14:

| Stem | One of |
|---|---|
| 95 | $\mathbb{Z}/64\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^6$, $\mathbb{Z}/64\oplus(\mathbb{Z}/4)^3\oplus(\mathbb{Z}/2)^4$, $\mathbb{Z}/64\oplus\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$, $\mathbb{Z}/64\oplus\mathbb{Z}/8\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^3$ |
| 98 | $(\mathbb{Z}/2)^6$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$ |
| 101 | $(\mathbb{Z}/2)^7$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$; settled in §23: the first |

- **98.** Every other class carries an element of order 2, and $2u\in\{0,e\}$ (§19, step 2). If $d_0gMg$ (99,18) survives, then $\eta e\neq0=2\eta u$, and the group is $(\mathbb{Z}/2)^6$. If $2u=e$, then $d_9(h_3x_{93,8})=d_0gMg$, and one of three differentials onto the bottom cell of the complex CW_sigma_nu_eta is not zero:
  $d_6$ of (100,12)[0], $d_5$ of (100,13)[2,3], $d_4$ of (100,14)[0]. We could not exclude them. The other direction has a gap.
- **101.** The images in $C2$ of the classes of filtration 9, 9, 11 and 14 cannot be hit; the open sources are (102,7)[0] from $d_8$ and (102,8)[0] from $d_7$. So $2\pi_{101}\subseteq F^{15}=\mathbb{Z}/2$.
- **95.** $\mathbb{Z}/64$ is the image of $J$, and $K$ has order $2^{10}$. $F^{11}K$ is elementary abelian of order $2^5$. An element on $d_1h_6$ has order 2; twice the one on $h_1x_{94,8}$ is $b$, on a class of $F^{11}$. With $c$ on $h_2g_3$ and $D$ on $\Delta h_1h_3h_6$ the group depends on $v=4c$ and $w=2D$ in $F^{11}K$ only: whether $v=0$, and on the span of $v,w,b$.
  This leaves five groups; [`stem-95-two-groups.md`](stem-95-two-groups.md) excludes two of the four in the table, those with $w\notin\{0,b\}$. The fifth, $\mathbb{Z}/64\oplus\mathbb{Z}/8\oplus(\mathbb{Z}/2)^7$, needs $v$ on the class of $b$; then $\sigma v\neq0$, but $\sigma v=4\sigma c=0$, because $\pi_{102}$ has exponent 4 at 2 (§16, which does not use this list).

A second instance of Claude read all three with a program of its own. **Weakest points:** the orders; for 98 the $d_3$ in $C\nu$ of §19; for 101 that the shorter differentials on the two open sources vanish, which LWX say.

## 22. Five differentials, and narrower ranges in 113 to 115 and 124 to 127 (2026-12-27; ours, unrefereed)

| Stem | Exponent | Before |
|---|---|---|
| 113 | 7 to 8 | 7 to 10 |
| 114 | 6 to 8 | 6 to 11 |
| 115 | 12 to 13 | 12 to 14 |
| 124 | 6 to 7 | 5 to 7 |
| 125 | 2 to 4 | 1 to 6 |
| 126 | 5 to 8 | 3 to 10 |
| 127 | 18 to 24 | 16 to 24 |

LWX leave the five differentials open and have the four targets in the stems 113, 114 and 125 (filtration 25) as permanent. $(n,s)[k]$ is class $k$ of their table.

1. **$d_5(x_{114,12})=h_0^2h_3x_{106,14}$**, (114,12) → (113,17). Over ℂ the class has weight 59, up to a multiple of $\tau^2$. The shorter differentials vanish: classically LWX have them as 0, and in this weight their targets have no τ-torsion. So it lives to $E_5$. In $C\tau$ its image has a $d_5$ whose value is not 0 there: the image of $h_0^2h_3x_{106,14}$, up to a class that a $d_2$ hits.
   Classically the value is not hit before either: the sources of a $d_3$ into its place, in (114,14), have weight at least 60, so what they hit in weight 59 is a multiple of τ and goes to 0 in $C\tau$; and what the $d_2$ hit goes to classes that are hit in $C\tau$. $h_0^2h_3x_{106,14}$ is the only class left in the place.
2. **$d_5(x_{114,6})=h_1^2x_{111,9}$**, perhaps plus $h_1x_{112,10}$, (114,6) → (113,11). The boundary of the complex CW_nu_eta_2 onto the cofibre of ν, on cells, takes $D_{11}$ to $x_{114,6}$ and $h_1\Delta h_6g$ to $h_1^2x_{111,9}$ (LWX's map file). $d_5(D_{11})$ contains $h_1\Delta h_6g$ (§3). One class of the place dies in either case.
3. **$d_4(D_1h_6)=h_2x_{111,9}$**, perhaps plus $h_1x_{113,9}$, (115,6) → (114,10). In the cofibre of η, LWX have $d_4$ of its image as (114,10)[0], the image of $h_2x_{111,9}$.
4. **$d_3(x_{126,6})$ contains $h_5x_{94,8}$**, (126,6) → (125,9). $h_2x_{126,6}=(129,7)[0]$ has $d_3=(128,10)[3]=h_2h_5x_{94,8}\neq0$. So $h_5x_{94,8}$, open with LWX, is permanent, dies, and hits nothing in stem 124.
5. **$d_4(x_{126,21})\neq0$**, (126,21) → (125,25). $d_0x_{126,21}=(140,25)[1]$ has $d_4=(139,29)[0]=d_0x_{125,25,2}\neq0$.

**126 and 127.** The weights (§18) exclude $d_{11}$ and $d_{12}$ on $x_{127,6}$, $d_{10}$ and $d_{11}$ on the classes of (127,7), and $d_9$ and $d_{10}$ on $h_2x_{124,7}$ (127,8). These are all that could hit $x_{126,17}$ and $x_{126,18}$. The last target of $h_2x_{124,7}$ was $x_{126,21}$, which is no cycle by step 5; so $h_2x_{124,7}$ is permanent.
Without this paragraph the ranges are 3 to 8 in 126 and 16 to 24 in 127.

**What rests on what.** Each line leaves out one input.

| Without | Ranges |
|---|---|
| 1 or 2 | 113: 7 to 9, 114: 6 to 9 |
| 3 | 114: 6 to 9, 115: 12 to 14 |
| 4 | 124: 5 to 7, 125: 1 to 5, 126: 5 to 9 |
| 5 (then $h_2x_{124,7}$ is open again) | 125: 2 to 5, 126: 4 to 9, 127: 17 to 24 |

**Checked.** A second instance of Claude read steps 3 to 5 and found step 1. Two more derived step 1 again, one from a translation of the bases computed anew, the other by hand from the tables. The last one read the rows of steps 2 to 5 again and counted the ranges with a second program. The exclusions for $x_{127,6}$ and (127,7) are from our weight program alone; for $h_2x_{124,7}$ there is also an argument with products by $h_1$.

*Weak points.* (a) Steps 1 and 2 use differentials in $C\tau$: for $D_{11}$ there is the published table of Isaksen, Wang and Xu, for $x_{114,12}$ only ours. (b) The paragraph on 126 and 127 uses our table of $C\tau$ alone. (c) Steps 3 to 5 rest on one machine row of LWX each.
*Open:* whether $h_1x_{113,9}$ (114,10) is permanent. Only a $d_8$ is left: LWX have no shorter one, and the weights exclude $d_9$ and $d_{10}$. If it is permanent, the exponent is 8 in stem 113 and 7 or 8 in 114.

## 23. Stem 101 at 2: the group $(\mathbb{Z}/2)^7$ (2026-12-27; ours, unrefereed)

**Claim.** $2\pi_{101}=0$ at the prime 2. With the order $2^7$ (§14) and no image of $J$ this is the group. At 3 our table leaves order $3^2$ (`odd-primes.md`); nothing is claimed there.

Let $W$ be LWX's complex CW_2_eta_nu_sigma, with cells in dimensions 0, 1, 3, 7 and 15. $(n,s)[k]$ is class $k$ of their table, $x\langle0\rangle$ the class of $x$ on the bottom cell.

1. **Reduction.** By §21, $2\pi_{101}$ lies in filtration 15, so only an element on $b=h_2x_{98,14}$ (101,15) can be divisible by 2. It is not, if $b\langle0\rangle$ is not hit in $C2$, for then its image there is not 0. LWX leave two sources: $y=h_3x_{95,7}\langle0\rangle$ (102,8)[0] from $d_7$ and $z$ (102,7)[0] from $d_8$. All other classes of stem 102 of filtration at most 13 are permanent or have their differential.
2. **In $W$**: $y$ goes to $h_3x_{95,7}\langle0\rangle=(102,8)[0]$, $z$ to (102,7)[3], $b$ to $(101,15)[1]\neq0$ (computed from the map files).
3. **$d_7(y)$ goes to 0 in $W$.** Work with $\mathbb{F}_2$-synthetic $W$-modules. LWX have $d_5(x_{95,7}\langle0\rangle)=h_2x_{91,11}\langle0\rangle=(94,12)[1]$, with $x_{91,11}\langle0\rangle$ permanent. Lift $x_{95,7}\langle0\rangle$ to $W/\tau^4$; its boundary $D$ has filtration 12 and, for a suitable lift, reduces to $h_2x_{91,11}\langle0\rangle$. Let $X$ lift $x_{91,11}\langle0\rangle$. Then $D-\nu X=\tau G$, with $G$ in filtration 13.
   The only class of (94,13) supports a $d_2$, so $G=\tau G'$; in (94,14) only $[0]=Mg\langle29,4\rangle$ is permanent, so $G'$ reduces to 0 or to it. And $\sigma\nu=0$ synthetically: in stem 10 there is only $h_1Ph_1$, not hit, so nothing is τ-torsion. So the boundary of $\sigma$ times the lift is $\tau^2\sigma G'$, and $\sigma G'$ reduces to 0, since $h_3\cdot(94,14)[0]=0$ (computed).
   Now $\tau^6\sigma G'=0$, so $\sigma G'$ is the boundary of a class $w$ of (102,8) that lives to $W/\tau^6$, and $w-h_3x_{95,7}\langle0\rangle$ is permanent. Hence $d_7(h_3x_{95,7}\langle0\rangle)$ is the reduction of $\sigma G'$, which is 0.
   *A shorter reason* (found in the session of the conditional proofs; products and rows checked twice): $h_3x_{95,7}\langle0\rangle=f_1\cdot e$, where $e$ is the class (62,4)[0] of $W$ ([0] is its number, it is not on the bottom cell). LWX have $f_1$ (40,4) and $e$ as permanent cycles,
   so $h_3x_{95,7}\langle0\rangle$ is one too, and $d_7(y)$ goes to 0. This replaces the argument above and removes its part of weak point (b).
4. **Nothing shorter hits (101,15)[1] in $W$.** For $d_2$ to $d_6$ all sources are hit, permanent, or have a shorter differential, but one: $h_6v$, (102,12)[0], with $v=(39,11)[0]$. Its $d_3$ is 0: the boundary of $h_6$ is $2\theta_5$, up to $\tau$ times a multiple of $h_0^2h_5^2$; $v$ lives to $E_8$; $2v=0$ modulo $\tau^2$, as (39,12) and (39,13) are empty; and $h_0^2h_5^2v=0$ (computed). So $b\langle0\rangle$ is not 0 on $E_7$, and $d_7(y)=0$ in $C2$.
5. **$d_8(z)=0$.** (102,7)[3] is hit by a $d_2$, so $z$ is 0 on $E_3$ of $W$; by steps 3 and 4 $b\langle0\rangle$ is not 0 on $E_8$ of $W$: the other classes of (102,8) are hit or permanent. ∎

**Checked.** Two further instances of Claude read it with the task to refute it. One proved step 3 again without comparing two lifts; the other computed the images and products again and went through the sources of step 4 one by one. LWX's row for (102,11)[2], a source of a $d_4$, names no reason. It is not needed: the class is $h_4D_2$ times the permanent class (29,4)[0], and $d_2$ to $d_4$ vanish on $h_4D_2$.

*Weak points.* (a) The order (§14). (b) The rows of LWX for $W$, above all $d_5(x_{95,7}\langle0\rangle)$ and the $d_2$ on (94,13)[0] and (94,14)[1]; $h_3$ times these two classes is not 0. (c) No known differential tests a step like 3.
*What would refute it:* a differential onto $h_2x_{98,14}\langle0\rangle$ in $C2$.

## 24. The open classes once more, with the engine (2026-12-28; computed)

**Nothing in 95, 98, 104, 106 or 123 is settled.** What was tried, so that nobody repeats it:

1. *The engine alone* (`research/stems-procedure.md` §§11, 12), to stem 112, with the 78 factors: it decides none of the differentials in the table below. The run with the full Leibniz rule, which has had no second reading, does not either.
2. *Assume and refute.* Start from all facts of the engine to stem 112 with the classical data of Lin, Wang and Xu; add the table of the classical $d_2$, the products on the cofibres of 2, η and ν and the 78 factors; then assume one fate of one open class, draw all conclusions, and look for a contradiction. 55 fates of ten classes, each in one weight, about a minute each: 52 came to an end without a contradiction, three on $(112,8)$ ran out of time.

| Class | What stays possible besides permanent |
|---|---|
| $h_0h_3x_{97,7}$ (104,9) | $d_6$ |
| $h_0h_4g_3$ (107,6) | $d_6$, $d_9$ |
| $x_{107,7}$ (107,7) | $d_5$, $d_8$ |
| $\Delta h_6g$ (107,9) | $d_6$ |

The $d_{20}$ and $d_{43}$ that the engine leaves on (104,9) go into the image of $J$ and are excluded otherwise (§6).

- *What this means.* One wrong assumption at a time does not collide with anything that naturality, the products and the three cofibres know. These questions need another complex or an argument in homotopy.
- **98.** The three differentials of §21 are in the complex CW_sigma_nu_eta, which the engine does not have. Its own classes say as much as before: $M_1h_2$ (99,7) has $d_7$ or $d_8$ left, and $h_3x_{93,8}$ (100,9) may support the $d_9$ of §21.
- **95.** Orders are not in question, only $4c$ and $2D$ (§21). These are extensions, and the engine knows differentials only.
- **123.** $d_{12}$ lies beyond our tables for the cofibre of τ, which end at stem 112.
- **108, a cross-check.** With the new tables the engine finds by itself that $h_0x_{108,6}$ (108,7) supports a $d_4$, the step of §12. It uses facts of Lin, Wang and Xu, so this is not independent of their data; the chain of facts was not kept and not replayed.

## 25. Stem 95 at 2: the group stays open, and what $2D$ now depends on (2026-12-28; ours, unrefereed)

**This section alone leaves the four groups of §21.** That $\eta q\theta_5=0$, so that two remain, has a proof by another way in [`stem-95-two-groups.md`](stem-95-two-groups.md), without the $d_{10}$ below. Notation as there and in §13: $c$ on $h_2g_3$, $D$ on $\Delta h_1h_3h_6$, $\beta$ on $h_1x_{94,8}$, $b=2\beta$ on $B=h_0x_{95,10}$, $A=h_2x_{92,10}$; open are $4c$ and $2D$. Everything is modulo the image of $J$, and $i\colon S\to C\eta$ is the bottom cell.

**Claim.** Let $z\in\pi_{94}$ have Adams filtration at least 8. Then

1. $\eta z$ is not detected by $A$ or $A+B$;
2. if $\eta z$ is detected by $g^3m$ (95,19), then $d_{10}(h_2x_{93,8}[0])=g^3m[0]$ in the Adams spectral sequence of $C\eta$.

*Argument.*

- Let $Y_n$ be the $n$-th stage of a minimal Adams tower of $S$ (so $d_1=0$ in the sphere). In stem 96 every class of filtration at most 8 is a permanent cycle: $ph_6$ (`stem-bounds.md` §6), $\Delta_1g_2$ (§13), and the others by LWX. So $\pi_{95}Y_9\to\pi_{95}S$ is injective, and an equation in $\pi_{95}S$ between elements of filtration at least 9 already holds in $\pi_{95}Y_9$.
- Suppose $\eta z=x$ with $x$ detected by $t$. Then $i(x)$ is 0 already in $\pi_{95}(Y_8\wedge C\eta)$. So $t[0]$, if it is not 0 on $E_2(C\eta)$, is hit there by a differential from filtration at least 8. A source that is a boundary on $E_1$ changes nothing: it is permanent up to higher filtration.
- LWX have $A[0]$ and $g^3m[0]$ nonzero, permanent, and not hit by any differential they know. The only undetermined sources of filtration at least 8 in stem 96 of $C\eta$ are $\Delta_1g_2[0]$, permanent by §13, and $h_2x_{93,8}[0]$ (96,9), of which they say that nothing shorter than $d_{10}$ is left. It reaches filtration 19, but not 11. $\square$

**What it gives for $2D$.** From $D\in\langle q,2,\theta_5\rangle$, with $q$ on $\Delta h_1h_3$ (32,6), we have $2D=\eta q\theta_5$ up to $\{0,b\}$ (§21), and $q\theta_5$ has filtration at least 8. Let $E$ be the class $\Delta h_2^2Mg+h_1M(\Delta^2h_1)$ (95,16). The claim says nothing about $E$: LWX have $d_6$ from the class over $x_{94,10}$ onto $\Delta h_2^2Mg[0]$, so η times an element on $x_{94,10}$ is on $E$.
$P^3c_0h_6$ (95,16) lives over $\mathbb C$ in weight at most 49 only, while $\eta q\theta_5$ and $b$ have weight 50, so it plays no part. Hence $2D$ is outside $\{0,b\}$ only if one of these holds:

1. $d_{10}(h_2x_{93,8}[0])=g^3m[0]$ in $C\eta$. In the sphere $h_2x_{93,8}$ supports $d_4$ onto $h_2x_{92,12}$, which a $d_2$ hits in $C\eta$; that is why the class lives longer there. In homotopy: η times an element on $h_1x_{93,10}$ (94,11) is on $g^3m$.
2. $\eta q\theta_5$ is on $B$ and differs from $b$ by an element on $g^3m$. Then $i(b)=2\,i(\beta)$ is on $g^3m[0]$, a hidden extension by 2 in $C\eta$ from filtration 10 or more.
3. $\eta q\theta_5$ is on $E$, or is on $B$ and differs from $b$ by an element on $E$. The first half needs $q\theta_5$ on $x_{94,10}$. A comparison of weights in $C\tau$ speaks against it: the image of $q\theta_5$ in $\pi_{94,49}(C\tau)$ would have to contain one of two classes, and neither goes to 0 under $C\tau\to S^{1,-1}$.
   That comparison uses our engine and has had no second reading. It does not touch the second half.

LWX leave all three open. If all are excluded, two groups remain: $\mathbb{Z}/64\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^6$ and $\mathbb{Z}/64\oplus\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$.

**Dead ends, so that nobody repeats them.**

- *tmf.* $\pi_{95}\mathrm{tmf}=0$ at 2: the image of $g^3m$ in (95,19) is hit by a $d_3$ (LWX's table of tmf). So tmf says nothing about $4c$ or $2D$.
- *Weights.* An element on $\tau^6g^3m$ in weight 50 is divisible by τ, because nothing in $\pi_{95,50}(C\tau)$ of filtration 20 or more goes to 0 under $C\tau\to S^{1,-1}$. No contradiction follows.
- *$4c$ through $\theta_4\theta_5$.* As $\theta_4\theta_5=2\beta'$ with $\beta'$ on $h_0g_3$ (Isaksen–Wang–Xu, Lemma 5.83), $4c=\nu\theta_4\theta_5$ up to $2F^7$. With $\nu\theta_4$ on $p$ and $p\in\langle\eta\theta_4,\eta,2\rangle$ this is $\eta\theta_4\cdot\langle\eta,2,\theta_5\rangle$ up to multiples of η, that is, η times an element on $h_1h_4^2h_6$ (94,4). Here the filtration is only 4,
  and in $C\eta$ the sources over $h_1h_4^2h_6$, $h_1^2g_3$ and $nh_6$ stay open. LWX also leave $p\cdot\theta_5$ and the products of $\theta_4$ with stem 65 open. The other juggling formulas we tried lead back to the same product.
- *$q\theta_5$ as a multiple of σ.* $h_3\Delta h_1H_1$ does not help: $\Delta h_1H_1$ (87,10) is not permanent.

A second instance of Claude answered the question before it saw this section, found the claim by itself, and tried to refute it; the claim stood. It found that a first version of the list for $2D$ lacked case 3. It did not check the remark on weights in the dead ends.

*Weak points.* The rows of LWX for $C\eta$, machine-made, carry the argument, and so do the orders of §13. *What would refute the claim:* a source of filtration 8 or more in stem 96 of $C\eta$, other than $h_2x_{93,8}[0]$, that hits $A[0]$ or $g^3m[0]$.

## 26. The $d_{10}$ of §25: still open, and the question it leads to in the sphere (2026-12-29; ours, unrefereed)

**Not decided:** $d_{10}(h_2x_{93,8}[0])=g^3m[0]$ in $C\eta$, case 1 of §25. So the group in stem 95 does not follow. Cases 2 and 3 and the value of $4c$ were not looked at again.

**A form in the sphere.** Let $\beta\in\pi_{90}$ be detected by $g^3\Delta h_2^2$ (90,18), a permanent cycle. Modulo the image of $J$, $\langle\eta,\nu,\beta\rangle=\{g^3m\}+\eta\pi_{94}$, and
$$d_{10}(h_2x_{93,8}[0])=g^3m[0]\ \Longrightarrow\ \{g^3m\}\in\eta\pi_{94}\iff 0\in\langle\eta,\nu,\beta\rangle .$$

*Argument.* Let $\tilde\nu\in\pi_5(C\eta)$ lift ν on the top cell. LWX's sequence $S^5\xrightarrow{\tilde\nu}C\eta$ takes $g^3\Delta h_2^2$ to $g^3m[0]=i(g^3m)$, raising the filtration by one. In $\pi_{93}$ there is nothing in filtration 19 or more, so $\nu\beta$, of filtration at least 20, is 0, the bracket is defined and $\tilde\nu\beta=i\langle\eta,\nu,\beta\rangle$.
So $\tilde\nu\beta$ is detected by $g^3m[0]$ if that class survives to $E_\infty$, and lies in filtration 20 or more, where $\pi_{95}(C\eta)$ holds only the image of $J$, if it does not. As $i(x)=0$ exactly if $x\in\eta\pi_{94}$, this gives the display. The indeterminacy is $\eta\pi_{94}$, as $\pi_5=0$.
The choice of β does not matter: above filtration 18, $\pi_{90}$ has the image of $J$ and $\eta\mu_{89}$ only, and $\tilde\nu$ times the latter is 0 or $i(\nu^2\mu_{89})=0$. $\square$

**The converse of the first arrow is open.** If $g^3m[0]$ does not survive, it need not be hit by this $d_{10}$. LWX also leave three top-cell classes in stem 96 of $C\eta$ that could hit it: $h_6(h_1h_4^2[2])$ (96,4) by a $d_{15}$, and $h_1^2g_3[2]$ and $h_6n[2]$ (96,6) by a $d_{13}$.
They have filtration below 8, so the claim of §25, which is about $z$ of filtration at least 8, is not touched.

So the value of the bracket is known. What is not known is whether $\{g^3m\}$ is divisible by η. If it is not, the $d_{10}$ is zero and case 1 of §25 is out.

**Tried on the $d_{10}$, without an answer.**

- *Print.* We found no published statement on this differential. LWX leave $h_2x_{93,8}[0]$ open from page 10; the IWX charts end before it.
- *Our engine* (state of the run to stem 96 with the classical $d_2$ and the products on the cofibres of 2, η and ν, replayed): assume the $d_{10}$, assume $d_{10}=0$, assume a permanent cycle. After a full priming pass none of the three meets a contradiction; each adds at most six facts. Over $\mathbb C$ the classical class is $\tau h_2x_{93,8}[0]$ of weight 50; $h_2x_{93,8}[0]$ itself, of weight 51, has a $d_4$ onto a τ-torsion class.
- *Other complexes of LWX.* In the complexes that add to $C\eta$ a cell attached by ν (their CW_eta_nu and CW_eta_nu_sigma) the image of $h_2x_{93,8}[0]$ is permanent, but $g^3m[0]$ is zero there, being a $\tilde\nu$-multiple: no information. In CW_eta_2 and Joker the class is open from page 10 as in $C\eta$, and $g^3m[0]$ is permanent: no information. C2_Ceta and CW_2_V_eta also have open rows at (96,9); we did not match their basis to the class.
- *Products.* $h_0g^3m$ and $h_2g^3m$ vanish on $E_2$, and $\bar\kappa g^3m=g^4m$ is hit by a $d_4$. We tried $h_0$, $h_2$ and $\bar\kappa$ only; none separates the two cases.
- *tmf.* The image of $g^3m$ is a boundary there (§25), so tmf sees neither side.

**What is missing:** whether $\{g^3m\}\in\eta\pi_{94}$, for instance through a factorisation of β, or a complex in which $g^3m[0]$ stays nonzero while the class over $h_2x_{93,8}$ has a known differential.

A second instance of Claude read the rows and tried to refute this section. It found that a first version claimed an equivalence, overlooking the three top-cell classes.

*Weak points.* The row of LWX for $\tilde\nu\beta$ and their $E_\infty$ pages for $S$ and $C\eta$, all machine-made, carry the argument. The corrected text has not been read again. No new rule was used, so there was nothing to blind-test.

**Tried once more (2026-12-31), without an answer; this paragraph has had no second reading and nothing rests on it.** In $C\eta$ too, $x_{93,8}[0]$ supports $d_3$ onto $\Delta h_2^2[H_1][0]$ (92,11) (LWX). By the synthetic Leibniz rule the boundary of the lift of $h_2x_{93,8}[0]$ is then ν times the boundary of a lift of $x_{93,8}[0]$.
So the $d_{10}$ asks for one hidden extension by ν, from filtration 11 to filtration 19, on a class of $C\eta$ over $\Delta h_2^2[H_1][0]$ that $\lambda^2$ kills. This is the same question in another form: its first step, $d_4(h_2x_{93,8})=h_2x_{92,12}$ of the sphere, is visible, and the step that matters is not.
We know no published value of this extension, and no product or complex of ours that sees it.

## 27. Stem 98: the three differentials of §21 once more (2026-12-29; rows computed, readings ours, unrefereed)

**Nothing is settled.** $\pi_{98}$ at 2 stays $(\mathbb{Z}/2)^6$ or $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$. Here $Y$ is LWX's CW_sigma_nu_eta, the cofibre of a map $\Sigma^7Q\to S$ extending σ, with $Q$ the complex on cells 0, 4, 6 (CW_nu_eta). $D=d_0gMg$ (99,18), and $(n,s)$ is stem and filtration.

**(a) $d_5$ of (100,13)[2,3].** The source is $i(a)$, $a=[\Delta^2D_1+h_0h_6d_0i]+h_0d_0ih_6$ on the bottom sphere.
- In $C\sigma$, LWX's rows give $i(a)$ a nonzero $d_4$, onto $g\,x_{79,13}=\bar\kappa\,x_{79,13}$ on the bottom cell. $x_{79,13}$ is a permanent cycle of the sphere.
- In $Y$ this value is zero already in Ext, which is why $d_4$ vanishes there. So the $d_5$ in $Y$ is a term of second order, and naturality from $S$, $C\sigma$ or CW_sigma_nu does not give it: in $S$, $a$ is not even a $d_2$-cycle, and in CW_sigma_nu the $d_5$ is open as well.
- **Missing:** the class of filtration 18 by which the lift of $g\,x_{79,13}$ fails to vanish in $Y$.

**(b) $d_6$ of (100,12)[0].** Its image in $Q$ is $h_3v+x_{92,12}\langle0\rangle+h_0^3ih_6$, where $v$ is on (85,11)[0]. The last term is the image of the permanent class (100,12)[2], so adding that class to the source removes it. What is left is $d_4$ of $x_{93,8}\langle0\rangle$ (§21 and the maps).
So this candidate is what one expects $d_9(h_3x_{93,8})=D$ of the sphere to look like in $Y$. We have not proved the equivalence, so it may or may not be an independent test: the lift can fail in a lower filtration.

**(c) $d_4$ of (100,14)[0].** The image in $Q$ is $\Delta^2d_1$ on the class of $Q$ whose boundary is $c_1$, which we take to be permanent (our argument of 2026-12-27, unread). So the question is the hidden extension $\{\Delta^2d_1\}\cdot\bar\sigma\overset?=\{D\}$ from (99,15) to (99,18). The boundary of the lift is $\bar\sigma$ only up to higher filtration; those terms times $\{\Delta^2d_1\}$ have filtration 21 or more.
- We found no published value: the stem is beyond the tables of hidden extensions that we know.
- The weights allow it: it would be a jump of $\tau^3$, from weight 53 to 56.
- **Missing:** that one product.

*Also looked at.* Weights exclude none of the three. Whether $D$ itself survives would settle the group (then $2u=0$); $D=\kappa\bar\kappa\{Mg\}$, and we found nothing that detects it.

*Weak points.* All rows are LWX's machine data, read with a reader of ours. A second instance of Claude read the section on 2026-12-30 and tried to refute it; it did not, and the wording is corrected by what it found. No value rests on it.

## 28. Stems 104 and 123: the two open factors of 2 (2026-12-30; computed, readings ours, unrefereed)

**Neither is decided.** $(n,s)$ is stem and filtration; rows and products are read from LWX's tables.

| Stem | Order at 2 | Depends on | Over $\mathbb{C}$ |
|---|---|---|---|
| 104 | $2^6$ or $2^7$ | $d_6(x)=e_0g\,x_{66,7}$? with $x=h_0h_3x_{97,7}$ (104,9) | weight 56 to 58: the value would be $\tau^2$ times the target |
| 123 | $2^5$ or $2^6$ | $d_{12}(x)=h_0^2d_0e_0x_{91,11}$? with $x=x_{123,9}+h_0x_{123,8}$ (123,9) | weight 64 to 67: $\tau^3$ times the target |

The long differentials into the image of $J$ are excluded (§6).

**Stem 104: products do not reach it.** $x$ is $h_2x_{101,8}$ and also $h_3\cdot h_0x_{97,7}$, but $x_{101,8}$ and $h_0x_{97,7}$ both support a $d_2$. So neither way of writing $x$ gives its $d_6$.

**Stem 123.** $x$ is a sum for a reason: $x_{123,9}$ and $h_0x_{123,8}$ both support a $d_3$, with the same value $h_0\,d_3(x_{123,8})$.

- We multiplied source and target by 154 permanent classes of stem at most 60 and filtration at most 14. Every product of the target is zero or hit before page 12, so none of them gives a condition.
- (Both have been computed since, §30.) (123,9) was beyond our tables for the cofibre of τ and for Massey products. The estimate of an earlier attempt for the brackets there is some hours of computing; we did not start it.

**What had been tried before**, without a result: natural maps between all of LWX's complexes, the products in stems to 49 (104), Massey products and Moss's theorem, the engine with one assumption at a time (104), tmf, weights, power operations (§§6, 24; `stem-bounds.md`).

**What is missing:** for 104 a complex or a bracket that sees $d_6(x)$; for 123 the same, or a computation in that range that LWX have not made.

## 29. Stems 95, 104 and 123 once more (2027-01-01; computed, readings ours, unrefereed, no second reading)

**Nothing is decided, and no value changes.** Rows and products are LWX's tables; these are dead ends, written down so that nobody repeats them.

**Stem 95: $\{g^3m\}$ is not visibly divisible by $\eta$, and not visibly indivisible (§26).**

- *No factorisation.* On $E_2$, $g^3m$ (95,19) is a product of two basis classes in five ways only: $g\cdot g^2m$, $g^2\cdot gm$, $g^3\cdot m$, $\Delta h_2^2\cdot g\Delta h_1g$ and $\Delta h_1g\cdot g\Delta h_2^2$. In each, one factor supports a differential ($g^2m$, $gm$ and $g\Delta h_2^2$ a $d_4$, $\Delta h_2^2$ a $d_3$, $m$ a $d_2$). So no product of homotopy classes on these gives $\{g^3m\}$.
- *The bracket does not shuffle.* $\beta$ can be taken to be $\theta^2$, with $\theta\in\pi_{45}$ on $\Delta h_1g$. But $\nu\theta$ is detected by $d_0^2g$: Isaksen–Wang–Xu, §7.4, have the hidden extension by $\nu$ from $\Delta h_1g$ to $\tau d_0^2g$, from mmf. So $\langle\eta,\nu,\theta\rangle$ is not defined. Juggling gives only $\langle\eta,\nu,\beta\rangle\subseteq\langle\eta,\nu\theta,\theta\rangle$, with the larger indeterminacy $\eta\pi_{94}+\pi_{50}\,\theta$, and we know no value of that bracket.

**Stems 104 and 123: no product separates (§28).** Let $x$ be the source, $t$ the target and $r$ the length, 6 or 12. If $t\cdot c\ne0$ on $E_r$ for a class $c$ that survives past page $r$ and $d_r(x\cdot c)$ is known to be another value, then $d_r(x)\ne t$. We ran this for every class $c$ of the tables with $tc$ and $xc$ in their range, not only for stems to 49 (104) or 60 (123). In stem 104, 17 products $tc$ are nonzero on $E_2$, and all of them are zero on $E_6$. In stem 123 every $tc$ is zero on $E_2$.

## 30. Stem 123: two long computations (2027-01-01; computed, readings ours, unrefereed, no second reading)

**$d_{12}(x)$ is not decided, and no value changes** (§28: $x$ in (123,9), target (122,21)).

**The cofibre of τ, to stem 128.** `algnov` with stems to 129, $s\le40$, $r\le14$ (30 minutes, 11 GB), compared with the resolution of `cmot` to stem + filtration 170 (46 minutes, 6 GB; an isomorphism in all 21,970 degrees).
- It agrees with the run to stem 180 in all 18,489 degrees up to stem 129 (the same program, so no independent check), and it reproduces the table to stem 115, with fewer unknowns.
- **Nothing on $d_{12}$.** Over $\mathbb{C}$ both free classes of (123,9) have weight 64, and the images of both in $C\tau$ are cycles as far as the table goes. The value $\tau^3t$ vanishes mod τ, so $C\tau$ cannot see it.
- The target: the free class of weight 67 in (122,21) has a nonzero $d_2$ over $\mathbb{C}$ (a class killed by τ), so what lives to $E_{12}$ is its τ-multiple, in weight 66.
- **§18, weak point (a).** At its six places, (116,20,60), (116,21,60), (119,23,62), (120,21,62), (127,18,66) and (127,19,66), the new table has no differential arriving, but for the $d_7$ at (127,18,66) that the reading names. Again the same program.

**Brackets and products over $\mathbb{C}$.** The stored resolution is enough; no new one was needed.
- **Products:** over all pairs of basis classes, the only product in weight 64 of degree (123,9) is $h_0\cdot x_{123,8}$. So neither lift of $x$ is a product.
- **Massey products** $\langle a,b,c\rangle$ on $E_2$: 3,280 triples of basis classes (times a power of τ) of the right degree, with $b$ of stem at most 40 and $c$ larger than $a$ and $b$ in stem + filtration. 2,261 are defined, and all of them are zero. A control at (48,9) finds nonzero brackets.
- **Not computed:** brackets with the large class in the middle (one did not finish in 20 minutes), entries that are sums of basis classes or whose products vanish only after a power of τ, and brackets on $E_r$, $r\ge3$. Moss's theorem could only show that $x$ is permanent, never that $d_{12}(x)\ne0$.
