# A push for new stable stems (2026-12-26)

**State:** done; nothing of it is in the atlas. Five whole groups are argued, each by our own unrefereed argument on printed sources,
the tables of Lin–Wang–Xu (LWX) and Isaksen–Wang–Xu (IWX), and our own tables. Entering them waits for Konrad. The detailed reports,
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
| 86 | $(\mathbb{Z}/2)^4\oplus(\mathbb{Z}/8)^2\oplus\mathbb{Z}/3\oplus\mathbb{Z}/5$ | §5 | one LWX row; one differential in $C2$ to confirm |

Nothing at $p\ge5$ beyond what the table shows. In 85 and 86 the published sources (IWX v3, Table 1) leave two groups each; 93 had its order
($2^8\cdot3^2\cdot5\cdot7$) and an open extension; 109 and 110 had their 2-primary parts in the atlas (our conclusions from LWX) and no
3-primary group in print.

Also reduced to one question each (§6): 94, 98, 101, 104, 105, 108. A 3-primary table for 111 to 158 and a gap in a 2025 paper at stem 129 (§7).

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
- **Residual:** that the $\theta_5$ of IWX Lemma 5.65 is the element of the bracket $\langle2,\theta_4,\theta_4,2\rangle$
  (Burklund–Xu, arXiv 2302.11869, citing Wang–Xu 2017, Cor. 1.10; the latter is not on disk). Every element of that bracket has order 2,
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

## 5. Stem 86
- One extension is open: $2\{h_1x_{85,6}\}$ (row `2,86,7,0,[NULL],9997` of the LWX cofibre-sequence file).
- LWX's machine row (86,14)[1] (a hidden $i$-extension of jump 1 into $C2$) closes it, which gives the first group of IWX Table 1.
  The only killers of the class in $C2$ that this needs to survive: $d_4$ on the lift of $g\,x_{66,7}$ at (87,11), and $d_{10}$ on
  $h_4h_6v_4$ at (87,5). LWX's $C2$ table chooses $d_4=0$; $d_4\ne0$ would give $(\mathbb{Z}/2)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/8)^2$.
  LWX's `C2_AdamsE2_ss.csv` (Zenodo 14272279, not on disk) would settle it.
- **How to read the cofibre-sequence file** (calibrated on stems 0, 1, 3, 7): rows iC = 0: level $r$ small means $x=2y$ with filtration
  jump $r$; level $10000-r$ means $i(x)\ne0$ in $C2$ with jump $r$. Rows iC = 2: small level means $2x=0$; level $10000-r$ means $2x\ne0$
  with jump $r$; `[NULL]` means the target is undetermined. **A row of jump 0 for iC = 0 only states the algebraic image** and does not
  exclude a hidden 2-extension onto the class (it occurs on $\Delta^3h_2c_1$ in stem 94, where such extensions are open). Our first check
  of stem 86 made this mistake.

## 6. Reduced to one question
| Stem | 2-primary | The question |
|---|---|---|
| 94 | $(\mathbb{Z}/2)^7$ or $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$; order $2^7$ (published range $2^6$–$2^7$) | is $y_{94,10}$ (= $e_5\in\mathrm{Ext}^{6,100}_{BP_*BP}$) a permanent cycle? if yes, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$ |
| 98 | $2^6$ or $2^7$ | $M_1h_2$: permanent, $d_7$ to $e_0gA$, or $d_8$ to $h_0^3h_3x_{91,11}$ |
| 101 | $2^6$ or $2^7$ | $d_9(x_{101,7})=g\Delta^2d_1$? zero if $g^2\Delta^2d_1$ (120,20) survives to $E_9$ |
| 104 | $2^6$ or $2^7$ | $d_6(h_0h_3x_{97,7})=e_0g\,x_{66,7}$? |
| 105 | $2^5$ or $2^6$ | $d_{12}(C_1)=g^2Mg$? |
| 108 | $2^3$ or $2^4$ | $d_4(h_0x_{108,6})=h_0^2\Delta h_6g$? (= motivic $d_3(x_{108,7})=\tau h_1g_2H_1$) |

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
- The atlas's table `adams-novikov-3.json` has bounds from a run with products by $\beta_2,\beta_5,\beta_{6/3}$, which the file does not describe.

## 8. What failed
Toda brackets by search (0 of 7 known cases found); a new complex for one class (LWX have all 2- to 4-cell complexes); tmf decides no open
differential (it excludes 17 targets); the assume-and-refute layer on the engine (works, blind test clean; settles a few motivic classes
below 90, nothing in 91 to 96); the cofibre of σ (§12 of `several-spectra-plan.md`).

## 9. To fetch (Konrad decides)
LWX's full Zenodo record 14272279 (above all `C2_AdamsE2_ss.csv`, the η- and ν-products and the proof rows); Wang–Xu 2017 (Annals, the
61-stem); Davis–Mahowald on the image of J; Carrick–Davies (Hurewicz image of $j_2$).
