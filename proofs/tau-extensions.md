# Hidden extensions across τ, and the ledger with proof trees

> 2026-12-24. **Built and tested blind:** proof trees (`scripts/stems/proof_trace.py`, `scripts/stems/replay_proofs.py`), linearity over τ as a product in rule P, and `scripts/stems/tau_extensions.py`.
> The arguments of §2 to §4 are ours and nobody has refereed them. A second instance of Claude has read §4 on 2026-12-26: exactness, S1 and S2 hold; three conditions are now stated more exactly. No value of the atlas changes; the results beyond stem 90 are in §6 only. What is open is in §7.

This is the first of the two ways of `research/stems-procedure.md` §8, chosen by Konrad on 2026-12-24. The second, a general engine for several spectra, is a plan for later: `research/several-spectra-plan.md`.
IWX = Isaksen–Wang–Xu, arXiv 2001.04511v3.

## 1. In short

| Blind test | before | now |
|---|---|---|
| Hidden extensions by 2, η, ν to stem 80 | 32 of 135 (24 %) | **50 of 135 (37 %)** |
| of those with the reason "τ" in print | 3 of 44 | **21 of 44** |
| Hidden extensions by τ to stem 90 | – | **31 of 65** |
| Hidden values of $i$ and $p$ to stem 90 | – | 3 of 22, 13 of 64 |
| Classes and τ-multiples open to stem 112 | 844 | **722** |
| Named permanent cycles to stem 90 | 469 of 565 | **472 of 565** |
| Named differentials to stem 90 | 438 of 461 | 438 of 461 |

No contradiction with print, in sources or targets. Without published classical data and orders the numbers for extensions by 2, η and τ in this table are the same; two of the extensions by ν are missing, on 30.2.0 and on 66.6.0, and of the hidden values of $i$ and $p$ 1 and 5 are left instead of
3 and 13. 1,165 classes are open instead of 1,253.

## 2. Proof trees

Each change of a verdict is a fact with a number. Its premises are the facts that were read while it was derived, all with smaller numbers, so no argument goes in a circle (`facts.csv`). A contradiction marks both facts and all that rests on
them, and the run goes on; at the end it says so and fails. `replay_proofs.py` derives each fact a second time from its premises alone: **all 12,260 derived facts follow** (47,116 in all; the others come from the tables).

- The replay uses the same rules. It checks that the premises are complete, not that the rules are right.
- Two kinds of facts it does not derive anew (found by a second reader, 2026-12-25): for the verdicts "dies classically" (`lasts`) and for rule E it checks that the rule applies to the class, and returns the verdict as it is in the file. A changed page or target would pass there.
- Which τ-multiples are looked at is a choice of range and no premise. The first replay after the change of §3 failed for three facts because of this, and the replay now takes the range from the whole file.
- The column `rests_on` is now exact: it names the inputs that the tree of this verdict reaches.
- The trees may be larger than needed, never smaller. In a sample, rules M, P and K had many premises that could be left out one at a time.

## 3. Linearity over τ as a product

τ times the unit is a permanent cycle, like $h_1$ or $d_0$. So rule P holds for it: $d_r(\tau x)=\tau\,d_r(x)$, forwards and backwards, with the conditions that rule P has anyway. This settles 122 classes and τ-multiples
(105 sources of differentials, 17 permanent cycles) and changes no earlier verdict. Of the 105 sources, 44 can be compared with IWX's charts: 11 agree in page and target, for 32 the target has no name in our dictionary, and one looks different: the chart's
"τ$p_1$" at (70,4) has a $d_5$, ours a $d_3$. The chart means the sum $\tau p_1+h_0^2h_3h_6$ (IWX Lemma 5.61), and its $E_3$ page has our $d_3$ on both summands.

## 4. The rules for extensions

### Exactness

The sequence $\pi_{n,w+1}(S)\xrightarrow{\tau}\pi_{n,w}(S)\xrightarrow{i}\pi_{n,w}(C\tau)\xrightarrow{p}\pi_{n-1,w+1}(S)$ is exact, and the maps do not lower the Adams filtration ($p$ raises it by one). In each stem $n\ge1$ the filtration is finite.

**Statement.** On $E_\infty$ the three maps form a complex. Put $Z=\ker\tau/\mathrm{im}\,p$, $Y=\ker i/\mathrm{im}\,\tau$, $C=\ker p/\mathrm{im}\,i$. These left-overs cancel in pairs: $Z$ with $Y$ in the same stem, $Y$ with $C$ in the same stem, $C$ with
$Z$ one stem lower, and always to a filtration strictly higher than on $E_\infty$. A pair $a\in Z$, $b\in Y$ says: some α detected by $a$ has τα detected by $b$.
The count sees dimensions only: if a left-over has dimension greater than one, a pair says this for *some* nonzero $a$ or $b$ in it, and the program names classes only where both have dimension one.

**Proof.** An exact sequence is an acyclic complex. Filter it (shift the filtration of the source of $p$ by one). Its spectral sequence starts with $E_0=E_\infty$ of the Adams spectral sequences and $d_0$ = the three maps. $E_1$ is
$Z\oplus Y\oplus C$, and as the filtration is finite and the complex acyclic, everything cancels through the $d_k$ with $k\ge1$. A nonzero $d_k$ from $a$ to $b$ means that a lift α of $a$ goes to filtration $k$ higher, with the class of $b$ modulo what earlier
$d_j$ hit; the part of filtration equal to that of $b$ can be removed by a change of α in the higher filtration. ∎

**What the program does.** It writes down all left-overs of one weight and looks at all ways to pair them. A pair that occurs in every way is forced. A degree where the ledger or the table of $C\tau$ is open may take or give any number. If there is no way at all,
that is a contradiction. The value holds for *every* α detected by $a$ if τ takes no class of filtration greater than that of $a$ and at most that of $b$ to a filtration up to that of $b$, and the program notes whether that is proved. The filtration of $b$ itself has to be included: if $c$ lies there and $\tau c\ne0$ on $E_\infty$, then α plus an element detected by $c$ goes to $b+\tau c$.

**A trap.** Let $x$ and $y$ both support a $d_3$ with the same value. Then $x+y$ lives longer. So "$x$ is open on page 3 only" does not mean that no differential from its degree is longer. The first version missed this and reported
a contradiction at (30,12), where $d_4(\tau^2d_0e_0+h_0^7h_5)=P^2d_0$. There is a test for it.

### Squares

Let $m$ and $f$ be two of τ, 2, η, ν, σ. Below, "$a$ goes to $b$ by $m$" means: $m\alpha$ is detected by $b$ for *every* α detected by $a$. For a product that is not zero on $E_\infty$ this always holds.

- **S1.** If $a$ goes to $b$ by $m$ and to $z$ by $f$, and $z$ goes to $y$ by $m$, then $f\beta$ is detected by $y$ for some β detected by $b$. *Proof:* β = $m\alpha$; $f\alpha$ is detected by $z$, so $f\beta=m(f\alpha)$ is detected by $y$. ∎ It holds for every β if no class lies
  above $b$ in a filtration from which $f$ could reach that of $y$ or a lower one. The signs in $mf=\pm fm$ do not change what detects an element.
- **S2.** If $a$ goes to $b$ by $m$ and $b$ to $c$ by $f$, then $f\alpha\ne0$ for every α detected by $a$. *Proof:* $m(f\alpha)=f(m\alpha)$ is detected by $c$. ∎ The class $w$ of $f\alpha$ is one for which $m$ does not lead elsewhere than to $c$. If no class is left, that is a contradiction.

*Example for S1:* η takes $\tau h_1g$ to $c_0d_0$ (through $C\tau$) and τ takes $c_0d_0$ to $Pd_0$ (exactness). So η takes $\tau^2h_1g$ to $Pd_0$, IWX Table 18 at (21,5,11).

**A gap closed on the way.** The ledger lists only some multiples of a free class. If $d_r(x)=t$ is known, then $d_r(\tau^kx)=\tau^kt$ on $E_r$; before the program read this off, 155 of 167 open places below stem 60 were of this kind.

## 5. How it was tested

- **Sources**, by stem, filtration and weight, against Tables 12 to 24: every hidden value of τ, $i$, $p$ to stem 90 that the count forces is in print (28, 3, 13); three more for τ come from squares. Every extension by 2, η, ν is in print or a τ-multiple of one in print. None is listed there as zero or as only possible.
- **Targets**, by the filtration of the printed name: 89 compared, all agree (in three the printed name has a bar, which lowers the filtration by one; two were read by eye). The target is compared by filtration, not by name.
- **Conditions:** 16 changes to the code, each of which takes a condition out or weakens it, make a test fail.
- The published tables are never an input. The programs were changed after two failures, the trap of §4 and the range of §2. Both came from contradictions inside our own data, not from a comparison with print.

## 6. Beyond stem 90 (ours, computed, unrefereed; not entered in the atlas)

Three entries need the published classical data and orders, and are not found without them: τ on 92.18.0, τ on 106.22.2 and η on τ·105.21.1.

Classes are stem.filtration.index of our tables; the weight is that of the source.

- **by τ:** 92.18.0 → τ²·92.19.0; 94.16.0 → 94.18.2 (for some element); 94.19.0 → τ·94.20.0; 95.20.0 → τ·95.21.0; τ²·95.21.0 → 95.22.1; 99.15.0 → 99.18.0 + 99.18.1; 99.20.0 → τ·99.21.0; 100.16.0 → 100.19.0 + 100.19.1 (for some); 100.17.0 → 100.19.0 + 100.19.1;
  τ·101.21.0 → 101.22.0; 102.22.0 → 102.24.0 + 102.24.1; 103.23.0 → 103.25.0 + 103.25.1; 105.17.1 → 105.18.1 + 105.18.2; 106.18.1 → 106.19.1 + 106.19.2; 106.22.2 → τ²·106.23.1; 108.22.0 → 108.24.0; 109.23.0 → 109.25.0.
- **by 2:** τ·103.22.0 → 103.25.0 + 103.25.1; 105.17.1 → 105.19.0.
- **by η:** τ³·94.20.0 → 95.22.1; τ²·100.20.0 → 101.22.0; τ·101.21.0 → 102.24.0 + 102.24.1; 101.22.0 → τ·102.24.0; τ·105.21.1 → τ²·106.23.1.
- **by ν:** 94.19.0 → 97.21.0; τ·100.22.0 → 103.25.0 + 103.25.1; 105.17.1 → 108.19.0; τ·106.22.0 → 109.25.0.

These are extensions over ℂ. Whether one of them changes the order or the shape of a classical stem has not been worked out; they do not by themselves settle the open factors 2 in the stems 94, 98, 101, 104 and 105.

## 7. Limits and what is open

- The program reads the proof trees of the old ledger, which is no longer the reference (`research/several-spectra-plan.md` §9); it is to be moved to the engine.
- **The premises of an extension that the count forces are not complete** (a second reader, 2026-12-25): the facts that prove the other candidates to be zero are used but not listed, so such an extension cannot be replayed from its premises alone.
- **Why 34 of 65 are missing.** A single open class in a degree is a joker in the count. Found are 15 of 22 hidden τ extensions to stem 59, 11 of 28 from 60 to 80, 5 of 15 from 81 to 90. More differentials (next steps 3 and 4 of `research/stems-procedure.md` §7) help directly.
- The count uses dimensions only. The maps by 2, η, ν commute with all three maps and could exclude pairings. Not built.
- Extensions are not yet facts of the ledger. They have premises, but no rule of the ledger reads them. Rule E could: a hidden extension excludes that its target is hit.
- Extensions by 2, η, ν through $C\tau$ still end at stem 83, where the groups of $C\tau$ end.
- A second program that shares no code with the first would check the rules themselves. The replay does not.

## 8. To repeat it

```bash
# the ledger, options as in stems-procedure.md §10; then, with the same options
uv run python scripts/stems/replay_proofs.py --facts DIR/facts.csv --jobs 6 ...          # under two minutes
uv run python scripts/stems/tau_extensions.py --facts DIR/facts.csv --out OUT ...        # under a minute
uv run pytest tests/test_proof_trace.py tests/test_tau_extensions.py
```
