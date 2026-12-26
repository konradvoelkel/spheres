# Hidden extensions that the cofibre of τ forces

> 2026-12-23. Built and tested: `scripts/stems/hidden_extensions.py`, on the groups that `algnov groups` computes. Nothing here is in the atlas. The arguments in §1 and §4 are ours and nobody has refereed them; that
> naturality settles many hidden extensions this way is Isaksen–Wang–Xu's method (arXiv 2001.04511v3, the rows with proof "Cτ" in their Tables 15, 18, 21). Two rules for the ledger follow, E and K (§4), then complete tables and the targets of known deaths (§5). Open: §6.

Everything at the prime 2 over $\mathbb C$, with $S^{0,-1}\xrightarrow{\tau}S\xrightarrow{i}C\tau\xrightarrow{p}S^{1,-1}$. $H=\pi_{*,*}(C\tau)$ is Ext over $BP_*BP$ (Gheorghe–Wang–Xu). `algnov` computes these groups with
the filtration, the leading form of each element on $E_2$, and multiplication by 2, η and ν. Let $h$ be one of these three, $h_i$ its class in Ext.

## 1. What is forced

**Bottom cell.** Let $x$ be a permanent cycle of the sphere with $i(x)\ne0$ on $E_\infty(C\tau)$, and $A\subset H$ the set of elements detected by $i(x)$. If $h\,a\ne0$ for all $a\in A$, then $h\alpha\ne0$ for every α
detected by $x$. The class $y$ that detects $h\alpha$ has filtration at most that of $h\,i(\alpha)$, so at most the largest one in $hA$, and in filtration $k$ the class $i(y)$ is the leading form of $h\,i(\alpha)$ there, or a boundary.

*Proof.* $i(\alpha)$ is detected by $i(x)$, as this is not zero on $E_\infty$; so $i(\alpha)\in A$ and $i(h\alpha)=h\,i(\alpha)\ne0$. The map $i$ does not lower filtrations and maps leading forms to leading forms. ∎

If $h_ix$ is zero, or a sum of targets, the extension is hidden. The program lists the classes $y$ that remain.

**No class remains.** If $x$ satisfies the hypotheses except that it is not known to be a permanent cycle, and no $y$ is possible, then **$x$ is not a permanent cycle**.

**Top cell.** Let $y$ on $E_\infty(C\tau)$ have $p(y)=z$, and let $z$ be no sum of targets. If for every $a$ detected by $y$ the product $h\,a$ is detected by a class $b$ such that $p(b)$ is no sum of targets, then
$\beta=p(a)$ is detected by $z$ and $h\beta=p(h\,a)$ by such a $p(b)$.

*Limits.* The target is one class only if one remains. The published tables ask in addition that no class of higher filtration has an element with a multiple detected by the same target (Isaksen–Wang–Xu, Definition 2.10 (3)); this is not checked. Differentials and permanent cycles of the sphere are taken from
the ledger of `scripts/stems/cofibre_transport.py` (with the rules of `research/tau-multiples.md`), and depend on those arguments.

*Two places in the program that are not strict* (found by a second reader, 2026-12-25; not changed yet). `Sphere.hits` treats two equal known targets as "not complete" in the degree of the target; but the sum of the two sources may
support a longer differential, whose target lies in a higher filtration, and there nothing is marked. The second reader's run with this corrected gave the same extensions; we have not repeated it. And `read_boundaries` skips a target marked `?`,
which should mean "anything may be hit". Our tables for $C\tau$ have such a mark only for targets in the stems 110 and 111 (looked up), beyond the range of this note.

## 2. Blind test

Input: Ext, `algnov`, the ledger. No published extension is an input. Range: stems to 80, Adams–Novikov filtration to 16.

| | 2 | η | ν | together |
|---|---|---|---|---|
| Hidden extensions in print to stem 80 | 25 | 55 | 55 | 135 |
| of these with proof "Cτ" | 5 | 20 | 16 | 41 |
| Forced here with the ledger as it was, source proved permanent | 2 | 13 | 5 | 20 |
| Forced with the rules of §4 | 4 | 15 | 12 | 31 |
| of these in print | 4 | 15 | 12 | 31 |
| Further ones, forced if the source is permanent | 0 | 9 | 8 | 17 |
| of these in print | 0 | 3 | 5 | 8 |

With the ledger of §5 it is one more by ν, 32 in all, all of them in print.

- For the 9 conditional ones that are not in print, the source supports a differential in print.
- None is in the tables of extensions that are known to be zero (Tables 16, 19, 22), none in those of possible ones.
- Together 31 of the 41 with proof "Cτ" are found, 25 of them without a condition. Of the other ten, six start at a τ-multiple and would need hidden values of $i$ and $p$, which are not used here; for the other four the reason was not settled.
- **Targets**, to stem 83: for 34 of 39 extensions the filtration of the printed target could be looked up; it is always among ours, and in 23 cases ours is the only one. For the other five the name was not found.
- The groups themselves: see the README of `algnov`; to stem 80 one of 569 differs in type from the published $E_\infty$ page, and that one is a hidden 4-extension that its authors describe.

## 3. Two classes that are not permanent cycles

**$Q_2$ at (57,7,30).** Here $h_2Q_2=d_2(61.6.1)$. Were $Q_2$ permanent, να would be nonzero for α detected by it: ν takes all four elements over $i(Q_2)$ to the one element of $\pi_{60,32}(C\tau)$ of filtration 10. The class that detects να would have filtration
9 or 10. In filtration 9 there are two classes of this weight: 60.9.2 is $d_2$ of 61.7.1, and 60.9.1 supports a $d_2$ to 59.11.2; in filtration 10 the only one, 60.10.2, supports a $d_2$ to 59.12.1. So $Q_2$ supports a differential. **Which one is not proved here**:
the pages 3, 4, 6 and 9 are left. In print it is $d_3(Q_2)=\tau^2gt$ (Isaksen–Wang–Xu, Table 6).

**68.5.0 at (68,5,36)**, $h_0d_2$ in print, in the same way with η: the product would be detected in filtration 7, where only 69.7.1 is left, and that is a target. The pages 4, 8, 9 and 12 are left; in print it is a $d_4$.

## 4. Two rules for the ledger

In `scripts/stems/complex_transport.py`, beside the rules M and P of `research/tau-multiples.md`. Rule E needs `--groups`; rule K is always applied.

**Rule E.** By §1 an open class is no permanent cycle if nothing can detect its product. It dies on one of the pages that are left; if there is only one, that is the page. And if $x$ is permanent and one class $y$ is left for
the product, $y$ is a permanent cycle.

**Rule K.** Let $x$ survive to $E_r$ and $d_r(x)=t$.

1. $t$ is a permanent cycle. So if $t=\sum e_i$, every $d_s(e_i)$ with $s<q$ is zero, all $d_q(e_i)$ are known, and their sum lies outside everything that shorter differentials may hit, then $t$ is not the value.
2. If $i(x)$ is a permanent cycle of the cofibre, then $i(t)$ is zero on $E_r$ there. So if $i(t)$ lies outside everything that shorter differentials of the cofibre may hit, $t$ is not the value.

*Proof.* A target is a cycle on every page, as $d\circ d=0$ and it is zero from $E_{r+1}$ on. A boundary of a shorter differential is one too, so every class of Ext that represents $d_r(x)$ is a permanent cycle, and the choice of $t$ does not matter. The second is $d_r(i(x))=i(d_r(x))$. ∎

"Not zero on $E_q$" is only used outside everything that shorter differentials *may* hit, and "the value is zero" only for what is *proved* to be hit, as in rule P. Each of these places has a test.

**A second reading** (2026-12-23, by an agent that had the proof and the code, not our opinion of them; no person has read it). It found no gap in the proof of rule K and no error in its use. It found two errors in how
`cofibre_transport.py` read the table of the cofibre, older than rule K, both from stem 108 on:

- "Proved permanent" was kept per tridegree, but from stem 109 on one tridegree can hold a proved class and one checked only to page 14.
- The 54 degrees marked `partial` (stems 109 to 115) were read as if a class without a row hit nothing.

Both are corrected. That takes back 14 verdicts in the stems 108 to 112 (13 permanent cycles, one differential), all of them older than rules E and K: nine came by $p$ from a class that was only
checked to page 14, three are $h_1$-multiples of these, and two came from other rules that used such verdicts or tables. Below stem 108 nothing changes, and no bound: none of the 14 says anything about a classical class. The tests did not cover sums, the second part of rule K, or groups too large to list; now they do.

**Result**, classes and τ-multiples to stem 112. Rule E settles $Q_2$ and 68.5.0, and nearly all the rest is rule K with what follows by M and P:

| Stems | open before | new permanent cycles | new sources of a differential | open now |
|---|---|---|---|---|
| 1–59 | 108 | 95 | 1 | 12 |
| 60–90 | 508 | 223 | 1 | 284 |
| 91–112 | 1038 (+14) | 274 | 3 | 775 |
| together | 1654 (+14) | 592 | 5 | 1071 |

- (+14): the verdicts taken back, see above. No other earlier verdict changes. On what other rules had decided there is no disagreement: 9,839 differentials (for 92 several values stay possible) and 314,889 pages with $d_r=0$.
  This tests rule K less than the numbers suggest: a zero differential can never contradict it, and by the reader's count about 1,490 of the differentials have a target with a summand that supports a differential. The second part is hardly
  tested: only 10 known targets in its range have a nonzero image under $i$.
- Blind test against the charts of Isaksen–Wang–Xu to stem 90: 427 of their 565 named survivors are forced and 436 of their 461 differentials with a named source; no contradiction. To stem 84 it was 243 of 487
  survivors before and is 374 now.
- By position, new permanent cycles: for 506 no differential from their degree is in print; for 86 there are several classes in the degree, and the position alone does not decide.
- `--classical` brings in published classical data. Without it, to stem 84: 363 instead of 374 named survivors, and no contradiction either.
- The bounds for the stems 91 to 152 do not change: no new classical differential comes out.

## 5. Longer tables, and the targets of known deaths

*Added 2026-12-23, after the second reading. Two changes, both tested blind; nobody has refereed them.*

**The tables of the cofibres are complete to stem 115.** `algnov chain-map` now compares single tridegrees, and has filled the 54 that were marked `partial`. And a theorem of Andrews and Miller (arXiv 1710.08018, Proposition 6.3)
excludes long differentials into a class of $C\tau$ that is not zero after $h_1$ is inverted; how that is read off a cocycle is in §8 of the notes of `algnov`. So 23,870 of 23,871 classes without a differential are proved permanent
cycles, all but one in (96,5,50); before, 177 were only checked to page 14. This brings back the 14 verdicts of §4 and settles 3 more. For the cofibres of 2 and ν, 159 and 161 classes are still only checked to page 14 (319 and 289 before).

**Known deaths get their targets** (`RuleM.name` in `complex_transport.py`). Rules B1, B1* and C often prove that $x$ supports a differential of length at most $q$, or exactly $q$, without its target. The rules M, P and K used to look at open classes
only. Now they look at these too: if of $d_2,\dots,d_q$ all but one are zero and one value is left for that one, this is the differential. The ledger then names both rules: `C+P` says that rule C proves the death and rule P finds the
target. This matters because each named target is a permanent cycle (rule D), and the next step of rule K. It names the targets of 428 classes; 132 deaths are still without one (50 each by B1 and B1*, 20 by C, 12 by others).

| Stems | open after §4 | with the new tables | and with the targets |
|---|---|---|---|
| 1–59 | 12 | 12 | 9 |
| 60–90 | 284 | 284 | 252 |
| 91–112 | 775 | 759 | 645 |
| together | 1071 | 1055 | 906 |

- Of all 22,844 classes and τ-multiples, 11,063 are permanent cycles and 10,875 support a differential. No earlier verdict and no named differential changes; there is no contradiction. Without `--classical` 1,317 are open (1,374 before the targets).
- Blind test to stem 90: 436 of 565 named survivors and 438 of 461 differentials are forced (427 and 436 before). The test now compares page and target whatever the rule: 316 agree exactly, 8 up to τ-multiples of other classes,
  which the published names do not see, since they come from $C\tau$; in 90 cases the target has no name in our dictionary. At (83,16) one name has two rows in the published table; their row on $E_3$ has our $d_3$. No other page or target differs.
- $Q_2$: the pages 4 and 6 are excluded, 3 and 9 are left.
- The bounds for the stems 91 to 152 do not change, with or without the published differentials to stem 90. A verdict `C+…` is not passed to `ext_pages.py`, like one of rule C, because its page is the one over $\mathbb C$.

## 6. Open

1. Sources that are τ-multiples, and hidden values of $i$ and $p$: built in part (`tau-extensions.md`, 2026-12-24).
2. The length of the differential on $Q_2$: exclude page 9. The bounds beyond stem 90 use $d_3$ (`research/tau-multiples.md` §3, last but one row).
3. Beyond stem 83: `algnov groups` needs more than 64 bits near stem 115, and longer runs.
4. A reading of §1 and §4 by a person. An agent has read rule K closely, and rule E only where the two meet.

## 7. To repeat it

```bash
algnov groups 83 16 60 g83.csv     # built with the feature bits64; about a minute
python3 scripts/groups_basis.py g83.csv NAMES TABLE.txt VALUES.csv g83-cmot.csv     # in algnov
uv run python scripts/stems/hidden_extensions.py --groups g83-cmot.csv --cofibre DIR --ledger LEDGER.csv --out OUT.csv
# the ledger with rule E: the options of research/tau-multiples.md, and
uv run python scripts/stems/complex_transport.py ... --groups g83-cmot.csv --groups-cofibre DIR --out DIR     # about three minutes
```
