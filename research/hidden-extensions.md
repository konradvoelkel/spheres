# Hidden extensions that the cofibre of τ forces

> 2026-12-23. Built and tested: `scripts/hidden_extensions.py`, on the groups that `algnov groups` computes. Nothing here is in the atlas. The arguments in §1 are ours and nobody has refereed them; that
> naturality settles many hidden extensions this way is Isaksen–Wang–Xu's method (arXiv 2001.04511v3, the rows with proof "Cτ" in their Tables 15, 18, 21). Open: §4.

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

*Limits.* The target is one class only if one remains. The table of the published paper asks in addition that no element of higher filtration has the same multiple ("crossing"); this is not checked. Differentials and permanent cycles of the sphere are taken from
the ledger of `scripts/cofibre_transport.py` (with the rules of `research/tau-multiples.md`), and depend on those arguments.

## 2. Blind test

Input: Ext, `algnov`, the ledger. No published extension is an input. Range: stems to 80, Adams–Novikov filtration to 16.

| | 2 | η | ν | together |
|---|---|---|---|---|
| Hidden extensions in print to stem 80 | 25 | 55 | 55 | 135 |
| of these with proof "Cτ" | 5 | 20 | 16 | 41 |
| Forced here, source proved permanent by the ledger | 2 | 13 | 5 | 20 |
| of these in print | 2 | 13 | 5 | 20 |
| Further ones, forced if the source is permanent | 2 | 12 | 17 | 31 |
| of these in print | 2 | 5 | 12 | 19 |

- For the 12 conditional ones that are not in print, the source supports a differential in print.
- None is in the tables of extensions that are known to be zero (Tables 16, 19, 22), none in those of possible ones.
- Together 31 of the 41 with proof "Cτ" are found. Of the other ten, six start at a τ-multiple and would need hidden values of $i$ and $p$, which are not used here; for the other four the reason was not settled.
- **Targets**, to stem 83: for 34 of 39 extensions the filtration of the printed target could be looked up; it is always among ours, and in 23 cases ours is the only one. For the other five the name was not found.
- The groups themselves: see the README of `algnov`; to stem 80 one of 569 differs in type from the published $E_\infty$ page, and that one is a hidden 4-extension that its authors describe.

## 3. Two classes that are not permanent cycles

**$Q_2$ at (57,7,30).** Here $h_2Q_2=d_2(61.6.1)$. Were $Q_2$ permanent, να would be nonzero for α detected by it: ν takes all four elements over $i(Q_2)$ to the one element of $\pi_{60,32}(C\tau)$ of filtration 10. The class that detects να would have filtration
9 or 10. In filtration 9 one class is $d_2$ of 61.7.1 and the others support a $d_2$; in filtration 10 the only one, 60.10.2, supports a $d_2$ to 59.12.1. So $Q_2$ supports a differential. **Which one is not proved here**: besides $d_3$, longer ones are not
excluded. In print it is $d_3(Q_2)=\tau^2gT$ (Isaksen–Wang–Xu).

**68.5.0 at (68,5,36)**, $h_0d_2$ in print, in the same way with η: the product would be detected in filtration 7, where only 69.7.1 is left, and that is a target. In print it has a $d_4$.

## 4. Open

1. Sources that are τ-multiples, and hidden values of $i$ and $p$.
2. The length of the differential on $Q_2$. The bounds beyond stem 90 use $d_3$ (`research/tau-multiples.md` §3, last but one row).
3. The second statement of §1 as a rule of the ledger, and its new permanent cycles as input here.
4. Beyond stem 83: `algnov groups` needs more than 64 bits near stem 115, and longer runs.
5. A reading of §1 by someone else.

## 5. To repeat it

```bash
algnov groups 83 16 60 g83.csv     # built with the feature bits64; about a minute
python3 scripts/groups_basis.py g83.csv NAMES TABLE.txt VALUES.csv g83-cmot.csv     # in algnov
uv run python scripts/hidden_extensions.py --groups g83-cmot.csv --cofibre DIR --ledger LEDGER.csv --out OUT.csv
```
