# Pictures of our progress

Asked for by Konrad on 2026-12-17. Decided by him the same day, after six drafts: 128 stems as the goal for the stable stems (300 is too
far); the bars (B) and the squares (C) as **one** picture, with "how far without a gap" in it; progress over time only as a graph of the
statements **proved in Lean**, maybe on "What's new". Status: **a second draft; nothing is on the site.** Open: §5.

The page: [`progress-charts/progress-charts.html`](progress-charts/progress-charts.html), one file, opens in any browser, drawn from the real data
(commit `9fc1c6c`). The first six drafts are in git: commit `0cd6233`, the same file.

## 1. The picture

One bar per atlas; its full length is the goal. Each column is a stem (or degree), filled by what is known of its groups. A line below the bar
shows how far every group is wholly known, without a gap. "Every group" opens the bar: the same columns, one square per group, at its place. The
stable stems and the η-periodic ones have one group per stem, so there the bar is already the squares. The two unstable bigraded
atlases open into one small block per sphere.

The percentage beside a bar counts groups, not columns. Later stems have more groups, so it can be smaller than the bar looks (classical unstable:
half the columns are full, but 26 % of the groups are known).

## 2. The goals

| Atlas | Goal | Why |
|---|---|---|
| Classical, stable | stems 0–128 | Konrad. Known today: to 84, and 87 to 90 |
| Motivic, η inverted | stems 0–128 | its formula contains the classical stem |
| Classical, unstable; étale | stems 0–64, $n\ge2$ | twice as far as today (31) |
| Motivic and $C_2$, stable | $\pi_{s,w}$ with $0\le w\le s\le32$ | the same window for both, so that they can be compared; for $w>s$ the motivic group is 0 (Morel); negative weights are left out |
| Motivic and $C_2$, unstable | $S^{p,q}$ with $2\le p\le8$, $q\le4$, $q<p$; stems $0\le m\le8$, weights $0\le b\le q+4$ | small, because every stem has 195 groups |
| $\operatorname{SU}(n)$, $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$ | degrees to 32 | the tables end at 23 |

Only the first is Konrad's choice; the others are proposals. Left out, because they would make the numbers look better than they are: groups that are 0
for reasons of dimension, spheres of dimension 1 and $\operatorname{SO}(2)$, and copies of the same stable group (all stable groups of one stem
count once, at the first $n$ where they are stable).

## 3. How a group is counted

Each group counts once, by the best thing the atlas knows about it.

| Class | What it means |
|---|---|
| Proved in Lean | the whole group, by a proof without `sorry` for this group (as the site decides it; for a stable group, for one $n$ in the stable range) |
| Wholly known | the whole integral group, proved in the literature. Over fields: for every perfect field, without a hypothesis (with η inverted: characteristic ≠ 2, which that atlas assumes anyway) |
| Partly known | only over some fields or under a hypothesis; or with an unknown piece (an extension, a summand `?`, the name of a group that is not known); or only at some primes; or announced, not proved |
| Only a trace | a bound: the group contains something, or is not 0 |
| Open here | nothing. The literature may know more than the atlas |

- A 2-primary value is never the whole group.
- A rational value alone counts as open: for spheres Serre's theorem gives it everywhere, so it says nothing about progress. The site treats it the same way.
- A value that only names another group (such as $\pi^s_k$) is as good as what is known about that group.
- `citation_checked` and `unverified` are counted apart (letters `W` and `U` in `count.py`). Here `U` is 0: every wholly known group has a value that
  was read at its source.

## 4. The numbers

| Atlas | Groups | Lean | Whole (literature) | Partly | Trace | Open | Whole, share | No gap up to |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| Classical, stable | 129 | 1 | 88 | 35 | 3 | 2 | 69 % | 84 |
| Classical, unstable | 2,145 | 2 | 560 | 546 | 402 | 635 | 26 % | 31 |
| Étale | 2,145 | 0 | 562 | 0 | 0 | 1,583 | 26 % | 31 |
| Motivic, stable | 561 | 0 | 33 | 484 | 6 | 38 | 5.9 % | 0 |
| Motivic, unstable | 1,755 | 0 | 178 | 70 | 44 | 1,463 | 10 % | none |
| Motivic, η inverted | 129 | 0 | 89 | 40 | 0 | 0 | 69 % | 84 |
| $C_2$, stable | 561 | 0 | 68 | 77 | 0 | 416 | 12 % | 7 |
| $C_2$, unstable | 1,755 | 0 | 529 | 0 | 0 | 1,226 | 30 % | none |
| $\operatorname{SU}(n)$ | 255 | 1 | 145 | 21 | 0 | 88 | 57 % | 13 |
| $\operatorname{SO}(n)$ | 528 | 4 | 251 | 9 | 0 | 264 | 48 % | 14 |
| $\operatorname{Sp}(n)$ | 135 | 1 | 79 | 0 | 0 | 55 | 59 % | 16 |
| All | 10,098 | 9 | 2,582 | 1,282 | 455 | 5,770 | 26 % | |

Partly known, by reason: 260 only over some fields, 47 with an unknown piece, 968 only at some primes, 7 announced.

Lean over time (proved statements, by commit): 0 until 7 December, then 30 and 31 that day, 32 on 10 December, 39 on 16 December
($C_2$), 43 (Freudenthal), 47 ($\mathbb{G}_m$) and 61 (SU, SO, Sp) on 17 December, of 2,787 stated. Only 9 of the 61 are a square of the picture: the others are about
groups that are 0 for a simple reason, about spheres of dimension 1, or about maps.

Checks:

- The class "whole" was compared with the site's cells file (`build/data/cells.json`), group by group. 3,860 of the 10,098 groups are on the site, and
  they agree with one exception: $\pi_{50}(S^{26})$ is stable (stem 24, known), but the site shows only its 2-primary part. The other 6,238 lie outside
  the windows of the site and could not be compared; 679 of them count as whole (from formulas, the stable range and maps).
- Looked at one by one: $\pi_3(S^2)$ (Lean), $\pi_{35}(S^4)=\mathbb{Z}/510\oplus(\mathbb{Z}/2)^7$ (whole), $\pi_{37}(S^5)$ (known at 2 and 3 only: partly),
  $\pi_{12}(\operatorname{SU}(5))=\mathbb{Z}/360$ (whole), $\pi_{23}(\operatorname{SO}(10))$ (at 2 only: partly), $\pi^s_{85}$ and $\pi^s_{86}$ (bounds: a trace),
  $\pi_{4,0}(S^{3,1})$ over $C_2$ (whole), $\pi_{5,3}(S^{3,2})$ (known over $\mathbb{C}$ only: partly).

## 5. What is open

1. Where the picture goes. Recommended: a new page `/progress/`, and the bar of the stable stems also on the home page.
2. Whether the Lean graph goes on "What's new". Recommended: yes, at its top, linked to `/lean/#proved`.
3. The goals other than 128.

On the site, the counting belongs in the build (`scripts/build_browser_data.py`), so that the numbers change by themselves. The build on the server
may not have the whole git history, so the points of the Lean graph should be a small file in the repository with one line per change.

## 6. How to make the page again

```bash
uv run python research/progress-charts/count.py
```

```bash
uv run python research/progress-charts/history.py
```

```bash
uv run python research/progress-charts/draw.py
```

`count.py` (under a minute) expands the atlas to the goal windows, which are larger than the windows of the site; it only reads `data/atlas.yaml`.
`history.py` reads the Lean files of every commit from git. The date and the commit in the page's first lines are text in `template.html`.
