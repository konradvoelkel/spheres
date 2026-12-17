# Pictures of our progress

Asked for by Konrad on 2026-12-17. Status: **a draft to choose from; nothing is on the site.** Open: which picture, which goals, where (§5).

The page: [`progress-charts/progress-charts.html`](progress-charts/progress-charts.html), one file, opens in any browser. It shows six pictures
from the real data (commit `9fc1c6c`), for a distant and a nearer goal, light and dark.

## 1. The goals

A goal is a finite window of groups. It is a choice, not a fact.

| Atlas | Distant goal | Nearer goal | Why |
|---|---|---|---|
| Classical, stable | stems 0–300 | 0–126 | Konrad's proposal, three times as far as today (90); 126 is the last dimension of the Kervaire problem |
| Classical, unstable | stems 0–100, $n\ge2$ | 0–32 | the stable stems are known to 90, so 100 asks nearly the same of every sphere; the tables at the prime 2 end at 32 |
| Étale | as the classical unstable one | same | its values are the ℓ-completions of the classical ones |
| Motivic, stable | $\pi_{s,w}$ with $0\le w\le s\le100$ | $s\le30$ | for $w>s$ the group is 0 (Morel); negative weights are left out |
| Motivic, unstable | $S^{p,q}$ with $2\le p\le10$, $q\le5$, $q<p$; $0\le m\le19$, weights $0\le b\le q+4$ | $p\le8$, $q\le4$, $m\le4$ | Toda's range (stems to 19), over every perfect field |
| Motivic, η inverted | stems 0–300 | 0–126 | the formula is known for every $m$, but it contains the classical stem |
| $C_2$, stable | as the motivic stable one | same | so that the two can be compared |
| $C_2$, unstable | as the motivic unstable one | same | the same |
| $\operatorname{SU}(n)$, $\operatorname{SO}(n)$, $\operatorname{Sp}(n)$ | degrees to 50 | to 23 | the tables end at 23; 50 is about twice as far |

Not in any window, because they would make the numbers look better than they are: groups that are 0 for reasons of dimension, spheres of
dimension 1 and $\operatorname{SO}(2)$, and copies of the same stable group. All stable groups of one stem (or degree) count once, at the first $n$ where they are stable.

## 2. How a group is counted

Each group counts once, by the best thing the atlas knows about it.

| Class | What it means |
|---|---|
| Proved in Lean | the whole group, by a proof without `sorry` for this group (as the site decides it; for a stable group, for one $n$ in the stable range) |
| Wholly known | the whole integral group, proved in the literature. Over fields: for every perfect field, without a hypothesis (with η inverted: characteristic ≠ 2, which that atlas assumes anyway) |
| Partly known | only over some fields or under a hypothesis; or with an unknown piece (an extension, a summand `?`, the name of a group that is not known); or only at some primes; or announced, not proved |
| Only a trace | a bound: the group contains something, or is not 0 |
| Open here | nothing. The literature may know more than the atlas |

- A 2-primary value is never the whole group.
- A rational value alone counts as open: Serre's theorem gives it for every sphere, so it says nothing about progress. The site treats it the same way.
- A value that only names another group (such as $\pi^s_k$) is as good as what is known about that group.
- `citation_checked` and `unverified` are counted apart (letters `W` and `U` in `count.py`). In these windows `U` is 0: every wholly known group has a
  value that was read at its source.

## 3. The numbers

Distant goal:

| Atlas | Groups | Lean | Whole (literature) | Partly | Trace | Open | Whole, share | No gap up to |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| Classical, stable | 301 | 1 | 88 | 35 | 37 | 140 | 30 % | stem 84 |
| Classical, unstable | 5,151 | 2 | 584 | 636 | 1,691 | 2,238 | 11 % | stem 31 |
| Étale | 5,151 | 0 | 586 | 0 | 0 | 4,565 | 11 % | stem 31 |
| Motivic, stable | 5,151 | 0 | 101 | 3,992 | 30 | 1,028 | 2.0 % | stem 0 |
| Motivic, unstable | 6,300 | 0 | 288 | 182 | 70 | 5,760 | 4.6 % | none |
| Motivic, η inverted | 301 | 0 | 89 | 212 | 0 | 0 | 30 % | stem 84 |
| $C_2$, stable | 5,151 | 0 | 68 | 145 | 0 | 4,938 | 1.3 % | stem 7 |
| $C_2$, unstable | 6,300 | 0 | 1,582 | 0 | 0 | 4,718 | 25 % | none |
| $\operatorname{SU}(n)$ | 624 | 1 | 210 | 21 | 0 | 392 | 34 % | degree 13 |
| $\operatorname{SO}(n)$ | 1,275 | 4 | 273 | 9 | 0 | 989 | 22 % | degree 14 |
| $\operatorname{Sp}(n)$ | 324 | 1 | 106 | 0 | 0 | 217 | 33 % | degree 16 |
| All | 36,029 | 9 | 3,975 | 5,232 | 1,828 | 24,985 | 11 % | |

Partly known, by reason: 1,719 only over some fields, 169 with an unknown piece, 3,337 only at some primes, 7 announced.

Nearer goal, share wholly known: classical stable 70 %, classical unstable and étale 94 %, motivic stable 6 %, motivic unstable 18 %, η inverted 70 %,
$C_2$ stable 14 %, $C_2$ unstable 37 %, SU 81 %, SO 83 %, Sp 82 %; all together 2,264 of 4,796 (47 %). The same 9 groups are in Lean.

61 statements are proved in Lean, but only 9 groups of the windows are. The others are about groups that are 0 for a simple reason, about spheres of
dimension 1, or about maps.

Checks:

- For the nearer goals, the class "whole" was compared with the cells file of the site (`build/data/cells.json`), group by group. Where both have
  the group they agree, with one exception: $\pi_{50}(S^{26})$ is stable (stem 24, known), but the site shows only its 2-primary part.
- Looked at one by one: $\pi_3(S^2)$ (Lean), $\pi_{35}(S^4)=\mathbb{Z}/510\oplus(\mathbb{Z}/2)^7$ (whole), $\pi_{37}(S^5)$ (known at 2 and 3 only: partly),
  $\pi_{12}(\operatorname{SU}(5))=\mathbb{Z}/360$ (whole), $\pi_{23}(\operatorname{SO}(10))$ (at 2 only: partly), $\pi^s_{85}$ and $\pi^s_{86}$ (bounds: a trace),
  $\pi_{4,0}(S^{3,1})$ over $C_2$ (whole), $\pi_{5,3}(S^{3,2})$ (known over $\mathbb{C}$ only: partly).

## 4. The pictures

| | Picture | Good | Weak |
|---|---|---|---|
| A | Konrad's rectangles inside each other | one look; the small Lean part stays visible | areas are hard to compare; does not say which groups are missing |
| B | Konrad's bars for all atlases | compares the atlases; shows the partly known groups too | Lean is thinner than a hair; the share depends on the goal |
| C | one small square per group, at its place | shows how much, where the edge is and which groups are missing; both goals in one picture | needs space; no percentage in the picture itself |
| D | how far without a gap | "known up to stem 84" is how the field talks; hardly depends on the goal | one open group stops the bar |
| E | progress over time, from git | shows movement | only two weeks so far, and it moves in jumps |
| F | Lean against the 2,787 statements of the atlas | a fair goal for Lean: 61 proved | counts statements, not groups |

## 5. Recommendation, and what Konrad decides

**C, on a new page `/progress/`**, with the bars (B) on top as the summary, and the strip of stable stems 0–300 also on the home page. C is
Konrad's black rectangle with each group at its place, so nothing of the idea is lost. Take the distant goals; the nearer goal is the white line inside.
F fits as one line on `/lean/` ("61 of 2,787 statements proved"). E can come when there are some months to show.

To decide: (1) which picture, (2) the goals of §1, (3) where on the site.

## 6. How to make the page again

```bash
uv run python research/progress-charts/count.py
```

```bash
uv run python research/progress-charts/draw.py
```

`count.py` (about a minute) expands the atlas to the goal windows, which are larger than the windows of the site; it only reads `data/atlas.yaml`.
`history.py FIRST LAST` adds days to `history.json`. The date and the commit in the page's first lines are text in `template.html`. If a picture goes
on the site, the counting belongs in the build (`scripts/build_browser_data.py`), and the numbers then change by themselves.
