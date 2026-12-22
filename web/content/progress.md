# How far are we?

Each atlas has a goal: a finite window of groups, further than they are known today. Each bar is one atlas, and its full length is the goal. Each column is one stem, filled by what is known of its groups. The thin line under a bar shows how far every group is wholly known, without a gap. "Every group" opens the bar: the same columns, with one square for each group.

{{bars}}

The percentage counts groups, not columns. In the unstable atlases later stems have more groups, so it can be smaller than the bar looks.

## Proved in Lean

The last step of the atlas is a proof in [Lean](/lean/). This is how many of its statements are proved, day by day. Only {{lean_groups}} of the squares above are light blue: the other proofs are about groups that are 0 for a simple reason, about spheres of dimension 1, or about maps.

{{lean_graph}}

## The numbers

{{numbers}}

## The goals

{{goals}}

## How a group is counted

Each group counts once, by the best thing the atlas knows about it.

- **Proved in Lean:** the whole group, by a proof without `sorry` for this group. For a stable group, one $n$ in the stable range is enough.
- **Wholly known:** the whole group, proved in the literature or concluded by the atlas from results proved there. Over fields it must hold for every perfect field; with $\eta$ inverted, of characteristic $\neq2$.
- **Partly known:** only at some primes, only over some fields or under a hypothesis, with an unknown piece (an extension, a summand), or announced and not yet proved. A value at the prime 2 never counts as the whole group.
- **Only a trace:** something is known to be in the group, or the group is known not to be 0.
- **Open here:** the atlas has nothing. The literature may have more. A rational value alone counts as open, because Serre's theorem gives it for every sphere.

Groups that are 0 for reasons of dimension are left out, and so are spheres of dimension 1 and $\operatorname{SO}(2)$. All stable groups of one stem or degree count once.
