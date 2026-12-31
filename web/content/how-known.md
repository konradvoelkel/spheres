# How the values are known

Some homotopy groups follow by argument alone, from exact sequences, brackets and spectral sequences that people worked out on paper. Others need the output of a computer program: a large table of Ext, or differentials that a machine found. This page says for each atlas which is which, as far as our data tell, and for {{not_recorded}} of {{all}} groups they do not.

We count every group in our tables that has a value, once. Of these {{all}} groups:

{{summary}}

## What the classes mean

- **Checked by Lean.** The atlas has a [Lean proof](/lean/) of the value shown, without `sorry`. {{lean_nonzero}} of these groups are not zero, and {{lean_zero}} are zero or a set with one element. For the other {{lean_localized}} Lean checks only the group after tensoring with $\mathbb{Q}$, which the grid shows where no whole group is known.
- **In the literature, no program named.** A source states the value, and we searched the text of every work it rests on: none names a computer program that its results use. That is less than "proved by hand". A paper may use a result of another paper and not say that a program stands behind it, and a scan can hide a word from the search.
- **In the literature, with a program.** A source states the value, and at least one work it rests on says that its results use a program. [The list of these works](#the-programs-of-others) is below. For part of these groups an older proof without a program exists in work that we do not cite there.
- **Concluded by the atlas, by argument.** We conclude the value ourselves from works that name no program. In some tables a script of ours puts numbers into a proved formula or adds up the parts at each prime; we do not count that as a computation.
- **Concluded by the atlas, from programs of others.** The last step is ours, and what it starts from was computed by others.
- **Computed by the atlas.** The value needs the output of [our own programs](/tools/). Nobody has reviewed them. [Below](#our-own-programs) is what each result was compared with.
- **Not recorded.** We cite at least one work whose text we had no copy of to search, a private letter, or a work that does not say clearly what it uses. We do not guess, so these groups can belong to any of the classes.

A value that uses several works counts as resting on a program as soon as one of them does. If we have the same group from several sources, the way that needs least decides.

The three classes of the atlas's own conclusions are sorted by what a value needs. [New results](/new-results/) sorts the same conclusions by another question, whether they are new: there, what is *worked out from the literature* is kept apart from what is *computed or derived by the atlas*. None of our conclusions is refereed.

## Atlas by atlas

{{table}}

{{open}} more cells have only an open value and are not counted. [Tables of Ext](/ext/) are not counted here either: they are computed throughout, and [their own page](/ext/) says how.

## One example of each

{{examples}}

## The programs of others

These works say that their results use a program, at the place named here. The number says how many groups of the two classes above cite the work for that.

{{others}}

What the programs are and where to get them is on the page of [other tools](/tools/others/). For the unstable groups in the stems 33 to 50, first concluded from Baer's data, a program of our own [computes the same pages](/tools/#unstable-checks); the entries still cite Baer's preprint, so they are counted here.

## Our own programs

These results of ours need the output of our programs. "Compared with" names what gave the same groups by another way. An error that both ways share would not show.

{{own}}

The programs have [a page of their own](/tools/).

## What is not recorded

{{missing_n}} works stand between us and a full answer: we cite them, and have not recorded whether they use a program. The number says for how many of the unrecorded groups each is cited; many groups cite more than one.

{{missing}}

If you know that one of these works uses a program, or that it does not, [tell us](/about/#contributing).

## How we recorded this

No field of our data says "computed" or "proved by hand". The class of a value is put together from its Lean proof, from the works it cites, from the mark that a value is our own conclusion, and from a list that we keep by hand. For {{works_n}} cited works the list says whether the text names a program, and where, or which copy was searched. We looked for the words computer, program, machine, software and algorithm, and read each place where one stood; in old scans we searched the recognized text. The year of a paper is no guide: Mahowald's memoir of 1967 says that "a large computer" was important in the work. For our own conclusions, every one whose text mentions a program has a line that says whether the value needs it or whether it only checked the result.
