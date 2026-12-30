# Which values rest on a computer calculation

The page is `/how-known/`, the rules are in `SPEC.md` §9.18a, the records in `web/content/how-known.json`, the counting in `scripts/how_known.py`. This note says what the data can tell and what is left to do.

## What the data tell

No field says "computed" or "by hand". Usable are:

- **Lean marks**: which value has a proof without `sorry`.
- **`conclusion: atlas`**: which value is our own; the text of the item (statement, sketch, note) names our programs, but not always whether the value needs them or they only checked it. That was sorted by hand.
- **The works a value cites**, with their roles. Whether a work uses a program is in its `contains`, `read` or `note` only now and then; it was recorded by searching the text.
- **`techniques`** says which method, not who carried it out: an Adams spectral sequence can be done either way. Not used.
- **The year** of a work is not used, except where it is before there were programs: Mahowald's memoir of 1967 already rests on "a large computer".

## Classes

Checked by Lean; in the literature, no program named; in the literature, with a program; concluded by the atlas by argument, from programs of others, or computed by the atlas; not recorded.

## What is left

- Works without a record: the page lists them with the number of groups that wait for each. The first ones are Weibel's K-book, Asok, Hoyois and Wendt (part III), Keurentjes, Gant and Williams, and Mimura's chapter in the handbook. Each needs its text, a search for the words that the page names, and a line in `web/content/how-known.json`.
- `Xu2016` and `WangXu2017` have a computer calculation of Ext among their references, or name one, and do not say which step uses it. They stay without a record until somebody has followed the proofs.
- The search sees only what a work says itself. A result it takes from another paper can rest on a program without a word about it.
- Programs with certificates, which Lean could check, would move values out of the classes that rest on a program: `verified-programs.md`.
