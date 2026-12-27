# Wishes for the site

Moved out of `TODO.md` on 2026-12-26: things that would be nice and that nobody misses. Real faults stayed in `TODO.md`. Strike what will never be done;
what is to be done goes back to `TODO.md`. They come from the search audit of 2026-12-16 and the reviews with twelve personas of 2026-12-06 and 2026-12-07.

## Search, speed, machines

- Speed on the phone, the rest: `/` and `/classical-unstable/` block for about 0.6 s (a four times slowed processor; 1.3–1.5 s before the grid
  started with a corner, 2026-12-26), `/open/classical-unstable/` 0.2–0.3 s. What is left is the first layout of the table in the page and of the
  corner that replaces it, and the 23 MB data module (the generators are 6 MB of it; bands). Worked: TBT under 200 ms. The home page repeats 97 % of `/classical-unstable/`: a
  window of the grid there would do (Konrad decides).
  Reading that data as JSON (`fetch`, then `json()`) instead of as a module: 0.4 s instead of 1.2 in Firefox, 0.5 instead of 0.7 in Chromium
  (a busy desktop, 2026-12-27). It needs `connect-src 'self'`, which the server sends while the write path is on; with it off the grid would stay the
  static table, against SPEC §13.23 (Konrad decides).
- Extracted text: a superscript over a subscript (`.katex.ktx .ss`, 7,769 on 404 pages, e.g. $\pi^s_{21}$ in tables) still reads in pieces,
  since its `sup` and `sub` are blocks; `writing-mode: vertical-lr` on `.ss` joins the text but moved glyphs by up to 23 px (tried 2026-12-21).
  The single marks (`u.tx`) read whole since 2026-12-21. The 480 formulas KaTeX renders read about three times.
- `/open/` for language models: a Markdown twin linked
  from the page and `llms.txt`; `/open/classical-unstable/` (1.15 MB) split by sphere or stem range; titles of
  `open_unknown` entries that state a theorem renamed to name the group (data, Konrad's call).
- Technique pages Google shows for broad searches: a classical section on Hopf fibrations (link the essay `/notes/hopf-fibrations/`), the classical Hurewicz theorem, an
  overview of the spectral sequences; links between techniques.
- Toda's tables of odd-primary stems (`toda_1966_*`, `toda_1968_*`) carry no technique: the method rests on Part I of the series, not read.
  Mimura 1965 is labelled from Oda's description of it (1979, p. 49), not from the paper.
- Competing pages named by their source and linking each other: Hatcher p. 339 and Toda 1962; the two Mimura–Toda pages on the 20-stem; Mimura and
  Mimura–Mori–Oda where they cover the same cells. C₂ and motivic sphere pages overlap (the cell chooser inside `<main>`).
- Sources per row: 174 of 1,387 classical sphere rows and 51 of 127 stem rows (counted 2026-12-21) show only the works inline, since their table has several
  citations (Toda 1966; Toda 1967, 1968; Ravenel 2003; Behrens–Hill–Hopkins–Mahowald); the locators are in the Sources list. Locators per row, and Hopf 1931 as the
  first source of π₃(S²), need data saying which citation covers which row.
- For machines: JSON for the 163 stem and classical sphere pages (or llms.txt sends single lookups to the pages); scripts and styles with a hash in the name, then immutable.

## Finding one's way, citing, data

- A figure on the home page (the Hopf fibration, or the stem-k diagonal of the grid).
- The essays on `/notes/` have a figure only for the image of J. The Hopf fibrations (linked circles) and the K3 argument would gain most from one.
- nLab links per atlas, map and technique (the concept map of the atlases and maps is on `/maps/` and the home page).
- `/open/` and its pages per atlas: the lists of open groups as tables (Konrad, 2026-12-23: later). Columns: group, what is known (the
  2-complete, odd and rational parts, the order or its range), what is missing in one phrase (such as "whether $2\cdot[h_1f_2]=0$" for stem 85),
  source. It replaces the lists on `/open/groups/` and, on `/open/classical-stable/`, the column "What the other atlases
  say", which said "nothing yet" in 28 of 29 rows on 2026-12-23. The list of
  open stable stems is made from entries with status `open_unknown`; stems known only in part are named above it, and belong in the table.
- `/techniques/`: a classical group in teaching order (Freudenthal, Hopf, Serre, EHP, Adams, ANSS). Classical console: "2-primary part" is a coefficient, not a base; motivic console: "char 2".
- Copy and print: CSV/LaTeX of a grid, table pages in Toda's n×k layout (copied formulas paste as TeX since
  2026-12-21).
- `/data/classical-*-cells.json` files classical values under `"level": "sections"` (the pages no longer say so);
  rename only with a note in the data's changelog, since readers of the JSON may rely on it.
- `/lean/statements.json` with all statements.
- The motivic unstable page's start sphere: S^{1,1} (π₁,₁(S¹,¹) in view) instead of S^{3,2} is a one-line
  `default_target` change, but it breaks existing `/motivic-unstable/#cell=` links and smoke tests that assume S^{3,2}.
  Konrad, 2026-12-21: not now.
