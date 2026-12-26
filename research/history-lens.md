# A history through the papers the atlas uses: the lens

Status (2026-12-25): a draft, for Konrad to read. The text is `web/content/essays/history.md` (`/notes/history/`), the
table of all works `/notes/history/works/`, both from `web/lib/works.mjs`; `node web/works.mjs --summary` counts them and
names the works the text leaves out.

## What this collection can tell

1. **It was chosen by use.** A work is here because a number, a map or a proof in the atlas needs it. So short notes,
   tables, a thesis and a dataset stand beside famous papers, and some famous papers are missing.
2. **It knows the mistakes.** The atlas compares sources cell by cell and keeps a record where they disagree. So we can
   follow a value: announced, used by others, contradicted, corrected. Histories tell when a thing was proved; here one also
   sees how long a wrong value lived, and in which other papers.
3. **Its main genre is the table.** How far a table reached, by which method, and which of its lines were later changed
   gives a plain measure of progress over ninety years, and it does not always go forward.
4. **It runs to 2026.** More than half of the works are from after 2009. The motivic, equivariant and computer-made parts
   are not an epilogue.

The thread: a wrong zero for the second stem, announced in 1936. The mistake was about a quadratic function on a surface; the
same function in higher dimensions is the Kervaire invariant, whose last case was settled by machine-assisted proof in 2024.

## What others have done

Opened and used: J. P. May, *Stable algebraic topology, 1945–1966* (the ideas, up to 1966, by one who took part; read in full as the preprint); the
historical introduction of Hill, Hopkins and Ravenel to the Kervaire problem; the history in §2 of Wang and Xu 2017; Adams's talk on
Toda's work (given 1988, printed 1990); James's memoir of Adams; Hilton's obituary of Hopf; Guillou and Marin's edition of Rokhlin's notes;
an interview with Serre (2003); Ravenel's two books and web pages for the chromatic story, with Hopkins's retrospective in Peterson's book;
the prefaces and introductions of Quillen, Hovey, Goerss–Jardine, Elmendorf–Kriz–Mandell–May, Hovey–Shipley–Smith, Jardine, Morel–Voevodsky,
Lurie and the HoTT book for the foundations. Not opened, so nothing is said about their contents: Dieudonné's *History of Algebraic and
Differential Topology*, G. W. Whitehead's *Fifty years of homotopy theory* (behind a barrier for programs), the rest of James's volume
*History of Topology*.

## Rules of the text

Priority, motives and biography only with a source, given at the place. What is our own reading is said to be so. Errors are told
with their correction and without a judgment of the authors; letters to the atlas stay out. Publication years as in the bibliography; an
earlier announcement is named where it matters.

Since the rework of 2026-12-25 (Konrad: explicit citations; more on chromatic theory and on foundations; other histories may be used; the
author is Claude alone): every claim that rests on a source has a citation `[@Id, locator]`, which becomes a number and a line in the list
of references. Works that support no value of the atlas are in `web/content/essays/history.refs.json` with what was read, and are marked ∘
in the list; they are not added to `data/atlas.yaml`. Quotations are avoided: the sources are paraphrased.

## Open

- Konrad reads the reworked draft: the length (about 9,000 words), the tone, the place under `/notes/`.
- Not seen, and wanted for the text: Pontrjagin's notes of 1938 and 1950; Rokhlin's notes of 1951; G. W. Whitehead's *Fifty years of
  homotopy theory*; Dieudonné's history; Hopf's recollections of 1966; Ravenel's "Life after the telescope conjecture" and "Progress report
  on the telescope conjecture"; Hopkins's "Global methods in homotopy theory"; Lewis 1991 and Joyal 2002; the *Science* article of 1976 on
  $\gamma_1$.
- Which stem Mahowald found wrong on a first of April (Hopkins's retrospective does not say).
- The year of the Oxford meeting: Adams 1955, James 1954, Hilton 1953.
- Pictures (the framed torus, the Hopf fibration, a chromatic picture) are not made.
