# One picture for each area of the site

Proposed 2026-12-23; nothing in `web/` is changed. Konrad, on the backdrops of `visualization-ideas.md` §0: "I like the look. Please figure
out how to develop this into a consistent brand aesthetic such that each of our main areas has one logo identity, i.e. one image for ext,
another for lean, etc." The drawings and the programs that make them are local and gitignored.

## 1. The idea

The logo shows Sisyphus with a globe. **Every area gets that globe, with another drawing on it.** The same drawing exists in two sizes:

- the **mark**: the globe's ring with the motif inside, 0.3 to 1.5 kB packed, for the heading and for small places down to 20 px;
- the **backdrop**: the motif opened up, 1.6 to 37 kB packed, for the head of the page and for the preview image.

One area, one motif: no motif is used for a second area, and none stands for a value or a status.

## 2. The twelve

| Area | Motif | Why this one | Drawn from |
|---|---|---|---|
| **Atlases** | The stable stems on a spiral, eight to the turn | the values themselves; the dark spokes are the image of J | the atlas's data |
| **Maps** | Fibres of the Hopf map; as a mark the Hopf link | the best-known map between spheres | formula |
| **Ext** | The Adams E₂ page to stem 95; as a mark its corner, stems 0 to 3 | it is the thing on the page | `data/ext/` |
| **Open problems** | Circles that all touch in one point, the point left white | everything runs towards the one place we cannot fill in | formula |
| **Lean** | The sphere cut by the octahedron's nine mirrors into 48 equal triangles | small pieces that fit without a gap | formula |
| **Tools** | Trefoils wound on a torus, the fibres of a map of Hopf invariant six | the look of something a machine has wound | formula |
| **Techniques** | Two circles become one | the step in the film of 2η = 0: cobordism at work | formula |
| **Notes** | A framed circle, three times, until the frame is at rest | the drawing with which stem 1 is explained | formula |
| **Dissent** | Two families of circles, slightly out of register | two sources that almost agree | formula |
| **References** | Every source a spine on a shelf, by year; the taller, the more often the atlas cites it | the shelf of the logo | the atlas's data (width of a spine: decoration) |
| **Contribute** | Circles packed in a circle | in every gap there is room for one more | formula |
| **About** | The globe of the logo | the whole | formula |

The third column is a reading, not mathematics. The lines are computed; the programs check that no two circles of the
packing overlap, and the identity behind the octahedron. How often a source is cited is counted as mentions of its id in `data/atlas.yaml`.

## 3. The rules

1. **One ink.** The brand colour, light or dark, nothing else. The theories' colours stay with the atlases' signs (SPEC §13.30).
2. **One pen, three strengths**: heavy, plain, fine. A backdrop has few heavy lines, on the one thing it is about.
3. **One ring** for all marks, 7 of 128 units. Inside it a motif has to be recognisable at 32 px.
4. **Computed, not sketched.** Whoever adds an area adds a function to the program, not a file from elsewhere.
5. **Behind heads only**, at the right edge and faded towards the text; never behind a table, a diagram or a form, never on paper, never in motion.
6. **Silent.** A screen reader hears nothing; the heading says the name. What the drawing shows is said once, in a key on `/conventions/`, beside that of the signs.

**What stays as it is.** Sisyphus is the logo of the whole; the favicon does not change with the area. The atlases keep their bars, pieces and
rings: a mark says where on the site one is, a sign which theory one reads. Pages below an area (`/tables/`, `/news/`, a technique, a stem) take the mark of the area.

## 4. Where they go, as tried on the built pages

The browser put them on the twelve real pages at 1280 px, light and dark, and at 375 px; nothing got wider.

- **Mark beside the heading**: works on all twelve, also on the phone. This alone gives each area its face.
- **Backdrop at the full width of the page**: does not work. It ran under the introductions.
- **Backdrop in the right 42 % of the page**: works on ten. Not on *Atlases* and *Maps*, whose heads are full; there only the mark. Not below 64rem.
  On *Notes*, *Dissent* and *References* the text still reaches the faint edge of the drawing; those need a narrower drawing or shorter lines.
- **Preview images** (`web/assets/og/`): the backdrop at full strength with mark and name. The atlases keep their grids as cards.
- **Menu**: no marks in it. Twelve entries fill the bar already.

Marks at 20 px: *Lean*, *Dissent* and *References* close up; there they need a plainer version, as the logo has one. Not tried: Safari, Firefox, print, contrast measured.

## 5. Building it

1. The program into `scripts/`, the 24 files into `web/assets/areas/`, with `--check` like `scripts/logo.py`. *Atlases*, *Ext* and *References* change with the
   data: draw them at each release, not at each build. (M)
2. The mark beside the heading, the key on `/conventions/`, a paragraph in SPEC §13. (S)
3. The preview images. (S)
4. The backdrops on the ten pages. (S)

Steps 1 and 2 first; they carry most of the effect at the least risk.
