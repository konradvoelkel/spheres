# One backdrop for each area of the site

2026-12-23; nothing in `web/` is changed. Konrad, on the backdrops of `visualization-ideas.md` §0: "I like the look. Please figure
out how to develop this into a consistent brand aesthetic such that each of our main areas has one logo identity, i.e. one image for ext,
another for lean, etc." On the first version, the same day: "The faint backdrops make sense, they don't distract, but those globey logos are
useless distractions". So the round marks beside the headings are dropped, and an area is known by its backdrop alone. The drawings and the programs that
make them are local and gitignored.

## 1. The twelve

One area, one motif: no motif is used for a second area, and none stands for a value or a status.

| Area | Motif | Why this one | Drawn from |
|---|---|---|---|
| **Atlases** | The stable stems on a spiral, eight to the turn | the values themselves; the dark spokes are the image of J | the atlas's data |
| **Maps** | Fibres of the Hopf map | the best-known map between spheres | formula |
| **Ext** | The Adams E₂ page to stem 95 | it is the thing on the page | `data/ext/` |
| **Open problems** | Circles that all touch in one point, the point left white | everything runs towards the one place we cannot fill in | formula |
| **Lean** | The sphere cut by the octahedron's nine mirrors into 48 equal triangles | small pieces that fit without a gap | formula |
| **Tools** | Trefoils wound on a torus, the fibres of a map of Hopf invariant six | the look of something a machine has wound | formula |
| **Techniques** | Two circles become one | the step in the film of 2η = 0: cobordism at work | formula |
| **Notes** | A framed circle, three times, until the frame is at rest | the drawing with which stem 1 is explained | formula |
| **Dissent** | Two families of circles, slightly out of register | two sources that almost agree | formula |
| **References** | Every source a spine on a shelf, by year; the taller, the more often the atlas cites it | the shelf of the logo | the atlas's data (width of a spine: decoration) |
| **Contribute** | Circles packed in a circle | in every gap there is room for one more | formula |
| **About** | The globe of the logo, large | the whole | formula |

The third column is a reading, not mathematics. The lines are computed; the programs check that no two circles of the
packing overlap, and the identity behind the octahedron. How often a source is cited is counted as mentions of its id in `data/atlas.yaml`.

## 2. The rules

1. **Faint, or not at all.** A backdrop may be overlooked. No new sign beside a heading, in the menu or in a list.
2. **One ink.** The brand colour, light or dark. The theories' colours stay with the atlases' signs (SPEC §13.30).
3. **One pen, three strengths**: heavy, plain, fine; few heavy lines, on the one thing the drawing is about.
4. **Computed, not sketched.** Whoever adds an area adds a function to the program, not a file from elsewhere.
5. **Beside the text, not under it.** At the right edge of the head of a page, faded towards the text; never behind a table, a diagram or a form, never on paper, never in motion.
6. **Silent.** A screen reader hears nothing. What the drawings show is said once, on `/conventions/`.

The logo, the favicon and the signs of the atlases stay as they are. Pages below an area (`/tables/`, `/news/`, a technique, a stem) take the backdrop of the area.

## 3. As tried on the built pages

The browser put them on the real pages, light and dark at 1280 px and light at 1720 px.

- **Ten pages** have one: the right 42 % of the window, or 26 % where the text runs further (*Notes*, *Dissent*, *Contribute*, *About*). On *References* the introduction
  needs the line length of the other pages.
- **None on *Atlases* and *Maps***, whose heads are full, and none below 64rem. The two motifs are for the preview images.
- **Preview images** (`web/assets/og/`): the backdrop at full strength with the name. The atlases keep their grids as cards.

Not tried: Safari, Firefox, print.

## 4. Building it

1. The program into `scripts/`, the 12 files (1.6 to 37 kB packed) into `web/assets/areas/`, with `--check` like `scripts/logo.py`. *Atlases*, *Ext* and *References* change with the
   data: draw them at each release, not at each build. (M)
2. The backdrops on the ten pages, the key on `/conventions/`, a paragraph in SPEC §13. (S)
3. The preview images. (S)
