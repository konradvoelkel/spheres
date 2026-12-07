# A data API for the atlas? (2026-12-07)

Question (Konrad): should we serve the data through some kind of API (REST? MCP?), or do we already?

Short answer: we already publish the source data, but not the answers. `atlas.json` holds entries, families,
rules and tables; the value of a cell such as $\pi_{6,4}(S^{3,2})$ over $\mathbb{C}$ comes only after the families
are expanded, the rules applied and values carried along the maps, and that happens in `scripts/atlas/` and
`scripts/build_browser_data.py` at build time. The expanded cells reach the public only in the grid modules, which
are the site's internal format. Recommendation: publish the expanded cells as a documented static file (option a)
now, add CORS on the server, and build a small local MCP server on top of that file only once someone wants it. No
dynamic REST service.

## 1. What is served today (checked live, GET only, 2026-12-07)

The live site is at `v0.1.0+14`, commit `ca58982` (= `origin/main`).

| URL | What it is | Size (raw / brotli) | Fit for programs |
|---|---|---|---|
| `/atlas.json` | the source data, with `release`, `commit`, `built`, `schema_version` 2, `license` at the top; references, rules, map rules, families, tables, entries, notes, problems, errata, efforts, formalization targets | 1.55 MB / 205 KB (≈ 350k tokens) | yes, for the items; **no cell values** without re-running the expansion |
| `/atlas.schema.json` | its JSON Schema (Draft 2020-12) | 72 KB / 7 KB | yes |
| `/lean/targets.json` | 18 formalization targets with item, URL, status, verification, the Lean side | 6 KB br | yes |
| `/lean-audit.json` | the axiom audit of the Lean build | 3 KB br | yes |
| `/assets/data/<atlas>[-<sphere>].<hash>.js` | the grid's data per atlas page (132 modules, 59 MB on disk; `classical-stable` alone 2 MB): an ES module with abbreviated keys (`st`, `vf`, `pl`), indices into an array of prerendered KaTeX HTML | 59 MB total | **no**: hashed names that change every build, presentation-shaped, undocumented, JS not JSON |
| item pages `/<atlas>/e/<id>/`, `/f/`, `/t/`, `/r/` | HTML, BibTeX per item | | for humans and crawlers |
| per-cell addresses `/<atlas>/s/<p>-<q>/?base=…#cell=<id>` and table rows `#cell-<id>` | "Cite this cell" (BibTeX + text, `web/assets/cite.js`) | | a stable address, but the cell lives in a fragment the server never sees |
| `/api/health`, `/api/votes`, `/api/votes/{confirmations,doubts}`, `/api/submissions` (GET); `/api/submit`, `/api/vote` (POST) | the write path (SPEC §14.5): submissions and votes only | | not a data API, and not documented as one |

Not built: `build/atlas-bundle.json` (64 MB, the expanded cells with all their links) stays on the build machine.
Not present: `/llms.txt`, `/.well-known/…`, the planned plain tables `/<atlas>/table/` (404 today, TODO M10),
`/lean/statements.json` (TODO).

Headers: every file `Cache-Control: no-cache` with an ETag (revalidated each time; right for `atlas.json`, wasteful
for the hashed modules, already a TODO); brotli; **no `Access-Control-Allow-Origin`** on anything, so curl, Python
and agents can read the files but a web page on another origin (an Observable or JupyterLite notebook, another
atlas's JavaScript) cannot. `robots.txt` says `Disallow: /` and every response carries `X-Robots-Tag: noindex`
(staging); agents that honour robots.txt stay away until M14.

Advertised: About and "What's new" link `atlas.json` and its schema "for reuse", CC BY 4.0 for the data, MIT for the
code. No page says what the fields mean or which of them are stable.

Repository side: `scripts/atlas/` is importable from a checkout, but the project is `package = false`, not on PyPI;
an outsider gets the expansion only by cloning and running `uv sync`.

## 2. Who would use it, and what they lack

| User | What they want | What they get today | What they lack |
|---|---|---|---|
| Mathematician looking up a group | one value, its sources and status | the site; "Cite this cell" | nothing an API would fix; a CSV/LaTeX export of a grid is already a TODO |
| Script or notebook (Python, Sage, Julia) | "give me $\pi_{n+k}(S^n)$ for $k\le 20$", "all open cells over $\mathbb{R}$", "every value resting on Isaksen–Wang–Xu" | `atlas.json`, which would mean re-implementing families, rules, base inheritance and transport along maps, and getting it subtly wrong | **the expanded cells** as data, with coordinates, base, level, localization, value (TeX and plain), status, verification, origin and references, and a per-cell URL |
| LLM agent | one cell with its citation, in a few hundred tokens | `atlas.json` at ≈ 350k tokens (too big for a context; holds no cell values anyway) or the HTML pages | a small lookup; an agent that runs code can filter a cells file itself, a chat agent cannot: that is where MCP helps |
| Formalization (`lean/`, other provers) | statements and their status, per release | the Lean stubs in the repo, `/lean/targets.json` | `/lean/statements.json` (already a TODO); a query API adds nothing here |
| Other atlases, wikis, LMFDB-style sites | link to a cell, embed a value, mirror a release | item URLs; no CORS | CORS; a versioned file per release (Zenodo, M14) to mirror; a documented, stable cell id |

All of them lack the same two things: the **expanded cells** in a documented format, and a **contract** (field
meanings, which ids and URLs are stable, how versions change). None of them needs a live query service: the whole
expanded table of 13,431 values, trimmed to the fields above, is about 4.6 MB raw and 120 KB gzipped.

## 3. Options

**(a) Document static JSON as the API.** Generate `cells.json` (or one per atlas) from the bundle in
`build_browser_data.py`: one row per value with atlas, source and target coordinates, level, bases, localization,
TeX, plain text, status, verification, origin (item id and kind), references with locators, and its URL; the build's
release/commit/date at the top as in `atlas.json`; its own schema, validated by a test. A `/data/` page (or a section
of About) that says what each file holds, which fields and ids are stable, that the URLs are unversioned and each
release is archived on Zenodo, and how to attribute (CC BY 4.0). On the server: `Access-Control-Allow-Origin: *` for
`GET` on `/*.json` (Caddy, server repo, one matcher; safe, as the files are public and no cookie is involved).
*Cost:* about a day here, one line in the server repo. *Risk:* small; the format becomes a promise, hence the schema
and a `format_version`. No new process, no new attack surface, works in the archived copy (M14) too.

**(b) A read-only REST layer.** Dynamic, in `service.web` or a fourth unit: `GET /api/cell?atlas=…&p=…&q=…&a=…&b=…`.
It would need the expanded data on the server (the bundle, or the new `cells.json`), its own rate limits and tests,
and it widens a service that was kept small for the write path; the archived copy loses it. Static variant (one JSON
per cell, about 13k files): heavy for the deploy, and a single 120 KB file serves the same purpose. *Cost:* days plus
operations. *Not worth it* at this size: every client can load the whole table faster than it can write a query.

**(c) An MCP server.** *Local (stdio):* a small Python package (`spheres-mcp`, about 300 lines with the official SDK)
that fetches `cells.json` and `atlas.json` over HTTPS with ETag caching and offers tools such as `lookup(atlas,
sphere, stem, weight, base)`, `search(technique | reference | status | open)`, `item(id)`, `cite(cell)`. It runs on
the user's machine, costs the server nothing, and is a thin layer over (a): it needs (a) first. *Remote:* the only way
to reach claude.ai's web connectors and similar hosted agents, but it is a running service with its own limits and
abuse surface on a server managed from another repo, for an audience that does not exist yet. *Cost:* local a day or
two once (a) exists; remote much more, ongoing.

**(d) Nothing.** Honest for humans, who have the site. Not for programs and agents: `atlas.json` invites them to
compute cell values themselves, and a model that reads the families without the rules and the transports will
report wrong groups with a confident citation. That is the strongest reason to act.

## 4. Recommendation

1. **Now: (a).** `cells.json` with a schema and a `format_version`, a short `/data/` page, tests; the page names
   `atlas.json` (source), `cells.json` (answers), `atlas.schema.json`, `/lean/targets.json`, and says the grid modules
   are internal. Fold in what is already planned: `/<atlas>/table/` (readable by agents without JavaScript),
   `/lean/statements.json`, the CSV of a grid.
2. **Server repo, same batch:** CORS `*` on `GET /*.json`, and `immutable` for `/assets/data/*.<hash>.js` (the
   existing TODO).
3. **At going public (M14):** `cells.json` and `atlas.json` as files of the Zenodo record per release, so a citation
   can name exact data; mention the `/data/` page in the announcement; consider `/llms.txt` pointing at it.
4. **MCP later, local only**, when a reader or Konrad wants it: a stdio server over `cells.json`, in this repo or its
   own. Remote MCP and dynamic REST: no, unless a concrete user appears.

**First concrete step:** add a `cells` export to `scripts/build_browser_data.py` (from the bundle's
`atlases[].pages[].cells[].cands[]`, trimmed to the fields of §3a, plus the per-cell URL the drawer already builds),
write it to `dist/data/cells.json` and `dist/data/<atlas-path>-cells.json` with
`release`/`commit`/`built`/`format_version` at the top, a schema beside them and a
test that validates the file and checks one known value per atlas (e.g. $\pi_{6,4}(S^{3,2})=\mathbb{Z}/3$ with its
`requires`, stem 3 classical stable $\mathbb{Z}/24$).

**Decided (Konrad, 2026-12-07):** a `/data/` folder, with one file of all cells and one per atlas:
`/data/cells.json` and `/data/<atlas-path>-cells.json` (`/data/motivic-unstable-cells.json`, …, eight files, named by
the atlas's URL path as the site's pages are). The proposal for the rest, unless Konrad says otherwise: one schema
`/data/cells.schema.json` for all nine files (a per-atlas file is the big file restricted to one atlas, same header);
`/atlas.json` and `/atlas.schema.json` stay where they are, since About and "What's new" already link them, and the
`/data/` page lists them beside the cells files.

Whether an MCP server is wanted: decided below (no).

**Built (2026-12-07, live the same day):** `scripts/export_cells.py` (called by `build_browser_data.py`),
`schema/cells.schema.json`, the page `/data/` (`web/content/data.md`), "Data" in the footer, `cells.json` in the home
page's Dataset metadata, `tests/test_export_cells.py` and a check in the Playwright "citing" test; SPEC §13.26. The
files are larger than estimated in §2 because each value carries its sources and each cell what it shows per base:
6,058 cells with 13,431 values, `cells.json` 19.9 MB raw and about 0.65 MB gzipped (motivic unstable 9.9 MB / 326 kB;
the smallest, η-periodic, 81 kB / 4 kB). Each shown value repeats its `localization`: over an algebraically closed
field, $\pi_{6,4}(S^{3,2})$ shows the rational 0, which is not the group 0. CORS: since 2026-12-07 every `.json`
outside `/api` and `/mod` carries `Access-Control-Allow-Origin: *` (server repo, role `spheres`).

**Then (Konrad, 2026-12-07): "Download raw data [JSON]" and "Download PDF" on every page.** Each page with data has
its own file, `/data/<page path>.json` (`scripts/export_pages.py`, schema `page.schema.json`; a sphere's page gives a
cells file of that sphere); an atlas's page links its cells file; text pages have the PDF button only. Konrad chose the
print stylesheet over prebuilt PDF files: the button opens the browser's print dialog, so the PDF is always the page
as built and nothing extra is stored or rebuilt on the server. Prebuilt PDFs per release stay part of the M14
keep-a-copy item. SPEC §13.26.

**Decided (Konrad, 2026-12-07): no MCP server, local or remote, and no agent write path.** Reading: programs and agents
that run code load the `/data/` files and filter them; a chat agent with a fetch tool reads a page's own file (a sphere's
is about 100 kB); a local MCP server would reach neither group better, and a remote one is ruled out above. Writing:
contributions written by agents will come through the existing form, so the moderation and its rate limits carry that,
not a separate path; Konrad expects agents writing on people's behalf to matter in a year at the earliest. Done instead:
every page's head links its JSON file, `<link rel="alternate" type="application/json">`, so an agent that reads the HTML
finds the data without guessing. Still useful at going public (M14): `/llms.txt` pointing at `/data/`, and `robots.txt`
letting agents in, which today's staging `Disallow: /` keeps out.
