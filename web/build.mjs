// Static site build for the Atlas of Spheres: build/atlas-bundle.json -> dist/. KaTeX runs here only.
//   node web/build.mjs [--bundle build/atlas-bundle.json] [--out dist] [--env site/site.env]
// Fails on: KaTeX errors (strict), unfilled placeholders, escaped tags, broken internal links,
// unexpected scripts, missing env keys; for search: invalid JSON-LD, duplicate titles, descriptions outside
// 50–160 characters, canonicals to non-canonical pages, a sitemap that is not exactly the indexable pages.
//
// The code is in web/site/: each module reads the bundle and the modules above it in this list, never one below.
//   config, bundle                    the arguments and site.env; the data and its indexes
//   text, links, badges, sources      words, addresses, marks and citations, used everywhere
//   output                            the pages and files collected for writing
//   console, explorer, templates      the grid, its button rows and the cell drawer
//   essays, notes, problems, errata, efforts  what is attached to cells and items
//   frame, jsonld, citation           what every page has around its content
//   progress                          how far each atlas is, drawn as SVG
//   pages/*                           one module per kind of page; importing it adds its pages
//   backdrops                         the drawings beside the headings of the areas
//   write, check                      dist/ written, then read back and checked
// web/lib/ holds the pure helpers with unit tests, web/assets/ what the browser gets.
import "./site/pages/atlases.mjs";
import "./site/pages/items.mjs";
import "./site/pages/groups.mjs";
import "./site/pages/real-forms.mjs";
import "./site/pages/home.mjs";
import "./site/pages/maps.mjs";
import "./site/pages/ext.mjs";
import "./site/pages/mod-tau.mjs";
import "./site/pages/odd.mjs";
import "./site/pages/real.mjs";
import "./site/pages/real-ext.mjs";
import "./site/pages/c2-ext.mjs";
import "./site/pages/explainer.mjs";
import "./site/pages/first-unknown.mjs";
import "./site/pages/stem-orders.mjs";
import "./site/pages/homotopy-spheres.mjs";
import "./site/pages/open.mjs";
import "./site/pages/lean.mjs";
import "./site/pages/tools.mjs";
import "./site/pages/techniques.mjs";
import "./site/pages/tables.mjs";
import "./site/pages/notes.mjs";
import "./site/pages/essays.mjs";
import "./site/pages/history-works.mjs";
import "./site/pages/corrections.mjs";
import "./site/pages/how-known.mjs";
import "./site/pages/k-groups.mjs";
import "./site/pages/new-results.mjs";
import "./site/pages/retired.mjs";
import "./site/pages/refs.mjs";
import "./site/pages/contribute.mjs";
import "./site/pages/progress.mjs";
import "./site/pages/texts.mjs";
import "./site/backdrops.mjs";
import "./site/write.mjs";
import "./site/check.mjs";
