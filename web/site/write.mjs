// Writes dist/: pages, assets, data, robots.txt, llms.txt, the sitemap.
import { cpSync, existsSync, mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { BUNDLE, DATA_DIR, ORIGIN, OUT, REPO, ROOT, SITE, STAGING } from "./config.mjs";
import { B, GS, GU, READING_LIST, READING_LIST_FILE, RELEASE, VDATE, VERSION } from "./bundle.mjs";
import { styleSheet } from "../lib/stylesheet.mjs";
import { plainLabel } from "./text.mjs";
import { DATA, pageMeta, pages, writeLater } from "./output.mjs";
import { atlasPath } from "./links.mjs";
import { SPHERE_NS, sphereUrl, STEM_PAGE } from "./group-index.mjs";
import { OG, OG_DIR, page } from "./frame.mjs";
import { PROVED_JSON } from "./lean-report.mjs";
import { EXT_FILES, LARGE, LAST_STEM } from "./ext.mjs";

rmSync(OUT, { recursive: true, force: true });
mkdirSync(OUT, { recursive: true });
for (const [path, html] of pages) {
  mkdirSync(join(OUT, path), { recursive: true });
  writeFileSync(join(OUT, path, "index.html"), html);
}
page("/404/", {
  title: "Not found",
  description: "Page not found.",
  canonical: null,
  noindex: true,
  body:
    '<h1>Not found</h1><p>There is no page at this address. Try the <a href="/">atlases</a> or the <a ' +
    'href="/refs/">references</a>.</p>',
  narrow: true,
});
writeFileSync(join(OUT, "404.html"), pages.get("/404/"));
for (const [path, text] of writeLater) {
  mkdirSync(dirname(join(OUT, path)), { recursive: true });
  writeFileSync(join(OUT, path), text);
}
pages.delete("/404/");
mkdirSync(join(OUT, "assets/data"), { recursive: true });
for (const [name, text] of DATA) writeFileSync(join(OUT, "assets/data", name), text);
mkdirSync(join(OUT, "assets/katex"), { recursive: true });
for (const f of [
  "nojs.css",
  "app.js",
  "find.js",
  "find-core.js",
  "explorer.js",
  "cells.js",
  "cell-links.js",
  "drawer.js",
  "lists.js",
  "dom.js",
  "words.js",
  "grid-core.js",
  "gridmap.js",
  "gridmap-input.js",
  "coef.js",
  "cite.js",
  "download.js",
  "reach.js",
  "progress.js",
  "progress-core.js",
  "theme.js",
  "favicon.svg",
  "favicon.ico",
  "logo.svg",
  "logo-mark.svg",
  "apple-touch-icon.png",
  "icon-512.png",
  "logo-1024.png",
])
  cpSync(join(ROOT, "web/assets", f), join(OUT, "assets", f));
writeFileSync(join(OUT, "assets/style.css"), styleSheet());
// the text fonts with their licence; subset.sh, which cuts them, stays here
cpSync(join(ROOT, "web/assets/fonts"), join(OUT, "assets/fonts"), {
  recursive: true,
  filter: (f) => !f.endsWith(".sh"),
});
for (const name of OG) cpSync(join(OG_DIR, `${name}.png`), join(OUT, "assets/og", `${name}.png`));
// KaTeX's stylesheet with font-display: swap instead of block (SEO audit 2026-12-07: with block, formulas stay
// invisible until their font is loaded); the build fails below if a `block` is left.
writeFileSync(
  join(OUT, "assets/katex/katex.min.css"),
  readFileSync(join(ROOT, "node_modules/katex/dist/katex.min.css"), "utf8").replace(
    /font-display:\s*block/g,
    "font-display:swap",
  ),
);
cpSync(join(ROOT, "node_modules/katex/dist/fonts"), join(OUT, "assets/katex/fonts"), { recursive: true });
cpSync(join(ROOT, "node_modules/katex/LICENSE"), join(OUT, "assets/katex/LICENSE.txt"));
cpSync(join(dirname(BUNDLE), "atlas.json"), join(OUT, "atlas.json"));
// The server's rebuild after an accepted contribution has no Lean toolchain; it reads the audit back
// from the live site (site/build-server.sh).
if (PROVED_JSON)
  writeFileSync(
    join(OUT, "lean-proved.json"),
    JSON.stringify({ generated: VDATE, commit: VERSION, statements: PROVED_JSON }, null, 1) + "\n",
  );
// written by build_browser_data.py beside the bundle: the axiom audit, or what lean/proved.txt records of it
if (existsSync(join(dirname(BUNDLE), "lean-audit.site.json")))
  cpSync(join(dirname(BUNDLE), "lean-audit.site.json"), join(OUT, "lean-audit.json"));
cpSync(join(ROOT, "schema/atlas.schema.json"), join(OUT, "atlas.schema.json"));
if (READING_LIST) cpSync(READING_LIST_FILE, join(OUT, "contribute/reading-list.json"));
mkdirSync(join(OUT, "data"), { recursive: true });
cpSync(DATA_DIR, join(OUT, "data"), { recursive: true });
for (const f of ["cells.schema.json", "page.schema.json"]) cpSync(join(ROOT, "schema", f), join(OUT, "data", f));
// the Ext tables, as the repository has them (SPEC §13.38)
mkdirSync(join(OUT, "data/ext"), { recursive: true });
for (const f of [...new Set(Object.values(EXT_FILES)), LARGE.table, "stem-bounds-2.json", "stem-ranges-lwx-2.json", "cmot-timing.json", "algnov-timing.json", "classical-2.json", "motivic-c-2.json", "motivic-r-2.json", "motivic-r-adams-2.json", "c2-guillou-isaksen.json", "c2-adams-2.json", "motivic-c-adams-2.json", "low-stems-2.json"]) cpSync(join(ROOT, "data/ext", f), join(OUT, "data/ext", f));
// /favicon.ico at the root, where browsers and crawlers look for it without asking the page
cpSync(join(ROOT, "web/assets/favicon.ico"), join(OUT, "favicon.ico"));
// The write path's endpoints and the moderation are no pages for search engines.
writeFileSync(
  join(OUT, "robots.txt"),
  STAGING
    ? "User-agent: *\nDisallow: /\n"
    : "User-agent: *\nContent-Signal: search=yes, ai-input=yes, ai-train=yes\nAllow: /\nDisallow: /api/\nDisallow: " +
        `/mod/\nSitemap: ${ORIGIN}/sitemap.xml\n`,
);
// /llms.txt (llmstxt.org): where programs and agents find the data, rather than scraping the pages
// (SPEC §13.26). It promises /stem/<k>/ for every k of a range: the stems are that range, without a
// gap (checked below).
export const STEM_KS = [...STEM_PAGE.keys()].sort((x, y) => x - y);
// the pages that may be indexed (the last may be noindex)
const STEM_IDX = STEM_KS.filter((k) => !pageMeta.get(STEM_PAGE.get(k))?.noindex);
const mb = (f) =>
  `${(statSync(join(OUT, f)).size / 1048576).toFixed(statSync(join(OUT, f)).size > 10485760 ? 0 : 1)} MB`;
writeFileSync(
  join(OUT, "llms.txt"),
  `# ${SITE}\n` +
    "\n" +
    "> Curated, citable atlases of the homotopy groups of spheres, one per homotopy theory (classical, motivic,\n" +
    "> C2-equivariant, étale, η-periodic; unstable and stable), joined by the maps between them. Every value cites " +
    "its\n" +
    `> source with a locator and states its hypotheses; \`status\` is the state of mathematics, ` +
    `\`verification.level\` the\n` +
    "> state of this atlas (unverified, citation_checked, proved in Lean). Data, texts and pictures CC BY 4.0, code Apache 2.0.\n" +
    "\n" +
    "In the cells files, a value under `shown` is the group itself only where `whole_group` is true; elsewhere it is a\n" +
    "localization of the group (a 0 may hold only rationally), has an unknown part, or needs more hypotheses.\n" +
    "\n" +
    "Read the JSON files below instead of the HTML pages. The pages of atlases, tables and items with a data file " +
    "link it in\n" +
    `their head (\`<link rel="alternate" type="application/json">\`); the stem and sphere pages do not: their values ` +
    "are in the\n" +
    `cells file of their atlas. Cite a release and commit (${RELEASE || "unreleased"}, ${VERSION}).\n` +
    "\n" +
    "## Data\n" +
    "\n" +
    `- [All cells](${ORIGIN}/data/cells.json): every cell of every atlas with value, status, sources and ` +
    `verification, ${mb("data/cells.json")} ([schema](${ORIGIN}/data/cells.schema.json))\n` +
    B.atlases
      .map((a) => `- [${plainLabel(a.label)}](${ORIGIN}/data/${a.path}-cells.json): the cells of one atlas`)
      .join("\n") +
    "\n" +
    `- [The whole dataset](${ORIGIN}/atlas.json): entries, families, rules, maps, references, techniques, ` +
    `${mb("atlas.json")} ([schema](${ORIGIN}/atlas.schema.json))\n` +
    `- [Open problems](${ORIGIN}/data/open.json): the problems of the field, each with its status (open, partly, ` +
    "proved, refuted) and its dated history with sources, and every cell the atlases do not determine\n" +
    `- [Ext tables](${ORIGIN}/ext/): the E_2 page of the Adams spectral sequence at 2, classical and ` +
    `over C, with names to stem ${LAST_STEM}; every class up to stem + filtration ${LARGE.tmax}: ${ORIGIN}/data/ext/${LARGE.table}; the Adams-Novikov ` +
    `E_2 term at the odd primes 3 to 23: ${ORIGIN}/ext/odd/; published differentials and hidden extensions over R: ${ORIGIN}/ext/motivic-r/\n` +
    `- [Data overview](${ORIGIN}/data/): what each file holds, and which fields are stable\n` +
    "\n" +
    "## Pages\n" +
    "\n" +
    B.atlases.map((a) => `- [${plainLabel(a.label)}](${ORIGIN}/${a.path}/): the grid`).join("\n") +
    "\n" +
    (SPHERE_NS.length
      ? `- [Homotopy groups of S^n, one page per sphere](${ORIGIN}${sphereUrl(SPHERE_NS[0])}): ${ORIGIN}` +
        `${atlasPath(GU.id)}s/<n>/ for n = ${SPHERE_NS[0]} to ${SPHERE_NS.at(-1)}, every group pi_{n+k}(S^n) with ` +
        "value, status and source\n"
      : "") +
    (STEM_PAGE.size
      ? `- [Stable stems, one page per stem](${ORIGIN}${STEM_PAGE.values().next().value}): ${ORIGIN}` +
        `${atlasPath(GS.id)}stem/<k>/ for k = ${STEM_IDX[0]} to ${STEM_IDX.at(-1)}, the stem pi_k^s with value, ` +
        `status and source, and the entries about it (all listed on ${ORIGIN}${atlasPath(GS.id)}#by-stem)\n`
      : "") +
    `- [Open problems](${ORIGIN}/open/): the problems of the field that are open or partly settled, what is left of each, ` +
    "with the dated steps and sources; conjectures\n" +
    `- [Groups not determined](${ORIGIN}/open/groups/): what is known about each group the literature does not determine, by theory\n` +
    `- [Solved problems](${ORIGIN}/open/solved/): the settled problems, proved or refuted, with the dated steps\n` +
    `- [About](${ORIGIN}/about/): what the atlas is, how to cite\n` +
    `- [Conventions](${ORIGIN}/conventions/): notation, the marks in the grids, what the statuses mean\n` +
    `- [Progress](${ORIGIN}/progress/): how many groups of each atlas are known, against a goal\n` +
    `- [Lean](${ORIGIN}/lean/): the Lean statements and which are proved\n` +
    `- [References](${ORIGIN}/refs/): one line per work, each with a page of its own, ${ORIGIN}/refs/<id>/: what we use from it, ` +
    "what of it was read, what cites it\n" +
    "\n" +
    "## Optional\n" +
    "\n" +
    `- [Corrections](${ORIGIN}/corrections/): errors and disagreements in the literature\n` +
    `- [Contribute](${ORIGIN}/contribute/)` +
    (REPO
      ? `\n- [Repository](${REPO}): the data (data/atlas.yaml, CC BY 4.0), the generator and the Lean statements ` +
        "(Apache 2.0)"
      : "") +
    "\n",
);
// Only pages that are their own canonical and may be indexed (a paged atlas's landing page points to its default
// sphere).
const inSitemap = [...pages.keys()].filter((p) => pageMeta.get(p).canonical === p && !pageMeta.get(p).noindex);
writeFileSync(
  join(OUT, "sitemap.xml"),
  '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' +
    inSitemap
      .map(
        (p) =>
          `<url><loc>${ORIGIN}${p}</loc>` +
          (pageMeta.get(p).lastmod ? `<lastmod>${pageMeta.get(p).lastmod}</lastmod>` : "") +
          "</url>",
      )
      .join("\n") +
    "\n</urlset>\n",
);
