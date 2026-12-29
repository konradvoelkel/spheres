// The text pages from web/content/, with the numbers filled in.
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { gzipSync } from "node:zlib";
import { blocks, esc, inline } from "../../lib/md.mjs";
import { DATA_DIR, env, ORIGIN, REPO, ROOT, WRITE } from "../config.mjs";
import { ATLAS_ORDER, atlases, B, bases, LIT_NUMBERS, LN, RELEASE, V, VDATE, VERSION } from "../bundle.mjs";
import { fmtN, sizeText } from "../text.mjs";
import { dataCatalog, pageGraph } from "../jsonld.mjs";
import { atlasPath, atlasTag } from "../links.mjs";
import { byModel, leanProved } from "../badges.mjs";
import { defaultBase } from "../console.mjs";
import { OG_LOGO, page } from "../frame.mjs";
import { CIT, citeArgs, citeBlock } from "../citation.mjs";
import { LS } from "../lean-report.mjs";
import { leanGraph } from "../progress.mjs";

const textVars = {
  contact: env.SITE_CONTACT,
  author: env.SITE_AUTHOR,
  repo: REPO,
  address: {
    html: env.SITE_ADDRESS.split("|")
      .map((l) => "<br>" + esc(l))
      .join(""),
  },
  // The tooltip is an easter egg (Konrad, 2026-12-07): Camus, on the figure pushing its sphere up the books.
  logo: {
    html:
      `<img class="about-logo" src="/assets/logo.svg" alt="${esc(OG_LOGO)}" title="Il faut imaginer Sisyphe ` +
      'heureux" width="300" height="236">',
  },
  entries: B.counts.entries,
  families: B.counts.families,
  rules: B.counts.rules,
  tables: B.counts.tables,
  table_cells: B.counts.table_cells,
  map_rules: B.counts.map_rules,
  atlases: B.atlases.length,
  maps: V.maps.length,
  commit: VERSION,
  date: VDATE,
  release: RELEASE || "unreleased",
  cells: B.counts.cells,
  open_cells: B.open_cells.length,
  refs: B.references.length,
  // the literature campaign (scripts/literature_numbers.py)
  lit_considered: fmtN(LIT_NUMBERS.considered),
  lit_read: fmtN(LIT_NUMBERS.read),
  lit_set_aside: fmtN(LIT_NUMBERS.set_aside),
  lit_date: LIT_NUMBERS.as_of,
  errata: B.counts.errata,
  efforts: B.counts.efforts,
  checked: B.counts.by_verification.citation_checked || 0,
  unverified: B.counts.by_verification.unverified || 0,
  lean_statements: LS.statements,
  lean_proofs: LS.audit?.proved ?? LN.statements.filter((s) => s.audit === "proved").length,
  // who set the levels (UX review 2026-12-06): the about page says how many checks were Claude's
  // over the same collections as counts.by_verification (map rules and exact sequences included)
  checked_by_claude: [...B.entries, ...B.families, ...B.rules, ...B.tables, ...B.map_rules, ...B.sequences].filter(
    (it) => it.verification?.level === "citation_checked" && byModel(it.verification),
  ).length,
  // the top rung: items whose Lean statements are all proved (leanProved)
  lean_proved: [...B.entries, ...B.families, ...B.rules, ...B.tables, ...B.map_rules].filter((it) => leanProved(it.id))
    .length,
};
textVars.lean_graph = { html: leanGraph() };
textVars.who_checked =
  textVars.checked_by_claude === textVars.checked
    ? `all ${textVars.checked} citation checks were made by Claude reading the cited page`
    : `${textVars.checked_by_claude} of the ${textVars.checked} citation checks were made by Claude reading the cited page and ` +
      `${textVars.checked - textVars.checked_by_claude} by a person`;
textVars.cite_atlas = { html: citeBlock("cite-atlas", citeArgs("spheres", CIT.title, "/"), "the atlas") };
// /conventions/, "Bases" (UX review 2026-12-07): every base from the data, the atlases that show it (opened over it), the
// bases it lies below (`specializes`: their entries reach it, as far as their hypotheses allow) and its description.
textVars.bases_table = {
  html:
    '<div class="tablewrap"><table class="bases"><thead><tr><th scope="col">Base</th><th scope="col">Atlases</th>' +
    '<th scope="col">Takes the entries of</th><th scope="col">What the atlas assumes</th></tr></thead><tbody>' +
    V.bases
      .filter((b) => ATLAS_ORDER.some((aid) => atlases[aid].bases.includes(b.id)))
      .map((b) => {
        const shown = ATLAS_ORDER.filter((aid) => atlases[aid].bases.includes(b.id)).map(
          (aid) =>
            `<a href="${atlasPath(aid)}` +
            (defaultBase(atlases[aid]) === b.id ? "" : `?base=${encodeURIComponent(b.id)}`) +
            `">${atlasTag(aid)}</a>`,
        );
        const above = (b.specializes || []).filter((x) => bases[x]).map((x) => inline(bases[x].label, x));
        return (
          `<tr id="base-${esc(b.id)}"><td>${inline(b.label, b.id)}</td><td>${shown.join("<br>")}</td><td>` +
          `${above.join("<br>") || "—"}</td>` +
          `<td>${b.description ? inline(b.description, b.id) : "—"}</td></tr>`
        );
      })
      .join("") +
    "</tbody></table></div>",
};
// /conventions/, "The signs of the atlases" (web/lib/signs.mjs).
textVars.signs_table = {
  html:
    '<div class="tablewrap"><table><thead><tr><th scope="col">Atlas</th>' +
    '<th scope="col">What its sign says</th></tr></thead><tbody>' +
    [
      [
        "motivic_stable",
        "three bars: its maps lead on to the C₂-equivariant and the classical atlas; unbroken: stable",
      ],
      ["motivic_unstable", "the same three bars, in pieces: unstable"],
      ["eta_periodic", "three bars with one gap: stable, with η inverted"],
      ["c2_stable", "two bars: its maps lead on to the classical atlas; unbroken: stable"],
      ["c2_unstable", "two bars in pieces: unstable"],
      ["classical_stable", "one bar, unbroken: stable"],
      ["classical_so", "rings: the Lie groups, SU(n), SO(n), Sp(n), G₂ to E₈"],
      ["motivic_sl", "three rows of rings: the split groups over a field, SLₙ, Spinₙ, Spₙ, G₂ to E₈"],
      ["c2_su", "two rows of rings: the compact groups with the involution of the split form"],
      [
        "classical_spectra",
        "one bar, unbroken, as for the stable spheres: the spectra ko, ku, tmf and the K(1)-local sphere",
      ],
      [
        "motivic_spectra",
        "three bars, unbroken, as for the stable motivic spheres: the spectra kq and kgl over a field",
      ],
      ["classical_unstable", "one bar in pieces: unstable"],
      ["etale", "dots instead of bars: the ℓ-completed spheres (the maps to it add no bar to the other signs)"],
    ]
      .filter(([aid]) => atlases[aid])
      .map(([aid, what]) => `<tr><td><a href="${atlasPath(aid)}">${atlasTag(aid)}</a></td><td>${esc(what)}</td></tr>`)
      .join("") +
    "</tbody></table></div>",
};
// /data/ (SPEC §13.26, Konrad 2026-12-07): the cells files written by scripts/export_cells.py beside the
// bundle, one with every atlas and one per atlas, listed with their counts and sizes; copied into dist/data/ below.
const CELL_FILES = ["cells.json", ...ATLAS_ORDER.map((id) => `${atlases[id].path}-cells.json`)];
for (const f of CELL_FILES)
  if (!existsSync(join(DATA_DIR, f))) throw new Error(`build/data/${f} is missing: run scripts/build_browser_data.py`);
const fileRow = (href, what, cells, values, buf) =>
  `<tr><td><a href="${href}"><code>${esc(href.replace("/data/", ""))}</code></a></td><td>${what}</td><td>${cells}` +
  `</td><td>${values}</td>` +
  `<td>${sizeText(buf.length)}, ${sizeText(gzipSync(buf).length)} gzipped</td></tr>`;
textVars.data_files = {
  html:
    '<div class="tablewrap"><table class="data-files"><thead><tr><th scope="col">File in <code>/data/</code>' +
    '</th><th scope="col">Atlas</th><th scope="col">Cells</th><th scope="col">Values</th>' +
    '<th scope="col">Size</th></tr></thead><tbody>' +
    CELL_FILES.map((f) => {
      const buf = readFileSync(join(DATA_DIR, f));
      const d = JSON.parse(buf.toString("utf8"));
      const what = f === "cells.json" ? "all" : inline(d.atlases[0].label, f);
      return fileRow(`/data/${f}`, what, d.counts.cells, d.counts.values, buf);
    }).join("") +
    "</tbody></table></div>",
};
textVars.data_example = {
  html: `<pre><code>${esc(`import json, urllib.request

url = "${ORIGIN}/data/classical-unstable-cells.json"
cells = json.load(urllib.request.urlopen(url))["cells"]
# pi_{n+k}(S^n) for k = 3, as the site shows it on the integral base; without the test of
# whole_group some values are only a part of the group (its 3-primary part, its rank)
for c in cells:
    if c["coords"]["k"] == 3:
        v = c["shown"]["sections"].get("integral")
        if v and v["whole_group"] and v["status"] == "proved":
            print(c["group"], v["plain"], c["url"])`)}</code></pre>`,
};
// The text pages describe the write path only where it runs: {{#write}}…{{/write}} is kept with SPHERES_WRITE on and
// dropped with it off, {{^write}}…{{/write}} the other way round. Markers may sit inside a paragraph or on lines of
// their own; they do not nest.
// {{#repo}}…{{/repo}} likewise, kept only with PUBLIC_REPO set.
const FLAGS = { write: WRITE, repo: !!REPO };
const writeOnly = (src) =>
  src.replace(/\{\{([#^])(write|repo)\}\}([\s\S]*?)\{\{\/\2\}\}/g, (_m, k, flag, text) =>
    (k === "#") === FLAGS[flag] ? text : "",
  );
// /data/ is the catalogue of the datasets: the whole atlas and one per theory.
const withCatalog = (graph) => ({ "@graph": [...graph["@graph"], dataCatalog()] });
for (const [slug, title, desc] of [
  [
    "data",
    "Data",
    "The Atlas of Spheres as data, CC BY 4.0: every cell with its values, sources and status as JSON, one file per " +
      "atlas and one with all.",
  ],
  [
    "conventions",
    "Conventions",
    "Indexing and notation of every atlas: motivic, classical, C₂-equivariant and étale spheres, the maps between " +
      "them, values, status and verification.",
  ],
  [
    "news",
    "What's new",
    "What changed in each release of the Atlas of Spheres; the first, the initial release, is still to come.",
  ],
  [
    "about",
    "About",
    "What the Atlas of Spheres is, why the atlases are shown together, how to read it, how its content is made and " +
      "checked, how to contribute, licences and versions.",
  ],
  [
    "impressum",
    "Impressum",
    "Legal notice of the Atlas of Spheres: who is responsible for the site and its content, and how to reach them.",
  ],
  [
    "privacy",
    "Privacy",
    WRITE
      ? "What the Atlas of Spheres keeps about its readers: no cookies, no tracking, no access logs; what " +
        "suggestions store, and for how long."
      : "What the Atlas of Spheres keeps about its readers: no cookies, no tracking, no access logs.",
  ],
]) {
  // About has the atlas's citation with copy buttons and the reader's access date (app.js)
  page(`/${slug}/`, {
    title,
    ...(slug === "data" ? { searchTitle: "Homotopy groups of spheres as data: JSON and CSV" } : {}),
    description: desc,
    body: blocks(writeOnly(readFileSync(join(ROOT, "web/content", `${slug}.md`), "utf8")), slug, textVars),
    ...(["about", "conventions", "data", "news"].includes(slug) ? { sided: true, text: true } : { narrow: true }),
    script: slug === "about",
    ...(slug === "data"
      ? { ld: withCatalog(pageGraph({ path: "/data/", title, description: desc, trail: [["Data", null]] })) }
      : {}),
  });
}
// Konrad's statement, in the first person and signed; linked from About, New results and the Impressum, in no menu
// (Konrad, 2026-12-29). Its words are changed only by them.
page("/about/ai/", {
  title: "On AI and the atlas",
  description:
    "A personal statement by Konrad Völkel, who maintains the Atlas of Spheres: why it exists, what Claude does in it, " +
    "and what to think of AI in mathematics.",
  body: blocks(readFileSync(join(ROOT, "web/content/about-ai.md"), "utf8"), "about-ai", textVars),
  narrow: true,
});
