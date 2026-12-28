// The explorer of an atlas page, as it is without JavaScript: heading, console, the grid of the default view, filters,
// legend, "About these values", the results used; and the templates and data the browser's explorer works from.
import { cellShows, concludedHere, layout, parseState, rowName, secondValue } from "../assets/grid-core.js";
import { supNum } from "../lib/groups.mjs";
import { esc, inline, tex } from "../lib/md.mjs";
import { frame, isSpectra } from "../lib/signs.mjs";
import { answerLine, atlasIntro, dataBox } from "./about-values.mjs";
import { groupBadges, STATUS_FILTERS, STATUS_LABEL } from "./badges.mjs";
import { atlases, B, bases, PROBLEMS_BY_ID, RELEASE, V, VDATE, VERSION } from "./bundle.mjs";
import { CIT } from "./citation.mjs";
import { ORIGIN, WRITE } from "./config.mjs";
import { ATLAS_BUTTON, ATLAS_TECHS, consoleBar, PAGE_VALUES, valuesText } from "./console.mjs";
import { contribUrl } from "./contribute.mjs";
import { erratumTemplate } from "./errata.mjs";
import { gridData } from "./grid-data.mjs";
import { atlasTitle, groupIndex } from "./group-index.mjs";
import { atlasPath, atlasWords, kindOf, pageUrl, pageWord, titleHtml } from "./links.mjs";
import { noteTemplate } from "./notes.mjs";
import { dataModule } from "./output.mjs";
import { problemTemplate } from "./problems.mjs";
import { allItems, itemTemplate } from "./templates.mjs";
import { plainLabel, plural } from "./text.mjs";

/** What the drawer's "Cite this cell" needs (app.js): the atlas's citation, this build, the page's canonical address, and
 *  the atlas and its bases in words (plain) and in TeX (BibTeX). */
const citeData = (a, pg) =>
  JSON.stringify({
    cite: CIT,
    origin: ORIGIN,
    path: pageUrl(a.id, pg.key),
    release: RELEASE,
    commit: VERSION,
    date: VDATE,
    atlas: atlasWords(a.id),
    atlasTex: atlases[a.id].label.replace(/, /g, " ").replace(/^\p{Lu}(?=\p{Ll})/u, (c) => c.toLowerCase()),
    bases: Object.fromEntries(a.bases.map((b) => [b, bases[b].label])),
  }).replace(/</g, "\\u003c");

/** The grid of the default view, for readers without JavaScript. */
function staticGrid(a, D, st, corner) {
  const all = layout(D.cells, st.axes, D.ranges);
  const end = corner ?? D.corners.at(-1); // a large grid: only its first part (grid-data.mjs)
  const { at } = all;
  const xs = end ? all.xs.filter((x) => x <= end[0]) : all.xs;
  const ys = end ? all.ys.filter((y) => y <= end[1]) : all.ys;
  const [xl, yl] = a.mode_labels[st.axes];
  const rows = ys.map(
    (y) =>
      `<tr><th scope="row">${rowName(y, D.rowNames)}</th>${xs.map((x) => staticCell(D, at.get(`${x},${y}`), st)).join("")}</tr>`,
  );
  return (
    `<caption>Columns: ${esc(xl)}${yl ? `; rows: ${esc(yl)}` : ""}. ${st.level === "sheaf" ? "Sheaves" : "Groups"} ` +
    `over ${esc(D.baseLabels[st.base])}. <a href="#databox-${a.id}">What the tables cover</a>; ` +
    `<a href="/conventions/">indexing conventions</a>.${end ? ` Without JavaScript this table ends at S${supNum(end[1])} and stem ${end[0]}; ${corner ? `the <a href="${atlasPath(a.id)}">atlas's page</a> has more, and ` : ""}the pages by sphere have the rest.` : ""}</caption>\n` +
    `<thead><tr><th scope="col"></th>${xs.map((x) => `<th scope="col">${x}</th>`).join("")}</tr></thead>` +
    `<tbody>${rows.join("\n")}</tbody>`
  );
}

function staticCell(D, c, st) {
  const v = c && cellShows(c, st, D.fill).v;
  if (!v) return '<td class="empty"></td>';
  const sv = secondValue(v);
  const mark = v.lz ? `<span class="loc" title="${esc(v.lz.w)}">${v.lz.m}</span>` : "";
  const second = sv ? `<span class="alt" title="${esc(sv.lz.w)}">${sv.lz.m} ${D.html[sv.ch ?? sv.h]}</span>` : "";
  // the value as plain text ("Z/84 + (Z/2)^2") in the link's name, for screen readers, as in the explorer's grid. Not a
  // second time in the cell (SEO audit 2026-12-07: a hidden copy beside the typeset value made extracted text read
  // "Z/24Z/24", 1,819 times on /); the typeset value carries its _ and ^ in hidden <u> (plainmath.mjs)
  const said = `${v.cpl ?? v.pl}${sv ? `; also ${sv.cpl ?? sv.pl}, ${sv.lz.w}` : ""}`;
  return (
    `<td><a class="cell${sv ? " two" : ""}${v.lz ? " partial" : ""}" href="${allItems[v.i]?.url || "#"}" ` +
    `data-status="${v.st}" data-origin="${v.o}" aria-label="${esc(`${c.coords}: ${said}; ${concludedHere(v) ? "concluded here" : STATUS_LABEL[v.st]}`)}">` +
    `${D.html[v.ch ?? v.h]}${second}${mark}</a></td>`
  );
}

/** Folded under the grid (SEO audit 2026-12-07: on a desktop the grid started 700 px down, behind the filters). */
function filters(a, st) {
  const fieldset = (legend, inner) => `<fieldset><legend>${legend}</legend>${inner}</fieldset>`;
  const hidden = (name, value) => `<input type="hidden" name="${name}" value="${value}">`;
  const modes = Object.keys(a.modes);
  const axes = modes.map(
    (m) => `<label><input type="radio" name="axes" value="${m}"> ${esc(a.mode_labels[m][0])}</label>`,
  );
  const statuses = STATUS_FILTERS.map(
    ([k, mark, label]) => `<label><input type="checkbox" name="status" value="${k}"> ${mark} ${label}</label>`,
  );
  const techniquesOf = (category) =>
    V.techniques
      .filter((t) => t.category === category && ATLAS_TECHS.get(a.id).has(t.id))
      .map((t) => `<label><input type="checkbox" name="tech" value="${t.id}"> ${esc(t.label)}</label>`);
  const categories = V.technique_categories
    .map(({ id, label }) => [label, techniquesOf(id)])
    .filter(([, boxes]) => boxes.length)
    .map(([label, boxes]) => `<details><summary>${esc(label)} (${boxes.length})</summary>${boxes.join("")}</details>`);
  return [
    '<details id="filters" class="filters"><summary>Filters: status, proved in Lean, verification, ' +
      'techniques</summary><form id="controls" hidden aria-label="Filters">',
    hidden("base", st.base) + hidden("level", st.level),
    hidden("coef", st.coef) + hidden("p", st.p),
    modes.length > 1 ? fieldset("Axes", axes.join("")) : "",
    modes.length > 1 ? "" : hidden("axes", modes[0]),
    fieldset(
      "Status",
      statuses.join("") +
        '<label>Verification <select name="verif"><option value="all">all</option>' +
        '<option value="checked">only checked</option></select></label>',
    ),
    fieldset(
      "Techniques",
      '<label>Highlight the cells that use the techniques ticked below <select name="hl">' +
        '<option value="primary">as their main technique</option>' +
        '<option value="contrib">as main or supporting technique</option>' +
        '<option value="dim">as main or supporting technique, and dim the rest</option></select></label>' +
        `${categories.join("")}<p><button type="button" data-clear-tech>Clear techniques</button></p>`,
    ),
    "</form></details>",
  ].join("\n");
}

/** The sphere selector sits next to the S^{p,q} heading (UX review 2026-12-04: it was a collapsed table at the bottom of
 *  the sidebar, clipped, its links bare counts). Every link names its sphere; the count of cells with a value is
 *  secondary. A <details> popover: works without JavaScript, scrolls inside itself on a phone. */
function spherePicker(a, pg) {
  if (!a.paged) return "";
  const [kx, ky] = a.target_keys;
  const indices = (k) => [...new Set(a.pages.map((p) => p.target[k]))].sort((x, y) => x - y);
  // The sphere as its page names it (S^{3,2}; S^{1+σ} in the C₂ atlas), as HTML: KaTeX for 91 links would weigh 100 kB.
  const exponent = (p) => /^S\^\{(.*)\}$/.exec(p.sphere_tex)?.[1].replace(/\\sigma/g, "σ");
  const cell = (x, y) => {
    const p = a.pages.find(({ target }) => target[kx] === x && target[ky] === y);
    if (!p) return "<td></td>";
    const counts = PAGE_VALUES.get(`${a.id}#${p.key}`);
    const exp = exponent(p);
    const [html, aria] =
      exp === undefined
        ? [esc(plainLabel(p.sphere_tex)), plainLabel(p.sphere_tex)]
        : [`S<sup>${esc(exp)}</sup>`, `S^(${exp})`];
    const url = pageUrl(a.id, p.key);
    return (
      `<td><a data-keep-state data-path="${url}" href="${url}"${p.key === pg.key ? ' aria-current="page"' : ""} ` +
      `aria-label="${esc(aria)}, ${valuesText(counts)}">${html}<small>${counts.whole}</small></a></td>`
    );
  };
  const word = pageWord(a.id);
  // the groups have one index: one row (SPEC §13.54); the spheres have two
  const [caption, head, rows] = ky
    ? [
        `Rows ${ky}, columns ${kx}. Small number: cells with a value.`,
        `<tr><th scope="col">${ky} \\ ${kx}</th>${indices(kx)
          .map((x) => `<th scope="col">${x}</th>`)
          .join("")}</tr>`,
        indices(ky).map(
          (y) =>
            `<tr><th scope="row">${y}</th>${indices(kx)
              .map((x) => cell(x, y))
              .join("")}</tr>`,
        ),
      ]
    : ["Small number: cells with a value.", "", [`<tr>${a.pages.map((p) => cell(p.target[kx])).join("")}</tr>`]];
  const label = ky ? `S<sup>${a.target_keys.join(",")}</sup>` : isSpectra(a.id) ? "E" : "G";
  return (
    `<details class="sphere-pick"><summary><span class="sp-label">${label}</span> ` +
    `<span class="legend">choose a ${word} (${a.pages.length})</span></summary>\n` +
    `<div class="pick-panel"><table><caption class="legend">${caption}</caption>\n` +
    `${head && `<thead>${head}</thead>`}<tbody>${rows.join("")}</tbody></table></div></details>`
  );
}

const LEGEND =
  '<details class="grid-legend"><summary>What the marks in the cells mean</summary><p class="legend">' +
  '<span class="lg">✓ proved in the literature</span> <span class="lg">∴ concluded here from results in the literature; no source we read states it</span> <span class="lg">' +
  `<span class="lean-mark">Lean</span> proved in Lean too (the cell's own statement), on a tinted cell</span> ` +
  '<span class="lg">✓* announced: stated without a published proof</span> <span class="lg">◐ conditional</span> ' +
  '<span class="lg">◇ conjecture</span> <span class="lg">? open / unknown</span> <span class="lg">dotted ' +
  'underline: unverified</span> <span class="lg">“sh”: sheaf shown in the sections view</span> <span ' +
  'class="lg">↔: value carried over from another atlas, or from another base by a base rule</span> <span ' +
  'class="lg">∧₂: 2-complete value, ∧₂,η: completed at 2 and η (not the 2-complete group), ℚ: rationalized ' +
  "value, [1/p]: characteristic inverted; muted with the mark before it when the cell has no integral value (not " +
  'the group), as a small second line under the integral value when it has both</span> <span class="lg">†: holds ' +
  "only with more hypotheses on the base (char ≠ 2, k nonreal, …); the drawer names them</span> <span " +
  'class="lg">Coeff. ℚ, ℤ₍ₚ₎, ∧ₚ, [1/char]: a value proved for that localization, else one the atlas computes ' +
  "from an explicit integral value (mark in colour), else the integral value, muted (mark ℤ); ⚠: a proved value " +
  'differs from the computed one</span> <span class="lg">·: empty here, linked to another atlas</span> <span ' +
  'class="lg">hatched: nothing catalogued (click for details)</span> <span class="lg">' +
  '<span class="lg-sel">framed</span>: selected; the atlas buttons above open the corresponding cell</span></p>\n' +
  '<p class="legend">All of it, with the status words and the indexing: <a ' +
  'href="/conventions/#legend-of-the-grid">conventions</a>.</p></details>';

const DRAWER =
  '<aside id="drawer" hidden aria-label="Cell details"><div class="drawer-head"><h2 class="drawer-title">Cell details</h2>' +
  '<button type="button" data-copy-link hidden>Copy link</button><button type="button" data-close>Close</button></div>' +
  "<div data-body></div></aside>";

/** The note above the grid of an atlas without results. */
function emptyNote(a) {
  if (B.counts.per_atlas[a.id]) return "";
  return (
    '<p class="empty-atlas" role="note"><strong>Nothing is catalogued in this atlas yet.</strong> The grid shows ' +
    "where the maps from the other atlases land (·): open a cell to see what they say about it." +
    (WRITE ? ` Know a value? <a href="${esc(contribUrl({ atlas: a.id }))}">Add information</a>.` : "") +
    "</p>"
  );
}

function usedItems(ids) {
  if (!ids.length) return "<p>Nothing catalogued here yet. Cells still show what the maps from other atlases say.</p>";
  const lines = ids.map((id) => {
    const [kind, it] = kindOf(id);
    return (
      `<li><a href="${allItems[id].url}">${titleHtml(it)}</a> <span class="badge">${kind.replace("_", " ")}</span> ` +
      `${groupBadges(it)}</li>`
    );
  });
  return `<ul>${lines.join("")}</ul>`;
}

/** The heading and the answer first, then the console and the grid; the filters folded under the grid (SEO audit
 *  2026-12-07, "answer before controls"). The page's title is its heading (second pass: "Classical, stable" under "Table
 *  of classical stable homotopy groups of spheres"). A paged atlas's landing page is the atlas's, not its default
 *  sphere's (second round: /motivic-unstable/ was headed "S^{3,2} in Motivic, unstable"): the atlas's heading, what the
 *  atlas holds, then the sphere shown with the picker; its sphere pages name the sphere. */
function pageHead(a, pg, { isIndex, home, answer }) {
  const tag = home ? "h2" : "h1";
  const title = isIndex
    ? esc(atlasTitle(a.id))
    : `Homotopy groups of ${tex(pg.sphere_tex, false, "h1")}, ${esc(atlasWords(a.id))}`;
  const heading = `<${tag} class="atlas-heading">${title}</${tag}>`;
  const description = inline(a.description || "", a.id);
  const picker = spherePicker(a, pg);
  if (!a.paged || !isIndex)
    return `<div class="heading-row">${heading}${picker}</div>\n<p class="lede">${description} ${answer}</p>`;
  return (
    `${heading}\n<p class="lede">${description} ${esc(atlasIntro(a))}</p>\n` +
    `<div class="heading-row"><h2 class="sphere-heading">${tex(pg.sphere_tex, false, "h2")} ` +
    `<span class="legend">one of its ${a.pages.length} ${pageWord(a.id, a.pages.length)}</span></h2>${picker}</div>\n` +
    `<p class="lede">${answer}</p>`
  );
}

/** [last stem, last n] of the table in the HTML of the home page: what a first screen shows. app.js draws the rest; in the page
 *  the larger table was four fifths of its size, and it is on the atlas's own page (2026-12-27). */
const HOME_CORNER = [15, 10];

/** The body of an atlas page. `afterGrid`: what the home page shows right under the grid. */
export function explorerBody(a, pg, isIndex, home = false, afterGrid = "") {
  const grid = gridData(a, pg);
  const { D, items, notes, errata } = grid;
  const st = parseState("", D); // the default view
  const answer =
    `<span class="answer">${esc(answerLine(a, pg, D.cells, st))}</span> Click a cell for its value, status and ` +
    "source, and for what the other atlases say.";
  const name = ATLAS_BUTTON[a.id] || [plainLabel(a.label)];
  const files = gridModules(a.paged ? `${a.path}-${pg.key}` : a.path, grid);
  const cards = cardsModule(a, pg, home, items, notes, errata);
  return [
    frame(
      a.id,
      name.filter(Boolean).map(esc).join(" · "),
      `${pageHead(a, pg, { isIndex, home, answer })}\n${consoleBar(a)}`,
    ),
    '<div class="explorer">',
    `${emptyNote(a)}<p class="nojs legend">Without JavaScript the grid shows the default view; each cell links to its ` +
      "source.</p>",
    `<div class="gridwrap"><table id="grid" class="grid" data-src="${files.src}" ${files.next ? `data-next="${files.next}" ` : ""}data-cards="${cards}">` +
      `${staticGrid(a, D, st, home ? HOME_CORNER : undefined)}</table></div>`,
    `${afterGrid}<p id="counter" aria-live="polite"></p>`,
    filters(a, st),
    LEGEND,
    dataBox(a, pg, D.cells, items, st),
    groupIndex(a) + (home ? "" : `<h2>Results used here</h2>${usedItems(items)}`), // the home page leaves them to the atlas's page
    "</div>",
    DRAWER,
    `<script type="application/json" id="cite-data">${citeData(a, pg)}</script>`,
  ].join("\n");
}

/** The files of a grid (SPEC §13.23): the first step with what the explorer needs for any cell, the later steps, the details in
 *  pieces, and the items, one file for all atlases. `next`: the step that a wide screen draws at once with the first. */
function gridModules(stem, { D, steps, details }) {
  const [first, ...later] = steps;
  const names = {
    steps: later.map((step) => dataModule(`${stem}-more`, step)),
    details: details.map((file) => dataModule(`${stem}-cells`, file)),
    items: dataModule("items", allItems),
  };
  return {
    src: dataModule(stem, { ...D, ...first, files: names }),
    next: names.steps.length > 1 ? names.steps[0] : null,
  };
}

/** What the drawer copies: the statements, notes and corrections of the page's cells as templates. They are a module of
 *  their own, loaded when the first cell is opened (explorer.js): in the page they were 40% of its size (2026-12-27). */
const cardsModule = (a, pg, home, items, notes, errata) =>
  dataModule(
    `${a.paged ? `${a.path}-${pg.key}` : a.path}-cards`,
    [
      items.map(itemTemplate).join("\n"),
      notes
        .map((id) =>
          PROBLEMS_BY_ID[id] ? problemTemplate(id) : noteTemplate(id, home || a.kind === "classical_unstable"),
        )
        .join("\n"),
      errata.map(erratumTemplate).join("\n"),
    ].join("\n"),
  );
