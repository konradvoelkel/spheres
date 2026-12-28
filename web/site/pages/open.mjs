// /open/: open problems and conjectures; /open/groups/: what is known about the groups that are not determined; /open/<atlas>/: open
// cells; /open/solved/: settled problems.
import { esc, inline, tex } from "../../lib/md.mjs";
import { ATLAS_ORDER, atlases, B, BOUND_ONLY, cellId, PROBLEMS, SUPERSEDED_BY } from "../bundle.mjs";
import { fmtN, plainLabel, plural } from "../text.mjs";
import {
  atlasPath,
  atlasTag,
  atlasWords,
  baseLabel,
  cellUrl,
  GROUPS_PATH,
  itemUrl,
  kindOf,
  openAnchor,
  isSettled,
  OPEN_SPLIT,
  openPath,
  problemUrl,
  SOLVED_PATH,
  titleHtml,
} from "../links.mjs";
import { groupBadges, settledWords, STATUS_LABEL, statusBadge, verifBadge } from "../badges.mjs";
import { defaultBase, guessFor } from "../console.mjs";
import { aboutLinks, historyList, problemBadge } from "../problems.mjs";
import { linksHtml } from "../cell-links.mjs";
import { atlasHead } from "../group-index.mjs";
import { breadcrumbs } from "../jsonld.mjs";
import { atlasButton, page, subnav } from "../frame.mjs";

// not a superseded entry: the newer one says what is known now (pi_82_iwx, "2-primary part not determined", is not open)
const openItems = [...B.entries, ...B.families, ...B.tables].filter(
  (it) =>
    ["conjecture", "open_unknown", "conditional"].includes(it.status) &&
    !BOUND_ONLY.has(it.id) &&
    !SUPERSEDED_BY[it.id],
);
// Conjectures and conditional results apart from the groups that are not determined (2026-12-22: under one heading
// with the badge "open / unknown", an entry titled "The 126-stem contains a Kervaire invariant class" read, to a
// language model, as if the Kervaire problem in dimension 126 were open; the class is proved, the group is open).
const conjItems = openItems.filter((it) => it.status !== "open_unknown");
const undeterminedItems = openItems.filter((it) => it.status === "open_unknown");
const openByAtlas = {};
// One row per cell, value and status, with the bases it holds over (UX review 2026-12-04: one row per base repeated
// the cell up to seven times); the links are the same over every base.
for (const c of B.open_cells) {
  const rows = (openByAtlas[c.atlas] ??= []);
  const k = JSON.stringify([c.page, c.target, c.source, c.latex, c.status]);
  const row = rows.find((r) => r.k === k);
  if (row) row.bases.push(c.base);
  else rows.push({ ...c, k, bases: [c.base] });
}
// A title that already ends in its status ("…, conjecture") gets no second badge saying the same.
// An undetermined group with bounds says in words which part is open and which is known (the drawer's "Known").
const statusAfter = (it) =>
  settledWords(it)
    ? ` ${groupBadges(it)}`
    : plainLabel(it.title).toLowerCase().endsWith(STATUS_LABEL[it.status])
      ? ""
      : ` ${statusBadge(it.status)}`;
const itemLi = (it) => {
  const [kind] = kindOf(it.id);
  return (
    `<li><a href="${itemUrl(it.id)}">${titleHtml(it)}</a>${statusAfter(it)} <span class="legend">${esc(kind)}` +
    ` in ${atlasTag(it.atlas)}</span><br>${inline(it.statement, it.id)}</li>`
  );
};
// How many problems have one of the given statuses.
const problemCount = (s) => PROBLEMS.filter((p) => s.includes(p.status)).length;
// Beside each open cell, the wild guess the explorer's drawer shows for it (Konrad, 2026-12-06; SPEC §13.22):
// guessFor, the same rule and the same reason, per base; bases with the same guess share a line. A conjectured cell has a
// value of its own, so it gets no guess, as in the explorer.
function openGuess(c) {
  if (c.status !== "open_unknown") return "";
  const gs = new Map();
  for (const b of c.bases) {
    const gu = guessFor(c, b, c.atlas);
    if (!gu) continue;
    const [latex, why] = gu;
    const k = JSON.stringify([latex, why]);
    if (!gs.has(k)) gs.set(k, { latex, why, bases: [] });
    gs.get(k).bases.push(b);
  }
  if (!gs.size) return '<span class="legend">none: what is known here cannot be compared with a guess</span>';
  return [...gs.values()]
    .map(
      (g) =>
        `<p class="open-guess"><span class="guess-val">${tex(g.latex, false, "open guess")}` +
        '<span class="glyph" aria-hidden="true">⚂</span></span> <span class="legend">' +
        `${esc(g.why)}` +
        (gs.size > 1 || [...gs.values()][0].bases.length < c.bases.length
          ? ` (over ${g.bases.map(baseLabel).join(", ")})`
          : "") +
        "</span></p>",
    )
    .join("");
}
// The cells of an atlas of which it has only a part over its default base, a completed or localized value, and no open one:
// they are not determined either, and the lists of open cells do not have them. The pages say how many, and name a few.
function partsOnly(aid) {
  const a = atlases[aid];
  const base = defaultBase(a);
  const listed = new Set((openByAtlas[aid] || []).map((c) => cellId(c.target, c.source, a)));
  return a.pages.flatMap((pg) =>
    pg.cells
      .filter((c) => {
        const shown = c.view.sections?.[base] || c.view.sheaf?.[base];
        return shown && c.cands[shown.c].localization && !listed.has(cellId(c.target, c.source, a));
      })
      .map((c) => ({ ...c, page: pg.key })),
  );
}
function partsText(aid) {
  const cs = partsOnly(aid);
  if (!cs.length) return "";
  const named =
    cs.length <= 12
      ? `: ${cs.map((c) => `<a href="${cellUrl(aid, c.page, c.target, c.source)}">${tex(c.group_tex, false, "open")}</a>`).join(", ")}`
      : "";
  const [it, verb] = cs.length === 1 ? ["it", "is"] : ["them", "are"];
  return (
    `<p>Not in the list ${verb} ${fmtN(cs.length)} more ${cs.length === 1 ? "cell" : "cells"} that the atlas has only in part, completed at a prime or ` +
    `localized; the grid marks ${it}${named}.</p>\n`
  );
}
const openAtlases = ATLAS_ORDER.filter((aid) => openByAtlas[aid]);
const groupsOf = (aid) => undeterminedItems.filter((it) => it.atlas === aid);
const groupAtlases = ATLAS_ORDER.filter((aid) => groupsOf(aid).length);
const groupsAnchor = (aid) => `groups-${atlases[aid].path}`;
// The first row of each cell carries its anchor (a cell open over one base and conjectured over another has two rows).
const openRowSeen = new Set();
const openRowId = (aid, c) => {
  const id = openAnchor(aid, cellId(c.target, c.source, atlases[aid]));
  if (openRowSeen.has(id)) return "";
  openRowSeen.add(id);
  return ` id="${esc(id)}"`;
};
// The problems that are open or partly settled, the open ones first; the settled ones have a page of their own (Konrad, 2026-12-23).
const UNSETTLED = [...PROBLEMS.filter((p) => p.status === "open"), ...PROBLEMS.filter((p) => p.status === "partly")];
const lastYear = (p) => String(p.history.at(-1).date).slice(0, 4);
const SETTLED = PROBLEMS.filter(isSettled).sort((p, q) => lastYear(p) - lastYear(q));
const theories = (p) =>
  [...new Set(p.about.map((c) => c.atlas))].map((a) => `<a href="${atlasPath(a)}">${atlasTag(a)}</a>`).join(", ");
const problemTable =
  '<div class="tablewrap"><table class="problem-table"><thead><tr><th scope="col">Problem</th><th scope="col">Theory</th>' +
  '<th scope="col">Asked by</th><th scope="col">Last step</th><th scope="col">What is left</th></tr></thead><tbody>' +
  UNSETTLED.map(
    (p) =>
      `<tr><th scope="row"><a href="#problem-${esc(p.id)}">${inline(p.title, p.id)}</a> ${problemBadge(p.status)}</th>` +
      `<td>${theories(p)}</td><td data-l="Asked by">${p.asked ? esc(p.asked) : `steps since ${esc(String(p.history[0].date).slice(0, 4))}`}</td>` +
      `<td data-l="Last step">${lastYear(p)}</td><td data-l="What is left">${inline(p.remaining || "", p.id)}</td></tr>`,
  ).join("") +
  "</tbody></table></div>";
const problemSection = (p) =>
  `<section class="problem"><h3 id="problem-${esc(p.id)}">${inline(p.title, p.id)} ` +
  `${problemBadge(p.status)} ${verifBadge(p.verification)}</h3>` +
  `<p>${inline(p.statement, p.id)}</p>${historyList(p)}<p class="legend">About: ${aboutLinks(p)}</p></section>`;
const OPEN_SUB = subnav("Sections of this page", [
  [
    "Page",
    [
      ["#problems", "Problems", `${UNSETTLED.length} not settled`],
      ["#solved", "Solved", plural(SETTLED.length, "problem")],
      ["#histories", "Histories", "statements and steps"],
      ["#conjectures", "Conjectures", "and conditional results"],
      ["#undetermined", "Groups open", "by atlas"],
      ["#open-cells", "Open cells", "by atlas, with guesses"],
    ],
  ],
]);
const OPEN_ATLASES = subnav("Open cells on this page, by atlas", [
  [
    "Atlas",
    openAtlases.map((aid) => {
      const [fam, kind] = atlasButton(aid);
      return [`#open-${aid}`, fam, kind, aid];
    }),
  ],
]);
page("/open/", {
  title: "Open problems",
  searchTitle: "Open problems on homotopy groups of spheres",
  description:
    "What is still unsolved about homotopy groups of spheres, and what is left of each problem; conjectures and open cells across the atlases.",
  sub: OPEN_SUB,
  sided: true,
  above: OPEN_ATLASES,
  body:
    '<h1>Open problems</h1><p class="lede">Problems of the field and what is left of each, conjectures, conditional ' +
    'results. The groups the atlases do not determine have <a href="#undetermined">pages of their own</a>. A conjecture that is proved over some base (for example in characteristic 0) appears with that base ' +
    "in its own atlas.</p>\n" +
    `<h2 id="problems">Problems</h2><p>${problemCount(["open"])} open and ${problemCount(["partly"])} partly settled ` +
    "problems of the field that have no cell of their own. The statement and the dated steps of each are " +
    `<a href="#histories">below</a>.</p>${problemTable}\n` +
    // each settled problem keeps its old anchor here, on the line that links to its history
    `<h2 id="solved">Solved</h2><p>${plural(SETTLED.length, "problem")} of the field, proved or refuted, with their histories on ` +
    `<a href="${SOLVED_PATH}">a page of their own</a>:</p><ul>` +
    SETTLED.map(
      (p) =>
        `<li id="problem-${esc(p.id)}"><a href="${problemUrl(p.id)}">${inline(p.title, p.id)}</a> ` +
        `${problemBadge(p.status)} <span class="legend">${lastYear(p)}</span></li>`,
    ).join("") +
    '</ul>\n<h2 id="histories">The open problems and their history</h2>' +
    UNSETTLED.map(problemSection).join("") +
    "\n" +
    '<h2 id="conjectures">Conjectures and conditional results</h2><ul>' +
    conjItems.map(itemLi).join("") +
    "</ul>\n" +
    `<h2 id="undetermined">Groups not determined</h2><p><a href="${GROUPS_PATH}">What is known about them</a>, where the literature ` +
    "says something: a nonzero class, a subgroup, a quotient, an exact sequence " +
    '(<a href="/first-unknown-stable-stem/">the first unknown stable stem</a>).</p>\n<ul>' +
    groupAtlases
      .map(
        (aid) =>
          `<li><a href="${GROUPS_PATH}#${groupsAnchor(aid)}">${atlasTag(aid)}</a> <span class="legend">` +
          `${plural(groupsOf(aid).length, "statement")}</span></li>`,
      )
      .join("") +
    "</ul>\n" +
    '<h2 id="open-cells">Open cells by atlas</h2><p>The cells of which the atlases say that the group is open, one page per atlas, ' +
    "each cell with its wild guess and what the other atlases say about it. Each page also says how many cells are known only in part, " +
    "for example at one prime.</p>\n" +
    "<ul>" +
    openAtlases
      .map(
        (aid) =>
          `<li id="open-${aid}"><a href="${openPath(aid)}">${atlasTag(aid)}</a> <span class="legend">` +
          `${plural(openByAtlas[aid].length, "open cell")}</span></li>`,
      )
      .join("") +
    "</ul>",
});
page(GROUPS_PATH, {
  title: "Groups not determined, with what is known about them",
  description:
    "Homotopy groups of spheres that the literature does not determine, by theory, each with what is proved about it: classes, " +
    "subgroups, quotients, bounds.",
  sub: subnav("Sections of this page", [
    [
      "Atlas",
      groupAtlases.map((aid) => {
        const [fam, kind] = atlasButton(aid);
        return [`#${groupsAnchor(aid)}`, fam, kind, aid];
      }),
    ],
  ]),
  sided: true,
  ld: breadcrumbs([
    ["Open problems", "/open/"],
    ["Groups not determined", null],
  ]),
  body:
    '<h1>Groups not determined, with what is known about them</h1><p class="lede">The groups below are open: ' +
    'the literature does not determine them (<a href="/first-unknown-stable-stem/">the first unknown stable stem</a>). Where an item is marked <em>bound proved</em> or <em>order proved</em>, its ' +
    "statement (a nonzero class, a subgroup, a quotient, the order) is what the cited sources prove about the group; with " +
    "<em>concluded here</em> it is what we conclude from them. That part is settled, and only the group itself is open.</p>\n" +
    `<p class="legend"><a href="/open/">Open problems</a>, conjectures, and <a href="/open/#open-cells">every open cell by atlas</a></p>\n` +
    groupAtlases
      .map(
        (aid) =>
          `<h2 id="${groupsAnchor(aid)}">${esc(plainLabel(atlases[aid].label))}</h2><ul>${groupsOf(aid).map(itemLi).join("")}</ul>\n`,
      )
      .join(""),
});
page(SOLVED_PATH, {
  sided: true,
  sub: subnav("Sections of this page", [
    ["Problems", SETTLED.map((p) => [`#problem-${esc(p.id)}`, inline(p.title, p.id)])],
  ]),
  title: "Solved problems",
  description:
    "Settled problems on homotopy groups of spheres, proved or refuted, each with the dated steps that settled it and their sources.",
  ld: breadcrumbs([
    ["Open problems", "/open/"],
    ["Solved problems", null],
  ]),
  body:
    `<h1>Solved problems</h1><p class="lede">${plural(SETTLED.length, "problem")} of the field that are settled, proved or ` +
    "refuted, by the year of the last step, with the steps and their sources. The others are on " +
    '<a href="/open/">Open problems</a>.</p>\n' +
    SETTLED.map(problemSection).join("").replaceAll("<h3 ", "<h2 ").replaceAll("</h3>", "</h2>"),
});
// The pages of open cells: a row to the other atlases' pages and back to /open/.
const OPEN_ATLAS_SUB = subnav("Open cells by atlas", [
  ["Open", [["/open/", "Problems", "and conjectures"]]],
  [
    "Atlas",
    openAtlases.map((aid) => {
      const [fam, kind] = atlasButton(aid);
      return [openPath(aid), fam, kind, aid];
    }),
  ],
]);
const GUESS_INTRO =
  '<p>Beside each open cell, marked <span class="glyph-guess" aria-hidden="true">⚂</span>, is the wild guess the ' +
  "explorer shows when the cell is clicked: what another atlas says at the corresponding cell, as if the map in " +
  "between were an isomorphism, a conjecture from the literature first; where no other atlas says anything, ℤ/2, " +
  "the commonest answer. A guess never contradicts what is known of the group: where the other atlas's value does " +
  "not fit, it is corrected, and where the known facts cannot be compared with a guess, there is none. <strong>A " +
  "wild guess is not mathematics</strong>: it is not a value of the atlas, not a conjecture and not a claim of " +
  "anyone's; it only shows which neighbouring value a first guess would copy.</p>";
// The pages of an atlas: [path, its cells, the spheres it covers, the other page]; one page, except where OPEN_SPLIT cuts.
function openPages(aid) {
  const cs = openByAtlas[aid];
  const cut = OPEN_SPLIT[aid];
  if (!cut) return [[openPath(aid), cs, "", ""]];
  const [low, rest] = [openPath(aid), openPath(aid, { n: cut })];
  const link = (path, words) => ` The cells of ${words} are on <a href="${path}">a page of their own</a>.`;
  return [
    [
      low,
      cs.filter((c) => c.target.n < cut),
      `, spheres up to dimension ${cut - 1}`,
      link(rest, `the spheres from dimension ${cut} on`),
    ],
    [rest, cs.filter((c) => c.target.n >= cut), `, spheres from dimension ${cut} on`, link(low, "the smaller spheres")],
  ];
}
for (const [aid, path, cs, part, other] of openAtlases.flatMap((aid) => openPages(aid).map((p) => [aid, ...p]))) {
  const allOpen = cs.every((c) => c.status === "open_unknown"); // then the page says it once
  page(path, {
    title: `Open cells: ${atlasHead(aid)}${part}`,
    description:
      `The ${plural(cs.length, "cell")} of the ${atlasWords(aid)} atlas that the literature does not determine, ` +
      "each with its bounds, a wild guess and what the other atlases say.",
    sub: OPEN_ATLAS_SUB,
    ld: breadcrumbs([
      ["Open problems", "/open/"],
      [`${atlasHead(aid)}${part}`, null],
    ]),
    body:
      `<h1 id="open-${aid}">Open cells: ${esc(atlasHead(aid))}${part}</h1><p class="lede">The ${plural(cs.length, "cell")}` +
      ` of this atlas${part ? " on these spheres" : ""} whose group is open, with the constraints coming from the other atlases ` +
      `through the maps.${other} The <a href="/open/">open problems</a> page has the problems of the field and the ` +
      `conjectures; the <a href="${atlasPath(aid)}">atlas</a> shows them in the grid.</p>\n` +
      `${partsText(aid)}${allOpen ? "<p>The status of every cell in this table is “open / unknown”.</p>\n" : ""}${GUESS_INTRO}<div class="tablewrap"><table class="open-cells"><thead><tr><th scope="col">Cell</th><th ` +
      'scope="col"><span aria-hidden="true">⚂ </span>Wild guess <span class="legend">(not mathematics)</span>' +
      '</th><th scope="col">Bases</th>' +
      (allOpen ? "" : '<th scope="col">Status</th>') +
      '<th scope="col">What the other atlases say</th></tr></thead><tbody>' +
      cs
        .map(
          (c) =>
            `<tr${openRowId(aid, c)}><td><a href="${cellUrl(aid, c.page, c.target, c.source)}">` +
            `${tex(c.group_tex, false, "open")}</a>${allOpen && c.latex.trim() === "?" ? "" : ` = ${tex(c.latex, false, "open")}`}</td><td data-l="Wild guess">${openGuess(c)}</td>` +
            `<td data-l="Over">${c.bases.map(baseLabel).join(", ")}</td>${allOpen ? "" : `<td>${statusBadge(c.status)}</td>`}<td data-l="The other atlases">` +
            (c.links.length ? linksHtml(c.links, "open") : "nothing yet") +
            "</td></tr>",
        )
        .join("") +
      "</tbody></table></div>",
  });
}
