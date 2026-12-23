// /open/: open problems and open cells.
import { esc, inline, tex } from "../../lib/md.mjs";
import { ATLAS_ORDER, atlases, B, BOUND_ONLY, cellId, PROBLEMS, SUPERSEDED_BY } from "../bundle.mjs";
import { plainLabel, plural } from "../text.mjs";
import {
  atlasPath,
  atlasTag,
  atlasWords,
  baseLabel,
  cellUrl,
  itemUrl,
  kindOf,
  openAnchor,
  openPath,
  titleHtml,
} from "../links.mjs";
import { STATUS_LABEL, statusBadge, verifBadge } from "../badges.mjs";
import { guessFor } from "../console.mjs";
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
  it.status === "open_unknown" && it.value?.bounds
    ? ' <span class="badge open_unknown" title="The group itself is not determined.">group open</span> ' +
      '<span class="badge bound" title="What the statement says about the group is known, from the cited sources.">' +
      "bound known</span>"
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
// Of the problems, how many are open, partly settled and settled, in words at the top (2026-12-22: a reader that
// skims, or a language model, gets the state of the problems before their histories).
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
        '<span class="glyph" aria-hidden="true">⚂</span></span> <span class="legend">wild guess, not mathematics: ' +
        `${esc(g.why)}` +
        (gs.size > 1 || [...gs.values()][0].bases.length < c.bases.length
          ? ` (over ${g.bases.map(baseLabel).join(", ")})`
          : "") +
        "</span></p>",
    )
    .join("");
}
const openAtlases = ATLAS_ORDER.filter((aid) => openByAtlas[aid]);
// The first row of each cell carries its anchor (a cell open over one base and conjectured over another has two rows).
const openRowSeen = new Set();
const openRowId = (aid, c) => {
  const id = openAnchor(aid, cellId(c.target, c.source, atlases[aid]));
  if (openRowSeen.has(id)) return "";
  openRowSeen.add(id);
  return ` id="${esc(id)}"`;
};
// Open problems first, then the partly solved, then the settled (UX review 2026-12-07: the page opened with a refuted
// conjecture and three proved ones); the data's order within each group.
const PROBLEM_RANK = { open: 0, partly: 1 };
const PROBLEMS_ORDERED = PROBLEMS.map((p, j) => [p, j])
  .sort(([p, j], [q, k]) => (PROBLEM_RANK[p.status] ?? 2) - (PROBLEM_RANK[q.status] ?? 2) || j - k)
  .map(([p]) => p);
const nOpenProblems = PROBLEMS_ORDERED.filter((p) => p.status in PROBLEM_RANK).length;
const OPEN_SUB = subnav("Sections of this page", [
  [
    "Page",
    [
      ...(PROBLEMS.length ? [["#problems", "Problems", plural(PROBLEMS.length, "with history", "with history")]] : []),
      ["#conjectures", "Conjectures", "and conditional results"],
      ["#undetermined", "Groups open", "with what is known"],
      ["#open-cells", "Open cells", "by atlas, with guesses"],
    ],
  ],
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
  description: "Conjectures and open cells across the atlases, with what the other atlases say about each.",
  sub: OPEN_SUB,
  body:
    '<h1>Open problems</h1><p class="lede">Problems of the field with their history, conjectures, conditional ' +
    "results and cells the atlases do not determine, with the constraints coming from the other atlases through " +
    "the maps. A conjecture that is proved over some base (for example in characteristic 0) appears with that base " +
    "in its own atlas.</p>\n" +
    (PROBLEMS.length
      ? '<h2 id="problems">Problems and their history</h2>' +
        "<p>Problems of the field that have no cell of their own, open or settled, with the steps that settled " +
        `them. Of the ${PROBLEMS.length}, ${problemCount(["open"])} are open, ${problemCount(["partly"])} partly ` +
        `settled and ${problemCount(["proved", "refuted"])} settled (proved or refuted); each says which in its ` +
        "heading.</p>" +
        PROBLEMS_ORDERED.map(
          (p, j) =>
            (j === nOpenProblems && j
              ? '<p class="legend problems-settled">Settled, with the steps that settled them:</p>'
              : "") +
            `<section class="problem"><h3 id="problem-${esc(p.id)}">${inline(p.title, p.id)} ` +
            `${problemBadge(p.status)} ${verifBadge(p.verification)}</h3>` +
            `<p>${inline(p.statement, p.id)}</p>${historyList(p)}<p class="legend">About: ${aboutLinks(p)}</p>` +
            "</section>",
        ).join("")
      : "") +
    "\n" +
    '<h2 id="conjectures">Conjectures and conditional results</h2><ul>' +
    conjItems.map(itemLi).join("") +
    "</ul>\n" +
    '<h2 id="undetermined">Groups not determined, with what is known about them</h2><p>The groups below are open: ' +
    "the literature does not determine them (<a href=\"/first-unknown-stable-stem/\">the first unknown stable stem</a>). Where an item is marked <em>bound known</em>, its statement (a nonzero " +
    "class, a subgroup, a quotient, an exact sequence) is what the cited sources prove about the group; that part is " +
    "settled, and only the group itself is open.</p><ul>" +
    undeterminedItems.map(itemLi).join("") +
    "</ul>\n" +
    '<h2 id="open-cells">Open cells by atlas</h2><p>Every cell the atlases do not determine, one page per atlas, ' +
    "each cell with its wild guess and what the other atlases say about it.</p>\n" +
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
for (const aid of openAtlases) {
  const cs = openByAtlas[aid];
  page(openPath(aid), {
    title: `Open cells: ${atlasHead(aid)}`,
    description:
      `The ${plural(cs.length, "cell")} of the ${atlasWords(aid)} atlas that the literature does not determine, ` +
      "each with its bounds, a wild guess and what the other atlases say.",
    sub: OPEN_ATLAS_SUB,
    ld: breadcrumbs([
      ["Open problems", "/open/"],
      [atlasHead(aid), null],
    ]),
    body:
      `<h1 id="open-${aid}">Open cells: ${esc(atlasHead(aid))}</h1><p class="lede">The ${plural(cs.length, "cell")}` +
      " of this atlas that the atlas does not determine, with the constraints coming from the other atlases " +
      'through the maps. The <a href="/open/">open problems</a> page has the problems of the field and the ' +
      `conjectures; the <a href="${atlasPath(aid)}">atlas</a> shows them in the grid.</p>\n` +
      `${GUESS_INTRO}<div class="tablewrap"><table class="open-cells"><thead><tr><th scope="col">Cell</th><th ` +
      'scope="col"><span aria-hidden="true">⚂ </span>Wild guess <span class="legend">(not mathematics)</span>' +
      '</th><th scope="col">Bases</th><th scope="col">Status</th>' +
      '<th scope="col">What the other atlases say</th></tr></thead><tbody>' +
      cs
        .map(
          (c) =>
            `<tr${openRowId(aid, c)}><td><a href="${cellUrl(aid, c.page, c.target, c.source)}">` +
            `${tex(c.group_tex, false, "open")}</a> = ${tex(c.latex, false, "open")}</td><td>${openGuess(c)}</td>` +
            `<td>${c.bases.map(baseLabel).join(", ")}</td><td>${statusBadge(c.status)}</td><td>` +
            (c.links.length ? linksHtml(c.links, "open") : "nothing yet") +
            "</td></tr>",
        )
        .join("") +
      "</tbody></table></div>",
  });
}
