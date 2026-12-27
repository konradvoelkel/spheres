// /notes/, a line per note, and a page per note, /notes/<id>/ (SPEC §13.50).
import { esc, inline } from "../../lib/md.mjs";
import { atlases, GU, NOTES, NOTES_BY_ID } from "../bundle.mjs";
import { dataDate } from "../dates.mjs";
import { descText, metaText, plainLabel, plural, sentencesFit } from "../text.mjs";
import { cellUrl, crumbsNav, noteUrl, pageUrl } from "../links.mjs";
import { verifBadge } from "../badges.mjs";
import { citeList } from "../sources.mjs";
import { NOTE_KIND, noteYear, sameIdx, splitFirstSentence } from "../notes.mjs";
import { ESSAYS, ESSAY_GROUPS, ESSAY_PATHS, HISTORY, essayLink, essayUrl } from "../essays.mjs";
import { SPHERE_NS, sphereUrl } from "../group-index.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page, subnav } from "../frame.mjs";

// The notes a newcomer reads first, in this order, in a "Start here" box above the chapters (UX review 2026-12-07:
// the chapters run by year of discovery, so stem 0 and the Hopf invariant were lost among the rest).
const START_NOTES = ["degree_winding_number_orientation", "stem_1_spin", "hopf_invariant_linking_number"].filter(
  (id) => NOTES_BY_ID[id],
);
const startHere = () =>
  !START_NOTES.length
    ? ""
    : '<section class="start-here" aria-labelledby="start-here"><h2 id="start-here">Start here</h2>' +
      "<p>New to homotopy groups of spheres? These notes begin at the beginning; read them in this order, then any " +
      "chapter below.</p><ol>" +
      START_NOTES.map((id) => `<li><a href="${noteUrl(id)}">${inline(NOTES_BY_ID[id].title, id)}</a></li>`).join("") +
      "</ol></section>";
// The essays, each with a page of its own (web/site/essays.mjs).
const essays = () =>
  '<section aria-labelledby="essays"><h2 id="essays">Essays</h2><p>One subject each, told at length. The notes below stay short.</p>' +
  `<p>The overview: <a href="${essayUrl(HISTORY)}">${esc(HISTORY.title)}</a>. ${esc(HISTORY.line)}</p>` +
  '<h3 id="paths">Three ways in</h3><p>Each essay can be read on its own. These are orders that we suggest.</p><ul class="essay-paths">' +
  ESSAY_PATHS.map(
    ([label, es]) =>
      `<li><strong>${esc(label)}:</strong> ${es.map((e) => `<a href="${essayUrl(e)}">${esc(e.title)}</a>`).join(" → ")}</li>`,
  ).join("") +
  "</ul>" +
  ESSAY_GROUPS.map(
    ([label, es]) =>
      `<h3>${esc(label)}</h3><ul class="essay-group">${es.map((e) => `<li><a href="${essayUrl(e)}">${esc(e.title)}</a>. ${esc(e.line)}</li>`).join("")}</ul>`,
  ).join("") +
  "</section>";
// The three chapters of /notes/ as the subnavigation (it was a plain list, nav.toc, until 2026-12-06), after "Start here".
const NOTES_SUB = subnav("Chapters of this page", [
  [
    "Chapter",
    [
      ...(START_NOTES.length ? [["#start-here", "Start here", plural(START_NOTES.length, "note")]] : []),
      ["#essays", "Essays", `${ESSAYS.length} pages`],
      ...Object.entries(NOTE_KIND)
        .filter(([k]) => NOTES.some((n) => n.kind === k))
        .map(([k, [label]]) => [`#notes-${k}`, label, plural(NOTES.filter((n) => n.kind === k).length, "note")]),
    ],
  ],
]);
/** The notes of a chapter, from the oldest discovery to the newest. */
const chapter = (k) =>
  NOTES.filter((n) => n.kind === k)
    .map((n, i) => [noteYear(n), i, n])
    .sort((a, b) => a[0] - b[0] || a[1] - b[1])
    .map(([, , n]) => n);
const yearHtml = (n) => (noteYear(n, true) < 9999 ? ` <span class="note-year">${noteYear(n, true)}</span>` : "");
/** A note's line on /notes/, with its first sentence where that is short; its id is the note's address until 2026-12-23. */
const noteLine = (n) => {
  const [first] = splitFirstSentence(n.text);
  return (
    `<li id="${esc(n.id)}"><a href="${noteUrl(n.id)}">${inline(n.title, n.id)}</a>${yearHtml(n)}` +
    `${plainLabel(first).length <= 120 ? `<br><span class="legend">${inline(first, n.id)}</span>` : ""}</li>`
  );
};
page("/notes/", {
  title: "Notes",
  searchTitle: "Notes and essays on homotopy groups of spheres",
  description: "Why the numbers are what they are: numerology of the homotopy groups of spheres, with sources.",
  sub: NOTES_SUB,
  sided: true,
  body:
    '<h1>Notes</h1><p class="lede">Short explanations attached to cells of the atlases: where a number comes from, ' +
    "what it means, and what the literature knows beyond the cells shown. Each note has a page with its sources, and " +
    "also appears in the drawer of the cells it is about. Each chapter runs from the oldest discovery to the " +
    "newest; the year beside a title is that of the discovery, or of the oldest original source cited. Written by " +
    "Claude from the cited passages.</p>" +
    '<p>How such groups are computed is on the page <a href="/techniques/">Techniques</a>.</p>' +
    startHere() +
    essays() +
    Object.entries(NOTE_KIND)
      .map(([k, [label, intro]]) => {
        const ns = chapter(k);
        return ns.length
          ? `<h2 id="notes-${k}">${label}</h2><p>${intro}</p><ul class="item-lines">${ns.map(noteLine).join("")}</ul>`
          : "";
      })
      .join(""),
});

/** The cells, spheres or pages a note is about, linked. */
const aboutLinks = (n) =>
  n.about
    .map((c) => {
      const pgKey = atlases[c.atlas].paged
        ? atlases[c.atlas].pages.find((p) => sameIdx(p.target, c.target))?.key
        : null;
      const index = (o) =>
        esc(
          Object.entries(o)
            .map(([k, x]) => `${k} = ${x}`)
            .join(", "),
        );
      if (c.source) return `<a href="${cellUrl(c.atlas, pgKey, c.target || {}, c.source)}">${index(c.source)}</a>`;
      return c.atlas === GU.id
        ? `<a href="${sphereUrl(Math.max(c.target.n, SPHERE_NS[0]))}">S<sup>${c.target.n}</sup></a>`
        : `<a href="${pageUrl(c.atlas, pgKey)}">${index(c.target)}</a>`;
    })
    .join(", ") + ` in ${esc(plainLabel(atlases[n.about[0].atlas].label))}`;
/** Whole sentences of the note, else what the page holds. */
function noteDesc(n) {
  const d = sentencesFit(metaText(n.text), 160);
  return d.length >= 50 && !/[{}\\`]/.test(descText(d)) ? d : `A short note with its sources: ${metaText(n.title)}.`;
}
for (const [k, [label]] of Object.entries(NOTE_KIND)) {
  const ns = chapter(k);
  ns.forEach((n, i) => {
    const path = noteUrl(n.id);
    const title = metaText(n.title);
    const description = noteDesc(n);
    const beside = [
      [ns[i - 1], "Before it"],
      [ns[i + 1], "After it"],
    ].filter(([x]) => x);
    page(path, {
      title,
      description,
      lastmod: dataDate([n]),
      narrow: true,
      ld: pageGraph({
        path,
        title,
        description,
        trail: [
          ["Notes", "/notes/"],
          [title, null],
        ],
      }),
      body:
        crumbsNav('<a href="/notes/">Notes</a>', `<a href="/notes/#notes-${k}">${label}</a>`, inline(n.title, n.id)) +
        `\n<h1>${inline(n.title, n.id)}${yearHtml(n)}</h1>\n<p>${inline(n.text, n.id)}</p>${essayLink(n.id)}` +
        `<p class="legend">About: ${aboutLinks(n)}</p>` +
        `<h2 id="sources">Sources</h2>${citeList(n.citations, n.id)}` +
        `<p class="legend">Written by Claude from the passages cited. ${verifBadge(n.verification)}</p>` +
        (beside.length
          ? `<p>In this chapter, by year. ${beside
              .map(([x, w]) => `${w}: <a href="${noteUrl(x.id)}">${inline(x.title, x.id)}</a>`)
              .join(". ")}.</p>`
          : ""),
    });
  });
}
