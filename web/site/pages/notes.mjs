// /notes/.
import { esc, inline } from "../../lib/md.mjs";
import { atlases, GU, NOTES, NOTES_BY_ID } from "../bundle.mjs";
import { plainLabel, plural } from "../text.mjs";
import { cellUrl, pageUrl } from "../links.mjs";
import { verifBadge } from "../badges.mjs";
import { citeList } from "../sources.mjs";
import { NOTE_KIND, noteYear, sameIdx } from "../notes.mjs";
import { ESSAYS, essayLink, essayUrl } from "../essays.mjs";
import { SPHERE_NS, sphereUrl } from "../group-index.mjs";
import { foldAll, foldRow, page, subnav } from "../frame.mjs";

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
      START_NOTES.map((id) => `<li><a href="#${esc(id)}">${inline(NOTES_BY_ID[id].title, id)}</a></li>`).join("") +
      "</ol></section>";
// The essays, each with a page of its own (web/site/essays.mjs).
const essays = () =>
  '<section aria-labelledby="essays"><h2 id="essays">Essays</h2><p>Five subjects told at length. The notes below stay short.</p>' +
  `<ul>${ESSAYS.map((e) => `<li><a href="${essayUrl(e)}">${esc(e.title)}</a>. ${esc(e.line)}</li>`).join("")}</ul></section>`;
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
page("/notes/", {
  title: "Notes",
  description: "Why the numbers are what they are: numerology of the homotopy groups of spheres, with sources.",
  sub: NOTES_SUB,
  sided: true,
  body:
    '<h1>Notes</h1><p class="lede">Short explanations attached to cells of the atlases: where a number comes from, ' +
    "what it means, " +
    "and what the literature knows beyond the cells shown. Each chapter runs from the oldest discovery to the " +
    "newest; the year beside a title is that of " +
    "the discovery, or of the oldest original source cited. Written by Claude from the cited passages; each note " +
    "also appears in the drawer of the cells it is about.</p>" +
    startHere() +
    essays() +
    foldAll +
    Object.entries(NOTE_KIND)
      .map(([k, [label, intro]]) => {
        const ns = NOTES.filter((n) => n.kind === k)
          .map((n, i) => [noteYear(n), i, n])
          .sort((a, b) => a[0] - b[0] || a[1] - b[1])
          .map(([, , n]) => n);
        return ns.length
          ? `<h2 id="notes-${k}">${label}</h2><p>${intro}</p>` +
              ns
                .map((n) =>
                  foldRow({
                    id: n.id,
                    title: inline(n.title, n.id),
                    tags: noteYear(n, true) < 9999 ? `<span class="note-year">${noteYear(n, true)}</span>` : "",
                    body:
                      `<p>${inline(n.text, n.id)}</p>${essayLink(n.id)}${citeList(n.citations, n.id)}<p>${verifBadge(n.verification)}` +
                      '</p><p class="legend">About: ' +
                      n.about
                        .map((c) => {
                          const pgKey = atlases[c.atlas].paged
                            ? atlases[c.atlas].pages.find((p) => sameIdx(p.target, c.target))?.key
                            : null;
                          if (!c.source)
                            return c.atlas === GU.id
                              ? `<a href="${sphereUrl(Math.max(c.target.n, SPHERE_NS[0]))}">S<sup>${c.target.n}` +
                                  "</sup></a>"
                              : `<a href="${pageUrl(c.atlas, pgKey)}">${esc(
                                  Object.entries(c.target)
                                    .map(([kk, x]) => `${kk} = ${x}`)
                                    .join(", "),
                                )}</a>`;
                          return `<a href="${cellUrl(c.atlas, pgKey, c.target || {}, c.source)}">${esc(
                            Object.entries(c.source)
                              .map(([kk, x]) => `${kk} = ${x}`)
                              .join(", "),
                          )}</a>`;
                        })
                        .join(", ") +
                      ` in ${esc(plainLabel(atlases[n.about[0].atlas].label))}</p>`,
                  }),
                )
                .join("")
          : "";
      })
      .join(""),
});
