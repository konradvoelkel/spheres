// Problems (SPEC §13.13): no cell of their own, a dated history; on /open/ and in the drawer.
import { esc, inline } from "../lib/md.mjs";
import { atlases, PROBLEMS, PROBLEMS_BY_ID, refs } from "./bundle.mjs";
import { atlasPath, atlasTag, cellUrl, problemUrl, shortRef } from "./links.mjs";
import { verifBadge } from "./badges.mjs";
import { sameIdx, splitFirstSentence } from "./notes.mjs";
import { locatorHtml } from "./sources.mjs";

const PROBLEM_LABEL = { open: "open", proved: "proved", refuted: "refuted", partly: "partly settled" };
const PROBLEM_CLASS = { open: "open_unknown", proved: "proved", refuted: "refuted", partly: "conditional" };
export const problemBadge = (s) => `<span class="badge ${PROBLEM_CLASS[s]}">${PROBLEM_LABEL[s]}</span>`;

// Only the cells an `about` names show the problem in their drawer; a whole atlas is named on /open/ alone.
export const problemsFor = (atlas, target, source) =>
  PROBLEMS.filter((p) =>
    p.about.some(
      (c) => c.atlas === atlas && c.source && sameIdx(c.source, source) && (!c.target || sameIdx(c.target, target)),
    ),
  ).map((p) => p.id);
export function historyList(p) {
  return `<ol class="history">${p.history
    .map(
      (h) =>
        `<li><strong>${esc(String(h.date))}</strong> ${inline(h.event, p.id)} — ` +
        `<a href="/refs/#ref-${esc(h.ref)}">${esc(shortRef(refs[h.ref]))}</a>, ${locatorHtml(h.locator, h.ref)}` +
        (h.second_hand ? ' <span class="legend">(as reported there; the original not read)</span>' : "") +
        `${h.note ? ` — ${inline(h.note, p.id)}` : ""}</li>`,
    )
    .join("")}</ol>`;
}
export function aboutLinks(p) {
  return p.about
    .map((c) => {
      if (!c.source) return `<a href="${atlasPath(c.atlas)}">${atlasTag(c.atlas)}</a>`;
      const pgKey = atlases[c.atlas].paged
        ? atlases[c.atlas].pages.find((pg) => sameIdx(pg.target, c.target))?.key
        : null;
      return (
        `<a href="${cellUrl(c.atlas, pgKey, c.target || {}, c.source)}">${esc(
          Object.entries(c.source)
            .map(([k, x]) => `${k} = ${x}`)
            .join(", "),
        )}</a> ` + `<span class="legend">in ${atlasTag(c.atlas)}</span>`
      );
    })
    .join(", ");
}
export function problemTemplate(id) {
  const p = PROBLEMS_BY_ID[id];
  const [first] = splitFirstSentence(p.statement);
  return (
    `<template id="note-${id}" data-kind="problem"><details class="note"><summary><strong>${inline(p.title, p.id)}` +
    "</strong> " +
    `${problemBadge(p.status)} ${verifBadge(p.verification)}<span class="note-first">${inline(first, p.id)}</span>` +
    "</summary>" +
    `${historyList(p)}<p><a href="${problemUrl(id)}">All problems →</a></p></details></template>`
  );
}
