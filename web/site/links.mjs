// Addresses of items, cells and pages, and links to them.
import { hasLeanPage, leanAnchor } from "../lib/lean.mjs";
import { esc, inline } from "../lib/md.mjs";
import { isGroupAtlas, isSpectra, isSphereAtlas, sign } from "../lib/signs.mjs";
import {
  atlases,
  B,
  bases,
  cellId,
  entries,
  ERRATA_BY_ID,
  families,
  LEAN_PAGE,
  LN,
  mapRules,
  NOTES_BY_ID,
  PROBLEMS_BY_ID,
  rules,
  sequences,
  tables,
} from "./bundle.mjs";
import { metaText, plainLabel } from "./text.mjs";

/** The pages under /lean/ (web/site/pages/lean.mjs). */
export const LEAN_PAGES = {
  statements: "/lean/statements/",
  maps: "/lean/statements/maps/",
  definitions: "/lean/definitions/",
  elsewhere: "/lean/elsewhere/",
};
/** Where an atlas's Lean statements are listed: on a page of its own, or in its line among the atlases with one or none. */
export const leanAtlasUrl = (aid) =>
  hasLeanPage(LN, aid) ? leanAtlasPath(aid) : `${LEAN_PAGES.statements}#atlas-${aid}`;
export const leanAtlasPath = (aid) => `${LEAN_PAGES.statements}${atlases[aid].path}/`;
export const leanPageUrl = (id) => `${itemUrl(id)}lean/`;
/** The page that shows an item's Lean statements, with a statement's anchor (leanAnchor) where one is given. */
export const leanHref = (id, anchor = "lean") =>
  LEAN_PAGE.has(id)
    ? `${leanPageUrl(id)}${anchor === "lean" ? "" : `#${anchor}`}`
    : kindOf(id)[0] === "map_rule"
      ? `${LEAN_PAGES.maps}#${anchor === "lean" ? leanAnchor(id) : anchor}`
      : `${itemUrl(id)}#${anchor}`;

const KIND_PREFIX = { entry: "e", family: "f", rule: "r", table: "t" };

/** "Motivic, unstable" -> "motivic unstable", for running text in titles and descriptions. */
export const atlasWords = (aid) =>
  metaText(atlases[aid].label)
    .replace(/, /g, " ")
    .replace(/^\p{Lu}(?=\p{Ll})/u, (c) => c.toLowerCase());

/** What a paged atlas has a page for: a sphere, a group, or a spectrum; with `n`, the word for so many. */
export const pageWord = (aid, n = 1) =>
  isSpectra(aid)
    ? n === 1
      ? "spectrum"
      : "spectra"
    : `${isGroupAtlas(aid) ? "group" : "sphere"}${n === 1 ? "" : "s"}`;

/** "classical stable homotopy groups of spheres"; "homotopy groups of the special unitary groups". */
export const homotopyGroups = (aid, n = 2) => {
  const groups = `homotopy group${n === 1 ? "" : "s"}`;
  return isSphereAtlas(aid) ? `${atlasWords(aid)} ${groups} of spheres` : `${groups} of the ${atlasWords(aid)}`;
};

export const titleHtml = (it) => inline(it.title, `title of ${it.id}`);
export const titlePlain = (it) => plainLabel(it.title);
export const baseLabel = (id) => inline(bases[id]?.label ?? id, `base ${id}`);
export const atlasPath = (aid) => `/${atlases[aid].path}/`;
export const pageUrl = (aid, page) => (atlases[aid].paged && page ? `${atlasPath(aid)}s/${page}/` : atlasPath(aid));

export const cellUrl = (aid, page, t, s) => `${pageUrl(aid, page)}#cell=${cellId(t, s, atlases[aid])}`;

// An atlas's name with its sign (web/lib/signs.mjs); `id`: the item it stands in, for error messages.
export const atlasTag = (aid, id = aid) => `<span class="tag">${sign(aid)}${inline(atlases[aid].label, id)}</span>`;

export const openAnchor = (aid, id) => `cell-${aid}-${id}`;
// The open cells of one atlas have a page of their own (2026-12-07: all of them on /open/ passed the 2 MB a page may have).
// Those of the unstable classical atlas, up to S⁹⁰ since 2026-12-25, are two pages: from the sphere S^OPEN_SPLIT[aid] on they are on
// the second, OPEN_REST. A cell without a target asks for the first page.
export const OPEN_SPLIT = { classical_unstable: 25 };
export const OPEN_REST = "larger-spheres/";
export const openPath = (aid, target) => `/open${atlasPath(aid)}${target?.n >= OPEN_SPLIT[aid] ? OPEN_REST : ""}`;

export function kindOf(id) {
  if (entries[id]) return ["entry", entries[id]];
  if (families[id]) return ["family", families[id]];
  if (rules[id]) return ["rule", rules[id]];
  if (tables[id]) return ["table", tables[id]];
  if (mapRules[id]) return ["map_rule", mapRules[id]];
  if (sequences[id]) return ["sequence", sequences[id]];
  return [null, null];
}
/** A note and a map between atlases have a page each (SPEC §13.50); a map's rules are sections of its page. */
export const noteUrl = (id) => `/notes/${id}/`;
export const mapUrl = (id) => `/maps/${id}/`;
export function itemUrl(id) {
  const [kind, it] = kindOf(id);
  if (!kind) return null;
  if (kind === "map_rule") return `${mapUrl(it.map)}#rule-${id}`;
  if (kind === "sequence") return `/maps/#sequence-${id}`;
  return `${atlasPath(it.atlas)}${KIND_PREFIX[kind]}/${id}/`;
}

/** The page of a work. A citation links its line on the list instead, /refs/#ref-<id> (sources.mjs). */
export const refUrl = (id) => `/refs/${esc(id)}/`;

export function shortRef(r) {
  return `${r.authors.map((a) => a.split(" ").slice(-1)[0]).join("–")} ${r.year}`;
}

/** A link to a catalogued item, named by its title; the internal id stays in the tooltip (UX review 2026-12-04). */
/** An item's title without a link, for a <summary>: a link there navigates instead of opening the details (Konrad,
 *  2026-12-07, on the map rules in Lean). */
export function itemTitleText(id) {
  const [, it] = kindOf(id);
  return it ? inline(plainLabel(it.title), id) : `<code>${esc(id)}</code>`;
}
/** The row of a formalization on /lean/elsewhere/, of a program on /tools/others/. */
export const effortUrl = (ef) => `${ef.kind === "tool" ? "/tools/others/" : LEAN_PAGES.elsewhere}#effort-${ef.id}`;
export function itemLink(id) {
  const [, it] = kindOf(id);
  const n = NOTES_BY_ID[id];
  const pb = !it && !n && PROBLEMS_BY_ID[id];
  if (pb) return `<a href="${problemUrl(id)}" title="${esc(id)}">${inline(pb.title, id)}</a>`;
  // `conditional_on` may name a machine effort (SPEC §13.27): link its row.
  const ef = !it && !n && (B.efforts || []).find((x) => x.id === id);
  if (ef) return `<a href="${esc(effortUrl(ef))}" title="${esc(id)}">${inline(ef.title, id)}</a>`;
  if (!it && !n) return `<code>${esc(id)}</code>`;
  return `<a href="${n && !it ? noteUrl(id) : itemUrl(id)}" title="${esc(id)}">${titleHtml(it || n)}</a>`;
}

// A settled problem has its history on a page of its own (Konrad, 2026-12-23); /open/ keeps its anchor, on a line that links there.
export const SOLVED_PATH = "/open/solved/";
// What is known about the groups that are not determined, a page of its own (SPEC §13.50); /open/ keeps the count per atlas.
export const GROUPS_PATH = "/open/groups/";
export const isSettled = (p) => p.status === "proved" || p.status === "refuted";
export const problemUrl = (id) => `${isSettled(PROBLEMS_BY_ID[id]) ? SOLVED_PATH : "/open/"}#problem-${id}`;

/** Where an id written in a text leads: an item, a note, a problem or a correction; null for any other word. */
export const idUrl = (id) =>
  kindOf(id)[0]
    ? itemUrl(id)
    : NOTES_BY_ID[id]
      ? noteUrl(id)
      : PROBLEMS_BY_ID[id]
        ? problemUrl(id)
        : ERRATA_BY_ID[id]
          ? `/corrections/${id}/`
          : null;

/** A breadcrumb trail from its parts (HTML, the last one the page itself): a list in a labelled nav, the separators drawn by
 *  the stylesheet (Modern Web Guidance, breadcrumbs §1; they were a paragraph with "›" read aloud). */
export const crumbsNav = (...parts) =>
  '<nav class="crumbs legend" aria-label="Breadcrumbs"><ol>' +
  parts
    .map((x, i) => (i === parts.length - 1 ? `<li><span aria-current="page">${x}</span></li>` : `<li>${x}</li>`))
    .join("") +
  "</ol></nav>";
