// Titles, descriptions and structured data of item pages (SEO audit 2026-12-07).
import { isSphereAtlas } from "../lib/signs.mjs";
import { asciiTex, titleWithTail } from "../lib/groups.mjs";
import { esc, inline, tex } from "../lib/md.mjs";
import { ORIGIN } from "./config.mjs";
import { atlases, B, bases, BOUND_ONLY, entries, refs, SUPERSEDED_BY, VDATE } from "./bundle.mjs";
import { cap, clip, descText, fmtN, lcFirst, metaText, plainLabel, plural, SUB, SUP, scriptsHtml } from "./text.mjs";
import { atlasPath, atlasTag, atlasWords, crumbsNav, homotopyGroups, itemUrl, shortRef, titleHtml } from "./links.mjs";
import { tableScope } from "./table-scope.mjs";
import { isOwn, STATUS_LABEL } from "./badges.mjs";
import { atlasCanon, atlasHead } from "./group-index.mjs";
import {
  atlasDatasetRef,
  breadcrumbs,
  CC_BY,
  creatorsRef,
  datasetVersion,
  download,
  personRef,
  siteRef,
} from "./jsonld.mjs";
import { itemTitle } from "./item-parts.mjs";

// Titles: the atlas's own words ("the 61-stem") are not what is searched for; a title leads with the value as a
// statement in plain Unicode (π₆₁ˢ = 0) where the entry states one, and names "homotopy group" or "table" otherwise.
const ORD = (n) => {
  const a = Math.abs(n) % 100;
  return `${n}${a >= 11 && a <= 13 ? "th" : ["th", "st", "nd", "rd"][a % 10] || "th"}`;
};
const stemWords = (t) =>
  t.replace(
    /^The (\d+-primary |\d+-complete )?(\d+)-stem\b/,
    (m, loc, k) => `The ${loc ? `${loc}part of the ` : ""}${ORD(+k)} stable homotopy group of spheres`,
  );
const uni = (map, x) => [...x].map((ch) => map[ch] ?? ch).join("");
/** The bundle's plain value (Z/2 + Z/8, (Z/2)^5, K^M_2/24) in Unicode (ℤ/2 ⊕ ℤ/8, (ℤ/2)⁵, Kᴹ₂/24); null where it does
 *  not read as plain text (F^A1(1), "stable pi_{-2,-3}", an open "?"). */
function plainValue(p) {
  const s = p
    .replace(/\bG_m\b/g, "𝔾ₘ")
    .replace(/\bmu_(\d+)/g, (m, d) => `μ${uni(SUB, d)}`)
    .replace(/\bK\^MW_/g, "Kᴹᵂ_")
    .replace(/\bK\^M_/g, "Kᴹ_")
    .replace(/\bZ\b/g, "ℤ")
    .replace(/ \+ /g, " ⊕ ")
    .replace(/\^(\d+)/g, (m, d) => uni(SUP, d))
    .replace(/_(\d+)/g, (m, d) => uni(SUB, d));
  return /[?~^_{}]|\bpi\b|stable/.test(s) || s.length > 48 ? null : s;
}
const groupPlain = (g) => {
  const m = /^\\pi\^s_\{?(-?\d+)\}?$/.exec(g);
  return m ? `π${uni(SUB, m[1])}ˢ` : plainLabel(g);
};
export const LOC_WORD = {
  completion: (l) => (l.eta ? `(${l.at},η)-complete` : `${l.at}-complete`),
  rationalization: () => "rationalized",
  inversion: (l) => (Array.isArray(l.at) ? `${l.at.join(", ")} inverted` : "characteristic inverted"),
};
/** "π₆₁ˢ = 0", "π₃₀ˢ = ℤ/2, 2-complete": what an entry states, or null (open, a bound, a value without plain form). */
// "over ℂ" where the base is a ring or field of the atlas's choice (not "spaces (integral)" or a localization).
export const overBase = (e) =>
  atlases[e.atlas].bases.length > 1 && bases[e.base.id]?.symbol && !bases[e.base.id].localization
    ? ` over ${plainLabel(bases[e.base.id].label)}`
    : "";
/** "π₆₁ˢ = 0", "π₃₀ˢ = ℤ/2, 2-complete", "π₁,₀(𝟙) = ℤ/2 ⊕ ℤ/2 ⊕ ℤ/2 over ℝ" (`over`): what an entry states, or null (open,
 *  a bound, a value without a plain form). */
export function valueStmt(e, over = "", withLoc = true) {
  if (e.status === "open_unknown" || BOUND_ONLY.has(e.id) || !e.group_tex) return null;
  const v = plainValue(e.rendered.plain);
  if (!v) return null;
  const loc = e.localization || bases[e.base.id]?.localization;
  return (
    `${groupPlain(e.group_tex)} = ${v}${over}` +
    (withLoc && loc && LOC_WORD[loc.kind] ? `, ${LOC_WORD[loc.kind](loc)}` : "")
  );
}

const reEsc = (x) => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
const KEYWORD = /homotopy groups?\b|\btables?\b|\bstems\b/i;
/** What an item page's title says ([statement, tails]): the statement is the item's own claim and is never shortened; the
 *  tails name what it is about (the words people search for), longest first; the title takes the first that fits, else the
 *  shortest (titleWithTail). */
export function titleParts(it, kind) {
  const t = stemWords(itemTitle(it));
  const words = atlasWords(it.atlas);
  const stable = STABLE_ATLASES.has(it.atlas);
  const groups = !isSphereAtlas(it.atlas) && [`: homotopy groups of the ${words}`, ": homotopy groups"];
  if (kind === "entry" && valueStmt(it)) {
    // the item's title after the statement, without the group it names again ("the motivic stable group π₁,₀(𝟙) over ℝ"),
    // and the localization in the statement only where the title does not say it ("2-completed", "at the prime 2")
    const full = groupPlain(it.group_tex);
    const g = full.replace(/\(.*\)$/, "");
    const rest = descText(lcFirst(t)).replace(
      new RegExp(`^(?:the [^π]*?)?(?:${reEsc(full)}|${reEsc(g)}(?= over| in|,))\\s*`),
      "",
    );
    const stmt = valueStmt(it, "", !/complet|invert|primary|prime/.test(rest));
    // a sum too long for a title is counted, not written out: the page's heading and its first line have the value
    const terms = stmt.split(" ⊕ ").length;
    if (!rest && terms > 3 && stmt.length > 70) return [`${full}, a sum of ${terms} sheaves`, groups || [": homotopy"]];
    if (!rest && groups) return [stmt, groups];
    // a value that is a long sum states its group by itself: no tail where none fits
    if (!rest) return [stmt, [`: a ${words} homotopy group`, stable ? `: ${words} stem` : ""]];
    if (rest.startsWith(",")) return [stmt + rest, []];
    return [`${stmt}${/^(over|in|for|at) /.test(rest) ? "" : ":"} ${rest}`, []];
  }
  // a title that already names what it is needs no tail; a table is a "table", a result of a stable atlas is about its
  // "stems"
  if (kind === "table") {
    if (KEYWORD.test(t)) return [t, []];
    return [t, [groups ? ": table of homotopy groups" : `: table of ${words} homotopy groups`, ": table"]];
  }
  if (/homotopy group/i.test(t)) return [t, []];
  if (groups) return [t, groups];
  return [t, [`: ${words} homotopy groups`, ...(stable ? [`: ${words} stems`] : [])]];
}
function seoTitle(it, kind, room = 70) {
  const [statement, tails] = titleParts(it, kind);
  return titleWithTail(descText(statement), tails.map(descText), room);
}
/** The atlases of stable groups, whose groups are called stems. */
const STABLE_ATLASES = new Set(B.atlases.filter((a) => !a.target_keys.length).map((a) => a.id));
/** An item page's heading: its title's statement, without the site's name (SEO audit 2026-12-07, second pass: the
 *  headings had kept the atlas's own words, "The 61-stem is trivial" under the title "π₆₁ˢ = 0: …"). Where the title
 *  starts with the item's own title, that part is typeset; a title that leads with a value is plain Unicode. */
export function itemH1(it, kind) {
  const t = seoTitle(it, kind, 999);
  const own = metaText(it.title); // the heading keeps the whole title (the <title> is cut)
  const plain = (x) => scriptsHtml(esc(descText(x)));
  return t.startsWith(own) ? `${titleHtml(it)}${plain(t.slice(own.length))}` : plain(t);
}
/** The newest of an item's own dates (when it was added, when it was last checked): its page's lastmod. */
const ownDate = (it) => [it.added, it.verification?.date].filter(Boolean).sort().at(-1) || null;
export const itemDate = (it) => ownDate(it) || VDATE;
/** The newest date of several items: the lastmod of a page that shows their values. */
export const newestDate = (items) => items.map(ownDate).filter(Boolean).sort().at(-1) || null;
/** A source as schema.org: a book a Book, anything else a ScholarlyArticle, with its DOI or address where it has one. */
export const workLd = (r) => ({
  "@type": r.type === "book" ? "Book" : "ScholarlyArticle",
  "@id": `${ORIGIN}/refs/#ref-${r.id}`,
  name: ldText(r.title),
  author: r.authors.map((n) => ({ "@type": "Person", name: n })),
  datePublished: String(r.year),
  ...(r.doi ? { identifier: `https://doi.org/${r.doi}` } : {}),
  ...(r.url || r.arxiv || r.doi
    ? { url: r.url || (r.arxiv ? `https://arxiv.org/abs/${r.arxiv}` : `https://doi.org/${r.doi}`) }
    : {}),
});
/** Plain text from a statement: math as metaText and descText, markdown marks and code ticks dropped. */
const ldText = (md) =>
  descText(
    metaText(
      String(md)
        .replace(/\[([^\]]*)\]\([^)]*\)/g, "$1")
        .replace(/[`*]/g, ""),
    ),
  );
/** A source within `room` characters, never cut inside: "Wang–Xu 2017, proof of Corollary 1.15 (v4, p. 5)", else its
 *  locator up to the first ";" or " (", else author and year. */
function sourceFit(it, room) {
  const c = (it.citations || []).find((x) => refs[x.ref]);
  if (!c) return "";
  const who = shortRef(refs[c.ref]);
  const loc = metaText(c.locator || "");
  const tries = [
    loc && `${who}, ${loc}`,
    loc && `${who}, ${loc.split(";")[0]}`,
    loc && `${who}, ${loc.split(" (")[0].replace(/(?:,|\s+and|\s+with)$/, "")}`,
    who,
  ].filter(Boolean);
  return tries.find((x) => x.length <= room) || who;
}
const STATUS_WORD = {
  proved: "Proved",
  announced: "Announced (no proof published)",
  conditional: "Conditional",
  conjecture: "Conjecture",
  open_unknown: "Open",
};
/** The kind of an item in words, and what it gives, without its title: the start of its page's description. */
export const KIND_WORDS_OF = { entry: "entry", family: "parameterized result", table: "table", rule: "rule" };
/** An open item that states something known (bounds): "Open: the 126th stable homotopy group contains a Kervaire invariant
 *  class" read as if the theorem were open (SEO audit 2026-12-22). */
const partlyKnown = (it) =>
  it.status === "open_unknown" && !!(it.value?.bounds || it.cells?.some((c) => c.value?.bounds));
/** "75 classical unstable homotopy groups of spheres, for n from 1 to 8 and stems k from −1 to 11": people search for the
 *  groups, and "75 values" named none (SEO audit 2026-12-27). */
const tableLead = (t) => {
  const loc = t.localization || bases[t.base.id]?.localization;
  const n = t.cells.length;
  const part =
    !loc || !LOC_WORD[loc.kind]
      ? ""
      : Array.isArray(loc.at) && loc.kind === "inversion"
        ? `, away from ${loc.at.join(", ").replace(/, (\d+)$/, " and $1")}`
        : `, ${LOC_WORD[loc.kind](loc)}`;
  // "43 homotopy groups of G₂ and F₄, in degree i from 1 to 22", without "the exceptional groups"
  const scope = tableScope(t);
  const named = /^(?:classical_(?:su|so|sp)|exceptional)$/.test(t.atlas) && /^, for (.*?)(, in .*)$/.exec(scope);
  return named
    ? `${fmtN(n)} homotopy group${n === 1 ? "" : "s"} of ${named[1]}${part}${named[2]}`
    : `${fmtN(n)} ${homotopyGroups(t.atlas, n)}${part}${scope}`;
};
const itemLead = (it, k) =>
  k === "entry"
    ? valueStmt(it, overBase(it)) || lcFirst(stemWords(metaText(it.title)))
    : k === "family"
      ? (it.value.bounds ? "bounds on" : it.cells.length === 1 ? "the value of" : "the values of") +
        " " +
        (it.cells.length === 1 ? "one cell" : `${fmtN(it.cells.length)} cells`)
      : k === "table"
        ? it.status === "open_unknown"
          ? `${partlyKnown(it) ? "bounds on " : ""}${plural(it.cells.length, "cell")}`
          : tableLead(it)
        : (it.exponent
            ? "bounds the exponent of"
            : it.from_base
              ? `carries the values of ${plainLabel(bases[it.from_base].label)} to`
              : "determines") + ` ${plural(it.cell_count, "cell")}`;
/** An item page's description: status, what it gives, its source, then what fits. `distinct`: the item's title after
 *  the status, for items whose description would otherwise be another's (SEO audit 2026-12-07: 11 were shared by
 *  sibling pages, such as the Röndigs results over Spec ℤ and over ℤ₍ₚ₎). */
function itemDesc(it, k, distinct = false) {
  const kind = KIND_WORDS_OF[k];
  const lead = itemLead(it, k);
  const status = BOUND_ONLY.has(it.id)
    ? "Bound only"
    : partlyKnown(it)
      ? `Partly known${isOwn(it) ? " (concluded here)" : ""}`
      : isOwn(it) && it.status === "proved"
        ? "Concluded here"
        : STATUS_WORD[it.status];
  const named = lcFirst(stemWords(itemTitle(it)));
  // the first head that leaves room for the source
  const heads = distinct
    ? [`${status}: ${named}; ${lead}.`, `${status}: ${named}.`]
    : k === "table" && it.status !== "open_unknown"
      ? [`${lead}. ${status}.`]
      : [`${status}: ${lead}.`];
  const withSrc = (head) => {
    const src = sourceFit(it, 160 - head.length - " Source: .".length);
    return src ? `${head} Source: ${src}.` : head;
  };
  let description = heads.map(withSrc).find((d) => d.length <= 160) || heads.at(-1);
  for (const more of [
    ` ${cap(kind === "entry" ? "an entry" : `a ${kind}`)} of the ${atlasWords(it.atlas)} atlas.`,
    " With BibTeX and the links to the other atlases.",
  ])
    if (description.length + more.length <= 160) description += more;
  return clip(description, 160);
}
/** What the entry that supersedes another states, in words: "π₈₂ˢ = (ℤ/2)⁶ ⊕ ℤ/8 ⊕ ℤ/3 ⊕ ℤ/7, proved (Burklund–Isaksen–Xu
 *  2024, Theorem 1.3)". */
const newerSays = (n, room = 160) => {
  const st = valueStmt(n, overBase(n)) || lcFirst(stemWords(metaText(n.title)));
  const head = `${st}, ${STATUS_LABEL[n.status]}`;
  const src = sourceFit(n, room - head.length - 3);
  return src ? `${head} (${src})` : head;
};
/** A superseded item's description: "Superseded: …" with what the newer entry states, then what this one said. */
function supersededDesc(it, k, newer) {
  const d = `Superseded: ${newerSays(newer, 160 - "Superseded: .".length)}.`;
  const old = ` This older ${KIND_WORDS_OF[k]}: ${itemLead(it, k)}.`;
  return d.length + old.length <= 160 ? d + old : clip(d, 160);
}
/** An entry's name in a link: "the 82nd stable homotopy group of spheres" for "The 82-stem", else its own title. */
export const entryName = (n) => {
  const t = itemTitle(n);
  const w = stemWords(t);
  return w !== t ? esc(descText(w)) : titleHtml(n);
};
/** The banner under a superseded item's heading. */
export const supersededBanner = (it) => {
  const n = entries[SUPERSEDED_BY[it.id]];
  if (!n) return "";
  const st = valueStmt(n, overBase(n));
  return (
    `<p class="superseded" role="note"><strong>Superseded by <a href="${itemUrl(n.id)}">${entryName(n)}` +
    "</a>:</strong> " +
    (st ? esc(st) : tex(n.rendered.latex, false, `superseded ${it.id}`)) +
    `, ${esc(STATUS_LABEL[n.status])}` +
    (sourceFit(n, 50) ? ` (${esc(sourceFit(n, 50))})` : "") +
    ". " +
    "The newer entry replaces this one in the grids; this page keeps what was recorded before.</p>"
  );
};
export const ITEM_KINDS = [
  ["entry", B.entries],
  ["family", B.families],
  ["table", B.tables],
  ["rule", B.rules],
];
const DISTINCT_DESC = new Set();
{
  const byDesc = new Map();
  for (const [k, xs] of ITEM_KINDS)
    for (const it of xs) {
      const d = descText(itemDesc(it, k));
      byDesc.set(d, [...(byDesc.get(d) || []), it.id]);
    }
  for (const ids of byDesc.values()) if (ids.length > 1) ids.forEach((id) => DISTINCT_DESC.add(id));
}
// Items whose title (seoTitle, 70 characters) is another's get more room, step by step, until they differ (at
// most the whole title).
const TITLE_ROOMS = [70, 85, 100, 999];
const TITLE_ROOM = {};
{
  const room = (it) => {
    const r = TITLE_ROOMS[TITLE_ROOM[it.id] || 0];
    return SUPERSEDED_BY[it.id] ? r - 12 : r;
  };
  for (let step = 0; step < TITLE_ROOMS.length; step++) {
    const byTitle = new Map();
    for (const [k, xs] of ITEM_KINDS)
      for (const it of xs) {
        const t = seoTitle(it, k, room(it)).toLowerCase();
        byTitle.set(t, [...(byTitle.get(t) || []), it.id]);
      }
    const clash = [...byTitle.values()].filter((ids) => ids.length > 1).flat();
    if (!clash.length) break;
    clash.forEach((id) => {
      TITLE_ROOM[id] = Math.min((TITLE_ROOM[id] || 0) + 1, TITLE_ROOMS.length - 1);
    });
  }
}
/** Title, description, lastmod and schema.org of an item page (SEO audit 2026-12-07: 97 descriptions repeated the
 *  title, 207 were cut inside their source). */
export function itemMeta(it, k) {
  const kind = KIND_WORDS_OF[k];
  const newer = entries[SUPERSEDED_BY[it.id]];
  // "Superseded: " takes its room from the tail, never from the statement
  const title =
    (newer ? "Superseded: " : "") + seoTitle(it, kind, TITLE_ROOMS[TITLE_ROOM[it.id] || 0] - (newer ? 12 : 0));
  const description = newer ? supersededDesc(it, k, newer) : itemDesc(it, k, DISTINCT_DESC.has(it.id));
  const path = itemUrl(it.id);
  const date = itemDate(it);
  const cites = (it.citations || []).filter((c) => refs[c.ref]);
  const works = [...new Map(cites.map((c) => [c.ref, refs[c.ref]])).values()];
  // where the claim first appeared: the citation marked original, else the oldest work cited
  const first = refs[cites.find((c) => c.role === "original")?.ref] || [...works].sort((x, y) => x.year - y.year)[0];
  // each work once in the page's graph, the claim and the page pointing to it by @id (the same nodes /refs/ defines)
  const ref = (w) => ({ "@id": workLd(w)["@id"] });
  const claim = {
    "@type": "Claim",
    name: descText(metaText(it.title)),
    ...(it.group_tex ? { alternateName: asciiTex(it.group_tex) } : {}),
    text: ldText(it.statement || it.title),
    ...(first ? { firstAppearance: ref(first) } : {}),
    ...(works.length ? { appearance: works.map(ref) } : {}),
  };
  const atlasDs = atlasDatasetRef(it.atlas);
  // a table is a dataset in its own right: what it holds is its source's, so it is based on that source
  const file = download(`/data${path.replace(/\/$/, "")}.json`, `${metaText(it.title)}: values and sources`);
  const table =
    k === "table"
      ? {
          "@type": "Dataset",
          "@id": `${ORIGIN}${path}#table`,
          name: descText(metaText(it.title)),
          url: `${ORIGIN}${path}`,
          description: descText(description),
          license: CC_BY,
          isAccessibleForFree: true,
          inLanguage: "en",
          creator: creatorsRef(),
          isPartOf: atlasDs,
          ...datasetVersion(date),
          keywords: ["homotopy groups", plainLabel(atlases[it.atlas].label), "table"],
          ...(file ? { distribution: [file] } : {}),
          ...(works.length ? { isBasedOn: works.map(ref) } : {}),
        }
      : null;
  const webPage = {
    "@type": "WebPage",
    "@id": `${ORIGIN}${path}`,
    url: `${ORIGIN}${path}`,
    name: descText(title),
    description: descText(description),
    inLanguage: "en",
    isPartOf: [siteRef(), atlasDs],
    dateModified: date,
    author: personRef(),
    license: CC_BY,
    ...(works.length ? { citation: works.map(ref) } : {}),
    mainEntity: table ? { "@id": table["@id"] } : claim,
  };
  return {
    title,
    lastmod: date,
    description,
    ...(newer ? { noindex: "follow" } : {}),
    ld: {
      "@graph": [
        webPage,
        ...(table ? [table] : []),
        ...works.map(workLd),
        breadcrumbs([
          ["Atlases", "/"],
          [atlasHead(it.atlas), atlasCanon(it.atlas)],
          [itemTitle(it), null],
        ]),
      ],
    },
  };
}
// The item's id is printed with it (UX review 2026-12-06): the label to quote, as atlas.json and the Lean names use it.
export const crumb = (it, kind) =>
  crumbsNav(
    '<a href="/">Atlases</a>',
    `<a href="${atlasPath(it.atlas)}">${atlasTag(it.atlas, it.id)}</a>`,
    `${kind} <code class="item-id" title="Id of this ${kind} in atlas.json">${esc(it.id)}</code>`,
  );
// ... and the item's last change, the date its page gives search engines (sitemap lastmod, dateModified)
export const verifNote = (it) =>
  (it.verification.note ? `<dt>Verification note</dt><dd>${inline(it.verification.note, it.id)}</dd>` : "") +
  `<dt>Last changed</dt><dd><time datetime="${esc(itemDate(it))}">${esc(itemDate(it))}</time></dd>`;
