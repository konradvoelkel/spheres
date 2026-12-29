// The group pages: one per classical sphere, one per stable stem (SEO audit 2026-12-07).
import { esc, tex } from "../../lib/md.mjs";
import {
  absorbed,
  cellValues,
  combinedBound,
  fitList,
  knownKind,
  ordinal,
  sphereWords,
  subNum,
  supNum,
  thinPage,
} from "../../lib/groups.mjs";
import { atlases, B, entries, GS, GU, mapRules, NOTES, refs, rules, SUPERSEDED_BY, V } from "../bundle.mjs";
import { newest } from "../dates.mjs";
import { plainLabel, plural } from "../text.mjs";
import {
  atlasPath,
  atlasTag,
  atlasWords,
  baseLabel,
  cellUrl,
  crumbsNav,
  itemLink,
  itemUrl,
  kindOf,
  leanHref,
  pageUrl,
  shortRef,
  titleHtml,
} from "../links.mjs";
import { REPO } from "../config.mjs";
import { byModel, groupBadges, itemBadge, statusPhrase, verifBadge } from "../badges.mjs";
import { citeInline, citeRole, locatorHtml, SRC_SKIP } from "../sources.mjs";
import { locMark } from "../console.mjs";
import { noteBody, sameIdx, whyHtml } from "../notes.mjs";
import { allItems } from "../templates.mjs";
import {
  atlasCanon,
  atlasHead,
  BASE_LOC,
  SPHERE_CELLS,
  SPHERE_NS,
  sphereUrl,
  STEM_CELLS,
  STEM_ENTRIES,
  STEM_PAGE,
  stemUrl,
} from "../group-index.mjs";
import { bornHtml, elementsDate, elementsHtml, sphereElementsHtml } from "../elements.mjs";
import { spheresLine } from "../homotopy-spheres.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page } from "../frame.mjs";
import { leanOf, ownValue } from "../grid-data.mjs";
import { alsoWritten, boundsHtml } from "../item-parts.mjs";
import { entryName, newestDate, overBase, valueStmt } from "../item-search.mjs";
import { countOf } from "../lean-blocks.mjs";
import { className, EXT, inStem, LARGE, LAST_STEM, powerOf2, RANGES, rangeText, stemLength } from "../ext.mjs";
import { LEAN_TO, leanVerified } from "../../lib/ext.mjs";

// Plain HTML, no script: a table with one row per value, its status and its source, and the sources in full below it.
/** The item a value comes from: a value carried along a map rule names the item it was carried from. */
const valueItem = (cand) =>
  cand.origin === "transport" && cand.root && kindOf(cand.root)[1] ? cand.root : cand.origin_id;
const citeShort = (c) => `${esc(shortRef(refs[c.ref]))}${c.locator ? `, ${locatorHtml(c.locator, c.ref)}` : ""}`;
/**
 * A value's source on one line, with its locator where the data fixes it: the cell's own citations; else the item's
 * first citation (an entry, a family and a rule are about every cell they give); for a table, whose citations may each
 * cover a part of it, the one it was transcribed from, if it is just one, else its works (the locators are in the
 * Sources list below, which the line links). `used` collects the items for that list.
 */
function valueSource(cand, used) {
  if (cand.citations?.length) return citeInline(cand.citations, cand.origin_id);
  const id = valueItem(cand);
  const [kind, it] = kindOf(id);
  if (!it) return itemLink(id);
  used.add(id);
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const main = cits.filter((c) => !SRC_SKIP.has(c.role));
  const tr = cits.filter((c) => c.role === "transcribed_from");
  const one = kind !== "table" ? main[0] || cits[0] : cits.length === 1 ? cits[0] : tr.length === 1 ? tr[0] : null;
  const text = one
    ? citeShort(one)
    : [...new Set((main.length ? main : cits).map((c) => shortRef(refs[c.ref])))].slice(0, 3).map(esc).join("; ");
  const via =
    cand.origin === "transport" && id !== cand.origin_id
      ? ` <span class="legend">(carried along ${itemLink(cand.origin_id)})</span>`
      : "";
  return `<a href="#src-${esc(id)}">${text || "no citation"}</a>${via}`;
}
/** "contains ℤ/1365 = ℤ/3 ⊕ ℤ/5 ⊕ ℤ/7 ⊕ ℤ/13 (the bounds of 4 results together)" (audit B2); the results are in Sources. */
const combinedHtml = (cb, where, listed) =>
  `contains ${tex(cb.latex, false, where)} = ${tex(cb.parts, false, where)} ` +
  `<span class="legend">(the bounds of ${cb.by.length} results together${listed ? ", see Sources" : ""})</span>`;
/** The value as HTML: open values say "unknown" and what is known; a localized one says which localization it is. c, used:
 *  the cell, to combine the bounds of its open values (combinedBound), and the page's Sources, to list their results. */
function groupValueHtml(v, where, c = null, used = null) {
  const { x, cand } = v;
  const unknown = x.status === "open_unknown" && x.plain.trim() === "?";
  let h = unknown ? "unknown" : tex(x.latex, false, where);
  const cb = c && v.key === "Z" ? combinedBound(c, v.base) : null;
  if (cb && used) for (const id of cb.by) if (allItems[id]) used.add(id);
  const b = absorbed(cand.bounds, cb) || {};
  const extra = cb ? [combinedHtml(cb, where, !!used)] : [];
  if (b.nonzero || b.contains?.length || b.surjects_onto?.length || b.order || extra.length)
    h += `; ${boundsHtml(b, cand.origin_id, false, extra)}`;
  const lm = locMark(v.loc);
  if (lm)
    h =
      `<span class="legend" title="${esc(lm.w)}">` +
      (lm.k === "completion"
        ? `${lm.at}-complete (${lm.m})`
        : lm.k === "rationalization"
          ? "rationally (⊗ ℚ)"
          : "characteristic inverted") +
      `:</span> ${h}`;
  return h;
}

// The same stem over ℂ, over ℝ and with an action of C₂, by weight: [atlas, base, heading].
const THEORIES = [
  ["motivic_stable", "C", "Over ℂ"],
  ["motivic_stable", "R", "Over ℝ"],
  ["c2_stable", "C2", "C₂-equivariant"],
].filter(([aid]) => atlases[aid]);
const theoryCells = new Map();
for (const aid of new Set(THEORIES.map(([aid]) => aid)))
  for (const pg of atlases[aid].pages)
    for (const c of pg.cells) theoryCells.set(`${aid} ${c.source.s} ${c.source.w}`, { ...c, page: pg.key });
const lastWeight = (aid) => Math.max(...atlases[aid].pages.flatMap((pg) => pg.cells.map((c) => c.source.w)));
const THEORY_WEIGHTS = [...new Set(THEORIES.map(([aid]) => aid))].map((aid) => [aid, lastWeight(aid)]);
/** One row per weight from 0 to the stem, neighbours with the same three entries in one row. Empty where no group is known. */
function otherTheoriesHtml(k) {
  const rows = [];
  for (let w = 0; w <= k; w++) {
    const cells = THEORIES.map(([aid, base]) => {
      const c = theoryCells.get(`${aid} ${k} ${w}`);
      const v = c && cellValues(c, [base], BASE_LOC)[0];
      if (!v || v.x.status === "open_unknown" || v.key === "Q") return null;
      return { html: groupValueHtml(v, `stem page ${aid}`, c), url: cellUrl(aid, c.page, c.target || {}, c.source) };
    });
    if (cells.every((x) => !x)) continue;
    const same = cells.map((x) => x?.html ?? "").join("|");
    const last = rows.at(-1);
    if (last && last.same === same && last.to === w - 1) last.to = w;
    else rows.push({ from: w, to: w, same, cells });
  }
  if (!rows.length) return "";
  const value = (x) =>
    !x
      ? '<td class="legend">not in the atlas</td>'
      : `<td>${x.html.includes("<a ") ? x.html : `<a href="${x.url}">${x.html}</a>`}</td>`;
  return (
    `<h2 id="other-theories">Stem ${k} in other theories</h2><p>There a sphere has a weight beside its dimension: over a field it counts the ` +
    "circles G<sub>m</sub>, with an action of C<sub>2</sub> the coordinates that change their sign. " +
    `Over ℂ and in weight 0 stands the classical stem (<a href="${itemUrl("levine_weight_zero")}">Levine</a>). A value links its cell in the grid; ` +
    "for several weights in one row it is the first." +
    (THEORY_WEIGHTS.some(([, w]) => w < k)
      ? ` The grids end at weight ${THEORY_WEIGHTS.map(([aid, w]) => `${w} (${atlasTag(aid)})`).join(" and ")}.`
      : "") +
    "</p>\n" +
    '<div class="tablewrap"><table class="groups"><thead><tr><th scope="col">Weight</th>' +
    THEORIES.map(([aid, , head]) => `<th scope="col"><a href="${atlasPath(aid)}">${head}</a></th>`).join("") +
    "</tr></thead><tbody>" +
    rows
      .map(
        (x) =>
          `<tr><th scope="row">${x.from === x.to ? x.from : `${x.from} to ${x.to}`}</th>${x.cells.map(value).join("")}</tr>`,
      )
      .join("") +
    "</tbody></table></div>\n"
  );
}
// The v₁-periodic part of a stem at p is the target of the unit map to the K(1)-local sphere, which is onto and splits for k ≥ 2
// (SPEC §2.8; Konrad, 2026-12-27: on the pages of the stems). Prime -> degree -> cell; the row of the prime p is e = 100 + p.
const PERIODIC = new Map(
  [2, 3, 5, 7].map((p) => [
    p,
    new Map(
      atlases.classical_spectra.pages
        .flatMap((pg) => pg.cells)
        .filter((c) => c.target.e === 100 + p)
        .map((c) => [c.source.k, c]),
    ),
  ]),
);
/** Empty for k < 2, where the map is not onto at 2, and where the atlas does not have all four groups. */
function periodicHtml(k) {
  if (k < 2) return "";
  const found = [...PERIODIC].map(([p, cells]) => {
    const c = cells.get(k);
    const v = c && cellValues(c, atlases.classical_spectra.bases, BASE_LOC)[0];
    return v && { p, v, url: cellUrl("classical_spectra", null, c.target, c.source) };
  });
  if (found.some((x) => !x)) return "";
  const P = `π<sub>${k}</sub><sup>s</sup>`;
  const parts = found.filter(({ v }) => v.x.plain !== "0");
  const target = `<a href="${atlasPath("classical_spectra")}">K(1)-local sphere</a>`;
  const text = parts.length
    ? `${parts
        .map(
          ({ p, v, url }) =>
            `<a href="${url}">${groupValueHtml(v, "stem page v₁")}</a> at ${p} (<a href="${itemUrl(`unit_k1_${p}_onto`)}">why</a>)`,
        )
        .join(
          ", ",
        )}. This is a direct summand of ${P}, which the unit map sends isomorphically to the homotopy of the ${target}: ` +
      `${k % 8 === 2 ? `the element ημ<sub>${k - 1}</sub>` : `the image of J${k % 8 === 1 ? ` and the element μ<sub>${k}</sub>` : ""}`}. ` +
      `${parts.length < 4 ? "At the others of the primes 2, 3, 5 and 7 it is 0. " : ""}`
    : `At the primes 2, 3, 5 and 7 it is 0: the unit map to the ${target} sends all of ${P} to 0. `;
  return `<h2 id="v1-periodic">The v₁-periodic part</h2><p>${text}Larger primes are not in the atlas of spectra.</p>\n`;
}
/** The normal case, which the text above a sphere's table says once: proved in the literature, the citation checked by Claude. */
const isNormal = (v, it) =>
  v.x.status === "proved" &&
  !ownValue(v.cand) &&
  v.x.verification === "citation_checked" &&
  it?.verification?.level === "citation_checked" &&
  byModel(it.verification);
const NORMAL_NOTE =
  "<p>✓ means: the value is proved in the literature, and Claude, an AI model, has read the cited statement. Every other status is " +
  "written out. No expert has checked the values.</p>\n";
/** Status, verification (as the item has it, so that its date and checker show), proved in Lean for this very value.
 *  `short`: the normal case as ✓. */
function groupStatusHtml(a, c, v, short) {
  const [, it] = kindOf(valueItem(v.cand));
  // without the note, which the Sources list below carries once per result (a row each made a sphere's page 200 kB)
  const vf =
    it?.verification?.level === v.x.verification ? { ...it.verification, note: "" } : { level: v.x.verification };
  const lq = leanOf(a, c, v.cand).lq;
  return (
    (short && isNormal(v, it)
      ? '<span title="proved in the literature, citation checked by Claude">✓</span>'
      : `${groupBadges({ status: v.x.status, value: v.cand }, ownValue(v.cand))} ${verifBadge(vf)}`) +
    (lq
      ? ` <a class="badge lean_proved" href="${leanHref(v.cand.origin_id, lq)}" title="This value's own Lean ` +
        'statement is proved, with no sorry and no axiom of its own.">proved in Lean</a>'
      : "")
  );
}
/** Rows of one group: the group cell (rowspan) on the first, then value, status, source on each. */
function groupRows(a, c, vals, lead, used, rowId, short = false) {
  const where = `group page ${a.id}`;
  if (!vals.length) return `<tr id="${rowId}">${lead(1)}<td>nothing catalogued yet</td><td></td><td></td></tr>`;
  return vals
    .map(
      (v, j) =>
        `<tr${j ? "" : ` id="${rowId}"`}>${j ? "" : lead(vals.length)}<td>${groupValueHtml(v, where, c, used)}</td>` +
        `<td>${groupStatusHtml(a, c, v, short)}</td><td>${valueSource(v.cand, used)}</td></tr>`,
    )
    .join("");
}
/** The Sources list: every item a value on the page comes from, with all its citations and their locators. */
function groupSources(used) {
  if (!used.size) return "";
  const lis = [...used]
    .sort()
    .map((id) => {
      const [, it] = kindOf(id);
      const cits = (it.citations || []).filter((c) => refs[c.ref]);
      return `<li id="src-${esc(id)}">${itemLink(id)} ${verifBadge(it.verification)}<ul>${
        cits
          .map(
            (c) =>
              `<li><a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>` +
              `${c.locator ? `, ${locatorHtml(c.locator, c.ref)}` : ""}${citeRole(c)}</li>`,
          )
          .join("") || "<li>No citation.</li>"
      }</ul></li>`;
    })
    .join("");
  return (
    '<h2 id="sources">Sources</h2><p class="legend">The results the values come from, each with its citations and ' +
    "the locator of the statement (theorem, table, page). " +
    `Open a result for its statement, its Lean statement and how to cite it.</p><ul class="cites">${lis}</ul>`
  );
}
/** The items some values come from, for the date of the page that shows them. */
const itemsOf = (vals) => vals.map((v) => kindOf(valueItem(v.cand))[1]).filter(Boolean);
const valuePlain = (v) => (v.x.status === "open_unknown" && v.x.plain.trim() === "?" ? null : plainLabel(v.x.latex));
const unverifiedMark = (v) => (v.x.verification === "unverified" ? " (unverified)" : "");
const KNOWN_WORDS = {
  integral: "known integrally",
  local: "known only at some primes",
  rational: "known only rationally",
  open: "open, with what is known",
  none: "not catalogued yet",
};
const knownLine = (all) => {
  const n = countOf(all.map(knownKind));
  return Object.keys(KNOWN_WORDS)
    .filter((k) => n[k])
    .map((k) => `${n[k]} ${KNOWN_WORDS[k]}`)
    .join(", ");
};
const GRID_NOTE = (a) =>
  `<p>The same values in the <a href="${atlasPath(a.id)}">grid of the ${esc(atlasWords(a.id))} atlas</a>: each ` +
  "group above links its cell, " +
  "which also shows what the maps to the other atlases say and how to cite the cell. <a " +
  'href="/conventions/">Conventions</a> explains the indexing, the marks and the status words.</p>';
const vanishing = rules.classical_vanishing;

// The stories of a sphere (notes whose `about` names the sphere and no cell, 2026-12-10), and where the sphere goes
// under the maps.
// S⁰ has no page of its own (the grid starts at S¹): its story is shown on the page of the first sphere.
const sphereNotes = (atlas, target) =>
  NOTES.filter((n) => n.about.some((c) => c.atlas === atlas && !c.source && sameIdx(c.target, target)));
const SPHERE_LINK_WORDS = {
  complex_betti: ["Complex realization: S<sup>p,q</sup> ↦ S<sup>p</sup>", "from"],
  real_betti: ["Real realization: S<sup>p,q</sup> ↦ S<sup>p−q</sup>", "from"],
  c2_betti: ["C₂-realization: the motivic sphere S<sup>p,q</sup> gives the C₂-sphere S<sup>p,q</sup>", "from"],
  fixed_points: ["Fixed points: S<sup>p,q</sup> ↦ S<sup>p−q</sup>", "from"],
  underlying: ["Underlying space: S<sup>p,q</sup> ↦ S<sup>p</sup>", "from"],
};
const sphereLabel = (aid, key) => {
  const pg = atlases[aid].pages.find((p) => p.key === key);
  const t = pg?.target || {};
  return "p" in t ? `S<sup>${t.p},${t.q}</sup>` : `S<sup>${t.n}</sup>`;
};
/** "In the other atlases" of a sphere: the spheres that map to it (links by the maps of the atlas) and where it
 *  goes, as a list. */
function sphereLinksHtml(aid, key) {
  const rows = [];
  const incoming = {};
  for (const l of B.sphere_links || [])
    if (l.to === aid && l.to_key === key && l.from !== aid) (incoming[l.map] ??= []).push(l);
  for (const [mid, ls] of Object.entries(incoming)) {
    const m = V.maps.find((x) => x.id === mid);
    const words = SPHERE_LINK_WORDS[m.kind];
    if (!words) continue;
    rows.push(
      `<li>${words[0]}: <span class="legend">${atlasTag(m.from)}</span> ` +
        ls.map((l) => `<a href="${pageUrl(l.from, l.from_key)}">${sphereLabel(l.from, l.from_key)}</a>`).join(" · ") +
        "</li>",
    );
  }
  for (const l of (B.sphere_links || []).filter((x) => x.from === aid && x.from_key === key && x.to_key === null)) {
    const m = V.maps.find((x) => x.id === l.map);
    if (m.kind !== "stabilization") continue;
    rows.push(
      '<li>Stabilization: the stable groups of this sphere are those of the sphere spectrum, in the <a href="' +
        `${atlasPath(l.to)}">${esc(atlasWords(l.to))} atlas</a>` +
        (aid === GU.id
          ? " (π<sub>n+k</sub>(S<sup>n</sup>) → π<sub>k</sub><sup>s</sup> is an isomorphism for k &lt; n − 1)"
          : "") +
        ".</li>",
    );
  }
  return rows.length
    ? '<h2 id="other-atlases">In the other atlases</h2><p class="legend">The maps between the atlases carry this ' +
        "sphere to these spheres; the groups at each end are linked by the same maps cell by cell, in the <a " +
        `href="/maps/">atlas of maps</a>.</p><ul>${rows.join("")}</ul>`
    : "";
}
const sphereStoriesHtml = (n) => {
  const here = sphereNotes(GU.id, { n });
  const before =
    n === SPHERE_NS[0]
      ? NOTES.filter((x) => x.about.some((c) => c.atlas === GU.id && !c.source && c.target && c.target.n < n))
      : [];
  const ns = [...before, ...here];
  return ns.length
    ? `<h2 id="about-sphere">About S<sup>${n}</sup></h2>` +
        ns.map((x) => `<section class="note">${noteBody(x)}</section>`).join("")
    : "";
};

export const groupPageCounts = { sphere: 0, stem: 0, noindex: 0 };
for (const n of SPHERE_NS) {
  const a = GU;
  const used = new Set();
  const rows = SPHERE_CELLS.get(n).map((c) => ({
    c,
    i: c.source.i,
    k: c.source.i - n,
    vals: cellValues(c, a.bases, BASE_LOC),
  }));
  const thin = thinPage(rows.map((r) => r.vals));
  const S = `S${supNum(n)}`;
  const kMax = rows.at(-1).k;
  const lead = (r) => (span) =>
    `<th scope="row"${span > 1 ? ` rowspan="${span}"` : ""}>${r.k}</th><td${span > 1 ? ` rowspan="${span}"` : ""}>` +
    `<a href="${cellUrl(a.id, null, r.c.target, r.c.source)}">π<sub>${r.i}</sub>(S<sup>${n}</sup>)</a>` +
    (r.k <= n - 2 && stemUrl(r.k)
      ? `<br><span class="legend">stable: <a href="${stemUrl(r.k)}">π<sub>${r.k}</sub><sup>s</sup></a></span>`
      : "") +
    "</td>";
  const body_rows = rows.map((r) => groupRows(a, r.c, r.vals, lead(r), used, `pi-${r.i}`, true)).join("\n");
  const known = rows.filter((r) => knownKind(r.vals) === "integral").map((r) => [r, r.vals[0]]);
  const said = known.slice(0, 5).map(([r, v]) => `π${subNum(r.i)}(${S}) = ${valuePlain(v)}${unverifiedMark(v)}`);
  const zero =
    vanishing && n > 1 ? `<a href="${itemUrl(vanishing.id)}">π<sub>i</sub>(${S}) = 0 for i &lt; ${n}</a>` : "";
  const lede =
    (said.length ? `${esc(said.join(", "))}${zero ? `, and ${zero}` : ""}. ` : zero ? `${zero}. ` : "") +
    `Below, every group π<sub>${n}+k</sub>(${S}) the atlas has, for k = 0 to ${kMax}: its value, its status and ` +
    "its source, down to the theorem or table.";
  const desc = fitList(
    `Homotopy groups of ${sphereWords(n)}: `,
    known.map(([r, v]) => `π${subNum(r.i)}(${S}) = ${valuePlain(v)}`),
    `${known.length ? "" : "what is known of each group"}; each with status and source.`,
    160,
  );
  const sTitle = `π_{${n}+k}(${S}): homotopy groups of ${sphereWords(n)}`;
  const sDesc = desc.length >= 50 ? desc : `${desc} The ${esc(atlasWords(a.id))} atlas.`;
  const changed = newest(
    newestDate(itemsOf(rows.flatMap((r) => r.vals))),
    elementsDate((e) => e.target?.n === n),
  );
  page(sphereUrl(n), {
    title: sTitle,
    description: sDesc,
    lastmod: changed,
    noindex: thin,
    ld: pageGraph({
      path: sphereUrl(n),
      title: sTitle,
      description: sDesc,
      modified: changed,
      atlas: a.id,
      trail: [
        ["Atlases", "/"],
        [atlasHead(a.id), atlasCanon(a.id)],
        [`Homotopy groups of ${S}`, null],
      ],
      about: {
        "@type": "Thing",
        name: `homotopy groups of ${sphereWords(n)}`,
        alternateName: [`pi_{${n}+k}(S^${n})`, `pi_k(S^${n})`],
      },
    }),
    body:
      crumbsNav('<a href="/">Atlases</a>', `<a href="${atlasPath(a.id)}">${atlasTag(a.id)}</a>`, "by sphere") +
      "\n" +
      `<h1>π<sub>${n}+k</sub>(S<sup>${n}</sup>): homotopy groups of ${sphereWords(n)}</h1>\n` +
      `<p class="lede">${lede}</p>\n` +
      `${alsoWritten(`pi_{${n}+k}(S^${n})`)}\n` +
      `${sphereStoriesHtml(n)}\n` +
      `<p>Of these ${rows.length} groups: ${esc(knownLine(rows.map((r) => r.vals)))}.` +
      (thin ? " Nothing is catalogued for this sphere beyond the vanishing range yet." : "") +
      "</p>\n" +
      NORMAL_NOTE +
      `<div class="tablewrap"><table class="groups values"><caption class="legend">k: the stem, i = ${n} + k. A value ` +
      "marked p-complete is the group after completion at p (for a finite group its p-primary part), not the group " +
      "itself. Each group links its cell in the grid.</caption>\n" +
      '<thead><tr><th scope="col">k</th><th scope="col">Group</th><th scope="col">Value</th>' +
      '<th scope="col">Status</th><th scope="col">Source</th></tr></thead><tbody>\n' +
      `${body_rows}\n` +
      "</tbody></table></div>\n" +
      sphereElementsHtml(n) +
      `${groupSources(used)}\n` +
      `${GRID_NOTE(a)}\n` +
      `${sphereLinksHtml(a.id, String(n))}\n` +
      "<p>Other spheres: " +
      SPHERE_NS.map((m) =>
        m === n ? `<strong>S<sup>${m}</sup></strong>` : `<a href="${sphereUrl(m)}">S<sup>${m}</sup></a>`,
      ).join(" · ") +
      "</p>",
  });
  groupPageCounts.sphere++;
  if (thin) groupPageCounts.noindex++;
}

/** What Lean has checked of the classes `cs` of stem `k`, and that this does not prove the group (Konrad, 2026-12-23). */
function leanClasses(k, cs, proved) {
  const inRange = cs.filter(leanVerified).length;
  if (k > LEAN_TO || (cs.length && !inRange)) return "";
  const theorem = "lean/AtlasOfSpheres/Theory/Steenrod/MotivicBitExtMore.lean";
  const range = `stem + filtration ≤ ${LEAN_TO}`;
  const what =
    k === 0
      ? `one class in each filtration up to ${LEAN_TO}`
      : !cs.length
        ? `that stem ${k} has no class with ${range}`
        : inRange === cs.length
          ? `that stem ${k} has exactly ${plural(inRange, "class", "classes")} with ${range}`
          : `how many classes there are in each filtration with ${range}, here ${inRange} of the ${cs.length}`;
  return (
    `<p><span class="lean-mark">Lean</span> has checked ${what}` +
    (REPO ? ` (<a href="${REPO}/blob/${B.version.commit}/${theorem}">the theorem</a>)` : "") +
    ". That is a statement about Ext and does not prove the group: the spectral sequence that leads from Ext to " +
    `π<sub>${k}</sub><sup>s</sup> is not in Lean.` +
    (proved ? " The proof of the group in Lean takes another way." : "") +
    "</p>\n"
  );
}

const LISTED = 16; // the most classes a stem page lists itself
/** What the E₂ page says about a stem (SPEC §6.1): its classes, the bound, and how much of it the group fills. */
function adamsHtml(k, proved) {
  const large = LARGE.stems.get(k);
  if (k > LAST_STEM && !large) return "";
  const cs = inStem(EXT.classical, k);
  const P = `π<sub>${k}</sub><sup>s</sup>`;
  const list = cs.map((c) => `<a href="${EXT.classical.path}#${c.id}">${className(c)}</a>`).join(", ");
  const n = stemLength(k);
  let text;
  if (k === 0)
    text = `The classes of stem 0 are the powers of h₀, a tower without end: it stands for the 2-completion ℤ₂ of ${P} = ℤ.`;
  else if (k > LAST_STEM || cs.length > LISTED)
    return (
      `<h2 id="adams">On the Adams E₂ page</h2><p>Stem ${k} has ${large.e2 === 1 ? "one class" : `${large.e2} classes`}` +
      (large.e3 < large.e2
        ? `, and ${large.e3 === 1 ? "one is" : `${large.e3} are`} left after the differentials d₂`
        : "") +
      (large.bound < large.e3
        ? `. With the longer differentials that the published data force, the 2-primary part of ${P} has at most ` +
          `${powerOf2(large.bound)} elements: <a href="${LARGE.path}#bounds">concluded here</a>`
        : `. So the 2-primary part of ${P} has at most ${powerOf2(large.bound)} elements`) +
      (n === null && RANGES.has(k)
        ? `. The published dataset of Lin, Wang and Xu says more: it has <strong>${rangeText(k)}</strong>, <a href="${LARGE.path}#ranges">by the atlas’s count</a>`
        : "") +
      (n === null ? "" : n === large.bound ? ", and it has exactly that many" : `; it has ${powerOf2(n)}`) +
      `. ${k > LAST_STEM ? `<a href="${LARGE.path}#stem-${k}">The large table</a>` : `<a href="${EXT.classical.path}#stem-${k}">The classes with their names</a>`} · <a href="/ext/">how the groups are computed</a> · <a href="/ext/explainer/#bound">${n === null ? "why a bound and no group" : "why a count of classes is only a bound"}</a></p>\n`
    );
  else if (!cs.length) text = `There is no class in stem ${k}, so ${P} has no 2-torsion.`;
  else
    text =
      `Stem ${k} has ${cs.length === 1 ? "one class" : `${cs.length} classes`}: ${list}. So the 2-primary part of ${P} has at most ` +
      `${powerOf2(cs.length)} elements` +
      (n === null
        ? "."
        : n === cs.length
          ? ", and it has exactly that many: every class survives."
          : `. It has ${powerOf2(n)}: ${cs.length - n === 1 ? "one class does" : `${cs.length - n} classes do`} not survive the ` +
            "differentials.");
  return (
    `<h2 id="adams">On the Adams E₂ page</h2><p>${text} <a href="${EXT.classical.path}#chart">The chart</a> · ` +
    '<a href="/ext/">how the groups are computed</a> · <a href="/ext/explainer/">in plain words</a></p>\n' +
    leanClasses(k, cs, proved)
  );
}

/** The entries about a stem, as a list: the current ones first (integral, then at a prime), then the superseded ones,
 *  each with what it states, its status and, if superseded, the entry that replaces it. */
function stemEntriesHtml(k) {
  const es = [...(STEM_ENTRIES.get(k) || [])].sort(
    (x, y) =>
      !!SUPERSEDED_BY[x.id] - !!SUPERSEDED_BY[y.id] ||
      GS.bases.indexOf(x.base.id) - GS.bases.indexOf(y.base.id) ||
      x.id.localeCompare(y.id),
  );
  if (!es.length) return "";
  const li = (e) => {
    const st = valueStmt(e, overBase(e));
    const sup = SUPERSEDED_BY[e.id];
    return (
      `<li><a href="${itemUrl(e.id)}">${titleHtml(e)}</a>${st ? `: ${esc(st)}` : ""} <span class="legend">(` +
      `${baseLabel(e.base.id)})</span> ${itemBadge(e)}` +
      (sup
        ? ` <span class="badge superseded-badge">superseded</span> by <a href="${itemUrl(sup)}">` +
          `${entryName(entries[sup])}</a>`
        : "") +
      "</li>"
    );
  };
  return (
    `<h2 id="entries">Entries about this stem</h2><p>The atlas's own ` +
    (es.length === 1 ? "entry" : `${es.length} entries`) +
    ` for π<sub>${k}</sub><sup>s</sup>, each with its statement, citations and Lean statement; a superseded one is ` +
    `kept with a pointer to the entry that replaces it.</p><ul class="stem-entries">${es.map(li).join("")}</ul>`
  );
}
for (const [k, c] of STEM_CELLS) {
  const a = GS;
  const used = new Set();
  const vals = cellValues(c, a.bases, BASE_LOC);
  const thin = thinPage([vals]);
  const P = `π${subNum(k)}ˢ`;
  const z = vals.find((v) => v.key === "Z" && v.x.status === "proved");
  const lead = (span) =>
    `<td${span > 1 ? ` rowspan="${span}"` : ""}><a href="${cellUrl(a.id, null, c.target || {}, c.source)}">π<sub>` +
    `${k}</sub><sup>s</sup></a></td>`;
  const table = groupRows(a, c, vals, lead, used, `pi-s-${k}`);
  // the unstable groups of this stem, up to the first sphere in the stable range (Freudenthal: n ≥ k + 2)
  const unstable = GU
    ? SPHERE_NS.filter((n) => n <= k + 2)
        .map((n) => [n, (SPHERE_CELLS.get(n) || []).find((x) => x.source.i - n === k)])
        .filter(([, x]) => x)
    : [];
  const uRows = unstable
    .map(([n, x]) => {
      const v = cellValues(x, GU.bases, BASE_LOC)[0];
      return (
        `<tr><th scope="row">${n}</th><td><a href="${sphereUrl(n)}#pi-${n + k}">π<sub>${n + k}</sub>(S<sup>${n}` +
        "</sup>)</a></td><td>" +
        (v ? groupValueHtml(v, `group page ${GU.id}`, x) : "nothing catalogued yet") +
        "</td>" +
        `<td>${v ? groupStatusHtml(GU, x, v) : ""}</td></tr>`
      );
    })
    .join("");
  const freud = mapRules.freudenthal_iso;
  const stable =
    `${P} = π<sub>n+${k}</sub>(S<sup>n</sup>) for every n ≥ ${k + 2}` +
    (freud ? ` (<a href="${itemUrl(freud.id)}">Freudenthal suspension</a>)` : "");
  const srcText = (v) => {
    const [, it] = kindOf(valueItem(v.cand));
    const c0 = (v.cand.citations || it?.citations || []).find((x) => refs[x.ref]);
    return c0 ? shortRef(refs[c0.ref]) : "";
  };
  const lede = z
    ? `${esc(`${P} = ${valuePlain(z)}`)}${esc(unverifiedMark(z))}: the ${ordinal(k)} stable homotopy group of ` +
      `spheres, ${statusPhrase(z.x.status, ownValue(z.cand))}${srcText(z) ? ` (${esc(srcText(z))})` : ""}; ${stable}.`
    : `The atlas does not have ${esc(P)}, the ${ordinal(k)} stable homotopy group of spheres, as an integral ` +
      `group; below is what it has${vals.length ? "" : ": nothing yet"}. ${stable}.`;
  const parts = vals.map((v) => {
    const p = valuePlain(v);
    const lm = locMark(v.loc);
    return lm
      ? (lm.k === "completion" ? (lm.eta ? `(${lm.at},η)-complete` : `${lm.at}-complete`) : "rationally") +
          ` ${p ?? "unknown"}`
      : p
        ? `integrally ${p}${unverifiedMark(v)} (${statusPhrase(v.x.status, ownValue(v.cand))})`
        : "not known integrally";
  });
  const descZ =
    z &&
    `${P} = ${valuePlain(z)}${unverifiedMark(z)}, the ${ordinal(k)} stable homotopy group of spheres: ` +
      `${statusPhrase(z.x.status, ownValue(z.cand))}${srcText(z) ? ` (${srcText(z)})` : ""}.`;
  const descTail = " With its status, its source and the unstable groups of the stem.";
  const desc = z
    ? descZ.length + descTail.length <= 160
      ? descZ + descTail
      : descZ
    : fitList(
        `${P}, the ${ordinal(k)} stable homotopy group of spheres: `,
        parts.length ? parts : ["nothing catalogued yet"],
        "; each with status and source.",
        160,
      );
  // the value where the group is known, and the two names people search for; the shortest where the value is long
  const value = z ? `${P} = ${valuePlain(z)}${unverifiedMark(z)}` : P;
  const name = `${ordinal(k)} stable homotopy group of spheres`;
  const stTitles = [`${value}: ${name} (${k}-stem)`, `${value}: ${name}`, `${value} (${k}-stem)`];
  const stTitle = stTitles.find((t) => t.length <= 70) ?? stTitles.at(-1);
  const shown = [...vals, ...unstable.flatMap(([, x]) => cellValues(x, GU.bases, BASE_LOC).slice(0, 1))];
  const changed = newest(
    newestDate([...itemsOf(shown), ...(STEM_ENTRIES.get(k) || [])]),
    elementsDate((e) => !e.target && e.source.k === k),
  );
  page(STEM_PAGE.get(k), {
    title: stTitle,
    description: desc,
    lastmod: changed,
    noindex: thin,
    ld: pageGraph({
      path: STEM_PAGE.get(k),
      title: stTitle,
      description: desc,
      modified: changed,
      atlas: a.id,
      trail: [
        ["Atlases", "/"],
        [atlasHead(a.id), atlasCanon(a.id)],
        [`${P}, the ${ordinal(k)} stable stem`, null],
      ],
      about: {
        "@type": "Thing",
        name: `the ${ordinal(k)} stable homotopy group of spheres`,
        alternateName: [`pi_${k}^s`, `pi^s_{${k}}`, `${k}-stem`],
      },
    }),
    body:
      crumbsNav('<a href="/">Atlases</a>', `<a href="${atlasPath(a.id)}">${atlasTag(a.id)}</a>`, "by stem") +
      "\n" +
      `<h1>π<sub>${k}</sub><sup>s</sup>: the ${ordinal(k)} stable homotopy group of spheres</h1>\n` +
      `<p class="lede">${lede}</p>\n` +
      alsoWritten(`pi_${k}^s`, `pi^s_{${k}}`, `${k}-stem`) +
      "\n" +
      '<div class="tablewrap"><table class="groups values"><caption class="legend">A value marked p-complete is the group ' +
      "after completion at p (for a finite group its p-primary part), not the group itself. The group links its " +
      "cell in the grid.</caption>\n" +
      '<thead><tr><th scope="col">Group</th><th scope="col">Value</th><th scope="col">Status</th>' +
      '<th scope="col">Source</th></tr></thead><tbody>\n' +
      `${table}\n` +
      "</tbody></table></div>\n" +
      `${elementsHtml(k)}${whyHtml(a.id, c.source)}${stemEntriesHtml(k)}\n${adamsHtml(
        k,
        vals.some((v) => leanOf(a, c, v.cand).lq),
      )}` +
      periodicHtml(k) +
      spheresLine(k) +
      otherTheoriesHtml(k) +
      (uRows
        ? `<h2 id="unstable">The unstable groups of stem ${k}</h2><p>π<sub>n+${k}</sub>(S<sup>n</sup>) on the ` +
          "spheres the classical unstable atlas has, up to the stable range; each links its row on the sphere's " +
          "page, with the source.</p>\n" +
          // a zero stem has no section of generators; the elements that are born and die there stand here
          (elementsHtml(k) ? "" : bornHtml(k)) +
          '<div class="tablewrap"><table class="groups"><thead><tr><th scope="col">n</th>' +
          '<th scope="col">Group</th><th scope="col">Value</th><th scope="col">Status</th></tr></thead>' +
          `<tbody>${uRows}</tbody></table></div>`
        : "") +
      "\n" +
      `${groupSources(used)}\n` +
      `${GRID_NOTE(a)}\n` +
      "<p>Neighbouring stems: " +
      [k - 1, k + 1]
        .filter((j) => stemUrl(j))
        .map((j) => `<a href="${stemUrl(j)}">π<sub>${j}</sub><sup>s</sup></a>`)
        .join(" · ") +
      ` · <a href="${atlasPath(a.id)}#by-stem">all stems</a>` +
      `${k >= 84 && k <= 95 ? ' · <a href="/first-unknown-stable-stem/">the first unknown stem</a>' : ""}</p>`,
  });
  groupPageCounts.stem++;
  if (thin) groupPageCounts.noindex++;
}
