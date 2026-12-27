// Item pages: entries, families, tables and rules, the answer first (SEO audit 2026-12-07, second round).
import { generatorsLine, lieGroupLine } from "../elements.mjs";
import { leanAnchor, leanDefAnchor, proofLabel, proofShort } from "../../lib/lean.mjs";
import { esc, inline, tex } from "../../lib/md.mjs";
import { templateTex } from "../../lib/raw-formula.mjs";
import { runs } from "../../lib/runs.mjs";
import { asciiTex } from "../../lib/groups.mjs";
import { isSphereAtlas, isSpectra } from "../../lib/signs.mjs";
import { ORIGIN } from "../config.mjs";
import { atlases, B, bases, BOUND_ONLY, cellId, LEAN_BY, LEAN_PAGE, maps, refs } from "../bundle.mjs";
import { cap, clip, descText, fmtN, metaText, plainLabel, plural } from "../text.mjs";
import {
  atlasPath,
  atlasTag,
  homotopyGroups,
  baseLabel,
  cellUrl,
  crumbsNav,
  itemUrl,
  leanHref,
  leanPageUrl,
  pageUrl,
  shortRef,
  titleHtml,
} from "../links.mjs";
import {
  afterParen,
  isOwn,
  itemBadge,
  leanBadge,
  levelBadge,
  PROP_LABEL,
  settledWords,
  statusBadge,
  verifBadge,
} from "../badges.mjs";
import { citeInline, citeList, locatorHtml, SRC_SKIP, techList, uncheckedNote } from "../sources.mjs";
import { locMark } from "../console.mjs";
import { actions } from "../contribute.mjs";
import { sameIdx, splitFirstSentence } from "../notes.mjs";
import { linksHtml } from "../cell-links.mjs";
import { atlasCanon, atlasHead } from "../group-index.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page } from "../frame.mjs";
import { citeBox } from "../citation.mjs";
import { minus } from "../about-values.mjs";
import { coordsOf } from "../grid-data.mjs";
import { alsoWritten, baseFacts, boundsHtml, itemTitle, relatedList, valueBlock } from "../item-parts.mjs";
import { crumb, itemDate, itemH1, itemMeta, LOC_WORD, overBase, supersededBanner, verifNote } from "../item-search.mjs";
import { ADAPTER, adapterLine, GLOSSARY_PAGE, stmtBlock } from "../lean-blocks.mjs";
import { LEAN_LEGEND, leanFacts, leanSection, leanTitle, provedOf, weakerHtml } from "../efforts.mjs";

/** What the table states, in its own words, and the definitions its Lean statements use: the text that tells a table's Lean
 *  page from the others (SEO report 2026-12-09: the pages looked alike), above the facts and the code. */
function leanTableIntro(t, ss) {
  const defs = [...new Set(ss.flatMap((s) => s.uses || []))].filter((n) => ADAPTER.decls[n]).sort();
  return (
    "<h2>What the table states</h2>\n" +
    (t.statement ? statementAnswer(t).replace('href="#citations"', `href="${itemUrl(t.id)}#citations"`) : "") +
    `<p>${plural(ss.length, "statement")} in Lean, one per cell of ${titleHtml(t)}, written on mathlib and TauCeti` +
    (defs.length
      ? "; the definitions they use: " +
        defs.map((n) => `<a href="${GLOSSARY_PAGE}#${leanDefAnchor(n)}"><code>${esc(n)}</code></a>`).join(", ")
      : "") +
    ".</p>"
  );
}
function tableLeanPage(t) {
  const ss = LEAN_BY.statements[t.id];
  const nProved = provedOf(ss);
  const name = descText(metaText(t.title));
  const leanDesc = clip(
    (ss.length === 1
      ? `The one value of the table ${name} as a Lean 4 theorem: `
      : `The ${fmtN(ss.length)} values of the table ${name} as Lean 4 theorems, one each: `) +
      (nProved ? `${nProved} proved` : "none proved yet") +
      ".",
    160,
  );
  page(leanPageUrl(t.id), {
    title: leanTitle(name),
    description: leanDesc,
    lastmod: itemDate(t),
    ld: pageGraph({
      path: leanPageUrl(t.id),
      title: leanTitle(name),
      description: leanDesc,
      atlas: t.atlas,
      parts: [{ "@type": "WebPage", "@id": `${ORIGIN}${itemUrl(t.id)}` }],
      trail: [
        ["Atlases", "/"],
        [atlasHead(t.atlas), atlasCanon(t.atlas)],
        [itemTitle(t), itemUrl(t.id)],
        ["Lean", null],
      ],
      about: { "@type": "Thing", name: `Lean 4 statements of ${name}` },
    }),
    body:
      crumbsNav(
        '<a href="/">Atlases</a>',
        `<a href="${atlasPath(t.atlas)}">${atlasTag(t.atlas, t.id)}</a>`,
        `table <a href="${itemUrl(t.id)}">${titleHtml(t)}</a>`,
        "Lean",
      ) +
      "\n" +
      `<h1>Lean 4 statements of the table ${titleHtml(t)}</h1>\n` +
      `<p class="lede">${ss.length === 1 ? "The one value" : `Each of the ${ss.length} values`} of <a href="${itemUrl(t.id)}">the table</a> as a ` +
      "Lean 4 theorem, generated from the data: " +
      (nProved ? `${nProved === ss.length ? "all" : nProved} proved in Lean, ` : "") +
      (ss.length - nProved
        ? `${ss.length - nProved} ${proofLabel(ss.find((s) => s.audit !== "proved"))} (<code>sorry</code>)`
        : "none with <code>sorry</code>") +
      `. The values themselves, with their notes and sources, are on <a href="${itemUrl(t.id)}">the table's ` +
      "page</a>.</p>\n" +
      `${leanTableIntro(t, ss)}\n` +
      `${leanFacts(ss)}\n` +
      `${weakerHtml(t.id)}\n` +
      `${adapterLine(ss)}\n` +
      `${ss.map((s) => stmtBlock(s, false)).join("")}\n` +
      `<details class="lean"><summary>How these statements are made</summary>${LEAN_LEGEND}</details>`,
  });
}

// ---------- the answer first (SEO audit 2026-12-07, second round) ----------
// An item page opened with its badges, "Add information" and "Report a mistake", a bare value and the facts; the sentence that
// says what the item states came after all that. Now: the heading, one sentence that answers (the value, its status,
// its source with the locator), then badges and facts; the controls follow the mathematics.
const STATUS_PHRASE = {
  proved: "proved",
  announced: "announced, no proof published",
  conditional: "proved conditionally",
  conjecture: "conjectured",
};
/** The sources an answer names: the works cited other than as exposition or confirmation (else all), two of them with
 *  the locator of their first citation, the rest counted; "" without a citation. No final full stop. */
function answerSources(it) {
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const main = cits.filter((c) => !SRC_SKIP.has(c.role));
  const xs = (main.length ? main : cits).filter((c, i, all) => all.findIndex((x) => x.ref === c.ref) === i);
  if (!xs.length) return "";
  const one = (c) =>
    `<a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>${c.locator ? `, ${locatorHtml(c.locator, c.ref)}` : ""}`;
  return (
    `${xs.length === 1 ? "source" : "sources"}: ${xs.slice(0, 2).map(one).join("; ")}` +
    (xs.length > 2 ? `; and ${xs.length - 2} more <a href="#citations">below</a>` : "")
  );
}

const answerP = (first, it) => {
  const src = answerSources(it);
  return (
    `<p class="answer">${first}.${src ? ` ${cap(src)}.` : ""}</p>` +
    uncheckedNote(it.citations) +
    (it.group_tex ? alsoWritten(asciiTex(it.group_tex)) : "")
  );
};
/** An entry's answer: "π₆₁ˢ = 0, proved. Sources: …", or what is known of an open group. */
function entryAnswer(e) {
  const g = `<a href="${cellUrl(e.atlas, e.page, e.target || {}, e.source)}">${tex(e.group_tex, false, e.id)}</a>`;
  if (e.status === "open_unknown" || BOUND_ONLY.has(e.id)) {
    const b = e.value?.bounds;
    return answerP(
      `${g}${esc(overBase(e))}: ` +
        (BOUND_ONLY.has(e.id) ? "a bound only" : `open${settledWords(e) && `; ${settledWords(e)}`}`) +
        (b ? `${BOUND_ONLY.has(e.id) || !settledWords(e) ? ";" : ":"} ${boundsHtml(b, e.id)}` : ""),
      e,
    );
  }
  const loc = e.localization || bases[e.base.id]?.localization;
  const lw = loc && LOC_WORD[loc.kind] ? ` (${esc(LOC_WORD[loc.kind](loc))})` : "";
  return answerP(
    `${g} = <span class="answer-value">${tex(e.rendered.latex, false, e.id)}</span>${esc(overBase(e))}${lw}, ` +
      `${isOwn(e) ? "concluded here from the sources cited" : STATUS_PHRASE[e.status]}`,
    e,
  );
}
/** A family's or rule's answer: the first sentence of its statement, and its sources. */
const statementAnswer = (it) => answerP(inline(splitFirstSentence(it.statement)[0].replace(/\.$/, ""), it.id), it);

for (const e of B.entries) {
  const a = atlases[e.atlas];
  const lean = e.lean || { status: "none" };
  // An entry may also record how far a human formalization has got (lean.status) and the notions it names.
  const leanBox = leanSection(
    e.id,
    lean.status === "none"
      ? ""
      : `<dt>Formalization status</dt><dd>${esc(lean.status)}</dd>` +
          "<dt>Missing mathlib notions</dt><dd>" +
          ((lean.mathlib_targets || [])
            .map((t) => `<a href="/lean/definitions/#t-${t}"><code>${esc(t)}</code></a>`)
            .join(", ") || "none") +
          "</dd>",
  );
  const own = (e.implications || [])
    .map(
      (im) =>
        `<li><strong>${esc(plainLabel(maps[im.via].label))}</strong>` +
        (im.at_base ? ` over ${baseLabel(im.at_base)}` : "") +
        `: ${PROP_LABEL[im.property]}${esc(afterParen(im))}${im.note ? ` — ${inline(im.note, e.id)}` : ""}` +
        (im.citations?.length ? citeList(im.citations, e.id) : "") +
        "</li>",
    )
    .join("");
  const body =
    `${crumb(e, "entry")}\n` +
    `<h1>${itemH1(e, "entry")}</h1>\n` +
    `${supersededBanner(e)}${entryAnswer(e)}\n` +
    `<p>${itemBadge(e)} ${verifBadge(e.verification)}${leanBadge(e.id)}${levelBadge(e)} <span class="badge">` +
    `${esc(e.regime)}</span></p>\n` +
    `${valueBlock(e, e.rendered, true)}\n` +
    `<dl class="facts"><dt>Base</dt><dd>${baseFacts(e)}</dd><dt>Coordinates</dt><dd>` +
    (({ coords, cx }) => `${coords}${cx ? ` <span class="legend">(${cx})</span>` : ""}`)(coordsOf(a, e)) +
    "</dd>\n" +
    `<dt>Group</dt><dd>${esc(e.group_kind.replace("_", " "))}</dd><dt>Added</dt><dd>${esc(e.added)}</dd>` +
    `${verifNote(e)}</dl>\n` +
    `<h2>Statement</h2><p>${inline(e.statement, e.id)}</p>\n` +
    (e.sketch ? `<h2>Sketch</h2><p>${inline(e.sketch, e.id)}</p>` : "") +
    "\n" +
    `${relatedList(e)}\n` +
    `<h2 id="citations">Citations</h2>${citeList(e.citations, e.id)}\n` +
    `<h2>Techniques</h2>${techList(e.techniques)}\n` +
    "<h2>In the other atlases</h2>\n" +
    (own ? `<p>Recorded for this entry:</p><ul>${own}</ul>` : "") +
    "\n" +
    `${linksHtml(e.links, e.id)}\n` +
    `${actions(e)}\n` +
    `<h2 id="lean">Lean</h2>${leanBox}\n` +
    `${citeBox(e)}`;
  page(`${atlasPath(e.atlas)}e/${e.id}/`, { ...itemMeta(e, "entry"), body, script: true });
}

// A list of more cells than this is given as ranges: one page listed 8,054 of them one by one (2026-12-27).
const LISTED_CELLS = 200;
/** The cells a family gives: each one, or where they are many the ranges of the last index for each sphere or group. */
function cellsShown(f, a) {
  const head = `<h2>Cells shown (${fmtN(f.cells.length)})</h2>`;
  if (f.cells.length > LISTED_CELLS && a.source_keys.length === 1 && !a.paged) return head + cellRanges(f, a);
  const rows = [...Map.groupBy(f.cells, (c) => c.page)].map(
    ([pk, cs]) =>
      `<tr><td><a href="${pageUrl(f.atlas, pk)}">` +
      (a.paged ? tex(a.pages.find((p) => p.key === pk)?.sphere_tex || "", false, f.id) : inline(a.label, f.id)) +
      "</a></td><td>" +
      cs.map((c) => `<a href="${cellUrl(f.atlas, pk, c.target, c.source)}">${tex(c.latex, false, f.id)}</a>`).join(", ") +
      "</td></tr>",
  );
  return `${head}<div class="tablewrap"><table><tbody>${rows.join("")}</tbody></table></div>`;
}
function cellRanges(f, a) {
  const [key] = a.source_keys;
  const one = new Set(f.cells.map((c) => c.latex)).size === 1;
  const link = (c) => `<a href="${cellUrl(f.atlas, c.page, c.target, c.source)}">${c.source[key]}</a>`;
  const run = ([x, y, step, n]) =>
    (n === 1 ? link(x) : step === 1 ? `${link(x)} to ${link(y)}` : `${link(x)}, ${x.source[key] + step}, …, ${link(y)}`) +
    (one ? "" : `: ${tex(x.latex, false, f.id)}`);
  const rows = [...Map.groupBy(f.cells, (c) => a.target_keys.map((k) => `${k} = ${c.target[k]}`).join(", "))].map(([name, cs]) => {
    const sorted = cs.toSorted((x, y) => x.source[key] - y.source[key]);
    return `<tr><th scope="row">${name}</th><td>${runs(sorted, (c) => c.source[key], (c) => c.latex).map(run).join(one ? ", " : "; ")}</td></tr>`;
  });
  return (
    `<p>The cells as ranges of ${key}${one ? `; ${f.cells[0].latex.trim() === "?" ? "the group is open" : `the value is ${tex(f.cells[0].latex, false, f.id)}`} in each` : ""}. ` +
    "A number leads to its cell in the grid; the raw data at the end of the page list every cell.</p>" +
    `<div class="tablewrap"><table><thead><tr><th scope="col">${a.target_keys.join(", ")}</th><th scope="col">${key}</th></tr></thead><tbody>${rows.join("")}</tbody></table></div>`
  );
}

for (const f of B.families) {
  const a = atlases[f.atlas];
  const exprs = (o) =>
    Object.entries(o || {})
      .map(([k, x]) => `${k} = ${x}`)
      .join(", ");
  const body =
    `${crumb(f, "family")}<h1>${itemH1(f, "parameterized result")}</h1>\n` +
    `${statementAnswer(f)}\n` +
    `<p>${itemBadge(f)} ${verifBadge(f.verification)}${leanBadge(f.id)}${levelBadge(f)}</p>\n` +
    `<dl class="facts"><dt>Parameters</dt><dd><code>${esc(f.params.join(", "))}</code> with <code>${esc(f.where)}` +
    "</code></dd>\n" +
    "<dt>Cells</dt><dd>" +
    (f.target ? `target <code>${esc(exprs(f.target))}</code>, ` : "") +
    `source <code>${esc(exprs(f.source))}</code></dd>\n` +
    `<dt>Base</dt><dd>${baseFacts(f)}</dd>` +
    (f.value.bounds
      ? `<dt>Known on each cell</dt><dd>${boundsHtml(f.value.bounds, f.id, true)}` +
        ([...(f.value.bounds.contains || []), ...(f.value.bounds.surjects_onto || [])].some((x) => templateTex(x) === null)
          ? ' <span class="legend">(@{…} is evaluated per cell; the drawer shows the result)</span>'
          : "") +
        "</dd>"
      : "") +
    `${verifNote(f)}</dl>\n` +
    `<h2>Statement</h2><p>${inline(f.statement, f.id)}</p>` +
    (f.sketch ? `<h2>Sketch</h2><p>${inline(f.sketch, f.id)}</p>` : "") +
    "\n" +
    `<h2 id="citations">Citations</h2>${citeList(f.citations, f.id)}<h2>Techniques</h2>${techList(f.techniques)}\n` +
    `${cellsShown(f, a)}\n` +
    `${actions(f, false)}\n` +
    `<h2 id="lean">Lean</h2>${leanSection(f.id)}\n` +
    `${citeBox(f)}`;
  page(`${atlasPath(f.atlas)}f/${f.id}/`, { ...itemMeta(f, "family"), body, script: true });
}

/** The Lie group of a cell of SU(n), SO(n), Sp(n) or the exceptional groups, or the spectrum: "SO(10)", "G₂", "tmf". */
const groupName = (c) => plainLabel(c.group_tex.replace(/^.*?\}\((.*)\)$/, "$1"));
/** One cell for each Lie group or spectrum of a table, in the order of their numbers (`t`: the index that holds it). */
const byRow = (cs, t) =>
  [...new Map(cs.map((c) => [c.target[t], c])).values()].sort((x, y) => x.target[t] - y.target[t]);
/** "G₂", "G₂ and F₄", "SO(10) to SO(16)". */
const listed = (xs) => (xs.length > 2 ? `${xs[0]} to ${xs.at(-1)}` : xs.join(" and "));

/** A table's answer: how many groups it gives, over which indices, laid out how, from which source. */
function tableAnswer(t, matrix) {
  const a = atlases[t.atlas];
  const cs = t.cells_rendered;
  const sk = a.source_keys;
  const tk = a.target_keys;
  const span = (v, xs) => {
    const lo = Math.min(...xs);
    const hi = Math.max(...xs);
    return lo === hi ? `${v} = ${minus(lo)}` : `${v} from ${minus(lo)} to ${minus(hi)}`;
  };
  const scope = !cs.length
    ? ""
    : !isSphereAtlas(t.atlas)
      ? `, for ${listed(byRow(cs, tk[0]).map(groupName))}, in ${span(
          `degree ${sk[0] === "a" ? "i" : sk[0]}`,
          cs.map((c) => (sk[0] === "a" ? c.source.a - c.source.b : c.source[sk[0]])), // the split groups are indexed by (a, b), i = a − b
        )}`
      : sk.length === 1 && tk.length === 1
        ? `, for ${span(
            tk[0],
            cs.map((c) => c.target[tk[0]]),
          )} and stems ${span(
            "k",
            cs.map((c) => c.source[sk[0]] - c.target[tk[0]]),
          )}`
        : sk.length === 1 && !tk.length
          ? `, in stems ${span(
              sk[0],
              cs.map((c) => c.source[sk[0]]),
            )}`
          : "";
  const st = BOUND_ONLY.has(t.id)
    ? ", bounds only"
    : settledWords(t)
      ? `, open; ${settledWords(t)}`
      : t.status !== "proved" && STATUS_PHRASE[t.status]
        ? `, ${STATUS_PHRASE[t.status]}`
        : "";
  return answerP(
    `This table gives ${fmtN(cs.length)} ${esc(homotopyGroups(t.atlas, cs.length))}` +
      `${scope}${st}` +
      (isOwn(t) && !settledWords(t) ? ", concluded here from the sources cited" : ""),
    t,
  );
}
/** A table's values laid out as the source lays them out (SEO audit 2026-12-07: Toda's 222 values sat in one column,
 *  under the statement and above 222 Lean theorems): spheres with rows n and columns k = i − n, as Toda's tables;
 *  Lie groups and spectra with one row each, columns the degree; stable stems in one row, columns k (Konrad, 2026-12-08: rows of ten were confusing). Each value links to its row
 *  in the list below (note, sources, Lean).
 *  "" for a table of another shape (two target or source indices). */
function valuesMatrix(t) {
  const a = atlases[t.atlas];
  const cs = t.cells_rendered;
  const sk = a.source_keys[0];
  const tk = a.target_keys[0];
  if (a.source_keys.length !== 1 || a.target_keys.length > 1 || !cs.length) return "";
  // the indices the table has, in order (the odd spheres of a p-primary table, the stems k ≡ 0, 1 mod 4 of Toda 2003)
  const range = (xs) => [...new Set(xs)].sort((x, y) => x - y);
  // [row, column] of a cell, the row and column labels, the corner, the caption
  const groups = !isSphereAtlas(t.atlas);
  const what = isSpectra(t.atlas) ? "spectrum" : "group";
  const rowName = groups ? new Map(byRow(cs, tk).map((c) => [c.target[tk], groupName(c)])) : null;
  const [pos, rows, cols, corner, caption] = groups
    ? [
        (c) => [c.target[tk], c.source[sk]],
        [...rowName.keys()],
        range(cs.map((c) => c.source[sk])),
        `${what} \\ ${sk}`,
        `Rows: the ${what}; columns: the degree ${sk}; each cell is π<sub>${sk}</sub> of the ${what}.`,
      ]
    : tk
      ? [
          (c) => [c.target[tk], c.source[sk] - c.target[tk]],
          range(cs.map((c) => c.target[tk])),
          range(cs.map((c) => c.source[sk] - c.target[tk])),
          `${tk} \\ k`,
          `Rows: the sphere dimension ${tk}; columns: the stem k = ${sk} − ${tk}; each cell is π<sub>${tk}` +
            `+k</sub>(S<sup>${tk}</sup>).`,
        ]
      : [
          (c) => [0, c.source[sk]],
          [0],
          range(cs.map((c) => c.source[sk])),
          sk,
          `Columns: the stem ${sk}; each cell is π<sup>s</sup><sub>${sk}</sub>.`,
        ];
  const at = new Map(cs.map((c) => [pos(c).join(","), c]));
  const head = cols.map((k) => `<th scope="col">${minus(k)}</th>`).join("");
  const body = rows
    .map(
      (r) =>
        '<tr><th scope="row">' +
        (rowName?.get(r) ?? (tk ? minus(r) : `π<sup>s</sup><sub>${sk}</sub>`)) +
        "</th>" +
        cols
          .map((k) => {
            const c = at.get(`${r},${k}`);
            // the value as text and a small link to its row (SEO audit 2026-12-07, second round: a grid of links
            // only was dropped by text extraction as link-dense, and with it every value); the link is named by its group
            return c
              ? `<td>${tex(c.latex, false, t.id)}<a class="to-row" href="#cell-${cellId(c.target, c.source, a)}" ` +
                  `aria-label="${esc(plainLabel(c.group_tex))}: note, sources, Lean">↓</a></td>`
              : "<td></td>";
          })
          .join("") +
        "</tr>",
    )
    .join("");
  return (
    `<div class="tablewrap"><table class="values-matrix"><caption class="legend">${caption} The arrow beside each ` +
    "value leads to its row in the list below, with its note, sources and Lean statement.</caption>" +
    `<thead><tr><th scope="col">${esc(corner)}</th>${head}</tr></thead><tbody>${body}</tbody></table></div>`
  );
}

for (const t of B.tables) {
  // Each value links to its Lean statement (on the table's Lean page), or says why it has none.
  const cellStmt = (c) =>
    (LEAN_BY.statements[t.id] || []).find((s) => sameIdx(s.cell.target, c.target) && sameIdx(s.cell.source, c.source));
  const matrix = valuesMatrix(t);
  const cellLean = (c) => {
    const s = cellStmt(c);
    return s
      ? `<a href="${leanHref(t.id, leanAnchor(s.key))}" title="${esc(s.decl)}"` +
          (s.audit === "proved" ? ' class="lean-ok"' : "") +
          `>${esc(proofShort(s))}</a>`
      : '<span class="legend">no statement</span>';
  };
  // the heading, one sentence, the values; badges and facts after them (SEO audit 2026-12-07, second round)
  const body =
    `${crumb(t, "table")}<h1>${itemH1(t, "table")}</h1>\n` +
    `${tableAnswer(t, !!matrix)}\n` +
    (matrix ? `<h2 id="values">Values</h2>${matrix}` : "") +
    "\n" +
    `<p>${itemBadge(t)} ${verifBadge(t.verification)}${leanBadge(t.id)}</p>\n` +
    `<dl class="facts"><dt>Base</dt><dd>${baseFacts(t)}</dd><dt>Cells</dt><dd>${t.cells.length}</dd>${verifNote(t)}` +
    "</dl>\n" +
    `<h2>Statement</h2><p>${inline(t.statement, t.id)}</p>\n` +
    `<h2 id="citations">Citations</h2>${citeList(t.citations, t.id)}\n` +
    "<h2>" +
    (matrix ? "Each value: note, sources, Lean" : "Values") +
    `</h2><p class="legend">Under each group, the cell's id (as ` +
    'in <code>#cell=</code> of its address).</p><div class="tablewrap"><table><thead><tr>' +
    "<th>Group</th><th>Value</th><th>Note</th><th>Lean</th></tr></thead><tbody>" +
    t.cells_rendered
      .map(
        (c, i) =>
          `<tr id="cell-${cellId(c.target, c.source, atlases[t.atlas])}"><td><a href="` +
          `${cellUrl(t.atlas, c.page, c.target, c.source)}">${tex(c.group_tex, false, t.id)}</a><br><code ` +
          `class="item-id">${esc(cellId(c.target, c.source, atlases[t.atlas]))}</code></td><td>` +
          `${tex(c.latex, false, t.id)}</td><td>` +
          (t.cells[i].note
            ? inline(t.cells[i].note, t.id)
            : t.id === "toda_stable_stems"
              ? generatorsLine(c.source.k)
              : t.id.startsWith("mimura_toda_1964_s")
                ? lieGroupLine(t.atlas, c.target.n, c.source.i)
                : "") +
          (t.cells[i].value.bounds
            ? `${t.cells[i].note ? "<br>" : ""}Known: ${boundsHtml(t.cells[i].value.bounds, t.id)}`
            : "") +
          (t.cells[i].citations
            ? (t.cells[i].note || t.cells[i].value.bounds ? "<br>" : "") +
              `Sources: ${citeInline(t.cells[i].citations, t.id)}`
            : "") +
          `</td><td>${cellLean(c)}` +
          "</td></tr>",
      )
      .join("") +
    "</tbody></table></div>\n" +
    `${actions(t, false)}\n` +
    `<h2 id="lean">Lean</h2>${leanSection(t.id)}\n` +
    `${citeBox(t)}`;
  page(`${atlasPath(t.atlas)}t/${t.id}/`, { ...itemMeta(t, "table"), body, script: true });
  if (LEAN_PAGE.has(t.id)) tableLeanPage(t);
}

/** What a base rule does (SPEC §13.29), as HTML: from which base, at which localization, how the values arrive. */
function baseRuleFacts(r) {
  if (r.integral)
    return (
      `from ${baseLabel(r.from_base)}: each integral value known there in the range above, as an integral group, except ` +
      "a value written with a group of the field. It goes to the base below, marked ↔, with the weaker status and " +
      "verification of the value and of this rule and with the rule's hypotheses on the base. Where that base has its " +
      "own integral value, nothing is carried (the validator compares the two, W065)."
    );
  const lm = locMark(r.localization);
  const at = r.localization.at;
  const eta = !!r.localization.eta;
  const lw = eta ? `(${at},η)-complete` : `${at}-complete`;
  return (
    `from ${baseLabel(r.from_base)}: each ${lw} value known there` +
    (eta
      ? `, and each ${at}-complete one where Hu–Kriz–Ormsby make the two completions the same (base requirement “` +
        `${at === 2 ? "hko_eta_2" : "hko_eta_odd"}”)`
      : "") +
    `, and each integral value that is a finitely generated group, completed at ${at}` +
    (eta ? " (on such a base only: the atlas never computes a completion at η)" : "") +
    ", " +
    `goes to the base below, marked ↔ and ${esc(lm.m)}, with the weaker status and verification of the value and ` +
    "of this rule and with the rule's hypotheses on the base. " +
    "Where that base has its own value at this localization, nothing is carried (the validator compares the two, W065)."
  );
}
/** Up to 12 of the cells a base rule filled, as links into the explorer, and how many more (SPEC §13.29). */
function baseRuleCells(r) {
  const cs = r.cells_carried || [];
  if (!cs.length) return "";
  const a = atlases[r.atlas];
  const shown = cs
    .slice(0, 12)
    .map(
      (c) =>
        `<a href="${pageUrl(r.atlas, c.page)}?base=${encodeURIComponent(r.base.id)}#cell=` +
        `${cellId(c.target, c.source, a)}">${tex(c.group_tex, false, r.id)}</a>`,
    )
    .join(", ");
  return `: ${shown}${cs.length > 12 ? ` and ${cs.length - 12} more` : ""}`;
}
/** What an exponent rule says (SPEC §2.4.1), as HTML: "3^e kills the 3-primary part, e = n - 1". */
function exponentFacts(r) {
  const x = r.exponent;
  if (x.bound === "unnamed") {
    const dep = (x.depends_on || []).map((n) => `<code>${esc(n)}</code>`).join(", ");
    return (
      `some number ${tex("N", false, r.id)}${dep ? `, depending only on ${dep}` : ""} and the same for every base, ` +
      "annihilates each group: the groups are torsion, with a bound the source does not name" +
      (x.note ? `. ${inline(x.note, r.id)}` : "")
    );
  }
  const p = typeof x.prime === "number" ? String(x.prime) : "p";
  const which = x.prime === "odd" ? ", for every odd prime p" : x.prime === "all" ? ", for every prime p" : "";
  const e = typeof x.power === "number" ? String(x.power) : "e";
  return (
    `${tex(`${p}^{${e}}`, false, r.id)} annihilates the ${esc(p)}-primary part of each group${which}` +
    (typeof x.power === "number" ? "" : `, with <code>e = ${esc(x.power)}</code>`) +
    (x.note ? `. ${inline(x.note, r.id)}` : "")
  );
}
for (const r of B.rules) {
  const body =
    `${crumb(r, `rule (${esc(r.kind)})`)}<h1>${itemH1(r, "rule")}</h1>\n` +
    `${statementAnswer(r)}\n` +
    `<p>${statusBadge(r.status)} ${verifBadge(r.verification)}${leanBadge(r.id)}</p>\n` +
    '<dl class="facts"><dt>Applies where</dt><dd>' +
    (r.where ? `<code>${esc(r.where)}</code>` : "every cell of the atlas") +
    (r.between
      ? " between " +
        r.between
          .map((s) =>
            tex(Object.keys(s).length === 1 ? `S^{${Object.values(s)[0]}}` : `S^{${s.p},${s.q}}`, false, r.id),
          )
          .join(" and ")
      : "") +
    "</dd>\n" +
    (r.exponent ? `<dt>Exponent</dt><dd>${exponentFacts(r)}</dd>` : "") +
    "\n" +
    (r.sum_tex ? `<dt>Each cell</dt><dd>${tex(r.sum_tex, false, r.id)}</dd>` : "") +
    "\n" +
    (r.from_base ? `<dt>Carries values</dt><dd>${baseRuleFacts(r)}</dd>` : "") +
    "\n" +
    `<dt>${r.from_base ? "To the base" : "Base"}</dt><dd>${baseFacts(r)}</dd><dt>` +
    (r.exponent ? "Cells in its region" : r.from_base ? "Values carried" : "Cells produced") +
    `</dt><dd>${r.cell_count}${r.from_base ? baseRuleCells(r) : ""}</dd>${verifNote(r)}</dl>\n` +
    `<h2>Statement</h2><p>${inline(r.statement, r.id)}</p>` +
    (r.sketch ? `<h2>Sketch</h2><p>${inline(r.sketch, r.id)}</p>` : "") +
    "\n" +
    `<h2 id="citations">Citations</h2>${citeList(r.citations, r.id)}<h2>Techniques</h2>${techList(r.techniques)}\n` +
    `${actions(r, false)}\n` +
    `<h2 id="lean">Lean</h2>${leanSection(r.id)}${citeBox(r)}`;
  page(`${atlasPath(r.atlas)}r/${r.id}/`, { ...itemMeta(r, "rule"), body, script: true });
}
