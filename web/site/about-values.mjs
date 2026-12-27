// "About these values" under a grid, and the sentences above it that say what it holds. Source, Reliability,
// Completeness (UX review 2026-12-06; LMFDB shows these three per section).
// All from the data: the tables and works behind the values on the page, the verification levels of the atlas's items
// and who set them, and how many cells of the range shown have a value, per base and level (app.js shows the one the
// grid shows).
import { cellShows, isRational, layout } from "../assets/grid-core.js";
import { esc } from "../lib/md.mjs";
import { isSphereAtlas } from "../lib/signs.mjs";
import { byModel, leanProved } from "./badges.mjs";
import { B, bases, refs } from "./bundle.mjs";
import { fillBases, valuesIn } from "./console.mjs";
import { atlasWords, homotopyGroups, itemUrl, kindOf, pageWord, shortRef, titleHtml } from "./links.mjs";
import { sameIdx } from "./notes.mjs";
import { fmtN, plainLabel, plural } from "./text.mjs";

const ATLAS_ITEMS = (aid) => [...B.entries, ...B.families, ...B.rules, ...B.tables].filter((it) => it.atlas === aid);
/** "value", "partial" (a value with an unknown part, π^s_n.?), "open" ("?") or null for nothing catalogued. */
const cellKind = (v) => (!v ? null : v.pl.trim() === "?" ? "open" : v.pl.includes("?") ? "partial" : "value");
/** Whether a part of the group is known on a base: a p-primary or otherwise localized value, or one with an unknown part,
 *  shown or behind the one shown, there or on a base that is its completion (`fill`: 2-primary beside integral). As
 *  console.mjs isPart counts it for the cards. */
const valuesOn = (c, level, base, fill) =>
  [base, ...Object.keys(fill).filter((b) => fill[b][0] === base)].map((b) => c.v[`${level}|${b}`]).filter(Boolean);
const partKnown = (c, level, base, fill) =>
  valuesOn(c, level, base, fill)
    .flatMap((v) => [v, ...(v.al || [])])
    .some((v) => v.st !== "open_unknown" && v.pl.trim() !== "?" && !isRational(v));
// Counted as the ℤ view shows the cell (cellShows, as app.js draws it): an integral value, only a p-primary or other
// localized one (the muted "∧₂" cells), only a rationalized one (shown in the ℚ view only), the p-completion the atlas
// computes on a completed base, or nothing. UX review 2026-12-07: the box counted the first three alike as "with a
// value", 1363 on /classical-unstable/ where 185 had only a p-primary part and 257 only a rationalized one.
// An open cell and one with only a rationalized value count as `part` where a part of the group is known; `muted`: the parts
// the grid shows.
function completeness(cells, mode, ranges, level, base, fill) {
  const { xs, ys, at } = layout(cells, mode, ranges);
  const kinds = ["value", "zero", "partial", "open", "part", "muted", "rational", "computed", "none"];
  const n = { ...Object.fromEntries(kinds.map((k) => [k, 0])), all: xs.length * ys.length };
  for (const x of xs)
    for (const y of ys) {
      const c = at.get(x + "," + y);
      if (!c) {
        n.none++;
        continue;
      }
      const { full, v, filled } = cellShows(c, { level, base, coef: "Z", p: 2 }, fill);
      const k = v && !v.lz ? cellKind(v) : null;
      if (filled) n.computed++;
      else if (k === "value" || k === "partial") {
        n[k]++;
        if (k === "value" && v.o === "rule_vanishing") n.zero++;
      } else if (partKnown(c, level, base, fill)) {
        n.part++;
        if (v?.lz) n.muted++;
        // open on its completion too, perhaps with the order of its 2-primary part: not "known only rationally"
      } else if (k === "open" || valuesOn(c, level, base, fill).some((v) => v.st === "open_unknown")) n.open++;
      else if (full) n.rational++;
      else n.none++;
    }
  return n;
}
const completeText = (n) =>
  [
    `${plural(n.value, "cell")} with an integral value` +
      (n.zero ? ` (${n.zero} of them zero by a vanishing range)` : ""),
    n.partial && `${n.partial} with an integral value that has an unknown part`,
    n.part &&
      `${n.part} with only a part of the group, a p-primary or other localized value` +
        (n.muted
          ? ` (${n.muted} show it, muted, with its mark; for the others the drawer or another base has it)`
          : " (in the drawer)"),
    n.rational && `${n.rational} with only a rationalized value (the ℚ view shows it)`,
    n.computed && `${n.computed} with a p-completion the atlas computes from the integral value`,
    `${n.open} open`,
    `${n.none} with nothing catalogued`,
  ]
    .filter(Boolean)
    .join(", ");
export const minus = (x) => String(x).replace("-", "−");
/** "About these values", under the grid: how reliable they are, and folded the sources and the completeness. `here`: the items used on the page. */
export function dataBox(a, pg, cells, here, st) {
  return (
    `<section class="databox" aria-labelledby="databox-${a.id}"><h2 id="databox-${a.id}">About these values</h2>` +
    `<p>${reliabilityText(a)}</p>` +
    "<details><summary>The source tables and their ranges, the works, how complete the grid is</summary>" +
    `<dl class="facts"><dt>Source</dt><dd>${sourceText(a, pg, cells, here)}</dd>` +
    `<dt>Completeness</dt><dd data-complete>${completenessSpans(a, pg, cells, st)}</dd></dl></details></section>`
  );
}

const WORKS_SHOWN = 8;

/** The atlas's tables on this page and what they cover (outside it an empty cell means "not entered", not "unknown"; UX
 *  review 2026-12-04), the works the results used here cite, the values carried over by the maps. */
function sourceText(a, pg, cells, here) {
  const onPage = (tc) => !a.paged || sameIdx(tc.target, pg.target);
  const keys = [...a.target_keys, ...a.source_keys].filter((k) => !a.paged || !a.target_keys.includes(k));
  const span = (t) => {
    const cs = t.cells.filter(onPage);
    return keys
      .map((k) => {
        const xs = cs.map((tc) => tc.source?.[k] ?? tc.target?.[k]).filter((x) => x !== undefined);
        return xs.length ? `${minus(Math.min(...xs))} ≤ ${k} ≤ ${minus(Math.max(...xs))}` : null;
      })
      .filter(Boolean)
      .join(", ");
  };
  const tables = B.tables.filter((t) => t.atlas === a.id && t.cells.some(onPage));
  const tableLink = (t) => `<a href="${itemUrl(t.id)}">${titleHtml(t)}</a> (${esc(span(t))})`;
  const tablesText = tables.length
    ? `${plural(tables.length, "source table")}: ${tables.map(tableLink).join("; ")}; outside these ranges an empty ` +
      `cell means not entered yet, not unknown (<a href="/tables/#tables-${a.id}">all tables of this atlas</a>).`
    : 'No source table of this atlas on this page (<a href="/tables/">Source tables</a>).';

  const works = new Map();
  for (const id of here) {
    const [, it] = kindOf(id);
    for (const c of [...(it?.citations || []), ...(it?.cells || []).flatMap((x) => x.citations || [])])
      if (refs[c.ref]) works.set(c.ref, refs[c.ref]);
  }
  const byYear = [...works.values()].sort((x, y) => x.year - y.year || shortRef(x).localeCompare(shortRef(y)));
  const named = byYear.slice(0, WORKS_SHOWN).map((r) => `<a href="/refs/#ref-${esc(r.id)}">${esc(shortRef(r))}</a>`);
  const more = byYear.length > WORKS_SHOWN ? ` and ${byYear.length - WORKS_SHOWN} more` : "";
  const worksText =
    ` The ${plural(here.length, "result")} used here cite ${plural(byYear.length, "work")}` +
    (named.length ? `: ${named.join(", ")}${more}` : "") +
    `; each cell's drawer names its own, with theorem and page (<a href="/refs/">References</a>).`;

  const carried = cells.some((c) => Object.values(c.v).some((v) => v.o === "transport"));
  const carriedText = carried
    ? ' Values marked ↔ are carried over from another atlas along a <a href="/maps/">map</a>, or from another base by ' +
      "a base rule."
    : "";
  return tablesText + worksText + carriedText;
}

/** The verification levels of the atlas's items, and who set them. */
function reliabilityText(a) {
  const items = ATLAS_ITEMS(a.id);
  if (!items.length) return "Nothing is catalogued in this atlas yet: no result to check.";
  const atLevel = (level) => items.filter((it) => it.verification.level === level);
  const checked = atLevel("citation_checked");
  const inLean = items.filter((it) => leanProved(it.id)).length;
  const byClaude = checked.filter((it) => byModel(it.verification)).length;
  const byWhom =
    byClaude < checked.length
      ? `${byClaude} by Claude, ${checked.length - byClaude} by a person`
      : `${checked.length === 1 ? "" : "all "}by Claude`;
  return (
    `Of the ${plural(items.length, "result")} of this atlas (entries, parameterized results, rules, tables), ` +
    `${checked.length} ${checked.length === 1 ? "is" : "are"} citation checked` +
    (checked.length ? ` (${byWhom}, reading the cited statement at its locator)` : "") +
    `, ${atLevel("unverified").length || "none"} unverified; ` +
    (inLean ? `${inLean} proved in Lean` : "none proved in Lean yet") +
    '. <a href="/about/#how-the-content-is-made-and-checked">How the checks are made</a>.'
  );
}

/** The rows' range in words, by name where a row has one: ["2", "25 and ∞"] for the rows 2 to 26 of SU(n), the last one the
 *  stable group; ["G₂", "F₄"] where all rows have names. */
const rowRange = (a, [lo, hi]) => {
  const name = (y) => a.row_names?.[y] ?? minus(y);
  return a.row_names?.[hi] && !a.row_names[lo] ? [minus(lo), `${minus(hi - 1)} and ${name(hi)}`] : [name(lo), name(hi)];
};

/** Per level and base, over the range the grid shows first; explorer.js shows the one of the current view. */
function completenessSpans(a, pg, cells, st) {
  const r = (pg.ranges || a.ranges)[st.axes];
  const [xl, yl] = a.mode_labels[st.axes];
  const range = `${xl} ${minus(r.x[0])}…${minus(r.x[1])}${yl ? `, ${yl} ${rowRange(a, r.y).join("…")}` : ""}`;
  return a.levels
    .flatMap((level) =>
      a.bases.map((b) => {
        const n = completeness(cells, st.axes, pg.ranges || a.ranges, level, b, fillBases(a));
        const shown = level === st.level && b === st.base;
        const levelWords = a.levels.length > 1 ? ` (${level === "sheaf" ? "sheaves" : "sections"})` : "";
        return (
          `<span data-view="${level}|${b}"${shown ? "" : " hidden"}>Over ${esc(plainLabel(bases[b].label))}` +
          `${levelWords}, of the ${n.all} cells in the range shown (${esc(range)}): ${completeText(n)}.</span>`
        );
      }),
    )
    .join("");
}

/** The sentence above a grid that answers what a reader came for (SEO audit 2026-12-07, "answer before controls"): which
 *  groups the table gives, over which range, and how many of them have a value, from the same count as "About these
 *  values" (completeness). Plain words; the atlas's description before it names the groups in its notation. */
export function answerLine(a, pg, cells, st) {
  const r = (pg.ranges || a.ranges)[st.axes];
  const [xl, yl] = a.mode_labels[st.axes];
  const n = completeness(cells, st.axes, pg.ranges || a.ranges, st.level, st.base, fillBases(a));
  const span = (l, [lo, hi]) => `${l.replace(/ = .*$/, "")} from ${lo} to ${hi}`;
  const over =
    a.levels.length > 1
      ? ` over ${plainLabel(bases[st.base].label)} (${st.level === "sheaf" ? "sheaves" : "groups of sections"})`
      : "";
  const where = `${span(xl, r.x.map(minus))}${yl ? ` and ${span(yl, rowRange(a, r.y))}` : ""}${over}`;
  const v = n.value;
  const part = n.part + n.partial;
  if (!v && !part) return `The table below covers ${where}; no group there has a value yet.`;
  return (
    `The table below covers ${where}: ${fmtN(v)} ${v === 1 ? "group has" : "groups have"} a value, each with its ` +
    "source theorem" +
    (part ? `; ${fmtN(part)} more are known only in part, for example at one prime` : "") +
    (n.open ? `; ${fmtN(n.open)} ${n.open === 1 ? "is" : "are"} open` : "") +
    (n.rational ? `; ${fmtN(n.rational)} known only rationally` : "") +
    (n.none ? `; for ${fmtN(n.none)} we have no value yet` : "") +
    "."
  );
}

/** What a paged atlas holds, on its landing page before the sphere picker (SEO audit 2026-12-07, second round). */
export function atlasIntro(a) {
  const v = valuesIn(a);
  const n = B.counts.per_atlas[a.id] || 0;
  return v.whole
    ? `The atlas holds ${fmtN(v.whole)} ${isSphereAtlas(a.id) ? `${atlasWords(a.id)} homotopy groups` : homotopyGroups(a.id)} with a value` +
        `${v.part ? ` and ${fmtN(v.part)} known in part` : ""} on ${a.pages.length} ${pageWord(a.id, a.pages.length)}, ` +
        `from ${plural(n, "result")}, each with its status and its source down to the theorem; the grid below shows ` +
        `one ${pageWord(a.id)} at a time.`
    : `Nothing is catalogued in this atlas yet; the grid shows, for each of its ${a.pages.length} ${pageWord(a.id, a.pages.length)}, what ` +
        "the maps from the other atlases say.";
}
