// The explorer: the cells of an atlas for the grid, the lines on source, reliability and completeness, the atlas page's body.
import { esc, inline, tex } from "../lib/md.mjs";
import { leanAnchor } from "../lib/lean.mjs";
import { cellShows, layout, parseState, secondValue } from "../assets/grid-core.js";
import { absorbed, combinedBound } from "../lib/groups.mjs";
import { frame } from "../lib/signs.mjs";
import { ORIGIN, WRITE } from "./config.mjs";
import {
  atlases,
  B,
  bases,
  cellId,
  LEAN_BY,
  LN,
  OPEN_IDS,
  PROBLEMS_BY_ID,
  refs,
  RELEASE,
  techniques,
  V,
  VDATE,
  VERSION,
} from "./bundle.mjs";
import { fmtN, plainLabel, plural } from "./text.mjs";
import { dataModule } from "./output.mjs";
import { atlasWords, itemUrl, kindOf, openPath, pageUrl, shortRef, titleHtml } from "./links.mjs";
import { afterParen, byModel, leanProved, propLabel, STATUS_FILTERS, STATUS_LABEL, statusBadge } from "./badges.mjs";
import { citeInline } from "./sources.mjs";
import {
  ATLAS_BUTTON,
  ATLAS_PRIMES,
  ATLAS_TECHS,
  baseChar,
  consoleBar,
  defaultBase,
  fillBases,
  guessFor,
  locMark,
  MAP_RANK,
  PAGE_VALUES,
  PREVIEW_SRC,
  PREVIEW_XY,
  valuesIn,
} from "./console.mjs";
import { contribUrl } from "./contribute.mjs";
import { notesFor, noteTemplate, sameIdx } from "./notes.mjs";
import { problemsFor, problemTemplate } from "./problems.mjs";
import { errataFor, erratumTemplate } from "./errata.mjs";
import { allItems, itemTemplate } from "./templates.mjs";
import { atlasTitle, groupIndex, groupPages } from "./group-index.mjs";
import { CIT } from "./citation.mjs";

// ---------- explorer ----------
// A cell's indices the same way in every atlas (UX review 2026-12-04): first those of the group and the sphere, in the
// atlas's own order (coords: also the start of every cell's aria-label), then the derived ones the grid's axes use
// (cx), without the layout-only "row" of the stable atlases.
/** Another value of a cell for the grid data: formula index, status, verification, origin, item, how derived, localization. */
// The localization's note as HTML (it may hold TeX: "the groups tensored with $\mathbb{Q}$", UX review 2026-12-06).
const locNote = (loc, where) => (loc.note ? inline(loc.note, where) : null);
// What the bundle adds to a shown value (build_browser_data.finish, UX review 2026-12-06): the value as the source
// prints it where the site shows it tidied (hp), the cell symbols read from other atlases ([symbol, value, item]: rd),
// and the hypotheses on the base the item needs and the base shown lacks (rq).
const shownExtras = (o, h) => ({
  ...(o.printed ? { hp: h(o.printed, "as printed") } : {}),
  ...(o.read ? { rd: o.read.map(([sym, val, by]) => [h(sym, "read from"), h(val, "read from"), by]) } : {}),
  ...(o.requires ? { rq: o.requires } : {}),
  // the grid cell's form of a long value by prime, its invariant factors (Konrad, 2026-12-07; app.js cellHtml)
  ...(o.cell_latex ? { ch: h(o.cell_latex, "cell form"), cpl: o.cell_plain } : {}),
});
// The base hypotheses an item can require (`requires`), as [HTML, plain text], for the drawer and the grid's mark.
const REQ = Object.fromEntries(V.requirements.map((r) => [r.id, [inline(r.label, r.id), plainLabel(r.label)]]));
// Proved in Lean, per value (UX review 2026-12-07: π₁(S¹), π₃(S²) were proved, but the drawer looked only at the
// item, and the Toda table as a whole is not): the cell's own statement of a table, by the audit; otherwise the item,
// when every statement of it is proved and the value is the item's own, not carried along an isomorphism or a map
// from a source that may not be. lq: the statement's anchor on the item page (leanAnchor).
const STMT_AT = new Map(
  LN.statements
    .filter((s) => s.cell && atlases[s.atlas])
    .map((s) => [`${s.item}|${cellId(s.cell.target || {}, s.cell.source || {}, atlases[s.atlas])}`, s]),
);
export function leanOf(a, c, cand) {
  const s = STMT_AT.get(`${cand.origin_id}|${cellId(c.target || {}, c.source || {}, a)}`);
  if (s) return s.audit === "proved" ? { lq: leanAnchor(s.key) } : {};
  const own = !cand.via && !["transport", "rule_iso", "rule_sum"].includes(cand.origin);
  return own && leanProved(cand.origin_id) ? { lq: leanAnchor(LEAN_BY.statements[cand.origin_id][0].key) } : {};
}
// A sheaf on a base with no recorded evaluation is "W(perfect_field)" in the bundle (model.py sections_value, origin
// "formal"); the grid's aria-label and the static table name the base by its label, "W(perfect field k)" (UX review
// 2026-12-07).
const shownPlain = (o) =>
  o.derived !== "formal"
    ? o.plain
    : o.plain.replace(/\(([A-Za-z0-9_]+)\)$/, (m, id) => (bases[id] ? `(${plainLabel(bases[id].label)})` : m));
function otherVariant(cand, o, h, lean = {}) {
  return {
    h: h(o.latex),
    pl: shownPlain(o),
    st: o.status,
    vf: o.verification,
    o: cand.origin,
    i: cand.origin_id,
    ...lean,
    ...(cand.via ? { via: cand.via } : {}),
    ...(o.derived ? { d: o.derived } : {}),
    ...(o.fg ? { fg: o.fg } : {}),
    ...(cand.localization ? { lz: locMark(cand.localization), lzn: locNote(cand.localization, cand.origin_id) } : {}),
    ...shownExtras(o, h),
    // an open value's bounds, so that the drawer lists "contains ℤ/65520" rather than "?" (the image of J, stem 23)
    ...(cand.bounds && (cand.bounds.contains?.length || cand.bounds.surjects_onto?.length)
      ? {
          bd: [(cand.bounds.contains || []).map((x) => h(x)), (cand.bounds.surjects_onto || []).map((x) => h(x)), null],
        }
      : {}),
    // a bound that only says `nonzero` (Ivanov–Mikhailov–Wu on π₃(S²)): "≠ 0", not "?" beside the proved ℤ (UX review 2026-12-06)
    ...(cand.bounds?.nonzero ? { nz: 1 } : {}),
  };
}
export function coordsOf(a, c) {
  const own = [...a.source_keys, ...a.target_keys]; // as in π_i(S^n): the group, then the sphere
  const fmt = (ks) =>
    ks
      .filter((k) => k in c.coords)
      .map((k) => `${k} = ${c.coords[k]}`)
      .join(", ");
  const rest = Object.keys(c.coords)
    .filter((k) => !own.includes(k) && k !== "row")
    .sort();
  return { coords: fmt(own), ...(rest.length ? { cx: fmt(rest) } : {}) };
}

// ---------- Source / Reliability / Completeness (UX review 2026-12-06; LMFDB shows these three per section) ----------
// All from the data: the tables and works behind the values on the page, the verification levels of the atlas's items
// and who set them, and how many cells of the range shown have a value, per base and level (app.js shows the one the
// grid shows).
const ATLAS_ITEMS = (aid) => [...B.entries, ...B.families, ...B.rules, ...B.tables].filter((it) => it.atlas === aid);
/** "value", "partial" (a value with an unknown part, π^s_n.?), "open" ("?") or null for nothing catalogued. */
const cellKind = (v) => (!v ? null : v.pl.trim() === "?" ? "open" : v.pl.includes("?") ? "partial" : "value");
// Counted as the ℤ view shows the cell (cellShows, as app.js draws it): an integral value, only a p-primary or other
// localized one (the muted "∧₂" cells), only a rationalized one (shown in the ℚ view only), the p-completion the atlas
// computes on a completed base, or nothing. UX review 2026-12-07: the box counted the first three alike as "with a
// value", 1363 on /classical-unstable/ where 185 had only a p-primary part and 257 only a rationalized one.
function completeness(cells, mode, ranges, level, base, fill) {
  const { xs, ys, at } = layout(cells, mode, ranges);
  const n = {
    value: 0,
    zero: 0,
    partial: 0,
    open: 0,
    local: 0,
    rational: 0,
    computed: 0,
    none: 0,
    all: xs.length * ys.length,
  };
  for (const x of xs)
    for (const y of ys) {
      const c = at.get(x + "," + y);
      if (!c) {
        n.none++;
        continue;
      }
      const { full, v, filled } = cellShows(c, { level, base, coef: "Z", p: 2 }, fill);
      if (filled) n.computed++;
      else if (v && v.lz) n.local++;
      else if (v) {
        const k = cellKind(v);
        n[k]++;
        if (k === "value" && v.o === "rule_vanishing") n.zero++;
      } else if (full) n.rational++;
      else n.none++;
    }
  return n;
}
const completeText = (n) =>
  [
    `${plural(n.value, "cell")} with an integral value` +
      (n.zero ? ` (${n.zero} of them zero by a vanishing range)` : ""),
    n.partial && `${n.partial} with an integral value that has an unknown part`,
    n.local && `${n.local} with only a p-primary or other localized value (muted, with its mark)`,
    n.rational && `${n.rational} with only a rationalized value (the ℚ view shows it)`,
    n.computed && `${n.computed} with a p-completion the atlas computes from the integral value`,
    `${n.open} open`,
    `${n.none} with nothing catalogued`,
  ]
    .filter(Boolean)
    .join(", ");
export const minus = (x) => String(x).replace("-", "−");
function dataBox(a, pg, cells, here, st) {
  // Source: the atlas's tables on this page and what they cover (outside it an empty cell means "not entered", not
  // "unknown"; UX review 2026-12-04), the works the results used here cite, the values carried over by the maps
  const onPage = (tc) => !a.paged || sameIdx(tc.target, pg.target);
  const tbls = B.tables.filter((t) => t.atlas === a.id && t.cells.some(onPage));
  const span = (t) => {
    const cs = t.cells.filter(onPage);
    const ks = [...a.target_keys, ...a.source_keys].filter((k) => !a.paged || !a.target_keys.includes(k));
    return ks
      .map((k) => {
        const xs = cs.map((tc) => tc.source?.[k] ?? tc.target?.[k]).filter((x) => x !== undefined);
        return xs.length ? `${minus(Math.min(...xs))} ≤ ${k} ≤ ${minus(Math.max(...xs))}` : null;
      })
      .filter(Boolean)
      .join(", ");
  };
  const works = new Map();
  for (const id of here) {
    const [, it] = kindOf(id);
    for (const c of [...(it?.citations || []), ...(it?.cells || []).flatMap((x) => x.citations || [])])
      if (refs[c.ref]) works.set(c.ref, refs[c.ref]);
  }
  const ws = [...works.values()].sort((x, y) => x.year - y.year || shortRef(x).localeCompare(shortRef(y)));
  const SHOW = 8;
  const carried = cells.some((c) => Object.values(c.v).some((v) => v.o === "transport"));
  const source =
    `${
      tbls.length
        ? `${plural(tbls.length, "source table")}: ${tbls.map((t) => `<a href="${itemUrl(t.id)}">${titleHtml(t)}</a> (${esc(span(t))})`).join("; ")}` +
          `; outside these ranges an empty cell means not entered yet, not unknown (<a href="/tables/#tables-${a.id}">all tables of this atlas</a>).`
        : `No source table of this atlas on this page (<a href="/tables/">Source tables</a>).`
    }` +
    ` The ${plural(here.length, "result")} used here cite ${plural(ws.length, "work")}${
      ws.length
        ? `: ${ws
            .slice(0, SHOW)
            .map((r) => `<a href="/refs/#ref-${esc(r.id)}">${esc(shortRef(r))}</a>`)
            .join(", ")}` + `${ws.length > SHOW ? ` and ${ws.length - SHOW} more` : ""}`
        : ""
    }; each cell's drawer names its own, with theorem and page (<a href="/refs/">References</a>).` +
    `${carried ? ' Values marked ↔ are carried over from another atlas along a <a href="/maps/">map</a>, or from another base by a base rule.' : ""}`;
  // Reliability: the verification levels of the atlas's items, and who set them
  const its = ATLAS_ITEMS(a.id);
  const lv = (l) => its.filter((it) => it.verification.level === l);
  const checked = lv("citation_checked"),
    inLean = its.filter((it) => leanProved(it.id)).length,
    byClaude = checked.filter((it) => byModel(it.verification)).length;
  const reliability = its.length
    ? `Of the ${plural(its.length, "result")} of this atlas (entries, parameterized results, rules, tables), ` +
      `${checked.length} ${checked.length === 1 ? "is" : "are"} citation checked` +
      ((checked.length
        ? " (" +
          (byClaude === checked.length
            ? checked.length === 1
              ? "by Claude"
              : "all by Claude"
            : `${byClaude} by Claude, ${checked.length - byClaude} by a person`) +
          ", reading the cited statement at its locator)"
        : "") +
        ", ") +
      `${lv("unverified").length || "none"} unverified; ` +
      (inLean ? `${inLean} proved in Lean` : "none proved in Lean yet") +
      ". " +
      `<a href="/about/#how-the-content-is-made-and-checked">How the checks are made</a>.`
    : "Nothing is catalogued in this atlas yet: no result to check.";
  // Completeness: per level and base over the range the grid shows first; app.js shows the one of the current view
  const r = (pg.ranges || a.ranges)[st.axes];
  const [xl, yl] = a.mode_labels[st.axes];
  const range = `${xl} ${minus(r.x[0])}…${minus(r.x[1])}${yl ? `, ${yl} ${minus(r.y[0])}…${minus(r.y[1])}` : ""}`;
  const spans = a.levels
    .flatMap((level) =>
      a.bases.map((b) => {
        const n = completeness(cells, st.axes, pg.ranges || a.ranges, level, b, fillBases(a));
        const show = level === st.level && b === st.base;
        return (
          `<span data-view="${level}|${b}"${show ? "" : " hidden"}>Over ${esc(plainLabel(bases[b].label))}` +
          (a.levels.length > 1 ? ` (${level === "sheaf" ? "sheaves" : "sections"})` : "") +
          ", " +
          `of the ${n.all} cells in the range shown (${esc(range)}): ${completeText(n)}.</span>`
        );
      }),
    )
    .join("");
  return (
    `<section class="databox" aria-labelledby="databox-${a.id}"><h2 id="databox-${a.id}">About these values</h2>` +
    `<dl class="facts">` +
    `<dt>Source</dt><dd>${source}</dd><dt>Reliability</dt><dd>${reliability}</dd><dt>Completeness</dt><dd ` +
    `data-complete>${spans}</dd></dl></section>`
  );
}

/** The sentence above a grid that answers what a reader came for (SEO audit 2026-12-07, "answer before controls"): which
 *  groups the table gives, over which range, and how many of them have a value, from the same count as "About these
 *  values" (completeness). Plain words; the atlas's description before it names the groups in its notation. */
function answerLine(a, pg, cells, st) {
  const r = (pg.ranges || a.ranges)[st.axes];
  const [xl, yl] = a.mode_labels[st.axes];
  const n = completeness(cells, st.axes, pg.ranges || a.ranges, st.level, st.base, fillBases(a));
  const span = (l, [lo, hi]) => `${l.replace(/ = .*$/, "")} from ${minus(lo)} to ${minus(hi)}`;
  const over =
    a.levels.length > 1
      ? ` over ${plainLabel(bases[st.base].label)}` +
        (a.levels.length > 1 ? ` (${st.level === "sheaf" ? "sheaves" : "groups of sections"})` : "")
      : "";
  const where = `${span(xl, r.x)}${yl ? ` and ${span(yl, r.y)}` : ""}${over}`;
  const v = n.value + n.partial;
  if (!v && !n.local) return `The table below covers ${where}; no group there has a value yet.`;
  return (
    `The table below covers ${where}: ${fmtN(v)} ${v === 1 ? "group has" : "groups have"} a value, each with its ` +
    "source theorem" +
    ((n.local ? `; ${fmtN(n.local)} more only a p-primary or other localized part` : "") +
      `${n.open ? `; ${fmtN(n.open)} ${n.open === 1 ? "is" : "are"} open` : ""}` +
      (n.none + n.rational ? `; ${fmtN(n.none + n.rational)} without a value here yet` : "") +
      ".")
  );
}

/** What a paged atlas holds, on its landing page before the sphere picker (SEO audit 2026-12-07, second round). */
function atlasIntro(a) {
  const v = valuesIn(a),
    n = B.counts.per_atlas[a.id] || 0;
  return v
    ? `The atlas holds ${fmtN(v)} ${atlasWords(a.id)} homotopy groups with a value on ${a.pages.length} spheres, ` +
        `from ${plural(n, "result")}, each with its status and its source down to the theorem; the grid below shows ` +
        "one sphere at a time."
    : `Nothing is catalogued in this atlas yet; the grid shows, for each of its ${a.pages.length} spheres, what ` +
        "the maps from the other atlases say.";
}
/** What the drawer's "Cite this cell" needs (app.js): the atlas's citation, this build, the page's canonical address, and
 *  the atlas and its bases in words (plain) and in TeX (BibTeX). */
const citeData = (a, pg) =>
  JSON.stringify({
    cite: CIT,
    origin: ORIGIN,
    path: pageUrl(a.id, pg.key),
    release: RELEASE,
    commit: VERSION,
    date: VDATE,
    atlas: atlasWords(a.id),
    atlasTex: atlases[a.id].label.replace(/, /g, " ").replace(/^\p{Lu}(?=\p{Ll})/u, (c) => c.toLowerCase()),
    bases: Object.fromEntries(a.bases.map((b) => [b, bases[b].label])),
  }).replace(/</g, "\\u003c");

export function explorerBody(a, pg, isIndex, home = false, afterGrid = "") {
  const htmlIdx = new Map();
  const H = [];
  const h = (latex, where) => {
    if (!htmlIdx.has(latex)) {
      htmlIdx.set(latex, H.length);
      H.push(tex(latex, false, where));
    }
    return htmlIdx.get(latex);
  };
  const used = new Set();
  const W = [];
  const whyIdx = new Map();
  const usedNotes = new Set();
  const usedErrata = new Set();
  const cells = pg.cells.map((c) => {
    const v = {};
    for (const level of a.levels) {
      for (const [base, s] of Object.entries(c.view[level] || {})) {
        if (!s) continue;
        const cand = c.cands[s.c];
        used.add(cand.origin_id);
        if (cand.via && allItems[cand.via]) used.add(cand.via);
        // the cyclic bounds of the open values here, one prime each, as one group (audit B2): ℤ/1365 = ℤ/3 ⊕ … ⊕ ℤ/13
        const cb = combinedBound(c, base, level);
        for (const id of cb?.by || []) if (allItems[id]) used.add(id);
        v[`${level}|${base}`] = {
          h: h(s.latex, `cell of ${a.id}`),
          pl: shownPlain(s),
          st: s.status,
          vf: s.verification,
          o: cand.origin,
          i: cand.origin_id,
          via: cand.via,
          d: s.derived,
          note: cand.note,
          ...leanOf(a, c, cand),
          ...(cand.citations ? { ct: citeInline(cand.citations, cand.origin_id) } : {}),
          ...(cand.localization
            ? { lz: locMark(cand.localization), lzn: locNote(cand.localization, cand.origin_id) }
            : {}),
          ...shownExtras(s, h),
          // the value as an explicit finitely generated group, for the coefficients view (SPEC §13.15)
          ...(s.fg ? { fg: s.fg } : {}),
          // what is known of an open value (SPEC §2.3.1): [contains, surjects onto] as formula indices, the note as HTML,
          // and 1 for `nonzero`
          ...(cand.bounds
            ? (({ contains, surjects_onto, note, nonzero }) => ({
                bd: [
                  (contains || []).map((x) => h(x, `bounds of ${cand.origin_id}`)),
                  (surjects_onto || []).map((x) => h(x, `bounds of ${cand.origin_id}`)),
                  note ? inline(note, cand.origin_id) : null,
                  nonzero ? 1 : 0,
                ],
              }))(absorbed(cand.bounds, cb))
            : {}),
          // [ℤ/N, its summands by prime, the items whose bounds it combines]; the bounds one by one stay under "All values here"
          ...(cb ? { cb: [h(cb.latex, "combined bound"), h(cb.parts, "combined bound"), cb.by] } : {}),
          tp: cand.techniques.filter((t) => t.role === "primary").map((t) => t.id),
          tc: cand.techniques.filter((t) => t.role !== "primary").map((t) => t.id),
          // every other value known on this cell and base, best first (SPEC §13.11: no value is dropped)
          ...(s.others
            ? {
                al: s.others.map((o) =>
                  otherVariant(c.cands[o.c], o, (x) => h(x, `cell of ${a.id}`), leanOf(a, c, c.cands[o.c])),
                ),
              }
            : {}),
        };
      }
    }
    const links = (c.links || []).map((l) => {
      // Open the other atlas over the base the link is evaluated at (a map into this atlas: a base of the other one;
      // a map out of it that keeps the base, stabilization: the same base), or over the only base the map is defined
      // over (real realization: ℝ). Its default base needs no query. app.js linkUrl may put the base shown here instead.
      const lb = l.at_base || ((l.bases || []).length === 1 ? l.bases[0] : null);
      const tb = lb && atlases[l.atlas].bases.includes(lb) && lb !== defaultBase(atlases[l.atlas]) ? lb : null;
      const tid = cellId(l.target, l.source, atlases[l.atlas]);
      return {
        dir: l.dir,
        label: plainLabel(l.label),
        atlas: plainLabel(atlases[l.atlas].label),
        url: `${pageUrl(l.atlas, l.page)}${tb ? `?base=${tb}` : ""}#cell=${tid}`,
        g: h(l.group_tex, "link"),
        val: l.value ? h(l.value, "link value") : null,
        // a localized value says so before it ("⊗ℚ: …"), so that it is not read as the group (UX review 2026-12-06)
        ...(l.value && l.value_localization ? { vl: locMark(l.value_localization) } : {}),
        base: l.at_base ? plainLabel(bases[l.at_base].label) : null,
        // for the corresponding cell when the reader switches atlas (app.js correspond): target atlas, map rank,
        // the base of this atlas the map starts from, and the place in the target's preview
        to: l.atlas,
        r: MAP_RANK(l.map),
        ab: l.dir === "out" ? l.at_base || null : null,
        ...(l.dir === "out" && l.bases ? { abs: l.bases } : {}),
        pv: PREVIEW_XY.get(`${l.atlas}#${tid}`) || null,
        // [what is known, by which item]: app.js names the item by its title (D.items), the id only in the tooltip
        props: (l.props || []).map((p) => [`${propLabel(p)}${afterParen(p)}`, p.by]),
      };
    });
    for (const l of c.links || []) for (const p of l.props || []) if (allItems[p.by]) used.add(p.by);
    const g = {};
    for (const level of a.levels) {
      for (const base of a.bases) {
        const have = v[`${level}|${base}`] || (level === "sections" ? v[`sheaf|${base}`] : null);
        if (have && have.st !== "open_unknown") continue;
        const gu = guessFor(c, base, a.id);
        if (!gu) continue;
        const [latex, why] = gu;
        if (!whyIdx.has(why)) {
          whyIdx.set(why, W.length);
          W.push(why);
        }
        g[`${level}|${base}`] = [h(latex, "wild guess"), whyIdx.get(why)];
      }
    }
    const n = [...notesFor(a.id, c.target, c.source), ...problemsFor(a.id, c.target, c.source)];
    n.forEach((id) => usedNotes.add(id));
    // The notes of the cells a proved isomorphism along suspension ties this cell to, in either direction (Konrad,
    // 2026-12-06): pi_n(S^n) shows the note on stem 0, pi_{n+1}(S^n) in the stable range those on stem 1.
    // Notes of the stable cell a proved, unlocalized suspension isomorphism sends this one to ("via suspension"):
    // only that way round, since a note about an unstable sphere (an exponent, James's orders) says nothing
    // about the stem.
    const vn = [];
    for (const l of c.links || []) {
      if (
        !l.map.startsWith("stab") ||
        l.dir !== "out" ||
        !(l.props || []).some((p) => p.property === "iso" && p.status === "proved" && !p.localization)
      )
        continue;
      for (const id of notesFor(l.atlas, l.target, l.source)) if (!n.includes(id) && !vn.includes(id)) vn.push(id);
    }
    vn.forEach((id) => usedNotes.add(id));
    // What a rule says about the cell without giving a value (an exponent, SPEC §2.4.1): [rule, text, status, bases].
    const x = (c.constraints || []).map((k) => {
      used.add(k.rule);
      return [k.rule, k.text, k.status, k.bases];
    });
    const er = errataFor(a.id, c.target, c.source);
    er.forEach((id) => usedErrata.add(id));
    const cid = cellId(c.target, c.source, a);
    return {
      id: cid,
      t: c.target,
      s: c.source,
      xy: c.xy,
      title: h(c.group_tex, "title"),
      tt: c.group_tex,
      v,
      links,
      g,
      ...(OPEN_IDS.has(`${a.id}#${cid}`) ? { op: 1 } : {}),
      ...coordsOf(a, c),
      ...(n.length ? { n } : {}),
      ...(vn.length ? { vn } : {}),
      ...(x.length ? { x } : {}),
      ...(er.length ? { er } : {}),
    };
  });
  const ranges = pg.ranges || a.ranges;
  // The cell the grid starts at (UX review 2026-12-07, Konrad: "starting focus should show us π₁(S¹) or π_{1,1}(S^{1,1})"):
  // an unstable atlas's π_n(S^n) of the smallest sphere on the page (the source equal to the target, π_{p,q}(S^{p,q}) on a
  // sphere page), a stable atlas's stem 0 (every source index 0).
  const isStart = (c) =>
    a.target_keys.length
      ? a.source_keys.every((k, j) => c.s[k] === c.t[a.target_keys[j]])
      : Object.values(c.s).every((x) => x === 0);
  const tkey = (c) => a.target_keys.map((k) => c.t[k]);
  const start =
    cells.filter(isStart).sort((x, y) => {
      const [p, q] = [tkey(x), tkey(y)];
      const j = p.findIndex((v, i) => v !== q[i]);
      return j < 0 ? 0 : p[j] - q[j];
    })[0]?.id ?? null;
  const D = {
    atlas: a.id,
    openPath: openPath(a.id),
    html: H,
    cells,
    items: allItems,
    bases: a.bases,
    defaultBase: defaultBase(a),
    levels: a.levels,
    modes: a.modes,
    ranges,
    start,
    modeLabels: a.mode_labels,
    techniques: Object.keys(techniques),
    why: W,
    req: REQ,
    baseLabels: Object.fromEntries(a.bases.map((b) => [b, plainLabel(bases[b].label)])),
    // the coefficients view (SPEC §13.15): the primes offered, and the characteristic each base fixes ([exact, at least])
    primes: ATLAS_PRIMES.get(a.id),
    chars: Object.fromEntries(a.bases.map((b) => [b, baseChar(b)])),
    // a base that is the p-completion of the atlas's unlocalized base shows that base's values completed where it has
    // none of its own (SPEC §13.21; the 2-primary base of the classical atlases): {base: [from, p]}
    fill: fillBases(a),
    // the page of the cell's sphere or stem, for the drawer (group pages, SEO audit 2026-12-07)
    ...(groupPages(a) ? { gp: groupPages(a) } : {}),
  };

  // static grid for readers without JavaScript: default state
  const st = parseState("", D);
  const mode = st.axes;
  const { xs, ys, at } = layout(cells, mode, ranges);
  const [xl, yl] = a.mode_labels[mode];
  const rows = ys
    .map(
      (y) =>
        `<tr><th scope="row">${y}</th>` +
        xs
          .map((x) => {
            const c = at.get(x + "," + y);
            const v = c && cellShows(c, st, D.fill).v;
            if (!v) return `<td class="empty"></td>`;
            const url = allItems[v.i]?.url || "#";
            const lz = v.lz ? `<span class="loc" title="${esc(v.lz.w)}">${v.lz.m}</span>` : "";
            const sv = secondValue(v);
            const two = sv ? `<span class="alt" title="${esc(sv.lz.w)}">${sv.lz.m} ${H[sv.ch ?? sv.h]}</span>` : "";
            // the value as plain text ("Z/84 + (Z/2)^2") in the link's name, for screen readers, as in the explorer's grid. Not a
            // second time in the cell (SEO audit 2026-12-07: a hidden copy beside the typeset value made extracted text read
            // "Z/24Z/24", 1,819 times on /); the typeset value carries its _ and ^ in hidden <u> (plainmath.mjs)
            const said = `${v.cpl ?? v.pl}${sv ? `; also ${sv.cpl ?? sv.pl}, ${sv.lz.w}` : ""}`;
            return (
              `<td><a class="cell${sv ? " two" : ""}${v.lz ? " partial" : ""}" href="${url}" data-status="${v.st}" ` +
              `data-origin="${v.o}" aria-label="` +
              esc(`${c.coords}: ${said}; ${STATUS_LABEL[v.st]}`) +
              `">${H[v.ch ?? v.h]}${two}${lz}</a></td>`
            );
          })
          .join("") +
        `</tr>`,
    )
    .join("\n");
  const grid =
    `<caption>Columns: ${esc(xl)}${yl ? `; rows: ${esc(yl)}` : ""}. ` +
    esc(st.level === "sheaf" ? "Sheaves" : "Groups") +
    ` over ${esc(plainLabel(bases[st.base].label))}. <a href="#databox-${a.id}">What the tables cover</a>; <a ` +
    `href="/conventions/">indexing conventions</a>.</caption>\n` +
    `<thead><tr><th scope="col"></th>` +
    xs.map((x) => `<th scope="col">${x}</th>`).join("") +
    `</tr></thead><tbody>${rows}</tbody>`;

  const fs = (legend, inner, show = true) => (show ? `<fieldset><legend>${legend}</legend>${inner}</fieldset>` : "");
  const cats = V.technique_categories
    .map((cat) => {
      const ts = V.techniques.filter((t) => t.category === cat.id && ATLAS_TECHS.get(a.id).has(t.id));
      return ts.length
        ? `<details><summary>${esc(cat.label)} (${ts.length})</summary>` +
            ts
              .map((t) => `<label><input type="checkbox" name="tech" value="${t.id}"> ${esc(t.label)}</label>`)
              .join("") +
            `</details>`
        : "";
    })
    .join("");
  // Folded under the grid (SEO audit 2026-12-07: on a desktop the grid started 700 px down, behind the filters).
  const controls =
    `<details id="filters" class="filters"><summary>Filters: status, proved in Lean, verification, ` +
    `techniques</summary><form id="controls" hidden aria-label="Filters">\n` +
    `<input type="hidden" name="base" value="${st.base}"><input type="hidden" name="level" value="${st.level}">\n` +
    `<input type="hidden" name="coef" value="${st.coef}"><input type="hidden" name="p" value="${st.p}">\n` +
    fs(
      "Axes",
      Object.keys(a.modes)
        .map((m) => `<label><input type="radio" name="axes" value="${m}"> ${esc(a.mode_labels[m][0])}</label>`)
        .join(""),
      Object.keys(a.modes).length > 1,
    ) +
    "\n" +
    (Object.keys(a.modes).length > 1 ? "" : `<input type="hidden" name="axes" value="${Object.keys(a.modes)[0]}">`) +
    "\n" +
    fs(
      "Status",
      STATUS_FILTERS.map(
        ([k, mark, l]) => `<label><input type="checkbox" name="status" value="${k}"> ${mark} ${l}</label>`,
      ).join("") +
        `<label>Verification <select name="verif"><option value="all">all</option>` +
        `<option value="checked">only checked</option></select></label>`,
    ) +
    "\n" +
    fs(
      "Techniques",
      `<label>Highlight the cells that use the techniques ticked below <select name="hl">` +
        `<option value="primary">as their main technique</option>` +
        `<option value="contrib">as main or supporting technique</option>` +
        `<option value="dim">as main or supporting technique, and dim the rest</option></select></label>${cats}<p>` +
        `<button type="button" data-clear-tech>Clear techniques</button></p>`,
    ) +
    "\n" +
    "</form></details>";

  // The sphere selector sits next to the S^{p,q} heading (UX review 2026-12-04: it was a collapsed table at the bottom of
  // the sidebar, clipped, its links bare counts). Every link names its sphere; the count of cells with a value is
  // secondary. A <details> popover: works without JavaScript, scrolls inside itself on a phone.
  let picker = "";
  if (a.paged) {
    const keys = a.target_keys;
    const tgts = a.pages.map((p) => p.target);
    const rowsK = [...new Set(tgts.map((t) => t[keys[1]]))].sort((x, y) => x - y);
    const colsK = [...new Set(tgts.map((t) => t[keys[0]]))].sort((x, y) => x - y);
    // The sphere as its page names it (S^{3,2}; S^{1+σ} in the C₂ atlas), as HTML: KaTeX for 91 links would weigh 100 kB.
    const supTex = (tx) => {
      const m = /^S\^\{(.*)\}$/.exec(tx);
      return m ? m[1].replace(/\\sigma/g, "σ") : null;
    };
    const sup = (t) => `S<sup>${keys.map((k) => t[k]).join(",")}</sup>`;
    const sphereHtml = (p) =>
      supTex(p.sphere_tex) !== null ? `S<sup>${esc(supTex(p.sphere_tex))}</sup>` : esc(plainLabel(p.sphere_tex));
    const sphereAria = (p) =>
      supTex(p.sphere_tex) !== null ? `S^(${supTex(p.sphere_tex)})` : plainLabel(p.sphere_tex);
    picker =
      `<details class="sphere-pick"><summary><span class="sp-label">` +
      sup(Object.fromEntries(keys.map((k) => [k, k]))) +
      `</span> <span class="legend">choose a sphere (${a.pages.length})</span></summary>\n` +
      `<div class="pick-panel"><table><caption class="legend">Rows ${keys[1]}, columns ${keys[0]}. Small number: ` +
      "cells with a value.</caption>\n" +
      `<thead><tr><th scope="col">${keys[1]} \\ ${keys[0]}</th>` +
      colsK.map((x) => `<th scope="col">${x}</th>`).join("") +
      "</tr></thead><tbody>" +
      rowsK
        .map(
          (r) =>
            `<tr><th scope="row">${r}</th>` +
            colsK
              .map((x) => {
                const p = a.pages.find((pp) => pp.target[keys[0]] === x && pp.target[keys[1]] === r);
                if (!p) return "<td></td>";
                const n = PAGE_VALUES.get(`${a.id}#${p.key}`);
                return (
                  `<td><a data-keep-state data-path="${pageUrl(a.id, p.key)}" href="${pageUrl(a.id, p.key)}"` +
                  (p.key === pg.key ? ' aria-current="page"' : "") +
                  ` aria-label="${esc(sphereAria(p))}, ${plural(n, "cell")} with a value">${sphereHtml(p)}<small>` +
                  `${n}</small></a></td>`
                );
              })
              .join("") +
            `</tr>`,
        )
        .join("") +
      `</tbody></table></div></details>`;
  }
  const empty = !(B.counts.per_atlas[a.id] || 0)
    ? `<p class="empty-atlas" role="note"><strong>Nothing is catalogued in this atlas yet.</strong> The grid shows ` +
      "where the maps from the other atlases land (·): open a cell to see what they say about it." +
      (WRITE ? ` Know a value? <a href="${esc(contribUrl({ atlas: a.id }))}">Add information</a>.` : "") +
      "</p>"
    : "";

  const here = [...used].filter((id) => allItems[id]).sort();
  const listing = here.length
    ? "<ul>" +
      here
        .map((id) => {
          const [kind, it] = kindOf(id);
          return (
            `<li><a href="${allItems[id].url}">${titleHtml(it)}</a> <span class="badge">${kind.replace("_", " ")}` +
            `</span> ${statusBadge(it.status)}</li>`
          );
        })
        .join("") +
      "</ul>"
    : "<p>Nothing catalogued here yet. Cells still show what the maps from other atlases say.</p>";
  // the page's title as its heading (SEO audit 2026-12-07, second pass: "Classical, stable" under "Table of classical
  // stable homotopy groups of spheres"). A paged atlas's landing page is the atlas's, not its default sphere's (second
  // round: /motivic-unstable/ was headed "S^{3,2} in Motivic, unstable"): the atlas's heading, what the atlas holds,
  // then the sphere shown with the picker; its sphere pages name the sphere.
  const landing = a.paged && isIndex;
  const heading = !isIndex
    ? `Homotopy groups of ${tex(pg.sphere_tex, false, "h1")}, ${esc(atlasWords(a.id))}`
    : esc(atlasTitle(a.id));
  const hx = home ? "h2" : "h1";
  const answer =
    `<span class="answer">${esc(answerLine(a, pg, cells, st))}</span> Click a cell for its value, status and ` +
    "source, and for what the other atlases say.";
  // The heading and the answer first, then the console and the grid; the filters folded under the grid (SEO audit
  // 2026-12-07, "answer before controls"). `afterGrid`: what the home page shows right under the grid.
  const [fam, kind] = ATLAS_BUTTON[a.id] || [plainLabel(a.label), ""];
  return (
    frame(
      a.id,
      [fam, kind].filter(Boolean).map(esc).join(" · "),
      (landing
        ? `<${hx} class="atlas-heading">${heading}</${hx}>\n` +
          `<p class="lede">${inline(a.description || "", a.id)} ${esc(atlasIntro(a))}</p>\n` +
          `<div class="heading-row"><h2 class="sphere-heading">${tex(pg.sphere_tex, false, "h2")} <span ` +
          `class="legend">one of its ${a.pages.length} spheres</span></h2>${picker}</div>\n` +
          `<p class="lede">${answer}</p>`
        : `<div class="heading-row"><${hx} class="atlas-heading">${heading}</${hx}>${picker}</div>
<p class="lede">${inline(a.description || "", a.id)} ${answer}</p>`) +
        "\n" +
        `${consoleBar(a)}`,
    ) +
    "\n" +
    `<div class="explorer">\n` +
    `${empty}<p class="nojs legend">Without JavaScript the grid shows the default view; each cell links to its ` +
    "source.</p>\n" +
    `<div class="gridwrap"><table id="grid" class="grid" data-src="` +
    dataModule(a.paged ? `${a.path}-${pg.key}` : a.path, D) +
    `" data-preview="${PREVIEW_SRC}">${grid}</table></div>\n` +
    `${afterGrid}<p id="counter" aria-live="polite"></p>\n` +
    `${controls}\n` +
    `<details class="grid-legend"><summary>What the marks in the cells mean</summary><p class="legend">` +
    `<span class="lg">✓ proved in the literature</span> <span class="lg">` +
    `<span class="lean-mark">Lean</span> proved in Lean too (the cell's own statement), on a tinted cell</span> ` +
    `<span class="lg">✓* announced: stated without a published proof</span> <span class="lg">◐ conditional</span> ` +
    `<span class="lg">◇ conjecture</span> <span class="lg">? open / unknown</span> <span class="lg">dotted ` +
    `underline: unverified</span> <span class="lg">“sh”: sheaf shown in the sections view</span> <span ` +
    `class="lg">↔: value carried over from another atlas, or from another base by a base rule</span> <span ` +
    `class="lg">∧₂: 2-complete value, ∧₂,η: completed at 2 and η (not the 2-complete group), ℚ: rationalized ` +
    "value, [1/p]: characteristic inverted; muted with the mark before it when the cell has no integral value (not " +
    `the group), as a small second line under the integral value when it has both</span> <span class="lg">†: holds ` +
    "only with more hypotheses on the base (char ≠ 2, k nonreal, …); the drawer names them</span> <span " +
    `class="lg">Coeff. ℚ, ℤ₍ₚ₎, ∧ₚ, [1/char]: a value proved for that localization, else one the atlas computes ` +
    "from an explicit integral value (mark in colour), else the integral value, muted (mark ℤ); ⚠: a proved value " +
    `differs from the computed one</span> <span class="lg">·: empty here, linked to another atlas</span> <span ` +
    `class="lg">hatched: nothing catalogued (click for details)</span> <span class="lg">` +
    `<span class="lg-sel">framed</span>: selected; the atlas buttons above open the corresponding cell</span></p>\n` +
    `<p class="legend">All of it, with the status words and the indexing: <a ` +
    `href="/conventions/#legend-of-the-grid">conventions</a>.</p></details>\n` +
    `${dataBox(a, pg, cells, here, st)}\n` +
    `${groupIndex(a)}<h2>Results used here</h2>${listing}\n` +
    "</div>\n" +
    `<aside id="drawer" hidden aria-label="Cell details"><div class="drawer-head"><h2 class="drawer-title">` +
    `</h2><button type="button" data-copy-link hidden>Copy link</button>` +
    `<button type="button" data-close>Close</button></div><div data-body></div></aside>\n` +
    `<script type="application/json" id="cite-data">${citeData(a, pg)}</script>\n` +
    `${here.map(itemTemplate).join("\n")}\n` +
    [...usedNotes]
      .sort()
      .map((id) => (PROBLEMS_BY_ID[id] ? problemTemplate(id) : noteTemplate(id)))
      .join("\n") +
    "\n" +
    `${[...usedErrata].sort().map(erratumTemplate).join("\n")}`
  );
}
