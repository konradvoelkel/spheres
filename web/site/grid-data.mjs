// The data module of a grid: its cells with their values, links, guesses and notes, for the explorer in the browser.
// Formulas are typeset once and named by their index in `html`.
import { orderText } from "../assets/grid-core.js";
import { absorbed, combinedBound } from "../lib/groups.mjs";
import { leanAnchor } from "../lib/lean.mjs";
import { strongest } from "../lib/map-props.mjs";
import { inline, tex } from "../lib/md.mjs";
import { afterText, isOwn, leanProved, propWords } from "./badges.mjs";
import { atlases, B, bases, CELL_OF, cellId, LEAN_BY, LN, maps, OPEN_IDS, techniques, V } from "./bundle.mjs";
import { ATLAS_PRIMES, baseChar, defaultBase, fillBases, guessFor, locMark, MAP_RANK } from "./console.mjs";
import { generatorsLine, lieGroupLine, motivicLine, realLine, unstableLine } from "./elements.mjs";
import { errataFor } from "./errata.mjs";
import { groupPages } from "./group-index.mjs";
import { cellUrl, kindOf, OPEN_SPLIT, openPath, pageUrl, titlePlain } from "./links.mjs";
import { notesFor } from "./notes.mjs";
import { problemsFor } from "./problems.mjs";
import { citeInline } from "./sources.mjs";
import { allItems } from "./templates.mjs";
import { plainLabel } from "./text.mjs";

// The generators of a group, where the atlas has them (SPEC §13.52, §13.53).
const gens = (atlas, c, base) =>
  atlas === "classical_stable" && base === "integral"
    ? generatorsLine(c.source.k)
    : atlas === "classical_unstable"
      ? unstableLine(c.target.n, c.source.i - c.target.n)
      : atlas === "motivic_stable" && base === "C"
        ? motivicLine(c.source.s, c.source.w)
        : atlas === "motivic_stable" && base === "R"
          ? realLine(c.source.s, c.source.w)
        : atlas === "classical_su" || atlas === "classical_sp"
          ? lieGroupLine(atlas, c.target.n, c.source.i)
          : "";
// The localization's note as HTML (it may hold TeX: "the groups tensored with $\mathbb{Q}$", UX review 2026-12-06).
const locNote = (loc, where) => (loc.note ? inline(loc.note, where) : null);
// What the bundle adds to a shown value (build_browser_data.finish, UX review 2026-12-06): the value as the source
// prints it where the site shows it tidied (hp), the cell symbols read from other atlases ([symbol, value, item]: rd),
// and the hypotheses on the base the item needs and the base shown lacks (rq).
const shownExtras = (o, h) => ({
  ...(o.printed ? { hp: h(o.printed, "as printed") } : {}),
  ...(o.read ? { rd: o.read.map(([sym, val, by]) => [h(sym, "read from"), h(val, "read from"), by]) } : {}),
  ...(o.requires ? { rq: o.requires } : {}),
  // the grid cell's form of a long value by prime, its invariant factors (Konrad, 2026-12-07; web/assets/cells.js cellHtml)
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
  // the statements are about the groups of matrices of a size n; the stable group is not one of them
  if (Object.values(c.target || {}).includes("inf")) return {};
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
/** Whether a value is the atlas's own conclusion: that of its item, or of the item it was carried from. */
export const ownValue = (cand) => [cand.origin_id, cand.via, cand.root].some((id) => id && isOwn(kindOf(id)[1]));
const PAGE_OF = new Map(
  B.atlases.flatMap((a) =>
    a.pages.flatMap((pg) => pg.cells.map((c) => [`${a.id}#${cellId(c.target, c.source, a)}`, pg.key])),
  ),
);
/** The maps a copied value went along, by name; the last step is the item itself where it is a base rule or a sequence. */
const chainWords = (cand) =>
  cand.chain
    .filter((id) => id !== cand.origin_id)
    .map((id) => plainLabel(maps[id]?.label ?? titlePlain(kindOf(id)[1])))
    .join(", then ");
const HOW_KIND = [
  ["transported", "map"],
  ["carried to another base", "base"],
  ["ℓ-completed", "completion"],
  ["isomorphic by exactness", "exact"],
  ["0 between two zero groups", "zero"],
];
/** How a copied value came here, for the drawer: the kind of the last step, the maps before it by name, and the group it
 *  started from with its address and base (scripts/atlas/model.py carry). null for any other value. */
function howCopied(cand, h) {
  if (cand.origin !== "transport" || !cand.start) return null;
  const kind = HOW_KIND.find(([start]) => cand.note?.startsWith(start))?.[1];
  if (!kind) throw new Error(`grid-data: no words for the copied value "${cand.note}"`);
  const { atlas, target, source, base } = cand.start;
  const key = `${atlas}#${cellId(target, source, atlases[atlas])}`;
  const from = CELL_OF.get(key);
  return {
    k: kind,
    m: chainWords(cand),
    ...(from
      ? {
          g: h(from.group_tex, "copied from"),
          u: cellUrl(atlas, PAGE_OF.get(key), target, source).replace(
            "#",
            base === defaultBase(atlases[atlas]) ? "#" : `?base=${base}#`,
          ),
          a: plainLabel(atlases[atlas].label),
          ...(base === "integral" ? {} : { b: plainLabel(bases[base].label) }),
        }
      : {}),
    r: cand.root,
  };
}
/** Another value of a cell: formula index, status, verification, origin, item, how derived, localization. */
function otherVariant(cand, o, h, lean = {}) {
  return {
    h: h(o.latex),
    pl: shownPlain(o),
    st: o.status,
    vf: o.verification,
    o: cand.origin,
    i: cand.origin_id,
    ...lean,
    ...(ownValue(cand) ? { ow: 1 } : {}),
    ...(cand.via ? { via: cand.via } : {}),
    ...(cand.origin === "transport" && cand.chain ? { vw: chainWords(cand) } : {}),
    ...(o.derived ? { d: o.derived } : {}),
    ...(o.fg ? { fg: o.fg } : {}),
    ...(cand.localization ? { lz: locMark(cand.localization) } : {}),
    ...shownExtras(o, h),
    // an open value's bounds, so that the drawer lists "contains ℤ/65520" rather than "?" (the image of J, stem 23)
    ...(cand.bounds && (cand.bounds.contains?.length || cand.bounds.surjects_onto?.length || cand.bounds.order)
      ? {
          bd: [
            (cand.bounds.contains || []).map((x) => h(x)),
            (cand.bounds.surjects_onto || []).map((x) => h(x)),
            null,
            0,
            ...orderOf(cand.bounds, cand.origin_id),
          ],
        }
      : {}),
    // a bound that only says `nonzero` (Ivanov–Mikhailov–Wu on π₃(S²)): "≠ 0", not "?" beside the proved ℤ
    // (UX review 2026-12-06)
    ...(cand.bounds?.nonzero ? { nz: 1 } : {}),
  };
}
/** A cell's indices the same way in every atlas (UX review 2026-12-04): first those of the group and the sphere, in the
 *  atlas's own order (coords: also the start of every cell's aria-label), then the derived ones the grid's axes use (cx),
 *  without the layout-only "row" of the stable atlases and "group" of the exceptional one. */
export function coordsOf(a, c) {
  const own = [...a.source_keys, ...a.target_keys]; // as in π_i(S^n): the group, then the sphere
  const fmt = (ks) =>
    ks
      .filter((k) => k in c.coords)
      .map((k) => `${k} = ${c.coords[k] === "inf" ? "∞" : c.coords[k]}`)
      .join(", ");
  const rest = Object.keys(c.coords)
    .filter((k) => !own.includes(k) && k !== "row" && k !== "group")
    .sort();
  return { coords: fmt(own), ...(rest.length ? { cx: fmt(rest) } : {}) };
}

/** What is said of the order of an open value, as HTML, in a list; an empty list without it. */
const orderOf = ({ order }, id) => (order ? [inline(orderText(order), id)] : []);
/** The bounds of an open value (SPEC §2.3.1): [contains, surjects onto] as formula indices, the note as HTML, 1 for
 *  `nonzero`, and the order as HTML where one is stated. */
function boundsOf({ contains, surjects_onto: onto, note, nonzero, order }, id, h) {
  const indices = (xs) => (xs || []).map((x) => h(x, `bounds of ${id}`));
  return [indices(contains), indices(onto), note ? inline(note, id) : null, nonzero ? 1 : 0, ...orderOf({ order }, id)];
}

/** The orders of p-primary torsion that other bases of the atlas state (Baer's, on the 2-primary base): what they say holds
 *  for the group itself, so the drawer gives it on the default base too (Konrad, 2026-12-23): {level: [[HTML, item]]},
 *  the narrowest first, with 1 where the atlas concludes it. */
function ordersElsewhere(a, c) {
  const out = {};
  for (const level of a.levels)
    for (const [base, s] of Object.entries(c.view[level] || {})) {
      if (!s || base === defaultBase(a)) continue;
      const found = [s, ...(s.others || [])]
        .map((o) => c.cands[o.c])
        .filter((x) => x.bounds?.order)
        .map((x) => [orderOf(x.bounds, x.origin_id)[0], x.origin_id, ...(ownValue(x) ? [1] : [])]);
      if (found.length) out[level] ??= found.filter(([, id], i) => found.findIndex(([, y]) => y === id) === i);
    }
  return out;
}

/** Collects the data of one page's grid, and which items, notes and errata its drawer needs. */
class GridData {
  html = [];
  why = [];
  texts = [];
  used = new Set();
  notes = new Set();
  errata = new Set();
  #index = { html: new Map(), why: new Map(), texts: new Map() };

  constructor(atlas) {
    this.a = atlas;
  }

  /** The index of x in one of the three lists, added when it is new. */
  #add(list, x, make = () => x) {
    const index = this.#index[list];
    if (!index.has(x)) {
      index.set(x, this[list].length);
      this[list].push(make());
    }
    return index.get(x);
  }

  formula = (latex, where) => this.#add("html", latex, () => tex(latex, false, where));

  /** A longer text as HTML: the same one stands on many cells (the note on a completion on 15,000), so each is kept once. */
  text = (html) => this.#add("texts", html);

  cell(c) {
    const { a } = this;
    const values = this.values(c);
    const links = (c.links || []).map((l) => this.link(l));
    for (const l of c.links || []) for (const p of l.props || []) if (allItems[p.by]) this.used.add(p.by);
    const guesses = this.guesses(c, values);
    const own = [...notesFor(a.id, c.target, c.source), ...problemsFor(a.id, c.target, c.source)];
    const viaSuspension = suspensionNotes(c, own);
    for (const id of [...own, ...viaSuspension]) this.notes.add(id);
    // What a rule says about the cell without giving a value (an exponent, SPEC §2.4.1): [rule, text, status, bases].
    const constraints = (c.constraints || []).map((k) => [k.rule, k.text, k.status, k.bases]);
    for (const [rule] of constraints) this.used.add(rule);
    const errata = errataFor(a.id, c.target, c.source);
    for (const id of errata) this.errata.add(id);
    const id = cellId(c.target, c.source, a);
    const orders = ordersElsewhere(a, c);
    for (const [, by] of Object.values(orders).flat()) this.used.add(by);
    return {
      id,
      t: c.target,
      s: c.source,
      xy: c.xy,
      title: this.formula(c.group_tex, "title"),
      tt: c.group_tex,
      v: values,
      links,
      g: guesses,
      ...(OPEN_IDS.has(`${a.id}#${id}`) ? { op: 1 } : {}),
      ...coordsOf(a, c),
      ...(own.length ? { n: own } : {}),
      ...(viaSuspension.length ? { vn: viaSuspension } : {}),
      ...(constraints.length ? { x: constraints } : {}),
      ...(errata.length ? { er: errata } : {}),
      ...(Object.keys(orders).length ? { od: orders } : {}),
    };
  }

  /** The value shown per level and base: {"sections|C": …}. */
  values(c) {
    const values = {};
    for (const level of this.a.levels)
      for (const [base, s] of Object.entries(c.view[level] || {}))
        if (s) values[`${level}|${base}`] = this.value(c, level, base, s);
    return values;
  }

  value(c, level, base, s) {
    const { a, used, formula: h } = this;
    const cand = c.cands[s.c];
    const id = cand.origin_id;
    used.add(id);
    const copied = howCopied(cand, h);
    if (copied && allItems[copied.r]) used.add(copied.r);
    if (cand.via && allItems[cand.via]) used.add(cand.via);
    // the cyclic bounds of the open values here, one prime each, as one group (audit B2): ℤ/1365 = ℤ/3 ⊕ … ⊕ ℤ/13
    const cb = combinedBound(c, base, level);
    for (const by of cb?.by || []) if (allItems[by]) used.add(by);
    const generators = gens(a.id, c, base);
    const techniques = (primary) => cand.techniques.filter((t) => (t.role === "primary") === primary).map((t) => t.id);
    return {
      h: h(s.latex, `cell of ${a.id}`),
      pl: shownPlain(s),
      st: s.status,
      vf: s.verification,
      o: cand.origin,
      i: id,
      via: cand.via,
      d: s.derived,
      ...(copied ? { hw: copied } : cand.note ? { note: inline(cand.note, id) } : {}),
      ...(generators ? { gn: this.text(generators) } : {}),
      ...leanOf(a, c, cand),
      ...(ownValue(cand) ? { ow: 1 } : {}),
      ...(cand.citations ? { ct: citeInline(cand.citations, id) } : {}),
      ...(cand.localization ? { lz: locMark(cand.localization), lzn: this.text(locNote(cand.localization, id)) } : {}),
      ...shownExtras(s, h),
      // the value as an explicit finitely generated group, for the coefficients view (SPEC §13.15)
      ...(s.fg ? { fg: s.fg } : {}),
      ...(cand.bounds ? { bd: boundsOf(absorbed(cand.bounds, cb), id, h) } : {}),
      // [ℤ/N, its summands by prime, the items whose bounds it combines]; the bounds one by one stay under "All values
      // here"
      ...(cb ? { cb: [h(cb.latex, "combined bound"), h(cb.parts, "combined bound"), cb.by] } : {}),
      tp: techniques(true),
      tc: techniques(false),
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

  link(l) {
    const { formula: h } = this;
    const other = atlases[l.atlas];
    // Open the other atlas over the base the link is evaluated at (a map into this atlas: a base of the other one;
    // a map out of it that keeps the base, stabilization: the same base), or over the only base the map is defined
    // over (real realization: ℝ). Its default base needs no query. cell-links.js linkUrl may put the base shown here
    // instead.
    const at = l.at_base || ((l.bases || []).length === 1 ? l.bases[0] : null);
    const base = at && other.bases.includes(at) && at !== defaultBase(other) ? at : null;
    const id = cellId(l.target, l.source, other);
    const known = strongest(l.props || [], afterText);
    return {
      dir: l.dir,
      label: plainLabel(l.label),
      atlas: plainLabel(other.label),
      url: `${pageUrl(l.atlas, l.page)}${base ? `?base=${base}` : ""}#cell=${id}`,
      g: h(l.group_tex, "link"),
      val: l.value ? h(l.value, "link value") : null,
      // a localized value says so before it ("⊗ℚ: …"), so that it is not read as the group (UX review 2026-12-06)
      ...(l.value && l.value_localization ? { vl: locMark(l.value_localization) } : {}),
      base: l.at_base ? plainLabel(bases[l.at_base].label) : null,
      // for the corresponding cell when the reader switches atlas (grid-core.js correspond): target atlas, map rank,
      // the base of this atlas the map starts from
      to: l.atlas,
      r: MAP_RANK(l.map),
      ab: l.dir === "out" ? l.at_base || null : null,
      ...(l.dir === "out" && l.bases ? { abs: l.bases } : {}),
      // [what is known, by which item]: the drawer names the item by its title (D.items), the id only in the tooltip
      // the strongest statements first; `more`: how many weaker ones and further sources follow them
      props: [...known.main, ...known.more].map((p) => [propWords(p), p.by]),
      ...(known.more.length ? { more: known.more.length } : {}),
    };
  }

  /** The wild guess per level and base where no value is known: [formula index, index of the reason]. */
  guesses(c, values) {
    const { a } = this;
    const guesses = {};
    for (const level of a.levels)
      for (const base of a.bases) {
        const known = values[`${level}|${base}`] || (level === "sections" ? values[`sheaf|${base}`] : null);
        if (known && known.st !== "open_unknown") continue;
        const guess = guessFor(c, base, a.id);
        if (!guess) continue;
        const [latex, why] = guess;
        guesses[`${level}|${base}`] = [this.formula(latex, "wild guess"), this.#add("why", why)];
      }
    return guesses;
  }
}

/** The notes of the stable cell that a proved, unlocalized suspension isomorphism sends this one to ("via suspension";
 *  Konrad, 2026-12-06: pi_n(S^n) shows the note on stem 0, pi_{n+1}(S^n) in the stable range those on stem 1). Only that
 *  way round, since a note about an unstable sphere (an exponent, James's orders) says nothing about the stem. */
function suspensionNotes(c, own) {
  const isSuspensionIso = (l) =>
    l.map.startsWith("stab") &&
    l.dir === "out" &&
    (l.props || []).some((p) => p.property === "iso" && p.status === "proved" && !p.localization);
  const ids = (c.links || []).filter(isSuspensionIso).flatMap((l) => notesFor(l.atlas, l.target, l.source));
  return [...new Set(ids)].filter((id) => !own.includes(id));
}

/** The cell the grid starts at (UX review 2026-12-07, Konrad: "starting focus should show us π₁(S¹) or π_{1,1}(S^{1,1})"):
 *  an unstable atlas's π_n(S^n) of the smallest sphere on the page (the source equal to the target, π_{p,q}(S^{p,q}) on a
 *  sphere page), a stable atlas's stem 0 (every source index 0). */
function startCell(a, cells) {
  const isStart = (c) =>
    a.target_keys.length
      ? a.source_keys.every((k, j) => c.s[k] === c.t[a.target_keys[j]])
      : Object.values(c.s).every((x) => x === 0);
  const smaller = (x, y) => {
    const k = a.target_keys.find((key) => x.t[key] !== y.t[key]);
    return k === undefined ? 0 : x.t[k] - y.t[k];
  };
  return cells.filter(isStart).sort(smaller)[0]?.id ?? null;
}

// The part of a large grid that is drawn first, [last x, last y]: the explorer adds the rest when the reader gets there
// (explorer.js, grow); the table without JavaScript ends there (explorer.mjs), as a page may have 2 MB.
const FIRST_PART = { classical_unstable: [73, 35] };

/** The data module D of a page's grid, with the ids of the items, notes and errata the page must carry for it. */
export function gridData(a, pg) {
  const data = new GridData(a);
  const cells = pg.cells.map((c) => data.cell(c));
  const D = {
    atlas: a.id,
    openPath: openPath(a.id),
    // the open cells of the larger spheres are on a second page: [first n of it, its path]
    ...(OPEN_SPLIT[a.id] ? { openRest: [OPEN_SPLIT[a.id], openPath(a.id, { n: OPEN_SPLIT[a.id] })] } : {}),
    html: data.html,
    cells,
    items: allItems,
    bases: a.bases,
    defaultBase: defaultBase(a),
    // the bases of every atlas, for the links into it (cell-links.js linkUrl)
    atlases: Object.fromEntries(B.atlases.map((o) => [o.id, { bases: o.bases, defaultBase: defaultBase(o) }])),
    levels: a.levels,
    modes: a.modes,
    ranges: pg.ranges || a.ranges,
    start: startCell(a, cells),
    ...(FIRST_PART[a.id] ? { first: FIRST_PART[a.id] } : {}),
    modeLabels: a.mode_labels,
    ...(a.row_names ? { rowNames: a.row_names } : {}),
    techniques: Object.keys(techniques),
    why: data.why,
    texts: data.texts,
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
  return {
    D,
    items: [...data.used].filter((id) => allItems[id]).sort(),
    notes: [...data.notes].sort(),
    errata: [...data.errata].sort(),
  };
}
