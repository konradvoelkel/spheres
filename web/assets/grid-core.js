// Pure grid logic shared by the browser (app.js) and the Node tests. No DOM here.
import { COEFS, NEEDS_PRIME, applyCoef } from "./coef.js";
// `D` describes one atlas page: {bases, defaultBase?, levels, modes: {mode: [x, y]}, ranges: {mode: {x, y}}, techniques}.

export const STATUSES = ["proved", "announced", "conditional", "conjecture", "open_unknown"];

export function defaults(D) {
  // Groups of sections first: they are what a paper states; the sheaf view is one click away (Konrad, 2026-12-04).
  const level = D.levels.includes("sections") ? "sections" : D.levels[0];
  // the base the atlas opens on (atlas.yaml default_base), else its first
  return { base: D.bases.includes(D.defaultBase) ? D.defaultBase : D.bases[0], level, axes: Object.keys(D.modes)[0], hl: "primary", verif: "all", coef: "Z", p: 2 };
}

/** URL query -> state. Unknown values fall back to the atlas's defaults; nothing from the URL is trusted further. */
export function parseState(search, D) {
  const q = new URLSearchParams(search);
  const def = defaults(D);
  const allowed = { base: D.bases, level: D.levels, axes: Object.keys(D.modes), hl: ["primary", "contrib", "dim"], verif: ["all", "checked"] };
  const pick = (k) => (allowed[k].includes(q.get(k)) ? q.get(k) : def[k]);
  const list = (k, ok) => (q.get(k) || "").split(",").filter((x) => ok.includes(x));
  // the coefficients view (SPEC §13.15): ?coef=Q|loc|comp|inv, and ?p=<prime> for loc and comp
  const primes = (D.primes || [2]).map(String);
  const coef = COEFS.includes(q.get("coef")) && (q.get("coef") !== "inv" || Object.values(D.chars || {}).some(Boolean)) ? q.get("coef") : def.coef;
  return {
    base: pick("base"), level: pick("level"), axes: pick("axes"), hl: pick("hl"), verif: pick("verif"),
    coef, p: primes.includes(q.get("p")) ? Number(q.get("p")) : def.p,
    statuses: new Set(q.has("status") ? list("status", STATUSES) : STATUSES),
    techs: new Set(list("tech", D.techniques)),
  };
}

export function serializeState(st, D) {
  const def = defaults(D);
  const q = new URLSearchParams();
  for (const k of ["base", "level", "axes", "hl", "verif", "coef"]) if (st[k] !== def[k]) q.set(k, st[k]);
  if (NEEDS_PRIME.has(st.coef) && st.p !== def.p) q.set("p", String(st.p));
  if (st.statuses.size !== STATUSES.length) q.set("status", STATUSES.filter((s) => st.statuses.has(s)).join(","));
  if (st.techs.size) q.set("tech", [...st.techs].sort().join(","));
  const s = q.toString();
  return s ? "?" + s : "";
}

/** The variant a cell shows for a state; sections fall back to the sheaf value, marked as such. */
export function variantFor(cell, st) {
  const own = cell.v[st.level + "|" + st.base];
  if (own) return { ...own, fallback: false };
  if (st.level === "sections") {
    const sh = cell.v["sheaf|" + st.base];
    if (sh) return { ...sh, fallback: true };
  }
  return null;
}

/** Where a cell's [x, y] sits in the grid: as it is, or, in a range with `wrap` (a one-row atlas laid out in rows of
 *  `wrap` columns: the stable stems, SEO audit 2026-12-07), [x − row, row] with row = x rounded down to a multiple of
 *  `wrap`: stem 61 is in row 60, column +1. */
export function place(xy, r) {
  if (!r?.wrap) return xy;
  const row = Math.floor(xy[0] / r.wrap) * r.wrap;
  return [xy[0] - row, row];
}

/** Columns and rows for a mode; rows run top-down from the largest y. With `wrap` (place): columns 0 … wrap − 1, rows
 *  top-down from the smallest, and `out`, the places ("x,y") outside the range, which hold no cell. */
export function layout(cells, mode, ranges) {
  const r = ranges[mode];
  if (r.wrap) {
    const w = r.wrap;
    const [lo, hi] = [place([r.x[0], 0], r)[1], place([r.x[1], 0], r)[1]];
    const xs = Array.from({ length: w }, (_, i) => i);
    const ys = Array.from({ length: (hi - lo) / w + 1 }, (_, i) => lo + i * w);
    const out = new Set();
    for (const y of ys) for (const x of xs) if (x + y < r.x[0] || x + y > r.x[1]) out.add(x + "," + y);
    const at = new Map(cells.map((c) => [place(c.xy[mode], r).join(","), c]));
    return { xs, ys, at, out };
  }
  const xs = Array.from({ length: r.x[1] - r.x[0] + 1 }, (_, i) => r.x[0] + i);
  const ys = Array.from({ length: r.y[1] - r.y[0] + 1 }, (_, i) => r.y[1] - i);
  const at = new Map(cells.map((c) => [c.xy[mode][0] + "," + c.xy[mode][1], c]));
  return { xs, ys, at };
}

/** "hl" | "dim" | "" for a variant under the technique selection. */
export function techClass(variant, st) {
  if (!st.techs.size || !variant) return "";
  const prim = variant.tp || [];
  const cont = variant.tc || [];
  const hit = prim.some((t) => st.techs.has(t)) || (st.hl !== "primary" && cont.some((t) => st.techs.has(t)));
  if (hit) return "hl";
  return st.hl === "dim" ? "dim" : "";
}

export function visible(variant, st) {
  if (!variant) return false;
  if (!st.statuses.has(variant.st)) return false;
  if (st.verif === "checked" && variant.vf === "unverified") return false;
  return true;
}

/** Counts for the live counter: on this page, and over all catalogued results. */
export function counts(cells, items, st) {
  let shown = 0;
  let hit = 0;
  for (const c of cells) {
    const v = variantFor(c, st);
    if (!visible(v, st)) continue;
    shown++;
    if (techClass(v, st) === "hl") hit++;
  }
  let itemHit = 0;
  for (const it of Object.values(items)) {
    const ts = st.hl === "primary" ? it.tp : [...it.tp, ...it.tc];
    if (ts.some((t) => st.techs.has(t))) itemHit++;
  }
  return { shown, hit, itemHit, items: Object.keys(items).length };
}

/** The cell id a link points to (its URL ends in #cell=<id>). */
export const linkCellId = (l) => l.url.slice(l.url.indexOf("#cell=") + 6);

/**
 * The cell of another atlas that corresponds to a selected cell, chosen from the cell's recorded links into that
 * atlas, or null when there is none (no guessing). Several links compete when a map has several cells on one side
 * (stabilization: many unstable cells over one stem) or when two maps go the same way (complex and real realization).
 * Ranked, in order: the cell this one was reached from (`last`: a round trip comes back where it started); a map that starts
 * from the base shown here (real realization over ℝ); the map's rank (stabilization, then complex realization or
 * underlying, then the others; `l.r` from build.mjs MAP_RANK); the same value as the cell shown here; the smallest indices
 * (together, over one stable stem: the first unstable cell in the stable range, Freudenthal).
 */
export function correspond(cell, variant, st, to, last = null) {
  const key = (l) => [
    last && linkCellId(l) === last ? 0 : 1,
    l.ab === st.base ? 0 : (l.abs || []).includes(st.base) ? 1 : 2,
    l.r ?? 9,
    variant && l.val !== null && l.val === variant.h ? 0 : 1,
    ...linkCellId(l).split(/[._]/).filter((x) => x !== "").map(Number),
  ];
  const before = (a, b) => {
    for (let j = 0; j < Math.max(a.length, b.length); j++) if ((a[j] ?? -Infinity) !== (b[j] ?? -Infinity)) return (a[j] ?? -Infinity) < (b[j] ?? -Infinity);
    return false;
  };
  let best = null;
  let bestKey = null;
  for (const l of cell?.links || []) {
    if (l.to !== to) continue;
    const k = key(l);
    if (!bestKey || before(k, bestKey)) { best = l; bestKey = k; }
  }
  return best;
}

/**
 * The localized value a cell shows on a second line under its main value (SPEC §13.11, Konrad 2026-12-04: "Why does
 * anyone have to 'win'? Can we not have both?"): the best-ranked other value with a localization marker that the main
 * value does not carry, or null.
 */
export function secondValue(variant) {
  if (!variant?.al) return null;
  // a rationalized value is not a second line: it belongs to the ℚ view (SPEC §13.20). Nor is a localized zero: "∧₅ 0"
  // under an open "?" read as the answer (π^s₁₂₆, cross-check of 2026-12-06); that a p-part vanishes stays in the drawer
  return variant.al.find((o) => o.lz && o.lz.k !== "rationalization" && o.lz.m !== variant.lz?.m && o.pl !== "0") || null;
}

const isRational = (x) => x?.lz?.k === "rationalization";

/**
 * What a grid cell shows for a state (SPEC §13.15, §13.20, §13.21). Returns {full, v, filled}:
 *  - full: the cell's variant as variantFor gives it (the drawer lists all its values);
 *  - v: the value the grid shows, or null. Outside the ℚ view a rationalized value is not shown in the grid: the next
 *    value that is not rationalized takes its place, and with none the cell looks empty (the drawer still has it);
 *  - filled: on a base that is the p-completion of another (`fill[base] = [from, p]`, the 2-primary base of the classical
 *    atlases), a cell with no value of its own shows the p-completion of the integral value on `from`, computed by the
 *    atlas: {x (the integral value), g (the group, coef.js form), p}. Only in the views ℤ and ∧ₚ for the same p.
 */
export function cellShows(cell, st, fill) {
  const full = variantFor(cell, st);
  let v = full;
  if (v && st.coef !== "Q" && isRational(v)) {
    const rest = (v.al || []).filter((x) => !isRational(x));
    v = rest.length ? { ...rest[0], al: [v, ...rest.slice(1), ...(v.al || []).filter((x) => isRational(x))], fallback: full.fallback } : null;
  }
  const f = fill?.[st.base];
  if (!v && f && (st.coef === "Z" || (st.coef === "comp" && st.p === f[1]))) {
    const from = variantFor(cell, { ...st, base: f[0] });
    const x = from && [from, ...(from.al || [])].find((y) => !y.lz && y.fg);
    const g = x && applyCoef(x.fg, "comp", f[1], null);
    if (g) return { full, v: null, filled: { x, g, p: f[1] } };
  }
  return { full, v, filled: null };
}

/**
 * What a link knows about its map, with rules that differ only in the completion prime merged (batch 1 of 2026-12-06:
 * the τ-local region after 2-, 3-, 5- and 7-completion made one link four lines long). props: [[what, by]] from
 * build.mjs; title(by): the item's title. Returns [{what, by}] for a single property and
 * [{what: "… (after p-completion)", title (the shared title without its prime), primes: [[p, by]]}] for a merged group.
 * Only properties of the form "X (after N-completion)" whose items' titles agree once the prime is cut off are merged.
 */
export function mergePrimes(props, title) {
  const RE = /^(.*) \(after (\d+)-completion\)$/;
  const cut = (t) => String(t || "").replace(/,? after \d+-completion.*$/, "");
  const out = [];
  const at = new Map();
  for (const [what, by] of props) {
    const m = RE.exec(what);
    const key = m && `${m[1]}\u0000${cut(title(by))}`;
    if (m && cut(title(by)) !== String(title(by) || "") && at.has(key)) {
      at.get(key).primes.push([Number(m[2]), by]);
      continue;
    }
    const e = { what, by };
    if (m && cut(title(by)) !== String(title(by) || "")) {
      e.group = { what: `${m[1]} (after p-completion)`, title: cut(title(by)), primes: [[Number(m[2]), by]] };
      at.set(key, e.group);
    }
    out.push(e);
  }
  return out.map((e) => (e.group && e.group.primes.length > 1 ? e.group : { what: e.what, by: e.by }));
}

/**
 * A value's bounds as one line: "nonzero; contains ℤ/24; surjects onto ℤ/2 — note". items: the "contains …" and
 * "surjects onto …" phrases, already formatted; note: the note as it is shown (HTML), noteText: its words, to test. A
 * note that itself begins with "nonzero" says it, so the bare word is left out and the note comes first: the row of
 * π₂₆(S²) read "nonzero — nonzero (Ivanov–Mikhailov–Wu, Theorem 1) …" (audit A2, 2026-12-08).
 */
export function boundsLine(nz, items, note, noteText = note) {
  const says = nz && /^\s*non-?zero\b/i.test(String(noteText || "").replace(/<[^>]*>/g, ""));
  if (says) return items.length ? `${note}; ${items.join("; ")}` : note;
  const parts = [...(nz ? ["nonzero"] : []), ...items];
  if (!note) return parts.join("; ");
  return parts.length ? `${parts.join("; ")} — ${note}` : note;
}
