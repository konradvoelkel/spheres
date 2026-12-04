// Pure grid logic shared by the browser (app.js) and the Node tests. No DOM here.

export const STATUSES = ["proved", "conditional", "conjecture", "open_unknown"];
export const DEFAULTS = { base: "perfect_field", level: "sheaf", axes: "mw", hl: "primary", verif: "all" };

/** URL query -> state. Unknown values fall back to defaults; nothing from the URL is trusted further. */
export function parseState(search, bases, techniques) {
  const q = new URLSearchParams(search);
  const pick = (k, allowed) => (allowed.includes(q.get(k)) ? q.get(k) : DEFAULTS[k]);
  const list = (k, allowed) => (q.get(k) || "").split(",").filter((x) => allowed.includes(x));
  const statuses = q.has("status") ? list("status", STATUSES) : [...STATUSES];
  return {
    base: pick("base", bases),
    level: pick("level", ["sheaf", "sections"]),
    axes: pick("axes", ["mw", "top"]),
    hl: pick("hl", ["primary", "contrib", "dim"]),
    verif: pick("verif", ["all", "checked"]),
    statuses: new Set(statuses),
    techs: new Set(list("tech", techniques)),
  };
}

export function serializeState(st) {
  const q = new URLSearchParams();
  for (const k of ["base", "level", "axes", "hl", "verif"]) if (st[k] !== DEFAULTS[k]) q.set(k, st[k]);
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

/** Columns and rows for the axes mode: mw = (m, t), top = (k, t). Rows run top-down from t_max. */
export function layout(cells, axes, mRange, tRange) {
  const xOf = (c) => (axes === "top" ? c.k : c.m);
  const xs = axes === "top"
    ? [...new Set(cells.map(xOf))].sort((a, b) => a - b)
    : Array.from({ length: mRange[1] - mRange[0] + 1 }, (_, i) => mRange[0] + i);
  const ys = Array.from({ length: tRange[1] - tRange[0] + 1 }, (_, i) => tRange[1] - i);
  const at = new Map(cells.map((c) => [xOf(c) + "," + c.t, c]));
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

/** Counts for the live counter: on this sphere, and over all catalogued items. */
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
  const all = Object.keys(items).length;
  for (const it of Object.values(items)) {
    const ts = st.hl === "primary" ? it.tp : [...it.tp, ...it.tc];
    if (ts.some((t) => st.techs.has(t))) itemHit++;
  }
  return { shown, hit, itemHit, items: all };
}
