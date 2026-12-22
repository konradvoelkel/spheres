// The Ext tables of data/ext/ (SPEC §13.38) as classes with names, the counts per stem, and the chart. Pure; the pages are
// web/site/pages/ext.mjs.
import { subNum, supNum } from "./groups.mjs";

/** "P^2 h1" -> "P²h₁", "τG" -> "τG", "c1 g" -> "c₁g" */
export const extName = (s) =>
  s
    .replace(/\^(\d+)/g, (_, n) => supNum(+n))
    .replace(/([A-Za-z])(\d+)/g, (_, a, n) => a + subNum(+n))
    .replace(/ /g, "");

/** A name taken apart: the powers of h₀, h₁, h₂, the power of P before them, and the rest: "P h0^2 d0" -> P · h₀² · d₀. */
function factors(name) {
  const e = [0, 0, 0];
  let pre = "";
  let rest = "";
  // a sum is kept whole: a product with it is not written out
  if (name.includes(" + "))
    return {
      e,
      pre,
      rest: name
        .split(" + ")
        .map((x) => written(factors(x)))
        .join(" + "),
      sum: true,
    };
  const tokens = name === "1" ? [] : name.split(" ");
  // the data files write "t g" for τg; "t" elsewhere is a class of its own
  if (tokens.length > 1 && tokens[0] === "t") pre = tokens.shift() && "τ";
  for (const t of tokens) {
    const h = /^h([012])(?:\^(\d+))?$/.exec(t);
    if (h) e[+h[1]] += +(h[2] || 1);
    else if (/^P(\^\d+)?$/.test(t)) pre += extName(t);
    else rest += extName(t);
  }
  return { e, pre, rest };
}
const written = ({ e, pre, rest }) =>
  pre + e.map((n, i) => (n ? `h${subNum(i)}${n > 1 ? supNum(n) : ""}` : "")).join("") + rest || "1";

const degree = (stem, f, w, kill) => [stem, f, w ?? "", kill ?? 0].join();

/**
 * The classes of a table. `names`: the published table of Isaksen–Wang–Xu for the same range; where a degree has one class
 * in both, the class has their name. Else the name of the table itself, else a product with h₀, h₁, h₂ that is exactly this
 * class (no other summand, no power of τ), else none (`label` null). `also`: another product that is the same class.
 * `h[i]`: [[class index, power of τ], …]. `id`: its anchor on the page of its table.
 */
export function extClasses({ columns, rows }, names) {
  const at = Object.fromEntries(columns.map((c, i) => [c, i]));
  const theirs = new Map();
  const nat = Object.fromEntries(names.columns.map((c, i) => [c, i]));
  for (const r of names.rows) {
    const d = degree(r[nat.stem], r[nat.f], r[nat.w], r[nat.tautorsion]);
    theirs.set(d, [...(theirs.get(d) || []), r[nat.name]]);
  }
  const used = new Map();
  const cs = rows.map((r, i) => {
    const w = at.w === undefined ? null : r[at.w];
    const place = `c-${r[at.stem]}-${r[at.f]}${w === null ? "" : `-${w}`}`;
    const n = (used.get(place) || 0) + 1;
    used.set(place, n);
    return {
      i,
      id: n > 1 ? `${place}-${n}` : place,
      stem: r[at.stem],
      f: r[at.f],
      w,
      kill: at.kill === undefined ? null : r[at.kill],
      name: r[at.name],
      h: [r[at.h0], r[at.h1], r[at.h2]],
      ways: [],
    };
  });
  const ours = new Map();
  for (const c of cs) {
    const d = degree(c.stem, c.f, c.w, c.kill);
    ours.set(d, (ours.get(d) || 0) + 1);
  }
  for (const c of cs) {
    const d = degree(c.stem, c.f, c.w, c.kill);
    const published = theirs.get(d) || [];
    const name = ours.get(d) === 1 && published.length === 1 ? published[0] : c.name;
    if (name) c.ways.push(factors(name));
  }
  // a product with h_i raises f by one, so the factors of a class come before it
  for (const c of [...cs].sort((x, y) => x.f - y.f))
    if (c.ways.length && !c.ways[0].sum)
      c.h.forEach((terms, i) => {
        if (terms.length !== 1 || terms[0][1] !== 0) return;
        const to = cs[terms[0][0]];
        const way = { ...c.ways[0], e: c.ways[0].e.map((x, j) => x + (i === j)) };
        if (!to.ways.some((v) => written(v) === written(way))) to.ways.push(way);
      });
  for (const c of cs) {
    [c.label = null, c.also = null] = c.ways.map(written);
    delete c.ways;
  }
  return cs;
}

/** Does a class live in the weight w? τ lowers the weight by one; a class killed by τᵏ has only k weights. */
export const inWeight = (c, w) => w <= c.w && (c.kill === null || w > c.w - c.kill);

/** The length of the 2-primary part of a group in plain text, "Z/2 + (Z/4)^2 + Z/504"; null if it is not such a sum. */
export function twoLength(plain) {
  if (plain.trim() === "0") return 0;
  let n = 0;
  for (const part of plain.split(" + ")) {
    const m = /^\(?Z\/(\d+)\)?(?:\^(\d+))?$/.exec(part.trim());
    if (!m) return null;
    let q = +m[1];
    let e = 0;
    while (q % 2 === 0) [q, e] = [q / 2, e + 1];
    n += e * +(m[2] || 1);
  }
  return n;
}

/** The classes of the h₀-tower of stem 0 the table below a chart writes out; the circles above them link the stem. */
export const TOWER = 4;
const U = 20; // one stem, one filtration
const LEFT = 34;
const TOP = 12;

/**
 * The usual chart: stem across, filtration up; lines for the products with h₀ (upright), h₁ (slope 1) and h₂ (slope 1/3).
 * A class killed by a power of τ is an open circle. The h₀-tower of stem 0 has no end and leaves the chart by an arrow.
 * Every circle links to its class in the table below the chart, which is the chart as text: the drawing itself is hidden
 * from screen readers and its links are no tab stops.
 */
export function extChart(cs, tmax) {
  const stems = Math.max(...cs.map((c) => c.stem));
  const top = Math.max(...cs.filter((c) => c.stem > 0).map((c) => c.f)) + 1;
  const shown = cs.filter((c) => c.f < top);
  const W = LEFT + (stems + 1) * U + 10;
  const H = TOP + (top + 1) * U + 28;
  const Y = (f) => H - 28 - (f + 0.5) * U;
  const group = new Map();
  for (const c of shown) {
    const k = `${c.stem},${c.f}`;
    group.set(k, [...(group.get(k) || []), c]);
  }
  const X = new Map();
  for (const g of group.values())
    g.forEach((c, j) => X.set(c.i, LEFT + (c.stem + 0.5) * U + (j - (g.length - 1) / 2) * 6));
  const r1 = (x) => Math.round(x * 10) / 10;
  const out = [];
  const step = (n, by) => Array.from({ length: Math.floor(n / by) + 1 }, (_, i) => i * by);
  for (const s of step(stems, 2))
    out.push(
      `<path class="g" d="M${LEFT + (s + 0.5) * U} ${TOP}V${H - 28}"/>` +
        `<text x="${LEFT + (s + 0.5) * U}" y="${H - 12}" text-anchor="middle">${s}</text>`,
    );
  for (const f of step(top, 2))
    out.push(
      `<path class="g" d="M${LEFT} ${Y(f)}H${W - 10}"/><text x="${LEFT - 6}" y="${Y(f) + 4}" text-anchor="end">${f}</text>`,
    );
  // what the program did not reach: stem + filtration > tmax
  const edge = Array.from({ length: stems + 1 }, (_, s) => [LEFT + s * U, Math.max(TOP, Y(tmax - s) - U / 2)]);
  out.push(
    `<path class="beyond" d="M${edge.map(([x, y]) => `${x} ${y}H${x + U}`).join("L")}V${TOP}H${LEFT}Z"><title>not computed: ` +
      `stem + filtration &gt; ${tmax}</title></path>`,
  );
  for (const [i, cls] of [
    [2, "h2"],
    [1, "h1"],
    [0, "h0"],
  ]) {
    const plain = [];
    const tau = [];
    for (const c of shown)
      for (const [t, p] of c.h[i])
        if (X.has(t)) (p ? tau : plain).push(`M${r1(X.get(c.i))} ${Y(c.f)}L${r1(X.get(t))} ${Y(cs[t].f)}`);
    if (plain.length) out.push(`<path class="${cls}" d="${plain.join("")}"/>`);
    if (tau.length) out.push(`<path class="${cls} tau" d="${tau.join("")}"/>`);
  }
  const x0 = LEFT + U / 2;
  out.push(`<path class="h0" d="M${x0} ${Y(top - 1)}V${Y(top) - 4}m-4 6l4 -6l4 6"/>`);
  for (const c of shown)
    out.push(
      `<a href="#${c.stem === 0 && c.f >= TOWER ? "stem-0" : c.id}" tabindex="-1"><circle cx="${r1(X.get(c.i))}" cy="${Y(c.f)}" r="3"${c.kill === null ? "" : ' class="t"'}>` +
        `<title>${c.label ? `${c.label}: ` : ""}stem ${c.stem}, filtration ${c.f}` +
        `${c.w === null ? "" : `, weight ${c.w}`}${c.kill === null ? "" : `, killed by τ${c.kill > 1 ? supNum(c.kill) : ""}`}</title></circle></a>`,
    );
  return (
    `<div class="tablewrap ext-wrap"><svg class="ext-chart" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" aria-hidden="true">` +
    `${out.join("")}</svg></div>`
  );
}

/** A chart without links or names, for a table of thousands of classes: the classes of positive stem as dots, the products
 *  with h₀, h₁, h₂ as lines. `last`: the last stem. */
export function dotChart(cs, last) {
  const u = 11;
  const shown = cs.filter((c) => c.stem > 0);
  const top = Math.max(...shown.map((c) => c.f)) + 1;
  const W = LEFT + (last + 1) * u + 10;
  const H = TOP + (top + 1) * u + 28;
  const Y = (f) => H - 28 - (f + 0.5) * u;
  const group = new Map();
  for (const c of shown) {
    const k = `${c.stem},${c.f}`;
    group.set(k, [...(group.get(k) || []), c]);
  }
  const X = new Map();
  for (const g of group.values())
    g.forEach((c, j) =>
      X.set(c.i, LEFT + (c.stem + 0.5) * u + (j - (g.length - 1) / 2) * Math.min(3, (u - 3) / g.length)),
    );
  const r1 = (x) => Math.round(x * 10) / 10;
  const out = [];
  for (let s = 0; s <= last; s += 10)
    out.push(
      `<path class="g" d="M${LEFT + (s + 0.5) * u} ${TOP}V${H - 28}"/>` +
        `<text x="${LEFT + (s + 0.5) * u}" y="${H - 12}" text-anchor="middle">${s}</text>`,
    );
  for (let f = 0; f <= top; f += 10)
    out.push(
      `<path class="g" d="M${LEFT} ${Y(f)}H${W - 10}"/><text x="${LEFT - 6}" y="${Y(f) + 4}" text-anchor="end">${f}</text>`,
    );
  for (const i of [2, 1, 0]) {
    const lines = shown.flatMap((c) =>
      c.h[i].filter(([t]) => X.has(t)).map(([t]) => `M${r1(X.get(c.i))} ${Y(c.f)}L${r1(X.get(t))} ${Y(cs[t].f)}`),
    );
    out.push(`<path class="h${i}" d="${lines.join("")}"/>`);
  }
  out.push(`<path class="dots" d="${shown.map((c) => `M${r1(X.get(c.i))} ${Y(c.f)}h0`).join("")}"/>`);
  return (
    `<div class="tablewrap ext-wrap"><svg class="ext-chart" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" aria-hidden="true">` +
    `${out.join("")}</svg></div>`
  );
}

/** The classical classes with, where they have no name, the one of the class over ℂ they are the image of under τ = 1: the
 *  classical table is the free part of the one over ℂ, row by row in the same order. `over`: that class, on each. */
export function namedByTau(classical, motivic) {
  const free = motivic.filter((c) => c.kill === null);
  return classical.map((c, i) => ({ ...c, over: free[i], label: c.label ?? free[i].label?.replace(/τ/g, "") ?? null }));
}
