// The Ext tables of data/ext/ (SPEC §13.38) as classes with names, the counts per stem, and the chart. Pure; the pages are
// web/site/pages/ext.mjs.
import { subNum, supNum } from "./groups.mjs";

/** "P^2 h1" -> "P²h₁", "c1 g" -> "c₁g", "D^2 e1" -> "Δ²e₁" (the data files write D for Δ, but D1, D2, D3 are classes; T is the class t), "x71,6" -> "x₇₁,₆" */
export const extName = (s) =>
  s
    .replace(/\bD(?=[\^ a-z]|D\d|$)/g, "Δ")
    .replace(/\bT(?!\d)/g, "t")
    .replace(/''/g, "″")
    .replace(/'/g, "′")
    .replace(/([A-Za-z]\d+),(\d+)/g, (_, a, n) => `${a},${subNum(+n)}`)
    .replace(/\^(\d+)/g, (_, n) => supNum(+n))
    .replace(/([A-Za-z])(\d+)/g, (_, a, n) => a + subNum(+n))
    .replace(/ /g, "");

/** A class of the data over ℂ or ℝ, "rho t^2 h1 e0 + rho^4 (f0 or t h1^3 h4)" -> "ρτ²h₁e₀ + ρ⁴(f₀ or τh₁³h₄)": sums of monomials, t for τ. */
export function classText(s) {
  const monomial = (m) => {
    let [rho, tau] = [0, 0];
    const rest = m.split(" ").filter((x) => {
      const [, letter, k] = /^(rho|t)(?:\^(\d+))?$/.exec(x) ?? [];
      if (letter === "rho") rho += +(k ?? 1);
      if (letter === "t") tau += +(k ?? 1);
      return !letter;
    });
    const power = (x, k) => (k ? x + (k > 1 ? supNum(k) : "") : "");
    return power("ρ", rho) + power("τ", tau) + extName(rest.join(" ")) || "1";
  };
  const either = (x) => x.split(" or ").map(monomial).join(" or ");
  return s
    .split(" + ")
    .map((term) => {
      const [, before, choice] = /^(.*?) ?\((.*)\)$/.exec(term) ?? [];
      return choice ? `${before ? monomial(before) : ""}(${either(choice)})` : either(term);
    })
    .join(" + ");
}

/** The group with cyclic summands of the orders 2^e: [5, 1, 1] -> "ℤ/32 ⊕ (ℤ/2)²". */
export function groupText(exponents) {
  const count = Map.groupBy(exponents, (e) => e);
  return (
    [...count.keys()]
      .sort((a, b) => b - a)
      .map((e) => (count.get(e).length > 1 ? `(ℤ/${2 ** e})${supNum(count.get(e).length)}` : `ℤ/${2 ** e}`))
      .join(" ⊕ ") || "0"
  );
}

/** A name taken apart: the powers of h₀, h₁, h₂, the operators P, Δ, M before them, and the rest: "P h0^2 d0" -> P · h₀² · d₀. */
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
  const tokens = name === "1" ? [] : name.split(/[ .]/);
  // the data files write "t g" for τg; "t" elsewhere is a class of its own
  if (tokens.length > 1 && tokens[0] === "t") pre = tokens.shift() && "τ";
  for (const t of tokens) {
    const h = /^h([012])(?:\^(\d+))?$/.exec(t);
    if (h) e[+h[1]] += +(h[2] || 1);
    else if (/^[PDM](\^\d+)?$/.test(t)) pre += extName(t);
    else rest += extName(t);
  }
  return { e, pre, rest };
}
const written = ({ e, pre, rest }) =>
  pre + e.map((n, i) => (n ? `h${subNum(i)}${n > 1 ? supNum(n) : ""}` : "")).join("") + rest || "1";
/** "D^2 h0 e0" -> "Δ²h₀e₀": a name of the data files as the pages write it. */
export const nameOf = (raw) => written(factors(raw));

/**
 * Gives every class a `label`: the first of its `ways` to be written if it has one, else a product with h₀, h₁, h₂ that is
 * this class (no other summand, no power of τ), else null. `also`: another product that is the same class.
 *
 * A name of the data files holds only up to multiples of τ and classes that a smaller power of τ kills: the class with the
 * name h₀⁴h₄ in stem 15 is h₀⁴h₄ + τh₁d₀, and h₁ times it is not 0. So the names are multiplied out as elements, sums of
 * classes with powers of τ, from those that are certain: nothing else stands in their place, or h_i kills all that they may
 * be off by. A way is `exact` if its element is this class; `also` is written between exact ways only. A class that no
 * element reaches gets the product of a name that is not exact, a name in the same sense, unless h_i takes what that name
 * may be off by to this very class: then the product may as well be 0.
 */
function label(cs) {
  const places = Map.groupBy(cs, (c) => `${c.stem},${c.f}`);
  const weight = (c) => (c.over ?? c).w;
  const offBy = (c) => places.get(`${c.stem},${c.f}`).filter((y) => y !== c && weight(y) >= weight(c));
  const times = (v, i, exact) => ({ ...v, e: v.e.map((x, j) => x + (i === j)), exact });
  // h_i times a sum { class: power of τ } mod 2, a class killed by τ^kill; null if the table does not have it
  const product = (sum, i) => {
    const out = new Map();
    for (const [n, p] of sum) {
      if (cs[n].open?.[i]) return null;
      for (const [t, q] of cs[n].h[i]) {
        if (cs[t].kill !== null && p + q >= cs[t].kill) continue;
        if (!out.delete(t)) out.set(t, p + q); // the weight fixes the power, so equal classes cancel
      }
    }
    return out;
  };
  const seen = new Set();
  const byFiltration = [];
  const reach = (way, sum) => {
    if (!sum?.size) return;
    const [[n, p]] = sum;
    const name = `${cs[n].stem},${cs[n].f},${written(way)}`;
    if (seen.has(name)) return;
    seen.add(name);
    (byFiltration[cs[n].f] ??= []).push([way, sum]);
    if (sum.size > 1 || p) return;
    const same = cs[n].ways.find((v) => written(v) === written(way));
    if (same) same.exact = true;
    else cs[n].ways.push(way);
  };
  // a product with h_i raises f by one, so the factors of a class come before it
  const named = Map.groupBy(cs, (c) => c.f);
  for (let f = 0; f < Math.max(byFiltration.length, ...[...named.keys()].map((k) => k + 1)); f++) {
    for (const c of named.get(f) ?? []) {
      const [v] = c.ways;
      if (!v) {
        if (c.loose) c.ways = [c.loose];
      } else if (!v.sum) {
        // exact already: reached, or taken over from the class over ℂ
        if (v.exact || !offBy(c).length) reach(v, new Map([[c.i, 0]]));
        else
          for (const i of [0, 1, 2])
            if (offBy(c).every((y) => product([[y.i, 0]], i)?.size === 0))
              reach(times(v, i, true), product([[c.i, 0]], i));
      } else if (v.sum) v.exact = !offBy(c).length;
    }
    for (const [way, sum] of byFiltration[f] ?? []) {
      way.exact = true;
      for (const i of [0, 1, 2]) reach(times(way, i, true), product(sum, i));
    }
    for (const c of named.get(f) ?? []) {
      const [v] = c.ways;
      if (!v || v.sum || v.exact) continue;
      c.h.forEach((terms, i) => {
        if (terms.length !== 1 || terms[0][1] !== 0) return;
        const [[t]] = terms;
        if (offBy(c).every((y) => !y.open?.[i] && !y.h[i].some(([n]) => n === t))) cs[t].loose ??= times(v, i, false);
      });
    }
  }
  for (const c of cs) {
    const [first, ...others] = c.ways;
    c.label = first ? written(first) : null;
    // Δ²h₀h₁²d₀ is h₀ times a bracket and need not be 0, but it reads like a product with h₀h₁ = 0; h₁h₂ = 0 likewise
    const second = first?.exact && others.find((v) => v.exact && !(v.e[1] && (v.e[0] || v.e[2])));
    c.also = second ? written(second) : null;
  }
  return cs;
}

const anchors = (cs) => {
  const used = new Map();
  for (const c of cs) {
    const place = `c-${c.stem}-${c.f}${c.w === null ? "" : `-${c.w}`}`;
    const n = (used.get(place) || 0) + 1;
    used.set(place, n);
    c.id = n > 1 ? `${place}-${n}` : place;
  }
  return cs;
};

/**
 * The classes of the table over ℂ (motivic-c-large.csv) in the stems up to `last`. `names`: rows [stem, filtration, index, name].
 * `h[i]`: [[class index, power of τ], …]; `kill`: the power of τ that kills it, null for none. `tower`: 1 for a class killed by τ
 * all of whose multiples by powers of h₁ are nonzero as far as the table goes, 2 if it is itself h₁ times such a class.
 */
export function classesOverC(csv, names, last) {
  const [head, ...lines] = csv.trim().split("\n");
  const at = Object.fromEntries(head.split(",").map((c, i) => [c, i]));
  const key = (s, f, i) => `${s},${f},${i}`;
  const all = new Map();
  for (const line of lines) {
    const r = line.split(",");
    const [stem, f] = [+r[at.stem], +r[at.filtration]];
    const kill = r[at.tau_torsion] === "" ? null : +r[at.tau_torsion];
    all.set(key(stem, f, r[at.index]), {
      stem,
      f,
      w: +r[at.weight],
      kill,
      h: [0, 1, 2].map((i) => r[at[`h${i}`]] || ""),
    });
  }
  const terms = (c, i) =>
    c.h[i]
      .split("+")
      .filter((t) => /\d$/.test(t))
      .map((t) => {
        const [, p, n] = /^(?:tau(?:\^(\d+))?\*)?(\d+)$/.exec(t);
        return [key(c.stem + [0, 1, 3][i], c.f + 1, n), t.startsWith("tau") ? +(p || 1) : 0];
      });
  const survives = (k) => {
    let v = new Set([k]);
    while (v.size) {
      const next = new Set();
      for (const x of v) {
        const c = all.get(x);
        if (!c || c.h[1] === "?") return true;
        for (const [t] of terms(c, 1)) if (!next.delete(t)) next.add(t);
      }
      v = next;
    }
    return false;
  };
  const name = new Map(names.map(([s, f, i, n]) => [key(s, f, i), n]));
  name.set(key(0, 0, 0), "1");
  const cs = [];
  const index = new Map();
  for (const [k, c] of all)
    if (c.stem <= last) {
      index.set(k, cs.length);
      const ways = name.has(k) ? [factors(name.get(k))] : [];
      cs.push({ ...c, key: k, i: cs.length, ways, tower: c.kill === 1 && c.stem > 0 && survives(k) ? 1 : 0 });
    }
  for (const c of cs) c.open = c.h.map((x) => x.includes("?")); // products the table does not have
  for (const c of cs)
    c.h = [0, 1, 2].map((i) => terms(c, i).flatMap(([t, p]) => (index.has(t) ? [[index.get(t), p]] : [])));
  for (const c of cs) if (c.tower) for (const [t] of c.h[1]) if (cs[t].tower) cs[t].tower = 2;
  return anchors(label(cs));
}

/** The classical classes, the free ones over ℂ at τ = 1, with the names those have there. `over`: that class, on each. */
export function atTauOne(motivic) {
  const free = motivic.filter((c) => c.kill === null);
  const index = new Map(free.map((c, i) => [c.i, i]));
  const plain = (w) => ({ ...w, pre: w.pre.replace("τ", ""), rest: w.sum ? w.rest.replace(/τ/g, "") : w.rest });
  const cs = free.map((c, i) => ({
    i,
    stem: c.stem,
    f: c.f,
    w: null,
    kill: null,
    tower: 0,
    h: c.h.map((terms) => terms.filter(([t]) => index.has(t)).map(([t]) => [index.get(t), 0])),
    ways: c.ways.slice(0, 1).map(plain),
    over: c,
  }));
  return anchors(label(cs));
}

/**
 * The cofibre of τ (data/ext/mod-tau-2.json) with the classes over ℂ it comes from: `from`: [{ c, lift }, …], the class is the sum of
 * the images of the c, and for `lift` of a class that goes to τ^(m−1)c, where τᵐ kills c. `d`: [r, the class d_r sends it to]; `hit`: the
 * class that a differential sends to it. `tower`: 1 where the tower of h₁-multiples after it is left out. `open`: involves a lift.
 */
export function classesModTau(data, overC) {
  const at = new Map(overC.map((c) => [c.key, c]));
  const cs = withDifferentials(data, [[0, 0]]);
  data.rows.forEach(([stem, f, , name], i) => {
    const c = cs[i];
    c.from = name.split("+").map((t) => {
      const lift = t[0] === "p";
      const over = at.get(`${lift ? stem - 1 : stem},${lift ? f + 1 : f},${t.slice(1)}`);
      if (!over) throw new Error(`mod tau: no class over ℂ for ${t} in stem ${stem}, filtration ${f}`);
      return { c: over, lift };
    });
    c.open = c.from.some((x) => x.lift);
    const plain = ({ c, lift }) => (lift ? `${placeOr(c)} with a bar` : placeOr(c));
    c.label = c.from.map(plain).join(" + ");
  });
  return anchors(cs);
}

/** The name of a class, else its place. */
export const placeOr = (c) => c.label ?? `(${[c.stem, c.f, c.w].filter((x) => x !== null).join(", ")})`;

/** The rows of scripts/tables/mod_tau_tables.py as classes. `through`: d_r = 0 is proved only up to this r, else null. `cells`: stem and weight of the cells; `inf`: in an h₀-tower without end over one. */
function withDifferentials({ rows }, cells) {
  const cs = rows.map(([stem, f, w, , h0, h1, h2, page, target, goesOn, through], i) => ({
    i,
    stem,
    f,
    w,
    kill: null,
    inf: cells.some(([n, v]) => stem === n && w === v),
    h: [h0, h1, h2].map((ts) => ts.map((t) => [t, 0])),
    tower: goesOn,
    d: page ? [page, target] : null,
    through,
    hit: null,
  }));
  for (const c of cs) if (c.d) cs[c.d[1]].hit = c;
  return cs;
}

/**
 * The cofibre of 2, η or ν modulo τ, named by the classes of `modTau` on its cells. `from`: the class is the sum of these, each
 * `{ top, sum: [{ c, k }, …] }`: the image of Σ h₁ᵏc from the bottom cell, or for `top` a class that goes to Σ h₁ᵏc on the top cell.
 */
export function classesSmall(data, modTau) {
  const [n, w] = data.top_cell;
  // the h₀-towers: over both units, but modulo 2 there are none
  const cs = withDifferentials(
    data,
    n === 1
      ? []
      : [
          [0, 0],
          [n, w],
        ],
  );
  data.rows.forEach(([, , , name], i) => {
    const c = cs[i];
    c.from = name.split("+").map((t) => ({
      top: t[0] === "t",
      sum: t
        .slice(1)
        .split("/")
        .map((x) => {
          const [row, k] = x.split("^").map(Number);
          return { c: modTau[row], k: k || 0 };
        }),
    }));
    c.open = c.from.some((x) => x.top);
    c.label = c.from
      .map(
        (x) =>
          `${bracket(x.sum.map((t) => multiplied(t) ?? power(t.k) + (t.k && t.c.from.length > 1 ? `(${t.c.label})` : t.c.label)))}[${x.top ? n : 0}]`,
      )
      .join(" + ");
  });
  return anchors(cs);
}
/** "h₁³·", before a class */
export const power = (k) => (k ? `h₁${k > 1 ? supNum(k) : ""}·` : "");
/** h₁ᵏ times a class of the cofibre of τ: "h₁³d₀" for h₁ · h₁²d₀, where it is the image of one named class; else null. */
export function multiplied({ c, k }) {
  if (!k || c.from.length > 1 || c.from[0].lift || c.label.includes(" + ")) return null;
  const m = /h₁([⁰¹²³⁴-⁹]*)(?![₀-₉])/.exec(c.label);
  if (!m) return null;
  const e = k + (m[1] ? +[...m[1]].map((x) => "⁰¹²³⁴⁵⁶⁷⁸⁹".indexOf(x)).join("") : 1);
  return c.label.replace(m[0], `h₁${supNum(e)}`);
}
const bracket = (terms) => (terms.length > 1 || terms[0].includes(" + ") ? `(${terms.join(" + ")})` : terms[0]);

/** Does a class live in the weight w? τ lowers the weight by one; a class killed by τᵏ has only k weights. */
export const inWeight = (c, w) => w <= c.w && (c.kill === null || w > c.w - c.kill);

/** The exponents of the 2-primary part of a group in plain text, "Z/2 + (Z/4)^2 + Z/504" -> [3, 2, 2, 1]; null if it is not such a sum. */
export function twoExponents(plain) {
  if (plain.trim() === "0") return [];
  const out = [];
  for (const part of plain.split(" + ")) {
    const m = /^\(?Z\/(\d+)\)?(?:\^(\d+))?$/.exec(part.trim());
    if (!m) return null;
    let q = +m[1];
    let e = 0;
    while (q % 2 === 0) [q, e] = [q / 2, e + 1];
    if (e) out.push(...Array(+(m[2] || 1)).fill(e));
  }
  return out.sort((a, b) => b - a);
}
/** Its length: the sum of the exponents, or null. */
export const twoLength = (plain) => twoExponents(plain)?.reduce((a, b) => a + b, 0) ?? null;

/** How far Lean's kernel has checked Ext, in stem + filtration: over ℂ (`nonempty_extC_table_cmot`, MotivicBitExt.lean), classically and
 *  for the cofibre of τ (`finrank_extA_cmot`, `nonempty_extModτ_cmot`, MotivicBitExtMore.lean), all from one output of `cmot`.
 *  web/test/ext.test.mjs compares the classes in this range with the places in the theorems. */
export const LEAN_TO = 30;
/** Is this class of the sphere or of the cofibre of τ in the range of the theorems? */
export const leanVerified = (c) => c.stem + c.f <= LEAN_TO;

/** Adams's edge: Ext^{f, f+stem} at 2 is zero for 0 < stem < edgeStem(f), and not at edgeStem(f) (f ≥ 1). */
export const edgeStem = (f) => 2 * f - [1, 1, 2, 3][f % 4];

/** The classes of the h₀-tower of stem 0 the table below a chart writes out; the circles above them link the stem. */
export const TOWER = 4;
const UX = 32; // one stem: 32 of them fill the page
const UY = 22; // one filtration
const LEFT = 34;
const TOP = 12;

/**
 * The usual chart of the stems `from` to `to`: stem across, filtration up; lines for the products with h₀ (upright), h₁ (slope 1)
 * and h₂ (slope 1/3), also those that lead out of the picture. A class killed by a power of τ is an open circle. The h₀-tower of
 * stem 0 (or those of the classes marked `inf`) and the h₁-towers have no end and leave by an arrow. Every circle links to its class in the table below the charts, which
 * is the chart as text: the drawing itself is hidden from screen readers and its links are no tab stops. Differentials (`d`) are
 * lines one stem back and r up, d₄ and longer ones in one style. `ux`: the width of a stem, for crowded parts.
 * `edge`: the first stem with a class in filtration f ≥ 1, drawn as steps.
 */
export function extChart(cs, from, to, ux = UX, edge = null) {
  const near = cs.filter((c) => c.tower < 2 && c.stem >= from - 3 && c.stem <= to + 3);
  const inside = (c) => c.stem >= from && c.stem <= to;
  const endless = (c) => c.inf ?? c.stem === 0;
  const top = Math.max(...near.filter((c) => inside(c) && !endless(c)).map((c) => c.f)) + 1;
  const shown = near.filter((c) => c.f < top);
  const W = LEFT + (to - from + 1) * ux + 10;
  const H = TOP + (top + 1) * UY + 28;
  const Y = (f) => H - 28 - (f + 0.5) * UY;
  const mid = (stem) => LEFT + (stem - from + 0.5) * ux;
  const group = new Map();
  for (const c of shown) {
    const k = `${c.stem},${c.f}`;
    group.set(k, [...(group.get(k) || []), c]);
  }
  const X = new Map();
  for (const g of group.values())
    g.forEach((c, j) => X.set(c.i, mid(c.stem) + (j - (g.length - 1) / 2) * Math.min(ux / 4, (ux - 4) / g.length)));
  const r1 = (x) => Math.round(x * 10) / 10;
  const grid = [];
  for (let s = from + (from % 2); s <= to; s += 2)
    grid.push(
      `<path class="g" d="M${mid(s)} ${TOP}V${H - 28}"/><text x="${mid(s)}" y="${H - 12}" text-anchor="middle">${s}</text>`,
    );
  for (let f = 0; f <= top; f += 2)
    grid.push(
      `<path class="g" d="M${LEFT} ${Y(f)}H${W - 10}"/><text x="${LEFT - 6}" y="${Y(f) + 4}" text-anchor="end">${f}</text>`,
    );
  const out = [];
  if (edge) {
    const x = (stem) => r1(mid(stem) - ux / 2);
    const fs = Array.from({ length: top }, (_, i) => i + 1).filter((f) => edge(f) >= from && edge(f) <= to);
    const steps = fs.map((f) => `H${x(edge(f))}V${Y(f) - UY / 2}`);
    if (fs.length)
      out.push(`<path class="edge" d="M${from ? LEFT : x(edge(fs[0]))} ${Y(fs[0]) + UY / 2}${steps.join("")}"/>`);
  }
  for (const i of [2, 1, 0]) {
    const plain = [];
    const tau = [];
    for (const c of shown)
      for (const [t, p] of c.h[i])
        if (X.has(t) && (inside(c) || inside(cs[t])))
          (p ? tau : plain).push(`M${r1(X.get(c.i))} ${Y(c.f)}L${r1(X.get(t))} ${Y(cs[t].f)}`);
    if (plain.length) out.push(`<path class="h${i}" d="${plain.join("")}"/>`);
    if (tau.length) out.push(`<path class="h${i} tau" d="${tau.join("")}"/>`);
  }
  for (const [r, cls] of [
    [2, "d2"],
    [3, "d3"],
    [4, "d4"],
  ]) {
    const lines = shown
      .filter((c) => c.d && Math.min(c.d[0], 4) === r && X.has(c.d[1]) && (inside(c) || inside(cs[c.d[1]])))
      .map((c) => `M${r1(X.get(c.i))} ${Y(c.f)}L${r1(X.get(c.d[1]))} ${Y(cs[c.d[1]].f)}`);
    if (lines.length) out.push(`<path class="${cls}" d="${lines.join("")}"/>`);
  }
  for (const s of new Set(shown.filter((c) => inside(c) && endless(c)).map((c) => c.stem)))
    out.push(`<path class="h0" d="M${mid(s)} ${Y(top - 1)}V${Y(top) - 4}m-4 6l4 -6l4 6"/>`);
  const arrows = shown
    .filter((c) => c.tower && inside(c))
    .map((c) => `M${r1(X.get(c.i))} ${Y(c.f)}l16 -11m-7 -0.5l7 0.5l-3 6`);
  if (arrows.length) out.push(`<path class="h1" d="${arrows.join("")}"/>`);
  for (const c of shown.filter(inside))
    out.push(
      `<a href="#${endless(c) && c.f >= TOWER ? `stem-${c.stem}` : c.id}" tabindex="-1"><circle cx="${r1(X.get(c.i))}" cy="${Y(c.f)}" r="3"${c.kill === null && !c.open ? "" : ' class="t"'}>` +
        `<title>${c.label ? `${c.label}: ` : ""}stem ${c.stem}, filtration ${c.f}` +
        `${c.w === null ? "" : `, weight ${c.w}`}${c.kill === null ? "" : `, killed by τ${c.kill > 1 ? supNum(c.kill) : ""}`}</title></circle></a>`,
    );
  // lines to the stems beside the picture end at its edge
  return (
    `<div class="tablewrap ext-wrap"><svg class="ext-chart${W <= 1104 ? " fits" : ""}" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" aria-hidden="true">` +
    `${grid.join("")}<svg x="${LEFT}" y="0" width="${W - LEFT - 10}" height="${H}" viewBox="${LEFT} 0 ${W - LEFT - 10} ${H}">` +
    `${out.join("")}</svg></svg></div>`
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
    `<div class="tablewrap ext-wrap"><svg class="ext-chart${W <= 1104 ? " fits" : ""}" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" aria-hidden="true">` +
    `${out.join("")}</svg></div>`
  );
}
