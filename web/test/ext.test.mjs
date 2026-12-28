import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { curves } from "../lib/curves.mjs";
import { gunzipSync } from "node:zlib";
import {
  atTauOne,
  classesModTau,
  classesOverC,
  classText,
  edgeStem,
  extChart,
  extName,
  groupText,
  inWeight,
  LEAN_TO,
  leanVerified,
  nameOf,
  twoExponents,
  twoLength,
} from "../lib/ext.mjs";
import { heightBands, lowestHeight, oddChart, oddClasses, oddName } from "../lib/odd.mjs";

const file = (n) => readFileSync(new URL(`../../data/ext/${n}`, import.meta.url));
const load = (n) => JSON.parse(file(`${n}.json`).toString("utf8"));
const names = load("names-c-2");
const motivic = classesOverC(gunzipSync(file("motivic-c-large.csv.gz")).toString("utf8"), names.rows, names.last_stem);
const classical = atTauOne(motivic);
const at = (cs, stem, f) => cs.filter((c) => c.stem === stem && c.f === f);

/** The places (s, t) in a list of a Lean file, sorted; pairs may be broken across lines. */
const leanPlaces = (path, name) => {
  const text = readFileSync(new URL(`../../lean/AtlasOfSpheres/Theory/Steenrod/${path}`, import.meta.url), "utf8");
  const list = text.match(new RegExp(`def ${name} [^=]*:=\\s*\\[([^\\]]*)\\]`))[1];
  return [...list.matchAll(/\((\d+),\s*(\d+)\)/g)].map((m) => `${m[1]},${m[2]}`).sort();
};
const places = (cs) =>
  cs
    .filter(leanVerified)
    .map((c) => `${c.f},${c.stem + c.f}`)
    .sort();

test("the classes marked as Lean-verified are those of the theorems", () => {
  assert.deepEqual(places(motivic.filter((c) => c.kill === null)), leanPlaces("MotivicBitExt.lean", "extCPlaces30"));
  const torsion = motivic.filter((c) => c.kill !== null && leanVerified(c));
  assert.deepEqual(places(torsion), leanPlaces("MotivicBitExt.lean", "extCTorsionPlaces30"));
  assert.ok(torsion.every((c) => c.kill === 1)); // the theorem has summands F2[τ]/τ only
  assert.deepEqual(places(classical), leanPlaces("MotivicBitExt.lean", "extCPlaces30"));
  // modulo τ: a class that τ kills gives one more, one filtration down in the same degree
  const down = leanPlaces("MotivicBitExt.lean", "extCTorsionPlaces30").map((x) => x.replace(/^\d+/, (s) => s - 1));
  const expected = [
    ...leanPlaces("MotivicBitExt.lean", "extCPlaces30"),
    ...leanPlaces("MotivicBitExt.lean", "extCTorsionPlaces30"),
    ...down,
  ];
  const table = load("mod-tau-2");
  const last = Math.max(...table.rows.map((r) => r[0]));
  const shown = classesModTau(
    table,
    classesOverC(gunzipSync(file("motivic-c-large.csv.gz")).toString("utf8"), names.rows, last),
  );
  const all = shown.flatMap((c) =>
    c.tower ? Array.from({ length: LEAN_TO }, (_, k) => ({ ...c, stem: c.stem + k, f: c.f + k })) : [c],
  );
  // the file ends the h₀-tower of stem 0 early
  const positive = (xs) => xs.filter((x) => x.split(",")[0] !== x.split(",")[1]).sort();
  assert.deepEqual(positive(places(all)), positive(expected));
});

test("names as the literature writes them", () => {
  assert.equal(extName("P^2 h1"), "P²h₁");
  assert.equal(extName("c1 g"), "c₁g");
  assert.equal(extName("x71,6"), "x₇₁,₆");
  assert.equal(nameOf("D^2 h0 e0"), "Δ²h₀e₀");
  assert.equal(nameOf("D1 h1"), "h₁D₁");
  assert.equal(nameOf("g T"), "gt");
  assert.equal(nameOf("t h1 g^3"), "τh₁g³");
  assert.equal(nameOf("h2 A''"), "h₂A″");
});

test("two names are equated only if both are exactly that class", () => {
  // the class named h₀⁴h₄ in stem 15 is h₀⁴h₄ + τh₁d₀: h₁ times it is h₁²d₀, but not h₀⁴h₁h₄, which is 0 (the pages said so until 2026-12-26)
  const names16 = at(classical, 16, 6).map((c) => [c.label, c.also]);
  assert.deepEqual(names16, [["h₁²d₀", null]]);
  assert.deepEqual(
    at(classical, 32, 14).map((c) => c.also),
    at(classical, 32, 14).map(() => null),
  );
  // true ones stay
  assert.deepEqual([at(classical, 9, 3)[0].label, at(classical, 9, 3)[0].also].sort(), ["h₁²h₃", "h₂³"]);
  assert.deepEqual([at(classical, 17, 5)[0].label, at(classical, 17, 5)[0].also].sort(), ["h₀e₀", "h₂d₀"]);
  // h₀h₁ = h₁h₂ = 0: no class is such a product. Names with P, Δ, M are brackets, not products
  const [h0, h1, h2] = [/h₀/, /h₁(?![₀-₉])/, /h₂(?![₀-₉])/];
  for (const c of [...classical, ...motivic])
    for (const n of [c.label, c.also])
      if (n && !/[PΔM+]/.test(n))
        assert.ok(!(h1.test(n) && (h0.test(n) || h2.test(n))), `stem ${c.stem}, filtration ${c.f}: ${n}`);
});

test("a class has its published name, else a product that is exactly that class", () => {
  assert.equal(at(classical, 0, 0)[0].label, "1");
  assert.equal(at(classical, 0, 2)[0].label, "h₀²");
  assert.equal(at(classical, 2, 2)[0].label, "h₁²");
  // h₀²h₂ = h₁³ classically; over ℂ it is τh₁³, so h₁³ is a class of its own
  assert.deepEqual([at(classical, 3, 3)[0].label, at(classical, 3, 3)[0].also].sort(), ["h₀²h₂", "h₁³"]);
  assert.equal(at(motivic, 3, 3).length, 1);
  assert.equal(at(motivic, 3, 3)[0].label, "h₁³");
  // h₀⁴h₄ names its class only up to h₁d₀, so h₁ times it is no second name of h₁²d₀; and no name is a product with h₀h₁ or h₁h₂
  assert.deepEqual([at(classical, 16, 6)[0].label, at(classical, 16, 6)[0].also], ["h₁²d₀", null]);
  assert.deepEqual([at(classical, 32, 14)[0].label, at(classical, 32, 14)[0].also], ["P²h₁²d₀", null]);
  assert.deepEqual([at(classical, 9, 3)[0].label, at(classical, 9, 3)[0].also], ["h₁²h₃", "h₂³"]);
  for (const c of [...classical, ...motivic])
    assert.doesNotMatch(c.also ?? "", /h₀[⁰¹²³⁴-⁹]*h₁(?![₀-₉])|h₁[⁰¹²³⁴-⁹]*h₂(?![₀-₉])/);
  assert.equal(at(classical, 14, 2)[0].label, "h₃²");
  assert.equal(at(classical, 22, 9)[0].label, "Ph₀d₀");
  assert.equal(at(classical, 62, 2)[0].label, "h₅²");
  assert.deepEqual(
    at(classical, 18, 4)
      .map((c) => c.label)
      .sort(),
    ["f₀", "h₁³h₄"],
  );
  assert.ok(motivic.some((c) => c.label === "τg"));
  for (const c of [...classical, ...motivic]) assert.doesNotMatch(c.label ?? "", /[A-Za-z]\d|\^|again|\.|'/);
  assert.ok(classical.every((c) => !/τ/.test(c.label ?? "")));
  assert.ok(classical.filter((c) => !c.label).length <= 37);
});

test("the names respect the products Isaksen, Wang and Xu publish for the classical page", () => {
  const { columns, rows } = load("iwx-classical-e2-2");
  const col = Object.fromEntries(columns.map((c, i) => [c, i]));
  const find = (stem, f, raw) => {
    const hits = at(classical, stem, f).filter((c) => [c.label, c.also].includes(nameOf(raw)));
    return hits.length === 1 ? hits[0] : null;
  };
  let n = 0;
  for (const r of rows)
    [0, 1, 3].forEach((d, i) => {
      const [stem, f] = [r[col.stem], r[col.f]];
      const c = find(stem, f, r[col.name]);
      const t = r[col[`h${i}`]] && find(stem + d, f + 1, r[col[`h${i}`]]);
      if (!c || !t || rows.filter((x) => x[col.stem] === stem + d && x[col.f] === f + 1).length > 1) return;
      n++;
      assert.ok(
        c.h[i].some(([j]) => j === t.i),
        `h${i} times ${c.label}`,
      );
    });
  assert.ok(n > 250, `${n} products`);
});

test("anchors are unique, and the classical classes are the free ones over ℂ, in the same order", () => {
  for (const cs of [classical, motivic]) assert.equal(new Set(cs.map((c) => c.id)).size, cs.length);
  const free = motivic.filter((c) => c.kill === null);
  assert.deepEqual(
    free.map((c) => [c.stem, c.f]),
    classical.map((c) => [c.stem, c.f]),
  );
  assert.ok(classical.every((c, i) => c.over === free[i]));
});

test("h₁-towers over ℂ: h₁⁴ starts one, its multiples are left out", () => {
  assert.deepEqual([at(motivic, 4, 4)[0].kill, at(motivic, 4, 4)[0].tower], [1, 1]);
  assert.equal(at(motivic, 5, 5)[0].tower, 2);
  assert.ok(motivic.every((c) => !c.tower || c.kill === 1));
  assert.ok(classical.every((c) => !c.tower));
});

test("weights of a class, the length of a 2-primary part", () => {
  assert.deepEqual(
    [5, 4, 3].map((w) => inWeight(at(motivic, 4, 4)[0], w)),
    [false, true, false],
  );
  assert.equal(twoLength("Z/2 + (Z/4)^2 + Z/504"), 8);
  assert.equal(twoLength("0"), 0);
  assert.equal(twoLength("Z/3"), 0);
  assert.equal(twoLength("Z"), null);
  assert.equal(twoLength("Z/2 . Z/2"), null);
});

test("the chart has a circle for every class but the end of the h₀-tower and the h₁-towers, each linked to the table", () => {
  for (const cs of [classical, motivic]) {
    const ids = [];
    for (const [from, to] of [
      [0, 40],
      [41, names.last_stem],
    ]) {
      const svg = extChart(cs, from, to);
      assert.doesNotMatch(svg, /NaN|undefined/);
      ids.push(...[...svg.matchAll(/href="#([^"]+)"/g)].map((m) => m[1]));
    }
    assert.deepEqual(
      ids.filter((id) => !id.startsWith("c-0-") && id !== "stem-0").sort(),
      cs
        .filter((c) => c.stem > 0 && c.tower < 2)
        .map((c) => c.id)
        .sort(),
    );
  }
});

test("Adams's edge: no class above it, one on each step, and the steps are drawn only where they are asked for", () => {
  const top = Math.floor(names.last_stem / 2);
  for (let f = 1; f <= top; f++) {
    const stems = classical.filter((c) => c.f === f && c.stem > 0).map((c) => c.stem);
    assert.equal(Math.min(...stems), edgeStem(f), `filtration ${f}`);
  }
  assert.match(extChart(classical, 32, 63, undefined, edgeStem), /class="edge"/);
  assert.doesNotMatch(extChart(motivic, 32, 63), /class="edge"/);
});

test("the cost of the program: rows in order, never cheaper with a longer range, and a curve for each run", () => {
  const { columns, rows } = load("cmot-timing");
  assert.ok(rows.every((r) => r.length === columns.length && r[1] >= r[0] + Math.floor((r[0] + 3) / 2)));
  assert.deepEqual(rows.at(-1).slice(0, 2), [136, 205]);
  for (let i = 1; i < rows.length; i++)
    for (let j = 0; j < columns.length; j++)
      if (rows[i][j] !== null) assert.ok(rows[i][j] >= rows[i - 1][j], `${columns[j]} ${i}`);
  const novikov = load("algnov-timing");
  assert.deepEqual(
    novikov.rows.map((r) => r.slice(0, 2)),
    [50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150].map((n) => [n, n <= 100 ? 5 : 1]),
  );
  for (let i = 1; i < novikov.rows.length; i++)
    for (const j of [2, 3]) assert.ok(novikov.rows[i][j] > novikov.rows[i - 1][j]);
  const dotted = curves({
    xs: [50, 60],
    series: [{ name: "a", cls: "c1", ys: [1, 2] }],
    ticks: [
      [1, "1"],
      [2, "2"],
    ],
    from: 40,
    dots: true,
    tip: String,
    label: "dots",
  });
  assert.equal(dotted.match(/<circle/g).length, 2);
  assert.doesNotMatch(dotted, /NaN|undefined/);
  const svg = curves({
    xs: [2, 50, 100],
    series: [
      { name: "a", cls: "c1", ys: [1, 10, 100] },
      { name: "b", cls: "c2", ys: [1, 5, null] },
    ],
    ticks: [
      [1, "1"],
      [100, "100"],
    ],
    log: true,
    tip: (i) => `point ${i}`,
    label: "two curves",
  });
  assert.equal(svg.match(/class="line/g).length, 2);
  assert.equal(svg.match(/<title>/g).length, 3);
  assert.doesNotMatch(svg, /NaN|undefined/);
});

test("the odd primes: names, towers of β₁, and one dot for each class", () => {
  assert.equal(oddName("b 1 1 1"), "β₁");
  assert.equal(oddName("a1 b1^2 b 1 1 1"), "α₁β₁³");
  assert.equal(oddName("b1^2 b 9 6 2"), "β₁²β<sub>9/6,2</sub>");
  assert.equal(oddName("a1 b 2 1 1"), "α₁β<sub>2</sub>");
  for (const p of [3, 23]) {
    const t = load(`adams-novikov-${p}`);
    const cs = oddClasses(t);
    assert.equal(new Set(cs.map((c) => c.id)).size, t.rows.length);
    // every class is in exactly one tower
    const heads = cs.filter((c) => !c.under);
    assert.equal(
      heads.reduce((n, c) => n + 1 + c.height, 0),
      t.rows.length,
    );
    const svg = oddChart(cs, t);
    assert.equal(svg.match(/h0/g).length, t.rows.length);
    assert.doesNotMatch(svg, /NaN|undefined/);
  }
});

test("the odd primes: the least height of a class, from its filtration", () => {
  assert.deepEqual(
    [2, 6, 7, 12, 13, 20, 21, 55].map((s) => lowestHeight(5, s)),
    [2, 2, 3, 3, 4, 4, 4, 4],
  );
  assert.deepEqual(
    [2, 6, 7, 12, 13, 20, 21, 30, 31, 53].map((s) => lowestHeight(7, s)),
    [2, 2, 3, 3, 4, 4, 5, 5, 6, 6],
  );
  assert.ok([2, 7, 52].every((s) => lowestHeight(3, s) === 2)); // p − 1 divides 2
  assert.throws(() => lowestHeight(5, 1)); // the line s = 1 is the image of J, height 1
  assert.throws(() => lowestHeight(2, 2));
  for (const p of [3, 5, 7, 11, 13, 17, 19, 23]) {
    const { groups, rows } = load(`adams-novikov-${p}`);
    const top = Math.max(...groups.map((g) => g[0]));
    const bands = heightBands(p, top, groups);
    assert.equal(
      bands.reduce((n, b) => n + b.groups, 0),
      groups.length,
    );
    assert.ok(bands.every((b, i) => !i || (b.from === bands[i - 1].to + 1 && b.n === bands[i - 1].n + 1)));
    // the betas of line 2 have height 2, so the bound must allow it
    assert.ok(rows.filter((r) => r[0] === 2).every((r) => lowestHeight(p, r[0]) === 2));
  }
  // the first class of height at least 3 at the prime 5 is α₁β₁³, in stem 121
  const five = oddClasses(load("adams-novikov-5")).filter((c) => lowestHeight(5, c.s) > 2);
  const first = five.reduce((a, b) => (b.stem < a.stem ? b : a));
  assert.deepEqual([first.stem, first.s, first.name], [121, 7, "α₁β₁³"]);
});

test("classes and groups as text", () => {
  assert.equal(classText("rho^4 (f0 or t h1^3 h4)"), "ρ⁴(f₀ or τh₁³h₄)");
  assert.equal(classText("t^2 h0 e0 + rho t^2 h1 e0"), "τ²h₀e₀ + ρτ²h₁e₀");
  assert.equal(classText("t t h1 g"), "τ²h₁g");
  assert.equal(classText("t^2 P h1^2"), "τ²Ph₁²");
  assert.equal(groupText([5, 1, 1]), "ℤ/32 ⊕ (ℤ/2)²");
  assert.equal(groupText([]), "0");
  assert.deepEqual(twoExponents("Z/2 + (Z/4)^2 + Z/504"), [3, 2, 2, 1]);
  assert.equal(twoExponents("Z_2"), null);
});

test("over ℂ the file of the differentials and the classes of the page fit", () => {
  const data = load("motivic-c-adams-2");
  const byKey = new Map(motivic.map((c) => [c.key, c]));
  const at = (x) => byKey.get(x.join());
  // a name of the source for a class that has another one in our table, or a power of τ before it
  const same = {
    "Δh₂²": "Δh₂²",
    "h₀Δh₂²": "h₀r",
    "h₀h₂²g": "h₁³h₄c₀",
    "τh₁d₀²": "h₁d₀²",
    "τd₀e₀": "d₀e₀",
    "τ²d₀e₀": "d₀e₀",
    "τh₁d₁": "h₁d₁",
    "τe₀g": "e₀g",
    "τ²e₀g": "e₀g",
    "τPd₀e₀": "Pd₀e₀",
    "τ²Pd₀e₀": "Pd₀e₀",
  };
  const named = (name) => same[classText(name)] ?? classText(name);
  for (const [r, s, f, w, name, xs, value, y] of data.differentials) {
    const b = at(y);
    assert.deepEqual([b.stem, b.f, b.label], [s - 1, f + r, named(value)]);
    assert.ok(b.w >= w);
    name.split(" + ").forEach((n, i) => {
      const a = at(xs[i]);
      assert.deepEqual([a.stem, a.f, a.label], [s, f, named(n)]);
      assert.ok(a.w >= w);
    });
  }
  for (const [xs, r, y, w] of data.moved)
    for (const x of xs) {
      const [a, b] = [at(x), at(y)];
      assert.deepEqual([a.stem - 1, a.f + r], [b.stem, b.f]);
      assert.ok(w <= a.w && w <= b.w);
    }
  assert.equal(data.last_stem, 40);
});
