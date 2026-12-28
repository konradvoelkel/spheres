// The faint drawings beside the headings of the site's areas (SPEC §13.51): one motif for each area, computed here, an SVG of
// 1600 × 900 in one ink. The site uses it as a CSS mask over the brand colour, so one file serves light and dark.
// Pure: the two drawings made from data get the data as arguments; web/site/backdrops.mjs writes the files.
//
// **Why these.** A reading, not mathematics. Ext: the Adams $E_2$ page to stem 95, the thing on the page. Open problems: circles
// that touch in one point, the point left white, the place we cannot fill in. Lean: the sphere cut by the octahedron's nine mirrors
// into 48 equal triangles, small pieces without a gap. Tools: trefoils on a torus, the fibres of a map of Hopf invariant six, which
// look wound by a machine. Techniques: two circles become one, a step in the film of $2\eta=0$. Notes: a framed circle, three times,
// until the frame is at rest, the drawing that explains stem 1. Corrections: two families of circles slightly out of register, two
// sources that almost agree. References: every source a spine by year, the taller the more often its id occurs in `data/atlas.yaml`;
// the width is decoration. Contribute: circles packed in a circle, with room for one more in every gap. About: the globe of the
// logo, the whole. No motif serves two areas.
//
// **Tried and dropped.** A drawing across the whole width of the page ran under the introductions. Drawings on the atlases (the
// stems on a spiral) and on Maps (fibres of the Hopf map) compete with the console and the diagram.
//
// **How it is drawn.** `web/lib/backdrops.mjs` computes each as an SVG with one ink and three strengths of line, at every build,
// since the shelf of the sources and the Ext chart are made from the data. A new area gets a function there, not a file from
// elsewhere.

const { abs, atan2, ceil, cos, exp, floor, hypot, log, log1p, max, min, PI, round, sin, sqrt, tan } = Math;
const TAU = 2 * PI;
const INK = "#007d7e";
const W = 1600;
const H = 900;

// ---------- the pen ----------
// Three strengths and no others: heavy for the one thing a drawing is about, plain, fine. [width, opacity]
export const HEAVY = 0;
export const PLAIN = 1;
export const FINE = 2;
const PEN = [
  [2.8, 1],
  [1.2, 0.7],
  [0.8, 0.4],
];
const f = (x) => String(round(x * 10) / 10);
/** A curve without the points where it is straight to a fifth of a unit (Douglas and Peucker). */
function thin(p) {
  const a = p[0];
  const b = p.at(-1);
  const n = hypot(b[0] - a[0], b[1] - a[1]);
  let most = 0;
  let at = 0;
  for (let i = 1; i < p.length - 1; i++) {
    const [x, y] = [p[i][0] - a[0], p[i][1] - a[1]];
    const d = n ? abs(x * (b[1] - a[1]) - y * (b[0] - a[0])) / n : hypot(x, y);
    if (d > most) [most, at] = [d, i];
  }
  return most > 0.2 ? [...thin(p.slice(0, at + 1)).slice(0, -1), ...thin(p.slice(at))] : [a, b];
}
function pen() {
  const lines = ["", "", ""];
  const dots = ["", "", ""];
  return {
    line(p, s) {
      if (p.length > 1)
        lines[s] +=
          "M" +
          thin(p)
            .map((x) => `${f(x[0])} ${f(x[1])}`)
            .join("L");
    },
    ring(x, y, r, s) {
      const d = `a${f(r)} ${f(r)} 0 1 0 `;
      lines[s] += `M${f(x - r)} ${f(y)}${d}${f(2 * r)} 0${d}${f(-2 * r)} 0z`;
    },
    dot(x, y, r) {
      dots[HEAVY] += `<circle cx="${f(x)}" cy="${f(y)}" r="${f(r)}"/>`;
    },
    svg: (title) =>
      `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" preserveAspectRatio="xMidYMid slice">` +
      `<title>${title}</title><g fill="none" stroke="${INK}" stroke-linecap="round" stroke-linejoin="round">` +
      lines.map((d, s) => (d ? `<path stroke-width="${PEN[s][0]}" opacity="${PEN[s][1]}" d="${d}"/>` : "")).join("") +
      dots.map((d) => (d ? `<g stroke="none" fill="${INK}">${d}</g>` : "")).join("") +
      "</g></svg>\n",
  };
}
const range = (n, a = 0, b = 1) => Array.from({ length: n + 1 }, (_, i) => a + ((b - a) * i) / n);
/** Draws a curve in runs: `keep` says whether a point is drawn, `strength` with which strength. */
function runs(k, points, strength) {
  let run = [];
  let last = null;
  for (const [p, on] of points) {
    const s = on ? strength(p) : null;
    if (s !== null) run.push(p);
    if (s !== last) {
      if (last !== null) k.line(run, last);
      run = s === null ? [] : [p];
    }
    last = s;
  }
  if (last !== null) k.line(run, last);
}

// ---------- complex numbers and rotations ----------
const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
/** The square root with real part ≥ 0. */
const root = (a) => {
  const r = sqrt(hypot(...a));
  const t = atan2(a[1], a[0]) / 2;
  return [r * cos(t), r * sin(t)];
};
/** A turn about the vertical axis, then a tilt; the third coordinate points away from the viewer. */
const seen = (yaw, pitch) => (p) => {
  const x = cos(yaw) * p[0] - sin(yaw) * p[1];
  const y = sin(yaw) * p[0] + cos(yaw) * p[1];
  return [x, cos(pitch) * p[2] + sin(pitch) * y, cos(pitch) * y - sin(pitch) * p[2]];
};

// ---------- Ext ----------
/** The classical Adams E₂ page at 2 to stem 95 from the rows of data/ext/motivic-c-large.csv.gz (the classes that are not τ-torsion). */
export function extDrawing(rows) {
  const k = pen();
  const byDegree = new Map();
  const byName = new Map();
  for (const r of rows) {
    if (+r[0] > 95 || r[4] !== "") continue;
    const degree = `${r[0]},${r[1]}`;
    if (!byDegree.has(degree)) byDegree.set(degree, []);
    byDegree.get(degree).push(r);
    byName.set(`${degree},${r[2]}`, r);
  }
  const at = (r) => {
    const all = byDegree.get(`${r[0]},${r[1]}`);
    const i = all.indexOf(r) - (all.length - 1) / 2;
    return [40 + 16.1 * +r[0] + i * 5, 868 - 17.6 * +r[1] - i * 3];
  };
  for (const r of byName.values()) {
    const p = at(r);
    for (const i of [0, 1, 2]) {
      if (!r[5 + i] || r[5 + i] === "?") continue;
      for (const term of r[5 + i].split("+")) {
        const to = byName.get(`${+r[0] + 2 ** i - 1},${+r[1] + 1},${term.split("*").at(-1)}`);
        if (to && at(to)[1] > -20) k.line([p, at(to)], i === 2 ? FINE : PLAIN);
      }
    }
    if (p[1] > -10) k.dot(...p, +r[1] <= 1 ? 5 : 2.9);
  }
  return k.svg("The classical Adams E₂ page at the prime 2 to stem 95");
}

// ---------- Open problems ----------
/** Circles that all touch in one point; the point stays white. */
function openDrawing() {
  const k = pen();
  const [x0, y0, white, a] = [1060, 400, 62, -0.6];
  const ring = (dx, dy, r, s) =>
    runs(
      k,
      range(900, 0, TAU).map((u) => {
        const p = [x0 + dx * r + r * cos(u), y0 + dy * r + r * sin(u)];
        return [p, hypot(p[0] - x0, p[1] - y0) > white];
      }),
      () => s,
    );
  for (let i = 1; i <= 34; i++)
    for (const g of [1, -1]) {
      ring(-g * sin(a), g * cos(a), 1900 / i, i === 6 && g === 1 ? HEAVY : i % 2 ? FINE : PLAIN);
      if (i % 3 === 0) ring(g * cos(a), g * sin(a), 1900 / i, FINE);
    }
  for (const [dx, dy, s] of [
    [cos(a), sin(a), PLAIN],
    [-sin(a), cos(a), FINE],
  ])
    for (const g of [white, -white])
      k.line(
        [
          [x0 + g * dx, y0 + g * dy],
          [x0 + g * 24 * dx, y0 + g * 24 * dy],
        ],
        s,
      );
  return k.svg("Circles that all touch in one point, the point left white");
}

// ---------- Lean ----------
/** Klein's forms of the octahedron in u = t⁴: W³ − X² = 108 f⁴. The function J = W³/108f⁴ is real on the nine mirrors. */
export function octahedron(t) {
  const u = mul(mul(t, t), mul(t, t));
  const poly = (...c) => c.reduce((s, x) => [mul(s, u)[0] + x, mul(s, u)[1]], [0, 0]);
  const w = poly(1, 14, 1);
  const x = poly(1, -33, -33, 1);
  const v = poly(1, -1);
  const v2 = mul(v, v);
  return { w3: mul(mul(w, w), w), x2: mul(x, x), f4: mul(u, mul(v2, v2)) };
}
/** The level lines of a function on a grid with step g (marching squares); value(i, j) is null where nothing is drawn. */
function levels(nx, ny, g, value, level) {
  const ends = new Map();
  const point = new Map();
  const join = (p, q) => {
    for (const [a, b] of [
      [p, q],
      [q, p],
    ])
      if (ends.has(a)) ends.get(a).push(b);
      else ends.set(a, [b]);
  };
  const cross = (i, j, di, dj) => {
    const a = value(i, j) - level;
    const b = value(i + di, j + dj) - level;
    if (a < 0 === b < 0) return null;
    const key = 2 * (j * nx + i) + dj;
    point.set(key, [(i + (di * a) / (a - b)) * g, (j + (dj * a) / (a - b)) * g]);
    return key;
  };
  for (let j = 0; j + 1 < ny; j++)
    for (let i = 0; i + 1 < nx; i++) {
      const [a, b, c, d] = [value(i, j), value(i + 1, j), value(i, j + 1), value(i + 1, j + 1)];
      if (a === null || b === null || c === null || d === null) continue;
      if (min(a, b, c, d) >= level || max(a, b, c, d) < level) continue;
      const on = [cross(i, j, 1, 0), cross(i + 1, j, 0, 1), cross(i, j + 1, 1, 0), cross(i, j, 0, 1)].filter(
        (x) => x !== null,
      );
      for (let m = 0; m + 1 < on.length; m += 2) join(on[m], on[m + 1]);
    }
  const out = [];
  const walk = (start) => {
    const line = [point.get(start)];
    let here = start;
    while (ends.get(here)?.length) {
      const next = ends.get(here).pop();
      const back = ends.get(next);
      back.splice(back.indexOf(here), 1);
      line.push(point.get(next));
      here = next;
    }
    out.push(line);
  };
  for (const [key, to] of ends) if (to.length === 1) walk(key);
  for (const [key, to] of ends) if (to.length) walk(key);
  return out.filter((l) => l.length > 3);
}
/** The sphere cut into 48 equal triangles, in stereographic projection, with the net of |J| and arg J in each. */
function leanDrawing() {
  const k = pen();
  const g = 4;
  const [nx, ny] = [W / g + 1, H / g + 1];
  const size = new Float64Array(nx * ny);
  const angle = new Float64Array(nx * ny);
  // a rotation of the sphere, so that no corner is in the middle: t = (a z + b)/(−b̄ z + ā)
  const [a, b] = [
    [cos(0.42) * cos(0.35), cos(0.42) * sin(0.35)],
    [sin(0.42) * cos(0.9), sin(0.42) * sin(0.9)],
  ];
  const over = (p, q) => {
    const d = q[0] * q[0] + q[1] * q[1];
    return [(p[0] * q[0] + p[1] * q[1]) / d, (p[1] * q[0] - p[0] * q[1]) / d];
  };
  for (let j = 0; j < ny; j++)
    for (let i = 0; i < nx; i++) {
      const z = [(i * g - W / 2) / 330, -(j * g - H / 2) / 330];
      const [p, q] = [mul(a, z), mul([-b[0], b[1]], z)];
      const { w3, f4 } = octahedron(over([p[0] + b[0], p[1] + b[1]], [q[0] + a[0], q[1] - a[1]]));
      size[j * nx + i] = log(hypot(...w3) / (108 * hypot(...f4)) + 1e-30);
      angle[j * nx + i] = atan2(w3[1], w3[0]) - atan2(f4[1], f4[0]);
    }
  // the same white disc round every corner, where the net would run together
  const free = (i, j) => {
    const n = j * nx + i;
    if (size[n] < 2) return true;
    const dx = size[j * nx + min(i + 1, nx - 1)] - size[j * nx + max(i - 1, 0)];
    const dy = size[min(j + 1, ny - 1) * nx + i] - size[max(j - 1, 0) * nx + i];
    return hypot(dx, dy) / (2 * g) < 4 / 13;
  };
  const open = Uint8Array.from(size, (_, n) => free(n % nx, floor(n / nx)));
  const rings = (i, j) => (open[j * nx + i] ? size[j * nx + i] : null);
  for (let v = -6; v < 40; v += 0.8) for (const l of levels(nx, ny, g, rings, v)) k.line(l, FINE);
  for (const l of levels(nx, ny, g, rings, 1e-6)) k.line(l, PLAIN);
  for (let m = 0; m < 12; m++) {
    const ray = (i, j) => {
      const n = j * nx + i;
      const t = angle[n] - (m * PI) / 6;
      return open[n] && size[n] > -9 && cos(t) > 0 ? sin(t) : null;
    };
    for (const l of levels(nx, ny, g, ray, 0)) k.line(l, m === 0 ? HEAVY : m === 6 ? PLAIN : FINE);
  }
  return k.svg("The sphere cut into 48 equal triangles by the nine mirrors of the octahedron");
}

// ---------- Tools ----------
/** Fibres of (z, w) ↦ z³/w² on S³ over one circle of latitude: trefoils on a torus, any two linked six times. */
function toolsDrawing() {
  const k = pen();
  const view = seen(0.3, 0.95);
  // |z| = sin a, |w| = cos a with sin³a / cos²a = tan(latitude / 2)
  const goal = tan(1.35 / 2);
  let [lo, hi] = [0, PI / 2];
  for (let i = 0; i < 50; i++) {
    const m = (lo + hi) / 2;
    if (sin(m) ** 3 / cos(m) ** 2 < goal) lo = m;
    else hi = m;
  }
  for (let i = 0; i < 24; i++) {
    const fibre = range(240, 0, TAU).map((t) => {
      const [u, v] = [2 * t + (TAU * i) / 24 / 3, 3 * t];
      const s = 1 / (1.0001 - cos(lo) * sin(v));
      const [x, y, z] = view([sin(lo) * cos(u) * s, sin(lo) * sin(u) * s, cos(lo) * cos(v) * s]);
      return [900 + 215 * x, 455 - 215 * y, z];
    });
    runs(
      k,
      fibre.map((p) => [p, true]),
      (p) => (i === 5 ? HEAVY : p[2] < 0 ? PLAIN : FINE),
    );
  }
  return k.svg("Fibres of a map of Hopf invariant six: trefoils that fill a torus");
}

// ---------- Techniques and Notes ----------
/** The curve |u² − 1| = c, with s = arg(u² − 1) and the unit normal: two loops for c < 1, one for c > 1. */
function cassini(c, n) {
  const at = (s) => root([1 + c * cos(s), c * sin(s)]);
  const withNormal = (u, s) => {
    const d = mul([mul(u, u)[0] - 1, mul(u, u)[1]], [u[0], -u[1]]);
    return { u, s, normal: [d[0] / hypot(...d), d[1] / hypot(...d)] };
  };
  if (c < 1)
    return [1, -1].map((g) =>
      range(n, 0, TAU).map((s) =>
        withNormal(
          at(s).map((x) => g * x),
          s,
        ),
      ),
    );
  let last = null;
  return [
    range(2 * n, 0, 2 * TAU).map((s) => {
      const u = at(s);
      last = last && u[0] * last[0] + u[1] * last[1] < 0 ? [-u[0], -u[1]] : u;
      return withNormal(last, s);
    }),
  ];
}
/** The level lines of |u² − 1| and the lines across them; on the heavy one two circles become one. */
function techniquesDrawing() {
  const k = pen();
  const P = (u) => [860 + 330 * u[0], 450 - 330 * u[1]];
  for (let j = -9; j <= 15; j++)
    if (j)
      for (const l of cassini(exp(0.19 * j), 120))
        k.line(
          l.map((x) => P(x.u)),
          j % 3 ? FINE : PLAIN,
        );
  for (const g of [1, -1]) {
    const branch = (c, s) => P(root([1 + c * cos(s), c * sin(s)]).map((x) => g * x));
    k.line(
      range(180, -PI, PI).map((s) => branch(1, s)),
      HEAVY,
    );
    for (let i = 0; i < 48; i++)
      k.line(
        range(60, -3, 2.4).map((j) => branch(exp(j), -PI + (TAU * (i + 0.5)) / 48)),
        FINE,
      );
  }
  return k.svg("Two circles become one: level lines of |u² − 1|");
}
/** The vector (1, 0, 0) turned by the belt trick: by s about the third axis for h = 0, not at all for h = 1. */
export function belt(s, h) {
  const [S, K] = [sin((h * PI) / 2), cos((h * PI) / 2)];
  const [w, x, y, z] = [S * S + K * K * cos(s / 2), S * K * (1 - cos(s / 2)), 0, K * sin(s / 2)];
  return [w * w + x * x - y * y - z * z, 2 * (x * y + w * z), 2 * (x * z - w * y)];
}
/** A framed circle at three moments of the belt trick: at the end the frame is at rest. */
function notesDrawing() {
  const k = pen();
  const view = seen(0.35, 0.8);
  for (const [h, cx, cy, size] of [
    [0, 215, 700, 80.75],
    [0.45, 610, 560, 114.75],
    [1, 1190, 400, 199.75],
  ]) {
    const P = (v) => [cx + size * view(v)[0], cy - size * view(v)[1]];
    const band = cassini(1.6, 132)[0].map(({ u, s, normal: n }) => {
      const [a, b, c] = belt(s, h);
      return [P([...u, 0]), P([u[0] + 0.42 * (a * n[0] - c * n[1]), u[1] + 0.42 * (a * n[1] + c * n[0]), 0.42 * b])];
    });
    k.line(
      band.map((x) => x[0]),
      HEAVY,
    );
    k.line(
      band.map((x) => x[1]),
      PLAIN,
    );
    for (const x of band) k.line(x, FINE);
  }
  return k.svg("A framed circle at three moments, until its frame is at rest");
}

// ---------- Corrections ----------
/** Two families of circles whose centres are slightly apart. */
function correctionsDrawing() {
  const k = pen();
  for (const [x, y] of [
    [935, 420],
    [1045, 480],
  ])
    for (let i = 1; i <= 62; i++) k.ring(x, y, 19 * i, i === 16 ? HEAVY : i % 4 ? FINE : PLAIN);
  return k.svg("Two families of circles with their centres slightly apart");
}

// ---------- References ----------
/** Every source a spine on one of six shelves, by year; `uses` is how many items cite it, and the height. The widths mean nothing. */
export function refsDrawing(refs) {
  const k = pen();
  const list = [...refs].sort((a, b) => a.year - b.year || (a.id < b.id ? -1 : 1));
  const most = max(1, ...list.map((r) => r.uses));
  const first = list.find((r) => r.uses === most);
  const shelf = ceil(list.length / 6);
  const width = (r) => 14 + (r.id.length % 6) * 5;
  for (let row = 0; row < 6; row++) {
    const books = list.slice(row * shelf, (row + 1) * shelf);
    const y = 140 + row * 146;
    const unit = 1500 / books.reduce((s, r) => s + width(r), 0);
    let x = 50;
    for (const r of books) {
      const h = 62 + (62 * log1p(r.uses)) / log1p(most);
      const [a, b] = [x + 1.5, x + width(r) * unit - 1.5];
      const spine = [
        [a, y],
        [a, y - h],
        [b, y - h],
        [b, y],
      ];
      k.line(spine, r === first ? HEAVY : PLAIN);
      for (const d of [12, 18, h - 14])
        k.line(
          [
            [a, y - h + d],
            [b, y - h + d],
          ],
          FINE,
        );
      x += width(r) * unit;
    }
    k.line(
      [
        [-20, y],
        [W + 20, y],
      ],
      PLAIN,
    );
  }
  return k.svg("Every source of the atlas as a book on a shelf, by year; the taller, the more often cited");
}

// ---------- Contribute ----------
/** Circles in the unit circle, [curvature, x, y], each touching three others, to the curvature `most` (Descartes' theorem). */
export function gasket(most) {
  const out = [];
  const known = new Set();
  const add = (c) => {
    // rounded, and −0 as 0: the same circle is reached on several ways
    const key = c.map((x) => round(x * 1e4) + 0).join();
    if (known.has(key)) return false;
    known.add(key);
    out.push(c);
    return true;
  };
  const go = (four) => {
    for (let i = 0; i < 4; i++) {
      const three = four.filter((_, j) => j !== i);
      const c = 2 * three.reduce((s, x) => s + x[0], 0) - four[i][0];
      if (c > most || c <= 0) continue;
      const next = [
        c,
        ...[1, 2].map((a) => (2 * three.reduce((s, x) => s + x[0] * x[a], 0) - four[i][0] * four[i][a]) / c),
      ];
      if (add(next)) go([...three, next]);
    }
  };
  const start = [
    [-1, 0, 0],
    [2, -0.5, 0],
    [2, 0.5, 0],
    [3, 0, 2 / 3],
  ];
  start.forEach(add);
  go(start);
  return out;
}
function contributeDrawing() {
  const k = pen();
  for (const [c, x, y] of gasket(150))
    k.ring(
      960 + 620 * (cos(0.5) * x - sin(0.5) * y),
      450 - 620 * (sin(0.5) * x + cos(0.5) * y),
      620 / abs(c),
      c < 0 ? HEAVY : c < 16 ? PLAIN : FINE,
    );
  return k.svg("Circles packed in a circle: in every gap there is room for one more");
}

// ---------- About ----------
/** The globe of the logo: its visible half with lines of latitude and longitude every ten degrees. */
function aboutDrawing() {
  const k = pen();
  const [cx, cy, r] = [1080, 520, 640];
  const put = (points, s) =>
    runs(
      k,
      points.map(([x, y, z]) => {
        const [v, w] = [cos(0.3) * y - sin(0.3) * z, sin(0.3) * y + cos(0.3) * z];
        return [[cx + r * (cos(0.42) * x - sin(0.42) * v), cy - r * (sin(0.42) * x + cos(0.42) * v)], w >= -1e-9];
      }),
      () => s,
    );
  const on = (lat, lon) => [cos(lat) * cos(lon), sin(lat), cos(lat) * sin(lon)];
  k.ring(cx, cy, r, HEAVY);
  for (let i = -8; i <= 8; i++)
    put(
      range(360, 0, TAU).map((t) => on((i * PI) / 18, t)),
      i % 3 ? FINE : PLAIN,
    );
  for (let i = 0; i < 36; i++)
    put(
      range(180, -PI / 2, PI / 2).map((t) => on(t, (i * PI) / 18)),
      i % 3 ? FINE : PLAIN,
    );
  return k.svg("The globe of the logo: lines of latitude and longitude");
}

/** The drawings that need no data, by the name of their area. */
export const DRAWINGS = {
  open: openDrawing,
  lean: leanDrawing,
  tools: toolsDrawing,
  techniques: techniquesDrawing,
  notes: notesDrawing,
  corrections: correctionsDrawing,
  contribute: contributeDrawing,
  about: aboutDrawing,
};
