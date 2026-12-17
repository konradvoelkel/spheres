// How far each atlas is (/progress/): where the cells of data/progress.json stand in the pictures and what they say. Used by
// the build (web/site/progress.mjs draws) and in the browser (progress.js reads a picture under the pointer).

// the classes of the pictures, best first: [css name, words, letters of scripts/atlas/progress.py]
export const CLASSES = [
  ["lean", "proved in Lean", "L"],
  ["whole", "wholly known, proved in the literature", "WU"],
  ["part", "partly known", "bepa"],
  ["trace", "only a trace", "t"],
  ["open", "open here", "."],
];
export const classOf = (letter) => CLASSES.find(([, , letters]) => letters.includes(letter))[0];
const SAYS = {
  L: "proved in Lean",
  W: "wholly known, proved in the literature",
  U: "wholly known, its source not yet checked",
  b: "partly known: only over some fields",
  e: "partly known: with an unknown piece",
  p: "partly known: only at some primes",
  a: "announced, not proved",
  t: "only a trace: something is in it",
  ".": "open here",
};
const sub = (x) => `<sub>${x}</sub>`;
const sup = (x) => `<sup>${x}</sup>`;
const bigraded = ({ p, q, b, x }) => `${sub(`${p + x + b - q},${b}`)}(S${sup(`${p},${q}`)})`;
// a group by its place: x its column, y its row (n or the weight)
const GROUP = {
  classical_stable: ({ x }) => `π${sub(x)}${sup("s")}`,
  classical_unstable: ({ x, y }) => `π${sub(x + y)}(S${sup(y)})`,
  etale: ({ x, y }) => `π${sub(x + y)}((S${sup(y)})${sup("∧")}${sub("ℓ")})`,
  motivic_stable: ({ x, y }) => `π${sub(`${x},${y}`)}(𝟙)`,
  motivic_unstable: (at) => `π${bigraded(at)}`,
  eta_periodic: ({ x }) => `π${sub(x)}(𝟙[η⁻¹])`,
  c2_stable: ({ x, y }) => `π${sup("C₂")}${sub(`${x},${y}`)}`,
  c2_unstable: (at) => `π${sup("C₂")}${bigraded(at)}`,
  classical_su: ({ x, y }) => `π${sub(x)}(SU(${y}))`,
  classical_so: ({ x, y }) => `π${sub(x)}(SO(${y}))`,
  classical_sp: ({ x, y }) => `π${sub(x)}(Sp(${y}))`,
};
export const columnWord = (rec) => (rec.axes[0] === "i" ? "degree" : "stem");

/** The columns of an atlas: where they start, how many, and what each holds ({letter: number}). */
export function columns(rec) {
  const at = new Map();
  for (const row of rec.rows) {
    const [first, letters] = row.slice(-2);
    [...letters].forEach((l, i) => {
      const c = at.get(first + i) ?? {};
      c[l] = (c[l] ?? 0) + 1;
      at.set(first + i, c);
    });
  }
  const first = Math.min(...at.keys());
  return { first, held: [...Array(at.size)].map((_, i) => at.get(first + i)) };
}
export const numberOf = (held, letters) => [...letters].reduce((n, l) => n + (held[l] ?? 0), 0);

/** One square per group: how many columns and rows, and per "column,row" its letter and place. Two axes: the columns of the
 *  bar, weights upwards, spheres and groups downwards. Four: a block per sphere S^{p,q}, p to the right, q upwards, and in
 *  it the stems to the right, the weights upwards. */
export function squares(rec) {
  const at = new Map();
  const { first, held } = columns(rec);
  const top = (i) => Math.max(...rec.rows.map((r) => r[i]));
  if (rec.axes.length === 4) {
    const Q = top(1);
    const wide = held.length + 1;
    const high = top(2) + 2;
    for (const [p, q, b, x0, letters] of rec.rows)
      [...letters].forEach((l, i) =>
        at.set(`${(p - 2) * wide + x0 + i - first},${(Q - q) * high + high - 2 - b}`, [l, { p, q, b, x: x0 + i }]),
      );
    return { cols: (top(0) - 1) * wide - 1, rows: (Q + 1) * high - 1, at };
  }
  const low = Math.min(...rec.rows.map((r) => r[0]));
  const rows = top(0) - low + 1;
  for (const [y, x0, letters] of rec.rows) {
    const r = rec.axes[1] === "w" ? rows - 1 - (y - low) : y - low;
    [...letters].forEach((l, i) => at.set(`${x0 + i - first},${r}`, [l, { x: x0 + i, y }]));
  }
  return { cols: held.length, rows, at };
}

/** What stands at a point of a picture (fx, fy from 0 to 1), as HTML; "" where nothing is. */
export function says(rec, view, fx, fy) {
  const group = ([l, at]) => `${GROUP[rec.atlas](at)}<br>${SAYS[l]}`;
  if (view === "squares") {
    const s = squares(rec);
    const cell = s.at.get(`${Math.floor(fx * s.cols)},${Math.floor(fy * s.rows)}`);
    return cell ? group(cell) : "";
  }
  const { first, held } = columns(rec);
  const i = Math.min(held.length - 1, Math.max(0, Math.floor(fx * held.length)));
  if (rec.rows.length === 1) return group([rec.rows[0].at(-1)[i], { x: first + i }]);
  const n = numberOf(held[i], Object.keys(held[i]));
  const parts = CLASSES.map(([, words, letters]) => [numberOf(held[i], letters), words]).filter(([k]) => k);
  return [
    `${columnWord(rec)} ${first + i}: ${n} group${n === 1 ? "" : "s"}`,
    ...parts.map(([k, words]) => `${k} ${words}`),
  ].join("<br>");
}
