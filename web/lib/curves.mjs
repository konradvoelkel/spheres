// Line charts of a program's cost against the stem (/tools/, SPEC §13.38). Pure.
const W = 560;
const LEFT = 52;
const RIGHT = 118; // room for the names at the ends of the lines
const TOP = 14;
const BOTTOM = 40;
const r1 = (x) => Math.round(x * 10) / 10;

/**
 * One panel. `xs`: the stems with a measurement; the axis goes from `from` (0) to the last; `dots`: mark each measurement, for points that are runs of their own; `series`: [{ name, cls, ys }], a missing y is null; `ticks`: [[value, text], …] of the y axis, whose
 * first and last are its ends; `log`: a logarithmic y axis; `tip(i)`: what a pointer over stem xs[i] reads; `label`: the chart in one
 * sentence for screen readers. The numbers stand in a table beside the chart.
 */
export function curves({ xs, series, ticks, log = false, height = 260, from = 0, dots = false, tip, label }) {
  const f = log ? Math.log : (y) => y;
  const [lo, hi] = [f(ticks[0][0]), f(ticks.at(-1)[0])];
  const X = (x) => r1(LEFT + ((x - from) / (xs.at(-1) - from)) * (W - LEFT - RIGHT));
  const Y = (y) => r1(height - BOTTOM - ((f(y) - lo) / (hi - lo)) * (height - TOP - BOTTOM));
  const out = ticks.map(
    ([v, text]) =>
      `<path class="g" d="M${LEFT} ${Y(v)}H${W - RIGHT}"/><text x="${LEFT - 8}" y="${Y(v) + 4}" text-anchor="end">${text}</text>`,
  );
  for (let x = from; x <= xs.at(-1); x += 20)
    out.push(`<text x="${X(x)}" y="${height - BOTTOM + 18}" text-anchor="middle">${x}</text>`);
  out.push(`<text x="${(LEFT + W - RIGHT) / 2}" y="${height - 4}" text-anchor="middle">stem</text>`);
  const ends = [];
  for (const { name, cls, ys } of series) {
    const pts = ys.flatMap((y, i) => (y === null ? [] : [[X(xs[i]), Y(Math.max(y, ticks[0][0]))]]));
    out.push(`<path class="line ${cls}" d="M${pts.map((p) => p.join(" ")).join("L")}"/>`);
    if (dots) out.push(...pts.map(([x, y]) => `<circle class="dot ${cls}" cx="${x}" cy="${y}" r="3.5"/>`));
    // a line that ends early has its name on its left, where no other line runs above it
    if (ys.at(-1) === null) {
      out.push(`<text class="name" x="${pts.at(-1)[0] - 8}" y="${pts.at(-1)[1] - 4}" text-anchor="end">${name}</text>`);
      continue;
    }
    ends.push({ name, x: pts.at(-1)[0], y: pts.at(-1)[1], at: pts.at(-1)[1] });
  }
  // the names keep 16 px from each other
  ends.sort((a, b) => a.y - b.y);
  for (let i = 1; i < ends.length; i++) ends[i].at = Math.max(ends[i].at, ends[i - 1].at + 16);
  for (const e of ends) out.push(`<text class="name" x="${e.x + 7}" y="${r1(e.at + 4)}">${e.name}</text>`);
  // a pointer reads the nearest measurement
  const edge = (i) => (i < 0 ? LEFT : i > xs.length - 2 ? X(xs.at(-1)) + 4 : (X(xs[i]) + X(xs[i + 1])) / 2);
  xs.forEach((x, i) =>
    out.push(
      `<g class="at"><rect x="${r1(edge(i - 1))}" y="${TOP}" width="${r1(edge(i) - edge(i - 1))}" height="${height - TOP - BOTTOM}"/>` +
        `<path d="M${X(x)} ${TOP}V${height - BOTTOM}"/><title>${tip(i)}</title></g>`,
    ),
  );
  return `<svg class="curves" viewBox="0 0 ${W} ${height}" role="img" aria-label="${label}">${out.join("")}</svg>`;
}
