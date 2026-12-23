// The Adams–Novikov E₂ terms at odd primes (data/ext/adams-novikov-P.json, SPEC §13.47): names, towers and the chart. Pure; the
// pages are web/site/pages/odd.mjs.
import { subNum, supNum } from "./groups.mjs";

const sup = (n) => (n > 1 ? supNum(n) : "");
/** "a1 b1^2 b 9 7 1" -> "α₁β₁²β<sub>9/7</sub>"; HTML. */
export function oddName(raw) {
  const [, a, n, m, j, i] = /^(a1 )?(?:b1\^(\d+) )?b (\d+) (\d+) (\d+)$/.exec(raw);
  const first = +m === 1;
  const power = +(n || 0) + (first ? 1 : 0);
  const beta = first ? "" : `β<sub>${m}${+j > 1 || +i > 1 ? `/${j}` : ""}${+i > 1 ? `,${i}` : ""}</sub>`;
  return `${a ? "α₁" : ""}${power ? `β₁${sup(power)}` : ""}${beta}`;
}

/** The rows of a table as classes, with the tower of multiples by β₁ of each class: `under` is the class it is β₁ times, up to a unit. */
export function oddClasses({ prime, q, rows }) {
  const cs = rows.map(([s, t, f, name, p, alpha1, beta1], i) => ({ i, s, t, f, stem: q * t - s, name: name && oddName(name), p, alpha1, beta1 }));
  const used = new Map();
  for (const c of cs) {
    const place = `c-${c.stem}-${c.s}`;
    const n = (used.get(place) || 0) + 1;
    used.set(place, n);
    c.id = n > 1 ? `${place}-${n}` : place;
    c.place = `${c.stem}, ${c.s}`;
  }
  for (const c of cs)
    if (c.beta1.length === 1 && c.beta1[0][1] % prime) {
      const to = cs[c.beta1[0][0]];
      if (!to.under) [to.under, c.next] = [c, to];
    }
  for (const c of cs) {
    c.height = 0;
    for (let x = c.next; x; x = x.next) c.height++;
  }
  return cs;
}

/** Across: t, the internal degree over q; up: s. One dot per class, lines for α₁ (one on, one up) and β₁ (p on, two up). */
export function oddChart(cs, { prime, tmax, q }) {
  const ux = Math.max(3, Math.min(14, Math.floor(3600 / tmax)));
  const uy = 9;
  const [LEFT, TOP] = [34, 8];
  const top = Math.max(...cs.map((c) => c.s)) + 1;
  const W = LEFT + (tmax + 1) * ux + 10;
  const H = TOP + (top + 1) * uy + 34;
  const Y = (s) => H - 34 - (s + 0.5) * uy;
  const at = new Map();
  for (const c of cs) at.set(`${c.s},${c.t}`, [...(at.get(`${c.s},${c.t}`) || []), c]);
  const r1 = (x) => Math.round(x * 10) / 10;
  const X = new Map();
  for (const g of at.values()) g.forEach((c, j) => X.set(c.i, r1(LEFT + (c.t + 0.5) * ux + (j - (g.length - 1) / 2) * Math.min(2.5, ux / g.length))));
  const out = [];
  const step = [prime, 5 * prime, 10 * prime].find((n) => n * ux >= 60) ?? 20 * prime;
  for (let t = 0; t <= tmax; t += step)
    out.push(
      `<path class="g" d="M${r1(LEFT + (t + 0.5) * ux)} ${TOP}V${H - 34}"/><text x="${r1(LEFT + (t + 0.5) * ux)}" y="${H - 18}" text-anchor="middle">${t}</text>` +
        `<text x="${r1(LEFT + (t + 0.5) * ux)}" y="${H - 4}" text-anchor="middle">(${q * t})</text>`,
    );
  for (let s = 2; s <= top; s += 10)
    out.push(`<path class="g" d="M${LEFT} ${Y(s)}H${W - 10}"/><text x="${LEFT - 6}" y="${Y(s) + 4}" text-anchor="end">${s}</text>`);
  for (const [cls, key] of [["h2", "beta1"], ["h1", "alpha1"]]) {
    const lines = cs.flatMap((c) => c[key].map(([to]) => `M${X.get(c.i)} ${Y(c.s)}L${X.get(to)} ${Y(cs[to].s)}`));
    out.push(`<path class="${cls}" d="${lines.join("")}"/>`);
  }
  out.push(`<path class="dots" d="${cs.map((c) => `M${X.get(c.i)} ${Y(c.s)}h0`).join("")}"/>`);
  return (
    `<div class="tablewrap ext-wrap"><svg class="ext-chart" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" aria-hidden="true">` +
    `${out.join("")}</svg></div>`
  );
}
/** "ℤ/9 ⊕ ℤ/3" from exponents. */
export const cyclic = (p, exponents) => [...exponents].sort((a, b) => b - a).map((e) => `ℤ/${p ** e}`).join(" ⊕ ");
export { subNum };
