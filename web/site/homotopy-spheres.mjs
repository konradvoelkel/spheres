// The groups of homotopy spheres as the bundle has them (scripts/atlas/homotopy_spheres.py), and how they are written: for
// /groups-of-homotopy-spheres/ and for a line on the page of each stem (SPEC §6.6).
import { inline, tex } from "../lib/md.mjs";
import { B } from "./bundle.mjs";

export const PATH = "/groups-of-homotopy-spheres/";
export const SPHERES = new Map(B.homotopy_spheres.map((r) => [r.n, r]));

export const digits = (n) => String(n).replace(/\B(?=(\d{3})+$)/g, " ");
export const LONG = 9; // digits of bP that are still written out in the table
export const bk = (n) => (n + 1) / 4;
export const short = (r) => r.bp.length <= LONG;
/** [size, how often] of equal summands. */
const counted = (group) => {
  const m = new Map();
  for (const q of group) m.set(q, (m.get(q) ?? 0) + 1);
  return [...m];
};
const Z = (q) => `\\mathbb{Z}/${q}`;
const sum = (group) =>
  counted(group)
    .map(([q, e]) => (e > 1 ? `(${Z(q)})^{${e}}` : Z(q)))
    .join("\\oplus ");
const power = (p, e) => (e === 0 ? "1" : e === 1 ? `${p}` : `${p}^{${e}}`);
/** What is known of the part at p: the group, the order, or the two ends of the order. */
export function partTex(p, { exponent: [low, high], group }) {
  if (group) return `$${sum(group)}$`;
  if (low === high) return `order $${power(p, low)}$`;
  return `order $${power(p, low)}$ to $${power(p, high)}$`;
}
export const rest = (r) =>
  r.group
    ? tex(r.group.length ? sum(r.group) : "0", false, PATH)
    : Object.entries(r.parts)
        .map(([p, x]) => inline(`${partTex(+p, x)}${x.group ? "" : ` at ${p}`}`, PATH))
        .join("; ");
export const bpCell = (r) => (r.bp === "1" ? "0" : tex(short(r) ? Z(r.bp) : `\\mathbb{Z}/b_{${bk(r.n)}}`, false, PATH));
export function orderCell(r) {
  const [low, high] = r.order.map(BigInt);
  const bp = BigInt(r.bp);
  const write = (m) => (short(r) ? digits(m) : `b<sub>${bk(r.n)}</sub>${m === bp ? "" : ` · ${digits(m / bp)}`}`);
  return low === high ? write(low) : `${write(low)} to ${write(high)}`;
}
/** The line on a stem's page. */
export const spheresLine = (k) => {
  const r = SPHERES.get(k);
  if (!r || k < 5) return "";
  const what = r.group
    ? r.order[1] === "1"
      ? `S<sup>${k}</sup> has only one smooth structure`
      : `the oriented smooth structures on S<sup>${k}</sup> form a group with ${orderCell(r)} elements`
    : r.order[0] === r.order[1]
      ? `the oriented smooth structures on S<sup>${k}</sup> are ${orderCell(r)} in number`
      : `the number of oriented smooth structures on S<sup>${k}</sup> is bounded`;
  return `<p><strong>Exotic spheres.</strong> From this stem: ${what}${r.concluded_here ? "*" : ""} (<a href="${PATH}#n-${k}">Θ<sub>${k}</sub></a>).</p>\n`;
};
