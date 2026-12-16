// The concept map: the atlases and the maps between them, as one SVG (UX review 2026-12-07).
import { esc } from "../lib/md.mjs";
import { LIGHT, signBars } from "../lib/signs.mjs";
import { SITE } from "./config.mjs";
import { ATLAS_ORDER, atlases, V } from "./bundle.mjs";
import { plainLabel } from "./text.mjs";
import { writeLater } from "./output.mjs";
import { atlasPath } from "./links.mjs";
import { ATLAS_BUTTON, valuesIn } from "./console.mjs";

// Unstable atlases in the upper row, stable ones in the lower, stabilization between them; the motivic column
// realizes to C₂ and to classical, the classical column completes to étale. Built from the data: a map between
// two atlases becomes an arrow with its label; an atlas without a place here goes to the end of the lower row.
// Inline on /maps/ and the home page (styled by style.css), and standalone at /assets/atlas-map.svg (own colours).
const CM = { w: 170, h: 70, row: [190, 420], col: [95, 415, 735, 1055] };
const CM_PLACE = {
  motivic_unstable: [0, 0],
  c2_unstable: [1, 0],
  classical_unstable: [2, 0],
  etale: [3, 0],
  motivic_stable: [0, 1],
  c2_stable: [1, 1],
  classical_stable: [2, 1],
  eta_periodic: [0, 2],
};
function conceptMap(standalone = false) {
  const pos = {};
  let extra = 0;
  for (const aid of ATLAS_ORDER) {
    const [c, r] = CM_PLACE[aid] ?? [1 + extra++, 2];
    pos[aid] = { x: CM.col[c] ?? CM.col[0] + 320 * c, y: r < 2 ? CM.row[r] : 590, r };
  }
  const C = standalone
    ? {
        node: ' fill="#d8f5f5" stroke="#007d7e" stroke-width="1.5"',
        fam: ' fill="#16191d" font-weight="700" font-size="16"',
        kind: ' fill="#16191d" font-size="14"',
        count: ' fill="#5b6470" font-size="11.5"',
        edge: ' fill="none" stroke="#5b6470" stroke-width="1.6"',
        lab: ' fill="#005b5c" font-size="13"',
        head: ' fill="#5b6470"',
      }
    : {
        node: ' class="cm-node"',
        fam: ' class="cm-fam"',
        kind: ' class="cm-kind"',
        count: ' class="cm-count"',
        edge: ' class="cm-edge"',
        lab: ' class="cm-lab"',
        head: ' class="cm-head"',
      };
  const arrow = `marker-end="url(#cm-arrow${standalone ? "-s" : ""})"`;
  // One arrow per pair of atlases; two maps between the same pair share it, one label above and one below.
  const pairs = new Map();
  for (const m of V.maps)
    if (pos[m.from] && pos[m.to]) {
      const k = `${m.from}>${m.to}`;
      if (!pairs.has(k)) pairs.set(k, { from: m.from, to: m.to, maps: [] });
      pairs.get(k).maps.push(m);
    }
  const between = (a, b) =>
    Object.values(pos).some(
      (p) => p !== a && p !== b && p.y === a.y && p.x > Math.min(a.x, b.x) && p.x < Math.max(a.x, b.x),
    );
  // Arcs leaving or entering a node are spread along its edge, the longer arc nearer the node's centre, so they do not cross.
  const arcs = [...pairs.values()]
    .filter((e) => {
      const a = pos[e.from],
        b = pos[e.to];
      return a.y === b.y && between(a, b);
    })
    .sort((e, f) => Math.abs(pos[f.to].x - pos[f.from].x) - Math.abs(pos[e.to].x - pos[e.from].x));
  const slot = {};
  const nextSlot = (aid) => (slot[aid] = (slot[aid] ?? -1) + 1);
  const arcSlot = new Map(arcs.map((e) => [e, [nextSlot(e.from), nextSlot(e.to)]]));
  const lab = (m, x, y, anchor = "middle") =>
    `<a href="/maps/#map-${esc(m.id)}"><text x="${x}" y="${y}" text-anchor="${anchor}"${C.lab}>` +
    `${esc(plainLabel(m.label))}</text></a>`;
  const edges = [...pairs.values()]
    .map((e) => {
      const a = pos[e.from],
        b = pos[e.to],
        [m1, m2] = e.maps;
      const tail = e.maps
        .slice(2)
        .map((m) => esc(plainLabel(m.label)))
        .join(", ");
      if (a.y === b.y && !arcs.includes(e)) {
        // neighbours in a row
        const dir = Math.sign(b.x - a.x),
          x1 = a.x + (dir * CM.w) / 2,
          x2 = b.x - dir * (CM.w / 2 + 3),
          mx = (x1 + x2) / 2;
        return (
          `<path d="M${x1},${a.y} L${x2},${b.y}"${C.edge} ${arrow}/>${lab(m1, mx, a.y - 9)}` +
          `${m2 ? lab(m2, mx, a.y + 20) : ""}`
        );
      }
      if (a.x === b.x) {
        // stabilization, inverting η: down a column
        const y1 = a.y + CM.h / 2,
          y2 = b.y - CM.h / 2 - 3;
        return (
          `<path d="M${a.x},${y1} L${b.x},${y2}"${C.edge} ${arrow}/>` +
          e.maps.map((m, i) => lab(m, a.x + 10, (y1 + y2) / 2 + 5 + 17 * i, "start")).join("")
        );
      }
      if (arcs.includes(e)) {
        // over (upper row) or under (lower row) the atlases in between
        const up = a.r === 0,
          s = up ? -1 : 1,
          dir = Math.sign(b.x - a.x),
          span = Math.abs(b.x - a.x);
        const [sa, sb] = arcSlot.get(e),
          x1 = a.x + dir * (18 + 30 * sa),
          x2 = b.x - dir * (18 + 30 * sb);
        const y = a.y + (s * CM.h) / 2,
          h = 0.12 * span + (up ? 0 : 6),
          cy = y + s * 2 * h,
          px = (x1 + x2) / 2,
          py = y + s * h;
        // A label goes outside its arc, unless a longer arc runs outside it: then under it.
        const spanOf = (f) => Math.abs(pos[f.to].x - pos[f.from].x);
        const inside = arcs.some((f) => f !== e && pos[f.from].y === a.y && spanOf(f) > span);
        const labs = [m1, m2].filter(Boolean).map((m) => esc(plainLabel(m.label)));
        const text =
          labs.length === 2 && labs[0].endsWith(" realization") && labs[1].endsWith(" realization")
            ? `${labs[0].replace(/ realization$/, "")} and ${labs[1].replace(/ realization$/, "").toLowerCase()} ` +
              "realization"
            : labs.join(" and ");
        return (
          `<path d="M${x1},${y} Q${px},${cy} ${x2},${y + (up ? -3 : 3)}"${C.edge} ${arrow}/>` +
          `<a href="/maps/#map-${esc(m1.id)}"><text x="${px}" y="${py + (up !== inside ? -7 : 17)}" ` +
          `text-anchor="middle"${C.lab}>${text}${tail ? `, ${tail}` : ""}</text></a>`
        );
      }
      const x1 = a.x,
        y1 = a.y + (Math.sign(b.y - a.y) * CM.h) / 2,
        x2 = b.x,
        y2 = b.y - Math.sign(b.y - a.y) * (CM.h / 2 + 3);
      return (
        `<path d="M${x1},${y1} L${x2},${y2}"${C.edge} ${arrow}/>` +
        `${lab(m1, (x1 + x2) / 2 + 8, (y1 + y2) / 2, "start")}`
      );
    })
    .join("");
  const nodes = ATLAS_ORDER.map((aid) => {
    const p = pos[aid],
      [fam, kind] = ATLAS_BUTTON[aid] || [plainLabel(atlases[aid].label), ""],
      n = valuesIn(atlases[aid]);
    return (
      `<a href="${atlasPath(aid)}"><rect x="${p.x - CM.w / 2}" y="${p.y - CM.h / 2}" width="${CM.w}" height="` +
      `${CM.h}" rx="8"${C.node}/>` +
      `<g transform="translate(${p.x - CM.w / 2 + 10} ${p.y - CM.h / 2 + 10})">` +
      signBars(aid, standalone ? (t) => LIGHT[t] : undefined) +
      "</g>" +
      `<text x="${p.x}" y="${p.y - 9}" text-anchor="middle"${C.fam}>${esc(fam)}</text><text x="${p.x}" y="` +
      `${p.y + 10}" text-anchor="middle"${C.kind}>${esc(kind)}</text>` +
      `<text x="${p.x}" y="${p.y + 27}" text-anchor="middle"${C.count}>${n.toLocaleString("en")} cells with a ` +
      "value</text></a>"
    );
  }).join("");
  const H = Math.max(...Object.values(pos).map((p) => p.y)) + CM.h / 2 + 12,
    W = Math.max(...Object.values(pos).map((p) => p.x)) + CM.w / 2 + 15;
  const title = `The ${ATLAS_ORDER.length} atlases of ${SITE} and the maps between them`;
  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" class="concept-map-svg" ` +
    `aria-labelledby="cm-title${standalone ? "" : "-i"}"` +
    ((standalone
      ? ` width="${W}" height="${H}" font-family="system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif"`
      : "") +
      ">") +
    `<title id="cm-title${standalone ? "" : "-i"}">${esc(title)}</title>` +
    `<defs><marker id="cm-arrow${standalone ? "-s" : ""}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" ` +
    `markerHeight="7" orient="auto-start-reverse">` +
    `<path d="M0,0 L10,5 L0,10 z"${C.head}/></marker></defs>` +
    `${standalone ? `<rect width="${W}" height="${H}" fill="#ffffff"/>` : ""}${edges}${nodes}</svg>`
  );
}
export const CONCEPT_MAP =
  `<figure class="concept-map"><div class="concept-map-wrap">${conceptMap()}</div>` +
  `<figcaption class="legend">The atlases (boxes; the number counts cells with a value) and the maps between them ` +
  "(arrows). " +
  `Click a box for its atlas, a label for what is known about the map. <a href="/assets/atlas-map.svg" ` +
  "download>The map as an SVG file</a>.</figcaption></figure>";
writeLater.push(["assets/atlas-map.svg", `<?xml version="1.0" encoding="UTF-8"?>\n${conceptMap(true)}\n`]);
