// The concept map: the atlases and the maps between them, as one SVG (UX review 2026-12-07).
import { esc } from "../lib/md.mjs";
import { LIGHT, signBars } from "../lib/signs.mjs";
import { SITE } from "./config.mjs";
import { ATLAS_ORDER, atlases, V } from "./bundle.mjs";
import { plainLabel } from "./text.mjs";
import { writeLater } from "./output.mjs";
import { atlasPath, mapUrl } from "./links.mjs";
import { ATLAS_BUTTON, valuesIn } from "./console.mjs";

// Unstable atlases in the upper row, stable ones in the lower, stabilization between them; the motivic column
// realizes to C₂ and to classical, the classical column completes to étale; the Lie groups stand above, and above them the
// split groups over a field, each over its compact form. Built from the data: a map between
// two atlases becomes an arrow with its label; an atlas without a place here goes to the end of the lower row.
// Inline on /maps/ and the home page (styled by style.css), and standalone at /assets/atlas-map.svg (own colours).
const BOX = { w: 170, h: 70 };
const MARGIN = -40; // the left edge of the picture: room for the arrows past the first column
const COLUMNS = [95, 415, 735, 1055];
const ROWS = [660, 890, 1060, 355, 50];
const PLACE = {
  motivic_unstable: [0, 0],
  c2_unstable: [1, 0],
  classical_unstable: [2, 0],
  etale: [3, 0],
  motivic_stable: [0, 1],
  c2_stable: [1, 1],
  classical_stable: [2, 1],
  eta_periodic: [0, 2],
  classical_su: [0, 3],
  classical_so: [2, 3],
  classical_sp: [3, 3],
  exceptional: [1, 3],
  motivic_sl: [0, 4],
  motivic_exceptional: [1, 4],
  motivic_sp: [3, 4],
};

/** {atlas: {x, y, row}}, the centre of each box. */
function positions() {
  let extra = 0;
  return Object.fromEntries(
    ATLAS_ORDER.map((id) => {
      const [column, row] = PLACE[id] ?? [1 + extra++, 2];
      return [id, { x: COLUMNS[column] ?? COLUMNS[0] + 320 * column, y: ROWS[row], row }];
    }),
  );
}
const POS = positions();

/** One arrow per pair of atlases: two maps between the same pair share it. [{a, b, maps}], a and b the boxes' centres. */
function arrows() {
  const pairs = new Map();
  for (const m of V.maps) {
    const [a, b] = [POS[m.from], POS[m.to]];
    if (!a || !b || a === b) continue; // the inclusions into a stable group stay within their atlas
    const key = `${m.from}>${m.to}`;
    if (!pairs.has(key)) pairs.set(key, { a, b, maps: [] });
    pairs.get(key).maps.push(m);
  }
  return [...pairs.values()];
}
const ARROWS = arrows();
const span = ({ a, b }) => Math.abs(b.x - a.x);
const between = ({ a, b }) =>
  Object.values(POS).some((p) => p.y === a.y && p.x > Math.min(a.x, b.x) && p.x < Math.max(a.x, b.x));

// Arrows within a row that pass over other boxes are arcs. They are spread along the edge of the boxes they leave and
// enter, the longer arc nearer the box's centre, so that they do not cross: arrow -> its [slot at a, slot at b].
const ARCS = new Map();
const slots = new Map();
const nextSlot = (box) => {
  slots.set(box, (slots.get(box) ?? -1) + 1);
  return slots.get(box);
};
for (const e of ARROWS.filter((e) => e.a.y === e.b.y && between(e)).sort((e, f) => span(f) - span(e)))
  ARCS.set(e, [nextSlot(e.a), nextSlot(e.b)]);

/** The attributes of each part: classes inline, colours of its own in the file. */
const INLINE = {
  node: 'class="cm-node"',
  family: 'class="cm-fam"',
  kind: 'class="cm-kind"',
  count: 'class="cm-count"',
  edge: 'class="cm-edge"',
  label: 'class="cm-lab"',
  head: 'class="cm-head"',
};
const STANDALONE = {
  node: 'fill="#d8f5f5" stroke="#007d7e" stroke-width="1.5"',
  family: 'fill="#16191d" font-weight="700" font-size="16"',
  kind: 'fill="#16191d" font-size="14"',
  count: 'fill="#5b6470" font-size="11.5"',
  edge: 'fill="none" stroke="#5b6470" stroke-width="1.6"',
  label: 'fill="#005b5c" font-size="13" stroke="#ffffff" stroke-width="5" stroke-linejoin="round" paint-order="stroke"',
  head: 'fill="#5b6470"',
};

const mapLabel = (m) => esc(plainLabel(m.label));

/** "Betti and étale realization" for two realizations, else the labels joined by "and"; further maps after a comma. */
function arcText([m1, m2, ...rest]) {
  const labels = [m1, m2].filter(Boolean).map(mapLabel);
  const stems = labels.map((l) => /^(.*) realization$/.exec(l)?.[1]);
  const text = stems[0] && stems[1] ? `${stems[0]} and ${stems[1].toLowerCase()} realization` : labels.join(" and ");
  return [text, ...(rest.length ? [rest.map(mapLabel).join(", ")] : [])].join(", ");
}

/** The path of an arrow and its labels [map, x, y, anchor, text]. */
function arrowShape(e) {
  const { a, b, maps } = e;
  const [m1, m2] = maps;
  if (ARCS.has(e)) return arcShape(e);
  if (a.x === b.x && Object.values(POS).some((p) => p.x === a.x && p.y > a.y && p.y < b.y)) return bypass(e);
  if (a.y === b.y) {
    // neighbours in a row: one label above and one below
    const dir = Math.sign(b.x - a.x);
    const x1 = a.x + (dir * BOX.w) / 2;
    const x2 = b.x - dir * (BOX.w / 2 + 3);
    // a map the other way shares the line: its label goes below
    const back = dir < 0 && ARROWS.some((f) => f.a === b && f.b === a);
    const labels = [[m1, (x1 + x2) / 2, a.y + (back ? 20 : -9), "middle"]];
    if (m2) labels.push([m2, (x1 + x2) / 2, a.y + 20, "middle"]);
    return { path: `M${x1},${a.y} L${x2},${b.y}`, labels };
  }
  const dir = Math.sign(b.y - a.y);
  const y1 = a.y + (dir * BOX.h) / 2;
  const y2 = b.y - dir * (BOX.h / 2 + 3);
  // halfway down; from the groups above nearer to them, clear of the arcs of the upper row
  const at = { 3: 0.3, 4: 0.2 }[a.row] ?? 0.5;
  const [xm, ym] = [a.x + at * (b.x - a.x), y1 + at * (y2 - y1)];
  const labels =
    a.x === b.x
      ? maps.map((m, i) => [m, a.x + 10, ym + 5 + 17 * i, "start"]) // stabilization, inverting η: down a column
      : a.row === 4
        ? [[m1, xm - 8, ym, "end"]] // to the left, away from the arrow straight down
        : [[m1, xm + (b.x < a.x ? 16 : 8), ym, "start"]];
  return { path: `M${a.x},${y1} L${b.x},${y2}`, labels };
}

/** Down a column past the atlases in between; its label in the lower part. From the first column in the left margin, else
 * close to the next column, where no label is. */
function bypass({ a, b, maps }) {
  if (a.x === COLUMNS[0]) {
    const [left, side] = [a.x - BOX.w / 2, MARGIN + 14];
    const path =
      `M${left},${a.y} C${left - 15},${a.y} ${side},${a.y + 5} ${side},${a.y + 40} ` +
      `L${side},${b.y - 40} C${side},${b.y - 5} ${left - 20},${b.y} ${left - 3},${b.y}`;
    return { path, labels: maps.map((m, i) => [m, side + 9, b.y - 100 + 17 * i, "start"]) };
  }
  const top = a.y + BOX.h / 2;
  const side = a.x + 212;
  const path =
    `M${a.x + 70},${top} C${a.x + 85},${top + 45} ${side},${top + 15} ${side},${top + 90} ` +
    `L${side},${b.y - 70} C${side},${b.y - 15} ${side - 30},${b.y} ${a.x + BOX.w / 2 + 3},${b.y}`;
  return { path, labels: maps.map((m, i) => [m, side + 9, b.y - 100 + 17 * i, "start"]) };
}

/** Over (upper row, groups) or under (lower row) the atlases in between. */
function arcShape(e) {
  const { a, b, maps } = e;
  const up = a.row === 0 || a.row === 3;
  const side = up ? -1 : 1;
  const dir = Math.sign(b.x - a.x);
  const [slotA, slotB] = ARCS.get(e);
  const x1 = a.x + dir * (18 + 30 * slotA);
  const x2 = b.x - dir * (18 + 30 * slotB);
  const xm = (x1 + x2) / 2;
  const y = a.y + (side * BOX.h) / 2;
  const height = 0.12 * span(e) + (up ? 0 : 6);
  // The label goes outside its arc, unless a longer arc runs outside it: then under it.
  const inside = [...ARCS.keys()].some((f) => f.a.y === a.y && span(f) > span(e));
  const yLabel = y + side * height + (up !== inside ? -7 : 17);
  return {
    path: `M${x1},${y} Q${xm},${y + side * 2 * height} ${x2},${y + (up ? -3 : 3)}`,
    labels: [[maps[0], xm, yLabel, "middle", arcText(maps)]],
  };
}

function conceptMap(standalone = false) {
  const look = standalone ? STANDALONE : INLINE;
  const marker = `cm-arrow${standalone ? "-s" : ""}`;
  const title = `cm-title${standalone ? "" : "-i"}`;
  const edge = (e) => {
    const { path, labels } = arrowShape(e);
    const link = ([m, x, y, anchor, text = mapLabel(m)]) =>
      `<a href="${esc(mapUrl(m.id))}"><text x="${x}" y="${y}" text-anchor="${anchor}" ${look.label}>${text}</text></a>`;
    return { line: `<path d="${path}" ${look.edge} marker-end="url(#${marker})"/>`, text: labels.map(link).join("") };
  };
  const node = (id) => {
    const { x, y } = POS[id];
    const [left, top] = [x - BOX.w / 2, y - BOX.h / 2];
    const [family, kind] = ATLAS_BUTTON[id] || [plainLabel(atlases[id].label), ""];
    const line = (dy, style, text) => `<text x="${x}" y="${y + dy}" text-anchor="middle" ${style}>${text}</text>`;
    return (
      `<a href="${atlasPath(id)}"><rect x="${left}" y="${top}" width="${BOX.w}" height="${BOX.h}" rx="8" ${look.node}/>` +
      `<g transform="translate(${left + 10} ${top + 10})">` +
      `${signBars(id, standalone ? (t) => LIGHT[t] : undefined)}</g>` +
      line(-9, look.family, esc(family)) +
      line(10, look.kind, esc(kind)) +
      line(27, look.count, `${valuesIn(atlases[id]).whole.toLocaleString("en")} cells with a value`) +
      "</a>"
    );
  };
  const boxes = Object.values(POS);
  const edges = ARROWS.map(edge);
  // on the right the label of an arrow down the last column needs more room than its box
  const width = Math.max(...boxes.map((p) => p.x)) + BOX.w / 2 + 55 - MARGIN;
  const height = Math.max(...boxes.map((p) => p.y)) + BOX.h / 2 + 12;
  const size = `width="${width}" height="${height}"`;
  const own = standalone ? ` ${size} font-family="system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif"` : "";
  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="${MARGIN} 0 ${width} ${height}" class="concept-map-svg" ` +
    `aria-labelledby="${title}"${own}>` +
    `<title id="${title}">The ${ATLAS_ORDER.length} atlases of ${esc(SITE)} and the maps between them</title>` +
    `<defs><marker id="${marker}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" ` +
    `orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" ${look.head}/></marker></defs>` +
    (standalone ? `<rect x="${MARGIN}" ${size} fill="#ffffff"/>` : "") +
    // the labels after all the lines: a line that meets a label breaks off behind it
    edges.map((e) => e.line).join("") +
    edges.map((e) => e.text).join("") +
    ATLAS_ORDER.map(node).join("") +
    "</svg>"
  );
}

export const CONCEPT_MAP =
  `<figure class="concept-map"><div class="concept-map-wrap">${conceptMap()}</div>` +
  '<figcaption class="legend">The atlases (boxes; the number counts cells with a value) and the maps between them ' +
  "(arrows). Click a box for its atlas, a label for what is known about the map. " +
  '<a href="/assets/atlas-map.svg" download>The map as an SVG file</a>.</figcaption></figure>';
writeLater.push(["assets/atlas-map.svg", `<?xml version="1.0" encoding="UTF-8"?>\n${conceptMap(true)}\n`]);
