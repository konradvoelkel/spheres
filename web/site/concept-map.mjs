// The two pictures of the atlases and the maps between them, as SVG: the overview and the floors (SPEC §9.22).
import { esc } from "../lib/md.mjs";
import { familyOf, LIGHT, signBars } from "../lib/signs.mjs";
import { SITE } from "./config.mjs";
import { ATLAS_ORDER, atlases, V } from "./bundle.mjs";
import { plainLabel } from "./text.mjs";
import { writeLater } from "./output.mjs";
import { atlasPath, mapUrl } from "./links.mjs";
import { ATLAS_BUTTON, valuesIn } from "./console.mjs";

// Inline (styled by style.css, in the colours of the theme) or as a file of its own (its own, light colours).
const INLINE = {
  ink: "var(--ink)",
  muted: "var(--muted)",
  label: "var(--brand)",
  bg: "var(--bg)",
  line: "var(--line)",
  theory: (t) => `var(--t-${t})`,
};
const STANDALONE = {
  ink: "#16191d",
  muted: "#5b6470",
  label: "#005b5c",
  bg: "#ffffff",
  line: "#d6dbe0",
  theory: (t) => LIGHT[t],
};

const mapLabel = (id) => esc(plainLabel(V.maps.find((m) => m.id === id).label));
const names = (id) => (ATLAS_BUTTON[id] || [plainLabel(atlases[id].label), ""]).map(esc);
const count = (id) => valuesIn(atlases[id]).whole.toLocaleString("en");

/** What a finger can hit of a label: 34 units high, 24 px at the width the picture has on a phone (19-notes-and-maps.css). */
const touchArea = (x, y, body, anchor) => {
  const w = Math.max(34, 7.2 * [...body.replace(/&[^;]+;/g, "x")].length);
  const left = { start: x, middle: x - w / 2, end: x - w }[anchor];
  return `<rect x="${left}" y="${y - 21.5}" width="${w}" height="34" fill="none" pointer-events="all"/>`;
};

/** The parts both pictures are made of, in the colours of `look`. */
function pen(look, marker) {
  const text = (x, y, size, body, { anchor = "middle", weight = 400, fill = look.ink } = {}) =>
    `<text x="${x}" y="${y}" text-anchor="${anchor}" font-size="${size}" font-weight="${weight}" fill="${fill}">${body}</text>`;
  const frame = (x, y, w, h, theory, more = "") =>
    `<rect x="${x - w / 2}" y="${y - h / 2}" width="${w}" height="${h}" rx="9" fill="${look.bg}" ` +
    `stroke="${look.theory(theory)}" stroke-width="1.8" ${more}/>`;
  return {
    text,
    frame,
    line: (d, more = "", head = true) =>
      `<path d="${d}" fill="none" stroke="${look.muted}" stroke-width="1.7" ` +
      `${head ? `marker-end="url(#${marker})" ` : ""}${more}/>`,
    /** A label on the ground's colour: a line behind it breaks off. */
    label: (href, x, y, body, anchor = "middle") =>
      `<a href="${esc(href)}" class="cm-lab">${touchArea(x, y, body, anchor)}<text x="${x}" y="${y}" text-anchor="${anchor}" font-size="13.5" ` +
      `fill="${look.label}" stroke="${look.bg}" stroke-width="5" stroke-linejoin="round" paint-order="stroke">${body}</text></a>`,
  };
}

function svg({ id, title, width, height, standalone, draw }) {
  const look = standalone ? STANDALONE : INLINE;
  const marker = `${id}-arrow${standalone ? "-s" : ""}`;
  const size = `width="${width}" height="${height}"`;
  const own = standalone ? ` ${size} font-family="system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif"` : "";
  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${width} ${height}" class="concept-map-svg" ` +
    `aria-labelledby="${marker}-title"${own}><title id="${marker}-title">${title}</title>` +
    `<defs><marker id="${marker}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">` +
    `<path d="M0,0 L10,5 L0,10 z" fill="${look.muted}"/></marker></defs>` +
    (standalone ? `<rect ${size} fill="${look.bg}"/>` : "") +
    draw(look, pen(look, marker)) +
    "</svg>"
  );
}

// The overview: the theories across, as on the board of the console; down the groups, the spheres, the stable spheres. The
// atlases of groups are three boxes, so a map all of them share is one arrow.
const [MOT, C2, CL, ET] = [150, 505, 860, 1170];
const [GROUPS, UNSTABLE, STABLE, ETA] = [120, 320, 490, 630];
const BOX = { w: 170, h: 70 };
const NODES = {
  motivic_unstable: [MOT, UNSTABLE],
  c2_unstable: [C2, UNSTABLE],
  classical_unstable: [CL, UNSTABLE],
  etale: [ET, UNSTABLE],
  motivic_stable: [MOT, STABLE],
  c2_stable: [C2, STABLE],
  classical_stable: [CL, STABLE],
  eta_periodic: [MOT, ETA],
  classical_spectra: [CL, ETA],
  motivic_spectra: [C2, 668],
};
// In every box a group and its other forms have the same place; Spin is a covering of SO.
const GROUP_BOXES = [
  ["Split groups", "motivic", MOT, ["motivic_sl", "motivic_spin", "motivic_sp", "motivic_exceptional"]],
  ["Groups with involution", "c2", C2, ["c2_su", "c2_spin", "c2_sp", "c2_exceptional"]],
  ["Compact groups", "classical", CL, ["classical_su", "classical_so", "classical_sp", "classical_exceptional"]],
];
const across = (y, a, b) => `M${a + BOX.w / 2},${y} L${b - BOX.w / 2 - 3},${y}`;
const down = (x, a, b) => `M${x},${a + BOX.h / 2} L${x},${b - BOX.h / 2 - 3}`;
const mid = (a, b) => (a + b) / 2;
const arc = (y, side) => `M${MOT + 55},${y + side * 35} Q${C2},${y + side * 125} ${CL - 55},${y + side * 38}`;
const both = "Complex and real realization";
// [path, [[map ids, x, y, anchor, text]]]: a label of one map links its page, one of several the section that lists them
const ARROWS = [
  [
    `M${MOT + 60},${GROUPS - 54} Q${C2},${GROUPS - 134} ${CL - 60},${GROUPS - 57}`,
    [[["complex_msl", "complex_mspin", "complex_msp", "complex_mexc"], C2, GROUPS - 101, "middle"]],
  ],
  [
    `M${MOT + 115},${GROUPS} L${C2 - 118},${GROUPS}`,
    [[["c2_msl", "c2_mspin", "c2_msp", "c2_mexc"], mid(MOT, C2), GROUPS - 9, "middle"]],
  ],
  [
    `M${C2 + 115},${GROUPS} L${CL - 118},${GROUPS}`,
    [
      [["fixed_points_c2su", "fixed_points_c2sp"], mid(C2, CL), GROUPS - 11, "middle"],
      [
        ["underlying_c2su", "underlying_c2spin", "underlying_c2sp", "underlying_c2exc"],
        mid(C2, CL),
        GROUPS + 23,
        "middle",
      ],
    ],
  ],
  [`M${C2},${GROUPS + 54} L${C2},${UNSTABLE - 38}`, [[["eval_c2su", "eval_c2sp"], C2 + 10, 198, "start"]]],
  [
    `M${MOT},${GROUPS + 54} L${MOT},${UNSTABLE - 38}`,
    [
      [["eval_msl", "eval_mspin", "eval_msp"], MOT + 10, 208, "start"],
      [["eval_mexc"], MOT + 10, 242, "start"],
    ],
  ],
  [
    `M${CL},${GROUPS + 54} L${CL},${UNSTABLE - 38}`,
    [
      [["eval_su", "eval_so", "eval_sp", "eval_g2"], CL + 10, 208, "start"],
      [["j_homomorphism"], CL + 10, 242, "start"],
    ],
  ],
  [
    `M${CL + 115},${GROUPS + 30} C${CL + 215},${GROUPS + 60} ${CL + 225},${STABLE} ${CL + 88},${STABLE}`,
    [[["j_stable"], CL + 194, 435, "start"]],
  ],
  [across(UNSTABLE, MOT, C2), [[["c2_unstable_realization"], mid(MOT, C2), UNSTABLE - 9, "middle"]]],
  [
    across(UNSTABLE, C2, CL),
    [
      [["fixed_points_c2_unstable"], mid(C2, CL), UNSTABLE - 11, "middle"],
      [["underlying_c2_unstable"], mid(C2, CL), UNSTABLE + 23, "middle"],
    ],
  ],
  [across(UNSTABLE, CL, ET), [[["completion"], CL + 134, UNSTABLE - 9, "middle"]]],
  [across(STABLE, MOT, C2), [[["c2_stable_realization"], mid(MOT, C2), STABLE - 9, "middle"]]],
  [
    across(STABLE, C2, CL),
    [
      [["fixed_points_c2_stable"], mid(C2, CL), STABLE - 11, "middle", "Geom. fixed pts"],
      [["underlying_c2_stable"], mid(C2, CL), STABLE + 23, "middle"],
    ],
  ],
  [down(MOT, UNSTABLE, STABLE), [[["stab_motivic"], MOT + 10, 409, "start"]]],
  [down(C2, UNSTABLE, STABLE), [[["stab_c2"], C2 + 10, 409, "start"]]],
  [down(CL, UNSTABLE, STABLE), [[["stab_classical"], CL + 10, 409, "start", "Suspension"]]],
  [down(MOT, STABLE, ETA), [[["eta_periodization"], MOT + 10, 565, "start"]]],
  [
    down(CL, STABLE, ETA),
    [
      [
        ["unit_ko", "unit_ku", "unit_tmf", "unit_k1_2", "unit_k1_3", "unit_k1_5", "unit_k1_7"],
        CL + 10,
        565,
        "start",
        "Unit maps",
      ],
    ],
  ],
  [`M${MOT + 88},${STABLE + 25} L${C2 - 92},${668 - 22}`, [[["unit_kq"], 350, 640, "end"]]],
  [`M${C2 + 88},668 L${CL - 92},${ETA + 14}`, [[["complex_spectra"], mid(C2, CL), 679, "middle"]]],
  [arc(UNSTABLE, -1), [[["complex_unstable", "real_unstable"], C2, UNSTABLE - 87, "middle", both]]],
  [arc(STABLE, 1), [[["complex_stable", "real_stable"], C2, STABLE + 99, "middle", both]]],
];
const listOf = (id) =>
  /realization|^(complex|real|etale|c2)_/.test(id)
    ? "/maps/#maps-realization"
    : /^(fixed_points|underlying)_/.test(id)
      ? "/maps/#maps-fixed-points"
      : id.startsWith("unit_")
        ? "/maps/#maps-spectra"
        : "/maps/#maps-groups";
const labelHref = (ids) => (ids.length === 1 ? mapUrl(ids[0]) : listOf(ids[0]));

const overview = (standalone) =>
  svg({
    id: "overview",
    title: `The ${ATLAS_ORDER.length} atlases of ${esc(SITE)} and the maps between them`,
    width: 1270,
    height: 720,
    standalone,
    draw: (look, p) => {
      const node = ([id, [x, y]]) => {
        const [family, kind] = names(id);
        return (
          `<a href="${atlasPath(id)}" class="cm-node">${p.frame(x, y, BOX.w, BOX.h, familyOf(id))}` +
          `<g transform="translate(${x - BOX.w / 2 + 10} ${y - BOX.h / 2 + 10})">` +
          `${signBars(id, standalone ? (t) => LIGHT[t] : undefined)}</g>` +
          p.text(x, y - 10, 16, family, { weight: 700 }) +
          p.text(x, y + 9, 14, kind) +
          `${p.text(x, y + 26, 12, `${count(id)} values`, { fill: look.muted })}</a>`
        );
      };
      const groups = ([title, theory, x, ids]) => {
        const chip = (id, i) => {
          if (!id) return "";
          const [cx, cy] = [x + (i % 2 ? 53 : -53), GROUPS - 7 + 38 * Math.floor(i / 2)];
          return (
            `<a href="${atlasPath(id)}" class="cm-node"><rect x="${cx - 50}" y="${cy - 17}" width="100" height="34" rx="7" ` +
            `fill="${look.bg}" stroke="${look.line}"/>${p.text(cx, cy - 1, 13.5, names(id)[0], { weight: 700 })}` +
            `${p.text(cx, cy + 12, 11, `${count(id)} values`, { fill: look.muted })}</a>`
          );
        };
        const [w, h] = [230, 108];
        return (
          `<rect x="${x - w / 2}" y="${GROUPS - h / 2}" width="${w}" height="${h}" rx="12" fill="${look.bg}"/>` +
          `<rect x="${x - w / 2}" y="${GROUPS - h / 2}" width="${w}" height="${h}" rx="12" fill="${look.theory(theory)}" ` +
          `fill-opacity="0.09" stroke="${look.theory(theory)}" stroke-width="1.8"/>` +
          `${p.text(x, GROUPS - 32, 14.5, title, { weight: 700 })}${ids.map(chip).join("")}`
        );
      };
      return (
        ARROWS.map(([d]) => p.line(d)).join("") +
        ARROWS.flatMap(([, labels]) => labels)
          .map(([ids, x, y, anchor, text]) => p.label(labelHref(ids), x, y, text || mapLabel(ids[0]), anchor))
          .join("") +
        Object.entries(NODES).map(node).join("") +
        GROUP_BOXES.map(groups).join("")
      );
    },
  });

// The floors: a plane for each theory, the same kind of space in the same place on each, so that every map between theories
// goes straight down. u to the right, v towards the reader.
const FLOORS = [
  ["motivic", "Motivic"],
  ["c2", "C₂-equivariant"],
  ["classical", "Classical"],
  ["etale", "ℓ-adic"],
];
const at = (u, v, floor) => [240 + 200 * u + 105 * v, 62 + 200 * floor + 50 * v];
const [SL, EXC, SP, SO, SPHERES, STABLE_SPHERES, PERIODIC, SPECTRA] = [
  [0, 0],
  [0, 1],
  [0, 2],
  [1.6, 0],
  [1.75, 1],
  [2.75, 1],
  [3.65, 1],
  [3.25, 2],
];
const PLACES = [SL, SO, EXC, SP, SPHERES, STABLE_SPHERES];
const ON_FLOOR = [
  { motivic_sl: SL, motivic_spin: SO, motivic_exceptional: EXC, motivic_sp: SP, motivic_unstable: SPHERES, motivic_stable: STABLE_SPHERES, eta_periodic: PERIODIC, motivic_spectra: SPECTRA }, // prettier-ignore
  { c2_su: SL, c2_spin: SO, c2_exceptional: EXC, c2_sp: SP, c2_unstable: SPHERES, c2_stable: STABLE_SPHERES }, // prettier-ignore
  { classical_su: SL, classical_exceptional: EXC, classical_sp: SP, classical_so: SO, classical_unstable: SPHERES, classical_stable: STABLE_SPHERES, classical_spectra: SPECTRA }, // prettier-ignore
  { etale: SPHERES },
];
const FLOOR_WORDS = {
  motivic_unstable: ["Spheres", "unstable"],
  motivic_stable: ["Spheres", "stable"],
  eta_periodic: ["Spheres", "η inverted"],
  c2_unstable: ["Spheres", "unstable"],
  c2_stable: ["Spheres", "stable"],
  classical_unstable: ["Spheres", "unstable"],
  classical_stable: ["Spheres", "stable"],
  etale: ["Spheres", "ℓ-adic"],
  classical_spectra: ["ko, ku, tmf", "K(1)-local 𝕊"],
  motivic_spectra: ["kq, kgl", "K-theory"],
};
const PLATE = { w: 104, h: 38 };
/** From the edge of one box on a floor to the edge of another. */
function level(a, b, floor) {
  const [[x, y], [x2, y2]] = [at(...a, floor), at(...b, floor)];
  const cut = Math.min((PLATE.w / 2 + 3) / Math.abs(x2 - x), y2 === y ? 1 : (PLATE.h / 2 + 3) / Math.abs(y2 - y));
  return `M${x},${y} L${x2 - (x2 - x) * cut},${y2 - (y2 - y) * cut}`;
}
/** Straight down, from the box on one floor to the one below it. */
const drop = (place, from, to) => {
  const [x, y] = at(...place, from);
  return `M${x},${y + PLATE.h / 2} L${x},${at(...place, to)[1] - PLATE.h / 2 - 3}`;
};
const LEVEL_LINES = [
  [
    0,
    [SL, SPHERES],
    [EXC, SPHERES],
    [SP, SPHERES],
    [SO, SPHERES],
    [SPHERES, STABLE_SPHERES],
    [STABLE_SPHERES, PERIODIC],
    [STABLE_SPHERES, SPECTRA],
  ],
  [1, [SL, SPHERES], [SP, SPHERES], [SPHERES, STABLE_SPHERES]],
  [
    2,
    [SL, SPHERES],
    [EXC, SPHERES],
    [SP, SPHERES],
    [SO, SPHERES],
    [SPHERES, STABLE_SPHERES],
    [STABLE_SPHERES, SPECTRA],
  ],
];
const DROPS = [
  ...PLACES.flatMap((x) => [
    [x, 0, 1],
    [x, 1, 2],
  ]),
  [SPHERES, 2, 3],
  [SPECTRA, 0, 2],
];

const floors = (standalone) =>
  svg({
    id: "floors",
    title: "The atlases on floors: a plane for each homotopy theory, the maps between the theories straight down",
    width: 1365,
    height: 800,
    standalone,
    draw: (look, p) => {
      const plane = ([theory, name], i) => {
        const corners = [
          [-0.65, -0.85],
          [4.2, -0.85],
          [4.2, 2.6],
          [-0.65, 2.6],
        ].map(([u, v]) => at(u, v, i));
        const points = corners.map((c) => c.join(",")).join(" ");
        const color = look.theory(theory);
        return (
          `<polygon points="${points}" fill="${look.bg}" fill-opacity="0.75"/>` +
          `<polygon points="${points}" fill="${color}" fill-opacity="0.09" stroke="${color}" stroke-width="1.3"/>` +
          p.text(corners[2][0] - 70, corners[2][1] - 12, 15, name, { anchor: "end", weight: 700, fill: color })
        );
      };
      const plate = (id, place, floor) => {
        const [x, y] = at(...place, floor);
        const [name, kind] = FLOOR_WORDS[id] ?? [names(id)[0], ["split", "with involution"][floor] ?? names(id)[1]];
        return (
          `<a href="${atlasPath(id)}" class="cm-node">${p.frame(x, y, PLATE.w, PLATE.h, familyOf(id))}` +
          `${p.text(x, y - 2, 14, name, { weight: 700 })}${p.text(x, y + 13, 11.5, kind, { fill: look.muted })}</a>`
        );
      };
      // Painted from the lowest floor up: a plane covers what is under it, and lets it shine through.
      return FLOORS.map((_, i) => i)
        .reverse()
        .map(
          (i) =>
            DROPS.filter(([, from]) => from === i)
              .map(([place, from, to]) => p.line(drop(place, from, to), 'stroke-dasharray="6 4"'))
              .join("") +
            plane(FLOORS[i], i) +
            (LEVEL_LINES.find(([floor]) => floor === i) ?? [])
              .slice(1)
              .map(([a, b]) => p.line(level(a, b, i)))
              .join("") +
            Object.entries(ON_FLOOR[i])
              .map(([id, place]) => plate(id, place, i))
              .join(""),
        )
        .join("");
    },
  });

const missing = ATLAS_ORDER.filter(
  (id) => !(NODES[id] || GROUP_BOXES.some((b) => b[3].includes(id))) || !ON_FLOOR.some((f) => f[id]),
);
if (missing.length) throw new Error(`concept-map.mjs: no place for ${missing.join(", ")}`);

const figure = (name, body, caption) =>
  `<figure class="${name}"><div class="concept-map-wrap">${body}</div><figcaption class="legend">${caption}</figcaption></figure>`;
export const CONCEPT_MAP = figure(
  "concept-map",
  overview(false),
  "The atlases (boxes) and the maps between them (arrows). Click a box for its atlas, a label for what is known about the map. " +
    '<a href="/assets/atlas-map.svg" download>The map as an SVG file</a>.',
);
export const FLOOR_MAP = figure(
  "floor-map",
  floors(false),
  "The maps between the groups on one floor, the J-homomorphism and the direct realizations from the top floor are left out. " +
    '<a href="/assets/atlas-floors.svg" download>The floors as an SVG file</a>.',
);
const file = (body) => `<?xml version="1.0" encoding="UTF-8"?>\n${body}\n`;
writeLater.push(["assets/atlas-map.svg", file(overview(true))], ["assets/atlas-floors.svg", file(floors(true))]);
