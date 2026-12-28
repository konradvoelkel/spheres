// The sign of an atlas, the rails around its heading and the board of all atlases (layout review 2026-12-16, SPEC §13.30).
// Two facts about an atlas, each with a shape of its own, so that neither depends on a colour:
//   the theory: one bar for every theory its maps lead to (motivic → C₂ → classical): three, two, one; étale has dots;
//   the kind: unbroken bars for a stable atlas, bars in pieces for an unstable one; η inverted is stable with one gap;
//   rings for the Lie groups.
// The colours (--t-motivic, …) are in style.css. Pure; web/build.mjs puts the pieces into the pages.

const BARS = {
  motivic: ["motivic", "c2", "classical"],
  c2: ["c2", "classical"],
  classical: ["classical"],
  etale: ["etale"],
};
export const familyOf = (aid) =>
  aid.startsWith("c2")
    ? "c2"
    : aid === "eta_periodic"
      ? "motivic"
      : aid === "exceptional"
        ? "classical"
        : aid.split("_")[0];
/** The atlases of groups: those acting on spheres, SU(n), SO(n), Sp(n) (SPEC §13.34), the exceptional ones (§13.37), and the
 *  split groups over a field, SLₙ, Spₙ, G₂ to E₈ (§13.54), Spinₙ (§13.56), and the compact groups with an involution (§13.57). */
export const isGroupAtlas = (aid) =>
  /^(classical_(su|so|sp)|exceptional|motivic_(sl|sp|spin|exceptional)|c2_(su|spin|sp|exceptional))$/.test(aid);
/** The atlases of spectra other than the sphere: ko, ku, tmf and the K(1)-local sphere (SPEC §13.40), kq and kgl over a field (§13.62). Their groups are stable, and so is their sign. */
export const isSpectra = (aid) => aid.endsWith("_spectra");
/** The atlases of spheres: these the site counts. */
export const isSphereAtlas = (aid) => !isGroupAtlas(aid) && !isSpectra(aid);
export const kindOf = (aid) =>
  isGroupAtlas(aid)
    ? "group"
    : aid === "eta_periodic"
      ? "eta"
      : aid === "etale"
        ? "dots"
        : aid.endsWith("_stable") || isSpectra(aid)
          ? "stable"
          : "unstable";
// The colours for a file that has no style.css (the concept map as an SVG of its own): those of the light theme.
export const LIGHT = { motivic: "#3d58b0", c2: "#934489", classical: "#a3424a", etale: "#4f6377" };

const BAR = 4;
const GAP = 2;
const H = 3 * BAR + 2 * GAP;
/** The bars of the sign in a box of 24 × 16; `color` gives a theory's colour as CSS. */
export function signBars(aid, color = (t) => `var(--t-${t})`) {
  const bars = BARS[familyOf(aid)] || [];
  const kind = kindOf(aid);
  const y0 = (H - bars.length * BAR - (bars.length - 1) * GAP) / 2;
  const R = bars.length > 1 ? 3 : 4; // the rings of several bars must not touch
  return bars
    .map((t, i) => {
      const y = y0 + i * (BAR + GAP);
      const rect = (x, w, rx = "") => `<rect x="${x}" y="${y}" width="${w}" height="${BAR}"${rx}/>`;
      const shape =
        kind === "dots"
          ? [2, 8.7, 15.4, 22].map((x) => `<circle cx="${x}" cy="${y + 2}" r="2"/>`).join("")
          : kind === "unstable"
            ? rect(0, 7) + rect(8.5, 7) + rect(17, 7)
            : kind === "group"
              ? [4, 12, 20]
                  .map(
                    (x) =>
                      `<path d="M${x - R},${y + 2}a${R},${R} 0 1 0 ${2 * R},0a${R},${R} 0 1 0 ${-2 * R},0z` +
                      `m${R / 2},0a${R / 2},${R / 2} 0 1 1 ${R},0a${R / 2},${R / 2} 0 1 1 ${-R},0z"/>`,
                  )
                  .join("")
              : kind === "eta"
                ? rect(0, 15) + rect(20, 4)
                : rect(0, 24, ' rx="2"');
      return `<g style="fill:${color(t)}">${shape}</g>`;
    })
    .join("");
}
/** The sign beside an atlas's name. Decoration: the name says the same in words. */
export const sign = (aid) => `<svg class="sg" aria-hidden="true"><use href="#sg-${aid}"/></svg>`;
/** The drawings a page's signs refer to, once per page; nothing where there are none. */
export function sprite(html) {
  const ids = [...new Set([...html.matchAll(/<use href="#sg-(\w+)"/g)].map((m) => m[1]))];
  return ids.length
    ? '<svg class="sprite" aria-hidden="true">' +
        ids.map((id) => `<symbol id="sg-${id}" viewBox="0 0 24 ${H}">${signBars(id)}</symbol>`).join("") +
        "</svg>\n"
    : "";
}

/** The rails over and beside an atlas's heading and console; `name` is the plate on them. Both repeat the heading.
 *  The plate is in capitals, except η, whose capital looks like an H, the n of SU(n), and ko, ku, tmf: KO, KU and TMF are
 *  other spectra. */
export function frame(aid, name, html) {
  const bars = BARS[familyOf(aid)] || [];
  return (
    `<div class="frame" data-kind="${kindOf(aid)}" style="--n:${bars.length}"><div class="rails" aria-hidden="true">` +
    bars.map((t, i) => `<i style="--i:${i};--c:var(--t-${t})"></i>`).join("") +
    `</div><span class="plate" aria-hidden="true">${name.replace(/η|\(n\)|ko, ku, tmf,?|kq, kgl/g, "<span>$&</span>")}</span>\n${html}\n</div>`
  );
}

// The board: the atlases where the maps put them. Columns the theories, upper row unstable, lower row stable; an atlas
// without a place here comes after the others. The Lie groups have a row of their own (web/site/console.mjs).
const PLACE = {
  motivic_unstable: [2, 1],
  c2_unstable: [3, 1],
  classical_unstable: [4, 1],
  etale: [5, 1],
  eta_periodic: [1, 2],
  motivic_stable: [2, 2],
  c2_stable: [3, 2],
  classical_stable: [4, 2],
};
/** order: the atlases; they are written row by row, so that the keyboard and a screen reader go through the board
 *  as it looks. button(aid, style): an atlas's link; maps: [{from, to, label}]. */
export function board(order, button, maps) {
  const pairs = new Map();
  for (const m of maps)
    if (PLACE[m.from] && PLACE[m.to]) {
      const k = `${m.from}>${m.to}`;
      pairs.set(k, [...(pairs.get(k) || []), m.label]);
    }
  const low = (s) => s.replace(/^\p{Lu}(?=\p{Ll})/u, (c) => c.toLowerCase());
  const arrows = [...pairs]
    .map(([k, labels]) => {
      const [[c1, r1], [c2, r2]] = k.split(">").map((id) => PLACE[id]);
      const words = labels.map(low).join(", ");
      // only the neighbours on the board; /maps/ has the others
      if (r1 === r2 && Math.abs(c1 - c2) === 1) {
        const c = 2 * Math.min(c1, c2);
        const named = r1 === 1; // the row of stable atlases has the same maps, and "η inverted" names its own
        return (
          `<span class="ar h" style="--col:${c};--row:${2 * r1 - 1}"><i>${c2 < c1 ? "←" : "→"}</i>` +
          `${named ? `<small>${words}</small>` : ""}</span>`
        );
      }
      if (c1 === c2) return `<span class="ar v" style="--col:${2 * c1 - 1};--row:2"><i>↓</i></span>`;
      return "";
    })
    .join("");
  const at = (aid) => {
    const [c, r] = PLACE[aid] || [9, 9];
    return 10 * r + c;
  };
  return `<div class="board">${[...order]
    .sort((a, b) => at(a) - at(b))
    .map((aid) => {
      const p = PLACE[aid];
      return button(aid, p ? `--col:${2 * p[0] - 1};--row:${2 * p[1] - 1}` : "--col:auto;--row:4");
    })
    .join("")}<span class="board-arrows" aria-hidden="true">${arrows}</span></div>`;
}
