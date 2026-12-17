// The console: LCARS-inspired button rows above every explorer (Konrad, 2026-12-04), and the previews of the atlases.
import { board, isGroupAtlas, sign } from "../lib/signs.mjs";
import { esc, tex } from "../lib/md.mjs";
import { parseState } from "../assets/grid-core.js";
import { contradiction, factsOf, fgOfTex, guessOf } from "../lib/guess.mjs";
import { ATLAS_ORDER, atlases, B, bases, CELL_OF, cellId, V } from "./bundle.mjs";
import { plainLabel } from "./text.mjs";
import { PREVIEWS } from "./config.mjs";
import { dataModule } from "./output.mjs";
import { atlasPath } from "./links.mjs";

export const ATLAS_BUTTON = {
  classical_unstable: ["Classical", "unstable"],
  classical_stable: ["Classical", "stable"],
  motivic_unstable: ["Motivic", "unstable"],
  motivic_stable: ["Motivic", "stable"],
  eta_periodic: ["Motivic", "η inverted"],
  c2_unstable: ["C₂", "unstable"],
  c2_stable: ["C₂", "stable"],
  etale: ["Étale", "ℓ-adic"],
  classical_su: ["SU(n)", "unitary"],
  classical_so: ["SO(n)", "rotations"],
  classical_sp: ["Sp(n)", "symplectic"],
};

const BASE_BUTTON = {
  perfect_field: "perfect k",
  char0_field: "char 0",
  alg_closed: "alg. closed",
  C: "ℂ",
  R: "ℝ",
  number_field: "number field",
  F_q: "𝔽q",
  Spec_Z: "Spec ℤ",
  integral: "spaces",
  C2: "C₂-spaces",
  l_adic: "ℓ-complete",
};
const levelOrder = (a) =>
  a.levels.includes("sections") ? ["sections", ...a.levels.filter((l) => l !== "sections")] : a.levels;
const levelButton = (a, l) => (l === "sheaf" ? "sheaves" : a.levels.length > 1 ? "sections" : "groups");
// The base an atlas opens on (atlas.yaml default_base, else its first): the motivic stable atlas opens over ℂ, where its
// data is (SEO audit 2026-12-07, second round: over a perfect field k it showed 24 of 792 values, ℂ and ℝ behind the
// base buttons). The buttons keep the order of the bases.
export const defaultBase = (a) => a.default_base || a.bases[0];
export function defaultPage(a) {
  const dt = a.default_target ? a.target_keys.map((k) => a.default_target[k]).join("-") : (a.pages[0]?.key ?? "");
  return a.pages.find((p) => p.key === dt) || a.pages[0];
}

export function consoleBar(a) {
  const button = (id, at = "") => {
    const [fam, kind] = ATLAS_BUTTON[id] || [plainLabel(atlases[id].label), ""];
    return (
      `<a class="lc" href="${atlasPath(id)}" data-atlas="${id}"${at && ` style="${at}"`}` +
      `${id === a.id ? ' aria-current="page"' : ""}>` +
      `${sign(id)}<span>${esc(fam)}</span><span>${esc(kind)}</span></a>`
    );
  };
  const atl = board(
    ATLAS_ORDER.filter((id) => !isGroupAtlas(id)),
    button,
    V.maps.map((m) => ({ from: m.from, to: m.to, label: esc(plainLabel(m.label)) })),
  );
  const one = (xs) => (xs.length === 1 ? " disabled" : "");
  const bs = a.bases
    .map(
      (b) =>
        `<button type="button" class="lc" data-base="${b}" aria-pressed="false"${one(a.bases)} title="` +
        `${esc(plainLabel(bases[b].label))}"><span>${esc(BASE_BUTTON[b] || plainLabel(bases[b].label))}</span>` +
        "</button>",
    )
    .join("");
  const ls = levelOrder(a)
    .map(
      (l) =>
        `<button type="button" class="lc" data-level="${l}" aria-pressed="false"${one(a.levels)}><span>` +
        `${levelButton(a, l)}</span></button>`,
    )
    .join("");
  // On a phone the console folds to one line (UX review 2026-12-04: the grid started 1,000 px down); it starts folded
  // (data-folded only acts on a phone, style.css), app.js opens it on a wider screen and on a click. The rows only
  // JavaScript can use are in the page from the start, so that nothing moves when app.js runs (SEO audit 2026-12-07:
  // CLS 0.64 on desktop); without JavaScript, assets/nojs.css hides them.
  return (
    '<nav class="lcars" data-folded aria-label="Atlases, base and view">\n' +
    '<button type="button" class="lc-toggle" data-lc-toggle data-js aria-expanded="false">' +
    '<span class="lc-cap">Atlas</span><span data-lc-summary></span><span aria-hidden="true">▾</span></button>\n' +
    `<div class="lc-row lc-atlases"><span class="lc-cap">Atlas</span>${atl}</div>\n` +
    `<div class="lc-row lc-atlases lc-groups"><span class="lc-cap" title="Groups acting on spheres">Groups</span>` +
    `<div class="lc-btns" role="group" aria-label="Groups acting on spheres">` +
    `${ATLAS_ORDER.filter(isGroupAtlas)
      .map((id) => button(id))
      .join("")}</div></div>\n` +
    '<div class="lc-row" data-js><span class="lc-cap">Base</span>' +
    `<div class="lc-btns" role="group" aria-label="Base">${bs}</div></div>\n` +
    '<div class="lc-row" data-js><span class="lc-cap" title="Coefficients">Coeff.</span>' +
    `<div class="lc-btns" role="group" aria-label="Coefficients">${coefButtons(a)}</div></div>\n` +
    '<div class="lc-row" data-js><span class="lc-cap">Show</span>' +
    `<div class="lc-btns" role="group" aria-label="Show">${ls}</div></div>\n` +
    '<div class="lc-foot"><p class="lc-legend"><a href="/conventions/#legend-of-the-grid">What the marks in the ' +
    'cells mean</a></p><p class="lc-status" id="lc-status" aria-live="polite"></p></div>\n' +
    "</nav>"
  );
}

// The coefficients toggle (SPEC §13.15; Konrad, 2026-12-04: "a toggle to rationalize, localize and complete the groups at
// primes"): ℤ · ℚ · ℤ₍ₚ₎ · ∧ₚ · [1/char], with the prime p chosen beside them. The integral view is the default.
// Each button says in words what it does (M10: "∧ₚ" alone was cryptic); the symbol stays on its first line.
const COEF_BUTTONS = [
  ["Z", "ℤ", "integral", "integral groups"],
  ["Q", "ℚ", "rational", "rationalized: ⊗ ℚ"],
  ["loc", "ℤ₍ₚ₎", "local at p", "localized at p: ⊗ ℤ_(p)"],
  ["comp", "∧ₚ", "complete at p", "completed at p: ⊗ ℤ_p"],
  ["inv", "[1/char]", "char. inverted", "the characteristic of the base inverted"],
];
function coefButtons(a) {
  const btns = COEF_BUTTONS.filter(([k]) => k !== "inv" || a.bases.some((b) => baseChar(b)))
    .map(
      ([k, label, words, title]) =>
        `<button type="button" class="lc" data-coef="${k}" aria-pressed="false" title="${esc(title)}"><span>` +
        `${esc(label)}</span><span>${esc(words)}</span></button>`,
    )
    .join("");
  const opts = ATLAS_PRIMES.get(a.id)
    .map((p) => `<option value="${p}">${p}</option>`)
    .join("");
  return `${btns}<label class="lc-prime">p = <select data-prime aria-label="the prime p">${opts}</select></label>`;
}
/** The characteristic a base fixes, as the browser reads it: [1, null] characteristic 0, [p, null] a prime, [null, n] an
 *  unknown prime ≥ n, null where the base does not fix it. */
export function fillBases(a) {
  const from = a.bases.find((b) => !bases[b].localization);
  if (!from) return {};
  return Object.fromEntries(
    a.bases
      .filter((b) => bases[b].localization?.kind === "completion")
      .map((b) => [b, [from, bases[b].localization.at]]),
  );
}
export function baseChar(b) {
  const c = bases[b]?.characteristic;
  if (c === undefined || c === null) return null;
  if (typeof c === "object") return [null, c.at_least];
  return [c === 0 ? 1 : c, null];
}
// The primes offered for ℤ₍ₚ₎ and ∧ₚ: 2, 3, 5, 7, every prime a localized value of the data is completed at, and every
// prime that divides a torsion group of the atlas ("those used in the data").
const primeOf = (q) => {
  let p = 2;
  while (q % p) p++;
  return p;
};
const LOC_PRIMES = [...B.entries, ...B.tables, ...B.families, ...B.rules, ...V.bases]
  .map((x) => x.localization)
  .filter((l) => l?.kind === "completion")
  .map((l) => l.at);
export const ATLAS_PRIMES = new Map(
  B.atlases.map((a) => {
    const ps = new Set([2, 3, 5, 7, ...LOC_PRIMES]);
    for (const pg of a.pages)
      for (const c of pg.cells)
        for (const lv of Object.values(c.view || {}))
          for (const v of Object.values(lv || {})) {
            for (const x of [v, ...(v?.others || [])]) for (const q of x?.fg?.[1] || []) ps.add(primeOf(q));
          }
    return [a.id, [...ps].sort((x, y) => x - y)];
  }),
);

// What an atlas looks like in its default view: the console shows it while the pointer is on its button. One copy
// of every atlas on every explorer page, values typeset once and shared (PH), a few kB compressed.
// A localized value (SPEC §13.11): the short mark in the cell and the words for screen readers and the drawer.
const SUBDIGITS = "₀₁₂₃₄₅₆₇₈₉";
export function locMark(loc) {
  if (!loc) return null;
  // completed at ℓ and η (SPEC §13.29): its own mark, never read as the ℓ-completion
  if (loc.kind === "completion" && loc.eta) {
    const p = String(loc.at);
    return {
      m: `∧${[...p].map((d) => SUBDIGITS[+d]).join("")},η`,
      k: "completion",
      at: loc.at,
      eta: true,
      w:
        `(${p},η)-complete value: a group of the sphere completed at ${p} and η, not the integral group and not in ` +
        `general the ${p}-complete one`,
    };
  }
  if (loc.kind === "completion") {
    const p = String(loc.at);
    return {
      m: `∧${[...p].map((d) => SUBDIGITS[+d]).join("")}`,
      k: "completion",
      at: loc.at,
      w: `${p}-complete value: a group of the ${p}-completed sphere, not the integral group`,
    };
  }
  if (loc.kind === "rationalization")
    return { m: "ℚ", k: "rationalization", w: "rationalized value (⊗ ℚ), not the integral group" };
  return {
    m: "[1/p]",
    k: "inversion",
    w: "value with the characteristic p of the base inverted, not the integral group",
  };
}
const PH = [];
const phIdx = new Map();
const ph = (latex) => {
  if (!phIdx.has(latex)) {
    phIdx.set(latex, PH.length);
    PH.push(tex(latex, false, "preview"));
  }
  return phIdx.get(latex);
};
function previewOf(a) {
  const pg = defaultPage(a);
  const st = parseState("", {
    bases: a.bases,
    defaultBase: defaultBase(a),
    levels: a.levels,
    modes: a.modes,
    techniques: [],
  });
  const cells = [];
  for (const c of pg.cells) {
    const [x, y] = c.xy[st.axes];
    const own = c.view[st.level]?.[st.base];
    const s = own || (st.level === "sections" ? c.view.sheaf?.[st.base] : null);
    if (s) {
      const lm = locMark(c.cands[s.c].localization);
      cells.push([x, y, ph(s.latex), s.status, c.cands[s.c].origin, own ? 0 : 1, ...(lm ? [lm.m] : [])]);
    } else if ((c.links || []).length) cells.push([x, y]);
  }
  const [xl, yl] = a.mode_labels[st.axes];
  return {
    label: plainLabel(a.label),
    sphere: a.paged ? ph(pg.sphere_tex) : null,
    range: (pg.ranges || a.ranges)[st.axes],
    ...(a.row_names ? { rowNames: a.row_names } : {}),
    xl,
    yl,
    base: BASE_BUTTON[st.base] || plainLabel(bases[st.base].label),
    level: levelButton(a, st.level),
    cells,
    bases: a.bases,
    defaultBase: defaultBase(a),
  };
}
// Cells with a value at some level and base, per page: the sphere selector's counts and the home cards (UX review
// 2026-12-04: "cells shown" counted every cell of the window, linked or empty).
const hasValue = (c) => Object.values(c.view || {}).some((lv) => Object.values(lv || {}).some(Boolean));
export const PAGE_VALUES = new Map(
  B.atlases.flatMap((a) => a.pages.map((p) => [`${a.id}#${p.key}`, p.cells.filter(hasValue).length])),
);
export const valuesIn = (a) => a.pages.reduce((n, p) => n + PAGE_VALUES.get(`${a.id}#${p.key}`), 0);

// Where a cell sits in its atlas's preview (default page, default axes): the console outlines the cell that
// corresponds to the selected one while the pointer is on that atlas's button.
export const PREVIEW_XY = new Map();
for (const a of PREVIEWS ? B.atlases : []) {
  const mode = Object.keys(a.modes)[0];
  for (const c of defaultPage(a).cells) PREVIEW_XY.set(`${a.id}#${cellId(c.target, c.source, a)}`, c.xy[mode]);
}
const previews = () => Object.fromEntries(ATLAS_ORDER.map((id) => [id, previewOf(atlases[id])]));
export const PREVIEW_SRC = PREVIEWS ? dataModule("preview", { atlases: previews(), html: PH }) : null;

// Wild guesses (in a cell's drawer, and on /open/): for a cell without a known value, what another atlas says there, as if
// the map in between were an isomorphism; a conjecture from the literature wins; otherwise Z/2, the commonest answer.
export const MAP_RANK = (id) =>
  id.startsWith("stab") ? 0 : /^(complex|underlying)/.test(id) ? 1 : /^(etale|completion|c2_)/.test(id) ? 2 : 3;
// A guess never contradicts what the atlas knows of the same group: web/lib/guess.mjs, which also says what counts as known.
const primeAtBase = (b) => (bases[b]?.localization?.kind === "completion" ? bases[b].localization.at : null);

// The techniques the values of an atlas use (UX review 2026-12-07: the classical filter listed 𝔸¹ techniques)
export const ATLAS_TECHS = new Map(
  B.atlases.map((a) => [
    a.id,
    new Set(
      a.pages.flatMap((pg) =>
        pg.cells.flatMap((c) => (c.cands || []).flatMap((x) => (x.techniques || []).map((t) => t.id))),
      ),
    ),
  ]),
);
/** [TeX, reason], or null where what is known cannot be compared with any guess (a sheaf, a K-group). */
export function guessFor(c, base, aid) {
  const f = factsOf(CELL_OF.get(`${aid}#${cellId(c.target, c.source, atlases[aid])}`) || c, base, primeAtBase);
  const rank = (l) =>
    (l.value_status === "conjecture" ? 0 : 100) +
    (l.at_base === base || (l.bases || []).includes(base) ? 0 : 10) +
    MAP_RANK(l.map) +
    (l.dir === "out" ? 0 : 0.5);
  const g = guessOf(
    (c.links || []).filter((l) => l.value && l.value !== "?").sort((x, y) => rank(x) - rank(y)),
    f,
  );
  if (!g) return null;
  const fg = fgOfTex(g.latex);
  const no = fg && contradiction(fg, f);
  if (no) throw new Error(`wild guess ${g.latex} for ${c.group_tex} over ${base} contradicts what is known: ${no}`);
  if (g.how === "common") return [g.latex, "ℤ/2, the commonest answer"];
  if (g.how === "known") return [g.latex, "only what is known of this group, as if there were nothing else"];
  if (g.how === "bound") return [g.latex, "the known bound, as if it were the whole group"];
  const l = g.link;
  return [
    g.latex,
    (l.value_status === "conjecture"
      ? `conjectured in ${plainLabel(atlases[l.atlas].label)}`
      : `as if ${plainLabel(l.label).replace(/^\w/, (ch) => ch.toLowerCase())} were an isomorphism here`) +
      (g.how === "corrected" ? ", corrected by what is known of this group" : ""),
  ];
}
