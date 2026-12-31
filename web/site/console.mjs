// The console: LCARS-inspired button rows above every explorer (Konrad, 2026-12-04).
import { board, isGroupAtlas, isSpectra, isSphereAtlas, sign } from "../lib/signs.mjs";
import { esc } from "../lib/md.mjs";
import { contradiction, factsOf, fgOfTex, guessOf } from "../lib/guess.mjs";
import { ATLAS_ORDER, atlases, B, bases, CELL_OF, cellId, V } from "./bundle.mjs";
import { fmtN, plainLabel, plural } from "./text.mjs";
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
  classical_exceptional: ["G₂ to E₈", "exceptional"],
  motivic_sl: ["SLₙ", "motivic"],
  motivic_sp: ["Spₙ", "motivic"],
  motivic_spin: ["Spinₙ", "motivic"],
  motivic_exceptional: ["G₂ to E₈", "motivic"],
  c2_su: ["SU(n)", "C₂"],
  c2_spin: ["Spin(n)", "C₂"],
  c2_sp: ["Sp(n)", "C₂"],
  c2_exceptional: ["G₂ to E₈", "C₂"],
  classical_spectra: ["ko, ku, tmf, K(1)", "classical"],
  motivic_spectra: ["kq, kgl", "motivic"],
};

// The groups in three rows, one for each theory: split, with an involution, compact; Spin stands above SO(n). [column, row]; on a
// phone rows and columns are exchanged, as on the board. A group atlas without a place here follows after them.
const GROUP_PLACE = {
  motivic_sl: [1, 1],
  motivic_spin: [2, 1],
  motivic_sp: [3, 1],
  motivic_exceptional: [4, 1],
  c2_su: [1, 2],
  c2_spin: [2, 2],
  c2_sp: [3, 2],
  c2_exceptional: [4, 2],
  classical_su: [1, 3],
  classical_so: [2, 3],
  classical_sp: [3, 3],
  classical_exceptional: [4, 3],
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
  // long labels beside "ℂ" made the row wrap (UX review 2026-12-07); the full label is the button's tooltip
  p_adic_field: "p-adic",
  char2_field: "char 2",
  Spec_Z_p: "Spec ℤ₍ₚ₎",
  two_primary: "2-primary",
  three_primary: "3-primary",
  p_geq_5: "p ≥ 5",
  p_geq_7: "p ≥ 7",
  p_geq_11: "p ≥ 11",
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
    ATLAS_ORDER.filter(isSphereAtlas),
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
    `<div class="lc-row lc-atlases lc-groups"><span class="lc-cap" title="Lie groups">Groups</span>` +
    `<div class="lc-pairs" role="group" aria-label="Lie groups">` +
    `${ATLAS_ORDER.filter(isGroupAtlas)
      .map((id, i) => [id, GROUP_PLACE[id] ?? [i + 1, 4]])
      .sort(([, [c1, r1]], [, [c2, r2]]) => r1 - r2 || c1 - c2)
      .map(([id, [col, row]]) => button(id, `--col:${col};--row:${row}`))
      .join("")}</div></div>\n` +
    '<div class="lc-row lc-atlases lc-spectra"><span class="lc-cap">Spectra</span>' +
    `<div class="lc-pairs" role="group" aria-label="Spectra">` +
    `${ATLAS_ORDER.filter(isSpectra)
      .map((id, i) => button(id, `--col:${i + 1};--row:1`))
      .join("")}</div></div>\n` +
    '<div class="lc-row" data-js><span class="lc-cap">Base</span>' +
    `<div class="lc-btns" role="group" aria-label="Base">${bs}</div></div>\n` +
    '<div class="lc-row" data-js><span class="lc-cap" title="Coefficients">Coeff.</span>' +
    `<div class="lc-btns" role="group" aria-label="Coefficients">${coefButtons(a)}</div></div>\n` +
    '<div class="lc-row" data-js><span class="lc-cap">Show</span>' +
    `<div class="lc-btns" role="group" aria-label="Show">${ls}</div></div>\n` +
    '<div class="lc-foot"><p class="lc-legend"><a href="/conventions/#legend-of-the-grid">What the marks in the ' +
    "cells mean</a></p></div>\n" +
    "</nav>"
  );
}

// The coefficients toggle (SPEC §9.9; Konrad, 2026-12-04: "a toggle to rationalize, localize and complete the groups at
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
// A localized value (SPEC §4.9): the short mark in the cell and the words for screen readers and the drawer.
const SUBDIGITS = "₀₁₂₃₄₅₆₇₈₉";
export function locMark(loc) {
  if (!loc) return null;
  // completed at ℓ and η (SPEC §4.13): its own mark, never read as the ℓ-completion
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
      w: `${p}-complete value: a homotopy group after completion at ${p}, not the integral group`,
    };
  }
  if (loc.kind === "rationalization")
    return { m: "ℚ", k: "rationalization", w: "rationalized value (⊗ ℚ), not the integral group" };
  // fixed primes inverted (SPEC §2.6): [2, 3] is ⊗ ℤ[1/6], the components at the primes ≥ 5 together
  if (Array.isArray(loc.at)) {
    const n = loc.at.reduce((x, y) => x * y, 1);
    const ps = loc.at.join(" and ");
    return {
      m: `[1/${n}]`,
      k: "inversion",
      at: loc.at,
      w: `value with ${ps} inverted (⊗ ℤ[1/${n}]): the components at the other primes together, not the integral group`,
    };
  }
  return {
    m: "[1/p]",
    k: "inversion",
    w: "value with the characteristic p of the base inverted, not the integral group",
  };
}
// Cells with a value at some level and base, per page: the sphere selector's counts and the home cards (UX review
// 2026-12-04: "cells shown" counted every cell of the window, linked or empty).
// Only a whole, integral value counts as "a value"; a p-primary or otherwise localized one and one with an unknown part
// are "known in part" (SEO audit 2026-12-22: /classical-unstable/ advertised its whole grid, 2,625 groups, where 1,200 have
// one). Open groups and those known only rationally are counted apart (SPEC §5.5): "known in part" held every cell with
// anything at all.
const views = (c) =>
  Object.values(c.view || {})
    .flatMap((lv) => Object.values(lv || {}))
    .filter(Boolean);
const shownValues = (c) => views(c).map((v) => [v, c.cands[v.c]]);
/** Every value of a cell, the ones ranked behind the shown one too. */
const allValues = (c) =>
  views(c)
    .flatMap((v) => [v, ...(v.others || [])])
    .map((v) => [v, c.cands[v.c]]);
const isWhole = ([v, cand]) => v.status !== "open_unknown" && !cand.localization && !v.plain.includes("?");
const isRational = ([, cand]) => cand.localization?.kind === "rationalization";
/** A p-primary or otherwise localized value, or one with an unknown part; not a mere "?", not a rationalized value. */
const isPart = (x) => x[0].status !== "open_unknown" && x[0].plain.trim() !== "?" && !isRational(x);
/** Whether some value of the cell, over any base, is a part of the group. */
const knownInPart = (c) => allValues(c).some(isPart);
/** Of some cells: how many have a value (whole, integral, over some base); of the others, how many are known in part, how
 *  many are open (perhaps with a bound), how many are known only rationally. Cells with nothing are not counted. */
export function valueCounts(cells) {
  const n = { whole: 0, part: 0, open: 0, rational: 0 };
  for (const c of cells) {
    const vs = shownValues(c);
    if (vs.some(isWhole)) n.whole++;
    else if (knownInPart(c)) n.part++;
    else if (vs.some(([v]) => v.status === "open_unknown")) n.open++;
    else if (allValues(c).some(isRational)) n.rational++;
  }
  return n;
}
export const PAGE_VALUES = new Map(
  B.atlases.flatMap((a) => a.pages.map((p) => [`${a.id}#${p.key}`, valueCounts(p.cells)])),
);
export const valuesIn = (a) => valueCounts(a.pages.flatMap((p) => p.cells));
/** "1,201 cells with a value, 617 more known in part, 503 only rationally, 304 open" */
export const valuesText = ({ whole, part, rational, open }) =>
  `${plural(whole, "cell")} with a value` +
  (part ? `, ${fmtN(part)} more known in part` : "") +
  (rational ? `, ${fmtN(rational)} only rationally` : "") +
  (open ? `, ${fmtN(open)} open` : "");

// Wild guesses (in a cell's drawer, and on /open/): for a cell without a known value, what another atlas says there, as if
// the map in between were an isomorphism; a conjecture from the literature wins; otherwise Z/2, the commonest answer.
export const MAP_RANK = (id) =>
  id.startsWith("stab") ? 0 : /^(complex|underlying)/.test(id) ? 1 : /^(etale|completion|c2_)/.test(id) ? 2 : 3;
// A guess never contradicts what the atlas knows of the same group: web/lib/guess.mjs, which also says what counts as known.
const primeAtBase = (b) => (bases[b]?.localization?.kind === "completion" ? bases[b].localization.at : null);

// The techniques the values of an atlas use (UX review 2026-12-07: the classical filter listed 𝔸¹ techniques); an open
// value uses none, as in the grid (grid-core.js techClass)
export const ATLAS_TECHS = new Map(
  B.atlases.map((a) => [
    a.id,
    new Set(
      a.pages.flatMap((pg) =>
        pg.cells.flatMap((c) =>
          (c.cands || [])
            .filter((x) => x.status !== "open_unknown")
            .flatMap((x) => (x.techniques || []).map((t) => t.id)),
        ),
      ),
    ),
  ]),
);
const REQUIREMENT = Object.fromEntries(V.requirements.map((r) => [r.id, r]));
// Of what a linked value requires (`requires`: what the base it is read on does not meet), the part the base of the
// guess does not meet either.
const stillNeeded = (l, base) =>
  (l.requires || []).filter((r) => !REQUIREMENT[r].satisfied_by.some((p) => bases[base].properties.includes(p)));
// whether no field of the base's kind can meet it: such a value says nothing there, not even as a guess
const neverMet = (l, base) => (l.requires || []).some((r) => (REQUIREMENT[r].excluded_on || []).includes(base));

/** [TeX, reason], or null where what is known cannot be compared with any guess (a sheaf, a K-group). */
export function guessFor(c, base, aid) {
  const f = factsOf(CELL_OF.get(`${aid}#${cellId(c.target, c.source, atlases[aid])}`) || c, base, primeAtBase);
  // of two links that are equally good, the one whose value needs no more of the field than the base gives
  const rank = (l) =>
    (stillNeeded(l, base).length ? 0.25 : 0) +
    (l.value_status === "conjecture" ? 0 : 100) +
    (l.at_base === base || (l.bases || []).includes(base) ? 0 : 10) +
    MAP_RANK(l.map) +
    (l.dir === "out" ? 0 : 0.5);
  const g = guessOf(
    (c.links || []).filter((l) => l.value && l.value !== "?" && !neverMet(l, base)).sort((x, y) => rank(x) - rank(y)),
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
  const needs = stillNeeded(l, base).map((r) => plainLabel(REQUIREMENT[r].label));
  return [
    g.latex,
    (l.value_status === "conjecture"
      ? `conjectured in ${plainLabel(atlases[l.atlas].label)}`
      : `as if ${plainLabel(l.label).replace(/^\w/, (ch) => ch.toLowerCase())} were an isomorphism here`) +
      (g.how === "corrected" ? ", corrected by what is known of this group" : "") +
      (needs.length ? `; that value is known only with: ${needs.join(", ")}` : ""),
  ];
}
