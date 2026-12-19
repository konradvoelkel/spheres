// How far each atlas is, and the Lean proofs over time, as SVG drawn at build time (SPEC §13.35).
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { esc, inline } from "../lib/md.mjs";
import { CLASSES, classOf, columns, columnWord, numberOf, squares } from "../assets/progress-core.js";
import { DATA_DIR, ROOT } from "./config.mjs";
import { atlases, LN, VDATE } from "./bundle.mjs";
import { atlasPath, atlasTag } from "./links.mjs";
import { cap, fmtN, plainLabel } from "./text.mjs";
import { nProofs, nProvedLean } from "./lean-report.mjs";

const FILE = join(DATA_DIR, "progress.json");
if (!existsSync(FILE)) throw new Error("build/data/progress.json is missing: run scripts/build_browser_data.py");
export const RECORDS = JSON.parse(readFileSync(FILE, "utf8")).list;
const share = (rec) => rec.wholly_known / rec.groups;
const percent = (x) => (x > 0 && x < 0.1 ? `${(100 * x).toFixed(1)} %` : `${Math.round(100 * x)} %`);
const n = (x) => String(Number(x.toFixed(2)));

/** A picture stretched over its box: rectangles by class, then the lines between the squares (cut away where they are
 *  too narrow for them, `many`). */
function picture({ rec, view, cols, rows, rects, lines, label, many, style = "" }) {
  const d = new Map();
  for (const [cls, x, y, w, h] of rects) d.set(cls, `${d.get(cls) ?? ""}M${n(x)} ${n(y)}h${n(w)}v${n(h)}h${n(-w)}z`);
  return (
    `<svg class="pg-${view}${many ? " many" : ""}" viewBox="0 0 ${cols} ${rows}" preserveAspectRatio="none" role="img" ` +
    `data-view="${view}" data-atlas="${rec.atlas}" aria-label="${esc(label)}"${style ? ` style="${style}"` : ""}>` +
    [...d].map(([cls, path]) => `<path class="pg-${cls}" d="${path}"/>`).join("") +
    `<path class="cut" d="${lines}"/></svg>`
  );
}

/** The bar of an atlas: a column per stem, filled by the share of its groups in each class, the best at the bottom. */
function bar(rec) {
  const { held } = columns(rec);
  const rects = [];
  held.forEach((c, i) => {
    const total = numberOf(c, Object.keys(c));
    let done = 0;
    for (const [cls, , letters] of CLASSES) {
      const k = numberOf(c, letters);
      if (!k) continue;
      const [y, h] = [100 * (1 - (done + k) / total), (100 * k) / total];
      const before = rects.findLast((r) => r[0] === cls);
      if (before && before[1] + before[3] === i && before[2] === y && before[4] === h) before[3] += 1;
      else rects.push([cls, i, y, 1, h]);
      done += k;
    }
  });
  return picture({
    rec,
    view: "bar",
    cols: held.length,
    rows: 100,
    rects,
    lines: held.map((_, i) => (i ? `M${i} 0v100` : "")).join(""),
    many: held.length > 64,
    label:
      `${plainLabel(atlases[rec.atlas].label)}: ${rec.wholly_known} of ${rec.groups} groups wholly known; ` +
      (rec.no_gap_to === null ? "no stem without a gap" : `no gap up to ${columnWord(rec)} ${rec.no_gap_to}`),
  });
}

/** Every group of an atlas as a square, in the columns of its bar (or in blocks, one per sphere, with four indices). */
function grid(rec) {
  const { cols, rows, at } = squares(rec);
  const blocks = rec.axes.length === 4;
  const rects = [];
  let lines = "";
  for (let y = 0; y < rows; y++)
    for (let x = 0; x < cols; x++) {
      const cell = at.get(`${x},${y}`);
      if (!cell) continue;
      const cls = classOf(cell[0]);
      const before = rects.at(-1);
      if (before?.[0] === cls && before[2] === y && before[1] + before[3] === x) before[3] += 1;
      else rects.push([cls, x, y, 1, 1]);
      // a line where two squares meet, not around the whole
      if (at.has(`${x},${y + 1}`)) lines += `M${x} ${y + 1}h1`;
      if (at.has(`${x + 1},${y}`)) lines += `M${x + 1} ${y}v1`;
    }
  const high = rows > 40 ? 6 : 12; // px per row
  const what = blocks
    ? "One block per sphere $S^{p,q}$: $p$ to the right from 2, $q$ upwards from 0. In a block the stems go to the right, " +
      "the weights upwards."
    : rec.axes[1] === "w"
      ? "A column is a stem, a row a weight, with 0 at the bottom."
      : `A column is a ${columnWord(rec)}, a row ${rec.axes[0] === "i" ? "a group" : "a sphere"}, with $n=` +
        `${Math.min(...rec.rows.map((r) => r[0]))}$ on top. The lowest square of a column is the stable group.`;
  return (
    picture({
      rec,
      view: "squares",
      cols,
      rows,
      rects,
      lines: joined(lines),
      label: `${plainLabel(atlases[rec.atlas].label)}: one square per group`,
      style: blocks ? `aspect-ratio:${cols}/${n(rows * 0.8)};max-width:${cols * 14}px` : `height:${rows * high}px`,
    }) + `<p class="legend">${inline(what, rec.atlas)}</p>`
  );
}
/** Unit lines that continue each other as one. */
function joined(lines) {
  const runs = new Map();
  for (const [, x, y, dir] of lines.matchAll(/M(\d+) (\d+)([hv])1/g)) {
    const [along, across] = dir === "h" ? [+x, +y] : [+y, +x];
    const key = `${dir}${across}`;
    const list = runs.get(key) ?? runs.set(key, []).get(key);
    const last = list.at(-1);
    if (last && last[0] + last[1] === along) last[1] += 1;
    else list.push([along, 1]);
  }
  let out = "";
  for (const [key, list] of runs) {
    const across = key.slice(1);
    for (const [from, len] of list) out += key[0] === "h" ? `M${from} ${across}h${len}` : `M${across} ${from}v${len}`;
  }
  return out;
}

const LEGEND_WORDS = { whole: "wholly known (literature)" };
export const progressLegend = () =>
  '<p class="pg-legend">' +
  CLASSES.map(([cls, words]) => `<span><i class="pg-${cls}"></i>${cap(LEGEND_WORDS[cls] ?? words)}</span>`).join("") +
  '<span><i class="pg-reach"></i>No gap</span></p>\n';

/** An atlas: its name and share, the bar, the line "no gap", and on demand every group. */
export function progressOf(aid, { open = false } = {}) {
  const rec = RECORDS.find((r) => r.atlas === aid);
  const { first, held } = columns(rec);
  const word = columnWord(rec);
  const reach = rec.no_gap_to === null ? 0 : (100 * (rec.no_gap_to - first + 1)) / held.length;
  const lean = rec.counts.L ?? 0;
  return (
    `<section class="pg" id="${esc(aid)}"><div class="pg-head"><h3><a href="${atlasPath(aid)}">${atlasTag(aid)}</a></h3>` +
    `<p><b>${percent(share(rec))}</b> of ${fmtN(rec.groups)} groups wholly known${lean ? `, ${lean} in Lean` : ""}</p></div>` +
    bar(rec) +
    `<div class="pg-line">${reach ? `<i style="width:${n(reach)}%"></i>` : ""}<span>` +
    (rec.no_gap_to === null ? `a gap already at ${word} ${first}` : `no gap up to ${word} ${rec.no_gap_to}`) +
    `</span><span>goal: ${first + held.length - 1}</span></div>` +
    (rec.rows.length > 1
      ? `<details class="pg-every" data-fold${open ? " open" : ""}><summary aria-label="${esc(plainLabel(atlases[aid].label))}: every group">` +
        `Every group</summary>${grid(rec)}</details>`
      : "") +
    "</section>\n"
  );
}

const cells = (tag, xs) => xs.map((x) => `<${tag}>${x}</${tag}>`).join("");
export const numbersTable = () => {
  const row = (name, counts, groups, whole, reach) =>
    `<tr><th scope="row">${name}</th>` +
    cells("td", [
      fmtN(groups),
      ...CLASSES.map(([, , letters]) => fmtN(numberOf(counts, letters))),
      percent(whole / groups),
      reach,
    ]) +
    "</tr>";
  const sum = {};
  for (const r of RECORDS) for (const [l, k] of Object.entries(r.counts)) sum[l] = (sum[l] ?? 0) + k;
  const total = (key) => RECORDS.reduce((s, r) => s + r[key], 0);
  return (
    '<div class="tablewrap"><table class="pg-numbers"><thead><tr>' +
    [
      "Atlas",
      "Groups",
      "Proved in Lean",
      "Wholly known",
      "Partly known",
      "Only a trace",
      "Open here",
      "Whole, share",
      "No gap up to",
    ]
      .map((x) => `<th scope="col">${x}</th>`)
      .join("") +
    "</tr></thead><tbody>" +
    RECORDS.map((r) => row(atlasTag(r.atlas), r.counts, r.groups, r.wholly_known, r.no_gap_to ?? "none")).join("") +
    row("All", sum, total("groups"), total("wholly_known"), "") +
    "</tbody></table></div>"
  );
};
export const goalsTable = () =>
  '<div class="tablewrap"><table><thead><tr><th scope="col">Atlas</th><th scope="col">Goal</th><th scope="col">Why</th>' +
  "</tr></thead><tbody>" +
  RECORDS.map(
    (r) =>
      `<tr><th scope="row">${atlasTag(r.atlas)}</th><td>${inline(r.goal, r.atlas)}</td><td>${inline(r.why, r.atlas)}</td></tr>`,
  ).join("") +
  "</tbody></table></div>";

// ---------- the Lean proofs over time ----------
const HISTORY = JSON.parse(readFileSync(join(ROOT, "web/content/lean-history.json"), "utf8"));
const DAY = 864e5;
const day = (iso) => Date.parse(`${iso}T00:00:00Z`) / DAY;
const MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
const dayText = (d, year) => {
  const t = new Date(d * DAY);
  return `${t.getUTCDate()} ${MONTHS[t.getUTCMonth()]}${year ? ` ${t.getUTCFullYear()}` : ""}`;
};
/** 1, 2 or 5 times a power of ten: the step that gives at most `most` steps up to `top`. */
export const niceStep = (top, most) => {
  for (let ten = 1; ; ten *= 10) for (const k of [1, 2, 5]) if (top / (k * ten) <= most) return k * ten;
};

/** How many statements were proved at the end of each day: a line of steps, up to the day of the build. */
export function leanGraph() {
  const proved = LN.audited ? nProvedLean : nProofs;
  const last = HISTORY.at(-1);
  const from = day(HISTORY[0].date);
  const to = Math.max(day(last.date), VDATE ? day(VDATE) : 0) + 1; // the end of the last day
  const [W, H, left, right, top, bottom] = [400, 230, 30, 30, 14, 24];
  const step = niceStep(proved * 1.1, 4);
  const high = Math.max(proved * 1.1, step);
  const x = (d) => n(left + ((W - left - right) * (d - from)) / (to - from));
  const y = (v) => n(H - bottom - ((H - top - bottom) * v) / high);
  let line = `M${x(from)} ${y(HISTORY[0].proved)}`;
  for (const r of HISTORY.slice(1)) line += `H${x(day(r.date))}V${y(r.proved)}`;
  line += `H${x(to)}`;
  const everyDay = Math.max(1, Math.ceil((to - from) / 5));
  let s = "";
  for (let v = 0; v <= high; v += step)
    s +=
      `<path class="rule" d="M${left} ${y(v)}H${W - right}"/>` +
      `<text x="${left - 6}" y="${+y(v) + 4}" class="end">${v}</text>`;
  for (let d = from; d < to - everyDay / 2; d += everyDay)
    s += `<text x="${x(d)}" y="${H - 6}">${dayText(d, to - from > 300)}</text>`;
  s += `<path class="area" d="${line}V${y(0)}H${x(from)}z"/><path class="line" d="${line}"/>`;
  // Labels from the newest back: one that would touch the label after it moves down by a line (two proofs a day
  // apart sit close together; the step to the left of a label is lower, so there is room below).
  let below = -Infinity;
  let labels = "";
  for (const r of HISTORY.toReversed()) {
    if (!r.what) continue;
    const ty = Math.max(+y(r.proved) + 4, below);
    labels = `<text x="${+x(day(r.date)) - 5}" y="${n(ty)}" class="end">${esc(r.what)}</text>` + labels;
    below = ty + 12;
  }
  s += labels;
  s +=
    `<circle cx="${x(to)}" cy="${y(last.proved)}" r="3.5"/><text x="${+x(to) + 6}" y="${+y(last.proved) + 4}" class="now">` +
    `${last.proved}</text>`;
  return (
    `<figure class="lean-graph"><svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Statements proved in Lean: ` +
    HISTORY.map((r) => `${r.proved} on ${dayText(day(r.date), true)}`).join(", ") +
    `">${s}</svg><figcaption class="legend"><a href="/lean/#proved">${fmtN(proved)} of the atlas's ` +
    `${fmtN(LN.summary.statements)} Lean statements are proved</a>.</figcaption></figure>\n`
  );
}
