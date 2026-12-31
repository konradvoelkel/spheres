// Column widths of the tables in `.tablewrap` (layout review 2026-12-16). The browser shares a table's width out by how
// long the cells would be on one line, and cells may break anywhere so that a long URL never widens a table: a column
// of short words beside one of prose then shrank to a few letters ("spaces (integral)" on four lines). Here each
// column gets a minimum width from its own content: a short column what it needs for one line, and the rest of the page's
// width goes where it saves the most lines. The width is written as --cw (rem, style.css) on the cells of the first row that has one in
// every column;
// that is enough, since a column is as wide as the widest minimum in it. Widths are estimates (a system font's real ones
// are not known here), so nothing may depend on them being exact. Pure; web/build.mjs calls fitTables for every page.

const SKIP = /^(?:sr-only|katex-mathml|tx)$/;
const BLOCK = new Set(["br", "p", "div", "li", "ul", "ol", "details", "summary", "pre", "dl", "dt", "dd"]);
const VOID = new Set(["br", "wbr", "img", "hr", "input", "use"]);
const ENT = { amp: "&", lt: "<", gt: ">", quot: '"', nbsp: " ", thinsp: " " };
const decode = (s) =>
  s.replace(/&(#\d+|#x[0-9a-f]+|\w+);/gi, (m, e) =>
    e[0] !== "#" ? (ENT[e] ?? "x") : String.fromCodePoint(/^#x/i.test(e) ? parseInt(e.slice(2), 16) : +e.slice(1)),
  );

/** Roughly how wide a character is in a sans-serif system font, in em; on the generous side. */
function charWidth(c) {
  if (/[ilj.,;:'|!]/.test(c)) return 0.3;
  if (/[\s()[\]/\\\-–ftr]/.test(c)) return 0.4;
  if (/[mwMW⊕⊗→∞%&@—]/.test(c)) return 0.9;
  if (/[A-Z⚂]/.test(c) || c.charCodeAt(0) > 0x2000) return 0.7;
  return 0.6;
}

/** A cell's content as lines of pieces (words, badges, summands), each a width in em, and the widest piece that cannot
 *  break inside (a badge, a formula's summand). */
export function cellLines(html) {
  // a closed <details> shows its summary only
  html = html.replace(/<details\b(?![^>]*\bopen\b)[^>]*>\s*(<summary\b[\s\S]*?<\/summary>)[\s\S]*?<\/details>/g, "$1");
  const lines = [[]];
  const stack = [];
  let word = 0;
  let open = false;
  let solidMax = 0;
  const top = () => stack.at(-1) || { scale: 1, skip: false, solid: false };
  const flush = () => {
    if (open) {
      lines.at(-1).push(word);
      if (top().solid) solidMax = Math.max(solidMax, word);
    }
    word = 0;
    open = false;
  };
  const newline = () => {
    flush();
    if (lines.at(-1).length) lines.push([]);
  };
  for (const [, close, tag, attrs, text] of html.matchAll(/<(\/?)([a-z][a-z0-9]*)\b([^>]*)>|([^<]+)/gi)) {
    if (text !== undefined) {
      const { scale, skip, solid } = top();
      if (skip) continue;
      for (const c of decode(text)) {
        if (/[ \n\t]/.test(c) && !solid) {
          flush();
          continue;
        }
        word += charWidth(c) * scale;
        open = true;
      }
      continue;
    }
    const t = tag.toLowerCase();
    if (close) {
      if (top().ends) flush();
      stack.pop();
      if (BLOCK.has(t)) newline();
      continue;
    }
    if (t === "wbr") {
      if (!top().whole) flush();
      continue;
    }
    if (BLOCK.has(t)) newline();
    if (VOID.has(t)) continue;
    const cls = (/class="([^"]*)"/.exec(attrs)?.[1] || "").split(" ");
    const up = top();
    const frame = { ...up, ends: false };
    if (t === "u" || cls.some((c) => SKIP.test(c))) frame.skip = true;
    if (cls.includes("katex")) {
      frame.scale *= 1.21;
      frame.solid = true;
    }
    if (cls.includes("ss") || t === "sub" || t === "sup") frame.scale *= 0.75;
    if (t === "code") frame.scale *= 1.05;
    if (cls.includes("legend")) frame.scale *= 0.9;
    if (cls.includes("to-row")) frame.scale *= 0.7;
    if (cls.includes("badge") || cls.includes("guess-val")) {
      flush();
      word = 1.3;
      open = true;
      frame.solid = frame.whole = frame.ends = true;
    }
    if (cls.includes("tag")) {
      flush();
      frame.solid = frame.ends = true;
    } // an atlas's name with its sign
    if (cls.includes("sg")) {
      word += 1.9;
      open = true;
    }
    if (t === "summary") {
      word = 1.3;
      open = true;
    }
    stack.push(frame);
  }
  flush();
  return { lines: lines.filter((l) => l.length), solid: solidMax };
}

const SPACE = 0.32;
/** How many lines the pieces take at a width; a piece wider than that (a URL, a Lean name) breaks inside. */
function wrapped(pieces, width) {
  let n = 1;
  let x = 0;
  for (const p of pieces) {
    if (x && x + SPACE + p > width) {
      n++;
      x = 0;
    }
    if (p > width) {
      n += Math.ceil(p / width) - 1;
      x = p % width;
    } else x += (x ? SPACE : 0) + p;
  }
  return n;
}
const onOneLine = (pieces) => pieces.reduce((s, p) => s + p, 0) + SPACE * Math.max(0, pieces.length - 1);
/** The least width at which the pieces fit on at most `n` lines (n > 1) without breaking one. */
export function widthFor(pieces, n) {
  let lo = Math.max(0, ...pieces);
  let hi = Math.max(lo, onOneLine(pieces));
  if (wrapped(pieces, lo) <= n) return lo;
  for (let i = 0; i < 12; i++) {
    const mid = (lo + hi) / 2;
    if (wrapped(pieces, mid) <= n) hi = mid;
    else lo = mid;
  }
  return hi;
}

const SHORT = 13; // em, about 24 letters: a column whose cells are no longer than this keeps each on one line
const WORD = 8; // em: a longer word (a URL, a Lean name) does not set a column's width, it breaks
// em: the widest badge ("citation checked by Claude"), which does not break; in DejaVu Sans it needs this much
const SOLID = 13;
const MORE = 18; // rem: a column with <details>, whose content shows when it is opened
const MIN = 8; // rem: no column with longer cells gets less
// a cell's width in rem for a text width in em, and back: the table's font size and the cell's padding (style.css)
const toRem = (em) => Math.max(2, Math.ceil((em * 0.95 + 1.1) * 4) / 4);
const toEm = (rem) => (rem - 1.1) / 0.95;

const ROW = /<tr\b[^>]*>([\s\S]*?)(?=<\/tr>|<tr\b|<\/tbody>|<\/thead>|$)/g;
const CELL = /<(t[hd])\b([^>]*)>([\s\S]*?)(?=<\/t[hd]>|<t[hd]\b|$)/g;

/** The table's cells by row, each with its column; cells over several columns say nothing about one and are left out. */
function cellsOf(table) {
  const rows = [];
  const busy = []; // busy: how many more rows a rowspan covers, by column
  for (const [, row] of table.matchAll(ROW)) {
    const cells = [];
    let i = 0;
    for (const [, , attrs, html] of row.matchAll(CELL)) {
      while (busy[i] > 0) busy[i++]--;
      const colspan = +(/colspan="(\d+)"/.exec(attrs)?.[1] || 1);
      const rowspan = +(/rowspan="(\d+)"/.exec(attrs)?.[1] || 1);
      if (colspan === 1) cells.push({ col: i, rowspan, ...cellLines(html), more: html.includes("<details") });
      for (let k = 0; k < colspan; k++, i++) if (rowspan > 1) busy[i] = rowspan - 1;
    }
    for (; i < busy.length; i++) if (busy[i] > 0) busy[i]--;
    rows.push(cells);
  }
  return rows;
}

/** The columns' minimum widths in rem (the cell's padding included), for a page whose text is `budget` rem wide. */
export function columnWidths(table, budget, matrix = false) {
  const rows = cellsOf(table);
  const cells = rows.flat();
  const w = Array(Math.max(0, ...cells.map((c) => c.col + 1))).fill(2);
  const long = new Set();
  for (const { col, lines } of cells) if (lines.some((l) => onOneLine(l) > (matrix ? 7 : SHORT))) long.add(col);
  for (const { col, lines, solid, more } of cells) {
    for (const pieces of lines) {
      // a table of values keeps short ones on one line and sets the others on three at most
      const need =
        matrix && onOneLine(pieces) > 7
          ? widthFor(pieces, 3)
          : matrix || !long.has(col)
            ? onOneLine(pieces)
            : Math.max(Math.min(solid, SOLID), Math.min(WORD, Math.max(...pieces)));
      w[col] = Math.max(w[col], toRem(need));
    }
    if (long.has(col) && !matrix) w[col] = Math.max(w[col], more ? MORE : MIN);
  }
  let left = budget - w.reduce((s, x) => s + x, 0);
  // Too much already: the long columns whose widest word set the width give way first; that word breaks.
  while (!matrix && left < 0) {
    const k = [...long].filter((c) => w[c] > MIN).sort((a, b) => w[b] - w[a])[0];
    if (k === undefined) break;
    w[k]--;
    left++;
  }
  // The width that is left, where it makes the table lowest: a row is as high as its highest cell.
  const memo = new Map();
  const height = (c, rem) => {
    const key = `${rem}`;
    if (!memo.has(c)) memo.set(c, new Map());
    const m = memo.get(c);
    if (!m.has(key)) m.set(key, c.lines.reduce((s, p) => s + wrapped(p, toEm(rem)), 0) / c.rowspan);
    return m.get(key);
  };
  while (left > 0 && long.size) {
    let best = null;
    // per row, the highest cell and the highest of the other columns
    const tops = rows.map((r) => {
      let a = 0;
      let b = 0;
      let col = -1;
      for (const c of r) {
        const h = height(c, w[c.col]);
        if (h > a) {
          b = a;
          a = h;
          col = c.col;
        } else if (h > b) b = h;
      }
      return { a, b, col };
    });
    for (const k of long)
      for (let step = 1; step <= Math.min(left, 8); step++) {
        let gain = 0;
        rows.forEach((r, i) => {
          const t = tops[i];
          if (t.col !== k) return;
          const c = r.find((x) => x.col === k);
          gain += t.a - Math.max(t.b, height(c, w[k] + step));
        });
        if (gain > 0 && (!best || gain / step > best.rate)) best = { k, step, rate: gain / step };
      }
    if (!best) break;
    w[best.k] += best.step;
    left -= best.step;
  }
  return w;
}

const LONG = 40; // rows
/** Give every table in a `.tablewrap` its column widths. `budget`: the width of the page's text in rem. */
export function fitTables(html, budget = 69) {
  return html.replace(
    /(<div class="tablewrap(?: [^"]*)?">\s*)(<table\b[^>]*>)([\s\S]*?<\/table>)/g,
    (m, wrap, tag, rest) => {
      const w = columnWidths(rest, budget, /values-matrix/.test(tag));
      // the first row with a cell of its own in every column; under a head with cells over several columns a row of the body
      const rows = [...rest.matchAll(ROW)];
      const row = rows.find(([, cells]) => !/colspan=/.test(cells) && [...cells.matchAll(CELL)].length === w.length);
      if (!row) return m;
      let i = 0;
      const fitted = row[0].replace(
        CELL,
        (c, t, attrs) => `<${t}${attrs} style="--cw:${w[i++]}">${c.slice(t.length + attrs.length + 2)}`,
      );
      const sum = w.reduce((s, x) => s + x, 0);
      // pin: the first column stays in view where the table scrolls; on a phone it is narrowed for that (04-tables.css). No
      // wide one where a cell spans rows, since the first cell of a row below it belongs to another column; under a head of
      // two rows the CSS pins the first cell of the first row only. wide: set smaller on paper
      const pin = w.length > 2 && (w[0] <= 9 || !/<tbody[\s\S]*rowspan=/.test(rest));
      const cls = [pin && "pin", sum > 44 && "wide"].filter(Boolean).join(" ");
      const open = !cls
        ? tag
        : /class="/.test(tag)
          ? tag.replace(/class="([^"]*)"/, `class="$1 ${cls}"`)
          : tag.replace(/^<table/, `<table class="${cls}"`);
      // a long one is laid out only when it comes near the screen (04-tables.css); --rows: its height until then
      const long = rows.length > LONG;
      const box = !long
        ? wrap
        : wrap.replace(
            /class="tablewrap( [^"]*)?"/,
            (_, more = "") => `class="tablewrap long${more}" style="--rows:${rows.length}"`,
          );
      return box + open + rest.slice(0, row.index) + fitted + rest.slice(row.index + row[0].length);
    },
  );
}

/** Give every table without a caption or a name the heading above it as its name (accessibility §Tables): a screen reader
 *  lists the tables of a page by name. A heading without an id gets one. */
export function nameTables(html) {
  let heading = null;
  let made = 0;
  const ids = new Map(); // where a heading without an id starts -> the id it gets
  const named = html.replace(
    /<(h[1-6])\b([^>]*)>|<table\b([^>]*)>(?!\s*<caption)/g,
    (tag, h, headAttrs, tableAttrs, at) => {
      if (h) {
        heading = { at, id: /(?:^|\s)id="([^"]+)"/.exec(headAttrs)?.[1] };
        return tag;
      }
      if (!heading || /\saria-label(ledby)?=/.test(tableAttrs)) return tag;
      if (!heading.id) ids.set(heading.at, (heading.id = `table-heading-${++made}`));
      return `<table${tableAttrs} aria-labelledby="${heading.id}">`;
    },
  );
  let n = 0;
  if (!made) return named;
  // the headings keep their order: count those without an id that got one
  const wanted = [...ids.keys()];
  const starts = [...html.matchAll(/<h[1-6]\b/g)].map((m) => m.index);
  const nth = new Map(wanted.map((at) => [starts.indexOf(at), ids.get(at)]));
  return named.replace(/<h[1-6]\b/g, (tag) => {
    const id = nth.get(n++);
    return id ? `${tag} id="${id}"` : tag;
  });
}
