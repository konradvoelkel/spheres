import { test } from "node:test";
import assert from "node:assert/strict";
import { cellLines, columnWidths, fitTables, nameTables, widthFor } from "../lib/tables.mjs";

const PROSE =
  "the image of the generator under the suspension, as computed by the spectral sequence of the fibration ".repeat(4);
const row = (cells, t = "td") => `<tr>${cells.map((c) => `<${t}>${c}</${t}>`).join("")}</tr>`;
const sum = (w) => w.reduce((s, x) => s + x, 0);

test("a short column keeps its line beside columns of prose", () => {
  // "spaces (integral)" stood on four lines, "Classical, unstable" on fourteen (layout review 2026-12-16)
  const t =
    `<thead>${row(["Bases", "Guess", "Other"], "th")}</thead><tbody>${row(["spaces (integral)", PROSE, PROSE])}` +
    `${row(["field k", PROSE, "—"])}</tbody>`;
  const w = columnWidths(t, 69);
  assert.ok(w[0] >= 8.5 && w[0] <= 12, `Bases: ${w[0]} rem`);
  assert.ok(sum(w) <= 69, `${w}`);
});

test("the space goes to the longer text, and a table never asks for more than the page", () => {
  const w = columnWidths(`<tbody>${row([PROSE, PROSE.slice(0, 120), "yes"])}</tbody>`, 69);
  assert.ok(w[0] > w[1] && w[1] > w[2], `${w}`);
  const url = "https://example.org/a/very/long/path/that/does/not/end/before/the/margin/of/the/page.html";
  assert.ok(sum(columnWidths(`<tbody>${row(Array(6).fill(url))}</tbody>`, 69)) <= 69);
});

test("rows with cells over several rows or columns count for the right column", () => {
  const t =
    `<tbody><tr><th rowspan="2">1</th><td>a</td><td>b</td></tr><tr><td>a group of words</td><td>c</td></tr><tr>` +
    `<td colspan="3">${PROSE}</td></tr></tbody>`;
  const w = columnWidths(t, 69);
  assert.equal(w.length, 3);
  assert.ok(w[1] > w[0] && w[1] > w[2], `${w}`);
});

test("what is not seen takes no width: copy marks, MathML, closed details", () => {
  const width = (h) =>
    cellLines(h)
      .lines.flat()
      .reduce((s, x) => s + x, 0);
  assert.equal(width('S<span class="sr-only">the two sphere</span>'), width("S"));
  assert.equal(width('S<span class="katex-mathml"><math><mi>S</mi></math></span>'), width("S"));
  assert.ok(width(`<details><summary>3 links</summary>${PROSE}</details>`) < 8);
});

test("a break starts a line, and a formula breaks at its summands only", () => {
  assert.equal(cellLines("one<br>two").lines.length, 2);
  const f = '<span class="katex ktx"><span class="kb">Z/8 ⊕ </span><wbr><span class="kb">Z/2</span></span>';
  const {
    lines: [pieces],
    solid,
  } = cellLines(f);
  assert.equal(pieces.length, 2);
  assert.ok(widthFor(pieces, 2) < pieces[0] + pieces[1]);
  assert.equal(solid, Math.max(...pieces));
});

test("fitTables writes the widths on the first row only, and leaves other tables alone", () => {
  const body = `<thead>${row(["k", "Value", "Note"], "th")}</thead><tbody>${row(["1", "ℤ/2", PROSE])}</tbody></table>`;
  const h = fitTables(`<div class="tablewrap"><table class="groups">${body}</div>`);
  assert.equal((h.match(/--cw:/g) || []).length, 3);
  assert.match(h, /<table class="groups pin( wide)?">/);
  assert.equal(
    h.replace(/ style="--cw:[\d.]+"/g, "").replace(/ pin( wide)?">/, '">'),
    `<div class="tablewrap"><table class="groups">${body}</div>`,
  );
  assert.equal(fitTables(`<table class="grid">${body}`), `<table class="grid">${body}`);
});

test("fitTables: a wrapper with a second class, and a head whose cells span columns", () => {
  const body = `<thead>${row(["Paper", "Value", "Note"], "th")}</thead><tbody>${row(["Mahowald", "ℤ/2", PROSE])}</tbody></table>`;
  assert.equal((fitTables(`<div class="tablewrap corr-entries"><table>${body}</div>`).match(/--cw:/g) || []).length, 3);
  const spans =
    '<thead><tr><th rowspan="2">Stem</th><th colspan="2">8 cores</th></tr><tr><th>Time</th><th>RAM (CPU)</th></tr></thead>' +
    `<tbody>${row(["12", "3.4 s", "1.0 GB"])}</tbody></table>`;
  const h = fitTables(`<div class="tablewrap"><table>${spans}</div>`);
  assert.match(h, /<td style="--cw:[\d.]+">12<\/td><td style="--cw:[\d.]+">3.4 s</);
  assert.equal((h.match(/--cw:/g) || []).length, 3);
  // the head spans rows, the body does not: the first column is pinned (the CSS takes the head's first row only)
  assert.match(h, /<table class="pin">/);
});

test("fitTables: no wide first column is pinned where a cell of the body spans rows", () => {
  const body =
    `<thead>${row(["Work and its title in words", "Value", "Note"], "th")}</thead><tbody>` +
    `<tr><th rowspan="2">${PROSE}</th><td>1</td><td>2</td></tr><tr><td>3</td><td>4</td></tr></tbody></table>`;
  assert.doesNotMatch(fitTables(`<div class="tablewrap"><table>${body}</div>`), /pin/);
});

test("a table is named by the heading above it, unless it has a name", () => {
  const html =
    '<h2 id="a">A</h2><table class="x"><tr></tr></table><h3>B</h3><h3 class="c">C</h3><table><tr></tr></table><table></table>' +
    '<table><caption>own</caption></table><table aria-label="own"></table>';
  assert.equal(
    nameTables(html),
    '<h2 id="a">A</h2><table class="x" aria-labelledby="a"><tr></tr></table><h3>B</h3><h3 id="table-heading-1" class="c">C</h3>' +
      '<table aria-labelledby="table-heading-1"><tr></tr></table><table aria-labelledby="table-heading-1"></table>' +
      '<table><caption>own</caption></table><table aria-label="own"></table>',
  );
  assert.equal(nameTables("<table></table>"), "<table></table>");
});
