// The grid as a map (Konrad, 2026-12-06 and 2026-12-07: zoom and pan instead of scrollbars), after the map of assess
// (web/karte.js there): the table is one world, moved by a CSS transform; drag, pinch, Ctrl + wheel and keys move and
// zoom it. Row and column numbers stay at the edges as rulers. Zoomed far out, the cells turn into marks coloured by
// status (class .far), so the shape of an atlas shows: the stable range, the zeros, the open cells.
// The table stays a table (screen readers, the tests, printing): only its position on screen changes.

import { listenToKeys, listenToPointers, listenToScrolling, listenToWheel } from "./gridmap-input.js";

export const MAX_Z = 2;
const ZOOM_STEP = 1.5; // of the buttons and of the keys + and −
export const FAR = 0.5; // below this zoom the cells show marks instead of groups

export const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

/** Keep the world in the view: a world smaller than the view sits at its top left edge, a larger one cannot be pulled
 *  away from the edges. `v` the view's size, `w` the world's size at zoom 1, `off` how far a ruler wider than the
 *  table's own header reaches over the world (zoomed out), so that the first row and column stay visible. */
export function clampPan(t, v, w, z, off = 0) {
  const span = w * z;
  return span + off <= v ? off : clamp(t, v - span, off);
}

/** The smallest zoom: the whole world fits in the view (never above 1). */
export const fitZoom = (vw, vh, w, h) => Math.min(1, vw / w, vh / h);

/** Zoom by factor f about the view point (px, py); returns the new {z, tx, ty}. */
export function zoomAbout(v, f, px, py, minZ, maxZ = MAX_Z) {
  const z = clamp(v.z * f, minZ, maxZ);
  return { z, tx: px - ((px - v.tx) * z) / v.z, ty: py - ((py - v.ty) * z) / v.z };
}

/** The zoom that the stripes and the frame of the marks are drawn for (`--z`, 12-grid-map.css): the nearest power of 2.
 *  The browser computes the style of every element in the grid anew when it changes, 0.3 s for the unstable groups, so
 *  it must not follow each frame of a zoom. */
export const markZoom = (z) => 2 ** Math.round(Math.log2(z));

/** Show every n-th ruler label so that labels at least `min` px apart stay legible. */
export const rulerStep = (gap, z, min) => Math.max(1, Math.ceil(min / Math.max(gap * z, 0.001)));

/** An element with class and text, hidden from screen readers where it only repeats the table. */
function make(tag, cls, text = "", decorative = false) {
  const e = document.createElement(tag);
  e.className = cls;
  e.textContent = text;
  if (decorative) e.setAttribute("aria-hidden", "true");
  return e;
}

/** The column numbers along the top, or the row numbers down the left side, kept in view while the grid moves. */
class Ruler {
  labels = [];

  constructor(cls, { axis, size, minGap, fromEnd = false }) {
    this.el = make("div", cls, "", true);
    Object.assign(this, { axis, size, minGap, fromEnd });
  }

  /** cells: [{at, size, text, selected}] along the axis, at zoom 1. */
  set(cells) {
    this.labels = cells.map((c) => ({ ...c, el: make("span", c.selected ? "selected" : "", c.text) }));
    this.el.replaceChildren(...this.labels.map((l) => l.el));
  }

  /** shift and zoom of the world, and its length at zoom 1 */
  draw(shift, z, length) {
    const n = this.labels.length;
    const step = rulerStep(length / n, z, this.minGap);
    this.labels.forEach(({ el, at, size, selected }, i) => {
      // rows are counted from the bottom one: the smallest index always shows
      const shown = selected || (this.fromEnd ? n - 1 - i : i) % step === 0;
      el.style.display = shown ? "" : "none";
      if (!shown) return;
      el.style.transform = `translate${this.axis}(${shift + at * z}px)`;
      el.style[this.size] = size * z + "px";
    });
  }
}

/** The marks of the zoomed-out grid (12-grid-map.css): words, the cells that carry one, what its swatch is made of. */
const KEY = [
  { words: "proved in Lean", cells: ".lean", cls: "lean" },
  {
    words: "whole group",
    cells: '[data-status="proved"]:not(.partial, .gap, .lean, [data-origin="rule_vanishing"])',
    data: { status: "proved" },
  },
  { words: "only a part of the group", cells: ".partial, .gap", cls: "partial" },
  {
    words: "zero by a vanishing range",
    cells: '[data-origin="rule_vanishing"]:not(.lean)',
    data: { origin: "rule_vanishing" },
  },
  ...["announced", "conditional", "conjecture"].map((status) => ({
    words: status,
    cells: `[data-status="${status}"]`,
    data: { status },
  })),
  { words: "open", cells: '[data-status="open_unknown"]', data: { status: "open_unknown" } },
  { words: "nothing, or only a rational value", cells: ".linkonly, .nothing" },
];

const ROW_RULER_W = 28; // the least size of the rulers, in px
const COL_RULER_H = 18;

/** The position {z, tx, ty} of the table in its box, and what is drawn from it. */
class GridMap {
  view = { z: 1, tx: 0, ty: 0 };
  // Measured after each render and on resize only: measuring on every pointer or wheel event would force layout.
  world = { w: 1, h: 1 };
  box = { w: 1, h: 1 };
  head = { w: 0, h: 0 }; // the table's own header column and row
  minZ = 0.05;
  #reduced = matchMedia("(prefers-reduced-motion: reduce)").matches;
  #planned = 0;
  #flight = 0;
  #drawnZ = null;
  #marksFor = null;
  #started = false;
  #home = null; // the view it started with
  #path = []; // the two ends of a flight
  #owed = { x: 0, y: 0 }; // how far the reader moved past the edge while the next part of the grid was loading
  /** Draws the next part of a large grid, and says whether there was any, at once or as a promise (set by the explorer). */
  grow = () => false;
  /** Is all of the grid drawn? (set by the explorer) */
  whole = () => true;

  constructor(wrap, table, cover) {
    Object.assign(this, { wrap, table, cover });
    this.cols = new Ruler("map-cols", { axis: "X", size: "width", minGap: 26 });
    this.rows = new Ruler("map-rows", { axis: "Y", size: "height", minGap: 16, fromEnd: true });
    this.corner = make("div", "map-corner", "", true);
    // The caption (what the axes are, the base, the link to the conventions) under the map, not inside the moving
    // world; the table keeps it for screen readers.
    this.caption = make("p", "legend map-caption", "", true);
    wrap.append(this.cols.el, this.rows.el, this.corner);
    // what the marks mean, shown while the cells are marks
    this.key = make("p", "legend map-key");
    // how to move the map: in the visible hint, which the region names as its description (Modern Web Guidance,
    // accessibility §3: a name names, it does not instruct)
    const how = hint();
    how.id = `map-hint-${++hints}`;
    wrap.setAttribute("aria-describedby", how.id);
    // the buttons stand under the map: inside it they covered cells (G₂ in the degrees 12 to 15, S¹ on a phone)
    wrap.after(this.#tools(), this.key, this.caption, how);
  }

  #tools() {
    const button = (label, title, act) => {
      const b = make("button", "", label);
      b.type = "button";
      b.title = title;
      b.setAttribute("aria-label", title);
      b.addEventListener("click", (e) => {
        e.stopPropagation();
        act();
      });
      return b;
    };
    const tools = make("div", "map-tools");
    tools.append(
      button("+", "Zoom in", () => this.zoomIn()),
      button("−", "Zoom out", () => this.zoomIn(-1)),
      button("Whole grid", "Show the whole grid", () => this.showWhole()),
      button("Start", "Back to the start: the smallest spheres and stems", () => this.flyTo(this.start())),
    );
    return tools;
  }

  /** After the table was rendered anew: measure again, keep the view (the start view the first time). */
  refresh() {
    this.measure();
    if (!this.#started) this.view = this.#home = this.start();
    this.#started = true;
    this.#fillKey();
    this.draw();
  }

  /** The table changed its size by itself: a font that arrived after the first measuring makes the rows higher. */
  resized() {
    const { table, world, view } = this;
    if (!this.#started || !table.offsetHeight) return;
    if (table.offsetWidth === world.w && table.offsetHeight === world.h) return;
    const unmoved = ["z", "tx", "ty"].every((k) => view[k] === this.#home[k]);
    if (!unmoved) return this.grown();
    this.measure();
    this.view = this.#home = this.start();
    this.draw();
  }

  /** After rows at the top and columns at the right were added: what is in the middle of the view stays there. */
  grown() {
    const middle = (ruler, at) => ruler.labels.find((l) => l.at + l.size > at) ?? ruler.labels.at(-1);
    const { z, tx, ty } = this.view;
    const col = middle(this.cols, (this.box.w / 2 - tx) / z);
    const row = middle(this.rows, (this.box.h / 2 - ty) / z);
    this.measure();
    const shift = (ruler, l) => (l ? l.at - (ruler.labels.find((m) => m.text === l.text)?.at ?? l.at) : 0);
    const [dx, dy] = [shift(this.cols, col), shift(this.rows, row)];
    const { x, y } = this.#owed;
    this.#owed = { x: 0, y: 0 };
    const moved = (v) => ({ z: v.z, tx: v.tx + dx * v.z + x, ty: v.ty + dy * v.z + y });
    this.view = moved(this.view);
    this.#path = this.#path.map(moved); // a flight goes on over the larger grid
    this.#fillKey();
    this.draw();
  }

  /** A view past the top or right edge of a grid that is not drawn whole draws the rest; the view, moved with it. */
  #growFor(view) {
    const { z, tx, ty } = view;
    const past = ty > 0 || tx + this.world.w * z < this.box.w;
    const old = this.view;
    const drawn = past && this.grow();
    if (drawn instanceof Promise) {
      const kept = this.clamped(view);
      this.#owed.x += Math.min(0, tx - kept.tx);
      this.#owed.y += Math.max(0, ty - kept.ty);
    }
    if (drawn !== true) return view;
    const k = z / old.z;
    return { z, tx: tx + (this.view.tx - old.tx) * k, ty: ty + (this.view.ty - old.ty) * k };
  }

  /** The key names the marks this grid has, in the order of KEY. */
  #fillKey() {
    const cells = [...this.table.querySelectorAll(".cell")];
    const found = KEY.filter(({ cells: selector }) => cells.some((c) => c.matches(selector)));
    this.key.replaceChildren(
      ...found.map(({ words, cls, data }) => {
        const item = make("span", "map-key-item", words);
        const swatch = make("span", `cell ${cls || ""}`, "", true);
        Object.assign(swatch.dataset, data);
        item.prepend(swatch);
        return item;
      }),
    );
  }

  measure() {
    const { table, wrap } = this;
    const headRow = table.tHead?.rows[0];
    const bodyRows = [...(table.tBodies[0]?.rows ?? [])];
    const label = (cell) => ({
      text: cell?.textContent || "",
      selected: cell?.classList.contains("selected"),
    });
    this.world = { w: table.offsetWidth, h: table.offsetHeight };
    this.head = { w: headRow?.cells[0]?.offsetWidth || 0, h: headRow?.offsetHeight || 0 };
    const columns = [...(headRow?.cells ?? [])].slice(1);
    this.cols.set(columns.map((c) => ({ at: c.offsetLeft, size: c.offsetWidth, ...label(c) })));
    this.rows.set(bodyRows.map((r) => ({ at: r.offsetTop, size: r.offsetHeight, ...label(r.cells[0]) })));
    this.rows.el.hidden = !this.rows.labels.some((l) => l.text);
    this.corner.textContent = headRow?.cells[0]?.textContent || "";
    this.caption.replaceChildren(...(table.caption?.cloneNode(true).childNodes ?? []));
    for (const a of this.caption.querySelectorAll("a")) a.tabIndex = -1;
    // The box: as high as the grid, at most three quarters of the window (the page around it must stay reachable).
    const height = Math.max(Math.min(this.world.h + 2, Math.round(innerHeight * 0.75)), 12 * 16);
    wrap.style.height = height + "px";
    this.box = { w: wrap.clientWidth, h: wrap.clientHeight };
    this.minZ = fitZoom(this.box.w - ROW_RULER_W, this.box.h - COL_RULER_H, this.world.w, this.world.h);
    this.#drawnZ = null;
  }

  /** The view kept inside the world. The rulers reach beyond the table's own header row and column when zoomed out. */
  clamped({ z, tx, ty }) {
    const { world, box, head } = this;
    const zoom = clamp(z, this.minZ, MAX_Z);
    const offX = this.rows.el.hidden ? 0 : Math.max(0, ROW_RULER_W - head.w * zoom);
    const offY = Math.max(0, COL_RULER_H - head.h * zoom);
    return {
      z: zoom,
      tx: clampPan(tx, box.w, world.w, zoom, offX),
      ty: clampPan(ty, box.h, world.h, zoom, offY),
    };
  }

  /** Draw now. */
  draw() {
    cancelAnimationFrame(this.#planned);
    this.#planned = 0;
    this.view = this.clamped(this.view);
    const { z, tx, ty } = this.view;
    const { world, head, corner } = this;
    this.table.style.transform = `translate(${tx}px, ${ty}px) scale(${z})`;
    corner.style.width = Math.max(head.w * z, this.rows.el.hidden ? 0 : ROW_RULER_W) + "px";
    corner.style.height = Math.max(head.h * z, COL_RULER_H) + "px";
    this.rows.el.style.width = corner.style.width;
    this.cols.el.style.height = corner.style.height;
    this.cols.draw(tx, z, world.w);
    this.rows.draw(ty, z, world.h);
    if (z === this.#drawnZ) return;
    this.#drawnZ = z;
    const far = z < FAR;
    this.wrap.classList.toggle("far", far);
    this.key.hidden = !far;
    if (!far || markZoom(z) === this.#marksFor) return;
    this.#marksFor = markZoom(z);
    this.wrap.style.setProperty("--z", String(this.#marksFor));
  }

  /** Go to a view with the next frame; true if it is another one. */
  moveTo(view) {
    this.stop();
    const { z, tx, ty } = this.view;
    this.view = this.clamped(this.#growFor(view));
    this.#planned ||= requestAnimationFrame(() => this.draw());
    return this.view.z !== z || this.view.tx !== tx || this.view.ty !== ty;
  }

  panBy(dx, dy) {
    const { z, tx, ty } = this.view;
    return this.moveTo({ z, tx: tx + dx, ty: ty + dy });
  }

  /** Does a swipe move the map? Not one up or down at that edge of the grid: it scrolls the page, as the wheel does. */
  takes(dx, dy) {
    if (Math.abs(dx) > Math.abs(dy)) return true;
    const { z, tx, ty } = this.view;
    return this.clamped({ z, tx, ty: ty + dy }).ty !== ty || (dy > 0 && !this.whole());
  }

  /** The view zoomed by factor f about a point of the box. */
  zoomed(f, { x, y }, view = this.view) {
    return this.clamped(this.#growFor(zoomAbout(view, f, x, y, this.minZ)));
  }

  zoomIn(steps = 1) {
    this.moveTo(this.zoomed(ZOOM_STEP ** steps, { x: this.box.w / 2, y: this.box.h / 2 }));
  }

  /** End a flight where it is. */
  stop() {
    cancelAnimationFrame(this.#flight);
  }

  flyTo(to) {
    this.stop();
    this.#owed = { x: 0, y: 0 };
    if (this.#reduced) {
      this.view = { ...to };
      this.draw();
      return;
    }
    this.#path = [this.view, to];
    const began = performance.now();
    const step = (now) => {
      const t = Math.min(1, (now - began) / 300);
      const eased = t < 0.5 ? 2 * t * t : 1 - (-2 * t + 2) ** 2 / 2;
      const [from, to] = this.#path;
      const mix = (k) => from[k] + (to[k] - from[k]) * eased;
      this.view = { z: mix("z"), tx: mix("tx"), ty: mix("ty") };
      this.draw();
      if (t < 1) this.#flight = requestAnimationFrame(step);
    };
    this.#flight = requestAnimationFrame(step);
  }

  async showWhole() {
    while (await this.grow());
    this.flyTo(this.clamped({ z: this.minZ, tx: Infinity, ty: Infinity }));
  }

  /** The start: zoom 1 with the start cell (web/site/explorer.mjs, data-start: π_n(S^n) of the smallest sphere, or stem
   *  0) in the middle of the view; without one the bottom left, where the rows and columns begin (rows run top-down). */
  start() {
    const { world, box } = this;
    const td = this.table.querySelector("td[data-start]");
    if (!td) return this.clamped({ z: 1, tx: Infinity, ty: box.h - world.h });
    return this.#centred(td, 1, box.w);
  }

  /** The view at zoom z with a cell in the middle of what the rulers leave free of the box, up to `right`. */
  #centred(td, z, right) {
    const { head, box } = this;
    const [left, top] = [head.w * z, head.h * z];
    const tx = left + (right - left) / 2 - (td.offsetLeft + td.offsetWidth / 2) * z;
    const ty = top + (box.h - top) / 2 - (td.offsetTop + td.offsetHeight / 2) * z;
    return this.clamped({ z, tx, ty });
  }

  /** Bring a cell into view, at a readable zoom; only if it is not in view already. */
  show(td, smooth = true) {
    if (!td) return;
    const { view, head, box } = this;
    const z = Math.max(view.z, 0.8);
    const [left, top] = [head.w * z, head.h * z]; // the rulers cover the left and top edges
    const right = this.#freeWidth(left);
    // offsets relative to the table (a cell's offsetParent)
    const width = td.offsetWidth * z;
    const [x, y] = [view.tx + td.offsetLeft * view.z, view.ty + td.offsetTop * view.z];
    const inView = x >= left && y >= top && x + width <= right && y + td.offsetHeight * z <= box.h;
    if (view.z === z && inView) return;
    let to = this.#centred(td, z, right);
    // a cell wider than the free part starts right of the row numbers
    if (width > right - left) to = this.clamped({ ...to, tx: left + 4 - td.offsetLeft * z });
    if (smooth) this.flyTo(to);
    else {
      this.stop();
      this.view = to;
      this.draw();
    }
  }

  /** Up to the drawer where it lies over the map. */
  #freeWidth(left) {
    if (!this.cover || this.cover.hidden) return this.box.w;
    const c = this.cover.getBoundingClientRect();
    const b = this.wrap.getBoundingClientRect();
    const over = c.left > b.left + left + 48 && c.left < b.right && c.bottom > b.top && c.top < b.bottom;
    return over ? c.left - b.left : this.box.w;
  }
}

let hints = 0;
function hint() {
  const text = matchMedia("(pointer: coarse)").matches
    ? "Drag to move the grid, pinch to zoom; “Whole grid” shows it all."
    : "Drag to move the grid, Ctrl + wheel (or pinch on a trackpad) to zoom, double-click to zoom in; “Whole grid” " +
      "shows it all. With the grid focused: arrow keys, + and −, 0.";
  return make("p", "legend map-hint", text);
}

/** `cover`: an element that may lie over the map's right part (the drawer); a cell brought into view avoids it. */
export function mountMap(wrap, table, cover = null) {
  wrap.classList.add("map");
  wrap.tabIndex = 0;
  wrap.setAttribute("role", "region");
  wrap.setAttribute("aria-label", "Grid map");
  const map = new GridMap(wrap, table, cover);
  listenToPointers(map);
  listenToWheel(map);
  listenToKeys(map);
  listenToScrolling(map);
  addEventListener("resize", () => {
    map.measure();
    map.draw();
  });
  new ResizeObserver(() => map.resized()).observe(table);
  return map;
}
