// The grid as a map (Konrad, 2026-12-06 and 2026-12-07: zoom and pan instead of scrollbars), after the map of assess
// (web/karte.js there): the table is one world, moved by a CSS transform; drag, pinch, Ctrl + wheel and keys move and
// zoom it. Row and column numbers stay at the edges as rulers. Zoomed far out, the cells turn into marks coloured by
// status (class .far), so the shape of an atlas shows: the stable range, the zeros, the open cells.
// The table stays a table (screen readers, the tests, printing): only its position on screen changes.

export const MAX_Z = 2;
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

/** Show every n-th ruler label so that labels at least `min` px apart stay legible. */
export const rulerStep = (gap, z, min) => Math.max(1, Math.ceil(min / Math.max(gap * z, 0.001)));

/** `cover`: an element that may lie over the map's right part (the drawer); a cell brought into view avoids it. */
export function mountMap(wrap, table, cover = null) {
  const reduced = matchMedia("(prefers-reduced-motion: reduce)").matches;
  wrap.classList.add("map");
  wrap.tabIndex = 0;
  wrap.setAttribute("role", "region");
  wrap.setAttribute(
    "aria-label",
    "Grid map. Drag to move, pinch or Ctrl and the mouse wheel to zoom; with the keyboard, arrow keys move, plus " +
      "and minus zoom, 0 shows the whole grid.",
  );
  const el = (tag, cls, html = "") => {
    const e = document.createElement(tag);
    e.className = cls;
    e.innerHTML = html;
    return e;
  };
  const cols = el("div", "map-cols");
  const rows = el("div", "map-rows");
  const corner = el("div", "map-corner");
  cols.setAttribute("aria-hidden", "true");
  rows.setAttribute("aria-hidden", "true");
  corner.setAttribute("aria-hidden", "true");
  const tools = el("div", "map-tools");
  const btn = (label, title, fn) => {
    const b = el("button", "", label);
    b.type = "button";
    b.title = title;
    b.setAttribute("aria-label", title);
    b.addEventListener("click", (e) => {
      e.stopPropagation();
      fn();
    });
    tools.append(b);
    return b;
  };
  btn("+", "Zoom in", () => zoomBy(1.5));
  btn("−", "Zoom out", () => zoomBy(1 / 1.5));
  btn("Whole grid", "Show the whole grid", () => fly(whole()));
  btn("Start", "Back to the start: the smallest spheres and stems", () => fly(start()));
  wrap.append(cols, rows, corner, tools);
  const coarse = matchMedia("(pointer: coarse)").matches;
  const hint = el(
    "p",
    "legend map-hint",
    coarse
      ? "Drag to move the grid, pinch to zoom; “Whole grid” shows it all."
      : "Drag to move the grid, Ctrl + wheel (or pinch on a trackpad) to zoom, double-click to zoom in; “Whole " +
          "grid” shows it all. With the grid focused: arrow keys, + and −, 0.",
  );
  // The caption (what the axes are, the base, the link to the conventions) under the map, not inside the moving world;
  // the table keeps it for screen readers.
  const capOut = el("p", "legend map-caption");
  capOut.setAttribute("aria-hidden", "true");
  wrap.after(capOut, hint);

  // Sizes measured after each render and on resize only: measuring on every pointer or wheel event would force layout.
  let W = 1,
    H = 1,
    vw = 1,
    vh = 1,
    minZ = 0.05;
  let colPos = [],
    rowPos = [],
    headH = 0,
    headW = 0;
  let v = { z: 1, tx: 0, ty: 0 };
  let planned = 0;
  let drawnZ = null;

  function measure() {
    W = table.offsetWidth;
    H = table.offsetHeight;
    const head = table.tHead?.rows[0];
    headH = head ? head.offsetHeight : 0;
    headW = head?.cells[0]?.offsetWidth || 0;
    colPos = head
      ? [...head.cells]
          .slice(1)
          .map((c) => ({ x: c.offsetLeft, w: c.offsetWidth, t: c.textContent, sel: c.classList.contains("selected") }))
      : [];
    const body = table.tBodies[0];
    rowPos = body
      ? [...body.rows].map((r) => ({
          y: r.offsetTop,
          h: r.offsetHeight,
          t: r.cells[0]?.textContent || "",
          sel: r.cells[0]?.classList.contains("selected"),
        }))
      : [];
    // The view: as high as the grid, at most three quarters of the window (the page around it must stay reachable).
    const want = Math.max(Math.min(H + 2, Math.round(innerHeight * 0.75)), 12 * 16);
    wrap.style.height = want + "px";
    vw = wrap.clientWidth;
    vh = wrap.clientHeight;
    minZ = Math.min(fitZoom(vw - 28, vh - 18, W, H), 1);
    corner.textContent = table.tHead?.rows[0]?.cells[0]?.textContent || "";
    capOut.replaceChildren(...(table.caption ? [...table.caption.cloneNode(true).childNodes] : []));
    capOut.querySelectorAll("a").forEach((a) => {
      a.tabIndex = -1;
    });
    cols.replaceChildren(
      ...colPos.map((c) => {
        const s = el("span", c.sel ? "selected" : "");
        s.textContent = c.t;
        c.el = s;
        return s;
      }),
    );
    rows.replaceChildren(
      ...rowPos.map((r) => {
        const s = el("span", r.sel ? "selected" : "");
        s.textContent = r.t;
        r.el = s;
        return s;
      }),
    );
    rows.hidden = !rowPos.some((r) => r.t);
    drawnZ = null;
  }

  // how far the rulers reach beyond the table's own header row and column at zoom z
  const offX = (z) => (rows.hidden ? 0 : Math.max(0, 28 - headW * z));
  const offY = (z) => Math.max(0, 18 - headH * z);
  function apply(now = false) {
    v.z = clamp(v.z, minZ, MAX_Z);
    v.tx = clampPan(v.tx, vw, W, v.z, offX(v.z));
    v.ty = clampPan(v.ty, vh, H, v.z, offY(v.z));
    if (now) {
      cancelAnimationFrame(planned);
      draw();
    } else if (!planned) planned = requestAnimationFrame(draw);
  }

  function draw() {
    planned = 0;
    const { z, tx, ty } = v;
    table.style.transform = `translate(${tx}px, ${ty}px) scale(${z})`;
    // the rulers: the column numbers along the top, the row numbers down the left side
    const hh = Math.max(headH * z, 18);
    cols.style.height = hh + "px";
    corner.style.width = Math.max(headW * z, rows.hidden ? 0 : 28) + "px";
    corner.style.height = hh + "px";
    rows.style.width = corner.style.width;
    const cs = rulerStep(colPos.length ? W / colPos.length : 40, z, 26);
    colPos.forEach((c, i) => {
      const show = c.sel || i % cs === 0;
      c.el.style.display = show ? "" : "none";
      if (show) {
        c.el.style.transform = `translateX(${tx + c.x * z}px)`;
        c.el.style.width = c.w * z + "px";
      }
    });
    const rs = rulerStep(rowPos.length ? H / rowPos.length : 30, z, 16);
    const n = rowPos.length;
    rowPos.forEach((r, i) => {
      const show = r.sel || (n - 1 - i) % rs === 0; // counted from the bottom row: the smallest index always shows
      r.el.style.display = show ? "" : "none";
      if (show) {
        r.el.style.transform = `translateY(${ty + r.y * z}px)`;
        r.el.style.height = r.h * z + "px";
      }
    });
    if (z !== drawnZ) {
      drawnZ = z;
      wrap.classList.toggle("far", z < FAR);
      wrap.style.setProperty("--z", String(z));
    }
  }

  let flight = 0;
  function fly(to) {
    cancelAnimationFrame(flight);
    if (reduced) {
      v = { ...to };
      apply(true);
      return;
    }
    const from = { ...v };
    const t0 = performance.now();
    const step = (now) => {
      const t = Math.min(1, (now - t0) / 300);
      const e = t < 0.5 ? 2 * t * t : 1 - (-2 * t + 2) ** 2 / 2;
      v = { z: from.z + (to.z - from.z) * e, tx: from.tx + (to.tx - from.tx) * e, ty: from.ty + (to.ty - from.ty) * e };
      apply(true);
      if (t < 1) flight = requestAnimationFrame(step);
    };
    flight = requestAnimationFrame(step);
  }

  const whole = () => ({ z: minZ, tx: offX(minZ), ty: offY(minZ) });
  // The start: zoom 1 with the start cell (web/site/explorer.mjs, data-start: π_n(S^n) of the smallest sphere, or stem 0) in the
  // middle of the view; without one the bottom left, where the rows and columns begin (rows run top-down).
  function start() {
    const td = table.querySelector("td[data-start]");
    if (!td) return { z: 1, tx: offX(1), ty: clampPan(vh - H, vh, H, 1, offY(1)) };
    const rx = headW,
      ry = headH;
    const to = {
      z: 1,
      tx: rx + (vw - rx) / 2 - (td.offsetLeft + td.offsetWidth / 2),
      ty: ry + (vh - ry) / 2 - (td.offsetTop + td.offsetHeight / 2),
    };
    return { z: 1, tx: clampPan(to.tx, vw, W, 1, offX(1)), ty: clampPan(to.ty, vh, H, 1, offY(1)) };
  }
  function zoomBy(f, px = vw / 2, py = vh / 2) {
    cancelAnimationFrame(flight);
    v = zoomAbout(v, f, px, py, minZ);
    apply();
  }

  /** Bring a cell into view, at a readable zoom; only if it is not in view already. */
  function show(td, smooth = true) {
    if (!td) return;
    // offsets relative to the table (a cell's offsetParent)
    const x = td.offsetLeft,
      y = td.offsetTop,
      w = td.offsetWidth,
      h = td.offsetHeight;
    const z = Math.max(v.z, 0.8);
    const rx = headW * z,
      ry = headH * z; // the rulers cover the left and top edges
    // the free width: up to the drawer where it lies over the map
    let fw = vw;
    if (cover && !cover.hidden) {
      const c = cover.getBoundingClientRect(),
        b = wrap.getBoundingClientRect();
      if (c.left > b.left + rx + 48 && c.left < b.right && c.bottom > b.top && c.top < b.bottom) fw = c.left - b.left;
    }
    const sx = v.tx + x * v.z,
      sy = v.ty + y * v.z;
    if (v.z >= 0.8 && sx >= rx && sy >= ry && sx + w * v.z <= fw && sy + h * v.z <= vh) return;
    // centred in the free part; a cell wider than it starts right of the row numbers
    const tx = w * z <= fw - rx ? rx + (fw - rx) / 2 - (x + w / 2) * z : rx + 4 - x * z;
    const to = { z, tx, ty: ry + (vh - ry) / 2 - (y + h / 2) * z };
    to.tx = clampPan(to.tx, vw, W, z, offX(z));
    to.ty = clampPan(to.ty, vh, H, z, offY(z));
    if (smooth) fly(to);
    else {
      cancelAnimationFrame(flight);
      v = to;
      apply(true);
    }
  }

  // ---- input: drag, pinch, wheel, double click, keys ----
  const pointers = new Map();
  let moved = false,
    startPt = null,
    last = null;
  const pair = () => {
    const [a, b] = [...pointers.values()];
    return { d: Math.hypot(a.x - b.x, a.y - b.y), x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 };
  };
  let box = wrap.getBoundingClientRect();
  wrap.addEventListener("pointerdown", (e) => {
    moved = false; // a click after a drag that ended elsewhere must not be swallowed
    if (e.button !== 0 || e.target.closest(".map-tools")) return;
    cancelAnimationFrame(flight);
    box = wrap.getBoundingClientRect();
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (pointers.size === 1) {
      moved = false;
      startPt = { x: e.clientX, y: e.clientY };
    }
    if (pointers.size === 2) last = pair();
  });
  window.addEventListener("pointermove", (e) => {
    const p = pointers.get(e.pointerId);
    if (!p) return;
    if (pointers.size === 1) {
      if (!moved && Math.hypot(e.clientX - startPt.x, e.clientY - startPt.y) < 6) return;
      if (!moved) {
        moved = true;
        wrap.classList.add("dragging");
      }
      v.tx += e.clientX - p.x;
      v.ty += e.clientY - p.y;
      p.x = e.clientX;
      p.y = e.clientY;
      apply();
    } else if (pointers.size === 2) {
      p.x = e.clientX;
      p.y = e.clientY;
      const n = pair();
      moved = true;
      v.tx += n.x - last.x;
      v.ty += n.y - last.y;
      v = zoomAbout(v, n.d / last.d, n.x - box.left, n.y - box.top, minZ);
      apply();
      last = n;
    }
  });
  const up = (e) => {
    pointers.delete(e.pointerId);
    if (pointers.size === 1) {
      const [q] = pointers.values();
      startPt = { ...q };
    }
    if (!pointers.size) wrap.classList.remove("dragging");
  };
  window.addEventListener("pointerup", up);
  window.addEventListener("pointercancel", up);
  wrap.addEventListener("dragstart", (e) => e.preventDefault());
  // A drag is not a click: the cell under the pointer does not open.
  wrap.addEventListener(
    "click",
    (e) => {
      if (moved && !e.target.closest(".map-tools")) {
        e.preventDefault();
        e.stopPropagation();
        moved = false;
      }
    },
    true,
  );

  wrap.addEventListener(
    "wheel",
    (e) => {
      const f = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? vh : 1;
      box = wrap.getBoundingClientRect();
      if (e.ctrlKey || e.metaKey) {
        // Ctrl + wheel, and the pinch of a trackpad (which the browser sends as Ctrl + wheel), zoom about the pointer
        e.preventDefault();
        zoomBy(
          Math.exp(-e.deltaY * f * (e.ctrlKey && Math.abs(e.deltaY) < 50 ? 0.01 : 0.0025)),
          e.clientX - box.left,
          e.clientY - box.top,
        );
        return;
      }
      // The plain wheel moves the grid, as a scroll box would; at the grid's edge the page scrolls on.
      const dx = (e.shiftKey && !e.deltaX ? e.deltaY : e.deltaX) * f;
      const dy = (e.shiftKey && !e.deltaX ? 0 : e.deltaY) * f;
      const before = { ...v };
      v.tx -= dx;
      v.ty -= dy;
      v.tx = clampPan(v.tx, vw, W, v.z, offX(v.z));
      v.ty = clampPan(v.ty, vh, H, v.z, offY(v.z));
      if (v.tx !== before.tx || v.ty !== before.ty) {
        e.preventDefault();
        cancelAnimationFrame(flight);
        apply();
      }
    },
    { passive: false },
  );

  wrap.addEventListener("dblclick", (e) => {
    if (e.target.closest("button")) return;
    box = wrap.getBoundingClientRect();
    const px = e.clientX - box.left,
      py = e.clientY - box.top;
    fly(zoomAbout(v, 2, px, py, minZ));
  });

  wrap.addEventListener("keydown", (e) => {
    if (e.altKey || e.ctrlKey || e.metaKey) return;
    if (e.target !== wrap && !["+", "=", "-", "_", "0"].includes(e.key)) return; // arrows stay with focused cells
    const s = 80;
    const k = { ArrowLeft: [s, 0], ArrowRight: [-s, 0], ArrowUp: [0, s], ArrowDown: [0, -s] }[e.key];
    if (k) {
      v.tx += k[0];
      v.ty += k[1];
      apply();
    } else if (e.key === "+" || e.key === "=") zoomBy(1.5);
    else if (e.key === "-" || e.key === "_") zoomBy(1 / 1.5);
    else if (e.key === "0") fly(whole());
    else return;
    e.preventDefault();
  });

  // The box itself never scrolls: when the browser scrolls it (a cell reached with Tab, find in page, a script
  // bringing an element into view), the scroll becomes a move of the map, and the cell stays where it was shown.
  wrap.addEventListener("scroll", () => {
    const sx = wrap.scrollLeft,
      sy = wrap.scrollTop;
    if (!sx && !sy) return;
    wrap.scrollLeft = 0;
    wrap.scrollTop = 0;
    cancelAnimationFrame(flight);
    v.tx -= sx;
    v.ty -= sy;
    apply(true);
  });
  // A focused cell comes into view (a scroll cannot reach cells left of or above the view), zoomed in if far out.
  // Not for a cell focused by the pointer that clicks it: moving it then would make the click miss.
  wrap.addEventListener("focusin", (e) => {
    const td = e.target.closest("td");
    if (td && !pointers.size) show(td);
  });

  addEventListener("resize", () => {
    measure();
    apply(true);
  });

  let first = true;
  return {
    /** After the table was rendered anew: measure again, keep the view (the start view the first time). */
    refresh() {
      measure();
      if (first) {
        first = false;
        v = start();
      }
      apply(true);
    },
    show,
    view: () => ({ ...v }),
  };
}
