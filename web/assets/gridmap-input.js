// What moves and zooms the grid map (gridmap.js): drag and pinch, wheel, double click, keys, and the browser's own
// scrolling. `map` is the GridMap.

const DRAG_FROM = 6; // px a pointer moves before a click becomes a drag
const KEY_PAN = 80;

const inBox = (box, e) => ({ x: e.clientX - box.left, y: e.clientY - box.top });

export function listenToPointers(map) {
  const { wrap } = map;
  const pointers = new Map(); // id -> {x, y}
  let box = null;
  let moved = false;
  let began = null;
  let pinch = null;
  let swipe = null; // whether the finger moves the map (true) or the page (false); null until its direction is known
  const spread = () => {
    const [a, b] = [...pointers.values()];
    return { d: Math.hypot(a.x - b.x, a.y - b.y), x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 };
  };

  wrap.addEventListener("pointerdown", (e) => {
    moved = false; // a click after a drag that ended elsewhere must not be swallowed
    if (e.button !== 0) return;
    map.stop();
    box = wrap.getBoundingClientRect();
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (pointers.size === 1) {
      began = { x: e.clientX, y: e.clientY };
      swipe = null;
    }
    if (pointers.size === 2) pinch = spread();
  });

  const drag = (e, from) => {
    if (!moved && Math.hypot(e.clientX - began.x, e.clientY - began.y) < DRAG_FROM) return;
    if (e.pointerType === "touch") {
      swipe ??= map.takes(e.clientX - began.x, e.clientY - began.y);
      if (!swipe) return;
    }
    moved = true;
    wrap.classList.add("dragging");
    map.panBy(e.clientX - from.x, e.clientY - from.y);
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
  };
  const zoom = (e) => {
    moved = true;
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
    const now = spread();
    const { z, tx, ty } = map.view;
    const panned = { z, tx: tx + now.x - pinch.x, ty: ty + now.y - pinch.y };
    map.moveTo(map.zoomed(now.d / pinch.d, { x: now.x - box.left, y: now.y - box.top }, panned));
    pinch = now;
  };
  window.addEventListener("pointermove", (e) => {
    const from = pointers.get(e.pointerId);
    if (!from) return;
    if (pointers.size === 1) drag(e, from);
    else if (pointers.size === 2) zoom(e);
  });

  // The browser scrolls the page with a finger unless its first moves are refused here; two fingers are the map's pinch.
  wrap.addEventListener(
    "touchmove",
    (e) => {
      if (!e.cancelable || !began) return; // the page scrolls already
      const [{ clientX, clientY }, second] = e.touches;
      if (second) swipe = true;
      else if (clientX !== began.x || clientY !== began.y) swipe ??= map.takes(clientX - began.x, clientY - began.y);
      if (swipe) e.preventDefault();
    },
    { passive: false },
  );

  const up = (e) => {
    pointers.delete(e.pointerId);
    if (pointers.size === 1) [began] = pointers.values();
    if (!pointers.size) wrap.classList.remove("dragging");
  };
  window.addEventListener("pointerup", up);
  window.addEventListener("pointercancel", up);
  wrap.addEventListener("dragstart", (e) => e.preventDefault());

  // A drag is not a click: the cell under the pointer does not open.
  wrap.addEventListener(
    "click",
    (e) => {
      if (!moved) return;
      e.preventDefault();
      e.stopPropagation();
      moved = false;
    },
    true,
  );
  wrap.addEventListener("dblclick", (e) => {
    if (e.target.closest("button")) return;
    map.flyTo(map.zoomed(2, inBox(wrap.getBoundingClientRect(), e)));
  });
  // A focused cell comes into view (a scroll cannot reach cells left of or above the view), zoomed in if far out.
  // Not for a cell focused by the pointer that clicks it: moving it then would make the click miss.
  wrap.addEventListener("focusin", (e) => {
    const td = e.target.closest("td");
    if (td && !pointers.size) map.show(td);
  });
}

export function listenToWheel(map) {
  map.wrap.addEventListener(
    "wheel",
    (e) => {
      const unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? map.box.h : 1; // lines, pages, pixels
      if (e.ctrlKey || e.metaKey) {
        // Ctrl + wheel, and the pinch of a trackpad (which the browser sends as Ctrl + wheel), zoom about the pointer
        e.preventDefault();
        const speed = e.ctrlKey && Math.abs(e.deltaY) < 50 ? 0.01 : 0.0025;
        map.moveTo(map.zoomed(Math.exp(-e.deltaY * unit * speed), inBox(map.wrap.getBoundingClientRect(), e)));
        return;
      }
      // The plain wheel moves the grid, as a scroll box would; at the grid's edge the page scrolls on.
      const sideways = e.shiftKey && !e.deltaX;
      const [dx, dy] = sideways ? [e.deltaY, 0] : [e.deltaX, e.deltaY];
      if (map.panBy(-dx * unit, -dy * unit)) e.preventDefault();
    },
    { passive: false },
  );
}

export function listenToKeys(map) {
  const anywhere = {
    "+": () => map.zoomIn(),
    "=": () => map.zoomIn(),
    "-": () => map.zoomIn(-1),
    _: () => map.zoomIn(-1),
    0: () => map.showWhole(),
  };
  const onTheMap = {
    ArrowLeft: () => map.panBy(KEY_PAN, 0),
    ArrowRight: () => map.panBy(-KEY_PAN, 0),
    ArrowUp: () => map.panBy(0, KEY_PAN),
    ArrowDown: () => map.panBy(0, -KEY_PAN),
  };
  map.wrap.addEventListener("keydown", (e) => {
    if (e.altKey || e.ctrlKey || e.metaKey) return;
    const act = anywhere[e.key] ?? (e.target === map.wrap ? onTheMap[e.key] : null); // arrows stay with focused cells
    if (!act) return;
    act();
    e.preventDefault();
  });
}

/** The box itself never scrolls: when the browser scrolls it (a cell reached with Tab, find in page, a script bringing
 *  an element into view), the scroll becomes a move of the map, and the cell stays where it was shown. */
export function listenToScrolling(map) {
  const { wrap } = map;
  wrap.addEventListener("scroll", () => {
    const { scrollLeft, scrollTop } = wrap;
    if (!scrollLeft && !scrollTop) return;
    wrap.scrollLeft = 0;
    wrap.scrollTop = 0;
    map.panBy(-scrollLeft, -scrollTop);
    map.draw();
  });
}
