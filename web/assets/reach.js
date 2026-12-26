// What a mouse has for free, for the keyboard, a finger and a screen reader (every page through download.js; the drawer
// through explorer.js): a box that scrolls sideways can be focused, and a verification badge says what was checked, and when.

const BOXES =
  ".tablewrap, pre, .katex-display, .value, .display, .concept-map-wrap, #drawer dd, #drawer .drawer-title";
const NAMES = [
  [".tablewrap", "Table"],
  ["pre", "Code"],
  [".katex-display", "Formula"],
  [".concept-map-wrap", "Map of the atlases"],
];

// Only a box with more than it shows is a stop for the Tab key; that changes with its width.
const sizes = new ResizeObserver((entries) => fit(entries.map((e) => e.target)));
function fit(boxes) {
  const scrolls = boxes.map((b) => b.scrollWidth > b.clientWidth + 1); // read them all before the first change
  boxes.forEach((b, i) => {
    if (scrolls[i] === b.hasAttribute("tabindex")) return;
    const name = NAMES.find(([kind]) => b.matches(kind))?.[1];
    const group = name && { role: "group", "aria-label": `${name}, scrolls sideways` };
    for (const [key, x] of Object.entries({ tabindex: "0", ...group }))
      if (scrolls[i]) b.setAttribute(key, x);
      else b.removeAttribute(key);
  });
}

// What a badge says stood in its title only, which needs a mouse. The badge becomes a button, and one box under it shows the
// text; the page itself does not grow (1,100 badges on the home page). A line that opens cannot hold a button, so a note
// or problem gets its badge once more at its end.
const SAYS = "span.badge:is(.citation_checked, .unverified, .own, .bound)[title]";
const repeated = new WeakSet(); // the lines whose badge stands at the end already: a drawer open at the start comes twice
let box = null;
let owner = null;

function close() {
  owner?.setAttribute("aria-expanded", "false");
  owner = null;
  if (box?.matches(":popover-open")) box.hidePopover();
}

function open(badge) {
  close();
  box ??= newBox();
  badge.after(box); // the next thing after the badge, for a screen reader too
  box.showPopover();
  box.textContent = badge.title;
  owner = badge;
  badge.setAttribute("aria-expanded", "true");
  place();
}

/** Under the badge, or above it where there is no room; gone when the badge leaves the screen. */
function place() {
  const at = owner.getBoundingClientRect();
  if (at.bottom < 0 || at.top > innerHeight) return close();
  const { width, height } = box.getBoundingClientRect();
  const below = at.bottom + 6;
  box.style.left = `${Math.max(8, Math.min(at.left, document.documentElement.clientWidth - width - 8))}px`;
  box.style.top = `${below + height < innerHeight ? below : Math.max(8, at.top - height - 6)}px`;
}

function newBox() {
  const made = document.createElement("div");
  made.id = "badge-says";
  made.popover = "manual";
  made.setAttribute("role", "status");
  document.addEventListener("click", (e) => {
    if (owner && !box.contains(e.target) && !owner.contains(e.target)) close();
  });
  // before the drawer hears of it: Escape closes one thing at a time
  document.addEventListener(
    "keydown",
    (e) => {
      if (e.key !== "Escape" || !owner) return;
      e.stopPropagation();
      close();
    },
    true,
  );
  document.addEventListener("focusin", (e) => owner && e.target !== owner && e.target !== box && close());
  document.addEventListener("scroll", (e) => owner && e.target !== box && place(), { capture: true, passive: true });
  addEventListener("resize", () => owner && place());
  return made;
}

function buttonOf(badge) {
  const b = document.createElement("button");
  b.type = "button";
  b.className = badge.className;
  b.title = badge.title;
  b.textContent = badge.textContent;
  b.setAttribute("aria-expanded", "false");
  b.setAttribute("aria-description", "what was checked"); // else the whole title is read at every stop
  b.addEventListener("click", () => (owner === b ? close() : open(b)));
  return b;
}

/** Make what stands in `root` reachable. */
export function reach(root) {
  for (const b of root.querySelectorAll(BOXES)) sizes.observe(b);
  if (!("popover" in HTMLElement.prototype)) return; // the title stays
  for (const badge of root.querySelectorAll(SAYS)) {
    const line = badge.closest("summary");
    if (!line) badge.replaceWith(buttonOf(badge));
    else if (!repeated.has(badge)) {
      repeated.add(badge);
      const p = document.createElement("p");
      p.append(buttonOf(badge));
      line.parentElement.append(p);
    }
  }
}
