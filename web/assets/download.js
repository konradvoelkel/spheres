// What every page loads.
import { reach } from "./reach.js";

// "Download PDF" (Konrad, 2026-12-07): the browser's print dialog, where "Save as PDF" writes the page in its print
// layout (style.css, @media print). Without JavaScript the button stays hidden.
for (const b of document.querySelectorAll("button[data-print]")) {
  b.hidden = false;
  b.addEventListener("click", () => window.print());
}

// A grid wider than the paper is scaled to its width while printing (a PDF can be zoomed into); also for Ctrl+P.
// 680 CSS px: an A4 or Letter page less the browser's default margins.
const PAPER = 680;
addEventListener("beforeprint", () => {
  for (const w of document.querySelectorAll(".gridwrap")) {
    const t = w.querySelector("table");
    if (t && t.scrollWidth > PAPER) w.style.zoom = String(PAPER / t.scrollWidth);
  }
});
addEventListener("afterprint", () => {
  for (const w of document.querySelectorAll(".gridwrap")) w.style.zoom = "";
});

/** The anchor of the address; one that cannot be decoded (`#100%`) names nothing here. */
function anchor() {
  try {
    return decodeURIComponent(location.hash.slice(1));
  } catch {
    return "";
  }
}

// A page whose sections moved to pages of their own names the old anchors by their beginning (<template id="moved">), so an old
// link still arrives where its text is now (SPEC §13.50).
function moved() {
  const { moved: list, page } = document.getElementById("moved")?.dataset ?? {};
  const go = (to) => location.replace(to.includes("#") ? to : to + location.hash);
  if (page) go(page); // the whole page has a new address
  const id = anchor();
  if (page) return true;
  if (!list || !id || document.getElementById(id)) return false;
  const to = JSON.parse(list).find(([start]) => id.startsWith(start));
  if (to) go(to[1]);
  return Boolean(to);
}
// The lines that open (web/site/frame.mjs foldRow) are <details> in the page, and work without JavaScript. Screen readers
// drop a heading inside a <summary> from the outline of the page, so here a line becomes a heading with a button in it, and
// its text is hidden "until found": the browser's search and a link to it still reach it (Modern Web Guidance, accordion).
const rows = [];
for (const d of document.querySelectorAll("details[data-fold]"))
  rows.push({ isOpen: () => d.open, set: (on) => (d.open = on), changed: (f) => d.addEventListener("toggle", f) });
for (const d of document.querySelectorAll("details.row")) {
  const [summary, body] = d.children;
  const heading = summary.firstElementChild;
  const button = document.createElement("button");
  button.type = "button";
  button.append(...heading.childNodes);
  button.setAttribute("aria-controls", body.id);
  heading.append(button);
  const head = document.createElement("div");
  head.className = "row-head";
  head.append(...summary.childNodes);
  const row = document.createElement("div");
  row.className = "row";
  const heard = [];
  const isOpen = () => button.getAttribute("aria-expanded") === "true";
  const set = (on) => {
    button.setAttribute("aria-expanded", String(on));
    row.classList.toggle("open", on);
    if (on) body.removeAttribute("hidden");
    else body.setAttribute("hidden", "until-found");
    for (const f of heard) f();
  };
  set(d.open);
  row.append(head, body);
  d.replaceWith(row);
  head.addEventListener("click", () => set(!isOpen()));
  body.addEventListener("beforematch", () => set(true));
  body.openLine = () => !isOpen() && (set(true), true);
  rows.push({ isOpen, set, changed: (f) => heard.push(f) });
}

// Every page (this is the one script each page loads): a link to a collapsed <details>, such as a statement on
// /lean/#lean-<rule>, opens it and its enclosing ones, so that the target is visible (Konrad, 2026-12-07).
function openTarget() {
  if (moved()) return;
  const t = document.getElementById(anchor());
  if (!t) return;
  let opened = Boolean(t.closest(".row > .in")?.openLine?.());
  for (let d = t.closest("details"); d; d = d.parentElement?.closest("details") ?? null) {
    if (!d.open) {
      d.open = true;
      opened = true;
    }
  }
  if (opened) t.scrollIntoView();
}
openTarget();
addEventListener("hashchange", openTarget);

reach(document);

// Pages whose items are lines that open (web/site/frame.mjs foldRow): "Open all" opens every line, and all are open on paper.
const all = document.querySelector("button[data-fold-all]");
if (all) {
  all.parentElement.hidden = false;
  // The label alone says what a press does, and it follows lines opened one by one (Modern Web Guidance, accordion: it
  // was both "Close all" and pressed, and stayed "Open all" when every line had been opened by hand).
  const allOpen = () => rows.every((r) => r.isOpen());
  const label = () => (all.textContent = allOpen() ? "Close all" : "Open all");
  all.addEventListener("click", () => {
    const open = !allOpen();
    for (const r of rows) r.set(open);
    label();
  });
  for (const r of rows) r.changed(label);
}
let closed = [];
addEventListener("beforeprint", () => {
  closed = rows.filter((r) => !r.isOpen());
  for (const r of closed) r.set(true);
});
addEventListener("afterprint", () => {
  for (const r of closed) r.set(false);
  closed = [];
});

// Beside such a page the section in view is marked in the list of sections.
const spots = [...document.querySelectorAll('main.sided > nav.side a[href^="#"]')]
  .map((a) => [a, document.getElementById(a.hash.slice(1))])
  .filter(([, t]) => t);
if (spots.length) {
  let due = false;
  const mark = () => {
    due = false;
    // the last one above the line, whatever its place in the list; besides a stem or a part of a chart also its section
    const latest = (some) =>
      some
        .map(([a, t]) => [a, t.getBoundingClientRect().top])
        .filter(([, top]) => top < innerHeight / 3)
        .reduce((best, x) => (best && best[1] > x[1] ? best : x), null)?.[0];
    const here = [latest(spots), latest(spots.filter(([a]) => !a.closest(".jumps")))];
    for (const [a] of spots)
      if (here.includes(a)) a.setAttribute("aria-current", "true");
      else a.removeAttribute("aria-current");
  };
  addEventListener(
    "scroll",
    () => {
      if (!due) {
        due = true;
        requestAnimationFrame(mark);
      }
    },
    { passive: true },
  );
  mark();
}

// Every page: a copied formula pastes as its TeX source between dollar signs (UX review 2026-12-07, LMFDB), as
// KaTeX's copy-tex extension does. A formula written as plain HTML carries its source in data-tex; one typeset by
// KaTeX in its MathML annotation. A selection that starts or ends inside a formula takes the whole formula.
function texOf(k) {
  if (k.dataset.tex != null) return k.dataset.tex;
  const a = k.querySelector("annotation");
  return a ? a.textContent : null;
}
addEventListener("copy", (event) => {
  const sel = getSelection();
  if (!sel || sel.isCollapsed || !sel.rangeCount || !event.clipboardData) return;
  const range = sel.getRangeAt(0);
  const outer = (n) => (n instanceof Element ? n : n.parentElement)?.closest(".katex-display, .katex");
  const s = outer(range.startContainer);
  const e = outer(range.endContainer);
  if (s) range.setStartBefore(s);
  if (e) range.setEndAfter(e);
  const frag = range.cloneContents();
  if (!frag.querySelector(".katex")) return;
  for (const k of frag.querySelectorAll(".katex-display, .katex")) {
    if (!frag.contains(k)) continue; // the formula inside a display, already replaced with it
    const display = k.classList.contains("katex-display");
    const src = texOf(display ? k.querySelector(".katex") || k : k);
    if (src == null) continue;
    k.replaceWith(display ? "$$" + src + "$$" : "$" + src + "$");
  }
  // laid out off screen, so that innerText keeps the tabs and line breaks of a copied table, as the browser's own copy
  const box = document.createElement("div");
  box.style.cssText = "position:fixed;left:-99999px;top:0";
  box.append(frag);
  document.body.append(box);
  event.clipboardData.setData("text/plain", box.innerText);
  event.clipboardData.setData("text/html", box.innerHTML);
  box.remove();
  event.preventDefault();
});
