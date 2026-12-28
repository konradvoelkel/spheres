// Small helpers for building the page in the browser. No markup goes through el(): its children are text or nodes.
// typeset() takes HTML, and only what html.js allows: formulas typeset by our own build, never user input.
import { setHtml } from "./html.js";

// Built with SPHERES_WRITE=0, the server has no /api and its CSP forbids fetch: no "Add information".
export const WRITE = !document.querySelector('meta[name="spheres-write"][content="off"]');

/** An element with `props` (a class name, or an object of properties and aria-/data- attributes; null is left out)
 *  and its children (null is left out). */
export function el(tag, props, ...children) {
  const node = document.createElement(tag);
  if (typeof props === "string") node.className = props;
  else
    for (const [key, x] of Object.entries(props ?? {})) {
      if (x == null) continue;
      if (key.includes("-")) node.setAttribute(key, x);
      else node[key] = x;
    }
  node.append(...children.filter((child) => child != null));
  return node;
}

/** An element around a formula of our own build. */
export function typeset(tag, cls, html) {
  const node = el(tag, cls);
  setHtml(node, html);
  return node;
}

export const button = (text, onClick, cls = null) => {
  const node = el("button", cls, text);
  node.type = "button";
  node.addEventListener("click", onClick);
  return node;
};

export const esc = (x) =>
  String(x).replace(/[&<>"]/g, (ch) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[ch]);

/** Indices as the API and the form's address take them: "p=3,q=2". */
export const idx = (o) =>
  Object.entries(o || {})
    .map(([k, x]) => `${k}=${x}`)
    .join(",");

/** Write the state of the page into its address. Safari allows 100 such changes in ten seconds and throws at the next one:
 *  the address then lags behind, and the page goes on. */
export function setAddress(url) {
  try {
    history.replaceState(null, "", url);
  } catch {
    /* the next change writes the whole state again */
  }
}

/** The values of `xs` by key, in the order the keys first appear. */
export function groupBy(xs, key) {
  const groups = new Map();
  for (const x of xs) {
    const k = key(x);
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(x);
  }
  return groups;
}

/** Says `msg` beside the button for a moment, in a live region, and keeps the button's own name (Modern Web Guidance,
 *  copy-button §2: a button that renames itself reads as a different control). */
export function sayBeside(btn, msg) {
  let note = btn.nextElementSibling;
  if (!note?.classList.contains("copy-note")) {
    note = el("span", { className: "copy-note" });
    note.setAttribute("role", "status");
    btn.after(note);
  }
  note.textContent = msg;
  clearTimeout(note.clearing);
  note.clearing = setTimeout(() => (note.textContent = ""), 2500);
}

/** Copies a text and says so beside the button. */
export async function copyText(btn, text) {
  try {
    await navigator.clipboard.writeText(text);
    sayBeside(btn, "Copied");
  } catch {
    sayBeside(btn, "Select and copy manually");
  }
}
