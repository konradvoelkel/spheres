// Small helpers for building the page in the browser. No markup goes through el(): its children are text or nodes.
// typeset() takes HTML, and only the formulas typeset by our own build (the grid's data module), never user input.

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
  node.innerHTML = html;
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

/** Copies a text and says so on the button. */
export async function copyText(btn, text) {
  try {
    await navigator.clipboard.writeText(text);
    btn.textContent = "Copied";
  } catch {
    btn.textContent = "Select and copy manually";
  }
}
