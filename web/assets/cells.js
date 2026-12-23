// The cells of the grid as buttons: a value with its marks, a value in a coefficients view, an empty cell.
// `view` is the Explorer (explorer.js): its data D, its state st, the selected cell sel, and open(cell, value, filled).
import { coefMark, coefView, coefWords, groupHtml } from "./coef.js";
import { el, typeset } from "./dom.js";
import { leanShown, secondValue, shownIn, techClass, visible } from "./grid-core.js";
import { GLYPH, glyphText, hypWords, OWN, statusWords } from "./words.js";

/** A value as its grid cell shows it: a long value by prime as its invariant factors (π^s_23 = ℤ/65520⊕ℤ/24⊕ℤ/2,
 *  Konrad 2026-12-07); the drawer keeps the form by prime (v.h, v.pl). */
const cellHtml = (D, v) => D.html[v.ch ?? v.h];
const cellPlain = (v) => v.cpl ?? v.pl;
/** A computed group as text, for screen readers. */
const groupText = (g) =>
  groupHtml(g)
    .replace(/<sub>([^<]*)<\/sub>/g, "_$1")
    .replace(/<sup>([^<]*)<\/sup>/g, "^$1");

const newCell = () => el("button", { type: "button", className: "cell" });
/** A mark inside a cell; the button's label says the same in words. */
const mark = (className, text, title) => el("span", { className, title, "aria-hidden": "true" }, text);

/** What every cell has: its label, the mark of the selected one, and the click that opens the drawer. */
function finish(view, btn, c, label, v, filled = null) {
  btn.setAttribute("aria-label", `${c.coords}: ${label}`);
  if (c === view.sel) btn.setAttribute("aria-current", "true");
  btn.addEventListener("click", () => view.open(c, v, filled));
  return btn;
}

/** Adds a value's glyph to its cell. "Lean" stands in place of the ✓, on a tinted cell, where the value shown is proved
 *  in Lean: the former small ∎ after the ✓ was not told apart from proved in the literature (Konrad, 2026-12-16).
 *  Returns what the label says of it. */
function addGlyph(D, btn, v, mayBeLean = true) {
  const hyp = hypWords(D, v);
  const lean = mayBeLean && leanShown(v);
  const text = lean ? glyphText(v).replace(GLYPH.proved, "").replace(OWN, "") : glyphText(v);
  const glyph = mark("glyph", text);
  if (hyp) glyph.prepend(el("span", { className: "hyp", title: `only with ${hyp}` }, "†"));
  if (lean) {
    btn.classList.add("lean");
    glyph.append(el("span", { className: "lean-mark", title: "proved in Lean" }, "Lean"));
  } else if (text.endsWith(OWN)) {
    btn.classList.add("own");
    glyph.title = "concluded here";
  }
  btn.append(glyph);
  return { lean: lean ? "; proved in Lean" : "", hyp: hyp ? `; only with ${hyp}` : "" };
}

/** Every cell in the window can be opened, so there is always a place to add what is known. `full`: a value the grid does
 *  not show here (a rationalized one outside the ℚ view, SPEC §13.20); the drawer lists it. */
export function emptyButton(view, c, full) {
  const btn = newCell();
  const linked = c.links.length > 0;
  btn.classList.add(linked ? "linkonly" : "nothing");
  btn.textContent = linked ? "·" : "";
  const only = full ? `; only a rationalized value, ${full.pl} (the ℚ view shows it)` : "";
  return finish(view, btn, c, `nothing catalogued here${only}${linked ? "; links to other atlases" : ""}`, full);
}

/** A cell with the value v, as the state s shows it. */
export function cellButton(view, c, v, s) {
  const { D } = view;
  const btn = newCell();
  btn.dataset.status = v.st;
  btn.dataset.origin = v.o;
  if (v.fallback) btn.classList.add("fallback");
  // ℤ view, no integral value: a localized one only (π₃₃(S⁸): the 3-primary 0), muted with its mark at full size, so
  // that it is not read as the group (UX review 2026-12-06)
  const partial = s.coef === "Z" && !!v.lz;
  if (partial) btn.classList.add("partial");
  // zoomed out, a value with an unknown part is not marked like a whole group (12-grid-map.css)
  if (v.st !== "open_unknown" && v.pl.includes("?")) btn.classList.add("gap");
  if (v.vf === "unverified") btn.classList.add("unverified");
  const tc = techClass(v, s);
  if (tc) btn.classList.add(tc);
  const shown = shownIn(v, s, D.chars);
  if (!visible(shown.x, s, shown.computed)) btn.classList.add("filtered");
  // Another coefficient than ℤ (SPEC §13.15): a proved value for it, else one the atlas computes, else the integral one.
  const cv = coefView(v, s.coef, s.p, D.chars?.[s.base]);
  if (cv) return coefButton(view, btn, c, v, s, cv);
  btn.innerHTML = cellHtml(D, v);
  // A localized value beside the integral one (SPEC §13.11): a small second line with its mark.
  const sv = secondValue(v);
  if (sv) {
    btn.classList.add("two");
    const second = mark("alt", null, sv.lz.w);
    second.innerHTML = `${sv.lz.m} ${cellHtml(D, sv)}`;
    btn.append(second);
  }
  if (v.lz) btn.append(mark("loc", v.lz.m, v.lz.w));
  const { lean, hyp } = addGlyph(D, btn, v);
  const label =
    (partial ? "not catalogued integrally; only " : "") +
    `${cellPlain(v)}; ${statusWords(v)}${lean}${v.fallback ? "; sheaf value" : ""}` +
    (v.o === "transport" ? "; carried over from another atlas or base" : "") +
    `${v.lz ? `; ${v.lz.w}` : ""}${hyp}${sv ? `; also ${cellPlain(sv)}, ${sv.lz.w}` : ""}`;
  return finish(view, btn, c, label, v);
}

/** A cell in a coefficients view: "proved" (a source states it for this localization), "computed" (by the atlas, from
 *  an explicit integral value) or "none" (the integral value, dimmed: nothing is computed from it). */
function coefButton(view, btn, c, v, s, cv, filled = null) {
  const { D } = view;
  const { x, kind } = cv;
  if (!x) {
    // nothing for this view: no integral value to compute from, and none proved for it (SPEC §13.15)
    btn.classList.add("nothing");
    btn.dataset.coef = "none";
    return finish(view, btn, c, `nothing in this view: ${cv.why}`, v);
  }
  btn.dataset.status = x.st;
  btn.dataset.origin = x.o;
  btn.dataset.coef = kind;
  if (kind === "computed") btn.append(typeset("span", "cv", groupHtml(cv.g)));
  else btn.innerHTML = cellHtml(D, x);
  const words = coefWords(s.coef, s.p);
  const [text, title] = {
    proved: [`${cellPlain(x)}, proved for this localization`, `proved for ${words}`],
    computed: [
      kind === "computed" && `${groupText(cv.g)}, computed by the atlas from the integral value ${x.pl}`,
      `computed by the atlas: ${words}`,
    ],
    none: [`${cellPlain(x)}, the integral value; nothing computed: ${cv.why}`, `integral value; ${cv.why}`],
  }[kind];
  btn.append(mark("loc", kind === "none" ? "ℤ" : coefMark(s.coef, s.p), title));
  if (cv.warn) btn.append(mark("warn", "⚠", "the proved value differs from the integral value localized"));
  const warning = cv.warn ? "; warning: it differs from the integral value localized" : "";
  const { lean, hyp } = addGlyph(D, btn, x, kind !== "computed");
  return finish(view, btn, c, `${text}${warning}; ${statusWords(x)}${lean}${hyp}`, filled ? null : v, filled);
}

/** A cell of a completed base with no value of its own, filled with the completion of the integral value (SPEC §13.21):
 *  drawn as a computed value of the ∧ₚ view. */
export function filledButton(view, c, filled, s) {
  const { x, g, p } = filled;
  const btn = newCell();
  if (!visible(x, s, true)) btn.classList.add("filtered");
  return coefButton(view, btn, c, x, { ...s, coef: "comp", p }, { kind: "computed", x, g }, filled);
}
