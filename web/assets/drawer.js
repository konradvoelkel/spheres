// What the drawer says of a cell. Order (UX review 2026-12-04): value and source, then the other atlases, then the
// statement and its citations, then the notes, collapsed to their first sentence.
// `view` is the Explorer (explorer.js); every formula comes from its data module D, typeset by our own build.
import { linkSections } from "./cell-links.js";
import { citeMisc, citePlain, texPlain, today } from "./cite.js";
import { coefView, coefWords, groupHtml, tensorWords } from "./coef.js";
import { button, copyText, el, esc, idx, typeset, WRITE } from "./dom.js";
import { boundsLine, parseState } from "./grid-core.js";
import { boundWords, derivedWords, hypWords, ORIGIN, STATUS_LABEL, statusWords, valueMark } from "./words.js";

const titleOf = (D, id) => D.items[id]?.title || id;
const sourceOf = (D, v) => `${ORIGIN[v.o]}: ${titleOf(D, v.i)}`;
const verifiedBy = (D, v) => v.vf.replace("_", " ") + (D.items[v.i]?.vb ? " by Claude" : "");

/** The drawer's content for the cell c, where the grid shows the value v, or `filled`, a completion computed from the
 *  integral value (SPEC §13.21), or nothing. */
export function drawerBody(view, c, v, filled) {
  const { D, st } = view;
  const facts = new Facts();
  const notes = noteParts(c);
  const jump = notesJump(notes);
  facts.row("Coordinates", c.coords + (c.cx ? ` (${c.cx})` : ""));
  facts.row("On one page", groupPageLink(D, c));
  if (v) valueRows(view, facts, v, jump, orderElsewhere(view, c, v));
  else {
    if (filled) filledRows(view, facts, filled);
    else facts.row("Value", "nothing catalogued in this atlas yet");
    const order = orderElsewhere(view, c, null);
    if (order) facts.html("Known", order);
    facts.row("Notes", jump);
  }
  // Constraints without a value, for the base shown: exponent rules (SPEC §2.4.1), exact sequences (§13.33).
  for (const [rule, text, status, bases] of c.x || [])
    if (bases.includes(st.base))
      facts.row(
        D.items[rule]?.kind === "exact sequence" ? "By exactness" : "Exponent",
        `${text} (${titleOf(D, rule)}; ${STATUS_LABEL[status]})`,
      );
  if (!filled && (!v || v.st === "open_unknown")) facts.row("Wild guess", wildGuess(view, c));
  // An open cell links to its own row among its atlas's open cells, /open/<atlas>/ (Konrad, 2026-12-07), where its guess
  // and the other atlases stand too.
  const openPage = D.openRest && Number.parseInt(c.id, 10) >= D.openRest[0] ? D.openRest[1] : D.openPath;
  if (c.op)
    facts.row(
      "Open problems",
      el("a", { href: `${openPage}#cell-${D.atlas}-${c.id}` }, "this cell among the open cells →"),
    );
  return [
    facts.dl,
    WRITE ? actions(view, c, v) : null,
    ...linkSections(view, c),
    ...(v ? itemParts(D, v) : []),
    ...notes,
    ...correctionParts(c),
    citeCell(D, c, st),
  ].filter(Boolean);
}

/** The list of facts: a name and what is known. A missing fact has no row. */
class Facts {
  dl = el("dl");

  /** A fact as text and nodes. */
  row(name, ...value) {
    if (value.some((x) => x != null)) this.dl.append(el("dt", null, name), el("dd", null, ...value));
  }

  /** A fact with formulas. */
  html(name, html) {
    this.dl.append(el("dt", null, name), typeset("dd", null, html));
  }
}

/** The page of this cell's sphere or stem: every group with value, status and source (web/site/group-index.mjs). */
function groupPageLink(D, c) {
  const n = D.gp && c[D.gp.from]?.[D.gp.key];
  const url = D.gp && D.gp.urls[n];
  if (!url) return null;
  // the groups below the dimension, all 0, have one sentence at the top of the sphere's page and no row
  return D.gp.what === "sphere"
    ? el("a", { href: url + (c.s.i >= n ? `#pi-${c.s.i}` : "") }, "every group of this sphere, with its source →")
    : el("a", { href: url }, "this stem on a page of its own →");
}

/** The notes start far below the value (about 2,270 px on stem 3; UX review 2026-12-07): a row under Source leads to
 *  them. A link, not an anchor: the address of the page holds the cell (#cell=). */
function notesJump(notes) {
  const n = notes.filter((x) => x instanceof DocumentFragment).length;
  if (!n) return null;
  const why = notes.some((x) => x.textContent === NOTE_HEADINGS.numerology) ? "Why this number? " : "";
  const a = el("a", { href: "#" }, `${why}${n === 1 ? "one note" : `${n} notes`} below ↓`);
  a.addEventListener("click", (ev) => {
    ev.preventDefault();
    notes[0].scrollIntoView({ block: "start", behavior: "smooth" });
  });
  return a;
}

/** What another base says of the order of the torsion (c.od), on the default base, unless the whole group is shown there:
 *  the 2-primary orders after Baer stand on the 2-primary base (SPEC §2.3.2). With its sources, as HTML. */
function orderElsewhere({ D, st }, c, v) {
  const orders = c.od?.[st.level] || [];
  if (!orders.length || st.base !== parseState("", D).base || (v && !v.lz && v.st !== "open_unknown")) return null;
  const link = (by) => {
    const it = D.items[by];
    return it?.url ? `<a href="${esc(it.url)}">${esc(it.title)}</a>` : esc(titleOf(D, by));
  };
  return orders.map(([text, by, own]) => `${text} (${link(by)}${own ? "; concluded here" : ""})`).join("; ");
}

function valueRows(view, facts, v, notesJump, order) {
  const { D, st } = view;
  // ℤ view without an integral value: say so, and give the localized value as what it is (UX review 2026-12-06)
  const partial = st.coef === "Z" && !!v.lz;
  const localization = v.lz ? esc(v.lz.w) + (D.texts[v.lzn] ? `. ${D.texts[v.lzn]}` : "") : "";
  if (partial) {
    facts.row("Value", "not catalogued integrally");
    facts.html("Localized value", `${esc(valueMark(v.lz))}: ${D.html[v.h]} — ${localization}`);
  } else {
    facts.html("Value", D.html[v.h]);
    if (v.lz) facts.html("Localized", localization);
  }
  // the grid cell shows a long value by prime as its invariant factors; the drawer names both (Konrad, 2026-12-07)
  if (v.ch !== undefined) facts.html("In the grid", `${D.html[v.ch]} (invariant factors: the same group)`);
  // the source's own writing where the site shows the group tidied (summands merged and ordered by prime, a
  // cell symbol replaced by its value)
  if (v.hp !== undefined) facts.html("As printed", `${D.html[v.hp]} (as the source writes it)`);
  if (v.rd) facts.html("Read from", v.rd.map((read) => readFrom(D, read)).join("; "));
  if (v.fallback) facts.row("Note", "No value on sections recorded; this is the sheaf.");
  if (v.d) facts.row("Derived", derivedWords(v.d, D.levels));
  const hyp = (v.rq || []).map((r) => D.req?.[r]?.[0] || esc(r));
  facts.html("Base", esc(D.baseLabels[st.base]) + (hyp.length ? `, with ${hyp.join(", ")}` : ""));
  facts.row(
    "Status",
    statusWords(v) + boundWords(v) + (partial ? ` (the ${v.lz.w.replace(/[:,(].*$/, "").trim()})` : ""),
  );
  // proved in Lean: this value's own statement (v.lq), not the item as a whole (UX review 2026-12-07)
  facts.row("Verification", verifiedBy(D, v) + (v.lq ? "; proved in Lean" : ""));
  if (v.hw) facts.row("Source", itemRef(D, v.hw.r));
  else facts.row("Source", sourceOf(D, v) + (v.via ? ` (via ${titleOf(D, v.via)})` : ""));
  facts.row("Notes", notesJump);
  if (v.hw) facts.row("How", ...howWords(D, v));
  else if (v.note) facts.html("How", v.note);
  if (v.gn !== undefined) facts.html("Generators", D.texts[v.gn]);
  facts.row("Lean", ...leanWords(D, v));
  if (v.ct) facts.html("Sources of this cell", v.ct);
  if (v.al) facts.row("All values here", allValues(D, v));
  coefRows(view, facts, v);
  const known = [v.bd || v.cb ? boundsText(D, v.bd || [[], [], null, 0], v.cb) : null, order].filter(Boolean);
  if (known.length) facts.html("Known", known.join("; "));
}

/** An item by its title, linked, with the work it rests on. */
function itemRef(D, id) {
  const it = D.items[id];
  if (!it?.url) return titleOf(D, id);
  return el("span", null, el("a", { href: it.url }, it.title), it.ref ? ` (${it.ref})` : null);
}

/** How a copied value came here: "Copied from π_{8,0} (Motivic, stable, over ℝ) along C₂-realization. The map
 *  is an isomorphism there: …" (web/site/grid-data.mjs howCopied). */
function howWords(D, v) {
  const { k, m, g, u, a, b } = v.hw;
  const rule = itemRef(D, v.i);
  if (k === "zero") return ["0, since it stands between two groups that are 0 in: ", rule];
  const from =
    g === undefined ? ["another group"] : [typeset("a", { href: u }, D.html[g]), ` (${a}${b ? `, over ${b}` : ""})`];
  const along = m ? ` along ${m}` : "";
  if (k === "completion") return ["The ℓ-completion of ", ...from, ": ", rule];
  if (k === "exact")
    return ["Isomorphic to ", ...from, along, along ? ", then by exactness of: " : " by exactness of: ", rule];
  if (k === "base")
    return ["Copied from ", ...from, along, along ? ", then to this base by " : " to this base by ", rule];
  return ["Copied from ", ...from, along, ". The map is an isomorphism there: ", rule];
}

/** "π₃ = ℤ/24 (its item)": a symbol of the value that another item evaluates. */
function readFrom(D, [symbol, value, by]) {
  const title = esc(titleOf(D, by));
  const url = D.items[by]?.url;
  return `${D.html[symbol]} = ${D.html[value]} (${url ? `<a href="${esc(url)}">${title}</a>` : title})`;
}

/** The value's statement in Lean, or its item's. An item page has its statements under #lean, a table its own Lean page
 *  (item.lu); a map rule's url is already an anchor, on its map's page, and its statement sits on /lean/statements/maps/ (leanAnchor in
 *  web/lib/lean.mjs; a double "#" went nowhere, Konrad 2026-12-07). */
function leanWords(D, v) {
  const item = D.items[v.i];
  if (!item?.url) return [];
  const isAnchor = item.url.includes("#");
  if (v.lq && !isAnchor)
    return [el("a", { href: `${item.lu || item.url}#${v.lq}` }, "this cell's statement in Lean 4"), ", proved"];
  if (!item.ln) return [];
  const href = isAnchor ? `/lean/statements/maps/#lean-${v.i.replace(/\./g, "-")}` : item.lu || `${item.url}#lean`;
  return [el("a", { href }, `${item.ln === 1 ? "the statement" : `the ${item.ln} statements`} in Lean 4`)];
}

/** The coefficients view in the drawer: what the cell shows there and why (SPEC §13.15). */
function coefRows({ D, st }, facts, v) {
  const cv = coefView(v, st.coef, st.p, D.chars?.[st.base]);
  if (!cv) return;
  const completed = st.coef === "comp";
  facts.row("Coefficients", coefWords(st.coef, st.p));
  if (cv.kind === "proved") facts.html("Proved for this localization", `${D.html[cv.x.h]} — ${esc(sourceOf(D, cv.x))}`);
  if (cv.computed || cv.kind === "computed") {
    const integral = cv.kind === "computed" ? cv.x : cv.from;
    facts.html(
      "Computed by the atlas",
      `${groupHtml(cv.g || cv.computed)} — the integral value ${D.html[integral.h]} ` +
        `${esc(tensorWords(st.coef, st.p))} (${esc(statusWords(integral))}; ${esc(sourceOf(D, integral))})`,
    );
    if (completed)
      facts.row(
        "Note",
        `This is the group functor applied to the integral group. It is the group of the ${st.p}-completed ` +
          `sphere when the group one degree lower is finitely generated too (no Hom(ℤ/${st.p}^∞, π_{n−1}) term); ` +
          "the atlas does not check that here.",
      );
  }
  if (cv.warn)
    facts.row(
      "Warning",
      "The proved value differs from the integral value localized (as W068 would say). One of them is wrong, or " +
        "the localizations are not the same.",
    );
  if (cv.kind === "none") {
    facts.row(
      "Not computed",
      `${cv.why}. ${cv.x ? "The cell shows the integral value." : "The cell shows nothing in this view."}`,
    );
    if (completed)
      facts.row(
        "Note",
        `Completing the sphere and completing this group may differ: π_n of the ${st.p}-completion sits between ` +
          `Ext(ℤ/${st.p}^∞, π_n) and Hom(ℤ/${st.p}^∞, π_{n−1}) (Ext and lim¹ terms), which is π_n ⊗ ℤ_${st.p} only ` +
          "for finitely generated groups.",
      );
  }
}

function filledRows({ D, st }, facts, { x, g, p }) {
  facts.row("Value", `nothing recorded on this base (${D.baseLabels[st.base]})`);
  facts.html(
    "Computed by the atlas",
    `${groupHtml(g)} — the ${p}-completion of the integral value ${D.html[x.h]} ` +
      `(${esc(statusWords(x))}; ${esc(sourceOf(D, x))})`,
  );
  facts.row(
    "Note",
    `For a finitely generated group this is its ${p}-primary part (a ℤ becomes ℤ_${p}). It is ` +
      `the group of the ${p}-completed sphere when the group one degree lower is finitely generated too, ` +
      "as it is for spheres; the integral base has the source.",
  );
}

/** The wild guess of a cell without a known value (empty, or open_unknown) on the base and level shown, last, after
 *  everything that is known (Konrad, 2026-12-07: in the drawer instead of a hover-only button over the grid). Muted,
 *  with the die ⚂ and the words "not mathematics", never in the colours of a value (as on /open/). */
function wildGuess({ D, st }, c) {
  const guess = c.g?.[`${st.level}|${st.base}`];
  if (!guess) return null;
  const value = typeset("span", "guess-val", D.html[guess[0]]);
  value.append(el("span", { className: "glyph", "aria-hidden": "true" }, "⚂")); // a die: not "?", which means open
  return el("p", "open-guess", value, " ", el("span", "legend", `not mathematics: ${D.why[guess[1]]}`));
}

/** "nonzero; contains ℤ/24; surjects onto ℤ/2 — note" (HTML) for a value's bounds [contains, surjects onto, note,
 *  nonzero, order]. combined (audit B2): [ℤ/N, its summands by prime, the items] where the open values' bounds at single primes
 *  combine (combinedBound in web/lib/groups.mjs); each bound with its source stays listed under "All values here". */
function boundsText(D, [contains, onto, note, nonzero, order], combined = null) {
  const together = combined
    ? [
        `contains ${D.html[combined[0]]} = ${D.html[combined[1]]} <span class="legend">(the bounds of ` +
          `${combined[2].length} results under “All values here” together)</span>`,
      ]
    : [];
  return boundsLine(
    !!nonzero,
    [
      ...together,
      ...contains.map((i) => `contains ${D.html[i]}`),
      ...onto.map((i) => `surjects onto ${D.html[i]}`),
      ...(order ? [order] : []),
    ],
    note,
  );
}

/** Every value known on the cell and base, best first: value, localization, status, verification, source. Ranking only
 *  decides the order (SPEC §13.11); the first is the one the grid shows. */
const allValues = (D, v) =>
  el("ol", "all-values", otherValue(D, v, v, true), ...v.al.map((x) => otherValue(D, v, x, false)));

function otherValue(D, shown, x, first) {
  // an open value with bounds says what is known instead of a bare "?" (the image of J in stem 23: ℤ/65520)
  const hasBounds = !first && x.bd && (x.bd[0].length || x.bd[1].length || x.bd[4]);
  const nonzero = !first && x.nz;
  const value = hasBounds ? boundsText(D, [x.bd[0], x.bd[1], null, 0, x.bd[4]]) : nonzero ? "≠ 0" : D.html[x.h];
  // such a value states a bound, not the group: "bound only", not "open" (M10: the image of J where the group is known)
  const isBound = x.st === "open_unknown" && (hasBounds || nonzero);
  const status = !isBound
    ? statusWords(x)
    : `bound only${x.ow ? ", concluded here" : ""}${shown.st === "open_unknown" ? "" : "; the group is the value above"}`;
  const item = D.items[x.i];
  const derived = x.d && derivedWords(x.d, D.levels);
  const along = x.hw?.m ?? x.vw; // the maps a copied value went along; "" where the rule or sequence says it all
  return el(
    "li",
    null,
    typeset("span", null, value),
    ` — ${x.lz ? x.lz.w.replace(/:.*$/, "") : "integral"}; ${status}, ${verifiedBy(D, x)}` +
      `${x.lq ? "; proved in Lean" : ""}; ${ORIGIN[x.o]}: `,
    item?.url ? el("a", { href: item.url }, item.title) : titleOf(D, x.i),
    along ? ` (along ${along})` : x.via && along === undefined ? ` (via ${titleOf(D, x.via)})` : null,
    derived ? `; ${derived}` : null,
    x.rq ? `; only with ${hypWords(D, x)}` : null,
  );
}

/** "Add information" and "Report a mistake" for this cell. */
function actions({ D, st }, c, v) {
  const q = new URLSearchParams();
  const about = { atlas: D.atlas, target: idx(c.t), source: idx(c.s), base: st.base, item: v?.i };
  for (const [k, x] of Object.entries(about)) if (x) q.set(k, x);
  const link = (text, className) => el("a", { href: `/contribute/?${q}`, className }, text);
  const add = link("Add information", "button");
  q.set("about", "mistake");
  return el("p", "actions", add, " ", link("Report a mistake"));
}

const template = (id) => document.getElementById(id);
const copyOf = (tpl) => tpl.content.cloneNode(true);

/** The statement with its citations (a template of the page), and the way to the item's page. */
function itemParts(D, v) {
  const tpl = template(`item-${v.i}`);
  const item = D.items[v.i];
  return [tpl && copyOf(tpl), item?.url && el("p", null, el("a", { href: item.url }, `Open the ${item.kind} page →`))];
}

const NOTE_HEADINGS = {
  numerology: "Why this number?",
  interpretation: "What it means",
  beyond: "Beyond the atlas",
  problem: "Problems about this cell",
};

/** The cell's own notes, then those of the cells suspension carries it to isomorphically, marked so; by kind. */
function noteParts(c) {
  const notes = [...(c.n || []).map((id) => [id, false]), ...(c.vn || []).map((id) => [id, true])]
    .map(([id, viaSuspension]) => [template(`note-${id}`), viaSuspension])
    .filter(([tpl]) => tpl);
  const parts = Object.entries(NOTE_HEADINGS).flatMap(([kind, heading]) => {
    const copies = notes
      .filter(([tpl]) => tpl.dataset.kind === kind)
      .map(([tpl, viaSuspension]) => {
        const note = copyOf(tpl);
        if (viaSuspension) note.querySelector("summary")?.prepend(el("span", "legend via", "via suspension "));
        return note;
      });
    return copies.length ? [el("h3", null, heading), ...copies] : [];
  });
  // who wrote them, as on /notes/ (UX review 2026-12-07)
  return parts.length ? [el("p", "legend notes-by", "Notes written by Claude from the cited passages."), ...parts] : [];
}

/** Corrections about this cell (SPEC §13.14, the errata collection): one line each, linked to its page under /corrections/. */
function correctionParts(c) {
  const errata = (c.er || []).map((id) => template(`erratum-${id}`)).filter(Boolean);
  return errata.length ? [el("h3", null, "Corrections"), ...errata.map(copyOf)] : [];
}

/** "Cite this cell" (cite.js; UX review 2026-12-06): the cell by atlas, base and indices, its stable address, release,
 *  commit and today's date, as text and as BibTeX, each with a copy button. Collapsed: the drawer is about the
 *  mathematics first. */
function citeCell(D, c, st) {
  const X = JSON.parse(document.getElementById("cite-data")?.textContent || "null");
  const box = el("details", "cite-cell");
  if (!X) return box;
  // the group as TeX (π_{6,4}(S^{3,2})): the cell's title TeX, since its HTML may be plain (no KaTeX annotation, M10)
  const group = c.tt || c.id;
  const query = st.base === parseState("", D).base ? "" : `?base=${encodeURIComponent(st.base)}`;
  const args = {
    key: `spheres:${D.atlas}:${c.id}`,
    url: `${X.origin}${X.path}${query}#cell=${c.id}`,
    release: X.release,
    commit: X.commit,
    date: X.date,
    accessed: today(),
  };
  const text = citePlain(X.cite, { ...args, title: `${texPlain(group)} over ${D.baseLabels[st.base]}, ${X.atlas}` });
  const bibtex = citeMisc(X.cite, { ...args, title: `$${group}$ over ${X.bases[st.base] || st.base}, ${X.atlasTex}` });
  const id = `cite-cell-${c.id}`;
  box.append(
    el("summary", null, "Cite this cell"),
    el("p", "legend", "Cite the sources first (above); this points readers to the atlas's cell as of this release."),
    el("p", { className: "cite-plain", id: `${id}-txt` }, text),
    el("pre", { id }, bibtex),
    el(
      "p",
      null,
      button("Copy BibTeX", (ev) => copyText(ev.currentTarget, bibtex)),
      " ",
      button("Copy as text", (ev) => copyText(ev.currentTarget, text)),
      " ",
    ),
  );
  return box;
}
