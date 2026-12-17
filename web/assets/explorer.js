// The explorer: the grid of an atlas page, its controls and the console above it, the selected cell and its drawer.
// The grid's data is a module beside this file, assets/data/<name>.<hash>.js, named by the table's data-src (the
// console's previews: data-preview), written at build time; every HTML string in it is a formula typeset by our own
// build (KaTeX, or plain HTML in KaTeX's fonts), never user input.
import { linkUrl } from "./cell-links.js";
import { cellButton, emptyButton, filledButton } from "./cells.js";
import { coefMark, coefWords, NEEDS_PRIME } from "./coef.js";
import { el, typeset } from "./dom.js";
import { drawerBody } from "./drawer.js";
import { cellShows, correspond, counts, layout, parseState, rowName, serializeState, variantFor } from "./grid-core.js";
import { mountMap } from "./gridmap.js";
import { mountVotes } from "./votes.js";
import { GLYPH } from "./words.js";

const CHOICES = ["base", "level", "axes", "hl", "verif", "coef", "p"];
// A pointer only passing over the console on its way to the grid previews nothing: it has to rest this long on a button.
const REST_MS = 250;
const LEAVE_MS = 90;

const pressed = (btn, on) => btn.setAttribute("aria-pressed", String(on));

/** Load the grid's data (and the console's previews, shared by every atlas page) and start the explorer. Until then,
 *  and if loading fails, the page shows the static grid of the default view, as without JavaScript. */
export async function loadGrid(table) {
  const load = (name) => import(new URL(`data/${name}`, import.meta.url).href).then((m) => m.default);
  const { src, preview } = table.dataset;
  let data;
  try {
    data = await Promise.all([load(src), preview ? load(preview).catch(() => null) : null]);
  } catch {
    const note = document.querySelector(".nojs");
    if (note) {
      note.textContent =
        "The grid's data could not be loaded; the grid shows the default view. Reloading the page may help.";
      note.style.display = "block";
    }
    return;
  }
  new Explorer(table, ...data).start();
  document.documentElement.dataset.grid = "ready";
}

class Explorer {
  form = document.getElementById("controls");
  counter = document.getElementById("counter");
  drawer = document.getElementById("drawer");
  copyLink = this.drawer.querySelector("[data-copy-link]");
  console = document.querySelector("nav.lcars:not(.subnav)");
  consoleStatus = document.getElementById("lc-status");
  // The heading names the previewed atlas while a console preview shows; render() puts it back.
  heading = document.querySelector(".atlas-heading");
  ownHeading = this.heading?.innerHTML;
  // The selected cell (SPEC §13.8): outlined in the grid, kept in the URL (#cell= with its drawer open, #sel= without),
  // and carried to the corresponding cell when the reader switches atlas in the console. `from` is the cell this one was
  // reached from in another atlas (&from=<atlas>:<id> in the hash), so that switching back returns to it. All in the
  // URL: the explorer stores nothing in the browser (SPEC §13.8, privacy page).
  sel = null;
  from = null;

  /** D: the data of this grid; P: the console's previews, or null. */
  constructor(table, D, P) {
    Object.assign(this, { table, D, P });
    this.map = mountMap(table.closest(".gridwrap"), table, this.drawer); // zoom and pan: the grid's box becomes a map
    this.st = parseState(location.search, D);
  }

  start() {
    this.form.hidden = false;
    document.querySelectorAll(".nojs").forEach((n) => n.remove());
    this.writeForm();
    if (this.console) this.setupConsole();
    this.listen();
    this.update();
    // Rows run top-down from the largest index, so the map starts at its start cell, where the small spheres and stems
    // are: π₁(S¹), π₁,₁(S¹,¹) (UX review 2026-12-07: it opened at n = 35…26); without one, at its bottom-left corner
    // (gridmap.js, start). A cell in the address is brought into view instead (openFromHash).
    this.openFromHash();
    window.addEventListener("hashchange", () => this.openFromHash());
  }

  listen() {
    const { form, drawer, copyLink } = this;
    const changed = () => this.formChanged();
    form.addEventListener("change", changed);
    form.addEventListener("submit", (ev) => ev.preventDefault());
    form.querySelector("[data-clear-tech]")?.addEventListener("click", () => {
      for (const box of form.querySelectorAll('input[name="tech"]')) box.checked = false;
      changed();
    });
    drawer.querySelector("[data-close]").addEventListener("click", () => this.closeDrawer());
    if (copyLink) {
      copyLink.hidden = false;
      copyLink.addEventListener("click", async () => {
        try {
          // the address of this cell in this view (base, filters), without the round-trip note: for sharing
          await navigator.clipboard.writeText(location.href.replace(/&from=.*$/, ""));
          copyLink.textContent = "Link copied";
        } catch {
          copyLink.textContent = "Copy it from the address bar";
        }
      });
    }
    // The sphere selector next to the heading is a popover: a click elsewhere or Escape closes it.
    const pick = document.querySelector("details.sphere-pick");
    document.addEventListener("click", (ev) => {
      if (pick?.open && !pick.contains(ev.target)) pick.open = false;
    });
    document.addEventListener("keydown", (ev) => {
      if (ev.key !== "Escape") return;
      if (pick?.open) {
        pick.open = false;
        pick.querySelector("summary").focus();
      } else if (!drawer.hidden) this.closeDrawer();
      else if (this.sel) this.unselect();
    });
  }

  // ---------- the state: the form, the address and the console show the same ----------
  formChanged() {
    this.st = this.readForm();
    this.update();
  }

  readForm() {
    const f = new FormData(this.form);
    const q = new URLSearchParams();
    for (const k of CHOICES) if (f.get(k)) q.set(k, f.get(k));
    q.set("status", f.getAll("status").join(","));
    q.set("tech", f.getAll("tech").join(","));
    return parseState(`?${q}`, this.D);
  }

  writeForm() {
    const { form, st } = this;
    for (const k of CHOICES)
      for (const input of form.querySelectorAll(`[name="${k}"]`)) {
        if (input.tagName === "SELECT" || input.type === "hidden") input.value = st[k];
        else if (input.type === "radio") input.checked = input.value === st[k];
      }
    for (const box of form.querySelectorAll('input[name="status"]')) box.checked = st.statuses.has(box.value);
    for (const box of form.querySelectorAll('input[name="tech"]')) box.checked = st.techs.has(box.value);
  }

  setHash(hash) {
    history.replaceState(null, "", location.pathname + location.search + hash);
  }

  update() {
    const { st, console: lc } = this;
    const query = serializeState(st, this.D);
    history.replaceState(null, "", location.pathname + query + location.hash);
    for (const a of document.querySelectorAll("a[data-keep-state]")) a.href = a.dataset.path + query;
    for (const k of ["base", "level", "coef"])
      for (const b of lc?.querySelectorAll(`button[data-${k}]`) ?? []) pressed(b, b.dataset[k] === st[k]);
    const prime = lc?.querySelector("select[data-prime]");
    if (prime) {
      prime.value = String(st.p);
      prime.disabled = !NEEDS_PRIME.has(st.coef);
    }
    this.render();
    this.retarget();
    this.foldSummary();
    // the atlas page's Completeness line for the base and level the grid shows
    for (const line of document.querySelectorAll("[data-complete] [data-view]"))
      line.hidden = line.dataset.view !== `${st.level}|${st.base}`;
  }

  // ---------- the selection and the drawer ----------
  select(c, open) {
    this.sel = c;
    this.setHash(this.selHash(open));
    this.render();
    this.retarget();
  }

  unselect() {
    this.sel = this.from = null;
    this.setHash("");
    this.render();
    this.retarget();
  }

  selHash(open) {
    const { sel, from } = this;
    return `#${open ? "cell" : "sel"}=${sel.id}${from ? `&from=${from.atlas}:${from.id}` : ""}`;
  }

  openFromHash() {
    const m = location.hash.match(/^#(cell|sel)=((?:inf|[-0-9._])+)(?:&from=([a-z0-9_]+):((?:inf|[-0-9._])+))?$/);
    const c = m && this.D.cells.find((x) => x.id === m[2]);
    if (!c) return;
    this.from = m[3] ? { atlas: m[3], id: m[4] } : null;
    if (m[1] === "cell") {
      // the value the cell shows (outside the ℚ view not a rationalized one where another exists), else the cell's
      const { v, full, filled } = cellShows(c, this.st, this.D.fill);
      this.openDrawer(c, v || full, v || full ? null : filled);
    } else {
      this.drawer.hidden = true;
      this.select(c, false);
    }
    // bring the outlined cell into view on the map
    this.map.show(this.table.querySelector("td.selected"), false);
  }

  /** A click on a cell: where the reader came from no longer counts. */
  open(c, v, filled) {
    this.from = null;
    this.openDrawer(c, v, filled);
  }

  openDrawer(c, v, filled = null) {
    const { drawer, copyLink } = this;
    if (copyLink) copyLink.textContent = "Copy link";
    drawer.hidden = false; // before select(): the atlas buttons then carry the open drawer along
    this.select(c, true);
    this.map.show(this.table.querySelector("td.selected")); // clear of the drawer, which lies over the map's right part
    drawer.querySelector(".drawer-title").innerHTML = this.D.html[c.title];
    const body = drawer.querySelector("[data-body]");
    body.replaceChildren(...drawerBody(this, c, v, filled));
    drawer.querySelector("[data-close]").focus();
    mountVotes(body);
  }

  /** Closing the drawer keeps the selection; Escape once more (or opening another cell) moves it. */
  closeDrawer() {
    this.drawer.hidden = true;
    if (!this.sel) return;
    this.setHash(this.selHash(false));
    this.retarget();
    this.table.querySelector("td.selected button")?.focus();
  }

  // ---------- the grid ----------
  render(s = this.st) {
    const { D, table, heading, sel } = this;
    const { xs, ys, at } = layout(D.cells, s.axes, D.ranges);
    const [xName, yName] = D.modes[s.axes];
    const [xLabel, yLabel] = D.modeLabels[s.axes];
    const [sx, sy] = sel ? sel.xy[s.axes] : [];
    if (heading?.classList.contains("previewing")) {
      heading.innerHTML = this.ownHeading;
      heading.classList.remove("previewing");
    }
    table.classList.remove("preview");
    table.replaceChildren(this.caption(s, xLabel, yLabel));
    const colHead = (text, on) => el("th", { scope: "col", className: on ? "selected" : null }, text);
    table
      .createTHead()
      .insertRow()
      .append(colHead(yLabel ? `${yName} \\ ${xName}` : xName), ...xs.map((x) => colHead(String(x), x === sx)));
    const body = table.createTBody();
    for (const y of ys) {
      const row = body.insertRow();
      row.append(el("th", { scope: "row", className: y === sy ? "selected" : null }, yLabel ? rowName(y, D.rowNames) : ""));
      for (const x of xs) this.fillCell(row.insertCell(), at.get(`${x},${y}`), s);
    }
    this.counter.textContent = this.countWords(s);
    this.map.refresh();
  }

  fillCell(td, c, s) {
    const { D } = this;
    if (!c) {
      td.className = "empty";
      return;
    }
    if (c.id === D.start) td.dataset.start = "";
    if (c === this.sel) td.classList.add("selected");
    const { full, v, filled } = cellShows(c, s, D.fill);
    if (filled) td.append(filledButton(this, c, filled, s));
    else if (v) td.append(cellButton(this, c, v, s));
    else {
      td.classList.add("empty");
      td.append(emptyButton(this, c, full));
    }
  }

  caption(s, xLabel, yLabel) {
    const coefficients =
      s.coef === "Z"
        ? ""
        : `, ${coefWords(s.coef, s.p)}; a value proved for it where a source gives one, else computed by the atlas ` +
          `from an explicit integral value (mark ${coefMark(s.coef, s.p)}), else the integral value (mark ℤ)`;
    return el(
      "caption",
      null,
      `Columns: ${xLabel}${yLabel ? `; rows: ${yLabel}` : ""}. Showing ${s.level === "sheaf" ? "sheaves" : "groups"} ` +
        `over ${this.D.baseLabels[s.base]}${coefficients}. `,
      el("a", { href: "/conventions/" }, "Indexing conventions"),
      ".",
    );
  }

  countWords(s) {
    const { D, st } = this;
    const n = counts(D.cells, D.items, s, D.chars);
    const techs = [...st.techs];
    if (!techs.length)
      return `${n.shown} cells shown here; ${n.items} catalogued results in all atlases. Select techniques to highlight.`;
    return (
      `${n.hit} of ${n.shown} shown cells and ${n.itemHit} of ${n.items} catalogued results involve ` +
      `${techs.join(" or ")}${st.hl === "primary" ? " as a primary technique." : "."}`
    );
  }

  // ---------- the console: a click chooses (atlas buttons are links); with previews, hover shows ----------
  setupConsole() {
    const { console: lc, form, P } = this;
    for (const n of lc.querySelectorAll("[data-js]")) n.hidden = false;
    this.setupFold();
    for (const a of lc.querySelectorAll("a[data-atlas]")) {
      if (a.getAttribute("aria-current") === "page") this.previewOn(a, () => this.endPreview());
      else if (P?.atlases[a.dataset.atlas]) this.previewOn(a, () => this.previewAtlas(a.dataset.atlas));
    }
    for (const k of ["base", "level", "coef"])
      for (const b of lc.querySelectorAll(`button[data-${k}]`)) {
        const val = b.dataset[k];
        this.previewOn(b, () => {
          const kept = val === this.st[k];
          lc.dataset.mode = kept ? "" : "preview";
          this.consoleStatus.replaceChildren(kept ? "" : `Preview: ${b.textContent}. Click to keep.`);
          this.render({ ...this.st, [k]: val });
        });
        b.addEventListener("click", () => {
          form.elements.namedItem(k).value = val;
          lc.dataset.mode = "";
          this.consoleStatus.replaceChildren();
          this.formChanged();
        });
      }
    // The prime of ℤ₍ₚ₎ and ∧ₚ (SPEC §13.15).
    lc.querySelector("select[data-prime]")?.addEventListener("change", (ev) => {
      form.elements.namedItem("p").value = ev.target.value;
      this.formChanged();
    });
  }

  /** On a phone the console starts folded. */
  setupFold() {
    const toggle = this.console.querySelector("[data-lc-toggle]");
    if (!toggle) return;
    const set = (open) => {
      toggle.setAttribute("aria-expanded", String(open));
      this.console.toggleAttribute("data-folded", !open);
    };
    set(!window.matchMedia("(max-width: 40rem)").matches);
    toggle.addEventListener("click", () => set(toggle.getAttribute("aria-expanded") !== "true"));
  }

  /** The one line a folded console shows (phones): atlas, base, view. */
  foldSummary() {
    const { console: lc, st } = this;
    const out = lc?.querySelector("[data-lc-summary]");
    if (!out) return;
    const words = (selector) =>
      [...(lc.querySelector(selector)?.querySelectorAll("span") || [])].map((x) => x.textContent).join(" ");
    out.textContent = [
      words('a[aria-current="page"]'),
      words('button[data-base][aria-pressed="true"]'),
      words('button[data-level][aria-pressed="true"]'),
      st.coef === "Z" ? "" : coefMark(st.coef, st.p),
    ]
      .filter(Boolean)
      .join(" · ");
  }

  /** Where the selected cell goes in another atlas: its recorded link, or null. */
  target(atlas) {
    const { sel, st, from } = this;
    return sel ? correspond(sel, variantFor(sel, st), st, atlas, from?.atlas === atlas ? from.id : null) : null;
  }

  /** Atlas buttons lead to the corresponding cell, with its drawer open if the drawer is open here. */
  retarget() {
    for (const a of this.console?.querySelectorAll("a[data-atlas]") ?? []) {
      if (a.getAttribute("aria-current") === "page") continue;
      a.dataset.home ??= a.getAttribute("href");
      const l = this.target(a.dataset.atlas);
      if (!l) {
        a.href = a.dataset.home;
        continue;
      }
      const url = linkUrl(this, l);
      a.href = `${this.drawer.hidden ? url.replace("#cell=", "#sel=") : url}&from=${this.D.atlas}:${this.sel.id}`;
    }
  }

  // ---------- previews ----------
  /** `show` after the pointer has rested on the button. Once a preview shows, the next button shows at once; keyboard
   *  focus shows at once. */
  previewOn(btn, show) {
    if (!this.P) return; // built without previews (web/site/config.mjs PREVIEWS)
    const now = () => {
      clearTimeout(this.timer);
      show();
    };
    const later = (f, ms) => {
      clearTimeout(this.timer);
      this.timer = setTimeout(f, ms);
    };
    const back = () => later(() => this.endPreview(), LEAVE_MS);
    btn.addEventListener("pointerenter", () => (this.console.dataset.mode ? now() : later(show, REST_MS)));
    btn.addEventListener("focus", now);
    btn.addEventListener("pointerleave", back);
    btn.addEventListener("blur", back);
  }

  endPreview() {
    this.console.dataset.mode = "";
    this.consoleStatus.replaceChildren();
    this.render();
  }

  /** Another atlas in the place of this one, while the pointer rests on its button. */
  previewAtlas(id) {
    const { D, P, heading, table } = this;
    const p = P.atlases[id];
    const sphere = p.sphere === null ? null : P.html[p.sphere];
    const l = this.target(id);
    this.console.dataset.mode = "preview";
    const status = [
      `Preview: ${p.label}`,
      typeset("span", null, sphere === null ? "" : ` ${sphere}`),
      `, ${p.level} over ${p.base}. Click to open.`,
    ];
    if (l)
      status.push(
        ` ${l.pv ? "Outlined" : "Selected there"}: `,
        typeset("span", null, D.html[l.g]),
        ` (${l.dir === "out" ? "→" : "←"} ${l.label}).`,
      );
    else if (this.sel) status.push(" No recorded map takes the selected cell there.");
    this.consoleStatus.replaceChildren(...status);
    if (heading) {
      heading.classList.add("previewing");
      heading.innerHTML =
        '<span class="pv-tag">Preview</span> ' + (sphere === null ? "" : `${sphere} <span class="legend">in</span> `);
      heading.append(p.label);
    }
    table.classList.add("preview");
    fillPreview(table, p, P.html, l?.pv ?? []);
    this.counter.textContent = "";
    this.map.refresh();
  }
}

/** The grid of a previewed atlas, with the cell [sx, sy] outlined that the selected one goes to. */
function fillPreview(table, p, html, [sx, sy]) {
  table.replaceChildren(
    el("caption", null, `Preview of ${p.label}. Columns: ${p.xl}${p.yl ? `; rows: ${p.yl}` : ""}.`),
  );
  const at = new Map(p.cells.map((c) => [`${c[0]},${c[1]}`, c]));
  const [xMin, xMax] = p.range.x;
  const [yMin, yMax] = p.range.y;
  const xs = Array.from({ length: xMax - xMin + 1 }, (_, i) => xMin + i);
  const head = (text, on) => el("th", on ? "selected" : null, text);
  table
    .createTHead()
    .insertRow()
    .append(el("th"), ...xs.map((x) => head(String(x), x === sx)));
  const body = table.createTBody();
  for (let y = yMax; y >= yMin; y--) {
    const row = body.insertRow();
    row.append(head(p.yl ? rowName(y, p.rowNames) : "", y === sy));
    for (const x of xs) {
      const td = row.insertCell();
      const c = at.get(`${x},${y}`);
      if (x === sx && y === sy) td.classList.add("selected");
      // [x, y] alone: a cell with links to other atlases only
      if (!c || c.length === 2) {
        td.classList.add("empty");
        if (c) td.append(el("span", "cell linkonly", "·"));
        continue;
      }
      td.append(previewCell(c, html));
    }
  }
}

function previewCell([, , value, status, origin, fallback, localization], html) {
  const cls = `cell${fallback ? " fallback" : ""}${localization ? " partial" : ""}`;
  const cell = typeset("span", cls, html[value]);
  Object.assign(cell.dataset, { status, origin });
  if (localization) cell.append(el("span", "loc", localization));
  cell.append(el("span", "glyph", (origin === "transport" ? "↔" : "") + GLYPH[status]));
  return cell;
}
