// The explorer: the grid of an atlas page, its controls and the console above it, the selected cell and its drawer.
// The grid's data are modules, assets/data/<name>.<hash>.js, beside this file's folder, written at build time (SPEC §9.13): the
// first is named by the table's data-src and names the others, which are loaded when they are needed. Every HTML string in them
// is a formula typeset by our own build (KaTeX, or plain HTML in KaTeX's fonts), never user input.
import { linkUrl } from "./cell-links.js";
import { cellButton, emptyButton, filledButton } from "./cells.js";
import { coefMark, coefWords, NEEDS_PRIME } from "./coef.js";
import { el, sayBeside, setAddress, typeset } from "./dom.js";
import { drawerBody } from "./drawer.js";
import { cellShows, correspond, counts, layout, parseState, rowName, serializeState, variantFor } from "./grid-core.js";
import { mountMap } from "./gridmap.js";
import { setHtml } from "./html.js";
import { reach } from "./reach.js";

const CHOICES = ["base", "level", "axes", "hl", "verif", "coef", "p"];

const pressed = (btn, on) => btn.setAttribute("aria-pressed", String(on));

/** What a data module holds. The browser loads each once. */
const load = async (name) => (await import(new URL(`../${name}`, import.meta.url).href)).default;

/** Load the grid's data and start the explorer. Until then, and if loading fails, the page shows the static grid of the
 *  default view, as without JavaScript. */
export async function loadGrid(table) {
  let explorer;
  try {
    explorer = new Explorer(table, await load(table.dataset.src));
    await explorer.loadPart(explorer.part);
  } catch {
    const note = document.querySelector(".nojs");
    if (note) {
      note.textContent =
        "The grid's data could not be loaded; the grid shows the default view. Reloading the page may help.";
      note.style.display = "block";
    }
    return;
  }
  explorer.start();
  document.documentElement.dataset.grid = "ready";
}

class Explorer {
  form = document.getElementById("controls");
  counter = document.getElementById("counter");
  drawer = document.getElementById("drawer");
  narrow = matchMedia("(max-width: 34rem)"); // the drawer is 30rem wide (05-explorer.css)
  copyLink = this.drawer.querySelector("[data-copy-link]");
  console = document.querySelector("nav.lcars:not(.subnav)");
  // The selected cell (SPEC §9.7): outlined in the grid, kept in the URL (#cell= with its drawer open, #sel= without),
  // and carried to the corresponding cell when the reader switches atlas in the console. `from` is the cell this one was
  // reached from in another atlas (&from=<atlas>:<id> in the hash), so that switching back returns to it. All in the
  // URL: the explorer stores nothing in the browser (SPEC §9.7, privacy page).
  // `sel` is a cell of the grid, `details` what the drawer needs of it, once that is loaded (detailsOf).
  sel = null;
  details = null;
  from = null;
  // A large grid is drawn up to a corner ([last x, last y]) and the rest when the reader gets there (grow): laying out
  // all of the unstable classical atlas takes more than a second (2026-12-25).
  // A phone starts with a smaller corner: laying out 2,600 cells took it two seconds more (2026-12-26). `parts` are the
  // limits in turn, null for no limit; `part` is where the grid stands, `loaded` the last one whose cells are here.
  parts = [null];
  part = 0;
  loaded = 0;
  drawn = { xs: [], ys: [] };
  tds = new Map(); // a cell of the data -> its td

  /** D: the data of this grid. */
  constructor(table, D) {
    Object.assign(this, { table, D });
    this.parts = [...D.corners, null];
    if (D.corners.length && !matchMedia("(max-width: 48rem)").matches) this.part = D.corners.length - 1;
    this.st = parseState(location.search, D);
  }

  // ---------- the data that is not loaded at the start ----------
  /** Load the cells of the grid's parts up to number `n`. */
  async loadPart(n) {
    const steps = await Promise.all(this.D.files.steps.slice(this.loaded, n).map(load));
    const first = n - steps.length;
    steps.forEach(({ cells, html }, i) => {
      if (first + i !== this.loaded) return; // came with another call
      this.D.cells.push(...cells);
      this.D.html.push(...html);
      this.loaded++;
    });
  }

  /** Everything known of a cell of the grid: {cell, D}, D with the formulas and texts that the cell's numbers mean. */
  async detailsOf(c) {
    const { files } = this.D;
    const [{ cells, ...texts }, items] = await Promise.all([load(files.details[c.f]), load(files.items)]);
    return { cell: cells[c.id], D: { ...this.D, ...texts, items } };
  }

  /** The cell with this id, or undefined; loads more of the grid until it is found. */
  async find(id) {
    for (;;) {
      const c = this.D.cells.find((x) => x.id === id);
      if (c || !this.parts[this.loaded]) return c;
      await this.loadPart(this.loaded + 1);
    }
  }

  start() {
    // Zoom and pan: the grid's box becomes a map. Only here, with the data loaded and in the same task as the first
    // drawing: a mounted map that is not yet drawn has no height, and the page below it jumped up and down again.
    this.map = mountMap(this.table.closest(".gridwrap"), this.table, this.drawer);
    this.map.grow = () => this.grow();
    this.map.whole = () => this.whole;
    // New boxes for the table: its way from the static grid to its place in the map is else counted as a layout shift
    // of the whole page whenever anything else moves in the same frame.
    this.table.style.display = "none";
    void this.table.offsetHeight;
    this.table.style.display = "";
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
    this.narrow.addEventListener("change", () => this.showDrawer());
    if (copyLink) {
      copyLink.hidden = false;
      copyLink.addEventListener("click", async () => {
        try {
          // the address of this cell in this view (base, filters), without the round-trip note: for sharing
          await navigator.clipboard.writeText(location.href.replace(/&from=.*$/, ""));
          sayBeside(copyLink, "Link copied");
        } catch {
          sayBeside(copyLink, "Copy it from the address bar");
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
    setAddress(location.pathname + location.search + hash);
  }

  update() {
    const { st, console: lc } = this;
    const query = serializeState(st, this.D);
    setAddress(location.pathname + query + location.hash);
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
    this.details = null;
    this.say(null);
    this.setHash(this.selHash(open));
    this.markSelected();
    this.retarget();
    this.detailsOf(c).then(
      (details) => {
        if (this.sel !== c) return;
        this.details = details;
        this.retarget();
      },
      () => {}, // the drawer says it
    );
  }

  /** Bring the selected cell into view. If it is not drawn yet, the browser first shows what stands (the drawer with the
   *  answer), then the rest of the grid is drawn: on a slow processor that takes ten seconds (2026-12-26). */
  showSelected(smooth) {
    const c = this.sel;
    const show = () => this.map.show(this.table.querySelector("td.selected"), smooth);
    if (this.tds.has(c) || this.whole) return show();
    requestAnimationFrame(() =>
      setTimeout(async () => {
        while (this.sel === c && !this.tds.has(c) && (await this.grow()));
        if (this.sel !== c) return;
        this.markSelected();
        show();
      }),
    );
  }

  unselect() {
    this.sel = this.details = this.from = null;
    this.setHash("");
    this.markSelected();
    this.retarget();
  }

  selHash(open) {
    const { sel, from } = this;
    return `#${open ? "cell" : "sel"}=${sel.id}${from ? `&from=${from.atlas}:${from.id}` : ""}`;
  }

  async openFromHash() {
    const { hash } = location;
    const m = hash.match(/^#(cell|sel)=((?:inf|[-0-9._])+)(?:&from=([a-z0-9_]+):((?:inf|[-0-9._])+))?$/);
    let c = null;
    try {
      c = m && (await this.find(m[2]));
    } catch {
      this.say("The rest of the grid could not be loaded. Reloading the page may help.");
      return;
    }
    if (location.hash !== hash) return; // the reader opened another cell meanwhile
    if (!c) return this.sayNoCell(hash);
    this.from = m[3] ? { atlas: m[3], id: m[4] } : null;
    if (m[1] === "cell") this.openDrawer(c, false);
    else {
      this.showDrawer(false);
      this.select(c, false);
      this.showSelected(false);
    }
  }

  /** An address that names no cell of this table (a mistyped or outdated link) says so above the grid. */
  sayNoCell(hash) {
    const id = /^#(?:cell|sel)=([^&]*)/.exec(hash)?.[1];
    if (id === undefined) return this.say(null);
    const { D, st } = this;
    const { x, y } = D.ranges[st.axes];
    const [xLabel, yLabel] = D.modeLabels[st.axes];
    const columns = `${xLabel} from ${x[0]} to ${x[1]}`;
    const rows = yLabel ? ` and ${yLabel} from ${rowName(y[0], D.rowNames)} to ${rowName(y[1], D.rowNames)}` : "";
    this.say(`There is no cell “${id.slice(0, 40)}” in this table. It covers ${columns}${rows}.`);
  }

  /** A line above the grid; null takes it away. */
  say(words) {
    this.noCell?.remove();
    this.noCell = words && el("p", { className: "no-cell", role: "status" }, words);
    if (words) this.table.closest(".gridwrap").before(this.noCell);
  }

  /** A click on a cell: where the reader came from no longer counts. */
  open(c) {
    this.from = null;
    this.openDrawer(c);
  }

  /** Opens the drawer at once, with the cell's indices, and fills it when the cell's details are there. */
  async openDrawer(c, smooth = true) {
    const { drawer, copyLink, st, console } = this;
    if (copyLink) copyLink.textContent = "Copy link";
    this.showDrawer(true); // before select(): the atlas buttons then carry the open drawer along
    this.select(c, true);
    const title = drawer.querySelector(".drawer-title");
    const body = drawer.querySelector("[data-body]");
    title.textContent = c.coords;
    body.replaceChildren(el("p", "legend", "Loading…"));
    drawer.setAttribute("aria-busy", "true");
    drawer.querySelector("[data-close]").focus();
    // clear of the drawer, which lies over the map's right part; a cell that is not drawn yet comes after the answer
    const drawn = this.tds.has(c);
    if (drawn) this.showSelected(smooth);
    const opened = (this.opened = {});
    const cards = document.getElementById("cards") ? null : this.loadCards();
    let details = null;
    try {
      details = await this.detailsOf(c);
    } catch {
      /* said below */
    }
    if (this.opened !== opened) return; // another cell was opened meanwhile
    drawer.removeAttribute("aria-busy");
    if (!drawn) this.showSelected(smooth);
    if (!details) {
      body.replaceChildren(el("p", null, "The details of this cell could not be loaded. Reloading the page may help."));
      return;
    }
    const { cell, D } = details;
    setHtml(title, D.html[cell.title]);
    // the value the cell shows (outside the ℚ view not a rationalized one where another exists), else the cell's
    const { v, full, filled } = cellShows(cell, st, D.fill);
    const write = () => {
      body.replaceChildren(...drawerBody({ D, st, console }, cell, filled ? null : v || full, filled));
      reach(drawer);
    };
    write();
    // the statement, the notes and the corrections come with the page's cards, a moment later for the first cell
    await cards;
    if (cards && this.opened === opened) write();
  }

  /** The templates the drawer copies, put into the page once. If they do not load, the drawer still has the value, its
   *  source and the link to the page of the entry. */
  loadCards() {
    this.cards ??= load(this.table.dataset.cards).then(
      (cards) => {
        const box = typeset("div", null, cards);
        box.id = "cards";
        box.hidden = true;
        document.body.append(box);
      },
      () => {
        this.cards = null; // the next cell tries again
      },
    );
    return this.cards;
  }

  /** On a narrow screen the open drawer covers the page: what lies under it cannot be reached then (Tab went to cells that
   *  nobody saw). */
  showDrawer(on = !this.drawer.hidden) {
    this.drawer.hidden = !on;
    const covers = on && this.narrow.matches;
    for (let e = this.drawer; e !== document.body; e = e.parentElement)
      for (const other of e.parentElement.children)
        if (other !== e && !other.matches("script, template")) other.inert = covers;
  }

  /** Closing the drawer keeps the selection; Escape once more (or opening another cell) moves it. */
  closeDrawer() {
    this.showDrawer(false);
    if (!this.sel) return;
    this.setHash(this.selHash(false));
    this.retarget();
    this.table.querySelector("td.selected button")?.focus();
  }

  // ---------- the grid ----------
  render() {
    const { D, table, sel, st: s } = this;
    const [xName, yName] = D.modes[s.axes];
    const [, yLabel] = D.modeLabels[s.axes];
    this.drawn = { xs: [], ys: [] };
    this.tds.clear();
    if (sel) while (!this.inPart(...sel.xy[s.axes])) this.part++;
    table.replaceChildren(this.caption(s));
    table
      .createTHead()
      .insertRow()
      .append(el("th", { scope: "col" }, yLabel ? `${yName} \\ ${xName}` : xName));
    table.createTBody();
    this.fill();
    this.markSelected(false);
    this.count(s);
    this.map.refresh();
  }

  get whole() {
    return !this.parts[this.part];
  }

  /** Is a place in the part of the grid that is drawn? */
  inPart(x, y) {
    const [lastX, lastY] = this.parts[this.part] ?? [Infinity, Infinity];
    return x <= lastX && y <= lastY;
  }

  /** Add the columns and rows that are to be drawn and are not yet: columns at the right, rows (the largest index
   *  first) at the top. What stands already stays as it is, with its focus. */
  fill() {
    const { D, table, st: s, drawn } = this;
    const all = layout(D.cells, s.axes, D.ranges);
    const [, yLabel] = D.modeLabels[s.axes];
    const xs = this.whole ? all.xs : all.xs.filter((x) => this.inPart(x, all.ys.at(-1)));
    const ys = this.whole ? all.ys : all.ys.filter((y) => this.inPart(all.xs[0], y));
    const newXs = xs.slice(drawn.xs.length);
    const newYs = ys.slice(0, ys.length - drawn.ys.length);
    const add = (row, y, columns) => {
      for (const x of columns) this.fillCell(row.insertCell(), all.at.get(`${x},${y}`), s);
    };
    const body = table.tBodies[0];
    table.tHead.rows[0].append(...newXs.map((x) => el("th", { scope: "col" }, String(x))));
    [...body.rows].forEach((row, i) => add(row, drawn.ys[i], newXs));
    newYs.forEach((y, i) => {
      const row = body.insertRow(i);
      row.append(el("th", { scope: "row" }, yLabel ? rowName(y, D.rowNames) : ""));
      add(row, y, xs);
    });
    this.drawn = { xs, ys };
  }

  /** Draw the next part of a large grid. Returns whether there was any; a promise of that where its cells are still to be
   *  loaded. */
  grow() {
    if (this.whole) return false;
    const next = this.part + 1;
    if (next > this.loaded)
      return this.loadPart(next).then(
        () => this.part >= next || this.grow(), // another call may have drawn it
        () => false, // the next move tries again
      );
    this.part = next;
    this.fill();
    this.table.caption.replaceWith(this.caption(this.st));
    this.map.grown();
    return true;
  }

  /** Outline the selected cell and its row and column numbers, without drawing the grid anew. */
  markSelected(measure = true) {
    const { table, sel, drawn } = this;
    for (const e of table.querySelectorAll(".selected")) e.classList.remove("selected");
    table.querySelector("button[aria-current]")?.removeAttribute("aria-current");
    const td = this.tds.get(sel);
    if (td) {
      const [x, y] = sel.xy[this.st.axes];
      td.classList.add("selected");
      td.querySelector("button")?.setAttribute("aria-current", "true");
      table.tHead.rows[0].cells[drawn.xs.indexOf(x) + 1].classList.add("selected");
      table.tBodies[0].rows[drawn.ys.indexOf(y)].cells[0].classList.add("selected");
    }
    if (!measure) return;
    this.map.measure();
    this.map.draw();
  }

  fillCell(td, c, s) {
    const { D } = this;
    if (!c) {
      td.className = "empty";
      return;
    }
    if (c.id === D.start) td.dataset.start = "";
    this.tds.set(c, td);
    const { full, v, filled } = cellShows(c, s, D.fill);
    if (filled) td.append(filledButton(this, c, filled, s));
    else if (v) td.append(cellButton(this, c, v, s));
    else {
      td.classList.add("empty");
      td.append(emptyButton(this, c, full));
    }
  }

  caption(s) {
    const { D } = this;
    const [xLabel, yLabel] = D.modeLabels[s.axes];
    const [xName, yName] = D.modes[s.axes];
    const coefficients =
      s.coef === "Z"
        ? ""
        : `, ${coefWords(s.coef, s.p)}; a value proved for it where a source gives one, else computed by the atlas ` +
          `from an explicit integral value (mark ${coefMark(s.coef, s.p)}), else the integral value (mark ℤ)`;
    return el(
      "caption",
      null,
      `Columns: ${xLabel}${yLabel ? `; rows: ${yLabel}` : ""}. Showing ${s.level === "sheaf" ? "sheaves" : "groups"} ` +
        `over ${D.baseLabels[s.base]}${coefficients}. `,
      this.whole
        ? ""
        : `Drawn up to ${xName} = ${this.parts[this.part][0]} and ${yName} = ${this.parts[this.part][1]} so far; “Whole grid”, or moving past the edge, ` +
            "adds the rest. ",
      el("a", { href: "/conventions/" }, "Indexing conventions"),
      ".",
    );
  }

  /** The counter's line. The build counted the views without filters; for the others all cells must be here. */
  async count(s) {
    const { D } = this;
    const { base, level } = parseState("", D);
    const plain = !serializeState({ ...s, base, level }, D);
    let words = "";
    try {
      if (!plain) await this.loadPart(this.parts.length - 1);
      words = this.countWords(s, plain, s.techs.size ? await load(D.files.items) : {});
    } catch {
      /* no line */
    }
    if (this.st === s) this.counter.textContent = words;
  }

  countWords(s, plain, items) {
    const { D } = this;
    const techs = [...s.techs];
    const shown = plain && D.counts[`${s.level}|${s.base}`];
    const n = plain ? { shown } : counts(D.cells, items, s, D.chars);
    if (!techs.length)
      return `${n.shown} cells shown here; ${D.itemCount} catalogued results in all atlases. Select techniques to highlight.`;
    return (
      `${n.hit} of ${n.shown} shown cells and ${n.itemHit} of ${n.items} catalogued results involve ` +
      `${techs.join(" or ")}${s.hl === "primary" ? " as a primary technique." : "."}`
    );
  }

  // ---------- the console: its buttons set the form, atlas buttons are links ----------
  setupConsole() {
    const { console: lc, form } = this;
    for (const n of lc.querySelectorAll("[data-js]")) n.hidden = false;
    this.setupFold();
    for (const k of ["base", "level", "coef"])
      for (const b of lc.querySelectorAll(`button[data-${k}]`)) {
        b.addEventListener("click", () => {
          form.elements.namedItem(k).value = b.dataset[k];
          this.formChanged();
        });
      }
    // The prime of ℤ₍ₚ₎ and ∧ₚ (SPEC §9.9).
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

  /** Where the selected cell goes in another atlas: its recorded link, or null (also until the cell's details are there). */
  target(atlas) {
    const { details, st, from } = this;
    const cell = details?.cell;
    return cell ? correspond(cell, variantFor(cell, st), st, atlas, from?.atlas === atlas ? from.id : null) : null;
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
}
