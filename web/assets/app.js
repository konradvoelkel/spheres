// Explorer behaviour. Data comes from <script type="application/json" id="grid-data"> written at
// build time; every HTML string in it is KaTeX output produced by our own build, never user input.
import { parseState, serializeState, variantFor, layout, techClass, visible, counts, STATUSES } from "./grid-core.js";

const GLYPH = { proved: "✓", conditional: "◐", conjecture: "◇", open_unknown: "?" };
const STATUS_LABEL = { proved: "proved", conditional: "conditional", conjecture: "conjecture", open_unknown: "open / unknown" };
const DERIVED = {
  evaluation: "value on the base, from the sheaf by a cited evaluation",
  formal: "sections of the sheaf over the base (not evaluated further)",
  constant: "constant sheaf: same group over every base",
  zero: "zero sheaf",
};

const dataEl = document.getElementById("grid-data");
if (dataEl) initGrid(JSON.parse(dataEl.textContent));
initCopy();

function initGrid(D) {
  const form = document.getElementById("controls");
  const table = document.getElementById("grid");
  const counter = document.getElementById("counter");
  const drawer = document.getElementById("drawer");
  form.hidden = false;
  const filters = document.getElementById("filters");
  if (filters && window.matchMedia("(max-width: 56rem)").matches) filters.open = false;
  document.querySelectorAll(".nojs").forEach((n) => n.remove());
  let st = parseState(location.search, D.bases, D.techniques);
  writeForm(st);

  form.addEventListener("change", () => { st = readForm(); update(); });
  form.addEventListener("submit", (ev) => ev.preventDefault());
  form.querySelector("[data-clear-tech]")?.addEventListener("click", () => {
    form.querySelectorAll('input[name="tech"]').forEach((x) => { x.checked = false; });
    st = readForm(); update();
  });
  drawer.querySelector("[data-close]").addEventListener("click", closeDrawer);
  document.addEventListener("keydown", (ev) => { if (ev.key === "Escape" && !drawer.hidden) closeDrawer(); });
  update();

  function readForm() {
    const f = new FormData(form);
    const q = new URLSearchParams();
    for (const k of ["base", "level", "axes", "hl", "verif"]) q.set(k, f.get(k));
    q.set("status", f.getAll("status").join(","));
    q.set("tech", f.getAll("tech").join(","));
    return parseState("?" + q.toString(), D.bases, D.techniques);
  }

  function writeForm(s) {
    for (const k of ["base", "level", "axes", "hl", "verif"]) {
      form.querySelectorAll(`[name="${k}"]`).forEach((el) => {
        if (el.tagName === "SELECT") el.value = s[k]; else el.checked = el.value === s[k];
      });
    }
    form.querySelectorAll('input[name="status"]').forEach((el) => { el.checked = s.statuses.has(el.value); });
    form.querySelectorAll('input[name="tech"]').forEach((el) => { el.checked = s.techs.has(el.value); });
  }

  function update() {
    const qs = serializeState(st);
    history.replaceState(null, "", location.pathname + qs + location.hash);
    document.querySelectorAll("a[data-keep-state]").forEach((a) => { a.href = a.dataset.path + qs; });
    render();
  }

  function render() {
    const { xs, ys, at } = layout(D.cells, st.axes, D.mRange, D.tRange);
    const top = st.axes === "top";
    table.replaceChildren();
    const cap = document.createElement("caption");
    cap.textContent = `Columns: ${top ? "topological stem k = a − p" : "Milnor–Witt stem m = (a − b) − (p − q)"}; rows: weight shift t = b − q. ` +
      `Showing ${st.level === "sheaf" ? "sheaves" : "sections over the base"}, base ${D.baseLabels[st.base]}.`;
    table.append(cap);
    const thead = table.createTHead().insertRow();
    const corner = document.createElement("th");
    corner.textContent = top ? "t \\ k" : "t \\ m";
    corner.scope = "col";
    thead.append(corner);
    for (const x of xs) {
      const th = document.createElement("th");
      th.scope = "col";
      th.textContent = String(x);
      thead.append(th);
    }
    const body = table.createTBody();
    for (const y of ys) {
      const tr = body.insertRow();
      const th = document.createElement("th");
      th.scope = "row";
      th.textContent = String(y);
      tr.append(th);
      for (const x of xs) {
        const td = tr.insertCell();
        const c = at.get(x + "," + y);
        if (!c) { td.className = "empty"; continue; }
        const v = variantFor(c, st);
        if (!v) { td.className = "empty"; td.title = `π_{${c.a},${c.b}}: nothing catalogued for this base`; continue; }
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "cell";
        btn.dataset.status = v.st;
        btn.dataset.origin = v.o;
        if (v.fallback) btn.classList.add("fallback");
        if (v.vf === "unverified") btn.classList.add("unverified");
        const tc = techClass(v, st);
        if (tc) btn.classList.add(tc);
        if (!visible(v, st)) btn.classList.add("filtered");
        btn.innerHTML = D.html[v.h];
        const g = document.createElement("span");
        g.className = "glyph";
        g.setAttribute("aria-hidden", "true");
        g.textContent = GLYPH[v.st];
        btn.append(g);
        btn.setAttribute("aria-label", `pi_{${c.a},${c.b}}: ${v.pl}; ${STATUS_LABEL[v.st]}${v.fallback ? "; sheaf value" : ""}`);
        btn.addEventListener("click", () => openDrawer(c, v));
        td.append(btn);
      }
    }
    const n = counts(D.cells, D.items, st);
    const sel = [...st.techs];
    counter.textContent = sel.length
      ? `${n.hit} of ${n.shown} shown cells and ${n.itemHit} of ${n.items} catalogued results involve ${sel.join(" or ")}` +
        (st.hl === "primary" ? " as a primary technique." : ".")
      : `${n.shown} cells shown on this sphere; ${n.items} catalogued results in the atlas. Select techniques to highlight.`;
  }

  function openDrawer(c, v) {
    const item = D.items[v.i] || {};
    const body = drawer.querySelector("[data-body]");
    body.replaceChildren();
    const h = document.createElement("h2");
    h.innerHTML = D.html[c.title];
    body.append(h);
    const dl = document.createElement("dl");
    const row = (k, val, html = false) => {
      const dt = document.createElement("dt"); dt.textContent = k;
      const dd = document.createElement("dd");
      if (html) dd.innerHTML = val; else dd.textContent = val;
      dl.append(dt, dd);
    };
    row("Value", D.html[v.h], true);
    if (v.fallback) row("Note", "No value on sections recorded; this is the sheaf.");
    if (v.d && DERIVED[v.d]) row("Derived", DERIVED[v.d]);
    row("Base", D.baseLabels[st.base]);
    row("Status", STATUS_LABEL[v.st]);
    row("Verification", v.vf.replace("_", " "));
    row("Coordinates", `k = ${c.k}, t = ${c.t}, m = ${c.m}`);
    const origin = { entry: "entry", family: "family", rule_iso: "isomorphism rule", rule_vanishing: "vanishing rule" }[v.o];
    row("Source", `${origin}: ${item.title || v.i}${v.via ? ` (transported from ${v.via})` : ""}`);
    body.append(dl);
    const tpl = document.getElementById("item-" + v.i);
    if (tpl) body.append(tpl.content.cloneNode(true));
    if (item.url) {
      const p = document.createElement("p");
      const a = document.createElement("a");
      a.href = item.url;
      a.textContent = `Open the ${item.kind} page →`;
      p.append(a);
      body.append(p);
    }
    drawer.hidden = false;
    drawer.querySelector("[data-close]").focus();
  }

  function closeDrawer() {
    drawer.hidden = true;
  }
}

function initCopy() {
  document.querySelectorAll("button[data-copy]").forEach((b) => {
    b.hidden = false;
    b.addEventListener("click", async () => {
      const el = document.getElementById(b.dataset.copy);
      try {
        await navigator.clipboard.writeText(el.textContent);
        b.textContent = "Copied";
      } catch {
        b.textContent = "Select and copy manually";
      }
    });
  });
}

export { STATUSES };
