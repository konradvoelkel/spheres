// Explorer behaviour. Data comes from <script type="application/json" id="grid-data"> written at
// build time; every HTML string in it is KaTeX output produced by our own build, never user input.
import { parseState, serializeState, variantFor, layout, techClass, visible, counts } from "./grid-core.js";

const GLYPH = { proved: "✓", conditional: "◐", conjecture: "◇", open_unknown: "?" };
const STATUS_LABEL = { proved: "proved", conditional: "conditional", conjecture: "conjecture", open_unknown: "open / unknown" };
const ORIGIN = { entry: "entry", table: "table", family: "family", rule_iso: "isomorphism rule", rule_vanishing: "vanishing rule",
  transport: "carried over from another atlas" };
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
  let st = parseState(location.search, D);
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
  openFromHash();
  window.addEventListener("hashchange", openFromHash);

  function readForm() {
    const f = new FormData(form);
    const q = new URLSearchParams();
    for (const k of ["base", "level", "axes", "hl", "verif"]) if (f.get(k)) q.set(k, f.get(k));
    q.set("status", f.getAll("status").join(","));
    q.set("tech", f.getAll("tech").join(","));
    return parseState("?" + q.toString(), D);
  }

  function writeForm(s) {
    for (const k of ["base", "level", "axes", "hl", "verif"]) {
      form.querySelectorAll(`[name="${k}"]`).forEach((el) => {
        if (el.tagName === "SELECT") el.value = s[k]; else if (el.type === "radio") el.checked = el.value === s[k];
      });
    }
    form.querySelectorAll('input[name="status"]').forEach((el) => { el.checked = s.statuses.has(el.value); });
    form.querySelectorAll('input[name="tech"]').forEach((el) => { el.checked = s.techs.has(el.value); });
  }

  function update() {
    const qs = serializeState(st, D);
    history.replaceState(null, "", location.pathname + qs + location.hash);
    document.querySelectorAll("a[data-keep-state]").forEach((a) => { a.href = a.dataset.path + qs; });
    render();
  }

  function render() {
    const { xs, ys, at } = layout(D.cells, st.axes, D.ranges);
    const [xn, yn] = D.modes[st.axes];
    const [xl, yl] = D.modeLabels[st.axes];
    table.replaceChildren();
    const cap = document.createElement("caption");
    cap.textContent = `Columns: ${xl}${yl ? `; rows: ${yl}` : ""}. Showing ${st.level === "sheaf" ? "sheaves" : "groups"} over ${D.baseLabels[st.base]}.`;
    table.append(cap);
    const head = table.createTHead().insertRow();
    const corner = document.createElement("th");
    corner.scope = "col";
    corner.textContent = yl ? `${yn} \\ ${xn}` : xn;
    head.append(corner);
    for (const x of xs) {
      const th = document.createElement("th");
      th.scope = "col";
      th.textContent = String(x);
      head.append(th);
    }
    const body = table.createTBody();
    for (const y of ys) {
      const tr = body.insertRow();
      const th = document.createElement("th");
      th.scope = "row";
      th.textContent = yl ? String(y) : "";
      tr.append(th);
      for (const x of xs) {
        const td = tr.insertCell();
        const c = at.get(x + "," + y);
        if (!c) { td.className = "empty"; continue; }
        const v = variantFor(c, st);
        if (!v) {
          td.className = "empty";
          if (c.links.length) {
            const b = cellButton(c, null);
            td.append(b);
          }
          continue;
        }
        td.append(cellButton(c, v));
      }
    }
    const n = counts(D.cells, D.items, st);
    const sel = [...st.techs];
    counter.textContent = sel.length
      ? `${n.hit} of ${n.shown} shown cells and ${n.itemHit} of ${n.items} catalogued results involve ${sel.join(" or ")}` +
        (st.hl === "primary" ? " as a primary technique." : ".")
      : `${n.shown} cells shown here; ${n.items} catalogued results in all atlases. Select techniques to highlight.`;
  }

  function cellButton(c, v) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "cell";
    if (!v) {
      btn.classList.add("linkonly");
      btn.textContent = "·";
      btn.setAttribute("aria-label", `${c.coords}: nothing catalogued here; links to other atlases`);
      btn.addEventListener("click", () => openDrawer(c, null));
      return btn;
    }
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
    g.textContent = (v.o === "transport" ? "↔" : "") + GLYPH[v.st];
    btn.append(g);
    btn.setAttribute("aria-label", `${c.coords}: ${v.pl}; ${STATUS_LABEL[v.st]}${v.fallback ? "; sheaf value" : ""}${v.o === "transport" ? "; carried over from another atlas" : ""}`);
    btn.addEventListener("click", () => openDrawer(c, v));
    return btn;
  }

  function openFromHash() {
    const m = location.hash.match(/^#cell=([-0-9._]+)$/);
    if (!m) return;
    const c = D.cells.find((x) => x.id === m[1]);
    if (c) openDrawer(c, variantFor(c, st));
  }

  function openDrawer(c, v) {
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
    row("Coordinates", c.coords);
    if (v) {
      const item = D.items[v.i] || {};
      row("Value", D.html[v.h], true);
      if (v.fallback) row("Note", "No value on sections recorded; this is the sheaf.");
      if (v.d && DERIVED[v.d]) row("Derived", DERIVED[v.d]);
      row("Base", D.baseLabels[st.base]);
      row("Status", STATUS_LABEL[v.st]);
      row("Verification", v.vf.replace("_", " "));
      row("Source", `${ORIGIN[v.o]}: ${item.title || v.i}${v.via ? ` (via ${v.via})` : ""}`);
      if (v.note) row("How", v.note);
    } else {
      row("Value", "nothing catalogued in this atlas yet");
    }
    body.append(dl);
    if (v) {
      const tpl = document.getElementById("item-" + v.i);
      if (tpl) body.append(tpl.content.cloneNode(true));
      const item = D.items[v.i];
      if (item?.url) {
        const p = document.createElement("p");
        const a = document.createElement("a");
        a.href = item.url;
        a.textContent = `Open the ${item.kind} page →`;
        p.append(a);
        body.append(p);
      }
    }
    if (c.links.length) {
      const h3 = document.createElement("h3");
      h3.textContent = "In other atlases";
      body.append(h3);
      const ul = document.createElement("ul");
      ul.className = "links";
      for (const l of c.links) {
        const li = document.createElement("li");
        const a = document.createElement("a");
        a.href = l.url;
        a.innerHTML = D.html[l.g];
        li.append(`${l.dir === "out" ? "→" : "←"} ${l.label}${l.base ? ` (over ${l.base})` : ""}: `, a);
        if (l.val !== null) {
          const s = document.createElement("span");
          s.innerHTML = " = " + D.html[l.val];
          li.append(s);
        }
        const meta = document.createElement("span");
        meta.className = "legend";
        meta.textContent = ` in ${l.atlas}; ${l.props.length ? l.props.join("; ") : "nothing recorded about the map"}`;
        li.append(meta);
        ul.append(li);
      }
      body.append(ul);
    }
    drawer.hidden = false;
    drawer.querySelector("[data-close]").focus();
  }

  function closeDrawer() {
    drawer.hidden = true;
    if (location.hash.startsWith("#cell=")) history.replaceState(null, "", location.pathname + location.search);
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
