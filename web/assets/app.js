// Explorer behaviour. The grid's data is a module beside this file, assets/data/<name>.<hash>.js, named by the
// table's data-src (the console's previews: data-preview), written at build time; every HTML string in it is a
// formula typeset by our own build (KaTeX, or plain HTML in KaTeX's fonts), never user input.
import {
  parseState,
  serializeState,
  variantFor,
  layout,
  techClass,
  visible,
  shownIn,
  leanShown,
  counts,
  correspond,
  secondValue,
  cellShows,
  mergePrimes,
  boundsLine,
  sitePath,
} from "./grid-core.js";
import { coefView, coefMark, coefWords, tensorWords, groupHtml, NEEDS_PRIME } from "./coef.js";
import { citeMisc, citePlain, texPlain, today } from "./cite.js";
import { mountMap } from "./gridmap.js";

// Built with SPHERES_WRITE=0 (web/build.mjs), the server has no /api and its CSP forbids fetch: no votes,
// no "Add information" in the drawer.
const WRITE = !document.querySelector('meta[name="spheres-write"][content="off"]');
// announced (SPEC §2.2.1): stated without a published proof
const GLYPH = { proved: "✓", announced: "✓*", conditional: "◐", conjecture: "◇", open_unknown: "?" };
const STATUS_LABEL = {
  proved: "proved in the literature",
  announced: "announced (no proof published)",
  conditional: "conditional",
  conjecture: "conjecture",
  open_unknown: "open / unknown",
};
const ORIGIN = {
  entry: "entry",
  table: "table",
  family: "family",
  rule_iso: "isomorphism rule",
  rule_sum: "direct-sum rule",
  rule_vanishing: "vanishing rule",
  transport: "carried over from another atlas or base",
};
// The coefficients view (SPEC §13.15): a computed group as text (screen readers), plain escaping.
const groupText = (g) =>
  groupHtml(g)
    .replace(/<sub>([^<]*)<\/sub>/g, "_$1")
    .replace(/<sup>([^<]*)<\/sup>/g, "^$1");
const esc = (x) =>
  String(x).replace(/[&<>"]/g, (ch) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[ch]);
const DERIVED = {
  evaluation: "value on the base, from the sheaf by a cited evaluation",
  formal: "sections of the sheaf over the base (not evaluated further)",
  constant: "constant sheaf: same group over every base",
  zero: "zero sheaf",
};
// An atlas without sheaves (classical, C₂, étale) has no "zero sheaf" (UX review 2026-12-06).
const derivedWords = (d, levels) =>
  d === "zero" && !levels.includes("sheaf") ? "zero (a vanishing statement)" : DERIVED[d];
// The mark a localized value carries before it where it stands beside a group ("⊗ℚ: K…", UX review 2026-12-06).
const valueMark = (lz) => (lz.k === "rationalization" ? "⊗ℚ" : lz.m);

function initGrid(D, P) {
  const form = document.getElementById("controls");
  const table = document.getElementById("grid");
  // zoom and pan (gridmap.js): the grid's box becomes a map
  const counter = document.getElementById("counter");
  const drawer = document.getElementById("drawer");
  const map = mountMap(table.closest(".gridwrap"), table, drawer);
  form.hidden = false;
  document.querySelectorAll(".nojs").forEach((n) => n.remove());
  let st = parseState(location.search, D);
  // The selected cell (SPEC §13.8): outlined in the grid, kept in the URL (#cell= with its drawer open, #sel= without),
  // and carried to the corresponding cell when the reader switches atlas in the console. `from` is the cell this one was
  // reached from in another atlas (&from=<atlas>:<id> in the hash), so that switching back returns to it. All in the URL:
  // the explorer stores nothing in the browser (SPEC §13.8, privacy page).
  let sel = null;
  let from = null;
  writeForm(st);
  const lc = document.querySelector("nav.lcars:not(.subnav)");
  const lcStatus = document.getElementById("lc-status");
  // The heading names the previewed atlas while a console preview shows; render() puts it back.
  const heading = document.querySelector(".atlas-heading");
  const ownHeading = heading?.innerHTML;
  setupConsole();

  form.addEventListener("change", () => {
    st = readForm();
    update();
  });
  form.addEventListener("submit", (ev) => ev.preventDefault());
  form.querySelector("[data-clear-tech]")?.addEventListener("click", () => {
    form.querySelectorAll('input[name="tech"]').forEach((x) => {
      x.checked = false;
    });
    st = readForm();
    update();
  });
  drawer.querySelector("[data-close]").addEventListener("click", closeDrawer);
  // The address of this cell in this view (base, filters), without the round-trip note: for sharing.
  const copyLink = drawer.querySelector("[data-copy-link]");
  if (copyLink) {
    copyLink.hidden = false;
    copyLink.addEventListener("click", async () => {
      try {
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
    } else if (!drawer.hidden) closeDrawer();
    else if (sel) unselect();
  });
  update();
  // Rows run top-down from the largest index, so the map starts at its start cell, where the small spheres and stems
  // are: π₁(S¹), π₁,₁(S¹,¹) (UX review 2026-12-07: it opened at n = 35…26); without one, at its bottom-left corner
  // (gridmap.js, start). A cell in the address is brought into view instead (openFromHash).
  openFromHash();
  window.addEventListener("hashchange", openFromHash);

  function readForm() {
    const f = new FormData(form);
    const q = new URLSearchParams();
    for (const k of ["base", "level", "axes", "hl", "verif", "coef", "p"]) if (f.get(k)) q.set(k, f.get(k));
    q.set("status", f.getAll("status").join(","));
    q.set("tech", f.getAll("tech").join(","));
    return parseState("?" + q.toString(), D);
  }

  function writeForm(s) {
    for (const k of ["base", "level", "axes", "hl", "verif", "coef", "p"]) {
      form.querySelectorAll(`[name="${k}"]`).forEach((el) => {
        if (el.tagName === "SELECT" || el.type === "hidden") el.value = s[k];
        else if (el.type === "radio") el.checked = el.value === s[k];
      });
    }
    form.querySelectorAll('input[name="status"]').forEach((el) => {
      el.checked = s.statuses.has(el.value);
    });
    form.querySelectorAll('input[name="tech"]').forEach((el) => {
      el.checked = s.techs.has(el.value);
    });
  }

  function update() {
    const qs = serializeState(st, D);
    history.replaceState(null, "", location.pathname + qs + location.hash);
    document.querySelectorAll("a[data-keep-state]").forEach((a) => {
      a.href = a.dataset.path + qs;
    });
    lc?.querySelectorAll("button[data-base]").forEach((b) =>
      b.setAttribute("aria-pressed", String(b.dataset.base === st.base)),
    );
    lc?.querySelectorAll("button[data-level]").forEach((b) =>
      b.setAttribute("aria-pressed", String(b.dataset.level === st.level)),
    );
    lc?.querySelectorAll("button[data-coef]").forEach((b) =>
      b.setAttribute("aria-pressed", String(b.dataset.coef === st.coef)),
    );
    const prime = lc?.querySelector("select[data-prime]");
    if (prime) {
      prime.value = String(st.p);
      prime.disabled = !NEEDS_PRIME.has(st.coef);
    }
    render();
    retarget();
    foldSummary();
    showCompleteness(st);
  }

  /** The one line a folded console shows (phones): atlas, base, view. */
  function foldSummary() {
    const out = lc?.querySelector("[data-lc-summary]");
    if (!out) return;
    const txt = (el) => [...(el?.querySelectorAll("span") || [])].map((x) => x.textContent).join(" ");
    out.textContent = [
      txt(lc.querySelector('a[aria-current="page"]')),
      txt(lc.querySelector('button[data-base][aria-pressed="true"]')),
      txt(lc.querySelector('button[data-level][aria-pressed="true"]')),
      st.coef === "Z" ? "" : coefMark(st.coef, st.p),
    ]
      .filter(Boolean)
      .join(" · ");
  }

  // ---- the selection ----
  function select(c, open) {
    sel = c;
    history.replaceState(null, "", location.pathname + location.search + selHash(open));
    render();
    retarget();
  }

  function selHash(open) {
    return `#${open ? "cell" : "sel"}=${sel.id}${from ? `&from=${from.atlas}:${from.id}` : ""}`;
  }

  function unselect() {
    sel = null;
    from = null;
    history.replaceState(null, "", location.pathname + location.search);
    render();
    retarget();
  }

  /** Where the selected cell goes in another atlas: its recorded link, or null. */
  function target(id) {
    return sel ? correspond(sel, variantFor(sel, st), st, id, from?.atlas === id ? from.id : null) : null;
  }

  /** Atlas buttons lead to the corresponding cell, with its drawer open if the drawer is open here. */
  function retarget() {
    for (const a of lc?.querySelectorAll("a[data-atlas]") || []) {
      if (a.getAttribute("aria-current") === "page") continue;
      a.dataset.home ??= a.getAttribute("href");
      const l = target(a.dataset.atlas);
      a.href = l
        ? `${drawer.hidden ? linkUrl(l).replace("#cell=", "#sel=") : linkUrl(l)}&from=${D.atlas}:${sel.id}`
        : a.dataset.home;
    }
  }

  /** A link's URL, over the base shown here when the map starts from it and the other atlas has it (stabilization
   *  over ℂ opens the stable atlas over ℂ); otherwise as built (build.mjs: the base the link is evaluated at). */
  function linkUrl(l) {
    const tb = P?.atlases[l.to]?.bases;
    if (l.dir !== "out" || !tb?.includes(st.base) || !(l.ab === st.base || (l.abs || []).includes(st.base)))
      return l.url;
    const u = new URL(l.url, location.origin);
    if (st.base === (P.atlases[l.to].defaultBase || tb[0])) u.searchParams.delete("base");
    else u.searchParams.set("base", st.base);
    return u.pathname + u.search + u.hash;
  }

  // ---- the console: hover shows, click keeps (atlas buttons are links) ----
  function setupConsole() {
    if (!lc) return;
    lc.querySelectorAll("[data-js]").forEach((n) => {
      n.hidden = false;
    });
    const fold = lc.querySelector("[data-lc-toggle]");
    if (fold) {
      const set = (open) => {
        fold.setAttribute("aria-expanded", String(open));
        lc.toggleAttribute("data-folded", !open);
      };
      set(!window.matchMedia("(max-width: 40rem)").matches);
      fold.addEventListener("click", () => set(fold.getAttribute("aria-expanded") !== "true"));
    }
    let timer = 0;
    const back = () => {
      clearTimeout(timer);
      timer = setTimeout(() => {
        lc.dataset.mode = "";
        lcStatus.replaceChildren();
        render();
      }, 90);
    };
    // A pointer only passing over the console on its way to the grid previews nothing: it has to rest 250 ms on a
    // button. Once a preview shows, the next button shows at once; keyboard focus shows at once.
    const hoverable = (el, show) => {
      el.addEventListener("pointerenter", () => {
        clearTimeout(timer);
        if (lc.dataset.mode) show();
        else timer = setTimeout(show, 250);
      });
      el.addEventListener("focus", () => {
        clearTimeout(timer);
        show();
      });
      el.addEventListener("pointerleave", back);
      el.addEventListener("blur", back);
    };
    const say = (...parts) => lcStatus.replaceChildren(...parts);
    for (const a of lc.querySelectorAll("a[data-atlas]")) {
      if (a.getAttribute("aria-current") === "page")
        hoverable(a, () => {
          lc.dataset.mode = "";
          say();
          render();
        });
      else if (P?.atlases[a.dataset.atlas]) hoverable(a, () => previewAtlas(a.dataset.atlas));
    }
    for (const [k, attr] of [
      ["base", "data-base"],
      ["level", "data-level"],
      ["coef", "data-coef"],
    ]) {
      for (const b of lc.querySelectorAll(`button[${attr}]`)) {
        const val = b.getAttribute(attr);
        hoverable(b, () => {
          lc.dataset.mode = val === st[k] ? "" : "preview";
          say(val === st[k] ? "" : `Preview: ${b.textContent}. Click to keep.`);
          render({ ...st, [k]: val });
        });
        b.addEventListener("click", () => {
          form.elements.namedItem(k).value = val;
          st = readForm();
          lc.dataset.mode = "";
          say();
          update();
        });
      }
    }
    // The prime of ℤ₍ₚ₎ and ∧ₚ (SPEC §13.15).
    lc.querySelector("select[data-prime]")?.addEventListener("change", (ev) => {
      form.elements.namedItem("p").value = ev.target.value;
      st = readForm();
      update();
    });

    function previewAtlas(id) {
      const p = P.atlases[id];
      lc.dataset.mode = "preview";
      const where = document.createElement("span");
      if (p.sphere !== null) where.innerHTML = " " + P.html[p.sphere];
      const l = target(id);
      const to = [];
      if (sel && !l) to.push(" No recorded map takes the selected cell there.");
      else if (l) {
        const g = document.createElement("span");
        g.innerHTML = D.html[l.g];
        to.push(` ${l.pv ? "Outlined" : "Selected there"}: `, g, ` (${l.dir === "out" ? "→" : "←"} ${l.label}).`);
      }
      say(`Preview: ${p.label}`, where, `, ${p.level} over ${p.base}. Click to open.`, ...to);
      if (heading) {
        heading.classList.add("previewing");
        heading.innerHTML =
          '<span class="pv-tag">Preview</span> ' +
          (p.sphere !== null ? P.html[p.sphere] + ' <span class="legend">in</span> ' : "");
        heading.append(p.label);
      }
      table.replaceChildren();
      table.classList.add("preview");
      const cap = document.createElement("caption");
      cap.textContent = `Preview of ${p.label}. Columns: ${p.xl}${p.yl ? `; rows: ${p.yl}` : ""}.`;
      table.append(cap);
      const at = new Map(p.cells.map((c) => [c[0] + "," + c[1], c]));
      const [sx, sy] = l?.pv || [];
      const head = table.createTHead().insertRow();
      head.append(document.createElement("th"));
      const xs = [];
      for (let x = p.range.x[0]; x <= p.range.x[1]; x++) xs.push(x);
      for (const x of xs) {
        const th = document.createElement("th");
        th.textContent = String(x);
        if (x === sx) th.className = "selected";
        head.append(th);
      }
      const body = table.createTBody();
      for (let y = p.range.y[1]; y >= p.range.y[0]; y--) {
        const tr = body.insertRow();
        const th = document.createElement("th");
        th.textContent = p.yl ? String(y) : "";
        if (y === sy) th.className = "selected";
        tr.append(th);
        for (const x of xs) {
          const td = tr.insertCell();
          const c = at.get(x + "," + y);
          if (x === sx && y === sy) td.classList.add("selected");
          if (!c || c.length === 2) {
            td.className = "empty";
            if (c) {
              const s = document.createElement("span");
              s.className = "cell linkonly";
              s.textContent = "·";
              td.append(s);
            }
            continue;
          }
          const s = document.createElement("span");
          s.className = "cell" + (c[5] ? " fallback" : "") + (c[6] ? " partial" : "");
          s.dataset.status = c[3];
          s.dataset.origin = c[4];
          s.innerHTML = P.html[c[2]];
          if (c[6]) {
            const lz = document.createElement("span");
            lz.className = "loc";
            lz.textContent = c[6];
            s.append(lz);
          }
          const gl = document.createElement("span");
          gl.className = "glyph";
          gl.textContent = (c[4] === "transport" ? "↔" : "") + GLYPH[c[3]];
          s.append(gl);
          td.append(s);
        }
      }
      counter.textContent = "";
      map.refresh();
    }
  }

  function render(s = st) {
    const { xs, ys, at } = layout(D.cells, s.axes, D.ranges);
    const [xn, yn] = D.modes[s.axes];
    const [xl, yl] = D.modeLabels[s.axes];
    table.replaceChildren();
    table.classList.remove("preview");
    if (heading?.classList.contains("previewing")) {
      heading.innerHTML = ownHeading;
      heading.classList.remove("previewing");
    }
    const cap = document.createElement("caption");
    const conv = document.createElement("a");
    conv.href = "/conventions/";
    conv.textContent = "Indexing conventions";
    const co =
      s.coef === "Z"
        ? ""
        : `, ${coefWords(s.coef, s.p)}; a value proved for it where a source gives one, else computed by the atlas ` +
          `from an explicit integral value (mark ${coefMark(s.coef, s.p)}), else the integral value (mark ℤ)`;
    cap.append(
      `Columns: ${xl}${yl ? `; rows: ${yl}` : ""}. Showing ${s.level === "sheaf" ? "sheaves" : "groups"} over ` +
        `${D.baseLabels[s.base]}${co}. `,
      conv,
      ".",
    );
    table.append(cap);
    const [sx, sy] = sel ? sel.xy[s.axes] : [];
    const head = table.createTHead().insertRow();
    const corner = document.createElement("th");
    corner.scope = "col";
    corner.textContent = yl ? `${yn} \\ ${xn}` : xn;
    head.append(corner);
    for (const x of xs) {
      const th = document.createElement("th");
      th.scope = "col";
      th.textContent = String(x);
      if (x === sx) th.className = "selected";
      head.append(th);
    }
    const body = table.createTBody();
    for (const y of ys) {
      const tr = body.insertRow();
      const th = document.createElement("th");
      th.scope = "row";
      th.textContent = yl ? String(y) : "";
      if (y === sy) th.className = "selected";
      tr.append(th);
      for (const x of xs) {
        const td = tr.insertCell();
        const c = at.get(x + "," + y);
        if (!c) {
          td.className = "empty";
          continue;
        }
        if (c === sel) td.classList.add("selected");
        if (c.id === D.start) td.dataset.start = "";
        const { full, v, filled } = cellShows(c, s, D.fill);
        if (filled) {
          td.append(filledButton(c, filled, s));
          continue;
        }
        if (!v) {
          td.className = "empty";
          td.append(cellButton(c, null, s, full));
          continue;
        }
        td.append(cellButton(c, v, s));
      }
    }
    const n = counts(D.cells, D.items, s, D.chars);
    const techs = [...st.techs];
    counter.textContent = techs.length
      ? `${n.hit} of ${n.shown} shown cells and ${n.itemHit} of ${n.items} catalogued results involve ` +
        `${techs.join(" or ")}` +
        (st.hl === "primary" ? " as a primary technique." : ".")
      : `${n.shown} cells shown here; ${n.items} catalogued results in all atlases. Select techniques to highlight.`;
    map.refresh();
  }

  /** The hypotheses on the base an item needs and the base shown lacks (π_{6,4}(S^{3,2}) = ℤ/3 needs char ≠ 2 and k
   *  nonreal; UX review 2026-12-06), in words; "" for none. */
  function hypWords(v) {
    return (v.rq || []).map((r) => D.req?.[r]?.[1] || r).join(", ");
  }
  function hypMark(words) {
    const m = document.createElement("span");
    m.className = "hyp";
    m.title = `only with ${words}`;
    m.textContent = "†";
    return m;
  }

  /** A value as its grid cell shows it: a long value by prime as its invariant factors (π^s_23 = ℤ/65520⊕ℤ/24⊕ℤ/2,
   *  Konrad 2026-12-07); the drawer keeps the form by prime (v.h, v.pl). */
  function cellHtml(v) {
    return D.html[v.ch ?? v.h];
  }
  function cellPlain(v) {
    return v.cpl ?? v.pl;
  }

  function cellButton(c, v, s = st, full = null) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "cell";
    if (!v) {
      // Every cell in the window can be opened, so there is always a place to add what is known. `full`: a value the
      // grid does not show here (a rationalized one outside the ℚ view, SPEC §13.20); the drawer lists it.
      const linked = c.links.length > 0;
      btn.classList.add(linked ? "linkonly" : "nothing");
      btn.textContent = linked ? "·" : "";
      const only = full ? `; only a rationalized value, ${full.pl} (the ℚ view shows it)` : "";
      btn.setAttribute(
        "aria-label",
        `${c.coords}: nothing catalogued here${only}${linked ? "; links to other atlases" : ""}`,
      );
      if (c === sel) btn.setAttribute("aria-current", "true");
      btn.addEventListener("click", () => {
        from = null;
        openDrawer(c, full);
      });
      return btn;
    }
    btn.dataset.status = v.st;
    btn.dataset.origin = v.o;
    if (v.fallback) btn.classList.add("fallback");
    // ℤ view, no integral value: a localized one only (π₃₃(S⁸): the 3-primary 0), muted with its mark at full size, so
    // that it is not read as the group (UX review 2026-12-06)
    const partial = s.coef === "Z" && !!v.lz;
    if (partial) btn.classList.add("partial");
    if (v.vf === "unverified") btn.classList.add("unverified");
    const tc = techClass(v, s);
    if (tc) btn.classList.add(tc);
    const shown = shownIn(v, s, D.chars);
    if (!visible(shown.x, s, shown.computed)) btn.classList.add("filtered");
    // Another coefficient than ℤ (SPEC §13.15): a proved value for it, else one the atlas computes, else the integral one.
    const cv = coefView(v, s.coef, s.p, D.chars?.[s.base]);
    if (cv) return coefButton(c, v, s, cv, btn);
    btn.innerHTML = cellHtml(v);
    // A localized value beside the integral one (SPEC §13.11): a small second line with its mark.
    const sv = secondValue(v);
    if (sv) {
      btn.classList.add("two");
      const al = document.createElement("span");
      al.className = "alt";
      al.setAttribute("aria-hidden", "true");
      al.title = sv.lz.w;
      al.innerHTML = `${sv.lz.m} ${cellHtml(sv)}`;
      btn.append(al);
    }
    if (v.lz) {
      const lz = document.createElement("span");
      lz.className = "loc";
      lz.setAttribute("aria-hidden", "true");
      lz.title = v.lz.w;
      lz.textContent = v.lz.m;
      btn.append(lz);
    }
    const g = document.createElement("span");
    g.className = "glyph";
    g.setAttribute("aria-hidden", "true");
    g.textContent = (v.o === "transport" ? "↔" : "") + GLYPH[v.st];
    const hyp = hypWords(v);
    if (hyp) g.prepend(hypMark(hyp));
    const lean = markLean(btn, g, v);
    btn.append(g);
    btn.setAttribute(
      "aria-label",
      `${c.coords}: ` +
        (partial ? "not catalogued integrally; only " : "") +
        `${cellPlain(v)}; ${STATUS_LABEL[v.st]}${lean ? "; proved in Lean" : ""}${v.fallback ? "; sheaf value" : ""}` +
        (v.o === "transport" ? "; carried over from another atlas or base" : "") +
        `${v.lz ? `; ${v.lz.w}` : ""}${hyp ? `; only with ${hyp}` : ""}` +
        (sv ? `; also ${cellPlain(sv)}, ${sv.lz.w}` : ""),
    );
    if (c === sel) btn.setAttribute("aria-current", "true");
    btn.addEventListener("click", () => {
      from = null;
      openDrawer(c, v);
    });
    return btn;
  }

  /** "Lean" in place of the ✓, on a tinted cell, where the value shown is proved in Lean: the former small ∎ after the
   *  ✓ was not told apart from proved in the literature (Konrad, 2026-12-16). */
  function markLean(btn, g, v) {
    if (!leanShown(v)) return false;
    const lm = document.createElement("span");
    lm.className = "lean-mark";
    lm.textContent = "Lean";
    lm.title = "proved in Lean";
    btn.classList.add("lean");
    g.lastChild.textContent = g.lastChild.textContent.replace(GLYPH.proved, "");
    g.append(lm);
    return true;
  }

  /** A cell in a coefficients view: "proved" (a source states it for this localization), "computed" (by the atlas, from
   *  an explicit integral value) or "none" (the integral value, dimmed: nothing is computed from it). */
  function coefButton(c, v, s, cv, btn, filled = null) {
    const mark = coefMark(s.coef, s.p);
    const x = cv.x;
    if (!x) {
      // nothing for this view: no integral value to compute from, and none proved for it (SPEC §13.15)
      btn.classList.add("nothing");
      btn.dataset.coef = "none";
      btn.setAttribute("aria-label", `${c.coords}: nothing in this view: ${cv.why}`);
      if (c === sel) btn.setAttribute("aria-current", "true");
      btn.addEventListener("click", () => {
        from = null;
        openDrawer(c, v);
      });
      return btn;
    }
    btn.dataset.status = x.st;
    btn.dataset.origin = x.o;
    btn.dataset.coef = cv.kind;
    let label;
    if (cv.kind === "computed") {
      const cs = document.createElement("span");
      cs.className = "cv";
      cs.innerHTML = groupHtml(cv.g);
      btn.append(cs);
      label = `${groupText(cv.g)}, computed by the atlas from the integral value ${x.pl}`;
    } else {
      btn.innerHTML = cellHtml(x);
      label =
        cv.kind === "proved"
          ? `${cellPlain(x)}, proved for this localization`
          : `${cellPlain(x)}, the integral value; nothing computed: ${cv.why}`;
    }
    const lz = document.createElement("span");
    lz.className = "loc";
    lz.setAttribute("aria-hidden", "true");
    lz.textContent = cv.kind === "none" ? "ℤ" : mark;
    lz.title =
      cv.kind === "proved"
        ? `proved for ${coefWords(s.coef, s.p)}`
        : cv.kind === "computed"
          ? `computed by the atlas: ${coefWords(s.coef, s.p)}`
          : `integral value; ${cv.why}`;
    btn.append(lz);
    if (cv.warn) {
      const w = document.createElement("span");
      w.className = "warn";
      w.setAttribute("aria-hidden", "true");
      w.title = "the proved value differs from the integral value localized";
      w.textContent = "⚠";
      btn.append(w);
      label += "; warning: it differs from the integral value localized";
    }
    const g = document.createElement("span");
    g.className = "glyph";
    g.setAttribute("aria-hidden", "true");
    g.textContent = (x.o === "transport" ? "↔" : "") + GLYPH[x.st];
    const hyp = hypWords(x);
    if (hyp) g.prepend(hypMark(hyp));
    const lean = cv.kind !== "computed" && markLean(btn, g, x);
    btn.append(g);
    btn.setAttribute(
      "aria-label",
      `${c.coords}: ${label}; ${STATUS_LABEL[x.st]}${lean ? "; proved in Lean" : ""}${hyp ? `; only with ${hyp}` : ""}`,
    );
    if (c === sel) btn.setAttribute("aria-current", "true");
    btn.addEventListener("click", () => {
      from = null;
      openDrawer(c, filled ? null : v, filled);
    });
    return btn;
  }

  /** A cell of a completed base with no value of its own, filled with the completion of the integral value (SPEC §13.21):
   *  drawn as a computed value of the ∧ₚ view. */
  function filledButton(c, f, s) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "cell";
    if (!visible(f.x, s, true)) btn.classList.add("filtered");
    return coefButton(c, f.x, { ...s, coef: "comp", p: f.p }, { kind: "computed", x: f.x, g: f.g }, btn, f);
  }

  /** The coefficients view in the drawer: what the cell shows there and why (SPEC §13.15). */
  function coefRows(v, row) {
    const cv = coefView(v, st.coef, st.p, D.chars?.[st.base]);
    if (!cv) return;
    row("Coefficients", coefWords(st.coef, st.p));
    const src = (x) => `${ORIGIN[x.o]}: ${D.items[x.i]?.title || x.i}`;
    if (cv.kind === "proved") {
      row("Proved for this localization", `${D.html[cv.x.h]} — ${esc(src(cv.x))}`, true);
    }
    if (cv.computed || cv.kind === "computed") {
      const g = cv.g || cv.computed;
      const integral = cv.kind === "computed" ? cv.x : cv.from;
      row(
        "Computed by the atlas",
        `${groupHtml(g)} — the integral value ${D.html[integral.h]} ${esc(tensorWords(st.coef, st.p))} ` +
          `(${esc(STATUS_LABEL[integral.st])}; ${esc(src(integral))})`,
        true,
      );
      if (st.coef === "comp")
        row(
          "Note",
          `This is the group functor applied to the integral group. It is the group of the ${st.p}-completed ` +
            `sphere when the group one degree lower is finitely generated too (no Hom(ℤ/${st.p}^∞, π_{n−1}) term); ` +
            "the atlas does not check that here.",
        );
    }
    if (cv.warn)
      row(
        "Warning",
        "The proved value differs from the integral value localized (as W068 would say). One of them is wrong, or " +
          "the localizations are not the same.",
      );
    if (cv.kind === "none") {
      row(
        "Not computed",
        `${cv.why}. ${cv.x ? "The cell shows the integral value." : "The cell shows nothing in this view."}`,
      );
      if (st.coef === "comp")
        row(
          "Note",
          `Completing the sphere and completing this group may differ: π_n of the ${st.p}-completion sits between ` +
            `Ext(ℤ/${st.p}^∞, π_n) and Hom(ℤ/${st.p}^∞, π_{n−1}) (Ext and lim¹ terms), which is π_n ⊗ ℤ_${st.p} only ` +
            "for finitely generated groups.",
        );
    }
  }

  function openFromHash() {
    const m = location.hash.match(/^#(cell|sel)=([-0-9._]+)(?:&from=([a-z0-9_]+):([-0-9._]+))?$/);
    if (!m) return;
    const c = D.cells.find((x) => x.id === m[2]);
    if (!c) return;
    from = m[3] ? { atlas: m[3], id: m[4] } : null;
    // the value the cell shows (outside the ℚ view not a rationalized one where another exists), else the cell's
    if (m[1] === "cell") {
      const cs = cellShows(c, st, D.fill);
      openDrawer(c, cs.v || cs.full, cs.v || cs.full ? null : cs.filled);
    } else {
      drawer.hidden = true;
      select(c, false);
    }
    // bring the outlined cell into view on the map
    map.show(table.querySelector("td.selected"), false);
  }

  function openDrawer(c, v, filled = null) {
    if (copyLink) copyLink.textContent = "Copy link";
    drawer.hidden = false; // before select(): the atlas buttons then carry the open drawer along
    select(c, true);
    map.show(table.querySelector("td.selected")); // clear of the drawer, which lies over the map's right part
    const body = drawer.querySelector("[data-body]");
    body.replaceChildren();
    drawer.querySelector(".drawer-title").innerHTML = D.html[c.title];
    const dl = document.createElement("dl");
    const row = (k, val, html = false) => {
      const dt = document.createElement("dt");
      dt.textContent = k;
      const dd = document.createElement("dd");
      if (val instanceof Node) dd.append(val);
      else if (html) dd.innerHTML = val;
      else dd.textContent = val;
      dl.append(dt, dd);
    };
    row("Coordinates", c.coords + (c.cx ? ` (${c.cx})` : ""));
    // the page of this cell's sphere or stem, every group with value, status and source (build.mjs groupPages)
    const gp = D.gp && D.gp.urls[c[D.gp.from]?.[D.gp.key]];
    if (gp) {
      const a = el(
        "a",
        null,
        D.gp.what === "sphere" ? "every group of this sphere, with its source →" : "this stem on a page of its own →",
      );
      a.href = `${gp}${D.gp.what === "sphere" ? `#pi-${c.s.i}` : ""}`;
      row("On one page", a);
    }
    if (v) {
      const item = D.items[v.i] || {};
      // ℤ view without an integral value: say so, and give the localized value as what it is (UX review 2026-12-06)
      const partial = st.coef === "Z" && !!v.lz;
      const locWords = v.lz ? esc(v.lz.w) + (v.lzn ? `. ${v.lzn}` : "") : "";
      if (partial) {
        row("Value", "not catalogued integrally");
        row("Localized value", `${esc(valueMark(v.lz))}: ${D.html[v.h]} — ${locWords}`, true);
      } else {
        row("Value", D.html[v.h], true);
        if (v.lz) row("Localized", locWords, true);
      }
      // the grid cell shows a long value by prime as its invariant factors; the drawer names both (Konrad, 2026-12-07)
      if (v.ch !== undefined) row("In the grid", `${D.html[v.ch]} (invariant factors: the same group)`, true);
      // the source's own writing where the site shows the group tidied (summands merged and ordered by prime, a
      // cell symbol replaced by its value)
      if (v.hp !== undefined) row("As printed", `${D.html[v.hp]} (as the source writes it)`, true);
      if (v.rd) {
        row(
          "Read from",
          v.rd
            .map(
              ([sym, val, by]) =>
                `${D.html[sym]} = ${D.html[val]} (${
                  D.items[by]?.url
                    ? `<a href="${esc(D.items[by].url)}">${esc(D.items[by].title)}</a>`
                    : esc(D.items[by]?.title || by)
                })`,
            )
            .join("; "),
          true,
        );
      }
      if (v.fallback) row("Note", "No value on sections recorded; this is the sheaf.");
      if (v.d && DERIVED[v.d]) row("Derived", derivedWords(v.d, D.levels));
      const hyp = (v.rq || []).map((r) => D.req?.[r]?.[0] || esc(r));
      row("Base", esc(D.baseLabels[st.base]) + (hyp.length ? `, with ${hyp.join(", ")}` : ""), true);
      row("Status", STATUS_LABEL[v.st] + (partial ? ` (the ${v.lz.w.replace(/[:,(].*$/, "").trim()})` : ""));
      // proved in Lean: this value's own statement (v.lq, build.mjs leanOf), not the item as a whole (UX review 2026-12-07)
      row("Verification", v.vf.replace("_", " ") + (item.vb ? " by Claude" : "") + (v.lq ? "; proved in Lean" : ""));
      row("Source", `${ORIGIN[v.o]}: ${item.title || v.i}${v.via ? ` (via ${D.items[v.via]?.title || v.via})` : ""}`);
      if (v.note) row("How", v.note);
      // An item page has its statements under #lean, a table its own Lean page (item.lu); a map rule's url is already an
      // anchor on /maps/, and its statement sits on /lean/ (leanAnchor in web/lib/lean.mjs; a double "#" went nowhere,
      // Konrad 2026-12-07).
      const leanUrl = item.url?.includes("#")
        ? `/lean/#lean-${v.i.replace(/\./g, "-")}`
        : item.lu || `${item.url}#lean`;
      if (v.lq && item.url && !item.url.includes("#"))
        row(
          "Lean",
          `<a href="${esc(`${item.lu || item.url}#${v.lq}`)}">this cell's statement in Lean 4</a>, proved`,
          true,
        );
      else if (item.ln && item.url)
        row(
          "Lean",
          `<a href="${esc(leanUrl)}">${item.ln === 1 ? "the statement" : `the ${item.ln} statements`} in Lean 4</a>`,
          true,
        );
      if (v.ct) row("Sources of this cell", v.ct, true);
      if (v.al) row("All values here", allValues(v));
      coefRows(v, row);
      if (v.bd || v.cb) row("Known", boundsText(v.bd || [[], [], null, 0], v.cb), true);
    } else if (filled) {
      row("Value", `nothing recorded on this base (${D.baseLabels[st.base]})`);
      const x = filled.x;
      row(
        "Computed by the atlas",
        `${groupHtml(filled.g)} — the ${filled.p}-completion of the integral value ${D.html[x.h]} ` +
          `(${esc(STATUS_LABEL[x.st])}; ${esc(`${ORIGIN[x.o]}: ${D.items[x.i]?.title || x.i}`)})`,
        true,
      );
      row(
        "Note",
        `For a finitely generated group this is its ${filled.p}-primary part (a ℤ becomes ℤ_${filled.p}). It is ` +
          `the group of the ${filled.p}-completed sphere when the group one degree lower is finitely generated too, ` +
          "as it is for spheres; the integral base has the source.",
      );
    } else {
      row("Value", "nothing catalogued in this atlas yet");
    }
    // Constraints without a value (exponent rules, SPEC §2.4.1), for the base shown.
    for (const [rid, text, status, bases] of c.x || []) {
      if (bases.includes(st.base)) row("Exponent", `${text} (${D.items[rid]?.title || rid}; ${STATUS_LABEL[status]})`);
    }
    // The wild guess of a cell without a known value (empty, or open_unknown) on the base and level shown, last, after
    // everything that is known (Konrad, 2026-12-07: in the drawer instead of a hover-only button over the grid). Muted,
    // with the die ⚂ and the words "not mathematics", never in the colours of a value (as on /open/).
    const gu = c.g?.[`${st.level}|${st.base}`];
    if (gu && !filled && (!v || v.st === "open_unknown")) {
      const wg = el("p", "open-guess");
      const gv = el("span", "guess-val");
      gv.innerHTML = D.html[gu[0]];
      const die = el("span", "glyph", "⚂"); // a die: not "?", which means open / unknown
      die.setAttribute("aria-hidden", "true");
      gv.append(die);
      wg.append(gv, " ", el("span", "legend", `not mathematics: ${D.why[gu[1]]}`));
      row("Wild guess", wg);
    }
    // An open cell links to its own row among its atlas's open cells, /open/<atlas>/ (Konrad, 2026-12-07), where its guess and the other atlases stand too.
    if (c.op) {
      const a = el("a", null, "this cell among the open cells →");
      a.href = `${D.openPath}#cell-${D.atlas}-${c.id}`;
      row("Open problems", a);
    }
    body.append(dl);
    if (WRITE) {
      const act = document.createElement("p");
      act.className = "actions";
      const add = document.createElement("a");
      add.className = "button";
      const q = new URLSearchParams();
      for (const [k, x] of [
        ["atlas", D.atlas],
        ["target", idx(c.t)],
        ["source", idx(c.s)],
        ["base", st.base],
      ])
        if (x) q.set(k, x);
      if (v) q.set("item", v.i);
      add.href = "/contribute/?" + q.toString();
      add.textContent = "Add information";
      act.append(add);
      if (v && v.o !== "transport" && !v.o.startsWith("rule")) {
        const sp = document.createElement("span");
        sp.className = "votes";
        sp.dataset.voteKey = v.o === "table" ? `${v.i}#${c.id}` : v.i;
        act.append(" ", sp);
      }
      body.append(act);
    }
    // Order (UX review 2026-12-04): value and source, then the other atlases, then the statement and its citations,
    // then the notes, collapsed to their first sentence.
    if (c.links.length) body.append(linksBlock(c));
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
    // the cell's own notes, then those of the cells suspension carries it to isomorphically, marked so
    const notes = [...(c.n || []).map((id) => [id, false]), ...(c.vn || []).map((id) => [id, true])]
      .map(([id, via]) => [document.getElementById("note-" + id), via])
      .filter(([tpl]) => tpl);
    for (const [kind, heading] of [
      ["numerology", "Why this number?"],
      ["interpretation", "What it means"],
      ["beyond", "Beyond the atlas"],
      ["problem", "Problems about this cell"],
    ]) {
      const ns = notes.filter(([tpl]) => tpl.dataset.kind === kind);
      if (!ns.length) continue;
      const h3 = document.createElement("h3");
      h3.textContent = heading;
      body.append(h3);
      for (const [tpl, via] of ns) {
        const frag = tpl.content.cloneNode(true);
        if (via) frag.querySelector("summary")?.prepend(el("span", "legend via", "via suspension "));
        body.append(frag);
      }
    }
    // Dissent about this cell (SPEC §13.14, the errata collection): one line each, linked to /dissent/.
    const errata = (c.er || []).map((id) => document.getElementById("erratum-" + id)).filter(Boolean);
    if (errata.length) {
      const h3 = document.createElement("h3");
      h3.textContent = "Dissent";
      body.append(h3);
      for (const tpl of errata) body.append(tpl.content.cloneNode(true));
    }
    body.append(citeCell(D, c, st));
    drawer.hidden = false;
    drawer.querySelector("[data-close]").focus();
    mountVotes(body);
  }

  /** Every value known on the cell and base, best first: value, localization, status, verification, source. Ranking only
   *  decides the order (SPEC §13.11); the first is the one the grid shows. */
  /** "nonzero; contains ℤ/24; surjects onto ℤ/2 — note" (HTML) for a value's bounds [contains, surjects onto, note, nonzero]. */
  // cb (audit B2): [ℤ/N, its summands by prime, the items] where the open values' bounds at single primes combine
  // (build.mjs, combinedBound); each bound with its source stays listed under "All values here".
  function boundsText([cs, ss, note, nz], cb = null) {
    const comb = cb
      ? [
          `contains ${D.html[cb[0]]} = ${D.html[cb[1]]} <span class="legend">(the bounds of ${cb[2].length} ` +
            "results under “All values here” together)</span>",
        ]
      : [];
    return boundsLine(
      !!nz,
      [...comb, ...cs.map((i) => `contains ${D.html[i]}`), ...ss.map((i) => `surjects onto ${D.html[i]}`)],
      note,
    );
  }

  function allValues(v) {
    const ol = document.createElement("ol");
    ol.className = "all-values";
    for (const x of [v, ...v.al]) {
      const li = document.createElement("li");
      const val = document.createElement("span");
      // an open value with bounds says what is known instead of a bare "?" (the image of J in stem 23: ℤ/65520)
      const hasBd = x.bd && (x.bd[0].length || x.bd[1].length);
      val.innerHTML = x !== v && hasBd ? boundsText([x.bd[0], x.bd[1], null]) : x !== v && x.nz ? "≠ 0" : D.html[x.h];
      // such a value states a bound, not the group: "bound only", not "open" (M10: the image of J where the group is known)
      const bound = x !== v && x.st === "open_unknown" && (hasBd || x.nz);
      const st = bound
        ? v.st === "open_unknown"
          ? "bound only"
          : "bound only; the group is the value above"
        : STATUS_LABEL[x.st];
      li.append(
        val,
        " — " +
          (x.lz ? x.lz.w.replace(/:.*$/, "") : "integral") +
          `; ${st}, ${x.vf.replace("_", " ")}${D.items[x.i]?.vb ? " by Claude" : ""}${x.lq ? "; proved in Lean" : ""}` +
          `; ${ORIGIN[x.o]}: `,
      );
      const it = D.items[x.i];
      if (it?.url) {
        const a = document.createElement("a");
        a.href = it.url;
        a.textContent = it.title;
        li.append(a);
      } else li.append(it?.title || x.i);
      if (x.via) li.append(` (via ${D.items[x.via]?.title || x.via})`);
      if (x.d && DERIVED[x.d]) li.append(`; ${derivedWords(x.d, D.levels)}`);
      if (x.rq) li.append(`; only with ${hypWords(x)}`);
      ol.append(li);
    }
    return ol;
  }

  /** "In other atlases": one group per atlas; links about whose map nothing is recorded wait behind "+N more". */
  function linksBlock(c) {
    const box = document.createElement("section");
    box.className = "links";
    const h3 = document.createElement("h3");
    h3.textContent = "In other atlases";
    box.append(h3);
    const groups = new Map();
    for (const l of c.links) {
      if (!groups.has(l.atlas)) groups.set(l.atlas, []);
      groups.get(l.atlas).push(l);
    }
    for (const [atlas, ls] of groups) {
      const h4 = document.createElement("h4");
      h4.textContent = atlas;
      const sg = lc?.querySelector(`a[data-atlas="${ls[0].to}"] .sg`);
      if (sg) h4.prepend(sg.cloneNode(true));
      box.append(h4);
      // At most three links per atlas show at once, isomorphisms first; the rest, and every link about whose map
      // nothing is recorded, wait behind "+N more".
      const iso = (l) => (l.props.some(([w]) => w === "isomorphism") ? 0 : 1);
      const known = ls.filter((l) => l.props.length).sort((x, y) => iso(x) - iso(y));
      const shown = known.slice(0, 3);
      const rest = [...known.slice(3), ...ls.filter((l) => !l.props.length)];
      const bare = rest.filter((l) => !l.props.length).length;
      if (shown.length) box.append(linkList(c, shown));
      if (rest.length) {
        const more = document.createElement("details");
        more.className = "more";
        const sum = document.createElement("summary");
        sum.textContent = shown.length
          ? `+${rest.length} more` +
            (bare ? ` (${bare === rest.length ? "nothing" : `${bare} with nothing`} recorded about the map)` : "")
          : `${rest.length} link${rest.length === 1 ? "" : "s"}: nothing recorded about the map`;
        more.append(sum, linkList(c, rest));
        box.append(more);
      }
    }
    return box;
  }

  /** Links under one heading per map ("← Geometric fixed points (over C₂)"), one short line per cell. */
  function linkList(c, ls) {
    const ul = document.createElement("ul");
    ul.className = "links";
    const byMap = new Map();
    for (const l of ls) {
      const k = `${l.dir === "out" ? "→" : "←"} ${l.label}${l.base ? ` (over ${l.base})` : ""}`;
      if (!byMap.has(k)) byMap.set(k, []);
      byMap.get(k).push(l);
    }
    for (const [k, group] of byMap) {
      const li = document.createElement("li");
      li.append(k);
      const inner = document.createElement("ul");
      for (const l of group) inner.append(linkItem(c, l));
      li.append(inner);
      ul.append(li);
    }
    return ul;
  }

  function linkItem(c, l) {
    const li = document.createElement("li");
    const a = document.createElement("a");
    a.href = `${linkUrl(l)}&from=${D.atlas}:${c.id}`; // the console there can switch back to this cell
    a.innerHTML = D.html[l.g];
    li.append(a);
    if (l.val !== null) {
      const s = document.createElement("span");
      // a localized value is not the group: "⊗ℚ: K…", "∧₂: ℤ/8" (UX review 2026-12-06)
      if (l.vl) {
        s.title = l.vl.w;
        s.innerHTML = ` ${esc(valueMark(l.vl))}: ` + D.html[l.val];
      } else s.innerHTML = " = " + D.html[l.val];
      li.append(s);
    }
    if (l.props.length) {
      const meta = document.createElement("span");
      meta.className = "legend";
      meta.append(" — ");
      const itemLink = (by, text) => {
        const it = D.items[by];
        if (!it?.url) return text ?? it?.title ?? by;
        const ia = document.createElement("a");
        ia.href = it.url;
        ia.title = text === undefined ? by : `${it.title} (${by})`;
        ia.textContent = text ?? it.title;
        return ia;
      };
      // rules that differ only in the completion prime share one clause: "… after p-completion, for p = 2, 3, 5, 7"
      mergePrimes(l.props, (by) => D.items[by]?.title).forEach((e, i) => {
        if (i) meta.append("; ");
        meta.append(`${e.what} by `);
        if (!e.primes) {
          meta.append(itemLink(e.by));
          return;
        }
        meta.append(`${e.title}, for p = `);
        e.primes.forEach(([p, by], j) => {
          if (j) meta.append(", ");
          meta.append(itemLink(by, String(p)));
        });
      });
      li.append(meta);
    }
    return li;
  }

  /** Closing the drawer keeps the selection; Escape once more (or opening another cell) moves it. */
  function closeDrawer() {
    drawer.hidden = true;
    if (sel) {
      history.replaceState(null, "", location.pathname + location.search + selHash(false));
      retarget();
      table.querySelector("td.selected button")?.focus();
    }
  }
}

// ---------- citing (web/assets/cite.js; UX review 2026-12-06) ----------
/** "Cite this cell": the cell by atlas, base and indices, its stable address, release, commit and today's date, as text
 *  and as BibTeX, each with a copy button. Collapsed: the drawer is about the mathematics first. */
function citeCell(D, c, st) {
  const X = JSON.parse(document.getElementById("cite-data")?.textContent || "null");
  const box = el("details", "cite-cell");
  if (!X) return box;
  box.append(el("summary", null, "Cite this cell"));
  // the group as TeX (π_{6,4}(S^{3,2})): the cell's title TeX, since its HTML may be plain (no KaTeX annotation, M10)
  const gt = c.tt || c.id;
  const def = parseState("", D).base;
  const url = `${X.origin}${X.path}${st.base === def ? "" : `?base=${encodeURIComponent(st.base)}`}#cell=${c.id}`;
  const args = {
    key: `spheres:${D.atlas}:${c.id}`,
    url,
    release: X.release,
    commit: X.commit,
    date: X.date,
    accessed: today(),
  };
  const baseTex = X.bases[st.base] || st.base;
  const text = citePlain(X.cite, { ...args, title: `${texPlain(gt)} over ${D.baseLabels[st.base]}, ${X.atlas}` });
  const bib = citeMisc(X.cite, { ...args, title: `$${gt}$ over ${baseTex}, ${X.atlasTex}` });
  const id = `cite-cell-${c.id}`;
  const p = el("p", "cite-plain", text);
  p.id = `${id}-txt`;
  const pre = el("pre", null, bib);
  pre.id = id;
  const btns = el("p");
  for (const [target, label] of [
    [id, "Copy BibTeX"],
    [`${id}-txt`, "Copy as text"],
  ]) {
    const b = el("button", null, label);
    b.type = "button";
    b.addEventListener("click", () => copyText(b, document.getElementById(target).textContent));
    btns.append(b, " ");
  }
  box.append(
    el("p", "legend", "Cite the sources first (above); this points readers to the atlas's cell as of this release."),
    p,
    pre,
    btns,
  );
  return box;
}
async function copyText(b, text) {
  try {
    await navigator.clipboard.writeText(text);
    b.textContent = "Copied";
  } catch {
    b.textContent = "Select and copy manually";
  }
}
/** The atlas page's Completeness line for the base and level the grid shows (build.mjs dataBox). */
function showCompleteness(st) {
  document.querySelectorAll("[data-complete] [data-view]").forEach((s) => {
    s.hidden = s.dataset.view !== `${st.level}|${st.base}`;
  });
}
/** Citations in the HTML carry the build's date as their access date; the reader's today replaces it. */
function initAccessed() {
  const d = today();
  document.querySelectorAll("[data-accessed]").forEach((n) => {
    if (n.dataset.accessed) n.textContent = n.textContent.split(n.dataset.accessed).join(d);
  });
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

const idx = (o) =>
  Object.entries(o || {})
    .map(([k, x]) => `${k}=${x}`)
    .join(",");
const el = (tag, cls, text) => {
  const n = document.createElement(tag);
  if (cls) n.className = cls;
  if (text != null) n.textContent = text;
  return n;
};
const lookup = () =>
  JSON.parse(document.getElementById("lookup")?.textContent || '{"atlases":{},"bases":{},"items":{}}');
// A link to an item of the lookup, [url, title, kind].
const itemLink = (it) => {
  const a = el("a", null, it[1]);
  a.href = sitePath(it[0]);
  return a;
};

// ---------- expert votes (SPEC §14.3) ----------
// One vote per browser and statement: a random token, made on the first click and kept in this
// browser only; the server stores a hash of it. Counts come from /api/votes.
const VOTE_HELP = {
  confirm: "I, as an expert, confirm that this is true, or stated so in the cited literature.",
  doubt:
    "I, as an expert, have doubts whether this is correct: either the cited literature is wrong here, or it is not " +
    "transcribed correctly. A doubt is counted here once a moderator has looked at it.",
};
const votesState = { counts: {}, mine: readJSON("spheres-votes") };
function readJSON(k) {
  try {
    return JSON.parse(localStorage.getItem(k) || "{}");
  } catch {
    return {};
  }
}
function voteToken() {
  let t = localStorage.getItem("spheres-token");
  if (!t || !/^[0-9a-f]{32}$/.test(t)) {
    const b = new Uint8Array(16);
    crypto.getRandomValues(b);
    t = [...b].map((x) => x.toString(16).padStart(2, "0")).join("");
    localStorage.setItem("spheres-token", t);
  }
  return t;
}

async function mountVotes(root) {
  if (!WRITE) return;
  const els = [...root.querySelectorAll("[data-vote-key]")].filter((n) => !n.dataset.mounted);
  if (!els.length) return;
  const keys = [...new Set(els.map((n) => n.dataset.voteKey))].filter((k) => !(k in votesState.counts));
  try {
    for (let i = 0; i < keys.length; i += 300) {
      const r = await fetch("/api/votes?keys=" + encodeURIComponent(keys.slice(i, i + 300).join(",")));
      if (!r.ok) return;
      Object.assign(votesState.counts, await r.json());
    }
  } catch {
    return;
  } // no service (local preview, outage): no buttons rather than broken ones
  for (const n of els) {
    n.dataset.mounted = "1";
    renderVotes(n);
  }
}

function renderVotes(n) {
  const key = n.dataset.voteKey;
  const c = votesState.counts[key] || { confirm: 0, doubt: 0, doubt_resolved: 0 };
  const mine = votesState.mine[key];
  n.replaceChildren();
  const b = (kind, glyph) => {
    const btn = el("button", `vote ${kind}`, `${glyph} ${kind} ${c[kind]}`);
    btn.type = "button";
    btn.title = VOTE_HELP[kind] + (mine === kind ? " This is your vote; click again to withdraw it." : "");
    btn.setAttribute("aria-pressed", String(mine === kind));
    btn.addEventListener("click", () =>
      kind === "doubt" && mine !== "doubt" ? askDoubt(n) : cast(n, mine === kind ? null : kind, null),
    );
    return btn;
  };
  n.append(b("confirm", "✓"), " ", b("doubt", "⚑"));
  if (c.doubt_resolved) n.append(el("span", "legend", ` (${c.doubt_resolved} resolved)`));
  // Doubts count only once a moderator has shown them (Konrad, 2026-12-06): say so to the sender.
  if (mine === "doubt" && n.dataset.justDoubted)
    n.append(el("span", "legend vote-note", " Thank you. Your doubt is counted once a moderator has looked at it."));
}

function askDoubt(n) {
  if (n.querySelector("form")) return;
  const f = el("form", "doubt-form");
  const id = "doubt-" + Math.random().toString(36).slice(2);
  const lab = el("label", null, "What is wrong, in a few words (optional; public once a moderator has read it)");
  lab.htmlFor = id;
  const ta = el("textarea");
  ta.id = id;
  ta.rows = 3;
  ta.maxLength = 2000;
  const ok = el("button", null, "Send doubt");
  ok.type = "submit";
  const no = el("button", null, "Cancel");
  no.type = "button";
  no.addEventListener("click", () => f.remove());
  f.addEventListener("submit", (ev) => {
    ev.preventDefault();
    cast(n, "doubt", ta.value.trim() || null);
  });
  // Consent version 2 (service/web.py CONSENT): sending a reason is the declaration next to the button.
  const decl = el(
    "p",
    "legend",
    "If you write a reason: I am at least 18 years old, and I dedicate the reason to the public domain (CC0 1.0).",
  );
  f.append(el("p", "legend", VOTE_HELP.doubt), lab, ta, decl, ok, " ", no);
  n.append(f);
  ta.focus();
}

async function cast(n, kind, reason) {
  const key = n.dataset.voteKey;
  try {
    const r = await fetch("/api/vote", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ key, token: voteToken(), kind, reason, consent: reason ? "2" : undefined }),
    });
    const j = await r.json();
    if (!r.ok) throw new Error(j.error || "failed");
    votesState.counts[key] = j.counts;
    if (kind) votesState.mine[key] = kind;
    else delete votesState.mine[key];
    document.querySelectorAll("[data-vote-key]").forEach((m) => {
      if (m.dataset.voteKey === key) {
        if (kind === "doubt") m.dataset.justDoubted = "1";
        else delete m.dataset.justDoubted;
      }
    });
    try {
      localStorage.setItem("spheres-votes", JSON.stringify(votesState.mine));
    } catch {
      /* private mode */
    }
    document.querySelectorAll("[data-vote-key]").forEach((m) => {
      if (m.dataset.voteKey === key && m.dataset.mounted) renderVotes(m);
    });
  } catch (e) {
    n.querySelector(".vote-error")?.remove();
    n.append(el("span", "vote-error", ` Vote not recorded: ${e.message}`));
  }
}

// ---------- contribute (SPEC §14.1) ----------
function initContribute() {
  const f = document.getElementById("contribute");
  if (!f) return;
  const q = new URLSearchParams(location.search);
  const F = (name) => f.elements.namedItem(name); // not f.elements[name]: "item" is a method there
  const setSel = (name) => {
    const s = F(name);
    const v = q.get(name);
    if (v && [...s.options].some((o) => o.value === v)) s.value = v;
  };
  setSel("atlas");
  setSel("base");
  for (const k of ["target", "source", "item"]) if (q.get(k)) F(k).value = q.get(k);
  const L = lookup();
  const it = q.get("item") && L.items[q.get("item")];
  if (it) {
    const p = document.getElementById("started-from");
    const a = itemLink(it);
    p.append("You came from ", a, ` (${it[2]}). Everything below can be changed.`);
    p.hidden = false;
    // from /dissent/: say what settles it (the moderator amends the dissent entry by its id)
    if (it[2] === "dissent entry") {
      p.append(" Say what settles it: the source and where in it, or why one side is right.");
      const d = F("description");
      if (!d.value) d.value = `About the dissent entry “${it[1]}”: `;
    }
  }
  const hint = document.getElementById("keys-hint");
  const keys = () => {
    const o = F("atlas").selectedOptions[0];
    if (!o || !o.value) return;
    const a = el("a", null, "conventions");
    a.href = "/conventions/";
    hint.replaceChildren(
      `In this atlas the sphere has indices ${o.dataset.tk.split(",").join(", ") || "(none: a spectrum)"} and the ` +
        `group ${o.dataset.sk.split(",").join(", ")}; see the `,
      a,
      ".",
    );
  };
  F("atlas").addEventListener("change", keys);
  keys();
}

// ---------- submissions list (SPEC §14.4) ----------
const SUB_STATUS = {
  pending: "pending",
  accepted: "accepted, being published",
  published: "accepted",
  rejected: "rejected",
};
async function initSubmissions() {
  const box = document.getElementById("submissions");
  if (!box) return;
  const L = lookup();
  let rows;
  try {
    const r = await fetch("/api/submissions");
    if (!r.ok) throw new Error();
    rows = await r.json();
  } catch {
    box.replaceChildren(el("p", "legend", "The list could not be loaded right now."));
    return;
  }
  const filter = el("p", "filter");
  const show = (k) => {
    box.dataset.filter = k;
    draw();
  };
  const n = (k) =>
    rows.filter(
      (s) => k === "all" || (k === "accepted" ? ["accepted", "published"].includes(s.status) : s.status === k),
    ).length;
  for (const k of ["all", "pending", "accepted", "rejected"]) {
    const b = el("button", null, `${k} (${n(k)})`);
    b.type = "button";
    b.addEventListener("click", () => show(k));
    filter.append(b, " ");
  }
  const list = el("ol", "submissions");
  box.replaceChildren(filter, list);
  function draw() {
    const k = box.dataset.filter;
    filter
      .querySelectorAll("button")
      .forEach((b) => b.setAttribute("aria-pressed", String(b.textContent.startsWith(k + " "))));
    list.replaceChildren();
    for (const s of rows) {
      if (k !== "all" && !(k === "accepted" ? ["accepted", "published"].includes(s.status) : s.status === k)) continue;
      const li = el("li", `sub ${s.status}`);
      li.id = "s" + s.id;
      const head = el("p");
      head.append(
        el("strong", null, `#${s.id}`),
        " ",
        el("span", `badge sub-${s.status}`, SUB_STATUS[s.status] || s.status),
        ` received ${s.created.slice(0, 10)}`,
      );
      if (s.decided_at) head.append(`, decided ${s.decided_at.slice(0, 10)}`);
      li.append(head);
      const where = [
        L.atlases[s.atlas] || s.atlas,
        s.target && `sphere ${idx(s.target)}`,
        s.source && `group ${idx(s.source)}`,
        s.base && `over ${L.bases[s.base] || s.base}`,
      ]
        .filter(Boolean)
        .join(" · ");
      const dl = el("dl", "facts");
      const row = (k2, v) => {
        if (v == null || v === "") return;
        dl.append(el("dt", null, k2));
        const dd = el("dd");
        dd.append(v);
        dl.append(dd);
      };
      row("Where", where || "not specified");
      if (s.item) {
        const it = L.items[s.item];
        if (it) {
          const a = itemLink(it);
          row("Starting from", a);
        } else row("Starting from", s.item);
      }
      row("Reference", s.reference);
      row("Identifier", s.ref_id);
      row("Locator", s.locator);
      row(
        "Description",
        s.description && (s.licence === "CC0-1.0" ? `${s.description} (public domain, CC0 1.0)` : s.description),
      );
      row("Value", s.proposed_value);
      row("Status", s.proposed_status);
      row("Credit", s.credit);
      if (s.applied?.length) {
        const span = el("span");
        s.applied.forEach(([act, coll, id], i) => {
          if (i) span.append(", ");
          const it = L.items[id];
          if (it) {
            const a = itemLink(it);
            span.append(`${act === "add" ? "added" : "amended"} `, a);
          } else span.append(`${act === "add" ? "added" : "amended"} ${coll}/${id}`);
        });
        row("Became", span);
      }
      row("Reason", s.reason);
      li.append(dl);
      list.append(li);
    }
    if (!list.children.length) list.append(el("li", "legend", "Nothing here yet."));
  }
  draw();
  if (location.hash.startsWith("#s")) document.getElementById(location.hash.slice(1))?.scrollIntoView();
}

// ---------- vote lists ----------
async function initVoteList() {
  const box = document.getElementById("votelist");
  if (!box) return;
  const L = lookup();
  const kind = box.dataset.kind;
  let rows;
  try {
    const r = await fetch(`/api/votes/${kind === "confirm" ? "confirmations" : "doubts"}`);
    if (!r.ok) throw new Error();
    rows = await r.json();
  } catch {
    box.replaceChildren(el("p", "legend", "The list could not be loaded right now."));
    return;
  }
  const groups = new Map();
  for (const v of rows) {
    const g = groups.get(v.key) || { key: v.key, open: [], resolved: [], last: "" };
    (v.resolved_at ? g.resolved : g.open).push(v);
    if (v.updated > g.last) g.last = v.updated;
    groups.set(v.key, g);
  }
  const sorted = [...groups.values()].sort((a, b) => b.open.length - a.open.length || b.last.localeCompare(a.last));
  const ol = el("ol", "votelist");
  for (const g of sorted) {
    const [base, cell] = g.key.split("#");
    const it = L.items[base];
    const li = el("li");
    const p = el("p");
    if (it) {
      const a = itemLink(it);
      p.append(a);
    } else p.append(el("code", null, base));
    if (cell) p.append(` (value at ${cell})`);
    p.append(" ", el("span", "badge", `${g.open.length} ${kind === "confirm" ? "confirmations" : "open"}`));
    if (g.resolved.length) p.append(" ", el("span", "badge", `${g.resolved.length} resolved`));
    p.append(el("span", "legend", ` last ${g.last.slice(0, 10)}`));
    li.append(p);
    if (kind === "doubt") {
      const ul = el("ul");
      for (const v of g.open) if (v.reason) ul.append(el("li", null, `${v.updated.slice(0, 10)}: ${v.reason}`));
      const res = [...new Set(g.resolved.map((v) => `${v.resolved_at.slice(0, 10)}: ${v.resolution}`))];
      for (const r of res) ul.append(el("li", "resolved", `Resolved ${r}`));
      if (ul.children.length) li.append(ul);
    }
    ol.append(li);
  }
  box.replaceChildren(
    sorted.length ? ol : el("p", null, kind === "confirm" ? "No confirmations yet." : "No doubts yet."),
  );
}

// ---------- reference list: newest first (as built), alphabetical, most cited ----------
function initRefSort() {
  const bar = document.getElementById("ref-sort"),
    ol = document.getElementById("reflist");
  if (!bar || !ol) return;
  const alpha = (a, b) => a.dataset.alpha.localeCompare(b.dataset.alpha);
  const by = {
    new: (a, b) => b.dataset.year - a.dataset.year || alpha(a, b),
    alpha: (a, b) => alpha(a, b) || b.dataset.year - a.dataset.year,
    uses: (a, b) => b.dataset.uses - a.dataset.uses || alpha(a, b),
  };
  const apply = (key) => {
    if (!by[key]) key = "new";
    ol.append(...[...ol.children].sort(by[key]));
    for (const b of bar.querySelectorAll("button")) b.setAttribute("aria-pressed", String(b.dataset.sort === key));
    const u = new URL(location.href);
    if (key === "new") u.searchParams.delete("sort");
    else u.searchParams.set("sort", key);
    history.replaceState(null, "", u);
  };
  bar.addEventListener("click", (ev) => {
    const b = ev.target.closest("button[data-sort]");
    if (b) apply(b.dataset.sort);
  });
  bar.hidden = false;
  const k = new URLSearchParams(location.search).get("sort");
  if (k) {
    apply(k);
    if (location.hash) document.getElementById(location.hash.slice(1))?.scrollIntoView();
  }
}

/** Load the grid's data (and the console's previews, shared by every atlas page) and start the explorer. Until then,
 *  and if loading fails, the page shows the static grid of the default view, as without JavaScript. */
async function loadGrid(table) {
  const load = (name) => import(new URL(`data/${name}`, import.meta.url).href).then((m) => m.default);
  let D, P;
  try {
    [D, P] = await Promise.all([
      load(table.dataset.src),
      table.dataset.preview ? load(table.dataset.preview).catch(() => null) : null,
    ]);
  } catch {
    const note = document.querySelector(".nojs");
    if (note) {
      note.textContent =
        "The grid's data could not be loaded; the grid shows the default view. Reloading the page may help.";
      note.style.display = "block";
    }
    return;
  }
  initGrid(D, P);
  document.documentElement.dataset.grid = "ready";
}

// Start last: everything above (consts included) is initialized by now.
const gridTable = document.querySelector("table#grid[data-src]");
if (gridTable) loadGrid(gridTable);
initAccessed();
initCopy();
mountVotes(document);
initContribute();
initSubmissions();
initVoteList();
initRefSort();
