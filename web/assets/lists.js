// The pages around the atlas: the contribution form, the lists of submissions and votes, the order of the references.
import { button, el, groupBy, idx } from "./dom.js";
import { sitePath } from "./grid-core.js";

/** What the pages need to name and link items, written into them at build time. Anyone may submit any text as an id, so
    the tables have no prototype: "constructor" is in none of them. */
function lookup() {
  const tables = JSON.parse(document.getElementById("lookup")?.textContent || "{}");
  const own = (table) => Object.assign(Object.create(null), table);
  return { atlases: own(tables.atlases), bases: own(tables.bases), items: own(tables.items) };
}
/** A link to an item of the lookup, [url, title, kind]. */
const itemLink = ([url, title]) => el("a", { href: sitePath(url) }, title);
const day = (timestamp) => timestamp.slice(0, 10);
const pressed = (btn, on) => btn.setAttribute("aria-pressed", String(on));

/** The rows of an API list, or null with a line in the box that says it could not be loaded. */
async function loadRows(box, url) {
  try {
    const r = await fetch(url);
    if (r.ok) return await r.json();
  } catch {
    /* said below */
  }
  box.replaceChildren(el("p", "legend", "The list could not be loaded right now."));
  return null;
}

// ---------- contribute (SPEC §14.1) ----------
export function initContribute() {
  const form = document.getElementById("contribute");
  if (!form) return;
  const q = new URLSearchParams(location.search);
  const field = (name) => form.elements.namedItem(name); // not form.elements[name]: "item" is a method there
  for (const name of ["atlas", "base"]) {
    const wanted = q.get(name);
    if (wanted && [...field(name).options].some((o) => o.value === wanted)) field(name).value = wanted;
  }
  for (const name of ["target", "source", "item"]) if (q.get(name)) field(name).value = q.get(name);
  const item = q.get("item") && lookup().items[q.get("item")];
  if (item) {
    const [, title, kind] = item;
    const note = document.getElementById("started-from");
    note.append("You came from ", itemLink(item), ` (${kind}). Everything below can be changed.`);
    note.hidden = false;
    // from /dissent/: say what settles it (the moderator amends the dissent entry by its id)
    if (kind === "dissent entry") {
      note.append(" Say what settles it: the source and where in it, or why one side is right.");
      field("description").value ||= `About the dissent entry “${title}”: `;
    }
  }
  const hint = document.getElementById("keys-hint");
  const showKeys = () => {
    const atlas = field("atlas").selectedOptions[0];
    if (!atlas?.value) return;
    const keys = (list) => list.split(",").join(", ");
    hint.replaceChildren(
      `In this atlas the sphere has indices ${keys(atlas.dataset.tk) || "(none: a spectrum)"} and the ` +
        `group ${keys(atlas.dataset.sk)}; see the `,
      el("a", { href: "/conventions/" }, "conventions"),
      ".",
    );
  };
  field("atlas").addEventListener("change", showKeys);
  showKeys();
}

// ---------- submissions (SPEC §14.4) ----------
const SUBMISSION_STATUS = {
  pending: "pending",
  accepted: "accepted, being published",
  published: "accepted",
  rejected: "rejected",
};
const SUBMISSION_FILTERS = {
  all: () => true,
  pending: (s) => s.status === "pending",
  accepted: (s) => ["accepted", "published"].includes(s.status),
  rejected: (s) => s.status === "rejected",
};

export async function initSubmissions() {
  const box = document.getElementById("submissions");
  if (!box) return;
  const names = lookup();
  const rows = await loadRows(box, "/api/submissions");
  if (!rows) return;
  const list = el("ol", "submissions");
  const buttons = new Map();
  const show = (key) => {
    box.dataset.filter = key;
    for (const [k, btn] of buttons) pressed(btn, k === key);
    const shown = rows.filter(SUBMISSION_FILTERS[key]);
    list.replaceChildren(
      ...(shown.length ? shown.map((s) => submission(s, names)) : [el("li", "legend", "Nothing here yet.")]),
    );
  };
  for (const [key, test] of Object.entries(SUBMISSION_FILTERS))
    buttons.set(
      key,
      button(`${key} (${rows.filter(test).length})`, () => show(key)),
    );
  box.replaceChildren(el("p", "filter", ...[...buttons.values()].flatMap((btn) => [btn, " "])), list);
  show(box.dataset.filter);
  if (location.hash.startsWith("#s")) document.getElementById(location.hash.slice(1))?.scrollIntoView();
}

function submission(s, names) {
  const where = [
    names.atlases[s.atlas] || s.atlas,
    s.target && `sphere ${idx(s.target)}`,
    s.source && `group ${idx(s.source)}`,
    s.base && `over ${names.bases[s.base] || s.base}`,
  ];
  const startedFrom = s.item && names.items[s.item];
  const facts = {
    Where: where.filter(Boolean).join(" · ") || "not specified",
    "Starting from": startedFrom ? itemLink(startedFrom) : s.item,
    Reference: s.reference,
    Identifier: s.ref_id,
    Locator: s.locator,
    Description: s.description && s.description + (s.licence === "CC0-1.0" ? " (public domain, CC0 1.0)" : ""),
    Value: s.proposed_value,
    Status: s.proposed_status,
    Credit: s.credit,
    Became: s.applied?.length ? changes(s.applied, names) : null,
    Reason: s.reason,
  };
  return el(
    "li",
    { className: `sub ${s.status}`, id: `s${s.id}` },
    el(
      "p",
      null,
      el("strong", null, `#${s.id}`),
      " ",
      el("span", `badge sub-${s.status}`, SUBMISSION_STATUS[s.status] || s.status),
      ` received ${day(s.created)}`,
      s.decided_at ? `, decided ${day(s.decided_at)}` : null,
    ),
    el(
      "dl",
      "facts",
      ...Object.entries(facts)
        .filter(([, x]) => x != null && x !== "")
        .flatMap(([name, x]) => [el("dt", null, name), el("dd", null, x)]),
    ),
  );
}

/** What an accepted submission changed in the atlas: "added …, amended …". */
function changes(applied, names) {
  const span = el("span");
  applied.forEach(([action, collection, id], i) => {
    const item = names.items[id];
    span.append(
      i ? ", " : "",
      `${action === "add" ? "added" : "amended"} `,
      item ? itemLink(item) : `${collection}/${id}`,
    );
  });
  return span;
}

// ---------- the lists of votes ----------
export async function initVoteList() {
  const box = document.getElementById("votelist");
  if (!box) return;
  const confirmations = box.dataset.kind === "confirm";
  const rows = await loadRows(box, `/api/votes/${confirmations ? "confirmations" : "doubts"}`);
  if (!rows) return;
  const { items } = lookup();
  const statements = [...groupBy(rows, (v) => v.key)]
    .map(([key, votes]) => ({
      key,
      open: votes.filter((v) => !v.resolved_at),
      resolved: votes.filter((v) => v.resolved_at),
      last: votes.map((v) => v.updated).reduce((a, b) => (b > a ? b : a)),
    }))
    .sort((a, b) => b.open.length - a.open.length || b.last.localeCompare(a.last));
  box.replaceChildren(
    statements.length
      ? el("ol", "votelist", ...statements.map((g) => votesOn(g, items, confirmations)))
      : el("p", null, confirmations ? "No confirmations yet." : "No doubts yet."),
  );
}

function votesOn({ key, open, resolved, last }, items, confirmations) {
  const [id, cell] = key.split("#");
  const head = el(
    "p",
    null,
    items[id] ? itemLink(items[id]) : el("code", null, id),
    cell ? ` (value at ${cell})` : null,
    " ",
    el("span", "badge", `${open.length} ${confirmations ? "confirmations" : "open"}`),
    ...(resolved.length ? [" ", el("span", "badge", `${resolved.length} resolved`)] : []),
    el("span", "legend", ` last ${day(last)}`),
  );
  if (confirmations) return el("li", null, head);
  const reasons = open.filter((v) => v.reason).map((v) => el("li", null, `${day(v.updated)}: ${v.reason}`));
  const answers = [...new Set(resolved.map((v) => `${day(v.resolved_at)}: ${v.resolution}`))];
  const lines = [...reasons, ...answers.map((text) => el("li", "resolved", `Resolved ${text}`))];
  return el("li", null, head, lines.length ? el("ul", null, ...lines) : null);
}

// ---------- the references: newest first (as built), alphabetical, most cited ----------
export function initRefSort() {
  const bar = document.getElementById("ref-sort");
  const list = document.getElementById("reflist");
  if (!bar || !list) return;
  const alpha = (a, b) => a.dataset.alpha.localeCompare(b.dataset.alpha);
  const newest = (a, b) => b.dataset.year - a.dataset.year;
  const orders = {
    new: (a, b) => newest(a, b) || alpha(a, b),
    alpha: (a, b) => alpha(a, b) || newest(a, b),
    uses: (a, b) => b.dataset.uses - a.dataset.uses || alpha(a, b),
  };
  const apply = (wanted) => {
    const key = Object.hasOwn(orders, wanted) ? wanted : "new";
    list.append(...[...list.children].sort(orders[key]));
    for (const btn of bar.querySelectorAll("button")) pressed(btn, btn.dataset.sort === key);
    const u = new URL(location.href);
    if (key === "new") u.searchParams.delete("sort");
    else u.searchParams.set("sort", key);
    history.replaceState(null, "", u);
  };
  bar.addEventListener("click", (ev) => {
    const btn = ev.target.closest("button[data-sort]");
    if (btn) apply(btn.dataset.sort);
  });
  bar.hidden = false;
  const wanted = new URLSearchParams(location.search).get("sort");
  if (!wanted) return;
  apply(wanted);
  if (location.hash) document.getElementById(location.hash.slice(1))?.scrollIntoView();
}
