// Expert votes (SPEC §14.3). One vote per browser and statement: a random token, made on the first click and kept in this
// browser only; the server stores a hash of it. Counts come from /api/votes.
import { button, el } from "./dom.js";

// Built with SPHERES_WRITE=0, the server has no /api and its CSP forbids fetch: no votes, no "Add information".
export const WRITE = !document.querySelector('meta[name="spheres-write"][content="off"]');

const VOTE_HELP = {
  confirm: "I, as an expert, confirm that this is true, or stated so in the cited literature.",
  doubt:
    "I, as an expert, have doubts whether this is correct: either the cited literature is wrong here, or it is not " +
    "transcribed correctly. A doubt is counted here once a moderator has looked at it.",
};
const KEYS_PER_REQUEST = 300;

const counts = {};
const mine = readVotes();

function readVotes() {
  try {
    return JSON.parse(localStorage.getItem("spheres-votes") || "{}");
  } catch {
    return {};
  }
}

function saveVotes() {
  try {
    localStorage.setItem("spheres-votes", JSON.stringify(mine));
  } catch {
    /* private mode */
  }
}

// Where the browser keeps no site data, the token lives as long as the page (votes.js threw there before).
let pageToken = null;
function voteToken() {
  try {
    const kept = localStorage.getItem("spheres-token");
    if (/^[0-9a-f]{32}$/.test(kept ?? "")) return kept;
  } catch {
    if (pageToken) return pageToken;
  }
  const bytes = crypto.getRandomValues(new Uint8Array(16));
  const token = [...bytes].map((x) => x.toString(16).padStart(2, "0")).join("");
  try {
    localStorage.setItem("spheres-token", token);
  } catch {
    pageToken = token;
  }
  return token;
}

/** Puts the two buttons into every [data-vote-key] below root. Without the service (local preview, outage) there are no
 *  buttons rather than broken ones. */
export async function mountVotes(root) {
  if (!WRITE) return;
  const boxes = [...root.querySelectorAll("[data-vote-key]")].filter((box) => !box.dataset.mounted);
  const keys = [...new Set(boxes.map((box) => box.dataset.voteKey))].filter((key) => !(key in counts));
  try {
    for (let i = 0; i < keys.length; i += KEYS_PER_REQUEST) {
      const some = keys.slice(i, i + KEYS_PER_REQUEST).join(",");
      const r = await fetch(`/api/votes?keys=${encodeURIComponent(some)}`);
      if (!r.ok) return;
      Object.assign(counts, await r.json());
    }
  } catch {
    return;
  }
  for (const box of boxes) {
    box.dataset.mounted = "1";
    draw(box);
  }
}

function draw(box) {
  const key = box.dataset.voteKey;
  const n = counts[key] || { confirm: 0, doubt: 0, doubt_resolved: 0 };
  const voteButton = (kind, glyph) => {
    const isMine = mine[key] === kind;
    const click = () => (kind === "doubt" && !isMine ? askDoubt(box) : cast(box, isMine ? null : kind));
    const btn = button(`${glyph} ${kind} ${n[kind]}`, click, `vote ${kind}`);
    btn.title = VOTE_HELP[kind] + (isMine ? " This is your vote; click again to withdraw it." : "");
    btn.setAttribute("aria-pressed", String(isMine));
    return btn;
  };
  box.replaceChildren(voteButton("confirm", "✓"), " ", voteButton("doubt", "⚑"));
  if (n.doubt_resolved) box.append(el("span", "legend", ` (${n.doubt_resolved} resolved)`));
  // Doubts count only once a moderator has shown them (Konrad, 2026-12-06): say so to the sender.
  if (mine[key] === "doubt" && box.dataset.justDoubted)
    box.append(el("span", "legend vote-note", " Thank you. Your doubt is counted once a moderator has looked at it."));
}

function askDoubt(box) {
  if (box.querySelector("form")) return;
  const id = `doubt-${Math.random().toString(36).slice(2)}`;
  const reason = el("textarea", { id, rows: 3, maxLength: 2000 });
  const form = el(
    "form",
    "doubt-form",
    el("p", "legend", VOTE_HELP.doubt),
    el("label", { htmlFor: id }, "What is wrong, in a few words (optional; public once a moderator has read it)"),
    reason,
    // Consent version 2 (service/web.py CONSENT): sending a reason is the declaration next to the button.
    el(
      "p",
      "legend",
      "If you write a reason: I am at least 18 years old, and I dedicate the reason to the public domain (CC0 1.0).",
    ),
    el("button", { type: "submit" }, "Send doubt"),
    " ",
    button("Cancel", () => form.remove()),
  );
  form.addEventListener("submit", (ev) => {
    ev.preventDefault();
    cast(box, "doubt", reason.value.trim() || null);
  });
  box.append(form);
  reason.focus();
}

/** Sends a vote; kind null withdraws it. */
async function cast(box, kind, reason = null) {
  const key = box.dataset.voteKey;
  try {
    const r = await fetch("/api/vote", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ key, token: voteToken(), kind, reason, consent: reason ? "2" : undefined }),
    });
    const answer = await r.json();
    if (!r.ok) throw new Error(answer.error || "failed");
    counts[key] = answer.counts;
  } catch (e) {
    box.querySelector(".vote-error")?.remove();
    box.append(el("span", "vote-error", ` Vote not recorded: ${e.message}`));
    return;
  }
  if (kind) mine[key] = kind;
  else delete mine[key];
  saveVotes();
  for (const same of document.querySelectorAll("[data-vote-key]")) {
    if (same.dataset.voteKey !== key) continue;
    if (kind === "doubt") same.dataset.justDoubted = "1";
    else delete same.dataset.justDoubted;
    if (same.dataset.mounted) draw(same);
  }
}
