// The script of every page that has one: it starts what the page contains.
//   explorer.js  the grid with its console; cells.js, drawer.js and cell-links.js draw its parts, grid-core.js, coef.js
//                and gridmap.js hold the logic without the page
//   find.js      "Go to a group" on the home page; find-core.js reads what is typed
//   lists.js     the contribution form, the list of submissions, the references
import { today } from "./cite.js";
import { copyText } from "./dom.js";
import { loadGrid } from "./explorer.js";
import { initFind } from "./find.js";
import { initContribute, initRefSort, initSubmissions } from "./lists.js";

/** Citations in the HTML carry the build's date as their access date; the reader's today replaces it. */
function initAccessed() {
  for (const n of document.querySelectorAll("[data-accessed]"))
    if (n.dataset.accessed) n.textContent = n.textContent.replaceAll(n.dataset.accessed, today());
}

function initCopy() {
  for (const btn of document.querySelectorAll("button[data-copy]")) {
    btn.hidden = false;
    btn.addEventListener("click", () => copyText(btn, document.getElementById(btn.dataset.copy).textContent));
  }
}

/** The votes ended on 2026-12-23: what they kept in the browsers of those who voted goes. */
function forgetVotes() {
  try {
    for (const key of ["spheres-token", "spheres-votes"]) localStorage.removeItem(key);
  } catch {
    /* no site data allowed: nothing was kept */
  }
}

const grid = document.querySelector("table#grid[data-src]");
if (grid) loadGrid(grid);
initFind();
initAccessed();
initCopy();
initContribute();
initSubmissions();
forgetVotes();
initRefSort();
