// The script of every page that has one: it starts what the page contains.
//   explorer.js  the grid with its console; cells.js, drawer.js and cell-links.js draw its parts, grid-core.js, coef.js
//                and gridmap.js hold the logic without the page
//   votes.js     the vote buttons
//   lists.js     the contribution form, the lists of submissions and votes, the references
import { today } from "./cite.js";
import { copyText } from "./dom.js";
import { loadGrid } from "./explorer.js";
import { initContribute, initRefSort, initSubmissions, initVoteList } from "./lists.js";
import { mountVotes } from "./votes.js";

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

const grid = document.querySelector("table#grid[data-src]");
if (grid) loadGrid(grid);
initAccessed();
initCopy();
mountVotes(document);
initContribute();
initSubmissions();
initVoteList();
initRefSort();
