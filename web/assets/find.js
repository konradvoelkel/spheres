// The form "Go to a group" on the home page (find-core.js reads what is typed).
import { findGroup } from "./find-core.js";

export function initFind() {
  const form = document.querySelector("form.find-group");
  if (!form) return;
  const atlas = JSON.parse(form.dataset.atlas);
  const say = form.querySelector("[role=status]");
  form.addEventListener("input", () => (say.textContent = ""));
  form.addEventListener("submit", (ev) => {
    ev.preventDefault();
    const found = findGroup(form.elements.group.value, atlas);
    if (found.url) location.assign(found.url);
    else say.textContent = found.say;
  });
}
