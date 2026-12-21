// Light or dark (Konrad, 2026-12-16): the site follows the system; the button in the header switches this browser to the
// other one. A classic script in the head, before the stylesheet, so that a page never flashes in the wrong colours.
// The choice is kept only while it differs from the system's: switching back removes it, and the site follows the
// system again. Without JavaScript the button stays hidden.
(() => {
  const KEY = "spheres-theme";
  const root = document.documentElement;
  const dark = matchMedia("(prefers-color-scheme: dark)");
  const system = () => (dark.matches ? "dark" : "light");
  const stored = () => {
    try {
      const t = localStorage.getItem(KEY);
      return t === "light" || t === "dark" ? t : null;
    } catch {
      return null;
    }
  };
  let choice = stored();
  const shown = () => choice ?? system();
  // The browser's bar follows the chosen colours too, not only the system's (Modern Web Guidance, dark-mode-toggle):
  // the two theme-color metas of the frame get the chosen one's colour, and their own back when the choice goes.
  const BAR = { light: "#ffffff", dark: "#111417" };
  function applyBar() {
    for (const m of document.querySelectorAll('meta[name="theme-color"]')) {
      const own = m.media.includes("dark") ? BAR.dark : BAR.light;
      m.content = choice ? BAR[choice] : own;
    }
  }
  function apply() {
    if (choice) root.dataset.theme = choice;
    else delete root.dataset.theme;
    applyBar();
    const b = document.querySelector("button[data-theme-switch]");
    if (!b) return;
    b.title = `Switch to ${shown() === "dark" ? "light" : "dark"} mode`;
    b.setAttribute("aria-label", b.title);
    b.hidden = false;
  }
  apply();
  document.addEventListener("DOMContentLoaded", () => {
    apply();
    document.querySelector("button[data-theme-switch]")?.addEventListener("click", () => {
      const next = shown() === "dark" ? "light" : "dark";
      choice = next === system() ? null : next;
      try {
        if (choice) localStorage.setItem(KEY, choice);
        else localStorage.removeItem(KEY);
      } catch {
        /* private mode: this page only */
      }
      apply();
    });
  });
  dark.addEventListener("change", apply);
  addEventListener("storage", (ev) => {
    if (ev.key === KEY || ev.key === null) {
      choice = stored();
      apply();
    }
  }); // other tabs
})();
