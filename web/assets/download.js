// "Download PDF" (Konrad, 2026-12-07): the browser's print dialog, where "Save as PDF" writes the page in its print
// layout (style.css, @media print). Without JavaScript the button stays hidden.
for (const b of document.querySelectorAll("button[data-print]")) {
  b.hidden = false;
  b.addEventListener("click", () => window.print());
}

// A grid wider than the paper is scaled to its width while printing (a PDF can be zoomed into); also for Ctrl+P.
// 680 CSS px: an A4 or Letter page less the browser's default margins.
const PAPER = 680;
addEventListener("beforeprint", () => {
  for (const w of document.querySelectorAll(".gridwrap")) {
    const t = w.querySelector("table");
    if (t && t.scrollWidth > PAPER) w.style.zoom = String(PAPER / t.scrollWidth);
  }
});
addEventListener("afterprint", () => {
  for (const w of document.querySelectorAll(".gridwrap")) w.style.zoom = "";
});
