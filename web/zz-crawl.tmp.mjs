import { chromium } from "playwright";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const B = "http://127.0.0.1:8851"; const out = process.argv[2];
const files = execFileSync("find", ["dist", "-name", "index.html"], { encoding: "utf8" }).trim().split("\n");
const paths = files.filter((f) => /id="grid"/.test(readFileSync(f, "utf8"))).map((f) => f.slice(4, -10)).sort();
const br = await chromium.launch(); const res = []; const links = new Set(); let cells = 0, views = 0; const todo = [...paths];
const save = (x) => writeFileSync(out, `${x} pages ${paths.length} left ${todo.length} views ${views} cells ${cells} links ${links.size}\n` + res.map((r) => JSON.stringify(r)).join("\n"));
await Promise.all(Array.from({ length: 4 }, async (_, k) => {
  const ctx = await br.newContext({ viewport: k % 2 ? { width: 375, height: 812 } : { width: 1280, height: 800 } });
  while (todo.length) {
    const p = todo.shift(); const errs = [];
    try {
      const page = await ctx.newPage(); page.on("pageerror", (e) => errs.push("page: " + e)); page.on("console", (m) => { if (["error", "warning"].includes(m.type())) errs.push("console: " + m.text()); });
      await page.goto(B + p); await page.waitForSelector("#grid button.cell", { timeout: 30000 });
      const { bases, coefs } = await page.evaluate(async () => { const s = document.querySelector("[data-src]").dataset.src; const D = (await import("/assets/data/" + s)).default; return { bases: D.bases, coefs: ["Z", "Q", "2", "inv", "loc", "3"] }; });
      const qs = [...bases.map((b) => `?base=${b}`), "?coef=Q", "?coef=loc&p=2", "?coef=loc&p=3", "?coef=comp&p=2", "?coef=inv"];
      for (const q of qs) {
        errs.length = 0; await page.goto(B + p + q); await page.waitForSelector("#grid button.cell", { timeout: 30000 });
        const r = await page.evaluate(() => {
          let all = [...document.querySelectorAll("#grid button.cell")]; const total = all.length;
          if (all.length > 250) { const step = all.length / 250; all = Array.from({ length: 250 }, (_, i) => all[Math.floor(i * step)]); }
          const bad = []; const hrefs = new Set(); let empty = 0;
          for (const b of all) {
            const at = b.getAttribute("aria-label") || ""; b.click(); const d = document.querySelector("#drawer");
            const t = d.hidden ? "" : [...d.childNodes].map((n) => { const c = n.cloneNode(true); c.querySelectorAll?.("annotation,code,pre").forEach((x) => x.remove()); return c.textContent; }).join(" ");
            if (t.length < 30) { empty++; if (bad.length < 3) bad.push([at.slice(0, 80), "drawer empty"]); continue; }
            const m = /\bundefined\b|\bNaN\b|\[object|\bnull\b(?!-| co)|@\{|\\[a-zA-Z]{2,}|\$/.exec(t + " " + at + " " + b.textContent.replace(/\\[a-zA-Z]+/g, ""));
            if (m && bad.length < 3) bad.push([at.slice(0, 80), t.slice(Math.max(0, m.index - 60), m.index + 60)]);
            for (const a of d.querySelectorAll("a")) hrefs.add(a.getAttribute("href"));
          }
          return { total, n: all.length, bad, empty, hrefs: [...hrefs] };
        });
        cells += r.n; views++; r.hrefs.forEach((h) => links.add(h));
        if (r.bad.length || errs.length) res.push([p + q, r.empty, r.bad, errs.slice(0, 3)]);
      }
      await page.close();
    } catch (e) { res.push([p, "FAILED " + String(e).slice(0, 200)]); }
    save("running");
  }
  await ctx.close();
}));
await br.close();
const ids = new Map(); const idsOf = (f) => ids.get(f) ?? ids.set(f, new Set([...readFileSync(f, "utf8").matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]))).get(f);
for (const h of links) {
  if (/^(https?:|mailto:)/.test(h ?? "")) continue;
  if (!h || !/^[/#?]/.test(h)) { res.push(["LINK", h]); continue; }
  if (h[0] !== "/") continue; const u = new URL(h, B); const f = "dist" + (u.pathname.endsWith("/") ? u.pathname + "index.html" : u.pathname);
  if (!existsSync(f)) res.push(["DEAD", h]); else if (u.hash && !/=/.test(u.hash) && f.endsWith(".html") && !idsOf(f).has(decodeURIComponent(u.hash.slice(1)))) res.push(["ANCHOR", h]);
}
save("done");
