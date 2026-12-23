// Smoke test. By default against the built dist/ served by service/dev.py (site, /api, /mod with a
// fake Claude, fresh state each run; run site/build.sh first). The write-path tests skip themselves
// against a live origin, so a live smoke run never submits or votes.
// Against the live site: SMOKE_BASE_URL=https://spheres.konradvoelkel.com npx playwright test
// SMOKE_PIN_IP=<ip> additionally maps that host to the IP inside Chromium, for a local resolver
// that has not caught up with new DNS yet. Uses the cached Chromium of Playwright 1.65.1.
// E2E_PORT=<port> serves the local run on another port, so that checks in several worktrees can run at once.
import { defineConfig } from "@playwright/test";

const PORT = Number(process.env.E2E_PORT) || 8795;
const live = process.env.SMOKE_BASE_URL;
const pin = process.env.SMOKE_PIN_IP;
const host = live ? new URL(live).host : null;

export default defineConfig({
  testDir: "web/e2e",
  fullyParallel: true, // all tests are in one file; 102 s -> 32 s (2026-12-17)
  timeout: 30_000,
  // 15 s for a page to show what is expected, not the default 5: with four workers on a runner of four cores, one of them
  // building a second site, four tests ran out of the 5 s with nothing wrong (main, 2026-12-23).
  expect: { timeout: 15_000 },
  retries: 0,
  reporter: "line",
  use: {
    baseURL: live || `http://127.0.0.1:${PORT}`,
    browserName: "chromium",
    launchOptions: pin && host ? { args: [`--host-resolver-rules=MAP ${host} ${pin}`] } : {},
  },
  webServer: live
    ? undefined
    : {
        command:
          `rm -rf build/e2e-state && uv run python -m service.dev --port ${PORT} --state build/e2e-state --dist ` +
          "dist",
        url: `http://127.0.0.1:${PORT}/robots.txt`,
        reuseExistingServer: false,
      },
});
