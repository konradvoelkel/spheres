// Smoke test. By default against the built dist/ on a local server (run site/build.sh first).
// Against the live site: SMOKE_BASE_URL=https://spheres.konradvoelkel.com npx playwright test
// SMOKE_PIN_IP=<ip> additionally maps that host to the IP inside Chromium, for a local resolver
// that has not caught up with new DNS yet. Uses the cached Chromium of Playwright 1.65.1.
import { defineConfig } from "@playwright/test";

const PORT = 8795;
const live = process.env.SMOKE_BASE_URL;
const pin = process.env.SMOKE_PIN_IP;
const host = live ? new URL(live).host : null;

export default defineConfig({
  testDir: "web/e2e",
  timeout: 30_000,
  retries: 0,
  reporter: "line",
  use: {
    baseURL: live || `http://127.0.0.1:${PORT}`,
    browserName: "chromium",
    launchOptions: pin && host ? { args: [`--host-resolver-rules=MAP ${host} ${pin}`] } : {},
  },
  webServer: live ? undefined : {
    command: `python3 -m http.server ${PORT} --bind 127.0.0.1 --directory dist`,
    url: `http://127.0.0.1:${PORT}/robots.txt`,
    reuseExistingServer: false,
  },
});
