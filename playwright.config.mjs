// Smoke test of the built dist/ (run site/build.sh first). Uses the cached Chromium of Playwright 1.65.1.
import { defineConfig } from "@playwright/test";

const PORT = 8795;
export default defineConfig({
  testDir: "web/e2e",
  timeout: 30_000,
  retries: 0,
  reporter: "line",
  use: { baseURL: `http://127.0.0.1:${PORT}`, browserName: "chromium" },
  webServer: {
    command: `python3 -m http.server ${PORT} --bind 127.0.0.1 --directory dist`,
    url: `http://127.0.0.1:${PORT}/robots.txt`,
    reuseExistingServer: false,
  },
});
