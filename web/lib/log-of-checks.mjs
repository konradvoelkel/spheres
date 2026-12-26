// The log of checks as one text: docs/VERIFICATION.md with the newest days, and docs/verification/ with the older ones.
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";

export function logOfChecks(root) {
  const older = join(root, "docs/verification");
  const days = readdirSync(older)
    .filter((f) => f.endsWith(".md"))
    .sort()
    .map((f) => join(older, f));
  return [join(root, "docs/VERIFICATION.md"), ...days].map((f) => readFileSync(f, "utf8")).join("\n");
}
