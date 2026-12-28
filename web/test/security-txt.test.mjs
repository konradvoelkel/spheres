import assert from "node:assert/strict";
import { test } from "node:test";
import { EXPIRES, securityTxt } from "../lib/security-txt.mjs";

const DAY = 24 * 60 * 60 * 1000;

test("security.txt has the fields of RFC 9116, and no contact that is not public", () => {
  assert.deepEqual(securityTxt("https://atlas.example", "https://github.com/some/repo").split("\n"), [
    "Contact: https://github.com/some/repo/security/advisories/new",
    "Contact: https://atlas.example/impressum/",
    `Expires: ${EXPIRES}`,
    "Preferred-Languages: en, de",
    "Canonical: https://atlas.example/.well-known/security.txt",
    "",
  ]);
  assert.doesNotMatch(securityTxt("https://atlas.example", ""), /github/);
});

test("security.txt does not run out unnoticed: this fails 60 days before", () => {
  const left = (Date.parse(EXPIRES) - Date.now()) / DAY;
  assert.ok(
    left > 60,
    `security.txt runs out in ${Math.floor(left)} days: check that its contacts work, then move EXPIRES in ` +
      "web/lib/security-txt.mjs on (docs/MAINTENANCE.md)",
  );
  assert.ok(left <= 366, "RFC 9116 advises at most a year");
});
