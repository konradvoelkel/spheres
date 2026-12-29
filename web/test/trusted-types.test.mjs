// Only web/assets/html.js writes HTML (SPEC §12.3). The browser enforces it where the server sends the header, but only on the
// code a test or a reader reaches; this reads all of it.
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { test } from "node:test";

const ASSETS = new URL("../assets/", import.meta.url);
const SERVICE = new URL("../../service/", import.meta.url);
const THE_ONE = "html.js";

/** What turns a string into markup, a script or a script's address. Reading `innerHTML` is allowed. */
const SINKS = [
  [/\b(?:inner|outer)HTML["'`\]]*\s*(?:[+?|&]*=(?![=>])|:)/, "writes innerHTML or outerHTML"],
  [/\bsrcdoc\b/, "writes a frame's document"],
  [/\b(?:insertAdjacentHTML|setHTMLUnsafe|parseHTMLUnsafe|createContextualFragment|parseFromString)\b/, "parses HTML"],
  [/\bdocument\s*\.\s*write(?:ln)?\b/, "document.write"],
  [/\beval\s*\(|\bnew\s+Function\b|\bset(?:Timeout|Interval)\s*\(\s*["'`]/, "runs a string as code"],
  [
    /\bnew\s+(?:Shared)?Worker\b|\bserviceWorker\b|\bimportScripts\b|createElement(?:NS)?\([^)]*["'`]script/,
    "loads a script",
  ],
  [/\bsetAttribute\(\s*["'`]on/, "sets an event handler as text"],
  [/\bcreatePolicy\b/, "makes a policy of its own"],
];
const sinksIn = (source) => SINKS.filter(([pattern]) => pattern.test(source)).map(([, what]) => what);

test("the patterns find each kind of sink, and leave reading alone", () => {
  for (const bad of [
    "a.innerHTML = x",
    "a.innerHTML =\n  x",
    "a.innerHTML += x",
    'a["innerHTML"] = x',
    'el("p", { innerHTML: x })',
    "a.outerHTML = x",
    'a.insertAdjacentHTML("beforeend", x)',
    "document.write(x)",
    "range.createContextualFragment(x)",
    'new DOMParser().parseFromString(x, "text/html")',
    "frame.srcdoc = x",
    "eval(x)",
    'setTimeout("x()", 1)',
    'document.createElement("script")',
    'trustedTypes.createPolicy("other", {})',
  ])
    assert.equal(sinksIn(bad).length, 1, bad);
  for (const good of [
    'data.setData("text/html", box.innerHTML)',
    "if (a.innerHTML === b) c()",
    "setTimeout(() => f(), 1)",
  ])
    assert.deepEqual(sinksIn(good), [], good);
});

test("only html.js writes HTML in the browser", () => {
  const files = readdirSync(ASSETS).filter((f) => f.endsWith(".js"));
  assert.ok(files.includes(THE_ONE));
  for (const file of files.filter((f) => f !== THE_ONE))
    assert.deepEqual(
      sinksIn(readFileSync(new URL(file, ASSETS), "utf8")),
      [],
      `${file}: use el() with text (dom.js), or setHtml() (html.js) for HTML of our own build`,
    );
  // one policy, under the name the server's header allows
  const one = readFileSync(new URL(THE_ONE, ASSETS), "utf8");
  assert.deepEqual(
    [...one.matchAll(/createPolicy\??\.?\("(\w+)"/g)].map((m) => m[1]),
    ["spheres"],
  );
  assert.equal(one.match(/\.innerHTML\s*=/g).length, 1);
});

test("the pages of the service have no script and no inline handler", () => {
  for (const file of readdirSync(SERVICE).filter((f) => f.endsWith(".py")))
    assert.doesNotMatch(readFileSync(new URL(file, SERVICE), "utf8"), /<script|\son[a-z]+=["'{]|javascript:/i, file);
});
