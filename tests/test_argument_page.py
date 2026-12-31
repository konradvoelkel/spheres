"""scripts/argument_page.py: the page of an argument is made from the export alone, in an order of dependency, and
says where a sentence is missing."""

from __future__ import annotations

import json
import os
import re
import shutil
from collections.abc import Sequence
from pathlib import Path
from typing import Any

import argument_page as A
import pytest

ROOT = Path(__file__).resolve().parent.parent
BUILT = (
    ROOT / "lean" / ".lake" / "build" / "lib" / "lean" / "AtlasOfSpheres.olean"
)


def decl(
    name: str,
    module: str,
    line: int,
    *,
    kind: str = "theorem",
    doc: str | None = None,
    statement: str | None = None,
    value: str | None = None,
    uses_s: Sequence[str] = (),
    uses_b: Sequence[str] = (),
    leaves_b: Sequence[str] = (),
) -> dict[str, Any]:
    return {
        "name": name,
        "display": name,
        "private": False,
        "kind": kind,
        "doc": doc,
        "statement": statement or f"{name} : True",
        "value": value,
        "fields": [],
        "module": module,
        "file": "lean/" + module.replace(".", "/") + ".lean",
        "firstLine": line - 1,
        "line": line,
        "lastLine": line + 3,
        "usesInStatement": list(uses_s),
        "usesInBody": list(uses_b),
        "leavesInStatement": [],
        "leavesInBody": list(leaves_b),
    }


A_MOD = "AtlasOfSpheres.Theory.Classical.A"
B_MOD = "AtlasOfSpheres.Theory.Classical.B"
GEN = "AtlasOfSpheres.ClassicalUnstable.Families"
ROOT_NAME = "AtlasOfSpheres.ClassicalUnstable.stem"


def export() -> dict[str, Any]:
    """A small export: a root in a generated file, a theorem in B, two lemmas and a definition in A."""
    ds = [
        decl(
            "AtlasOfSpheres.X",
            A_MOD,
            10,
            kind="definition",
            doc="The space $X$.",
            statement="AtlasOfSpheres.X : Type",
            value="Unit",
        ),
        decl(
            "AtlasOfSpheres.A.first",
            A_MOD,
            20,
            doc="**The space is not empty.** As `X` shows; see `A.second`.",
            uses_s=["AtlasOfSpheres.X"],
            leaves_b=[
                "Nat.succ_le",
                "TauCeti.big",
                "instFoo",
                "Eq.trans",
                "LT.lt.ne",
            ],
        ),
        decl(
            "AtlasOfSpheres.A.second",
            A_MOD,
            40,
            uses_b=["AtlasOfSpheres.A.first"],
        ),
        decl(
            "AtlasOfSpheres.B.main",
            B_MOD,
            12,
            doc="The main theorem. It has two sentences.",
            uses_s=["AtlasOfSpheres.X"],
            uses_b=["AtlasOfSpheres.A.second", "AtlasOfSpheres.A.first"],
        ),
        decl(
            ROOT_NAME,
            GEN,
            30,
            doc="Atlas family `stem`: The stem: $\\pi_4(S^3)\\cong\\mathbb{Z}/2$.\n"
            "Status `proved`; verification `citation_checked`.\n"
            "Value: Z/2. See [the atlas](https://spheres.konradvoelkel.com/classical-unstable/f/stem/). ",
            uses_b=["AtlasOfSpheres.B.main"],
        ),
    ]
    return {
        "schema": 1,
        "lean": "4.37.0",
        "roots": [
            {
                "name": ROOT_NAME,
                "declaration": ROOT_NAME,
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
            }
        ],
        # the exporter's order is not the page's: the page sorts
        "order": [d["name"] for d in reversed(ds)],
        "declarations": {d["name"]: d for d in reversed(ds)},
        "leaves": {
            "Nat.succ_le": {
                "name": "Nat.succ_le",
                "kind": "theorem",
                "library": "mathlib",
                "module": "Mathlib.Order.Basic",
                "doc": "A number below its successor. More words.",
            },
            "TauCeti.big": {
                "name": "TauCeti.big",
                "kind": "theorem",
                "library": "TauCeti",
                "module": "TauCeti.Big",
                "doc": "**The big theorem.**",
            },
            "LT.lt.ne": {
                "name": "LT.lt.ne",
                "kind": "theorem",
                "library": "mathlib",
                "module": "Mathlib.Order.Basic",
                "doc": "**Alias** of `ne_of_lt`.",
            },
            "instFoo": {
                "name": "instFoo",
                "kind": "instance",
                "library": "mathlib",
                "module": "Mathlib.Foo",
                "doc": None,
            },
            "Eq.trans": {
                "name": "Eq.trans",
                "kind": "theorem",
                "library": "Lean",
                "module": "Init.Prelude",
                "doc": None,
            },
        },
        "modules": {
            A_MOD: {
                "file": "lean/AtlasOfSpheres/Theory/Classical/A.lean",
                "docs": [
                    {"doc": "# The file A\n\nWhat A is about.", "line": 3},
                    {"doc": "### Never reached", "line": 14},
                    {"doc": "### The lemmas", "line": 15},
                ],
            },
            B_MOD: {
                "file": "lean/AtlasOfSpheres/Theory/Classical/B.lean",
                "docs": [],
            },
            GEN: {
                "file": "lean/AtlasOfSpheres/ClassicalUnstable/Families.lean",
                "docs": [],
            },
        },
    }


def sources(file: str) -> Sequence[str] | None:
    """`A.second` is written `lemma`; no other file can be read."""
    if not file.endswith("/A.lean"):
        return None
    lines = [""] * 60
    lines[19] = "theorem first : Nonempty X := by"
    lines[39] = "lemma second : True := trivial"
    return lines


def test_parse_rejects_another_schema() -> None:
    with pytest.raises(ValueError, match="schema"):
        A.parse({**export(), "schema": 2})


def test_steps_follow_dependency_file_by_file() -> None:
    ex = A.parse(export())
    names = [d.name for d in A.steps(ex, ROOT_NAME)]
    assert names == [
        "AtlasOfSpheres.X",
        "AtlasOfSpheres.A.first",
        "AtlasOfSpheres.A.second",
        "AtlasOfSpheres.B.main",
        ROOT_NAME,
    ]
    # only what the root rests on
    assert A.closure(ex, "AtlasOfSpheres.A.first") == {
        "AtlasOfSpheres.A.first",
        "AtlasOfSpheres.X",
    }


def test_a_step_that_uses_a_later_one_is_an_error() -> None:
    j = export()
    j["declarations"]["AtlasOfSpheres.X"]["usesInBody"] = [
        "AtlasOfSpheres.A.first"
    ]
    with pytest.raises(ValueError, match="later"):
        A.steps(A.parse(j), ROOT_NAME)


def test_labels_come_from_the_keyword_in_the_file() -> None:
    ex = A.parse(export())
    ds = ex.declarations
    assert A.label(ds["AtlasOfSpheres.A.second"], sources) == "Lemma"
    assert A.label(ds["AtlasOfSpheres.A.first"], sources) == "Theorem"
    # no file: the kind
    assert A.label(ds["AtlasOfSpheres.X"], lambda _: None) == "Definition"


def test_first_sentence_and_atlas_docstring() -> None:
    assert A.first_sentence("One. Two.") == "One."
    assert A.first_sentence("`a.b` is $x. y$ here. Then more.") == (
        "`a.b` is $x. y$ here."
    )
    assert A.first_sentence("Line one\nstill one.\n\nNext paragraph.") == (
        "Line one still one."
    )
    assert A.first_sentence(None) == ""
    ad = A.atlas_doc(export()["declarations"][ROOT_NAME]["doc"])
    assert ad is not None
    assert (ad.what, ad.key) == ("family", "stem")
    assert ad.label == "The stem: $\\pi_4(S^3)\\cong\\mathbb{Z}/2$."
    assert (
        ad.url == "https://spheres.konradvoelkel.com/classical-unstable/f/stem/"
    )
    assert A.atlas_doc("An ordinary docstring.") is None


def test_markup_of_what_lean_makes_of_verso() -> None:
    mk = A.Markup()
    assert mk.block("A *title* \\(or `a_b`\\), 2\\*3.") == (
        "<p>A <em>title</em> (or <code>a_b</code>), 2*3.</p>"
    )
    assert mk.block("Text:\n\n```\n| `a` | < |\n|---|---|\n```") == (
        "<p>Text:</p>\n<pre>| `a` | &lt; |\n|---|---|</pre>"
    )


def test_markup() -> None:
    mk = A.Markup({"A.first": "s2"})
    out = mk.block(
        "# Title\n\nSee `A.first`, `π₄(S³)` and $x<y$ & **bold `c`**.\n\n"
        "* one\n  more\n* two <b>"
    )
    assert "<h3>Title</h3>" in out
    assert '<a href="#s2"><code>A.first</code></a>' in out
    assert (
        '<code class="m">π₄(S³)</code>' in out
    )  # mathematics, not a Lean name
    assert "<strong>bold <code>c</code></strong>" in out
    assert "<ul><li>one more</li><li>two &lt;b&gt;</li></ul>" in out
    assert " &amp; " in out
    done = mk.finish(out, A.plain_math)
    assert '<code class="tex">x&lt;y</code>' in done


def test_page() -> None:
    ex = A.parse(export())
    text = A.page(ex, ROOT_NAME, sources=sources, rev="abc1234")
    # the statement of the atlas is the title, with its page in the atlas
    assert "<h1>The stem: " in text
    assert (
        'href="https://spheres.konradvoelkel.com/classical-unstable/f/stem/"'
        in text
    )
    assert "depends on no axiom beyond the three" in text
    # five steps, each with an anchor, in order
    at = [text.index(f'id="s{i}"') for i in range(1, 6)]
    assert at == sorted(at)
    assert 'id="s6"' not in text
    # a step without a docstring says so, and is not given a sentence; a `lemma` of the source is folded
    second = text[text.index('id="s3"') : text.index('id="s4"')]
    assert text[: text.index('id="s3"')].endswith(
        '<details class="step minor tech" '
    )
    assert '<span class="none">no sentence</span></span></summary>' in second
    assert '<span class="kind">Lemma</span>' in second
    assert 'Proof from <a href="#s2">2</a>' in second
    # the cited theorems with a sentence are named, the others counted; instances are neither
    first = text[text.index('id="s2"') : text.index('id="s3"')]
    assert "<code>TauCeti.big</code>" in first and "(TauCeti)" in first
    assert (
        "A number below its successor." in first and "More words" not in first
    )
    assert "1 of Lean’s core" in first and "1 of mathlib" in first
    assert "instFoo" not in first and "LT.lt.ne" not in first
    # the definition with its body; the link to the file at the commit
    assert "X : Type :=\n  Unit" in text
    assert (
        "/blob/abc1234/lean/AtlasOfSpheres/Theory/Classical/A.lean#L20" in text
    )
    # the file's own title and headings; a heading that no step follows is left out
    assert "The file A" in text and "What A is about." in text
    assert "The lemmas" in text and "Never reached" not in text
    # a name in a docstring leads to its step
    assert '<a href="#s3"><code>A.second</code></a>' in text
    # the outline starts at the root; a technical lemma is named by its number, and what it rests on is a step
    # of the theorem that uses it
    outline = text[text.index('id="outline"') : text.index('id="steps"')]
    assert outline.index('href="#s5"') < outline.index('href="#s4"')
    assert 'technical: <a href="#s3">3</a>' in outline
    assert outline.count('href="#s2"') == 1
    assert "3 theorems, which" in text and "and 1 technical" in text
    # no formula of KaTeX's: no stylesheet of KaTeX's
    assert "KaTeX" not in text and "\x00" not in text


def test_a_proof_with_sorry_is_named() -> None:
    j = export()
    j["roots"][0]["axioms"] = ["propext", "sorryAx"]
    text = A.page(A.parse(j), ROOT_NAME, sources=sources, rev="x")
    assert "Not proved" in text and "sorry" in text


@pytest.mark.skipif(
    shutil.which("node") is None or not (A.KATEX / "katex.min.css").exists(),
    reason="node with KaTeX is not installed",
)
def test_formulas_by_katex_in_one_file() -> None:
    text = A.page(
        A.parse(export()),
        ROOT_NAME,
        sources=sources,
        rev="x",
        math=A.katex_math,
    )
    assert 'class="katex"' in text
    assert "data:font/woff2;base64," in text
    assert "url(fonts/" not in text  # nothing is fetched
    faces = set(re.findall(r"@font-face\{[^}]*?font-family:(\w+)", text))
    assert "KaTeX_AMS" in faces  # \mathbb needs it
    assert "KaTeX_Fraktur" not in faces  # no formula does


def test_statements_of_the_atlas() -> None:
    known = A.statements()
    by_key = {s.key: s for s in known}
    stem = by_key["serre_stem_1"]
    assert stem.name == "AtlasOfSpheres.ClassicalUnstable.serre_stem_1"
    assert stem.proved and not by_key["serre_stem_3_stable"].proved
    assert A.resolve("serre_stem_1", known) == stem.name
    assert A.resolve("Some.Lean.name", known) == "Some.Lean.name"
    twice = [*known, A.Statement("serre_stem_1", "Other.serre_stem_1", True)]
    with pytest.raises(ValueError, match="several"):
        A.resolve("serre_stem_1", twice)


@pytest.mark.skipif(
    os.environ.get("LEAN") != "1"
    or not BUILT.exists()
    or not shutil.which("lake"),
    reason="needs the built Lean library; runs with LEAN=1",
)
def test_the_exporter_on_the_first_stem(tmp_path: Path) -> None:
    """The Lean program and this one together, on the pilot."""
    name = "AtlasOfSpheres.ClassicalUnstable.serre_stem_1"
    out = tmp_path / "argument.json"
    A.run_exporter([name], out)
    j = json.loads(out.read_text(encoding="utf-8"))
    ex = A.parse(j)
    assert set(ex.roots[0].axioms) <= A.STANDARD_AXIOMS
    ds = A.steps(ex, name)
    names = {d.display for d in ds}
    assert "AtlasOfSpheres.FirstStem.spherePi_three_four" in names
    # a theorem of TauCeti is a leaf: cited, not a step
    assert "TauCeti.bijective_sphereSuspensionHom" in ex.leaves
    assert "TauCeti.bijective_sphereSuspensionHom" not in names
    # nothing the elaborator made is a step, and every step is ours
    assert not [n for n in names if "._" in n or ".match_" in n]
    assert all(d.module.startswith("AtlasOfSpheres") for d in ds)
    assert all(x.library != "AtlasOfSpheres" for x in ex.leaves.values())
    text = A.page(ex, name, sources=A.read_sources(), rev="x")
    assert "<h1>The 1-stem" in text
