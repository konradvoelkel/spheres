"""The docstrings of the Lean files are Verso (lean/STYLE.md §3). The build checks the markup; what it cannot see is
Markdown that Verso reads as something else or prints as it stands: `$x$`, `**x**`, and a table outside a code block."""

import re
from collections.abc import Iterator
from pathlib import Path

import pytest

LEAN = Path(__file__).resolve().parent.parent / "lean"
FILES = sorted((LEAN / "AtlasOfSpheres").rglob("*.lean")) + sorted(
    LEAN.glob("*.lean")
)
_DOC = re.compile(r"/-[-!](.*?)-/", re.S)
# what is not prose: a code block, a formula, a code span
_LITERAL = re.compile(r"^```.*?^```|\$\$?`[^`]*`|``.+?``|`[^`]*`", re.S | re.M)
_MARKDOWN = {
    "a formula between dollars": re.compile(r"\$[^$\n]+\$"),
    "bold with two stars": re.compile(r"\*\*"),
    "a table outside a code block": re.compile(r"^\s*\|.*\|\s*$", re.M),
}


def markdown(text: str) -> Iterator[str]:
    """What is still Markdown in the doc comments of a Lean file, with its line."""
    for m in _DOC.finditer(text):
        prose = _LITERAL.sub(lambda s: re.sub(r"[^\n]", " ", s[0]), m[1])
        for what, pattern in _MARKDOWN.items():
            for hit in pattern.finditer(prose):
                line = text.count("\n", 0, m.start(1) + hit.start()) + 1
                yield f"line {line}: {what}"


def test_no_docstring_is_markdown() -> None:
    assert len(FILES) > 400
    found = [
        f"{f.relative_to(LEAN)}, {x}"
        for f in FILES
        for x in markdown(f.read_text(encoding="utf-8"))
    ]
    assert found == []


@pytest.mark.parametrize(
    ("doc", "n"),
    [
        ("/-- *Bold*, $`x_1`, `a ** b` and `$x$`. -/", 0),
        ("/-! ```\n| a | b |\n``` -/", 0),
        ("/-- The group $x$. -/", 1),
        ("/-- **Bold.** -/", 2),
        ("/-!\n| a | b |\n-/", 1),
    ],
)
def test_the_test_sees_markdown(doc: str, n: int) -> None:
    assert len(list(markdown(doc))) == n
