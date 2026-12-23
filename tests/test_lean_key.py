"""scripts/lean_key.py: what makes CI build the Lean library again, and what does not."""

from __future__ import annotations

import subprocess
import sys
from typing import Any

import lean_key as K
import pytest
from conftest import ROOT, minimal


def test_the_programs_are_all_that_python_loads() -> None:
    """The imports followed by reading are the imports that happen."""
    code = (
        "import sys; sys.path.insert(0, 'scripts')\n"
        "import sync_lean_stubs, lean_debt, lean_key\n"
        "print(*(m.__file__ for m in list(sys.modules.values()) if getattr(m, '__file__', None)), sep='\\n')"
    )
    r = subprocess.run(
        [sys.executable, "-c", code],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    loaded = {
        p
        for p in map(str.strip, r.stdout.split("\n"))
        if p.startswith(str(ROOT / "scripts"))
    }
    assert loaded
    assert loaded <= {str(p) for p in K.programs()}


def test_the_inputs_hold_the_lean_files_the_pins_and_the_list() -> None:
    names = set(K.inputs())
    assert {
        "lean/AtlasOfSpheres.lean",
        "lean/lake-manifest.json",
        "lean/lean-toolchain",
        "lean/lakefile.toml",
        "lean/proved.txt",
        "lean/AxiomAudit.lean",
        "lean/ArgumentExport.lean",
        "scripts/atlas/lean.py",
        ".github/workflows/ci.yml",
    } <= names
    assert not [n for n in names if n.endswith(".md") or ".lake" in n]


def test_every_tracked_lean_file_counts() -> None:
    tracked = subprocess.run(
        ["git", "ls-files", "lean"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.split()
    assert {t for t in tracked if not t.endswith(".md")} <= set(K.inputs())


@pytest.mark.parametrize(
    ("change", "counts"),
    [
        (lambda e: e["lean"].update(status="proved"), True),
        (lambda e: e["value"].update(sheaf="W"), False),
        (lambda e: e.update(title="another title"), False),
    ],
    ids=["lean.status", "value", "title"],
)
def test_what_counts_of_an_entry(change: Any, counts: bool) -> None:
    before = minimal()
    after = minimal()
    change(after["entries"][0])
    assert (K.from_data(before) != K.from_data(after)) is counts
