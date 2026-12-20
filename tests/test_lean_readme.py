"""lean/README.md lists every Lean file that is written by hand, under the folder it is in."""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "AtlasOfSpheres"
TOP = "the top"


def _listed() -> dict[str, str]:
    """File name -> the folder of the section that lists it."""
    out: dict[str, str] = {}
    folder = ""
    for line in (
        (ROOT / "lean" / "README.md").read_text(encoding="utf-8").splitlines()
    ):
        if line.startswith("### "):
            m = re.match(r"### `Theory/([A-Za-z0-9/]+)/`", line)
            folder = (
                m.group(1)
                if m
                else TOP
                if line.startswith("### At the top")
                else ""
            )
        elif m := re.match(r"\| `([^`]+\.lean)` \|", line):
            assert m.group(1) not in out, f"{m.group(1)} is listed twice"
            out[m.group(1)] = folder
    return out


def test_every_hand_written_file_is_listed() -> None:
    files = {
        p.name: TOP
        for p in LEAN.glob("*.lean")
        if "ATLAS-STUB-BEGIN" not in p.read_text(encoding="utf-8")
    }
    theory = sorted((LEAN / "Theory").rglob("*.lean"))
    assert len({p.name for p in theory}) == len(theory), (
        "two files of Theory/ share a name"
    )
    files |= {
        p.name: p.parent.relative_to(LEAN / "Theory").as_posix() for p in theory
    }
    assert all(
        len(p.relative_to(LEAN / "Theory").parts) in (2, 3) for p in theory
    ), "Theory/ has at most two levels of folders"
    assert files == _listed()


def test_the_interface_files_are_named() -> None:
    text = (ROOT / "lean" / "README.md").read_text(encoding="utf-8")
    for p in (LEAN / "Interface").glob("*.lean"):
        assert f"`{p.name}`" in text, p.name
