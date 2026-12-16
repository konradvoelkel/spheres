"""lean/README.md lists every Lean file that is written by hand."""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "AtlasOfSpheres"


def test_every_hand_written_file_is_listed() -> None:
    files = {
        p.name
        for p in LEAN.glob("*.lean")
        if "ATLAS-STUB-BEGIN" not in p.read_text(encoding="utf-8")
    }
    text = (ROOT / "lean" / "README.md").read_text(encoding="utf-8")
    assert files == set(re.findall(r"^\| `([^`]+\.lean)` \|", text, re.M))
