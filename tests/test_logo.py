"""The logo files are what scripts/logo.py writes."""

from __future__ import annotations

import subprocess
import sys

from conftest import ROOT


def test_logo_files_are_generated() -> None:
    r = subprocess.run(
        [sys.executable, str(ROOT / "scripts/logo.py"), "--check"],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stderr
