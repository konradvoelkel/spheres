"""No tracked file names a path of this machine (the history was rewritten to remove them; keep it so)."""

import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Assembled from parts, so that this file does not match itself.
PATTERNS = [
    "/home/" + "konrad",
    "/media/" + "konrad",
    "xtra" + "space",
    "~/" + "files/",
]


def test_no_machine_paths_in_tracked_files() -> None:
    files = subprocess.run(
        ["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, check=True
    ).stdout.split(b"\0")
    hits = []
    for name in filter(None, files):
        path = ROOT / name.decode()
        if not path.is_file():
            continue
        text = path.read_bytes()
        hits += [
            f"{name.decode()}: {p}" for p in PATTERNS if p.encode() in text
        ]
    assert not hits, (
        "machine paths in tracked files (name the place in words, see CLAUDE.local.md):\n"
        + "\n".join(hits)
    )
