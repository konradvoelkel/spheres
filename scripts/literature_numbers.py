"""How much literature stands behind the atlas, as the site shows it (Konrad, 2026-12-18): how many research papers
the literature campaign considered, how many it judged by title and abstract, how many it read, how many it
set aside as not about spheres.

The campaign's state is local (research/literature/README.md); only these counts are published. Never exported:
titles, authors, seeds, depths, findings. The number of works the atlases cite comes from the data at build time.

    uv run python scripts/literature_numbers.py

writes ``web/literature-numbers.json``; run it after a session of the campaign and commit the file. Without the
campaign's state (a fresh checkout, CI) it leaves the committed file alone.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from literature.campaign import LIT, Campaign, today  # noqa: E402

OUT = ROOT / "web" / "literature-numbers.json"
# read: the reading finished, its findings checked (`checked`) or sent on as unclear (`needs_konrad`). Not "in full":
# most papers were read in part (`coverage: partial`), and all of them for the statements, not the proofs
READ = ("checked", "needs_konrad")


def numbers(c: Campaign) -> dict[str, object]:
    states = Counter(p["state"] for p in c.papers.values())
    considered = sum(states.values())
    return {
        "about": "Counts from the Atlas of Spheres literature campaign; written by scripts/literature_numbers.py.",
        "as_of": today(),
        "considered": considered,
        "judged": considered - states["new"],
        "read": sum(states[s] for s in READ),
        "set_aside": states["skipped"],
        "no_copy": states["unavailable"],
    }


def main() -> int:
    if not (LIT / "papers.jsonl").exists():
        print(
            f"literature_numbers.py: no campaign state in {LIT}; {OUT.relative_to(ROOT)} left as it is"
        )
        return 0
    data = numbers(Campaign(LIT))
    OUT.write_text(
        json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(
        f"literature_numbers.py: {data['considered']} considered, {data['read']} read -> {OUT.relative_to(ROOT)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
