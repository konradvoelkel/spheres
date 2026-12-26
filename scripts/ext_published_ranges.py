"""Ranges for the orders of the 2-primary stable stems 91 to 173 from the data set of Lin, Wang and Xu (Zenodo 14272279).

    uv run python scripts/ext_published_ranges.py FOLDER [--write]

FOLDER holds S0_AdamsE2_ss.csv of that data set. There a class of level 9000 is a permanent cycle that no known
differential hits; a level 10000 - r with an empty `diff` is a class whose d_r and later differentials are undetermined. The paper (arXiv
2412.10876v2, sections 2.1, 3.1 and 4) names no last stem: each row has a machine proof, the table goes to stem + filtration
261. That is all of the E_2-page up to stem 174 (the stems 175 and 176 have classes in filtration 88 and 87), and the range of a stem needs the stem after it: so 173 is the last.

Upper end: the classes of level 9000 and the undetermined ones of the stem. Lower end: the classes of level 9000, less
those that the undetermined differentials from the next stem can hit: each at most one, at filtration s + r or above.
Lemma 5.65 of Isaksen, Wang and Xu (arXiv 2001.04511v3) settles the one that is open from stem 92: d_5(g_3) = h_6 d_0^2.
Their table for the cofibre of tau (Zenodo 6987227) settles d_5(D_11) from stem 109: it is not zero.

Test, in every run: the known 2-primary order lies in the range in each stem from 1 to 90 for which the atlas has the group."""

import argparse
import csv
import io
import json
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/ext/stem-ranges-lwx-2.json"
FIRST, LAST = 91, 173
# Classes whose first undetermined differential is not zero: Lemma 5.65 for d_5(g_3), and for d_5(D_11) the entry
# `classical_stable_pi_109_two_primary_lwx`.
SETTLED = {(92, 4), (109, 5)}


def read(path: Path) -> list[dict[str, str]]:
    raw = path.read_bytes()
    text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8")
    return list(csv.DictReader(io.StringIO(text)))


def ranges(
    rows: list[dict[str, str]], lemma: bool = True
) -> dict[int, tuple[int, int]]:
    survive: dict[int, list[int]] = defaultdict(list)
    undecided: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for r in rows:
        stem, s, level = int(r["stem"]), int(r["s"]), int(r["level"])
        if level == 9000:
            survive[stem].append(s)
        elif 5000 < level < 9999 and r["diff"] == "[NULL]":
            undecided[stem].append((s, 10000 - level))
    out = {}
    for stem in range(1, LAST + 1):
        left = sorted(survive[stem], reverse=True)
        hit = 0
        for s, d in sorted(undecided[stem + 1], key=lambda x: -sum(x)):
            if lemma and (stem + 1, s) in SETTLED:
                assert s + d in left
                left.remove(s + d)
                continue
            reach = [t for t in left if t >= s + d]
            if reach:
                left.remove(min(reach))
                hit += 1
        own = sum(
            not (lemma and (stem, s) in SETTLED) for s, _ in undecided[stem]
        )
        out[stem] = (len(left), len(left) + hit + own)
    return out


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("folder", type=Path)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    found = ranges(read(args.folder / "S0_AdamsE2_ss.csv"))
    known = json.loads(
        (ROOT / "tests/fixtures/two_primary_orders_1_90.json").read_text()
    )
    for stem, order in known.items():
        low, high = found[int(stem)]
        assert low <= order <= high, (stem, low, order, high)
    print(
        f"the known order lies in the range in all {len(known)} stems to compare"
    )
    rows = [[k, *found[k]] for k in range(FIRST, LAST + 1)]
    print(*rows)
    if args.write:
        doc = {
            "columns": ["stem", "at_least", "at_most"],
            "sources": [
                "zenodo:14272279",
                "arxiv:2001.04511v3, Lemma 5.65",
                "zenodo:6987227, d_5(DD11)",
            ],
            "rows": rows,
        }
        OUT.write_text(json.dumps(doc, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
