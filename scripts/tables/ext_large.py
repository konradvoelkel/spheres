"""The large Ext table over C (SPEC §13.38): from the output of the atlas's fork of sseq to `data/ext/`.

    uv run python scripts/tables/ext_large.py TABLE.csv --tmax 269 --commit bc1744f507 --reference DIR

TABLE.csv is written by `cmot_table.py` of https://github.com/konradvoelkel/sseq (ext/examples), or put together from `sphere.csv` and
`products-sphere.csv` of its `cmot_tables`, which hold the same (checked for the table to 240). DIR holds the
unpacked files of Beauvais-Feisthauer, Chua and Chatham, Zenodo 8021736: their classical Ext groups are compared with the table at tau = 1 in
every bidegree of the stems they cover (to 256), and their d_2 gives the number of classes left on the E_3 page. Two files are written:

- `motivic-c-large.csv.gz`: every class: stem, filtration, index, weight, the power of tau that kills it, and its products by the h_i;
- `large-2.json`: what the table is, and the number of classes in every stem that is complete.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

OUT = Path(__file__).resolve().parents[2] / "data" / "ext"
TABLE = OUT / "motivic-c-large.csv.gz"
SUMMARY = OUT / "large-2.json"


def complete_classical(tmax: int) -> int:
    """The last stem n with all classes of stem + filtration <= tmax: for 0 < n < 2 f - 3 Ext vanishes (Adams)."""
    return max(n for n in range(tmax) if n + (n + 3) // 2 <= tmax)


def complete_motivic(tmax: int) -> int:
    """The same over C, where the vanishing line has slope 1: f <= n for n > 0."""
    return tmax // 2


def rank(rows: list[int]) -> int:
    pivots: dict[int, int] = {}
    for row in rows:
        x = row
        while x and (b := x.bit_length()) in pivots:
            x ^= pivots[b]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def e3_counts(reference: Path, last: int) -> dict[int, int]:
    """The number of classes on the classical E_3 page in the stems 1 to `last`, from the published E_2 page and d_2."""
    dim: Counter[int] = Counter()
    d2: defaultdict[tuple[int, int], list[int]] = defaultdict(list)
    with (reference / "rank.csv").open(encoding="utf-8") as f:
        for r in csv.DictReader(f):
            dim[int(r["stem"])] += int(r["rank"])
    with (reference / "d2.csv").open(encoding="utf-8") as f:
        for r in csv.DictReader(f):
            bits = re.findall(r"\d", r["target"])
            d2[int(r["stem"]), int(r["Adams_filtration"])].append(
                sum(int(x) << i for i, x in enumerate(bits))
            )
    out = {n: dim[n] for n in range(1, last + 2)}
    for (n, _), rows in d2.items():
        k = rank(rows)
        if n <= last + 1 and k:
            out[n] -= k
            if n > 1:
                out[n - 1] -= k
    del out[last + 1]
    return out


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("table", type=Path)
    p.add_argument("--tmax", type=int, required=True)
    p.add_argument("--commit", required=True)
    p.add_argument("--reference", type=Path, required=True)
    a = p.parse_args()
    text = a.table.read_text(encoding="utf-8")
    rows = list(csv.DictReader(text.splitlines()))
    free = Counter(
        (int(r["stem"]), int(r["filtration"]))
        for r in rows
        if not r["tau_torsion"]
    )
    compared = 0
    with (a.reference / "rank.csv").open(encoding="utf-8") as f:
        theirs = {
            (int(r["stem"]), int(r["Adams_filtration"])): int(r["rank"])
            for r in csv.DictReader(f)
        }
    last = min(a.tmax, max(n for n, _ in theirs))
    for n in range(1, last + 1):
        for s in range(1, a.tmax - n + 1):
            if free[n, s] != theirs.get((n, s), 0):
                raise SystemExit(
                    f"stem {n}, filtration {s}: {free[n, s]} classes, published {theirs.get((n, s), 0)}"
                )
            compared += 1
    cl, mo = complete_classical(a.tmax), complete_motivic(a.tmax)
    e2: Counter[int] = Counter()
    torsion: Counter[int] = Counter()
    for r in rows:
        (torsion if r["tau_torsion"] else e2)[int(r["stem"])] += 1
    e3 = e3_counts(a.reference, cl)
    TABLE.write_bytes(gzip.compress(text.encode(), 9, mtime=0))
    summary = {
        "kind": "number of classes per stem in the large Ext table over the C-motivic Steenrod algebra at the prime 2",
        "tmax": a.tmax,
        "program": f"https://github.com/konradvoelkel/sseq/blob/{a.commit}/ext/examples/cmot.rs",
        "table": TABLE.name,
        "table_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "classes": len(rows),
        "classes_free": sum(e2.values()),
        "complete_to_stem": {"classical": cl, "C": mo},
        "verification": f"at tau = 1 the number of classes agrees with Zenodo 8021736 in all {compared} bidegrees of the stems 1 to {last}; "
        "e3 is computed from the d_2 published there; further checks in tests/test_ext_large.py",
        "columns": ["stem", "classical_e2", "classical_e3", "C_torsion"],
        "rows": [
            [n, e2[n], e3[n], torsion[n] if n <= mo else None]
            for n in range(1, cl + 1)
        ],
    }
    body = json.dumps(summary, indent=1, ensure_ascii=False)
    body = re.sub(
        r"\[\s+(\d+),\s+(\d+),\s+(\d+),\s+(\d+|null)\s+\]",
        r"[\1,\2,\3,\4]",
        body,
    )
    SUMMARY.write_text(body + "\n", encoding="utf-8")
    print(
        f"{len(rows)} classes, {compared} bidegrees compared, complete to stem {cl} (C: {mo})"
    )


if __name__ == "__main__":
    main()
