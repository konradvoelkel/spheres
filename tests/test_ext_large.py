"""The large Ext table over C (`scripts/tables/ext_large.py`, SPEC §13.38) against the atlas's own table and against itself."""

from __future__ import annotations

import csv
import gzip
import hashlib
import json
from collections import Counter
from functools import cache
from pathlib import Path
from typing import Any

EXT = Path(__file__).resolve().parent.parent / "data" / "ext"


@cache
def summary() -> dict[str, Any]:
    out: dict[str, Any] = json.loads(
        (EXT / "large-2.json").read_text(encoding="utf-8")
    )
    return out


@cache
def table() -> list[tuple[int, int, int, int | None]]:
    """(stem, filtration, weight, power of tau that kills the class or None)"""
    text = gzip.decompress((EXT / summary()["table"]).read_bytes())
    assert hashlib.sha256(text).hexdigest() == summary()["table_sha256"]
    return [
        (
            int(r["stem"]),
            int(r["filtration"]),
            int(r["weight"]),
            int(r["tau_torsion"]) if r["tau_torsion"] else None,
        )
        for r in csv.DictReader(text.decode().splitlines())
    ]


def test_it_continues_the_table_of_the_atlas() -> None:
    small = json.loads((EXT / "motivic-c-2.json").read_text(encoding="utf-8"))
    ours = Counter((s, f, w, k) for s, f, w, k, *_ in small["rows"])
    large = Counter(x for x in table() if x[0] + x[1] <= small["tmax"])
    assert ours == large


def test_the_doubled_copy_of_the_classical_page() -> None:
    """The classes with s + f = 2 w are the classical ones with internal degrees doubled (Isaksen-Wang-Xu, Theorem 2.13):
    the classical class in stem n and filtration f lies in stem 2 n + f. This tests the tau-torsion over the whole range."""
    doubled: Counter[tuple[int, int]] = Counter()
    classical: Counter[tuple[int, int]] = Counter()
    for s, f, w, k in table():
        if s + f == 2 * w:
            doubled[s, f] += 1
        if k is None and 2 * (s + f) <= summary()["tmax"]:
            classical[2 * s + f, f] += 1
    assert doubled == classical
    assert sum(doubled.values()) > 500


def test_the_counts_per_stem() -> None:
    free = Counter(s for s, _, _, k in table() if k is None)
    torsion = Counter(s for s, _, _, k in table() if k is not None)
    done = summary()["complete_to_stem"]
    assert [r[0] for r in summary()["rows"]] == list(
        range(1, done["classical"] + 1)
    )
    for n, e2, e3, t in summary()["rows"]:
        assert e2 == free[n] and 0 <= e3 <= e2
        assert t == (torsion[n] if n <= done["C"] else None)


def test_d2_in_low_stems() -> None:
    """d_2(h_4) = h_0 h_3^2 is the first differential; the E_3 page has 10 classes in stem 30 (Isaksen-Wang-Xu's table)."""
    e3 = {n: (a, b) for n, a, b, _ in summary()["rows"]}
    assert all(e3[n][0] == e3[n][1] for n in range(1, 14))
    assert (e3[14], e3[15], e3[30]) == ((5, 4), (9, 8), (13, 10))
