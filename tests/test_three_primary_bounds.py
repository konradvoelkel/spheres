"""The 3-primary stems 107 to 126 (`three_primary_stems_*`) from the table of the Adams–Novikov spectral sequence at 3."""

from __future__ import annotations

import json
from collections import Counter
from math import prod
from pathlib import Path
from typing import Any

from conftest import real_plain

EXT = Path(__file__).resolve().parents[1] / "data" / "ext"
# a permanent cycle of the cokernel of J in the stem, from a source (Belmont-Shimomura; Behrens-Hill-Hopkins-Mahowald)
KNOWN = {112, 114, 118, 122, 126}


def left() -> Counter[int]:
    """What the published differentials leave of the lines s >= 2: the length by stem."""
    doc = json.loads((EXT / "adams-novikov-3.json").read_text(encoding="utf-8"))
    return Counter({stem: rest for stem, _, rest in doc["stems"]})


def image_of_j(k: int) -> int:
    """The exponent of the 3-part of the image of J: Z/3^(1+v(t)) in stem 4t - 1."""
    if k % 4 != 3:
        return 0
    t, e = (k + 1) // 4, 1
    while t % 3 == 0:
        t, e = t // 3, e + 1
    return e


def entries() -> dict[int, dict[str, Any]]:
    """The stems with an entry of their own: a class from a source, and our bound."""
    return {
        e["source"]["k"]: e["value"]
        for e in real_plain()["entries"]
        if e["atlas"] == "classical_stable"
        and e.get("localization") == {"kind": "completion", "at": 3}
        and 111 <= e["source"]["k"] <= 126
    }


def cells(table: str) -> dict[int, dict[str, Any]]:
    t = next(t for t in real_plain()["tables"] if t["id"] == table)
    assert t["localization"] == {"kind": "completion", "at": 3}
    return {c["source"]["k"]: c["value"] for c in t["cells"]}


def order(plain: str) -> int:
    return prod(int(x.split("/")[1]) for x in plain.split(" + ") if x != "0")


def test_settled_stems() -> None:
    rest = left()
    got = cells("three_primary_stems_107_124_settled")
    assert set(got) == {107, 108, 124}
    got[114] = entries()[114]
    for k, value in got.items():
        assert order(value["plain"]) == 3 ** (rest[k] + image_of_j(k)), k
        assert rest[k] <= 1


def test_bounds() -> None:
    rest = left()
    got = cells("three_primary_stems_111_126_bounds")
    own = entries()
    assert set(own) == KNOWN
    got |= {k: v for k, v in own.items() if k != 114}
    # 109 and 110 have their groups in entries of their own
    assert set(got) == set(range(111, 127)) - {114, 124}
    for k, value in got.items():
        j = image_of_j(k)
        assert value["bounds"]["order"] == {
            "p": 3,
            "log_min": j + (k in KNOWN),
            "log_max": j + rest[k],
        }, k


def test_the_integral_groups_keep_the_bounds() -> None:
    rest = left()
    for e in real_plain()["entries"]:
        k = e.get("source", {}).get("k", 0)
        plain = e.get("value", {}).get("plain", "?")
        if (
            e["atlas"] != "classical_stable"
            or not 91 <= k <= 127
            or e["base"]["id"] != "integral"
            or "?" in plain
            or "localization" in e
        ):
            continue
        threes = 1
        for term in plain.split(" + "):
            base, _, power = term.replace("(", "").partition(")^")
            n = int(base.strip(")").split("/")[1]) if "/" in base else 1
            while n % 3 == 0:
                n, threes = n // 3, threes * 3 ** int(power or 1)
        assert threes == 3 ** (rest[k] + image_of_j(k)), (e["id"], plain)
