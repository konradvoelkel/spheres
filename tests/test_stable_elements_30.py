"""The generators of the stable stems 30 to 60 (`stable_elements_30_to_60`) against the published E_infinity page
(`data/ext/iwx-classical-einfty-2.json`) and the atlas's groups (SPEC §13.52)."""

from __future__ import annotations

import json
import re
from collections import defaultdict
from math import prod
from pathlib import Path
from typing import Any

import pytest
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
Page = dict[int, dict[str, dict[str, Any]]]
# rows of the file whose h_0-column holds a class of the next stem: the product by h_1
SLIPS = {(40, "P h1 h5"), (41, "P h1^2 h5")}
# stem 45: 4 theta_4.5 is detected by h0 h5 d0 (Isaksen-Wang-Xu, p. 15), so columns of 4 and 8 give Z/16 and Z/2
JOINED = {45: ([4, 8], [2, 16])}


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def elements(data: dict[str, Any]) -> dict[int, list[dict[str, Any]]]:
    out = defaultdict(list)
    for t in data["element_tables"]:
        if t["id"] == "stable_elements_30_to_60":
            for e in t["elements"]:
                assert e["basis"]
                out[e["source"]["k"]].append(e)
    return out


@pytest.fixture(scope="module")
def page() -> Page:
    path = ROOT / "data" / "ext" / "iwx-classical-einfty-2.json"
    d = json.loads(path.read_text(encoding="utf-8"))
    out: Page = defaultdict(dict)
    for row in d["rows"]:
        r = dict(zip(d["columns"], row, strict=True))
        out[r["stem"]][r["name"]] = r
    return out


def columns(page: Page, k: int) -> dict[str, int]:
    """The classes that are not multiples by 2, with the orders of their columns under h_0, hidden extensions included."""
    up = {}
    for x, r in page[k].items():
        if r["h0"]:
            assert (r["h0"] in page[k]) != ((k, x) in SLIPS), (k, x)
            if r["h0"] in page[k]:
                up[x] = r["h0"]
    assert len(set(up.values())) == len(up), k
    out = {}
    for x in page[k]:
        if x not in up.values():
            y, n = x, 1
            while y in up:
                y, n = up[y], n + 1
            out[x] = 2**n
    return out


def at_two(n: int) -> int:
    return n & -n


def test_orders_are_the_columns(
    page: Page, elements: dict[int, list[dict[str, Any]]]
) -> None:
    for k in range(30, 61):
        cols = columns(page, k)
        mine = [e for e in elements[k] if e["order"] % 2 == 0]
        want = sorted(cols.values())
        if k in JOINED:
            old, new = JOINED[k]
            for o in old:
                want.remove(o)
            want = sorted(want + new)
        assert sorted(e["order"] for e in mine) == want, k
        for e in mine:
            r = page[k][e["detected_by"]["class"]]
            assert r["f"] == e["filtration"], e["name"]
            if k not in JOINED:
                assert cols[r["name"]] == e["order"], e["name"]


def test_products_in_the_names(
    page: Page, elements: dict[int, list[dict[str, Any]]]
) -> None:
    """The name eta x, or nu x, stands where the page has the product of the class of x, or a hidden extension by eta."""
    where = {e["name"]: (k, e) for k, es in elements.items() for e in es}
    seen = 0
    for x, (k, e) in where.items():
        for g, d, h in (("\\eta", 1, "h1"), ("\\nu", 3, "h2")):
            if x.startswith(g) and (y := x[len(g) :]) in where:
                k0, e0 = where[y]
                assert k0 + d == k, x
                row = page[k0][e0["detected_by"]["class"]]
                if x == "\\eta\\{h_5d_0\\}":
                    continue
                assert row[h] == e["detected_by"]["class"], x
                seen += 1
    assert seen >= 25


def test_groups(
    data: dict[str, Any], elements: dict[int, list[dict[str, Any]]]
) -> None:
    """The whole group, odd parts included; the later entry counts where the table of the atlas leaves a stem to an entry."""
    want = {}
    for t in [*data["tables"], *data["entries"]]:
        if (
            t["atlas"] != "classical_stable"
            or (t.get("base") or {}).get("id") != "integral"
        ):
            continue
        for c in t.get("cells") or [t]:
            k = (c.get("source") or {}).get("k")
            v = (c.get("value") or {}).get("plain") or ""
            if isinstance(k, int) and 30 <= k <= 60 and "Z/" in v:
                want[k] = [
                    int(n)
                    for n, e in re.findall(r"Z/(\d+)\)?(?:\^(\d+))?", v)
                    for _ in range(int(e or 1))
                ]
    assert sorted(want) == list(range(30, 61))
    for k, orders in want.items():
        mine = [e["order"] for e in elements[k]]
        assert sorted(o for o in mine if o % 2 == 0) == sorted(
            at_two(n) for n in orders if n % 2 == 0
        ), k
        assert prod(mine) == prod(orders), k
