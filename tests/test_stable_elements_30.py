"""The generators of the stable stems 30 to 92 (`stable_elements_30_to_60`, `stable_elements_62_to_92`) against the published E_infinity page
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
TABLES = {"stable_elements_30_to_60", "stable_elements_62_to_92"}
# stem 61 is zero, and the groups of 85 and 86 are not known
STEMS = [k for k in range(30, 93) if k not in (61, 85, 86)]
# classes of the page that do not survive after the computations of Lin, Wang and Xu
GONE = {
    70: {"h2 C''"},
    71: {"h1 p1"},
    84: {"M D h1 d0"},
    90: {"M D h1 g"},
    91: {"h4^2 D3", "M d0 l"},
    92: {"h1 x91,8"},
}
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
        if t["id"] in TABLES:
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
    for k, gone in GONE.items():
        for x in gone:
            del out[k][x]
        for r in out[k].values():
            if r["h0"] in gone:
                r["h0"] = ""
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
    assert not page[61]
    assert sorted(elements) == STEMS
    for k in STEMS:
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
    assert seen >= 60


def test_groups(
    data: dict[str, Any], elements: dict[int, list[dict[str, Any]]]
) -> None:
    """The whole group, odd parts included; the later entry counts where the table of the atlas leaves a stem to an entry."""
    want = {}
    for t in [*data["tables"], *data["entries"]]:
        if (
            t["atlas"] != "classical_stable"
            or (t.get("base") or {}).get("id") != "integral"
            or t.get("localization")
        ):
            continue
        for c in t.get("cells") or [t]:
            k = (c.get("source") or {}).get("k")
            v = (c.get("value") or {}).get("plain") or ""
            if isinstance(k, int) and k in STEMS and "Z/" in v:
                want[k] = [
                    int(n)
                    for n, e in re.findall(r"Z/(\d+)\)?(?:\^(\d+))?", v)
                    for _ in range(int(e or 1))
                ]
    assert sorted(want) == STEMS
    for k, orders in want.items():
        mine = [e["order"] for e in elements[k]]
        assert sorted(o for o in mine if o % 2 == 0) == sorted(
            at_two(n) for n in orders if n % 2 == 0
        ), k
        assert prod(mine) == prod(orders), k
