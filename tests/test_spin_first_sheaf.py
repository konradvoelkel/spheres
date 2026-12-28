"""The first two unstable sheaves of Spin_n over an algebraically closed field, against π_i(SO(n)): the groups, not only
their orders, so that a wrong splitting is seen (`research/motivic-groups-spin.md`, §7, and
`research/motivic-groups-spin-second.md`, §9)."""

import re
from typing import Any

import pytest
from test_spin_second_sheaf import DATA, SO, at, torsion

ITEMS: list[dict[str, Any]] = [
    e
    for e in DATA["families"]
    if e["id"].startswith(("mspin_unstable_", "mspin_second_unstable_"))
]


def finite_part(plain: str) -> list[int]:
    """The constants of finite order over Q̄. Only chains of Milnor sheaves may have dots."""
    plain = re.sub(r"(K\^M_\d+/\d+) \. (?=K\^M_\d+)", r"\1 + ", plain)
    out: list[int] = []
    for t in plain.split(" + "):
        if t == "W":
            out.append(2)
        elif m := re.fullmatch(r"K\^M_0/(\d+)|Z/(\d+)", t):
            out += torsion(f"Z/{m[1] or m[2]}")
        elif m := re.fullmatch(r"GW\^(-?\d+)_(\d+)", t):
            out += [2] * ((int(m[2]) - 2 * int(m[1])) % 8 in (1, 2))
        else:
            assert re.fullmatch(
                r"(K\^M|K\^MW|I)[\^_][1-9]\d*(/\d+)?|Hsh\^\{\d+,\d+\}|GW|Z|0", t
            ), t
    return sorted(out)


def cells() -> list[tuple[int, int, str, str]]:
    out = []
    for e in ITEMS:
        for m in range(5, 14):
            for b in range(m - 1, m + 9):
                env = {"m": m, "b": b}
                if not eval(e["where"], {}, env):
                    continue
                if "b" not in e["params"] and b != eval(
                    str(e["source"]["b"]), {}, env
                ):
                    continue
                n = eval(str(e["target"]["n"]), {}, env)
                i = eval(str(e["source"]["a"]), {}, env)
                if (n, i) in SO and i >= 2 * b - 3:
                    out.append((n, i, e["id"], at(e["value"]["plain"], m, b)))
    return out


@pytest.mark.parametrize(("n", "i", "item", "plain"), cells())
def test_the_groups_over_c(n: int, i: int, item: str, plain: str) -> None:
    assert finite_part(plain) == SO[n, i], item


def test_the_cells_that_a_wrong_splitting_would_change() -> None:
    seen = {(n, i) for n, i, _, _ in cells()}
    assert {(16, 16), (10, 9), (18, 17)} <= seen
    assert SO[16, 16] == [2, 2, 2]  # not Z/2 + Z/4
    assert SO[10, 9] == SO[18, 17] == [2]  # Z + Z/2, not Z
    assert SO[9, 8] == SO[17, 16] == [2, 2]  # not Z/4
