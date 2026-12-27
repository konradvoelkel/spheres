"""The integral values of the motivic groups and spheres against the real points.

Away from 2 the part of pi_i(X)_{-b}, b >= 1, on which <-1> acts as -1 is W tensor pi_i fib(X(R) -> X(C)^{hC_2})
(`research/motivic-groups-odd-primes.md` §4). So the number of free summands W, I^j, GW, K^MW in every value over the
formally real fields is known from topology. The proofs of the integral values do not use it, up to a few signatures.
"""

from __future__ import annotations

import math
import re
import sys
from collections import Counter
from collections.abc import Iterator
from itertools import product
from typing import Any

import yaml
from conftest import ROOT

sys.path.insert(0, str(ROOT / "scripts"))
from odd_prime_rule import sphere_witt_rank, witt_rank

ATLAS = yaml.load(
    (ROOT / "data" / "atlas.yaml").read_text(encoding="utf-8"),
    Loader=yaml.CSafeLoader,
)
ITEMS = ATLAS["families"] + ATLAS["entries"]
GROUPS = ("motivic_sl", "motivic_sp", "motivic_spin", "motivic_exceptional")
NONREAL = {"contains_alg_closed", "contains_quad_closed", "nonreal"}
HELPERS = {
    "gcd24": lambda x: math.gcd(24, x),
    "factorial": math.factorial,
    "two_part": lambda x: x & -x,
}


def evaluate(text: Any, at: dict[str, int]) -> Any:
    return eval(str(text), {"__builtins__": {}}, {**HELPERS, **at})


Cell = tuple[dict[str, int], dict[str, int], int, int]


def at_cell(text: str, at: dict[str, int]) -> str:
    def number(match: re.Match[str]) -> str:
        return str(evaluate(match[1], at))

    return re.sub(r"@\{([^{}]*)\}", number, text)


def from_latex(s: str) -> str:
    s = (
        s.replace(r"\KMW", "K^MW")
        .replace(r"\KM", "K^M")
        .replace(r"\GWsh", "GW")
    )
    s = s.replace(r"\mathbf{I}", "I").replace(r"\GW", "GW").replace(r"\W", "W")
    return s.replace(r"\oplus", " + ").replace(r"\mathbin{.}", " . ")


def free_rank(value: str) -> int | None:
    """The number of summands and layers with a free part W over the reals; None if a layer has no closed form."""
    if re.search(r"coker|T_|T'|S_|D_|D'|P_|F_|KSp|pi_|kq|KO|KQ|\?|\\", value):
        return None
    rank = 0
    for part in re.split(r"\s[.+]\s", value.replace("(", "").replace(")", "")):
        part = part.replace("{", "").replace("}", "").strip()
        if hermitian := re.fullmatch(r"GW\^(-?\d+)_(-?\d+)", part):
            rank += (int(hermitian[1]) - int(hermitian[2])) % 4 == 0
        elif re.fullmatch(r"(GW|W|I(\^\d+)?|K\^MW_-?\d+)(/\d+h)?", part):
            rank += 1
        elif not re.match(
            r"K\^M_|K\^Q_|Z|mu_|Hsh|W[/\[]|I\^\d+/\d|K\^ind|0$", part
        ):
            raise ValueError(f"unknown layer {part!r} in {value!r}")
    return rank


def cells(item: dict[str, Any], top: int) -> Iterator[Cell]:
    names = item.get("params", [])
    for numbers in product(range(top), repeat=len(names)):
        at = dict(zip(names, numbers, strict=True))
        if names and not evaluate(item["where"], at):
            continue
        target = {k: evaluate(v, at) for k, v in item["target"].items()}
        source = {k: evaluate(v, at) for k, v in item["source"].items()}
        yield at, target, source["a"] - source["b"], source["b"]


def text_of(value: dict[str, Any]) -> str:
    if sheaf := value.get("sheaf"):
        names = {"KMW": "K^MW_0", "KM": "K^M_0", "W": "W", "GW": "GW", "Z": "Z"}
        return names.get(sheaf, "?")
    return value.get("plain") or from_latex(value.get("latex", "?"))


def predicted(atlas: str, target: dict[str, int], i: int) -> int | None:
    if atlas != "motivic_unstable":
        return witt_rank(atlas, target["n"], i)
    p, q = target["p"], target["q"]
    if (p, q) == (3, 2):  # SL_2
        return witt_rank("motivic_sl", 2, i)
    return sphere_witt_rank(p, q, i) if p - q >= 2 and q >= 1 else None


def compare(
    items: list[dict[str, Any]] = ITEMS,
) -> tuple[Counter[str], list[str]]:
    seen: Counter[str] = Counter()
    wrong = []
    for item in items:
        atlas, base = item["atlas"], item.get("base", {})
        if atlas not in (*GROUPS, "motivic_unstable"):
            continue
        if base.get("id") not in ("perfect_field", "char0_field", "R"):
            continue
        if (
            NONREAL & set(base.get("requires", []))
            or item["status"] != "proved"
        ):
            continue
        text = text_of(item.get("value") or {})
        top = 26 if len(item.get("params", [])) < 3 else 13
        for at, target, i, b in cells(item, top):
            want = predicted(atlas, target, i)
            if b < 1 or i < 1 or want is None:
                continue
            here = at_cell(text, at)
            found = free_rank(here)
            if found is None:
                continue
            seen[item["id"]] += 1
            if found != want:
                wrong.append(
                    f"{item['id']} {at} {target} i={i} b={b}: {here} has rank {found}, real points {want}"
                )
    return seen, wrong


def test_free_witt_summands_match_the_real_points() -> None:
    seen, wrong = compare()
    assert not wrong, "\n".join(wrong[:20])
    assert len(seen) >= 125
    for item in (
        "mexc_e8_pi7_contracted",
        "mexc_e7_pi5_high",
        "mexc_e7_pi6_high",
        "mexc_e6_pi4",
        "mexc_f4_pi3_witt",
    ):
        assert seen[item]


def test_the_first_stem_of_s_p_2_is_not_stable() -> None:
    """K^M_{4-b}/24 . GW^{2-b}_{3-b} has no W, but the first stem of S^{p,2} has one for every p >= 5."""
    assert all(sphere_witt_rank(p, 2, p - 1) == 1 for p in range(5, 40))
    assert all(
        sphere_witt_rank(p, q, p - q + 1) == 0
        for q in range(3, 12)
        for p in range(q + 3, 40)
    )


def test_a_wrong_value_is_found() -> None:
    by_id = {item["id"]: item for item in ITEMS}
    changes = {
        "mexc_e7_pi6_high": "W",
        "mexc_e8_pi7_contracted": "K^M_@{8-b}",
        "mexc_e6_pi4": "K^MW_@{5-b}",
        "msp_third_unstable_even_high": "W/8",
        "msp_4_first_unstable_high_witt": "W",
    }
    for name, plain in changes.items():
        assert compare([{**by_id[name], "value": {"plain": plain}}])[1], name


def odd_part(x: int) -> int:
    return x // (x & -x)


def test_odd_torsion_of_the_witt_part_of_sp() -> None:
    """W/N in high weights: away from 2, N is the order of pi_{2m}(U(m)) = Z/m! in degree 2m, m even, and of
    pi_{2m+2}(U(m)) = Z/((m+1)!/2) in degree 2m+2, m odd (Borel-Hirzebruch, Toda)."""
    orders = {
        "msp_4_first_unstable_high_witt": math.factorial(2),
        "msp_6_third_unstable_high": math.factorial(4) // 2,
    }
    for item in ITEMS:
        if item["id"] in orders:
            found = int(item["value"]["plain"].removeprefix("W/"))
            assert odd_part(found) == odd_part(orders.pop(item["id"]))
    assert not orders
