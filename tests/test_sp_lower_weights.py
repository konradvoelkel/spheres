"""π_{2m+1} and π_{2m+2} of Sp_{2m} in all lower weights: the closed formulas of
`research/motivic-groups-sp-all-weights.md`, §1, written out, against every entry of the atlas in these weights,
among them those for m = 2, 3, which were derived weight by weight."""

from math import factorial, gcd
from pathlib import Path
from typing import Any

import pytest
import yaml

from atlas.terms import canon, instantiate, parse
from conftest import real_atlas

DATA: dict[str, Any] = yaml.load(
    Path("data/atlas.yaml").read_text(encoding="utf-8"),
    Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader),
)
VOC = real_atlas().voc


def k(i: int, n: int = 2) -> str:
    """K^M_i/n, which is Z/n for i = 0 and nothing for n = 1."""
    if n == 1 or i < 0:
        return ""
    return f"Z/{n}" if i == 0 else f"K^M_{i}/{n}"


def chain(*layers: str) -> str:
    """From the bottom; a top layer that is a constant sheaf splits off."""
    real = [x for x in layers if x]
    if len(real) > 1 and real[-1].startswith("Z/"):
        return f"{' . '.join(real[:-1])} + {real[-1]}"
    return " . ".join(real)


def divisible(m: int, b: int, sheaf: int) -> list[str]:
    """D_2 (sheaf = 2) or D_3 (sheaf = 3): the successive extension, and what splits off beside it."""
    j = 2 * m + 2 - b
    pieces, beside, over = [], [], []
    for q in range(j - 2, 1, -2):
        s = 2 * q - j if sheaf == 2 else 2 * q - j - 1
        a = s - 1
        h = f"Hsh^{{{s},{q}}}"
        if (q + b) % 4 or a <= 0:
            pieces.append(h)
        elif a == 1:
            pieces.append(h)
            beside.append("Z/2")
        else:
            assert q == j - 2 or q < j - 2
            pieces.append(h)
            over.append((len(pieces) - 1, a))
    if not pieces:
        return beside
    if not over:
        return [chain(*pieces), *beside]
    assert [i for i, _ in over] == [
        0
    ]  # one block, on the bottom piece, for m <= 5
    a = over[0][1]
    top = [chain(k(a - 1), k(a - 2)) if a >= 3 else k(a - 1)]
    if a == 2:
        beside.append("Z/2")
    rest = chain(*pieces[1:])
    above = " + ".join(x for x in [*top, rest] if x)
    return [f"{pieces[0]} . ({above})", *beside]


def second(m: int, b: int) -> str:
    j, g = 2 * m + 2 - b, gcd(24, m + 2)
    r = factorial(2 * m + 1) * (1 if m % 2 == 0 else 2)
    if m % 2:
        parts = [
            k(j + 2, g),
            chain(k(j + 1), k(j), k(j - 1, r), k(j - 2), k(j - 3)),
        ]
    elif m % 8 != 6:
        parts = [k(j + 2, g), chain(k(j + 1), k(j), k(j - 1, r)), f"I^{j + 1}"]
    else:
        parts = [chain(k(j + 2, g), k(j + 1), k(j), k(j - 1, r)), f"I^{j + 1}"]
    return " + ".join(x for x in parts + divisible(m, b, 2) if x)


def third(m: int, b: int) -> str:
    j, g = 2 * m + 2 - b, gcd(24, m + 2)
    r = factorial(2 * m + 1) * (1 if m % 2 == 0 else 2)
    t = factorial(2 * m + 3) * g // (24 if m % 2 else 12)
    if m % 2:
        parts = [
            f"I^{j + 3}",
            k(j + 2, t),
            k(j + 1, g),
            chain(k(j), k(j - 1), k(j - 2, r), k(j - 3), k(j - 4)),
        ]
    elif m % 8 != 6:
        parts = [
            k(j + 4),
            f"I^{j + 3}",
            chain(k(j + 2, t), k(j + 1), k(j)),
            k(j + 1, g),
            chain(k(j), k(j - 1), k(j - 2, r)),
        ]
    else:
        parts = [
            k(j + 4),
            chain(f"I^{j + 3}", k(j + 2, t), k(j + 1), k(j)),
            chain(k(j + 1, g), k(j), k(j - 1), k(j - 2, r)),
        ]
    return " + ".join(x for x in parts + divisible(m, b, 3) if x)


def cells() -> list[tuple[str, int, int, str]]:
    out = []
    for e in DATA["families"] + DATA["entries"]:
        if (
            e.get("atlas") != "motivic_sp"
            or not isinstance(e.get("source"), dict)
            or "i" in e.get("params", [])
        ):
            continue
        for m in (2, 3, 4, 5):
            env = {"m": m, "n": 2 * m}
            for b in range(2 * m):
                env["b"] = b
                if "where" in e and not eval(str(e["where"]), {}, env):
                    continue
                if eval(str(e["target"]["n"]), {}, env) != 2 * m:
                    continue
                if eval(str(e["source"]["b"]), {}, env) != b:
                    continue
                sheaf = eval(str(e["source"]["a"]), {}, env) - b - 2 * m + 1
                if sheaf in (2, 3) and b <= 2 * m - 1:
                    out.append((e["id"], m, b, str(sheaf)))
    return out


@pytest.mark.parametrize(("item", "m", "b", "sheaf"), cells())
def test_the_formulas_give_the_entries(
    item: str, m: int, b: int, sheaf: str
) -> None:
    e = next(x for x in DATA["families"] + DATA["entries"] if x["id"] == item)
    have = canon(
        instantiate(
            parse(e["value"]["plain"], VOC), {"m": m, "n": 2 * m, "b": b}
        )
    )
    want = canon(parse((second if sheaf == "2" else third)(m, b), VOC))
    assert have == want, (
        (second if sheaf == "2" else third)(m, b),
        e["value"]["plain"],
    )
