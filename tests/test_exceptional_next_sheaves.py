"""π_6(E_6) and π_5(F_4) over an algebraically closed field: the finite constants against the torsion of the classical
groups (`research/motivic-groups-e6-f4-next.md`)."""

import re
from pathlib import Path
from typing import Any

import pytest
import yaml

DATA: dict[str, Any] = yaml.load(
    Path("data/atlas.yaml").read_text(encoding="utf-8"),
    Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader),
)
CLASSICAL = {
    (cell["target"]["n"], cell["source"]["i"]): cell["value"]["plain"]
    for table in DATA["tables"]
    if table["id"]
    in (
        "mimura_1967_exceptional",
        "e6_integral_from_primary_parts",
        "bott_samelson_e678_low",
    )
    for cell in table["cells"]
}


def torsion(plain: str) -> list[int]:
    return sorted(int(x) for x in re.findall(r"(?<!_\d)Z/(\d+)", plain))


def value(prefix: str, b: int) -> str:
    found = [
        e["value"]["plain"]
        for e in DATA["families"]
        if e["id"].startswith(prefix) and eval(e["where"], {}, {"b": b})
    ]
    assert len(found) == 1, (prefix, b)
    plain = re.sub(
        r"@\{([^}]*)\}", lambda m: str(eval(m[1], {}, {"b": b})), found[0]
    )
    return re.sub(r"K\^M_0/", "Z/", plain)


@pytest.mark.parametrize(
    ("prefix", "n", "i", "b"),
    [("mexc_e6_pi6_", 6, 6, b) for b in range(1, 11)]
    + [("mexc_f4_pi5_", 4, 5, b) for b in range(1, 10)],
)
def test_the_constants_over_c(prefix: str, n: int, i: int, b: int) -> None:
    assert torsion(value(prefix, b)) == torsion(CLASSICAL[n, i + b])
