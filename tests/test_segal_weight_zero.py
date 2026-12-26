"""pi^{C_2}_{n,0} = pi_n + pi_n + pi_n(RP^oo) (Segal): what the table of Araki and Iriye leaves is the first column of
Mahowald's Table 4.1 (Memoirs AMS 72, 1967), and what the essay segals-conjecture prints."""

from __future__ import annotations

import re
from collections import Counter
from pathlib import Path

from conftest import real_table
from test_mahowald_so_table import entry, parsed

ESSAY = Path(__file__).parents[1] / "web/content/essays/segals-conjecture.md"


def plain(tex: str) -> str:
    out = (
        tex.replace("$", "")
        .replace("\\mathbb{Z}", "Z")
        .replace("\\oplus", " + ")
    )
    return re.sub(r"\^\{?(\d+)\}?", r"^\1", out)


def value(atlas: str, base: str, **source: int) -> str:
    for (a, key, _), slot in real_table().items():
        place = dict(key[key.index("|") + 1 :])
        if a == atlas and place == source and base in slot["pick"]:
            return str(slot["cands"][slot["pick"][base]].plain)
    raise LookupError((atlas, base, source))


def test_weight_zero() -> None:
    printed = {
        int(m[1]): [parsed(plain(x)) for x in m.groups()[1:]]
        for m in re.finditer(
            r"^\| (\d+) \| (\S+) \| (\S+) \| (\S+) \|$", ESSAY.read_text(), re.M
        )
    }
    assert list(printed) == list(range(1, 12))
    for n, (rest, stem, left) in printed.items():
        whole = value("c2_stable", "C2", s=n, w=0)
        assert whole.endswith(f"pi^s_{n}")
        part = whole.removesuffix(f"pi^s_{n}").removesuffix(" + ") or "0"
        assert parsed(part) == rest
        assert parsed(value("classical_stable", "integral", k=n)) == stem
        assert rest == stem + left
        assert Counter(entry(1, n - 1)) == left
