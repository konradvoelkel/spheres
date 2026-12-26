"""The C2-equivariant stems of the atlas against Iriye 1982, Table 2 (p. 743): the groups lambda^S_{p,q}, by p + q and the residue of q modulo 8.

For p < q or q < -1 the group pi^S_{p,q} is lambda^S_{p,q} plus the stable stem q (Araki-Iriye 1982, Proposition 4.8). In the notation of the atlas
s = p + q and w = p. The cells of the atlas come from the tables of the groups pi, so this is a second, independently printed table.
"""

import re
from pathlib import Path

from atlas import terms as T
from atlas.loader import load_plain

ATLAS = Path(__file__).resolve().parent.parent / "data" / "atlas.yaml"

# p + q: the residues q = 0, ..., 5 modulo 8 (to stem 6 all eight), "oo" is the group Z
RESIDUES = {
    0: "oo 2 oo 2 oo 2 oo 2",
    1: "0 2^2 2 4 0 2^2 2 4",
    2: "0 2 2^2 8 0 2 2^2 8",
    3: "2 12 2 24+8 2 12 2^2 16+12",
    4: "2 0 0 8 2 0 2 16",
    5: "2 0 0 8 2 0 2 16",
    6: "2^2 2 0 8 4 0 2^2 16+2",
    7: "2^3 240+2 2 240+4 2^2 240",
    8: "2^5 2^4 4 8 2^4 2^3",
    9: "2^3 2^7 8+2 8 2^2 2^5",
    10: "2+3 2^4 8+2^2+3 8 3 2^2",
    11: "2 504+2^2 8+2 8^2+63 0 504",
    12: "2 2^2 8 8 0 0",
    13: "2 2^2+3 8 8+3 0 3",
}
# p + q: (residue, modulus, group), printed "6(16) 2" in the columns 6 and 7
FINER = {
    7: [
        (6, 16, "2"),
        (14, 16, "2^2"),
        (7, 16, "240+16+2"),
        (15, 16, "32+120+2"),
    ],
    8: [
        (6, 16, "4"),
        (14, 32, "4+2"),
        (30, 32, "4^2"),
        (7, 16, "16+2"),
        (15, 16, "32+2"),
    ],
    9: [
        (6, 16, "4+2"),
        (14, 32, "4+2^2"),
        (7, 16, "16+2"),
        (15, 32, "32+2"),
        (31, 32, "64+2"),
    ],
    10: [(6, 16, "2^3+3"), (14, 32, "2^4+3"), (7, 16, "16"), (15, 32, "32")],
    11: [
        (6, 16, "2^2"),
        (14, 32, "2^3"),
        (7, 16, "32+252"),
        (15, 32, "64+252"),
    ],
    12: [(6, 16, "2"), (14, 32, "2^2"), (7, 16, "16"), (15, 32, "32")],
    13: [(6, 16, "2"), (14, 32, "2^2"), (7, 16, "16+3"), (15, 32, "32+3")],
}
# the stable stems q <= 7, for the cells that write the summand pi^s_q out
STEMS = {0: "oo", 1: "2", 2: "2", 3: "24", 4: "0", 5: "0", 6: "2", 7: "240"}
Group = tuple[int, tuple[int, ...]]


def _group(text: str) -> Group:
    rank, torsion = 0, []
    for part in text.split("+"):
        if part == "oo":
            rank += 1
        elif part != "0":
            order, _, times = part.partition("^")
            torsion += list(T.prime_powers(int(order))) * int(times or 1)
    return rank, tuple(sorted(torsion))


def _lambda(stem: int, q: int) -> Group | None:
    row = RESIDUES[stem].split()
    if q % 8 < len(row):
        return _group(row[q % 8])
    return next(
        (_group(g) for r, m, g in FINER[stem] if (q - r) % m == 0), None
    )


def _printed(plain: str, q: int) -> tuple[Group, bool]:
    """The group of a cell without the summand pi^s_q, and whether that summand was written."""
    rank, torsion, stem = 0, [], False
    for part in plain.split(" + "):
        if part == f"pi^s_{q}":
            stem = True
        elif part in ("Z", "Z_2"):
            rank += 1
        elif part != "0":
            m = re.fullmatch(r"\(?Z/(\d+)\)?(?:\^(\d+))?", part)
            assert m, plain
            torsion += list(T.prime_powers(int(m[1]))) * int(m[2] or 1)
    return (rank, tuple(sorted(torsion))), stem


def test_the_split_range_agrees_with_the_second_table() -> None:
    compared = 0
    for table in load_plain(ATLAS)["tables"]:
        if table["atlas"] != "c2_stable":
            continue
        for cell in table["cells"]:
            s, w = cell["source"]["s"], cell["source"]["w"]
            q = s - w
            expected = (
                _lambda(s, q) if 0 <= s <= 13 and (w < q or q < -1) else None
            )
            if expected is None:
                continue
            got, stem = _printed(cell["value"]["plain"], q)
            if q >= 0 and not stem:
                extra = _group(STEMS[q])
                expected = (
                    expected[0] + extra[0],
                    tuple(sorted(expected[1] + extra[1])),
                )
            if table["id"] == "gi_c2_stable_stems":  # 2-completed
                even = tuple(x for x in expected[1] if x % 2 == 0)
                expected = expected[0], even
            assert got == expected, (table["id"], s, w, cell["value"]["plain"])
            compared += 1
    assert compared >= 80
