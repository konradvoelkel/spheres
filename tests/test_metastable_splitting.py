"""`metastable_groups_by_splitting`: the stable stem plus pi^s_(s+1)(P_n) at 2, as on a smaller sphere (research/unstable-groups-plan.md §19)."""

from collections import Counter
from functools import cache

import stunted_projective as P
import test_metastable_groups as metastable

TABLE = metastable.TABLES["metastable_groups_by_splitting"]
NEAR = P.FILE.with_name("stunted-projective-2-n43.txt.gz")
# what the last page of Baer's spectral sequence leaves for pi_78(S^32): one of the three groups (research/unstable-groups-plan.md §15)
BY_BAER = {(32, 15): (5, 5, 1, 1, 1)}


@cache
def computation(first: int, last: int, far: int = 0) -> P.Computation:
    ext = P.Ext(NEAR) if first == 43 else P.Ext()
    return P.Computation(range(first, last + 1), ext, far)


@cache
def kernel(n: int, k: int) -> list[P.Group]:
    """The groups that are possible for pi^s_(n+k)(P_n). The neighbours on both sides help, so the spectra are taken in three lots."""
    if n in (43, 42):
        first, last, far = (43, 47, 0) if n == 43 else (36, 42, 0)
    else:
        first, last, far = (17, 37, 0) if n <= 35 else (24, 41, 32)
    found = computation(first, last, far).possible(n - far, k)[k]
    by_hand = P.BY_HAND.get((n, k), lambda g: True)
    return [g for g in found if sum(g) and by_hand(g)]  # type: ignore[no-untyped-call]


def two(group: Counter[int]) -> P.Group:
    return tuple(
        sorted(
            (q.bit_length() - 1 for q in group.elements() if q and q % 2 == 0),
            reverse=True,
        )
    )


def known() -> dict[tuple[int, int], P.Group]:
    out = {}
    for t in metastable.DATA["tables"]:
        if t["atlas"] != "classical_unstable" or t["base"]["id"] not in (
            "integral",
            "two_primary",
        ):
            continue
        if (t.get("localization") or {}).get("at", 2) != 2:
            continue
        for c in t.get("cells", []):
            plain = (c.get("value") or {}).get("plain", "?")
            if "?" not in plain and "n" in c.get("target", {}):
                n = c["target"]["n"]
                try:
                    g = two(metastable.orders(plain))
                except AssertionError:
                    continue
                out[n, c["source"]["i"] - n] = g
    return out


def test_the_groups() -> None:
    stable = {
        s: two(gs[0]) for s, gs in metastable.stable_groups().items() if s < 91
    }
    have = known()
    for cell in TABLE["cells"]:
        n = cell["target"]["n"]
        s = cell["source"]["i"] - n
        m = int(cell["note"].split("{")[1].split("}")[0])
        assert m < n and s <= 3 * m - 4
        # on the smaller sphere the group is the sum, so everything stable lifts and the sequence splits
        ks, g = kernel(m, s + 1 - m), have[m, s]
        assert len({sum(k) for k in ks}) == 1
        (k,) = (
            k
            for k in ks
            if len(k) <= len(g)
            and all(a <= b for a, b in zip(k, g, strict=False))
        )
        assert g == tuple(sorted(stable[s] + k, reverse=True)), (m, s)
        ks = kernel(n, s + 1 - n)
        if (n, s + 1 - n) in BY_BAER:
            assert len(ks) == 3
            ks = [k for k in ks if k == BY_BAER[n, s + 1 - n]]
        (k,) = ks
        assert two(metastable.orders(cell["value"]["plain"])) == tuple(
            sorted(stable[s] + k, reverse=True)
        ), (n, s)
    assert len(TABLE["cells"]) == 18
