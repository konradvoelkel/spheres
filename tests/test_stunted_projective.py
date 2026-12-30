"""The groups of `scripts/tables/stunted_projective.py`, on which `so_metastable_stunted_projective`, `mahowald_1967_so_metastable` and the
$C_2$-equivariant stems `c2_stable_pi_15_12`, `_16_12` and `_17_12` rest, against everything they can be compared with. The argument: `proofs/stunted-projective-groups.md`; the steps named here are its steps."""

from __future__ import annotations

import stunted_projective as P
import test_mahowald_so_table as mahowald
from cofibre_transport import Space
from conftest import real_plain
from spectra_engine import INF
from test_stunted_projective_ext import ext

# rows 15 to 17 of Mahowald's Table 4.1 (p. 7), columns n = 1, ..., 6 mod 16, and what is entered from them
ROWS = {
    15: "2^4 4.2^2.32 8.2^2 2^3.4.64 2^4 32.2",
    16: "2^6 4.8 8.2^2 2^4.4 2^4 4",
    17: "8^2.2 4.8.2 2^2.8 2^8 8.2 16.2",
}
NEW = {(n, 30) for n in range(17, 23)} | {
    (n, i) for n in range(17, 23) for i in range(n + 14, min(37, 2 * n - 2))
}
ODD_STEMS = {**mahowald.ODD_STEMS, 15: [3, 5]}


def group(n: int, k: int) -> list[int]:
    (g,) = P.groups(n)[k]
    return sorted(2**a for a in g)


def printed(n: int, k: int) -> list[int] | None:
    if k <= 14:
        e = mahowald.entry(n, k)
        return e if e is None else sorted(e)
    return sorted(
        int(a)
        for t in ROWS[k].split()[n - 17].split(".")
        for a, _, m in [t.partition("^")]
        for _ in range(int(m or 1))
    )


def test_ext_against_the_other_resolution() -> None:
    e = P.computation().ext
    for n, last, high in ((17, 13, 8), (20, 12, 8), (21, 13, 8), (None, 16, 9)):
        name = "S" if n is None else str(n)
        found = ext(n, last, high)
        for k in range(last + 1):
            for s in range(high + 1):
                want = found.get((k, s), (0, 0))[0]
                assert e.dims[name].get((k, s), 0) == want, (n, k, s)


def rank(m: P.Matrix, deg: P.Place) -> int:
    space = Space()
    return sum(space.add(v) for v in m.get(deg, []))


def test_the_long_exact_sequences_of_ext() -> None:
    e, seen = P.computation().ext, 0

    def exact(
        names: tuple[str, str, str],
        maps: tuple[P.Matrix, P.Matrix, P.Matrix],
        stems: tuple[int, int, int],
        rises: tuple[int, int, int],
    ) -> None:
        nonlocal seen
        for k in range(1, 23):
            for s in range(1, 15):
                deg = k, s
                for i in range(3):
                    to = deg[0] + stems[i], deg[1] + rises[i]
                    j = (i + 1) % 3
                    d = e.dims[names[j]].get(to, 0)
                    assert rank(maps[i], deg) + rank(maps[j], to) == d
                    deg = to
                    seen += 1

    for t in ("", "t"):
        for n in range(P.FIRST, P.LAST + 1):
            x, q = f"{t}{n}", f"{t}Q{n}"
            two = e.product(x, (0, 1))
            j, p = e.map(f"{t}j {n}", x, q), e.map(f"{t}q {n}", q, x)
            exact((x, x, q), (two, j, p), (0, 0, -1), (1, 0, 0))
            if n == P.LAST:
                continue
            for a in ("", "Q"):
                s = t + ("M" if a else "S")
                here, up = f"{t}{a}{n}", f"{t}{a}{n + 1}"
                f = e.map(f"{t}i{a} {n}", s, here)
                g = e.map(f"{t}g{a} {n}", here, up)
                h = e.map(f"{t}p{a} {n + 1}", up, s)
                exact((s, here, up), (f, g, h), (0, -1, 0), (0, 0, 1))
    assert seen > 50000


def test_no_contradiction_and_every_order_known() -> None:
    c = P.computation()
    assert not c.en.disputes
    for n in range(17, 23):
        for k in range(1, 18):
            if n + k - 1 < 2 * (n - 1):
                low, high = c.orders[n, k]
                assert low == high, (n, k)


def test_the_groups_known_before() -> None:
    """Where the rows 0 to 14 of the table have a group, one place differs."""
    other = {}
    for n in range(17, 23):
        for k in range(1, 15):
            want = printed(n, k)
            if want is not None and group(n, k) != want:
                other[n, k] = group(n, k), want
    assert other == {(18, 14): ([2, 2, 2], [2, 2])}


def test_mahowalds_rows_15_to_17() -> None:
    for n, i in NEW:
        k = i + 1 - n
        want = printed(n, k)
        if want is not None:
            assert (group(n, k) == want) == ((n, k) != (21, 15)), (n, k)
    assert group(21, 15) == [2, 2, 4]


def test_the_equivariant_stems() -> None:
    """In coweight 4 the fixed point map has target 0 and starts from 0, so pi^C2_(k,k-4) is pi_4(P_(4-k)), which is in the column
    20 - k of the table (step 14)."""
    cells = {
        (c["source"]["s"], c["source"]["w"]): c["value"]["plain"]
        for t in real_plain()["tables"]
        if t["atlas"] == "c2_stable" and t["base"]["id"] == "C2"
        for c in t["cells"]
        if isinstance(c["source"].get("s"), int)
    }
    (item,) = (
        e for e in real_plain()["entries"] if e["id"] == "c2_stable_pi_16_12"
    )
    cells[16, 12] = item["value"]["plain"]
    for k in (14, 15, 16, 17):
        want = mahowald.parsed(cells[k, k - 4])
        assert sorted(want.elements()) == group(36 - k, k), k


def test_other_equivariant_stems() -> None:
    """pi^C2_(s,w) is pi_c(P_(-w)), c = s - w, for c < -1 and where pi_c = pi_(c+1) = 0, and has pi_c beside it for s >= 2w. The program for
    P_(-w) leaves the group that the atlas has, mostly from Araki, Iriye, Guillou and Isaksen (step 26)."""
    far, seen = P.computation_far(), 0
    stable = {1: [2], 2: [2], 3: [8], 7: [16], 8: [2, 2]}
    left = {n: far.possible(n, 17) for n in range(16, 27)}
    for t in real_plain()["tables"]:
        if t["atlas"] != "c2_stable" or t["base"]["id"] != "C2":
            continue
        for cell in t["cells"]:
            s, w = cell["source"].get("s"), cell["source"].get("w")
            if not (isinstance(s, int) and isinstance(w, int)):
                continue
            c, plain = s - w, cell["value"]["plain"]
            if not (6 <= w <= 16 and 1 <= s <= 17) or "pi" in plain:
                continue
            if c < -1 or c in (4, 12):
                more = []
            elif s >= 2 * w and c in stable:
                more = stable[c]
            else:
                continue
            found = mahowald.parsed(plain.replace("Z_2", "Z")).elements()
            want = sorted(a & -a for a in found if a % 2 == 0)
            groups = [sorted([2**a for a in g] + more) for g in left[32 - w][s]]
            assert want in groups, (s, w)
            seen += 1
    assert seen >= 30


def test_the_groups_in_weight_12() -> None:
    """Steps 23 to 25: pi_3, pi_4, pi_5 of P_(-12), the last modulo nu^2; and Ext of P_(-12) is that of P_20."""
    plain = {
        e["id"]: e["value"]["plain"]
        for e in real_plain()["entries"]
        if e["id"].startswith("c2_stable_pi_1")
    }
    for k in (15, 16, 17):
        g = group(-12, k)
        assert g == printed(20, k)
        want = mahowald.parsed(plain[f"c2_stable_pi_{k}_12"])
        assert sorted(want.elements()) == (g[1:] if k == 17 else g), k
    assert group(-12, 17) == [2] * 8
    e, found = P.computation().ext, ext(-12, 12, 8)
    for k in range(13):
        for s in range(9):
            assert e.dims["20"].get((k, s), 0) == found.get((k, s), (0, 0))[0]


def test_the_rows_to_14_beyond_degree_29() -> None:
    """Steps 20 to 22: every group of P_n behind `mahowald_1967_so_metastable`, from the program and not from the table."""
    (t,) = (
        t
        for t in real_plain()["tables"]
        if t["id"] == "mahowald_1967_so_metastable"
    )
    assert len(t["cells"]) == 99
    for c in t["cells"]:
        n, i = c["target"]["n"], c["source"]["i"]
        k = i + 1 - n
        two = group(n, k) if k else [2 if n % 2 else 0]
        odd = ODD_STEMS.get(k, []) if n % 2 == 0 else []
        want = sorted(mahowald.STABLE.get(i % 8, []) + two + odd)
        got = sorted(mahowald.parsed(c["value"]["plain"]).elements())
        assert got == want, (n, i)


def test_the_places_decided_by_hand() -> None:
    """The steps 10 to 13, 20, 21, 24 and 27 each exclude one group."""
    near, far = P.computation(), P.computation_far()
    for (n, k), allowed in P.BY_HAND.items():
        c, at = (far, n + 32) if n < 0 else (near, n)
        left = c.possible(at, k)[k]
        assert [allowed(g) for g in left].count(True) == 1, (n, k)
        assert len(left) == 2, (n, k)
    # step 20 (d)
    assert near.possible(25, 10)[10] == [(3,)]


def test_the_last_pages_of_step_27() -> None:
    """In stem 16, from filtration 7 on, P_n has i(Pc0) and a class that goes to i(w_1^2) over A(2); both are not 0 in P_n/2."""
    c = P.computation()
    for n in (25, 33):
        dims = [c.en.spectra[str(n)].dim((16, f, 0)) for f in range(7, 18)]
        assert dims == [1, 1] + [0] * 9
        for name in (f"i {n}", f"j {n}"):
            assert c.maps[name].table((16, 7, 0)) == [0, 1]
        for name in (f"i t{n}", f"res {n}", f"j {n}"):
            assert c.maps[name].table((16, 8, 0)) == [0, 1]


def test_the_last_pages_used_by_hand() -> None:
    last_pages(P.computation())


def test_the_last_pages_for_negative_n() -> None:
    last_pages(P.computation_far())


def last_pages(c: P.Computation) -> None:
    def filtrations(name: str, k: int) -> list[int]:
        sp = c.en.spectra[name]
        out = []
        for deg, d in c.degrees(sp, k):
            hit = sp.low(deg, INF)
            stay = Space()
            for v in hit.rows.values():
                stay.add(v[0] if isinstance(v, tuple) else v)
            before = len(stay)
            for x in range(1, 1 << d):
                if sp.state(deg, x).life == INF:
                    stay.add(x)
            out += [deg[1]] * (len(stay) - before)
        return out

    # step 11: nothing in filtration 0 and 1, and filtration 8 is the top of the image of J
    assert filtrations("20", 15) == [2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8]
    assert c.maps["i 20"].table((15, 8, 0)) == [0, 1]
    # steps 12 and 13
    assert filtrations("20", 16) == [1, 2, 3, 5, 6, 7]
    assert filtrations("21", 15) == [1, 3, 5, 6]
    for name, k in (("20", 16), ("21", 15)):
        sp = c.en.spectra[name]
        for s in range(1, 8):
            for x in range(1, 1 << (sp.dim((k, s, 0)) or 0)):
                y = c.maps[f"h0 {name}"].table((k, s, 0))
                alive = sp.state((k, s, 0), x).life == INF
                assert y is None or not alive or not y[x]
    assert c.maps["i 21"].table((15, 1, 0)) == [0, 1]
    assert c.en.spectra["M"].state((15, 1, 0), 1).life == INF
    h1d0 = c.ext.product("S", (1, 1))[14, 4][0]
    table = c.maps["i 21"].table((15, 5, 0))
    assert table and table[h1d0] == 1


def test_the_arithmetic_of_step_5() -> None:
    """Z^2 modulo the coboundaries (3^(t+j) - 3^t, 0) and (-(3^t - 1)/2, 3^(t+j) - 1 at 2), for t = 10, j = 8."""
    u, v, c = 3**18 - 1, 3**8 - 1, (3**10 - 1) // 2
    assert u % 16 == 8 and v % 64 == 32 and c % 8 == 4
    # A of order 32, t with 8 t = c A
    elements = [(a, b) for a in range(32) for b in range(8)]

    def times(m: int, a: int, b: int) -> tuple[int, int]:
        return (m * a + m * b // 8 * c) % 32, m * b % 8

    assert all(times(64, a, b) == (0, 0) for a, b in elements)
    assert any(times(32, a, b) != (0, 0) for a, b in elements)
    assert times(16, 1, 0) != (0, 0)


def test_the_arithmetic_of_steps_20_and_24() -> None:
    def two(m: int) -> int:
        return (m & -m).bit_length() - 1

    def power(e: int) -> int:  # 3^e modulo 2^40
        return pow(3, e, 2**40)

    assert [two(3**6 - 1), two(3**18 - 1), two((3**12 - 1) // 2)] == [3, 3, 3]
    t = 2**19 - 6
    valuations = power(t + 8) - 1, 3**8 - 1, (power(t) - 1) // 2
    assert [two(v) for v in valuations] == [3, 5, 2]


def test_the_cells() -> None:
    (t,) = (
        t
        for t in real_plain()["tables"]
        if t["id"] == "so_metastable_stunted_projective"
    )
    seen = set()
    for c in t["cells"]:
        n, i = c["target"]["n"], c["source"]["i"]
        k = i + 1 - n
        odd = ODD_STEMS.get(k, []) if n % 2 == 0 else []
        want = sorted(mahowald.STABLE.get(i % 8, []) + group(n, k) + odd)
        got = sorted(mahowald.parsed(c["value"]["plain"]).elements())
        assert got == want, (n, i)
        seen.add((n, i))
    assert seen == NEW


def known_orders() -> dict[P.Place, int]:
    """log2 |pi_(n+k)(P_n)| from the groups of SO(n) in the atlas, without the 18 new cells and pi_31(SO(18))."""
    out: dict[P.Place, int] = {}
    for t in real_plain()["tables"]:
        if (
            t["atlas"] != "classical_so"
            or t["base"]["id"] not in ("integral", "two_primary")
            or t["id"] == "so_metastable_stunted_projective"
        ):
            continue
        for c in t["cells"]:
            n, i = c["target"]["n"], c["source"]["i"]
            if not (isinstance(n, int) and isinstance(i, int)):
                continue
            if n < 13 or not n <= i < 2 * (n - 1) or (n, i) == (18, 31):
                continue
            g = mahowald.parsed(c["value"]["plain"].replace("Z_2", "Z"))
            two = sum(
                (a.bit_length() - 1) * m
                for a, m in g.items()
                if a % 2 == 0 and a
            )
            out[n, i + 1 - n] = two - (i % 8 in (0, 1))
    return out


def test_degree_30_by_exact_sequences() -> None:
    """Step 18: intervals for the orders from S^n -> P_n -> P_(n+1) alone; no Ext goes in."""
    known, last = known_orders(), 36
    o = {
        (n, k): (known.get((n, k), 0), known.get((n, k), 99))
        for n in range(13, last + 1)
        for k in range(1, 20)
    }
    r = {(n, k): (0, P.STEMS[k]) for n in range(13, last) for k in range(1, 20)}

    def cut(d: dict[P.Place, P.Range], at: P.Place, low: int, high: int) -> int:
        old = d[at]
        d[at] = max(old[0], low), min(old[1], high)
        assert d[at][0] <= d[at][1], (at, old, low, high)
        return d[at] != old

    changed = 1
    while changed:
        changed = 0
        for n, k in r:
            if k < 2 or k >= n - 1:
                continue
            s, up, old = P.STEMS[k], (n + 1, k - 1), (n, k - 1)
            (a, b), (c, d) = o[n, k], o[up]
            (x, y), (u, v) = r[n, k], r[old]
            changed += cut(o, (n, k), s - y + c - v, s - x + d - u)
            changed += cut(o, up, a - s + x + u, b - s + y + v)
            changed += cut(r, (n, k), s + c - v - b, s + d - u - a)
            changed += cut(r, old, s + c - y - b, min(d, s + d - x - a))
    got = [o[n, 31 - n] for n in range(17, 23)]
    assert got == [(6, 8), (6, 6), (6, 6), (9, 9), (6, 6), (7, 7)]
    assert o[18, 14][1] == 3 and known[19, 13] == 1


def test_pi_32_of_p18() -> None:
    """Step 17, with the resolution of `test_stunted_projective_ext`: what is in the stems 32 and 33."""
    found = ext(18, 15, 5)
    dims = {at: d for at, (d, _) in found.items() if d}
    assert [dims.get((14, s), 0) for s in range(6)] == [0, 1, 1, 1, 1, 1]
    assert [dims.get((15, s), 0) for s in range(3)] == [0, 1, 3]
    e = P.computation().ext
    i = e.map("i 18", "S", "18")
    assert i[14, 2] == [1] and i[14, 4] == [1] and i[15, 1] == [1]
    # i(d0) is no product, and neither is its image in P/2
    for name in ("18", "Q18"):
        for h, k in (("h0", 0), ("h1", 1), ("h2", 3), ("h3", 7)):
            m = e.product(name, P.FACTORS[h])
            assert not any(m.get((14 - k, 3), [])), (name, h)
    # P_15/2: the one class of stem 33 in filtration 1
    q = e.dims["Q15"]
    assert q[18, 1] == 1 and q[17, 3] == 1 and (17, 4) not in q
    h2 = e.product("Q15", (3, 1))
    assert not any(h2.get((18, 1), [])) and h2[17, 3][0]
    # it goes to a class of P_18/2 other than the image of h4
    x = 1
    for n in (15, 16, 17):
        x = sum_of(e.map(f"gQ {n}", f"Q{n}", f"Q{n + 1}")[33 - n, 1], x)
    h4 = e.map("j 18", "18", "Q18")[15, 1][0]
    assert x and h4 and x != h4 and e.dims["Q18"][15, 1] == 2


def sum_of(columns: list[int], x: int) -> int:
    out = 0
    for i, c in enumerate(columns):
        out ^= c if x >> i & 1 else 0
    return out


def test_step_28_larger_n() -> None:
    """P_(n+32) from the same Ext: one group for k = 15, and the last pages of step 27 for k = 16."""
    far = P.Computation(range(P.FIRST, P.LAST + 1), P.Ext(), 32)
    for n in (24, 40):  # n = 56, 72
        assert far.possible(n, 15)[15] == [(6, 3, 1, 1)]

    def page(c: P.Computation, name: str, k: int) -> list[tuple[int, ...]]:
        sp = c.en.spectra[name]
        return [
            (f, x, sp.state((k, f, 0), x).life, sp.state((k, f, 0), x).end)
            for f in range(P.FILTRATIONS)
            for x in range(1, 1 << (sp.dim((k, f, 0)) or 0))
        ]

    for c in (P.computation(), far):  # n = 41, 57, 73 against 25
        for name, k in (("41", 16), ("41", 17), ("Q41", 16), ("Q41", 17)):
            assert page(c, name, k) == page(
                P.computation(), name.replace("41", "25"), k
            )


def test_the_d3_at_62_79() -> None:
    """proofs/unstable-groups.md §16: the facts of Ext behind d3(a) = 0 in degree 18 of P_30 and P_62."""
    ext = P.Ext()
    iota = ext.product("30", (18, 2))[0, 0]  # h2h4 times the bottom class
    h0 = ext.product("30", (0, 1))
    p = ext.map("p 30", "30", "S")
    # a matrix has one column for each basis class of its degree
    assert iota == [1]  # h0 a = iota(h2h4)
    assert h0[18, 1] == [1]
    assert h0[18, 2] == [2]  # h0^2 a is the second class of (18, 3)
    assert p[18, 1] == [1]
    assert h0[17, 4] == [1, 2]  # injective
    assert p[17, 4] == [1, 0]  # b is the second class
    assert p[18, 3] == [3, 2]  # y, the first class, has f0 in its image
    assert p[17, 5] == [1, 0]  # so p(h0 b) = 0
    assert h0[17, 3] == [2]  # h0 z = b
    # h0^k b is not 0 up to k = 5
    assert h0[17, 5] == [1, 2]
    assert h0[17, 6] == [0, 1]
    assert h0[17, 7] == h0[17, 8] == [1]
    assert not ext.dims["30"].get((19, 0)) and not ext.dims["30"].get((19, 1))
