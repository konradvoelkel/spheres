"""One isomorphism of our unstable E2 page with Baer's, with all their maps.

proofs/unstable-groups.md §28. Equal ranks, which `unstable_compare.py` tests,
do not give an isomorphism. This script looks for one: in each tridegree a
linear map phi from our basis to his that commutes with E, H, P and all
compositions, and then holds our last page against his under phi.

    uv run python scripts/tables/unstable_isomorphism.py OURS BAER CHAINS

OURS holds the tables of our programs (`unstable_own`), BAER and CHAINS are
his unpacked archives adams-ehp-v1.0.0 and proof-chains-76. His data is not an
input of anything: it is read to compare.
"""

import random
import sys
from collections import defaultdict
from collections.abc import Iterable
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "stems"))

import unstable_propagation as up
from unstable_own import OwnPages
from unstable_pages import Pages, Tri, bits, rref

STEM = 53  # the groups of the atlas that are compared lie in the stems to 50
HIGH = 40  # the groups that are compared live on lower spheres
TOTAL = 76  # his data are complete for stem + filtration to here
SPHERES = 77  # and his tables for the spheres to here

type Row = tuple[frozenset[int], int]  # variables, constant


class System:
    """Linear equations over F2."""

    def __init__(self) -> None:
        self.pivot: dict[int, tuple[set[int], int]] = {}
        self.broken = 0

    def add(self, variables: set[int], constant: int) -> None:
        while variables:
            top = max(variables)
            if top not in self.pivot:
                self.pivot[top] = variables, constant
                return
            other, c = self.pivot[top]
            variables = variables ^ other
            constant ^= c
        self.broken += constant

    def prefer(self, variables: set[int], value: int) -> bool:
        """Add the equation unless that contradicts what is there."""
        broken = self.broken
        self.add(variables, value)
        fits = self.broken == broken
        self.broken = broken
        return fits

    def solve(self, seed: int) -> dict[int, int]:
        rng = random.Random(seed)
        value: dict[int, int] = {}

        def get(v: int) -> int:
            if v not in value:
                value[v] = rng.getrandbits(1)
            return value[v]

        for top in sorted(self.pivot):
            variables, c = self.pivot[top]
            for v in variables:
                if v != top:
                    c ^= get(v)
            value[top] = c
        return value


def places(p: Pages) -> dict[Tri, int]:
    """Dimension of E2 in the range."""
    return {
        x: d
        for x, d in p.first.items()
        if 1 < x[0] <= SPHERES and x[1] <= STEM and x[1] + x[2] <= TOTAL
    }


def tower(x: Tri) -> bool:
    """A place of an infinite h0 tower: stem 0, or stem n-1 on an even sphere.
    His files stop these towers, and the maps and products between them."""
    n, s, _ = x
    return s == 0 or (not n % 2 and s == n - 1)


def cut(here: list[int], there: list[int], *towers: Tri) -> bool:
    """A value that his files leave out: between towers, ours not 0."""
    return all(map(tower, towers)) and any(here) and not any(there)


class Iso:
    def __init__(self, ours: Pages, his: Pages) -> None:
        self.ours, self.his = ours, his
        self.dim = places(ours)
        other = places(his)
        self.mismatch = sorted(
            x
            for x in self.dim.keys() | other.keys()
            if x[0] <= x[1] + 2 and self.dim.get(x, 0) != other.get(x, 0)
        )
        for x in [x for x in self.dim if self.dim[x] != other.get(x)]:
            del self.dim[x]
        self.first_variable: dict[Tri, int] = {}
        n = 0
        for x in sorted(self.dim, key=lambda x: (x[1], x[2], x[0])):
            if self.dim[x] > 1:
                self.first_variable[x] = n
                n += self.dim[x] ** 2
        self.variables = n
        self.phi: dict[Tri, list[int]] = {}

    def entry(self, x: Tri, i: int, k: int) -> int:
        """The variable: the coefficient of his k in phi of our i."""
        return self.first_variable[x] + i * self.dim[x] + k

    def equations(
        self,
        system: System,
        source: Tri,
        image: list[int],
        target: Tri,
        his_image: list[int],
    ) -> None:
        """phi_target(image[i]) = his_image(phi_source(i)) for each i."""
        d, e = self.dim[source], self.dim.get(target, 0)
        if not e:
            return
        for i in range(d):
            for k in range(e):
                variables: set[int] = set()
                constant = 0
                if e == 1:
                    constant ^= image[i] & 1
                else:
                    for j in bits(image[i]):
                        variables ^= {self.entry(target, j, k)}
                if d == 1:
                    constant ^= his_image[0] >> k & 1
                else:
                    for j in range(d):
                        if his_image[j] >> k & 1:
                            variables ^= {self.entry(source, i, j)}
                system.add(variables, constant)

    def maps(self) -> Iterable[tuple[Tri, list[int], Tri, list[int]]]:
        for name in "EHP":
            for x, d in self.dim.items():
                if name == "P" and not x[0] % 2:
                    continue
                if name == "H" and x[0] < 3:
                    continue
                out, theirs = [], []
                target = x
                for i in range(d):
                    target, v = self.ours.apply(name, x, 1 << i)
                    out.append(v)
                    theirs.append(self.his.apply(name, x, 1 << i)[1])
                if target in self.dim and not cut(out, theirs, x, target):
                    yield x, out, target, theirs

    def pairs(self) -> Iterable[tuple[Tri, Tri, Tri]]:
        at: dict[int, list[Tri]] = defaultdict(list)
        for y in self.dim:
            if y[2]:
                at[y[0]].append(y)
        for x in self.dim:
            if not x[2]:
                continue
            for y in at.get(x[0] + x[1], []):
                z = x[0], x[1] + y[1], x[2] + y[2]
                if z in self.dim:
                    yield x, y, z

    def known(self, x: Tri) -> list[int] | None:
        """phi at x where it is fixed already."""
        if self.dim[x] == 1:
            return [1]
        return self.phi.get(x)

    def compositions(self, system: System) -> None:
        """The equations that are linear: one factor has phi fixed."""
        for x, y, z in self.pairs():
            for fixed, free in ((x, y), (y, x)):
                phi = self.known(fixed)
                if phi is None:
                    continue
                for a in range(self.dim[fixed]):
                    out, theirs = [], []
                    for i in range(self.dim[free]):
                        u, v = (1 << a, 1 << i)
                        h, w = phi[a], 1 << i
                        if fixed == y:
                            u, v, h, w = v, u, w, h
                        out.append(self.ours.times(x, u, y, v)[1])
                        theirs.append(self.his.times(x, h, y, w)[1])
                    if not cut(out, theirs, x, y, z):
                        self.equations(system, free, out, z, theirs)

    def determined(self, system: System) -> dict[Tri, list[int]]:
        """The places where all solutions agree."""
        first, second = system.solve(1), system.solve(2)
        third = system.solve(3)
        out = {}
        for x, start in self.first_variable.items():
            d = self.dim[x]
            values = [
                [first.get(v, 0), second.get(v, 1), third.get(v, 0)]
                for v in range(start, start + d * d)
            ]
            if all(len(set(v)) == 1 for v in values):
                out[x] = [
                    sum(values[i * d + k][0] << k for k in range(d))
                    for i in range(d)
                ]
        return out

    def pages(
        self, system: System, ours: up.Archive, his: up.Archive
    ) -> set[Tri]:
        """phi(our boundaries) in his, phi(our cycles) in his. Returns the
        places where this contradicts the maps."""
        out = set()
        for x, d in self.dim.items():
            if x[0] >= HIGH or x[1] > 51:
                continue
            for a, b in (
                (ours.zero.get(x, []), his.zero.get(x, [])),
                (
                    [*ours.zero.get(x, []), *ours.reps.get(x, [])],
                    [*his.zero.get(x, []), *his.reps.get(x, [])],
                ),
            ):
                for f in annihilator(rref(b), d):
                    for v in rref(a):
                        if d == 1:
                            fits = not v & f & 1
                        else:
                            fits = system.prefer(
                                {
                                    self.entry(x, i, k)
                                    for i in bits(v)
                                    for k in bits(f)
                                },
                                0,
                            )
                        if not fits:
                            out.add(x)
        return out

    def matrices(self, value: dict[int, int]) -> dict[Tri, list[int]]:
        out = {}
        for x, d in self.dim.items():
            if d == 1:
                out[x] = [1]
            else:
                start = self.first_variable[x]
                out[x] = [
                    sum(value.get(start + i * d + k, 0) << k for k in range(d))
                    for i in range(d)
                ]
        return out


def annihilator(echelon: list[int], d: int) -> list[int]:
    """The functionals (bits) that vanish on the span, a basis."""
    pivots = [v & -v for v in echelon]
    out = []
    for k in range(d):
        if (1 << k) not in pivots:
            f = 1 << k
            for v, p in zip(echelon, pivots, strict=True):
                if v >> k & 1:
                    f |= p
            out.append(f)
    return out


def image(phi: list[int], v: int) -> int:
    out = 0
    for i in bits(v):
        out ^= phi[i]
    return out


def compare(
    iso: Iso, phi: dict[Tri, list[int]], ours: up.Archive, his: up.Archive
) -> None:
    """The last pages under phi, as the scripts of the groups read them."""
    # the last page, as the scripts of the groups read it
    different = []
    for x in iso.dim:
        if x[1] > 51 or x[0] >= HIGH:
            continue
        for name, a, b in (
            ("hit", ours.zero.get(x, []), his.zero.get(x, [])),
            (
                "cycles",
                [*ours.zero.get(x, []), *ours.reps.get(x, [])],
                [*his.zero.get(x, []), *his.reps.get(x, [])],
            ),
        ):
            there = rref(b)
            here = rref(image(phi[x], v) for v in a)
            if here != there:
                different.append((x, name, len(here), len(there)))
    print("last page differs", len(different))
    for row in sorted(different, key=lambda x: (x[0][1], x[0])):
        print(*row)


def invertible(iso: Iso, system: System) -> dict[Tri, list[int]]:
    """A solution that is invertible on as many places as a few tries give."""
    # the entries that are still free: as near to the identity as possible,
    # in a random order, until every place is invertible
    order = [
        (x, i, k)
        for x in iso.first_variable
        for i in range(iso.dim[x])
        for k in range(iso.dim[x])
    ]
    rng = random.Random(0)
    best = None
    for attempt in range(8):
        trial = System()
        trial.pivot = dict(system.pivot)
        for x, i, k in order:
            trial.prefer(
                {iso.entry(x, i, k)},
                int(i == k) if attempt < 4 else rng.getrandbits(1),
            )
        phi = iso.matrices(trial.solve(attempt))
        singular = [x for x, m in phi.items() if len(rref(m)) != len(m)]
        print("attempt", attempt, "singular places", len(singular), flush=True)
        if best is None or len(singular) < len(best[1]):
            best = phi, singular
        if not singular:
            break
        rng.shuffle(order)
    assert best is not None
    phi, singular = best
    print("singular places", len(singular), sorted(singular))

    return phi


def main() -> None:
    # E2 with its maps from the tables, the last page as the propagation reads it
    ours = OwnPages(Path(sys.argv[1]), STEM)
    his = Pages(Path(sys.argv[2]), Path(sys.argv[3]))
    pages = up.read_pages(Path(sys.argv[1])), up.read_pages(Path(sys.argv[2]))
    iso = Iso(ours, his)
    print("places", len(iso.dim), "variables", iso.variables, flush=True)
    print("dimensions differ", len(iso.mismatch), iso.mismatch[:20])
    system = System()
    for x, out, z, theirs in iso.maps():
        iso.equations(system, x, out, z, theirs)
    print("E, H, P: contradictions", system.broken, flush=True)
    for round_ in range(6):
        iso.compositions(system)
        found = iso.determined(system)
        new = len(found.keys() - iso.phi.keys())
        iso.phi = found
        print(
            "round",
            round_,
            "contradictions",
            system.broken,
            "determined",
            len(found),
            "of",
            len(iso.first_variable),
            flush=True,
        )
        if not new:
            break

    # ask phi to take our pages to his, place by place, as far as that goes
    print("page conditions that do not fit", len(iso.pages(system, *pages)))

    phi = invertible(iso, system)
    wrong = []
    for x, y, z in iso.pairs():
        for a in range(iso.dim[x]):
            for b in range(iso.dim[y]):
                left = image(phi[z], ours.times(x, 1 << a, y, 1 << b)[1])
                right = his.times(x, phi[x][a], y, phi[y][b])[1]
                if left != right and not (
                    right == 0 and tower(x) and tower(y) and tower(z)
                ):
                    wrong.append((x, y))
    print("compositions not respected", len(wrong), wrong[:10])
    for x, out, z, theirs in iso.maps():
        wrong.extend(
            (x, z)
            for i in range(iso.dim[x])
            if image(phi[z], out[i]) != image(theirs, phi[x][i])
        )
    print("with E, H, P", len(wrong))
    compare(iso, phi, *pages)


if __name__ == "__main__":
    main()
