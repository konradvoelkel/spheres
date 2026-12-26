"""Hidden extensions by 2, eta and nu in the C-motivic stable stems at 2 that the cofibre of tau forces.

    uv run python scripts/stems/hidden_extensions.py --groups G.csv --cofibre DIR --ledger LEDGER.csv [--out OUT.csv]

G.csv is written by `algnov groups` and its `groups_basis.py`: the homotopy groups of the cofibre with their filtration and
the multiplications. DIR has maps.csv (the maps i and p on Ext) and differentials.csv of the cofibre, LEDGER.csv is that of
`cofibre_transport.py`. Statements and proofs: `research/hidden-extensions.md`. No published extension is an input.

`Homotopy` is the same as rule E of `complex_transport.py --groups G.csv --groups-cofibre DIR`: classes that are not permanent cycles, and
classes that are because they detect a product.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import itertools
import re
from collections import Counter, defaultdict
from collections.abc import Iterator, Mapping
from pathlib import Path
from typing import TYPE_CHECKING

from proof_trace import Ids, Ledger, fresh, note, reads

if TYPE_CHECKING:
    from cofibre_transport import Elt, Verdict

ROOT = Path(__file__).resolve().parents[2]

type Degree = tuple[int, int, int]  # stem, Adams filtration, weight
type Element = frozenset[
    tuple[int, int]
]  # sum of tau^j times generator g in one degree: pairs (g, j)
type Vector = tuple[int, ...]
type Form = frozenset[
    int
]  # sum of generators of Ext of the cofibre in one degree
type Boundaries = dict[Degree, dict[int, Form]]
type Maps = dict[tuple[str, int, int, int], Form]
type Row = dict[str, str | int]

FACTORS = {"2": (0, 0, "h0"), "eta": (1, 1, "h1"), "nu": (3, 2, "h2")}


def number_set(text: str) -> Form:
    return (
        frozenset()
        if text == "-"
        else frozenset(int(x) for x in text.split("+"))
    )


def reduce[T: (int, tuple[int, int])](
    x: frozenset[T], basis: dict[T, frozenset[T]]
) -> frozenset[T]:
    for p in [p for p in x if p in basis]:
        x = x ^ basis[p]
    return x


def span[T: (int, tuple[int, int])](
    rows: list[frozenset[T]],
) -> dict[T, frozenset[T]]:
    """A reduced basis over F_2, by leading elements."""
    out: dict[T, frozenset[T]] = {}
    for given in rows:
        row = reduce(given, out)
        if row:
            p = max(row)
            out = {q: (r ^ row if p in r else r) for q, r in out.items()} | {
                p: row
            }
    return out


class Group:
    """One homotopy group of the cofibre, all elements with filtration and leading form (modulo boundaries)."""

    def __init__(self, row: dict[str, str], boundaries: Boundaries):
        n, w = int(row["stem"]), int(row["weight"])
        self.stem, self.weight = n, w
        self.orders = [1 << int(e) for e in row["exponents"].split()]
        self.products = {
            f: None
            if row[f] == "?"
            else [tuple(int(x) for x in v.split()) for v in row[f].split(";")]
            for f in ("eta", "nu")
        }
        items = []
        for place, texts in zip(
            row["filtered"].split(";"), row["detected"].split(";"), strict=True
        ):
            filtration, vector = place.split(":")
            assert "?" not in texts
            items.append(
                (
                    int(filtration),
                    tuple(int(c) for c in vector.split()),
                    [number_set(x) for x in texts.split("|")],
                )
            )
        zero = tuple(0 for _ in self.orders)
        top = max(k for k, _, _ in items) + sum(
            int(e) for e in row["exponents"].split()
        )
        # element -> (filtration, leading form)
        self.at: dict[Vector, tuple[int, Form]] = {zero: (10**6, frozenset())}
        for k in range(top, -1, -1):
            modulo = boundaries.get((n, k, w), {})
            for start, x, forms in items:
                if start > k:
                    continue
                y = self.times(1 << (k - start), x)
                lead = (
                    forms[k - start] if k - start < len(forms) else frozenset()
                )
                if y in self.at:
                    # Consistency of the two programs: the leading form is determined modulo boundaries.
                    known, form = self.at[y]
                    assert (
                        reduce(
                            lead ^ (form if known == k else frozenset()), modulo
                        )
                        == frozenset()
                    ), (n, k, w)
                    continue
                for old, (known, form) in list(self.at.items()):
                    here = form if known == k else frozenset()
                    self.at[self.add(old, y)] = (k, reduce(here ^ lead, modulo))
        size = 1
        for order in self.orders:
            size *= order
        assert len(self.at) == size, "the filtration does not exhaust the group"
        assert all(form for v, (_, form) in self.at.items() if v != zero), (
            n,
            w,
        )

    def add(self, x: Vector, y: Vector) -> Vector:
        return tuple(
            (a + b) % m for a, b, m in zip(x, y, self.orders, strict=True)
        )

    def times(self, c: int, x: Vector) -> Vector:
        return tuple(c * a % m for a, m in zip(x, self.orders, strict=True))

    def form(self, x: Vector, k: int) -> Form | None:
        """The leading form of x in filtration k, none if x is not in F^k."""
        known, form = self.at[x]
        return None if known < k else form if known == k else frozenset()

    def multiply(
        self, factor: str, x: Vector, target: Group | None
    ) -> Vector | None:
        """None where the product is out of range; the empty vector in a group that is zero."""
        if factor == "2":
            return self.times(2, x)
        images = self.products[factor]
        if images is None:
            return None
        if target is None:
            return ()
        y = target.times(0, images[0])
        for c, v in zip(x, images, strict=True):
            y = target.add(y, target.times(c, v))
        return y


class Sphere:
    """Ext over C with products, and what the ledger says about its classes."""

    def __init__(self, ledger: Path | None = None):
        self.weight: dict[tuple[int, int, int], int] = {}
        self.torsion: dict[tuple[int, int, int], int] = {}
        self.products: dict[tuple[int, int, int, str], str] = {}
        with gzip.open(ROOT / "data/ext/motivic-c-large.csv.gz", "rt") as fh:
            for r in csv.DictReader(fh):
                g = int(r["stem"]), int(r["filtration"]), int(r["index"])
                self.weight[g] = int(r["weight"])
                self.torsion[g] = int(r["tau_torsion"] or 0)
                for h in ("h0", "h1", "h2"):
                    self.products[(*g, h)] = r[h]
        self.at: dict[tuple[int, int], list[int]] = defaultdict(list)
        for n, f, index in self.weight:
            self.at[n, f].append(index)
        self.status: dict[tuple[int, int, int, int], tuple[str, str, str]] = {}
        self.out: Mapping[Elt, Verdict] = {}
        if ledger is None:
            return
        with ledger.open() as fh:
            for r in csv.DictReader(fh):
                key = (
                    int(r["stem"]),
                    int(r["filtration"]),
                    int(r["index"]),
                    int(r["tau_power"]),
                )
                self.status[key] = r["status"], r["detail"], r["open_pages"]

    def learn(self, out: Mapping[Elt, Verdict], mortal: set[Elt]) -> None:
        """The ledger while it grows; `mortal`: open classes that are not permanent cycles."""
        self.out = out
        self.status = {
            (*g, j): (
                "dies" if (g, j) in mortal else v.status,
                v.detail,
                v.pages,
            )
            for (g, j), v in out.items()
        }

    def look(self, n: int, f: int, g: int, j: int) -> tuple[str, str, str]:
        """The verdict on a class, its detail and the pages that are open."""
        note(self.out, ((n, f, g), j))
        return self.status.get((n, f, g, j), ("open", "", ""))

    def basis(self, degree: Degree) -> list[tuple[int, int]]:
        n, f, w = degree
        out = []
        for g in self.at.get((n, f), []):
            j = self.weight[n, f, g] - w
            m = self.torsion[n, f, g]
            if j >= 0 and (m == 0 or j < m):
                out.append((g, j))
        return out

    def elements(self, degree: Degree) -> list[Element]:
        basis = self.basis(degree)
        return [
            frozenset(c)
            for k in range(1, len(basis) + 1)
            for c in itertools.combinations(basis, k)
        ]

    def permanent(self, degree: Degree, x: Element) -> bool:
        n, f, _ = degree
        return all(self.look(n, f, g, j)[0] == "survives" for g, j in x)

    def excluded(self, degree: Degree, x: Element) -> bool:
        """The ledger proves that x is not a permanent cycle, or cannot tell for a sum with a class that dies."""
        n, f, _ = degree
        return any(self.look(n, f, g, j)[0] == "dies" for g, j in x)

    def dies(self, degree: Degree, x: Element) -> bool:
        """Some differential on x is not zero, for a single class: a sum could be a permanent cycle."""
        n, f, _ = degree
        return len(x) == 1 and all(
            self.look(n, f, g, j)[0] == "dies" for g, j in x
        )

    def times(self, degree: Degree, x: Element, h: str) -> Element | None:
        n, f, _ = degree
        shift = {"h0": 0, "h1": 1, "h2": 3}[h]
        out: Element = frozenset()
        for g, j in x:
            text = self.products[n, f, g, h]
            if "?" in text:
                return None
            terms = set()
            for part in filter(None, text.split("+")):
                m = re.fullmatch(r"(?:tau\^(\d+)\*)?(\d+)", part)
                assert m, text
                to, power = int(m[2]), j + int(m[1] or 0)
                order = self.torsion[n + shift, f + 1, to]
                if order == 0 or power < order:
                    terms.add((to, power))
            out = out ^ frozenset(terms)
        return out

    def hits(
        self, degree: Degree
    ) -> tuple[dict[tuple[int, int], Element], bool]:
        """The span of the known targets in this degree, and whether that is all that can be hit."""
        n, f, w = degree
        rows: list[Element] = []
        complete = True
        for r in range(2, f + 1):
            for g, j in self.basis((n + 1, f - r, w)):
                status, detail, pages = self.look(n + 1, f - r, g, j)
                if status == "survives":
                    continue
                m = (
                    re.match(r"d_(\d+)\(x\) = (\S+(?: \+ \S+)*)", detail)
                    if status == "dies"
                    else None
                )
                if m is None:
                    if pages in ("", "all") or str(r) in pages.split(","):
                        complete = False
                elif int(m[1]) == r:
                    terms = set()
                    for part in m[2].rstrip(",").split(" + "):
                        name, _, power = part.rstrip(",").partition("*tau^")
                        terms.add((int(name.split(".")[2]), int(power or 0)))
                    rows.append(frozenset(terms))
        basis = span(rows)
        # A dependence gives a sum with a longer differential, which is not in the ledger.
        return basis, complete and len(basis) == len(rows)

    def lives(self, degree: Degree, x: Element) -> bool:
        """Proved: x is a permanent cycle and no sum of targets."""
        basis, complete = self.hits(degree)
        return (
            bool(x)
            and complete
            and bool(reduce(x, basis))
            and self.permanent(degree, x)
        )

    def may_live(self, degree: Degree, x: Element) -> bool:
        """The same, except that x may support a differential that is not known."""
        basis, complete = self.hits(degree)
        return (
            bool(x)
            and complete
            and bool(reduce(x, basis))
            and not self.excluded(degree, x)
        )

    def name(self, degree: Degree, x: Element) -> str:
        n, f, _ = degree
        return " + ".join(
            f"{n}.{f}.{g}" + (f"*tau^{j}" if j else "") for g, j in sorted(x)
        )


def read_maps(path: Path) -> Maps:
    with path.open() as fh:
        return {
            (
                r["map"],
                int(r["stem"]),
                int(r["filtration"]),
                int(r["index"]),
            ): number_set(r["image"])
            for r in csv.DictReader(fh)
            if "?" not in r["image"]
        }


def read_boundaries(path: Path) -> Boundaries:
    rows = defaultdict(list)
    with path.open() as fh:
        for r in csv.DictReader(fh):
            to = (
                int(r["stem"]) - 1,
                int(r["filtration"]) + int(r["page"]),
                int(r["weight"]),
            )
            for text in (r["target"], *r["target_modulo"].split("|")):
                if text not in ("-", "?"):
                    rows[to].append(number_set(text))
    return {k: span(v) for k, v in rows.items()}


class Search:
    """The two statements of the note for one factor and one group of the cofibre."""

    def __init__(
        self,
        group: Group,
        goal: Group,
        factor: str,
        maps: Maps,
        boundaries: Boundaries,
        sphere: Sphere,
    ):
        self.group, self.goal, self.factor = group, goal, factor
        self.maps, self.boundaries, self.sphere = maps, boundaries, sphere
        self.shift = FACTORS[factor][:2]
        self.h = FACTORS[factor][2]
        # The elements by filtration and leading form.
        self.classes: dict[tuple[int, Form], list[Vector]] = defaultdict(list)
        for x, key in group.at.items():
            if any(x):
                self.classes[key].append(x)

    def up(self, degree: Degree, filtrations: int = 1) -> Degree:
        n, f, w = degree
        return n + self.shift[0], f + filtrations, w + self.shift[1]

    def images(self, key: tuple[int, Form]) -> set[Vector]:
        products = {
            self.group.multiply(self.factor, a, self.goal)
            for a in self.classes[key]
        }
        return {b for b in products if b is not None}

    def hidden(self, degree: Degree, x: Element) -> bool:
        """The product of x with h_i is known, and zero or a sum of targets."""
        product = self.sphere.times(degree, x, self.h)
        return product is not None and not reduce(
            product, self.sphere.hits(self.up(degree))[0]
        )

    def inclusion(self, degree: Degree, x: Element) -> Form | None:
        """i(x) modulo boundaries, none if it is not known."""
        out: Form = frozenset()
        for g, j in x:
            if j == 0:
                value = self.maps.get(("i", degree[0], degree[1], g))
                if value is None:
                    return None
                out = out ^ value
        return reduce(out, self.boundaries.get(degree, {}))

    def projection(self, k: int, form: Form) -> tuple[Degree, Element] | None:
        """p of a class of the group of the products: generators times the power of tau that the weight asks for."""
        return project(self.goal, k, form, self.maps, self.sphere)

    def detecting(
        self, degree: Degree, images: set[Vector]
    ) -> list[tuple[Degree, Element]]:
        """The classes that may detect the product of an element that x, in this degree, detects."""
        out = []
        for k in range(
            degree[1] + 2, max(self.goal.at[b][0] for b in images) + 1
        ):
            place = self.up(degree, k - degree[1])
            forms = {self.goal.form(b, k) for b in images} - {None}
            hit = self.sphere.hits(place)[0]
            for y in dict.fromkeys(
                reduce(y, hit) for y in self.sphere.elements(place)
            ):
                if not y or self.sphere.dies(place, y):
                    continue
                value = self.inclusion(place, y)
                if value is None or value in forms:
                    out.append((place, y))
        return out

    def row(
        self,
        cell: str,
        degree: Degree,
        x: Element,
        proved: bool,
        found: list[tuple[Degree, Element]],
    ) -> Row:
        return {
            "cell": cell,
            "condition": "" if proved else "source permanent",
            "factor": self.factor,
            "stem": degree[0],
            "filtration": degree[1],
            "weight": degree[2],
            "source": self.sphere.name(degree, x),
            "target_filtrations": " ".join(
                str(k) for k in sorted({d[1] for d, _ in found})
            ),
            "candidates": len(found),
            "targets": " | ".join(self.sphere.name(*y) for y in found[:8]),
        }

    def bottom(
        self,
    ) -> Iterator[tuple[Degree, Element, list[tuple[Degree, Element]]]]:
        """The first statement: x, and what may detect its product with h."""
        for f in sorted({k for k, _ in self.classes}):
            degree = self.group.stem, f, self.group.weight
            generators = [
                (g, j) for g, j in self.sphere.basis(degree) if j == 0
            ]
            for size in range(1, len(generators) + 1):
                for c in itertools.combinations(generators, size):
                    x = frozenset(c)
                    fresh(self.sphere.out)
                    form = self.inclusion(degree, x)
                    if (
                        form is None
                        or (f, form) not in self.classes
                        or self.sphere.excluded(degree, x)
                    ):
                        continue
                    images = self.images((f, form))
                    if all(any(b) for b in images) and self.hidden(degree, x):
                        yield degree, x, self.detecting(degree, images)

    def top(self) -> list[Row]:
        out = []
        for key in sorted(self.classes, key=str):
            start = project(self.group, *key, self.maps, self.sphere)
            if (
                start is None
                or not start[1]
                or not self.sphere.may_live(*start)
                or not self.hidden(*start)
            ):
                continue
            ends = [
                self.projection(*self.goal.at[b]) if any(b) else None
                for b in self.images(key)
            ]
            known = [
                e
                for e in ends
                if e is not None and e[1] and self.sphere.lives(*e)
            ]
            if len(known) == len(ends):
                found = sorted(
                    set(known), key=lambda e: (e[0][1], self.sphere.name(*e))
                )
                out.append(
                    self.row("top", *start, self.sphere.lives(*start), found)
                )
        return out


def project(
    group: Group, k: int, form: Form, maps: Maps, sphere: Sphere
) -> tuple[Degree, Element] | None:
    n, f, w = group.stem - 1, k + 1, group.weight + 1
    out: Element = frozenset()
    for g in form:
        value = maps.get(("p", group.stem, k, g))
        if value is None:
            return None
        out = out ^ frozenset((t, sphere.weight[n, f, t] - w) for t in value)
    return (n, f, w), out


type Groups = dict[tuple[int, int], Group]


def read_groups(path: Path, boundaries: Boundaries) -> Groups:
    with path.open() as fh:
        return {
            (int(r["stem"]), int(r["weight"])): Group(r, boundaries)
            for r in csv.DictReader(fh)
        }


def searches(
    groups: Groups, maps: Maps, boundaries: Boundaries, sphere: Sphere
) -> Iterator[Search]:
    for (n, w), group in sorted(groups.items()):
        for factor, (dn, dw, _) in FACTORS.items():
            goal = groups.get((n + dn, w + dw))
            if goal is not None and (
                factor == "2" or group.products[factor] is not None
            ):
                yield Search(group, goal, factor, maps, boundaries, sphere)


def forced(
    groups: Groups, maps: Maps, boundaries: Boundaries, sphere: Sphere
) -> list[Row]:
    out = []
    for s in searches(groups, maps, boundaries, sphere):
        out += [
            s.row("bottom", d, x, sphere.permanent(d, x), found)
            for d, x, found in s.bottom()
        ]
        out += s.top()
    return out


class Homotopy:
    """Rule E: what the homotopy groups of the cofibre say about permanent cycles of the sphere."""

    def __init__(self, groups: Path, cofibre: Path) -> None:
        self.boundaries = read_boundaries(cofibre / "differentials.csv")
        self.maps = read_maps(cofibre / "maps.csv")
        self.groups = read_groups(groups, self.boundaries)
        self.sphere = Sphere()
        self.tally: Counter[str] = Counter()
        self.read: dict[Elt, Ids] = {}  # what a conclusion rests on

    def unknown(self, degree: Degree, x: Element) -> list[Elt]:
        """The summands of x that are not known to be permanent cycles."""
        n, f, _ = degree
        return [
            ((n, f, g), j)
            for g, j in x
            if not self.sphere.permanent(degree, frozenset({(g, j)}))
        ]

    def study(
        self, out: Mapping[Elt, Verdict], mortal: set[Elt]
    ) -> tuple[dict[Elt, str], dict[Elt, str]]:
        """Open classes that are not permanent cycles, and open classes that are, with the reason."""
        self.sphere.learn(out, mortal)
        self.tally.clear()
        self.read = {}
        dead: dict[Elt, str] = {}
        cycles: dict[Elt, str] = {}
        for s in searches(self.groups, self.maps, self.boundaries, self.sphere):
            for degree, x, found in s.bottom():
                left = self.unknown(degree, x)
                self.tally[
                    "permanent sources" if not left else "open sources"
                ] += 1
                if not found:
                    if not left:
                        text = f"{s.factor} on {self.sphere.name(degree, x)}: nothing detects the product"
                        if not isinstance(out, Ledger):
                            raise ArithmeticError(text)
                        g, j = min(x)
                        out.dispute(((degree[0], degree[1], g), j), text)
                    if len(left) == 1:
                        self.read[left[0]] = reads(out)
                        dead[left[0]] = (
                            f"{s.factor} times it would not be zero in the cofibre, and no class can detect that product"
                        )
                elif not left and len(found) == 1:
                    rest = self.unknown(*found[0])
                    if len(rest) == 1:
                        self.read[rest[0]] = reads(out)
                        cycles[rest[0]] = (
                            f"it detects {s.factor} times {self.sphere.name(degree, x)}"
                        )
        return dead, cycles


def main() -> None:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--groups", type=Path, required=True)
    ap.add_argument("--cofibre", type=Path, required=True)
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    boundaries = read_boundaries(args.cofibre / "differentials.csv")
    groups = read_groups(args.groups, boundaries)
    rows = forced(
        groups,
        read_maps(args.cofibre / "maps.csv"),
        boundaries,
        Sphere(args.ledger),
    )
    rows.sort(
        key=lambda r: (
            list(FACTORS).index(str(r["factor"])),
            r["stem"],
            r["filtration"],
            r["weight"],
            r["cell"],
        )
    )
    print(
        len(groups),
        "groups;",
        len(rows),
        "hidden extensions;",
        sum(not r["condition"] for r in rows),
        "forced, the others if the source is permanent",
    )
    if args.out:
        with args.out.open("w") as fh:
            writer = csv.DictWriter(fh, list(rows[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)


if __name__ == "__main__":
    main()
