"""Stage 3 of `research/stems-beyond-90.md`: from the cofibre of tau to the sphere.

    uv run python scripts/stems/cofibre_transport.py --cofibre DIR [--max-stem 112] [--out DIR]

DIR holds the three tables of stage 2 (`algnov`, folder `out/n120`): `differentials.csv`, the Adams differentials of
the cofibre of tau between named classes; `bottom-cell-full.csv`, the map i from Ext over the C-motivic Steenrod
algebra to Ext over A_C/tau; and `top-cell-full.csv`, the connecting map of the top cell the other way. Ext over
A_C with its weights and tau-torsion orders is the atlas's own `data/ext/motivic-c-large.csv.gz`.

For every F2-basis element of Ext over A_C the program decides, from those tables alone, whether the element is
forced not to be a permanent cycle of the C-motivic Adams spectral sequence, forced to be one, or open; for a forced
one it records which differentials remain possible. The differentials of the sphere are never read.

The rules are named in the output and stated in `research/tau-multiples.md` §9.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import re
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field, replace
from itertools import combinations
from pathlib import Path
from typing import Protocol

import proof_trace
from proof_trace import Ledger, Span, fresh, ids_of, note

ROOT = Path(__file__).resolve().parents[2]
TABLE = ROOT / "data/ext/motivic-c-large.csv.gz"

# A class of Ext over A_C is a cyclic F2[tau]-summand; its F2-basis elements are tau^j times its generator.
type Gen = tuple[int, int, int]  # stem, Adams filtration, index
type Elt = tuple[Gen, int]  # a generator and the power of tau
type Trideg = tuple[int, int, int]  # stem, Adams filtration, weight
# Reads a cell of one of the tables as a vector at a tridegree: None where the table says `?`.
type VecReader = Callable[[Trideg, str], int | None]


def gen_of(text: str) -> Gen:
    """`62.16.0` as a generator of Ext over A_C."""
    n, f, i = (int(x) for x in text.split("."))
    return (n, f, i)


LEDGER_COLUMNS = [
    "stem",
    "filtration",
    "index",
    "tau_power",
    "status",
    "rule",
    "detail",
    "classical",
    "rests_on",
    "open_pages",
]

# What a verdict rests on, by the rule that reached it. `ext` is the atlas's own Ext over A_C
# (`data/ext/motivic-c-large.csv.gz`); `algnov` is the cofibre's differentials and permanence from the
# algebraic Novikov computation; `maps` are the two cell maps. The published charts are not an input to the
# ledger at all -- `scripts/stems/cofibre_published.py` is a separate program -- so no line here says `published`.
#
# This matters for one question in particular: `data/ext/stem-bounds-2.json` is itself built from the same
# algnov data, so a line resting on `algnov` is **not** independent of that bound, and agreement between the
# two is not confirmation. A rule that reads the verdicts on other classes (`FROM_VERDICTS`) rests on their inputs
# too: the ledger takes them from the proof tree (`proof_trace.inputs`), and `replay_proofs.py` checks that no premise is missing there.
RULE_RESTS_ON = {
    "Z": "ext",
    "B1": "ext+algnov+maps",
    "B1!": "ext+algnov+maps",
    "B1*": "ext+algnov+maps",
    "B2": "ext+algnov+maps",
    "T0": "ext+algnov+maps",
    "T1": "ext+algnov+maps",
    "T1-": "ext+algnov+maps",
    "T3": "ext+algnov+maps",
    "L": "ext+algnov+maps",
    "tau": "ext+algnov+maps",
    "H": "ext+algnov+maps",
    "D": "ext+algnov+maps",
    # `--classical` brings in the published d_2, products and charts of Ext that `ext_pages.py` uses, and tmf if it did
    "C": "ext+algnov+maps+classical",
    "E": "ext+algnov+maps+groups",
    "K": "ext+algnov+maps",
}
# The rules of `complex_transport.py` that may speak together; the verdict names them all, as in MP. Rule F is called O where it uses the
# published theorems on the order of theta_j (`duality_transport.ORDERS`).
TOGETHER = {
    "F": ("complexes", "products"),
    "M": ("complexes",),
    "O": ("complexes", "products", "orders"),
    "P": ("products",),
}
LATER_INPUTS = (
    "complexes",
    "products",
    "groups",
    "orders",
    "d2",
    "mmf",
    "tmf",
)
for size in range(1, len(TOGETHER) + 1):
    for names in combinations(sorted(TOGETHER), size):
        used_by = {x for name in names for x in TOGETHER[name]}
        RULE_RESTS_ON["".join(names)] = "+".join(
            ["ext+algnov+maps", *(x for x in LATER_INPUTS if x in used_by)]
        )


FROM_VERDICTS = {
    "L",
    "tau",
    "H",
    "D",
    "E",
    "K",
    *(r for r in RULE_RESTS_ON if set(r) <= set(TOGETHER)),
}


INPUTS = [*RULE_RESTS_ON["C"].split("+"), *LATER_INPUTS]


def inputs_of_rule(rule: str) -> list[str]:
    return RULE_RESTS_ON.get(rule, "ext+algnov+maps").split("+")


def rests_on(v: Verdict, inputs: Iterable[str]) -> str:
    """The inputs in the proof tree of a verdict, in a fixed order; empty where nothing is concluded."""
    return (
        "" if v.status == "open" else "+".join(sorted(inputs, key=INPUTS.index))
    )


# h_0, h_1, h_2, h_3 are permanent cycles; (stem, weight) of each.
PERMANENT_H = {0: (0, 0), 1: (1, 1), 2: (3, 2), 3: (7, 4)}


def bits(x: int) -> Iterator[int]:
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


class Space:
    """A subspace of F2^n in echelon form, by leading bit."""

    def __init__(self) -> None:
        self.rows: dict[int, int] = {}

    def reduce(self, v: int) -> int:
        while v:
            lead = v.bit_length() - 1
            if lead not in self.rows:
                return v
            v ^= self.rows[lead]
        return 0

    def add(self, v: int) -> bool:
        v = self.reduce(v)
        if not v:
            return False
        self.rows[v.bit_length() - 1] = v
        return True

    def __contains__(self, v: int) -> bool:
        return self.reduce(v) == 0

    def __len__(self) -> int:
        return len(self.rows)


@dataclass
class Ext:
    """Ext over A_C: the generators, their weights and tau-torsion orders, and the basis of each tridegree."""

    weight: dict[Gen, int] = field(default_factory=dict)
    torsion: dict[Gen, int | None] = field(default_factory=dict)
    # the F2-basis of each tridegree, as a list of (generator, power of tau)
    basis: dict[Trideg, list[Elt]] = field(
        default_factory=lambda: defaultdict(list)
    )
    index: dict[Elt, tuple[Trideg, int]] = field(default_factory=dict)
    products: dict[tuple[int, Gen], list[tuple[Gen, int]]] = field(
        default_factory=dict
    )

    by_bidegree: dict[tuple[int, int], list[Gen]] = field(
        default_factory=lambda: defaultdict(list)
    )

    def dim(self, t: Trideg) -> int:
        """How many basis elements are *listed*. A free tower is listed only as far as `read_ext` goes, so this
        is a count of the model, not of Ext; every decision uses `nonzero` and `has_tau_multiple` instead."""
        return len(self.basis.get(t, ()))

    def elements(self, deg: Trideg) -> Iterator[Elt]:
        """Every basis element of Ext at `deg`, computed from the generators and not from the listed basis."""
        n, f, w = deg
        for g in self.by_bidegree.get((n, f), ()):
            j = self.weight[g] - w
            if j < 0:
                continue
            t = self.torsion[g]
            if t is None or j < t:
                yield (g, j)

    def nonzero(self, deg: Trideg) -> bool:
        return any(True for _ in self.elements(deg))

    def has_tau_multiple(self, deg: Trideg) -> bool:
        """Is tau * Ext nonzero at `deg`? That subgroup is exactly ker i."""
        return any(j for _, j in self.elements(deg))

    def vector_at(self, deg: Trideg, cell: str) -> int | None:
        """A sum of this tridegree's own basis elements, written as job A's tables write it: `tau^2*3+5`."""
        if cell in ("?", ""):
            return None
        if cell == "-":
            return 0
        out = 0
        for term in cell.replace(" ", "+").split("+"):
            if not term:
                continue
            power, _, idx = term.rpartition("*")
            j = 0
            if power:
                j = 1 if power == "tau" else int(power.removeprefix("tau^"))
            e: Elt = ((deg[0], deg[1], int(idx)), j)
            if e not in self.index or self.index[e][0] != deg:
                return None
            out ^= 1 << self.index[e][1]
        return out

    def vector(self, elts: Iterable[Elt]) -> tuple[Trideg | None, int]:
        """The tridegree and the bit vector of a sum of basis elements, all of which must share a tridegree."""
        v, deg = 0, None
        for e in elts:
            d, i = self.index[e]
            if deg is not None and d != deg:
                raise ValueError(f"mixed tridegrees {deg} and {d}")
            deg, v = d, v ^ (1 << i)
        return deg, v


def parse_terms(cell: str) -> list[str]:
    """`a + b` as a list; the empty cell and `0` give nothing."""
    cell = cell.strip()
    if not cell or cell == "0":
        return []
    return [t.strip() for t in cell.split("+") if t.strip()]


def read_ext(path: Path, max_stem: int, max_filtration: int) -> Ext:
    ext = Ext()
    rows = []
    with gzip.open(path, "rt") as fh:
        for r in csv.DictReader(fh):
            n, f = int(r["stem"]), int(r["filtration"])
            if n > max_stem + 1 or f > max_filtration:
                continue
            rows.append(r)
    for r in rows:
        g: Gen = (int(r["stem"]), int(r["filtration"]), int(r["index"]))
        w = int(r["weight"])
        t = int(r["tau_torsion"]) if r["tau_torsion"] else None
        ext.weight[g], ext.torsion[g] = w, t
        ext.by_bidegree[g[0], g[1]].append(g)
        # tau^j g for 0 <= j < t, or for every j that stays inside the recorded weights when free.
        top = t if t is not None else w - min_weight(rows, g[0], g[1]) + 1
        for j in range(max(top, 1)):
            ext.basis[g[0], g[1], w - j].append((g, j))
    for deg, elts in ext.basis.items():
        elts.sort()
        for i, e in enumerate(elts):
            ext.index[e] = (deg, i)
    read_products(rows, ext)
    return ext


_MIN_W: dict[tuple[int, int], int] = {}


def min_weight(rows: list[dict[str, str]], n: int, f: int) -> int:
    """The least weight of a generator in the bidegree, which bounds how far a free tower is listed."""
    if not _MIN_W:
        for r in rows:
            k = (int(r["stem"]), int(r["filtration"]))
            w = int(r["weight"])
            _MIN_W[k] = min(_MIN_W.get(k, w), w)
    return _MIN_W.get((n, f), 0)


def read_products(rows: list[dict[str, str]], ext: Ext) -> None:
    """The products by h_0 to h_3, as `tau^p * index` sums, for the Leibniz rule.

    An empty cell is a zero product, `?` one that was not computed. The cell `0` is the generator with index 0, not zero.
    """
    for r in rows:
        g: Gen = (int(r["stem"]), int(r["filtration"]), int(r["index"]))
        for i, (dn, _dw) in PERMANENT_H.items():
            cell = r.get(f"h{i}", "")
            if cell == "?":
                continue
            terms: list[tuple[Gen, int]] = []
            ok = True
            for term in filter(None, cell.split("+")):
                m = re.fullmatch(r"(?:tau\^(\d+)\*)?(\d+)", term)
                if not m:
                    ok = False
                    break
                p = int(m.group(1) or 0)
                terms.append(((g[0] + dn, g[1] + 1, int(m.group(2))), p))
            if ok:
                ext.products[i, g] = terms


@dataclass
class Cofibre:
    """Ext over A_C/tau with its Adams differentials, and the two cell maps."""

    basis: dict[Trideg, list[str]] = field(
        default_factory=lambda: defaultdict(list)
    )
    index: dict[str, tuple[Trideg, int]] = field(default_factory=dict)
    # page -> tridegree -> list of (source vector, target vector, target tridegree)
    diff: dict[int, dict[Trideg, list[tuple[int, int, Trideg]]]] = field(
        default_factory=lambda: defaultdict(lambda: defaultdict(list))
    )
    permanent: dict[Trideg, Space] = field(
        default_factory=lambda: defaultdict(Space)
    )
    # the span of the targets of every d_q with q < r that lands in a tridegree
    boundary: dict[int, dict[Trideg, Space]] = field(
        default_factory=lambda: defaultdict(lambda: defaultdict(Space))
    )
    # per tridegree the first page with a differential into it that the table does not name (`?`)
    unnamed: dict[Trideg, int] = field(default_factory=dict)
    # the classes known to be cycles only up to some page: tridegree -> that page
    cycles_through: dict[Trideg, int] = field(default_factory=dict)
    top_page: int = 2
    # The tridegrees whose classes are *proved* permanent cycles: every bidegree a d_r could reach has E_2 = 0,
    # and they all lie inside the computed region. A row marked r = 0 in the table says only that no differential
    # was found up to the last page computed (14), which is weaker; rules T0 and B2 need the proof.
    proved: set[Trideg] = field(default_factory=set)
    # Where only some classes of a tridegree are proved permanent cycles: their span.
    proved_span: dict[Trideg, Space] = field(
        default_factory=lambda: defaultdict(Space)
    )
    e2: dict[Trideg, int] = field(default_factory=dict)
    e2_filtration_range: int = 40
    vec: VecReader | None = None

    def dim(self, t: Trideg) -> int:
        return len(self.basis.get(t, ()))

    def may_be_hit(self, tgt: Trideg, page: int) -> Space:
        """A space that contains every target, in this tridegree, of a differential shorter than `page`.

        It is the whole group where the table does not say: after a differential with an unnamed target, and after a
        differential longer than the table goes, from a class not proved permanent. Reading those as "nothing is hit"
        gave a wrong page at (111,48).
        """
        n, f, w = tgt
        if self.unnamed.get(tgt, page) < page or any(
            self.cycles_through.get((n + 1, f - q, w), q) < q
            for q in range(2, page)
        ):
            whole = Space()
            for i in range(max(self.dim(tgt), 1)):
                whole.add(1 << i)
            return whole
        return self.boundary[min(page, self.top_page + 1)].get(tgt) or Space()

    def vector(self, names: Iterable[str]) -> tuple[Trideg | None, int]:
        v, deg = 0, None
        for name in names:
            d, i = self.index[name]
            if deg is not None and d != deg:
                raise ValueError(f"mixed tridegrees {deg} and {d}")
            deg, v = d, v ^ (1 << i)
        return deg, v


def collect_boundaries(co: Cofibre) -> None:
    """boundary[r] is spanned by the targets of the differentials shorter than r.

    They are complete up to the last page of the table; `Cofibre.may_be_hit` answers for every page.
    """
    for page in sorted(co.diff):
        for items in co.diff[page].values():
            for _, tgt, tgt_deg in items:
                for later in range(page + 1, co.top_page + 2):
                    if tgt:
                        co.boundary[later][tgt_deg].add(tgt)


def read_cofibre(folder: Path, max_stem: int) -> Cofibre:
    co = Cofibre()
    read_e2(folder, co, max_stem)
    seen: dict[Trideg, set[str]] = defaultdict(set)
    rows = []
    for r in csv.DictReader((folder / "differentials.csv").open()):
        n = int(r["stem"])
        if n > max_stem + 1:
            continue
        rows.append(r)
        deg = (n, int(r["f"]), int(r["weight"]))
        seen[deg].update(parse_terms(r["source"]))
    # The target of a d_r lies one stem down and r filtrations up, at the same weight.
    for r in rows:
        page = int(r["r"])
        if page:
            n, f, w = int(r["stem"]), int(r["f"]), int(r["weight"])
            seen[n - 1, f + page, w].update(parse_terms(r["target"]))
    for deg, names in seen.items():
        co.basis[deg] = sorted(names)
        for i, name in enumerate(co.basis[deg]):
            co.index[name] = (deg, i)
    for r in rows:
        page = int(r["r"])
        src_deg, src = co.vector(parse_terms(r["source"]))
        if src_deg is None:
            continue
        if page == 0:
            co.permanent[src_deg].add(src)
            continue
        n, f, w = src_deg
        tgt_deg = (n - 1, f + page, w)
        _, tgt = co.vector(parse_terms(r["target"]))
        co.diff[page][src_deg].append((src, tgt, tgt_deg))
        co.top_page = max(co.top_page, page)
    collect_boundaries(co)
    return co


def read_cofibre_tables(tables: Path, cofibre: Path, max_stem: int) -> Cofibre:
    """The same Cofibre, built from job A's table format (version 1) and job B's table in that basis.

    Here a class is an index, not a monomial, and `permanent.csv` carries `zero_through`, so permanence is read
    off rather than proved from E_2. The two readers are independent: running both and diffing the ledgers is
    the cross-check under "Checks" in `research/tau-multiples.md` §9.
    """
    co = Cofibre()
    for r in gz_rows(tables / "cofiber.csv.gz"):
        n, f, w = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        if n > max_stem + 1:
            continue
        co.basis[n, f, w].append(r["index"])
    for deg, names in co.basis.items():
        for i, name in enumerate(names):
            co.index[f"{deg[0]}.{deg[1]}.{deg[2]}.{name}"] = (deg, i)

    def vec(deg: Trideg, cell: str) -> int | None:
        """A sum of indices at `deg` as a bit vector; None for `?`, 0 for `-`."""
        if cell == "?" or cell == "":
            return None
        if cell == "-":
            return 0
        out = 0
        for term in cell.split("+"):
            key = f"{deg[0]}.{deg[1]}.{deg[2]}.{term.strip()}"
            if key not in co.index:
                return None
            out ^= 1 << co.index[key][1]
        return out

    co.vec = vec
    read_tables_differentials(cofibre, co, max_stem, vec)
    collect_boundaries(co)
    return co


def read_cofibre_new(folder: Path, max_stem: int) -> Cofibre:
    """Job B's own folder (`out/ctau-stem112`), which carries the basis, the differentials and both maps.

    The basis is the indices of `degrees.csv`; permanence is read from `zero_through` (`all` is proved, by the
    three rules at the top of `algnov`'s `scripts/cmot_basis.py`, reviewed in REPORT.md §12).
    """
    co = Cofibre()
    # The index counts within (stem, filtration) across all weights, as on the sphere, so it cannot be derived
    # from the dimension of one tridegree. `maps.csv` carries one p row per class, which gives the basis exactly.
    for deg, idx in cofibre_basis_from_maps(folder, max_stem).items():
        co.basis[deg] = [str(i) for i in sorted(idx)]
    for deg, names in co.basis.items():
        for i, name in enumerate(names):
            co.index[f"{deg[0]}.{deg[1]}.{deg[2]}.{name}"] = (deg, i)

    def vec(deg: Trideg, cell: str) -> int | None:
        if cell in ("?", ""):
            return None
        if cell == "-":
            return 0
        out = 0
        for term in cell.replace(" ", "+").split("+"):
            if not term:
                continue
            key = f"{deg[0]}.{deg[1]}.{deg[2]}.{term.strip()}"
            if key not in co.index:
                return None
            out ^= 1 << co.index[key][1]
        return out

    co.vec = vec
    read_tables_differentials(folder, co, max_stem, vec)
    collect_boundaries(co)
    return co


def cofibre_basis_from_maps(
    folder: Path, max_stem: int
) -> dict[Trideg, set[int]]:
    """Which indices exist in each tridegree, from the one p row per class of `maps.csv`."""
    found: dict[Trideg, set[int]] = defaultdict(set)
    for r in csv.DictReader((folder / "maps.csv").open()):
        if r["map"] != "p":
            continue
        n, f, w = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        if n <= max_stem + 1:
            found[n, f, w].add(int(r["index"]))
    return found


def read_maps_new(folder: Path, ext: Ext, co: Cofibre, max_stem: int) -> Maps:
    """i and p from job B's `maps.csv`, in the basis of `read_cofibre_new`."""
    maps = Maps()
    vec = co.vec
    assert vec is not None
    for r in csv.DictReader((folder / "maps.csv").open()):
        n, f, w = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        if n > max_stem + 1:
            continue
        if r["map"] == "i":
            g: Gen = (n, f, int(r["index"]))
            v = vec((n, f, w), r["image"])
            if v is None:
                maps.undetermined_bottom.add(g)
            else:
                maps.bottom[g] = ((n, f, w), v)
        else:
            name = f"{n}.{f}.{w}.{r['index']}"
            deg = (n - 1, f + 1, w + 1)
            v = ext.vector_at(deg, r["image"])
            if v is None:
                maps.undetermined_top.add(name)
            elif v:
                maps.top[name] = (deg, v)
    return maps


def read_tables_differentials(
    cofibre: Path, co: Cofibre, max_stem: int, vec: VecReader
) -> None:
    """The differentials and the permanent cycles of job B's table in job A's basis."""
    for r in csv.DictReader((cofibre / "differentials.csv").open()):
        n, f, w = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        if n > max_stem + 1:
            continue
        page = int(r["page"])
        deg, tgt_deg = (n, f, w), (n - 1, f + page, w)
        src, tgt = vec(deg, r["source"]), vec(tgt_deg, r["target"])
        if src is None or tgt is None:
            co.unnamed[tgt_deg] = min(page, co.unnamed.get(tgt_deg, page))
            continue
        co.diff[page][deg].append((src, tgt, tgt_deg))
        co.top_page = max(co.top_page, page)
    for r in csv.DictReader((cofibre / "permanent.csv").open()):
        n, f, w = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        if n > max_stem + 1:
            continue
        deg = (n, f, w)
        v = vec(deg, r["class"])
        if v is None or not v:
            continue
        co.permanent[deg].add(v)
        # `all` means no longer differential is possible; `14` only that none was found to the last page. One
        # tridegree can hold both, so the proof belongs to the class and not to the tridegree.
        if r["zero_through"] == "all":
            co.proved_span[deg].add(v)
        else:
            co.cycles_through[deg] = min(
                int(r["zero_through"]), co.cycles_through.get(deg, 10**6)
            )
    # Where the table is not complete, a class without a row may have a differential on any page.
    for r in csv.DictReader((cofibre / "degrees.csv").open()):
        deg = (int(r["stem"]), int(r["filtration"]), int(r["weight"]))
        if deg[0] <= max_stem + 1 and r["differentials"] not in (
            "complete",
            "h1",
        ):
            co.cycles_through[deg] = 1
    co.proved |= co.proved_span.keys() - co.cycles_through.keys()


def gz_rows(path: Path) -> Iterator[dict[str, str]]:
    with gzip.open(path, "rt") as fh:
        yield from csv.DictReader(fh)


def read_maps_tables(
    tables: Path, ext: Ext, co: Cofibre, max_stem: int
) -> Maps:
    """i and p from job A's `map-i.csv.gz` and `map-p.csv.gz`, in the same basis as `read_cofibre_tables`."""
    maps = Maps()
    vec = co.vec
    assert vec is not None
    for r in gz_rows(tables / "map-i.csv.gz"):
        n, f, w = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        if n > max_stem + 1:
            continue
        g: Gen = (n, f, int(r["index"]))
        v = vec((n, f, w), r["image"])
        if v is None:
            maps.undetermined_bottom.add(g)
        else:
            maps.bottom[g] = ((n, f, w), v)
    for r in gz_rows(tables / "map-p.csv.gz"):
        n, f, w = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        if n > max_stem + 1:
            continue
        name = f"{n}.{f}.{w}.{r['index']}"
        # p lands one stem down, one filtration and one weight up, on the sphere.
        deg = (n - 1, f + 1, w + 1)
        v = ext.vector_at(deg, r["image"])
        if v is None:
            maps.undetermined_top.add(name)
        elif v:
            maps.top[name] = (deg, v)
    return maps


def read_e2(folder: Path, co: Cofibre, max_stem: int) -> None:
    """The E_2 dimensions of the cofibre, and from them the tridegrees that are proved permanent.

    `table.csv` lists only the nonzero bidegrees, over a region (Adams-Novikov filtration 2w - n <= 40) much
    larger than the one in which differentials were computed, which is what makes the proof possible.
    """
    path = folder / "table.csv"
    if not path.exists():
        return
    top_filtration: dict[int, int] = defaultdict(int)
    for r in csv.DictReader(path.open()):
        n, f, w = int(r["stem"]), int(r["f"]), int(r["weight"])
        if n > max_stem + 1:
            continue
        co.e2[n, f, w] = int(r["e2"])
        top_filtration[n] = max(top_filtration[n], f)
    for deg in co.e2:
        n, f, w = deg
        # Outside the computed region nothing can be concluded about the targets.
        if 2 * w - (n - 1) > co.e2_filtration_range:
            continue
        if all(
            co.e2.get((n - 1, f + r, w), 0) == 0
            for r in range(2, top_filtration[n - 1] - f + 2)
        ):
            co.proved.add(deg)


def proved_permanent(co: Cofibre, deg: Trideg, v: int) -> bool:
    """Is `v` a permanent cycle for a reason, rather than only up to the last page computed?"""
    if deg in co.proved:
        return is_permanent(co, deg, v)
    return deg in co.proved_span and v in co.proved_span[deg]


@dataclass
class Maps:
    """i on the generators of Ext over A_C, and the connecting map of the top cell back."""

    bottom: dict[Gen, tuple[Trideg, int]] = field(default_factory=dict)
    top: dict[str, tuple[Trideg, int]] = field(default_factory=dict)
    undetermined_bottom: set[Gen] = field(default_factory=set)
    undetermined_top: set[str] = field(default_factory=set)


def read_maps(folder: Path, ext: Ext, co: Cofibre, max_stem: int) -> Maps:
    maps = Maps()
    for r in csv.DictReader((folder / "bottom-cell-full.csv").open()):
        if int(r["stem"]) > max_stem + 1:
            continue
        g = gen_of(r["class"])
        if g not in ext.weight:
            continue
        if r["choices"] != "1":
            maps.undetermined_bottom.add(g)
            continue
        names = [n for n in parse_terms(r["image"]) if n in co.index]
        if len(names) != len(parse_terms(r["image"])):
            maps.undetermined_bottom.add(g)
            continue
        deg, v = co.vector(names)
        if deg is not None:
            maps.bottom[g] = (deg, v)
    for r in csv.DictReader((folder / "top-cell-full.csv").open()):
        if int(r["stem"]) > max_stem + 1:
            continue
        name = r["class"].strip()
        if name not in co.index:
            continue
        if r["choices"] != "1":
            maps.undetermined_top.add(name)
            continue
        # The image is named by the generator g of a tau^t-torsion summand and means tau^(t-1) g.
        elts: list[Elt] = []
        ok = True
        for term in parse_terms(r["image"]):
            g = gen_of(term)
            t = ext.torsion.get(g)
            if g not in ext.weight or t is None:
                ok = False
                break
            elts.append((g, t - 1))
        if not ok:
            maps.undetermined_top.add(name)
            continue
        if not elts:
            maps.top[name] = ((0, 0, 0), 0)  # the zero map
            continue
        deg, v = ext.vector(elts)
        if deg is not None:
            maps.top[name] = (deg, v)
    return maps


@dataclass
class Verdict:
    status: str  # "dies", "survives" or "open"
    rule: str  # "C+P": rule C proves the death, rule P which differential it is
    detail: str = ""
    pages: str = ""  # for an open class: the pages on which a differential is still possible
    # for a d_r with r > 2: no shorter differential hits a tau-multiple of the target, so it is not zero classically
    lasts: bool = False


class Rules:
    """The rules of the bottom cell, sharing the look-ups they all need.

    Every predicate here is computed from the generators of Ext and from the cofibre's tables, never from how far
    `read_ext` happened to list a free tower: an absence in the model must not be read as a mathematical zero.
    """

    def __init__(self, ext: Ext, co: Cofibre, maps: Maps) -> None:
        self.ext, self.co, self.maps = ext, co, maps
        self.names: dict[Trideg, list[tuple[int, str]]] = defaultdict(list)
        for name, (deg, i) in co.index.items():
            self.names[deg].append((i, name))

    def i_of(self, e: Elt) -> tuple[Trideg, int] | None:
        """i(tau^j g): the recorded image for j = 0 and zero for j > 0, since ker i = tau Ext."""
        g, j = e
        return None if j else self.maps.bottom.get(g)

    def target_in_ker_i(self, tgt: Trideg, page: int) -> bool:
        """Is there a nonzero y in Ext at `tgt` whose image i(y) is zero on the cofibre's page `page`?"""
        # tau-multiples lie in ker i and are always allowed. Asked first: a free tower reaches every lower
        # weight, whether or not the basis was listed that far.
        if self.ext.has_tau_multiple(tgt):
            return True
        if not self.ext.nonzero(tgt):
            return False
        boundary = self.co.may_be_hit(tgt, page)
        if not len(boundary):
            return False
        # The question is about the span of the images, not about each basis element: at (90,22,50) neither image is
        # a boundary and their sum is. A nonzero sum is found as an image that adds nothing to the boundaries and
        # the images before it. An image that is not known may lie anywhere, so it counts as in ker i.
        span = Space()
        for row in boundary.rows.values():
            span.add(row)
        for e in self.ext.basis.get(tgt, ()):
            img = self.i_of(e)
            if img is None or not span.add(img[1]):
                return True
        return False

    def shorter_is_impossible(self, src: Trideg, page: int) -> bool:
        """No d_q with 2 <= q < page can be nonzero on a class whose image under i is a d_page source."""
        n, f, w = src
        return all(
            not self.target_in_ker_i((n - 1, f + q, w), q)
            for q in range(2, page)
        )

    def no_target_at_all(self, deg: Trideg, page_limit: int) -> bool:
        """Is every bidegree a differential out of `deg` could reach free of a class in ker i?"""
        n, f, w = deg
        return all(
            not self.target_in_ker_i((n - 1, f + q, w), q)
            for q in range(2, page_limit)
        )

    def verdict(self, e: Elt, deg: Trideg) -> Verdict:
        """Rules B1, B1*, B1!, B2, B2- and Z, all from naturality under the bottom cell i."""
        ext, co = self.ext, self.co
        n, f, w = deg
        img = self.i_of(e)
        if img is None:
            if e[1] == 0 and e[0] not in self.maps.bottom:
                return Verdict(
                    "open", "no input", "the bottom cell is not known here"
                )
            if ext_has_no_target(ext, deg, co.top_page):
                return Verdict(
                    "survives", "Z", "no bidegree a d_r could reach is nonzero"
                )
            return Verdict("open", "-", "")

        cdeg, cv = img
        found = source_page(co, cdeg, cv)
        if found is not None:
            page, ctarget = found
            detail = f"i(x) supports d_{page} of the cofibre"
            if not self.shorter_is_impossible(cdeg, page):
                return Verdict(
                    "dies", "B1", f"{detail}, so some d_r with r <= {page}"
                )
            tgt = (n - 1, f + page, w)
            unique = (
                None
                if ext.has_tau_multiple(tgt)
                else unique_preimage(ext, co, tgt, page, ctarget, self.i_of)
            )
            if unique is not None:
                return Verdict(
                    "dies", "B1!", f"d_{page}(x) = {describe(ext, tgt, unique)}"
                )
            return Verdict("dies", "B1*", f"{detail}, d_{page} and no shorter")

        if is_permanent(co, cdeg, cv):
            if not proved_permanent(co, cdeg, cv):
                return Verdict(
                    "open",
                    "B2?",
                    "i(x) has no differential up to the last page computed, which does not prove it permanent",
                )
            if self.no_target_at_all(deg, max(n + 2, co.top_page + 2)):
                return Verdict(
                    "survives",
                    "B2",
                    "i(x) is a permanent cycle and no target is in ker i",
                )
            return Verdict(
                "open",
                "B2-",
                "i(x) is a permanent cycle, so every target is divisible by tau "
                "or a boundary of the cofibre",
            )

        if ext_has_no_target(ext, deg, co.top_page):
            return Verdict(
                "survives", "Z", "no bidegree a d_r could reach is nonzero"
            )
        return Verdict("open", "-", "")


TOP_CELL_TALLY: dict[str, int] = {}
HIDDEN_TALLY: dict[str, int] = {}
TARGET_TALLY: dict[str, int] = {}


type Known = tuple[int, Trideg, int]  # page, tridegree of the target, target


class HiddenTau:
    """Rule H: the differentials on tau-multiples, from differentials with a tau-torsion target.

    Let d_r(x) = y in the sphere, y != 0 an exact class of Ext with tau y = 0. Then y = p(z) for a class z of the
    cofibre, p its top cell. If z survives to E_s of the cofibre and d_s(z) = i(w), and nothing but w can be
    meant (no other class at that tridegree has the image d_s(z) modulo the targets of shorter differentials, and
    before page s zero was the only class with image zero), then

        d_(r+s-1)(tau x) = w,

    where tau x may have to be changed by a permanent cycle, which changes no differential. The proof is in
    `research/tau-multiples.md`. Example: d_2(e0 g) = h1^2 e0^2 gives d_3(tau e0 g) = c0 d0^2, and that gives
    d_4(tau^2 e0 g) = P d0^2.

    For tau^m y = 0 the rule is applied to tau^(m-1) x. The conclusion is a death only if w is not zero on its page,
    which `not_hit` proves from what is known of the possible sources; else nothing is recorded.
    """

    def __init__(
        self, rules: Rules, out: dict[Elt, Verdict], max_stem: int
    ) -> None:
        self.ext, self.co, self.maps = rules.ext, rules.co, rules.maps
        self.out, self.max_stem = out, max_stem
        self.known: dict[Elt, Known] = {}
        for e, v in out.items():
            found = (
                parse_differential(self.ext, v) if v.status == "dies" else None
            )
            if found is not None:
                self.known[e] = found
        self.derived: dict[Elt, tuple[Known, Elt]] = {}
        self.names = rules.names

    def tau(self, deg: Trideg, v: int, k: int) -> tuple[Trideg, int]:
        """tau^k v."""
        out = 0
        self.complete((deg[0], deg[1], deg[2] - k))
        for i in bits(v):
            g, j = self.ext.basis[deg][i]
            order = self.ext.torsion[g]
            if order is not None and j + k >= order:
                continue
            out ^= 1 << self.ext.index[g, j + k][1]
        return (deg[0], deg[1], deg[2] - k), out

    def order(self, deg: Trideg, v: int) -> int | None:
        """The least m with tau^m v = 0, None if there is none."""
        out = 0
        for i in bits(v):
            g, j = self.ext.basis[deg][i]
            order = self.ext.torsion[g]
            if order is None:
                return None
            out = max(out, order - j)
        return out

    def complete(self, deg: Trideg) -> None:
        """List every class at `deg`: `read_ext` lists a free tower only as far as another class of its bidegree
        reaches. New classes go to the end, so the vectors that exist stay as they are."""
        for e in self.ext.elements(deg):
            if e not in self.ext.index:
                self.ext.index[e] = (deg, len(self.ext.basis[deg]))
                self.ext.basis[deg].append(e)

    def lift(self, sdeg: Trideg, v: int) -> tuple[Trideg, int] | None:
        """The class z of the cofibre with p(z) = v whose first differential is latest."""
        cdeg = (sdeg[0] + 1, sdeg[1] - 1, sdeg[2] - 1)
        cols = []
        for _, name in sorted(self.names.get(cdeg, ())):
            if name in self.maps.undetermined_top:
                return None
            cols.append(self.maps.top[name][1] if name in self.maps.top else 0)
        lifts = solve_f2(cols, v)
        if not lifts:
            return None

        def page(z: int) -> int:
            found = source_page(self.co, cdeg, z)
            return found[0] if found else 10**6

        return cdeg, max(lifts, key=page)

    def preimages(
        self, deg: Trideg, s: int, value: int
    ) -> tuple[int, bool] | None:
        """A class w with i(w) = `value` modulo the targets of d_q with q < s, and whether it is the only one."""
        self.complete(deg)
        shorter = self.co.may_be_hit(deg, s)
        pivots: dict[int, tuple[int, int]] = {}
        only = True
        for i, (g, j) in enumerate(self.ext.basis.get(deg, ())):
            if not j and g not in self.maps.bottom:
                return None
            image = 0 if j else shorter.reduce(self.maps.bottom[g][1])
            x = 1 << i
            while image and image.bit_length() in pivots:
                a = pivots[image.bit_length()]
                image, x = image ^ a[0], x ^ a[1]
            if image:
                pivots[image.bit_length()] = (image, x)
            else:
                only = False
        value, w = shorter.reduce(value), 0
        while value and value.bit_length() in pivots:
            a = pivots[value.bit_length()]
            value, w = value ^ a[0], w ^ a[1]
        if value:
            raise ArithmeticError(
                f"rule H: a differential of the cofibre into {deg} is not in the image of i"
            )
        return w, only

    def step(self, e: Elt, d: Known) -> tuple[Elt, Known] | None:
        r, deg, y = d
        m = self.order(deg, y)
        if m is None:
            return None
        last, target = self.tau(deg, y, m - 1), (e[0], e[1] + m)
        order = self.ext.torsion[e[0]]
        if order is not None and target[1] >= order:
            return None  # tau^m x = 0
        self.complete((e[0][0], e[0][1], self.ext.weight[e[0]] - target[1]))
        lifted = self.lift(*last)
        if lifted is None:
            return None
        n, f, w = last[0]
        found = source_page(self.co, *lifted)
        if found is None:
            return None
        page, value = found
        for s in range(2, page):
            got = self.preimages((n, f - 1 + s, w - 1), s, 0)
            if got is None or not got[1]:
                return None
        tgt = (n, f - 1 + page, w - 1)
        got = self.preimages(tgt, page, value)
        if got is None or not got[1]:
            return None
        return target, (r + page - 1, tgt, got[0])

    def before(self, e: Elt, page: int) -> tuple[int, int] | None:
        """The differential of e on a page < `page`: (0, 0) if there is none, None if that is not known."""
        if e in self.known:
            r, _, target = self.known[e]
            note(self.out, e)
            return (r, target) if r < page else (0, 0)
        old = self.out.get(e, Verdict("open", "-"))
        if old.status == "survives":
            note(self.out, e)
            return 0, 0
        if e in self.derived and self.derived[e][0][0] >= page:
            self.cite(e)
            return 0, 0
        if (
            old.status == "open"
            and old.pages not in ("", "all")
            and min(map(int, old.pages.split(","))) >= page
        ):
            note(self.out, e)
            return 0, 0
        g, j = e
        if not j:
            return None
        below = self.before((g, j - 1), page)
        if below == (0, 0):
            return 0, 0  # d_q is linear over tau
        if below is not None and page == 3:
            v = self.tau_of_known((g, j - 1))
            return None if v is None else (2 if v else 0, v)
        return None

    def cite(self, e: Elt) -> None:
        """Note the known differential from which rule H has derived the one on e."""
        while e in self.derived:
            e = self.derived[e][1]
        note(self.out, e)

    def tau_of_known(self, e: Elt) -> int | None:
        """tau d_2(e), where e is a multiple of a generator whose d_2 is known."""
        g, j = e
        if (g, 0) not in self.known:
            return None
        _, deg, y = self.known[g, 0]
        note(self.out, (g, 0))
        return self.tau(deg, y, j + 1)[1]

    def not_hit(self, d: Known) -> bool:
        """Is the target certainly no target of a shorter differential?"""
        page, (n, f, w), v = d
        span = Space()
        for q in range(2, page):
            src = (n + 1, f - q, w)
            if src[1] < 0 or not self.ext.nonzero(src):
                continue
            self.complete(src)
            gone = 0
            for e in self.ext.basis[src]:
                got = self.before(e, q + 1)
                if got is None:
                    return False
                if got[0] == q:
                    span.add(got[1])
                gone += 0 < got[0] < q
            if gone > 1:
                return False  # a sum of two of them may live longer than both
        return v not in span

    def lasts(self, d: Known) -> bool:
        """Is tau^k times the target no target of a shorter differential, for every k?

        Below the weight where every torsion class of the possible sources and of the target is gone, all is
        free over F2[tau] and one weight stands for the rest.
        """
        page, (n, f, w), v = d
        lowest = w
        for q in range(page):
            for g in self.ext.by_bidegree.get((n + (q > 0), f - q), ()):
                order = self.ext.torsion[g]
                lowest = min(lowest, self.ext.weight[g] - (order or 0))
        for k in range(w - lowest + 2):
            deg, y = self.tau((n, f, w), v, k)
            if not y or not self.not_hit((page, deg, y)):
                return False
        return True

    def apply(self) -> dict[str, int]:
        queue = list(self.known.items())
        while queue:
            e, d = queue.pop()
            # y must be exact in Ext, not only modulo shorter differentials
            if (
                d[0] > 2
                and e not in self.derived
                and (
                    self.ext.has_tau_multiple(d[1])
                    or not no_earlier_boundary(self.ext, d[1], d[0])
                )
            ):
                continue
            found = self.step(e, d)
            if found is None:
                continue
            src, new = found
            if src in self.derived:
                if self.derived[src][0] != new:
                    raise ArithmeticError(f"rule H gives two values on {src}")
                continue
            self.derived[src] = (new, e)
            queue.append((src, new))
        tally = {"derived": len(self.derived), "dies": 0}
        progress = True
        while progress:
            progress = False
            for src, (d, _) in self.derived.items():
                old = self.out.get(src, Verdict("open", "-"))
                fresh(self.out)
                if old.rule == "H" or not self.not_hit(d):
                    continue
                self.cite(src)
                if old.status == "survives":
                    self.out[src] = Verdict(
                        "contradiction",
                        f"H/{old.rule}",
                        f"rule H gives d_{d[0]}, yet {old.detail}",
                    )
                elif old.status == "open":
                    self.known[src] = d
                    self.out[src] = Verdict(
                        "dies",
                        "H",
                        f"d_{d[0]}(x) = {describe(self.ext, d[1], d[2])}",
                    )
                    tally["dies"] += 1
                    progress = True
        for e, d in self.known.items():
            fresh(self.out, e, by="H")
            if d[0] > 2 and self.lasts(d):
                self.out[e] = replace(self.out[e], lasts=True)
        return tally


def apply_targets(ext: Ext, out: dict[Elt, Verdict], max_stem: int) -> int:
    """Rule D: the target of a differential is a permanent cycle, and zero from the next page on.

    So are its multiples by tau and the sums of targets. In the ledger "survives" means permanent cycle, not that the
    class is nonzero at the end; the detail names a differential that hits it.
    """
    spans: dict[Trideg, Span] = defaultdict(Span)
    hits: dict[Trideg, str] = {}
    for (g, j), v in list(out.items()):
        found = parse_differential(ext, v) if v.status == "dies" else None
        if found is None:
            continue
        page, (n, f, w), y = found
        terms = [ext.basis[n, f, w][i] for i in bits(y)]
        k = 0
        while terms:
            deg = (n, f, w - k)
            if any(e not in ext.index for e in terms):
                break  # a free tower is listed only so far
            spans[deg].add(
                sum(1 << ext.index[e][1] for e in terms), ids_of(out, (g, j))
            )
            name = f"{g[0]}.{g[1]}.{g[2]}" + (f"*tau^{j + k}" if j + k else "")
            hits.setdefault(deg, f"d_{page} of {name}")
            k += 1
            terms = [
                (h, i + 1)
                for h, i in terms
                if (t := ext.torsion[h]) is None or i + 1 < t
            ]
    count = 0
    for deg, span in spans.items():
        if not 1 <= deg[0] <= max_stem:
            continue
        for i, e in enumerate(ext.basis[deg]):
            old = out.get(e)
            why = span.why(1 << i)
            if old is None or why is None:
                continue
            fresh(out)
            proof_trace.note_ids(out, why)
            if old.status == "dies":
                out[e] = Verdict(
                    "contradiction",
                    f"D/{old.rule}",
                    f"a target ({hits[deg]}), yet {old.detail}",
                )
            elif old.status == "open":
                count += 1
                out[e] = Verdict(
                    "survives", "D", f"in the span of targets: {hits[deg]}"
                )
    return count


def apply_classical(
    ext: Ext, out: dict[Elt, Verdict], gone: Gone
) -> dict[str, int]:
    """Rule C: a class that dies classically on page r or before dies over C on page r or before, with all its tau-multiples.

    If tau^j g had d_q = 0 for all q <= r, so would its image at tau = 1. `gone` has the bidegrees in which this holds for
    every nonzero class, so no basis has to be compared. The target is named only if its tridegree is one line.
    """
    tally = {"C": 0, "C narrowed": 0}
    for (g, j), v in list(out.items()):
        last = gone.get((g[0], g[1]))
        if last is None or ext.torsion[g] is not None:
            continue
        fresh(out, (g, j), by="C")
        if v.status == "survives":
            out[g, j] = Verdict(
                "contradiction",
                f"C/{v.rule}",
                f"dies classically by page {last}, yet {v.detail}",
            )
        if v.status == "dies" and v.rule in FROM_VERDICTS and not v.lasts:
            # what is classical is known from rule C, however the differential over C was found
            out[g, j] = Verdict("dies", f"C+{v.rule}", v.detail, v.pages)
        if v.status != "open" or v.pages in ("", "all"):
            continue
        pages = [q for q in map(int, v.pages.split(",")) if q <= last]
        if not pages:
            out[g, j] = Verdict(
                "contradiction",
                "C",
                f"dies classically by page {last}, open only on {v.pages}",
            )
        elif len(pages) == 1:
            q = pages[0]
            tgt = (g[0] - 1, g[1] + q, ext.weight[g] - j)
            there = list(ext.elements(tgt))
            tally["C"] += 1
            if len(there) == 1 and there[0] in ext.index:
                name = describe(ext, tgt, 1 << ext.index[there[0]][1])
                out[g, j] = Verdict("dies", "C", f"d_{q}(x) = {name}")
            else:
                out[g, j] = Verdict("dies", "C", f"d_{q}(x) is not zero")
        elif str(last) != v.pages.rpartition(",")[2]:
            tally["C narrowed"] += 1
            out[g, j] = Verdict(
                "open", v.rule, v.detail, ",".join(map(str, pages))
            )
    return tally


def parse_differential(ext: Ext, v: Verdict) -> Known | None:
    """`d_2(x) = 36.10.0 + 36.10.1*tau^2` as page, tridegree and vector."""
    m = re.match(r"d_(\d+)\(x\) = ([^,]*)", v.detail)
    if m is None:
        return None
    vector, deg = 0, None
    for term in m[2].split(" + "):
        name, _, power = term.strip().partition("*tau^")
        e: Elt = (gen_of(name), int(power or 0))
        deg, i = ext.index[e]
        vector ^= 1 << i
    return None if deg is None else (int(m[1]), deg, vector)


type Gone = dict[tuple[int, int], int]


def read_gone(path: Path) -> Gone:
    """From `ext_pages.py --gone`: the bidegrees all of whose classes support a classical differential, and the last page."""
    with path.open() as fh:
        return {
            (int(r["stem"]), int(r["filtration"])): int(r["page"])
            for r in csv.DictReader(fh)
        }


class MoreRules(Protocol):
    """Rule M of `complex_transport.py`."""

    tally: Counter[str]

    def apply(self, out: dict[Elt, Verdict], max_stem: int) -> int: ...

    def finish(self, out: dict[Elt, Verdict]) -> None: ...


def transport(
    ext: Ext,
    co: Cofibre,
    maps: Maps,
    max_stem: int,
    gone: Gone | None = None,
    more: MoreRules | None = None,
) -> Ledger:
    """The verdict for every F2-basis element of Ext over A_C in range."""
    rules = Rules(ext, co, maps)
    out = Ledger()
    for deg, elts in ext.basis.items():
        if not 1 <= deg[0] <= max_stem:
            continue
        for e in elts:
            out[e] = rules.verdict(e, deg)

    fresh(out)
    apply_top_cell(ext, co, maps, out, max_stem)
    # T1 and T3 run after T0, and touch only what is still open at "B2-" or "-": T0's conclusions are the
    # same rule with a stronger hypothesis, so there is nothing for them to overturn.
    TOP_CELL_TALLY.update(
        apply_top_cell_at_target(ext, co, maps, out, max_stem)
    )
    apply_leibniz(ext, out, max_stem)
    apply_tau(ext, out)
    record_open_pages(rules, ext, out, max_stem)
    # After the open pages, which it reads. It decides only classes that are open.
    TARGET_TALLY["D"] = apply_targets(ext, out, max_stem)
    HIDDEN_TALLY.update(HiddenTau(rules, out, max_stem).apply())
    TARGET_TALLY["D"] += apply_targets(ext, out, max_stem)
    apply_leibniz(ext, out, max_stem)
    apply_tau(ext, out)
    record_open_pages(rules, ext, out, max_stem)
    if gone:
        TARGET_TALLY.update(apply_classical(ext, out, gone))
        TARGET_TALLY["D"] += apply_targets(ext, out, max_stem)
        record_open_pages(rules, ext, out, max_stem)
    # each decision may help the next: targets become known, and the other rules go on from there
    listed = set(out)
    while more is not None and more.apply(out, max_stem):
        TARGET_TALLY["D"] += apply_targets(ext, out, max_stem)
        apply_leibniz(ext, out, max_stem)
        apply_tau(ext, out)
        record_open_pages(rules, ext, out, max_stem)
        if gone:
            apply_classical(ext, out, gone)
    if more is not None:
        more.finish(out)
    # looking further up may list more multiples of a free class than the ledger has
    for e in [e for e in out if e not in listed]:
        del out[e]
    return out


def possible_target(rules: Rules, e: Elt, deg: Trideg, page: int) -> bool:
    """Can d_page(e) be nonzero, as far as the bottom cell and the degrees tell?

    The target lies in ker i only as long as i(e) has no differential. Where the cofibre's table leaves i(e) undecided, a
    target outside ker i is possible too: at 110.13.1 it gives d_2 of a sum only, and d_2 is not zero classically.
    """
    n, f, w = deg
    tgt = (n - 1, f + page, w)
    if rules.target_in_ker_i(tgt, page):
        return True
    img = (deg, 0) if e[1] else rules.i_of(e)
    if img is not None and not img[1]:
        return False
    # "no differential up to the last page computed" says nothing about the later ones
    if (
        img is not None
        and is_permanent(rules.co, *img)
        and (proved_permanent(rules.co, *img) or page <= rules.co.top_page)
    ):
        return False
    return rules.ext.nonzero(tgt)


def record_open_pages(
    rules: Rules, ext: Ext, out: dict[Elt, Verdict], max_stem: int
) -> None:
    """For each open class, the pages on which a differential is still possible.

    Listing every nonzero bidegree a d_r could reach says almost nothing -- in stem 91 that is two dozen
    filtrations for most classes. What is wanted is the pages that survive the rules already applied: the
    target must lie in ker i, and rule T1- has already ruled out every page below the one it names.
    """
    for deg, elts in ext.basis.items():
        n = deg[0]
        if not 1 <= n <= max_stem:
            continue
        limit = max(n + 2, rules.co.top_page + 2)
        for e in elts:
            v = out.get(e)
            if v is None or v.status != "open":
                continue
            fresh(out, e)
            low = 2
            if v.rule == "T1-":
                found = re.search(r"r < (\d+)", v.detail)
                if found:
                    low = int(found.group(1))
            pages = [
                q
                for q in range(low, limit)
                if possible_target(rules, e, deg, q)
            ]
            if v.pages not in ("", "all"):  # what a rule has excluded stays so
                pages = [q for q in pages if q in map(int, v.pages.split(","))]
            if pages != list(range(low, limit)):
                out[e] = Verdict(
                    v.status, v.rule, v.detail, ",".join(map(str, pages))
                )
            else:
                out[e] = Verdict(v.status, v.rule, v.detail, "all")


def differential_on(co: Cofibre, deg: Trideg, v: int, page: int) -> int | None:
    """d_page(v) in the cofibre, or None if the table does not determine it.

    The listed pairs span a subspace of the sources; `v` is reduced against them, and the answer is read off only
    when the reduction is complete.
    """
    rows: dict[int, tuple[int, int]] = {}
    # A permanent cycle has every d_r zero, so it extends the differential by linearity: this is how a class
    # whose own d_r the table does not list can still be decided.
    pairs = [(v, 0) for v in co.permanent.get(deg, Space()).rows.values()]
    pairs += [(src, tgt) for src, tgt, _ in co.diff[page].get(deg, ())]
    for src, tgt in pairs:
        s, t = src, tgt
        while s:
            lead = s.bit_length() - 1
            if lead not in rows:
                rows[lead] = (s, t)
                break
            os_, ot = rows[lead]
            s, t = s ^ os_, t ^ ot
    acc, cur = 0, v
    while cur:
        lead = cur.bit_length() - 1
        if lead not in rows:
            return None
        s, t = rows[lead]
        cur, acc = cur ^ s, acc ^ t
    return acc


def source_page(co: Cofibre, deg: Trideg, v: int) -> tuple[int, int] | None:
    """The first page on which `v` supports a nonzero differential of the cofibre, with its target."""
    for page in sorted(co.diff):
        tgt = differential_on(co, deg, v, page)
        if tgt:
            return page, tgt
    return None


def is_permanent(co: Cofibre, deg: Trideg, v: int) -> bool:
    space = co.permanent.get(deg)
    return space is not None and bool(space) and v in space


def unique_preimage(
    ext: Ext,
    co: Cofibre,
    tgt: Trideg,
    page: int,
    want: int,
    i_of: Callable[[Elt], tuple[Trideg, int] | None],
) -> int | None:
    """The one y in Ext at `tgt` with i(y) = `want`, if there is exactly one.

    The caller has already ruled out tau-multiples, so i is injective here and the answer, if any, is unique;
    the search still refuses a bidegree with more than twelve basis elements rather than enumerate it.
    """
    if not ext.nonzero(tgt):
        return None
    if len(co.may_be_hit(tgt, page)):
        return None
    found = []
    for mask in range(1, 1 << min(ext.dim(tgt), 12)):
        acc = 0
        known = True
        for i in bits(mask):
            img = i_of(ext.basis[tgt][i])
            if img is None:
                known = False
                break
            acc ^= img[1]
        if known and acc == want:
            found.append(mask)
            if len(found) > 1:
                return None
    return found[0] if len(found) == 1 else None


def classical_verdict(ext: Ext, g: Gen, j: int, v: Verdict) -> str:
    """What the verdict says about the classical Adams spectral sequence, which is this one with tau inverted.

    Inverting tau gives Ext_A[tau^{±1}] (Dugger-Isaksen), so a tau-torsion class contributes nothing
    classically, and tau^k x has the same classical image as x. Hence:

    - a class killed by tau is "-": it is not there classically;
    - a forced death counts classically only if its target survives tau-inversion, that is if some summand of the
      target is tau-free; a tau-torsion target becomes zero, so x is a classical cycle on that page but may still
      be hit by a longer one, which this program cannot see: "open";
      The same holds for a d_r with r > 2 if a shorter differential hits a tau-multiple of the target: d_4(tau^2 e0 g^3)
      = d0^3 e0^2 is not zero over C, and zero classically. `HiddenTau.lasts` proves that this does not happen;
    - a proved permanent cycle is classically permanent too.
    """
    if ext.torsion[g] is not None:
        return "-"
    if v.status == "survives":
        return "survives"
    if v.status == "dies" and "C" in v.rule.split("+"):
        return "dies"  # that is where the verdict comes from
    if v.status == "dies" and v.rule in ("B1!", "H") and " = " in v.detail:
        for term in v.detail.split(" = ", 1)[1].split(" + "):
            name = term.split("*tau^")[0]
            try:
                tg = gen_of(name)
            except ValueError:
                return "open"
            if ext.torsion.get(tg, 0) is None and (
                v.lasts or v.detail.startswith("d_2(")
            ):
                return "dies"  # a tau-free summand of the target survives inverting tau
        return "open"  # the whole target is tau-torsion, so it vanishes classically
    return "open"


def describe(ext: Ext, deg: Trideg, mask: int) -> str:
    return " + ".join(
        f"{g[0]}.{g[1]}.{g[2]}" + (f"*tau^{j}" if j else "")
        for g, j in (ext.basis[deg][i] for i in bits(mask))
    )


def ext_has_no_target(ext: Ext, deg: Trideg, top_page: int) -> bool:
    """Is every bidegree a differential out of `deg` could land in zero?

    The range of `r` has no upper bound in the spectral sequence, so this asks up to the vanishing line: over C
    the Adams chart of the sphere is zero above filtration = stem for a positive stem.
    """
    n, f, w = deg
    return all(
        not ext.nonzero((n - 1, f + r, w))
        for r in range(2, max(n + 2, top_page + 2))
    )


def apply_top_cell(
    ext: Ext, co: Cofibre, maps: Maps, out: dict[Elt, Verdict], max_stem: int
) -> None:
    """Rule T0: the connecting map of the top cell takes a permanent cycle to a permanent cycle.

    Ravenel, *Complex Cobordism*, Theorem 2.3.4(b): delta_r d_r = d_r delta_r for 2 <= r <= infinity, when
    E_*(h) = 0, which holds here because tau is injective on the mod-2 motivic cohomology of the sphere.
    """
    for name, (deg, v) in maps.top.items():
        if not v:
            continue
        cdeg, _ = co.index[name]
        if not proved_permanent(co, cdeg, co.vector([name])[1]):
            continue
        n = deg[0]
        if not 1 <= n <= max_stem:
            continue
        if len(list(bits(v))) != 1:
            continue  # delta of a permanent cycle being a sum says nothing about one summand
        for i in bits(v):
            e = ext.basis[deg][i]
            old = out.get(e)
            if old is not None and old.status == "dies":
                out[e] = Verdict(
                    "contradiction",
                    "T0/B1",
                    f"the top cell makes it permanent, the bottom cell kills it: {old.detail}",
                )
            else:
                out[e] = Verdict(
                    "survives",
                    "T0",
                    f"delta of the permanent cycle {name} of the cofibre",
                )


def cofibre_names(co: Cofibre) -> dict[Trideg, list[str]]:
    """Per tridegree, the cofibre's class names in index order.

    `co.basis` holds short labels, while `maps.top` is keyed by the full `n.f.i.w` name, so the names have to
    come from `co.index`. Reading `co.basis` here instead silently matches nothing, which is how the first
    version of this rule fired on no class at all.
    """
    out: dict[Trideg, list[str]] = defaultdict(list)
    place: dict[Trideg, dict[int, str]] = defaultdict(dict)
    for name, (cdeg, idx) in co.index.items():
        place[cdeg][idx] = name
    for cdeg, by_idx in place.items():
        if set(by_idx) == set(range(len(by_idx))):
            out[cdeg] = [by_idx[i] for i in range(len(by_idx))]
    return out


def delta_columns(
    names_at: dict[Trideg, list[str]], maps: Maps, cdeg: Trideg
) -> tuple[Trideg, list[int]] | None:
    """The top cell at `cdeg` as a matrix over F2: one column per basis class of the cofibre there.

    None when any column is unknown: a map with a missing column cannot be solved, and guessing the column
    zero would be reading an absence as a mathematical zero -- the mistake this file exists to avoid.
    """
    names = names_at.get(cdeg)
    if not names:
        return None
    sdeg: Trideg | None = None
    cols: list[int] = []
    for name in names:
        got = maps.top.get(name)
        if got is None:
            return None
        d, v = got
        if sdeg is None:
            sdeg = d
        elif d != sdeg:
            return None  # delta is degree-preserving; a split here means the table is not what we think
        cols.append(v)
    return (sdeg, cols) if sdeg is not None else None


def solve_f2(
    cols: list[int], want: int, cap: int = 1 << 12
) -> list[int] | None:
    """Every z with the sum of the chosen columns equal to `want`, as bitmasks over the columns.

    The solutions are a coset of the kernel, and the kernel is what makes the rule strong: delta(d_r z) does
    not depend on the lift, but the first page on which z supports a differential does, so the rule must take
    the best lift and not the first. None if there are more than `cap` of them, so a wide degree cannot stall
    the run; the empty list if `want` is not in the image, which simply means x does not lift.
    """
    piv: dict[
        int, tuple[int, int]
    ] = {}  # leading bit -> (reduced column, the z producing it)
    kernel: list[int] = []
    for j, c in enumerate(cols):
        v, z = c, 1 << j
        while v and v.bit_length() - 1 in piv:
            pv, pz = piv[v.bit_length() - 1]
            v ^= pv
            z ^= pz
        if v:
            piv[v.bit_length() - 1] = (v, z)
        else:
            kernel.append(
                z
            )  # these columns sum to zero: a lift may be changed by it
    v, base = want, 0
    while v and v.bit_length() - 1 in piv:
        pv, pz = piv[v.bit_length() - 1]
        v ^= pv
        base ^= pz
    if v:
        return []
    if len(kernel) > 12:
        return None
    out = [base]
    for k in kernel:
        out += [z ^ k for z in out]
        if len(out) > cap:
            return None
    return out


def delta_of_vector(
    names_at: dict[Trideg, list[str]], maps: Maps, cdeg: Trideg, v: int
) -> tuple[Trideg, int] | None:
    """delta of one vector of the cofibre, needing only the names in its own support.

    The full matrix is needed to solve for lifts, but not to push a target forward: requiring every column of
    the target degree to be known threw away 414 of 420 cases for no mathematical reason.
    """
    names = names_at.get(cdeg)
    if not names:
        return None
    sdeg: Trideg | None = None
    acc = 0
    for j in bits(v):
        if j >= len(names):
            return None
        got = maps.top.get(names[j])
        if got is None:
            return None
        d, image = got
        if sdeg is None:
            sdeg = d
        elif d != sdeg:
            return None
        acc ^= image
    return None if sdeg is None else (sdeg, acc)


def no_earlier_boundary(ext: Ext, tgt: Trideg, page: int) -> bool:
    """Can nothing hit `tgt` before page `page`? Only then is a class of Ext still nonzero on E_page.

    T3 names d_R(x) as delta(d_R z), but that element is a statement about E_R of the sphere, not about Ext:
    if something already hit it, it is zero there and the conclusion is false, not merely unproved. This is
    the conservative test the plan owner asked for -- where it fails the class is left open.
    """
    n, f, w = tgt
    return all(not ext.nonzero((n + 1, f - q, w)) for q in range(2, page))


def apply_top_cell_at_target(
    ext: Ext,
    co: Cofibre,
    maps: Maps,
    out: dict[Elt, Verdict],
    max_stem: int,
) -> dict[str, int]:
    """Rules T1 and T3: the top cell at the target, through lifts that need not be permanent.

    `research/tau-multiples.md` §9 has the statement and the proof. In short: delta is a
    map of spectral sequences (Ravenel 2.3.4(b)), so for x = delta(z) and R the first page on which z supports
    a differential, d_r(x) = 0 for every r < R (T1) and d_R(x) = delta(d_R z) (T3). The lift is quantified
    over, not chosen: delta(d_r z) does not depend on it but R does.
    """
    tally = {"survives": 0, "dies": 0, "narrowed": 0, "confirmed": 0}
    names_at = cofibre_names(co)
    by_sdeg: dict[Trideg, list[Trideg]] = defaultdict(list)
    for cdeg in names_at:
        got = delta_columns(names_at, maps, cdeg)
        if got is not None:
            by_sdeg[got[0]].append(cdeg)
    for deg, cdegs in by_sdeg.items():
        if not 1 <= deg[0] <= max_stem:
            continue
        for i, e in enumerate(ext.basis.get(deg, ())):
            old = out.get(e)
            if old is None:
                continue
            open_here = old.status == "open" and old.rule in ("B2-", "-")
            # A class the bottom cell has already decided is not skipped: the top cell is a second and
            # independent route to the same differential, so it is checked against the first rather than
            # thrown away. A disagreement is a contradiction to report, not something the order of the rules
            # should hide.
            if not open_here and old.status not in ("dies", "survives"):
                continue
            verdict = _decide_by_lift(
                ext, co, maps, names_at, cdegs, deg, 1 << i
            )
            if verdict is None:
                continue
            if not open_here:
                clash = _cross_check(old, verdict)
                if clash is not None:
                    out[e] = clash
                elif verdict.status == "dies":
                    tally["confirmed"] += 1
                continue
            if verdict.status == "survives":
                tally["survives"] += 1
            elif verdict.status == "dies":
                tally["dies"] += 1
            else:
                tally["narrowed"] += 1
            out[e] = verdict
    return tally


def _cross_check(old: Verdict, new: Verdict) -> Verdict | None:
    """The top cell against a verdict the bottom cell already reached, where both commit themselves."""
    if new.status == "dies" and old.status == "survives":
        return Verdict(
            "contradiction",
            "T3/B2",
            f"the top cell forces {new.detail}, the bottom cell calls it permanent: {old.rule}",
        )
    if new.status == "survives" and old.status == "dies":
        return Verdict(
            "contradiction",
            "T1/B1",
            f"the top cell lifts it to a permanent cycle, the bottom cell kills it: {old.detail}",
        )
    if (
        new.status == "dies"
        and old.status == "dies"
        and new.detail
        and old.detail
    ):
        a = new.detail.split(", the top cell")[0]
        if (
            a.startswith("d_")
            and old.detail.startswith("d_")
            and a != old.detail
        ):
            return Verdict(
                "contradiction",
                "T3/B1!",
                f"the two cells name different differentials: {a} against {old.detail}",
            )
    return None


def _decide_by_lift(
    ext: Ext,
    co: Cofibre,
    maps: Maps,
    names_at: dict[Trideg, list[str]],
    cdegs: list[Trideg],
    deg: Trideg,
    x: int,
) -> Verdict | None:
    """The verdict for one class of Ext(S) from its lifts along the top cell, or None if nothing follows."""
    n, f, w = deg
    best: tuple[int, Trideg, int] | None = (
        None  # (page, cofibre degree, the lift reaching it)
    )
    for cdeg in cdegs:
        if cdeg not in co.proved and cdeg not in co.proved_span:
            continue  # permanence and its absence must both be proved, never read off a missing row
        got = delta_columns(names_at, maps, cdeg)
        if got is None:
            continue
        lifts = solve_f2(got[1], x)
        if lifts is None:
            continue
        for z in lifts:
            if not z:
                continue
            if proved_permanent(co, cdeg, z):
                return Verdict(
                    "survives",
                    "T1",
                    "the top cell lifts it to a proved permanent cycle of the cofibre",
                )
            if cdeg not in co.proved:
                continue
            found = source_page(co, cdeg, z)
            if found is None:
                continue
            if best is None or found[0] > best[0]:
                best = (found[0], cdeg, z)
    if best is None:
        return None
    page, cdeg, z = best
    found = source_page(co, cdeg, z)
    assert found is not None
    ctgt_deg = (cdeg[0] - 1, cdeg[1] + page, cdeg[2])
    pushed = delta_of_vector(names_at, maps, ctgt_deg, found[1])
    tgt = (n - 1, f + page, w)
    if pushed is not None and pushed[0] == tgt:
        image = pushed[1]
        if image == 0:
            # delta kills the target, so d_page(x) = 0 as well: the vanishing reaches one page further.
            return _narrowed(ext, co, deg, page + 1)
        if no_earlier_boundary(ext, tgt, page):
            return Verdict(
                "dies",
                "T3",
                f"d_{page}(x) = {describe(ext, tgt, image)}, "
                f"the top cell of a d_{page} of the cofibre",
            )
    return _narrowed(ext, co, deg, page)


def _narrowed(ext: Ext, co: Cofibre, deg: Trideg, below: int) -> Verdict | None:
    """d_r(x) = 0 for every r < `below`; a survival follows if nothing above can be a target either."""
    n, f, w = deg
    limit = max(n + 2, co.top_page + 2)
    if all(not ext.nonzero((n - 1, f + q, w)) for q in range(below, limit)):
        return Verdict(
            "survives",
            "T1",
            f"the top cell kills every d_r with r < {below}, and no later target is nonzero",
        )
    return Verdict(
        "open",
        "T1-",
        f"the top cell kills every d_r with r < {below}; later pages are open",
    )


def apply_leibniz(ext: Ext, out: dict[Elt, Verdict], max_stem: int) -> None:
    """Rule L, from d_r(h_i x) = h_i d_r(x) with h_0 to h_3 permanent cycles.

    Forwards: h_i times a permanent cycle is a permanent cycle. Backwards is *not* valid — h_i x may die because
    h_i kills the target of a differential on x — so only the forward direction is drawn, and a clash with a
    forced death is reported rather than resolved.
    """
    changed = True
    rounds = 0
    while changed and rounds < 8:
        changed, rounds = False, rounds + 1
        for (i, g), terms in ext.products.items():
            if g[0] > max_stem or len(terms) != 1:
                continue
            tg, p = terms[0]
            if tg[0] > max_stem:
                continue
            for j in range(64):
                src: Elt = (g, j)
                if src not in ext.index:
                    break
                here = out.get(src)
                if here is None or here.status != "survives":
                    continue
                tgt: Elt = (tg, j + p)
                if tgt not in ext.index:
                    continue
                old = out.get(tgt)
                fresh(out, src)
                if old is None or old.status == "open":
                    out[tgt] = Verdict(
                        "survives",
                        "L",
                        f"h{i} times the permanent cycle {g[0]}.{g[1]}.{g[2]}",
                    )
                    changed = True
                elif old.status == "dies":
                    out[tgt] = Verdict(
                        "contradiction",
                        f"L/{old.rule}",
                        f"h{i} times a permanent cycle, yet {old.rule} kills it: {old.detail}",
                    )


def apply_tau(ext: Ext, out: dict[Elt, Verdict]) -> None:
    """Rule tau: d_r is linear over tau, so tau times a permanent cycle is a permanent cycle."""
    for (g, j), v in list(out.items()):
        if v.status != "survives":
            continue
        k = j + 1
        while (g, k) in ext.index:
            old = out.get((g, k))
            if old is None or old.status == "open":
                fresh(out, (g, j))
                out[g, k] = Verdict(
                    "survives", "tau", f"tau^{k - j} times a permanent cycle"
                )
            k += 1


def read_inputs(
    args: argparse.Namespace, more: bool
) -> tuple[Ext, Cofibre, Maps, int]:
    """Ext, the cofibre, the maps, and the last stem to which Ext is read."""
    # a lift to a small complex lies up to four stems higher
    load = args.max_stem + (4 if more else 0)
    # products with the factors lie higher still
    above = load + 32 if more and args.products else load
    ext = read_ext(TABLE, above, args.max_filtration)
    new_format = (args.cofibre / "maps.csv").exists()
    if args.tables:
        co = read_cofibre_tables(args.tables, args.cofibre, load)
    elif new_format:
        co = read_cofibre_new(args.cofibre, load)
    else:
        co = read_cofibre(args.cofibre, load)
    if args.tables:
        maps = read_maps_tables(args.tables, ext, co, load)
    elif new_format:
        maps = read_maps_new(args.cofibre, ext, co, load)
    else:
        maps = read_maps(args.cofibre, ext, co, load)
    return ext, co, maps, above


def arguments(
    rule_m: Callable[..., MoreRules] | None,
) -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--cofibre", type=Path, required=True)
    ap.add_argument(
        "--tables",
        type=Path,
        help="job A's tables; with it, --cofibre is read in that basis (job B's ctau-* folder)",
    )
    ap.add_argument(
        "--classical", type=Path, help="the file of `ext_pages.py --gone`"
    )
    if rule_m:
        ap.add_argument("--complexes", type=Path)
        ap.add_argument("--products", type=Path)
        ap.add_argument(
            "--duality",
            choices=("own", "orders"),
            help="rule F, needs --complexes and --products; `orders`: also with the published 2 theta_j = 0",
        )
        ap.add_argument(
            "--groups",
            type=Path,
            help="rule E: the groups for `hidden_extensions.py`",
        )
        ap.add_argument(
            "--groups-cofibre",
            type=Path,
            help="with --groups: maps.csv and differentials.csv",
        )
    ap.add_argument("--max-stem", type=int, default=112)
    # The whole table is loaded: a filtration cut would make the bidegrees above it look empty, and rules Z and
    # B2 would then draw conclusions from an absence that is only the cut.
    ap.add_argument("--max-filtration", type=int, default=10**6)
    ap.add_argument("--out", type=Path)
    return ap


def more_rules[T: MoreRules](
    rule_m: Callable[..., T],
    args: argparse.Namespace,
    ext: Ext,
    co: Cofibre,
    maps: Maps,
    last_stem: int,
) -> T:
    return rule_m(
        args.complexes,
        ext,
        co,
        maps,
        args.products,
        last_stem,
        args.groups and (args.groups, args.groups_cofibre),
        args.duality,
    )


def main(
    rule_m: Callable[..., MoreRules] | None = None,
) -> None:
    ap = arguments(rule_m)
    args = ap.parse_args()

    if rule_m and not (args.complexes or args.products):
        ap.error("--complexes or --products")
    if rule_m and args.duality and not (args.complexes and args.products):
        ap.error("--duality needs --complexes and --products")
    if rule_m and bool(args.groups) != bool(args.groups_cofibre):
        ap.error("--groups and --groups-cofibre go together")
    ext, co, maps, above = read_inputs(args, rule_m is not None)
    more = more_rules(rule_m, args, ext, co, maps, above) if rule_m else None
    verdicts = transport(
        ext,
        co,
        maps,
        args.max_stem,
        read_gone(args.classical) if args.classical else None,
        more,
    )

    counts: dict[str, int] = defaultdict(int)
    by_rule: dict[str, int] = defaultdict(int)
    for v in verdicts.values():
        counts[v.status] += 1
        by_rule[f"{v.status}:{v.rule}"] += 1
    per_stem: dict[int, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    classical: dict[int, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    fate: dict[Gen, str] = {}
    for (g, j), v in verdicts.items():
        per_stem[g[0]][v.status] += 1
        # every tau^j g is g classically, so the first multiple that is decided decides g
        found = classical_verdict(ext, g, j, v)
        if fate.get(g, "open") == "open":
            fate[g] = found
    for g, found in fate.items():
        classical[g[0]][found] += 1
    summary = {
        "verdicts": dict(counts),
        "by_rule": dict(sorted(by_rule.items())),
        # T3's "confirmed" is the number of deaths the top cell reaches that the bottom cell had already
        # named, with the same target: an independent check, not an addition to the ledger.
        "top_cell_at_target": dict(TOP_CELL_TALLY),
        "hidden_tau": dict(HIDDEN_TALLY),
        "targets_and_classical": dict(TARGET_TALLY),
        **(
            {"small_complexes": dict(sorted(more.tally.items()))}
            if more
            else {}
        ),
        "per_stem": {
            str(n): dict(sorted(per_stem[n].items())) for n in sorted(per_stem)
        },
        # The classical question, per stem, over the tau-free generators only. A stem's order also needs the
        # differentials coming in from the stem above, so "open_n_and_above" adds the next stem's open places.
        "classical": {
            str(n): dict(
                sorted(classical[n].items()),
                open_n_and_above=classical[n]["open"]
                + classical[n + 1]["open"],
            )
            for n in sorted(classical)
        },
    }
    print(
        json.dumps(
            {k: v for k, v in summary.items() if k != "per_stem"}, indent=1
        )
    )

    rests = proof_trace.inputs(verdicts.facts, inputs_of_rule)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        proof_trace.write(args.out, verdicts, rests)
        with (args.out / "ledger.csv").open("w", newline="") as fh:
            w = csv.writer(fh)
            w.writerow(LEDGER_COLUMNS)
            for (g, j), v in sorted(verdicts.items()):
                w.writerow(
                    [
                        g[0],
                        g[1],
                        g[2],
                        j,
                        v.status,
                        v.rule,
                        v.detail,
                        classical_verdict(ext, g, j, v),
                        rests_on(v, rests[verdicts.at[g, j]]),
                        v.pages,
                    ]
                )
        (args.out / "summary.json").write_text(
            json.dumps(summary, indent=1) + "\n"
        )
        print(f"written {args.out / 'ledger.csv'}, facts.csv and summary.json")
    if verdicts.disputes:
        sys.exit(f"{len(verdicts.disputes)} contradictions, not resolved")


if __name__ == "__main__":
    main()
