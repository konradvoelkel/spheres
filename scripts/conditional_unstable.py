"""Conditional theorems on unstable groups at 2 in the stems 33 to 50, from the last pages of our own programs.

    uv run python scripts/conditional_unstable.py [--write]

Reads tests/fixtures/unstable_propagation.json (last pages, h0, the matrices of E, H, P and compositions; scripts/stems/unstable_propagation.py
writes it) and the groups of the atlas. Writes lean/AtlasOfSpheres/Theory/Conditional/UnstableCellsData.lean, or without --write compares it. The data
are the cells whose group in the atlas is the one that h0 on the last page gives, and a certificate of which classes are killed by which power of 2:
from the degrees, from a map, from a sum, from a known group in the stems to 32, or assumed. UnstableCertificate.lean has the checker and its proof.
A second file, UnstableCellsDataModel.lean, gives the chains of every cell and the images of their generators under every map: a model of the
hypotheses (UnstableCellsModel.lean). A third file, UnstableCellsOrders.lean, has every cell whose order the atlas knows and whose last page we have:
the order follows from the page alone, and the script stops if it is not the order of the atlas.
"""

import argparse
import json
import re
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any, NamedTuple

import yaml

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests/fixtures/unstable_propagation.json"
OUT = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/UnstableCellsData.lean"
MODEL = (
    ROOT / "lean/AtlasOfSpheres/Theory/Conditional/UnstableCellsDataModel.lean"
)
ORDERS = (
    ROOT / "lean/AtlasOfSpheres/Theory/Conditional/UnstableCellsOrders.lean"
)
STEMS = range(33, 51)
KNOWN_TO = 32  # known groups are used up to this stem only

type Cell = tuple[int, int]  # sphere, stem
type Chain = tuple[int, int, int]  # filtration, length, first class


class Page:
    """The layers of a cell: for each filtration the images under h0 of its basis classes, as bit masks."""

    def __init__(self, rows: list[list[Any]]) -> None:
        dims = {f: d for f, d, _ in rows}
        self.layers: list[list[int]] = [
            [] for _ in range(max(dims, default=-1) + 1)
        ]
        for f, d, h in rows:
            self.layers[f] = list(h) if h else [0] * d

    def dim(self, f: int) -> int:
        return len(self.layers[f]) if 0 <= f < len(self.layers) else 0

    def pow(self, f: int, k: int, v: int) -> int:
        for j in range(k):
            columns = self.layers[f + j] if f + j < len(self.layers) else []
            v = apply(columns, v)
        return v

    def onto(self, e: int, k: int) -> bool:
        return rank(
            self.pow(e, k, 1 << i) for i in range(self.dim(e))
        ) == self.dim(e + k)

    def kernel(self, f: int, k: int) -> list[int]:
        """A basis of the classes with h0^k = 0."""
        basis = Basis()
        return [
            v
            for v in range(1, 1 << self.dim(f))
            if not self.pow(f, k, v) and basis.add(v)
        ]

    def kernel_card(self, f: int, k: int) -> int:
        return sum(not self.pow(f, k, v) for v in range(1 << self.dim(f)))

    @property
    def total(self) -> int:
        return sum(map(len, self.layers))


def apply(columns: list[int], v: int) -> int:
    out = 0
    for i, c in enumerate(columns):
        if v >> i & 1:
            out ^= c
    return out


class Basis:
    """A basis over F_2 that remembers how each vector is made of the vectors added."""

    def __init__(self) -> None:
        self.rows: dict[
            int, tuple[int, int]
        ] = {}  # leading bit -> vector, mask of the added vectors
        self.added: list[int] = []  # their tags

    def reduce(self, v: int) -> tuple[int, int]:
        used = 0
        while v and v.bit_length() - 1 in self.rows:
            w, u = self.rows[v.bit_length() - 1]
            v, used = v ^ w, used ^ u
        return v, used

    def add(self, v: int, tag: int = 0) -> bool:
        rest, used = self.reduce(v)
        if not rest:
            return False
        self.rows[rest.bit_length() - 1] = rest, used ^ (1 << len(self.added))
        self.added.append(tag)
        return True

    def express(self, v: int) -> list[int] | None:
        """The tags of added vectors with sum v."""
        rest, used = self.reduce(v)
        return (
            None
            if rest
            else [t for i, t in enumerate(self.added) if used >> i & 1]
        )


def rank(vectors: Any) -> int:
    basis = Basis()
    return sum(basis.add(v) for v in vectors)


class Step(NamedTuple):
    cell: Cell
    chain: Chain
    why: tuple[
        Any, ...
    ]  # ("degree",), ("map", m, step), ("add", step, step), ("group", g), ("assumed",)


class Map(NamedTuple):
    source: Cell
    target: Cell
    f: int
    g: int
    columns: tuple[int, ...]
    name: str  # of the fixture: E(n), H(n), P(n) or a composition


class Certificate:
    def __init__(
        self,
        pages: dict[Cell, Page],
        maps: list[Map],
        known: dict[Cell, list[int]],
    ) -> None:
        self.pages, self.maps, self.known = pages, maps, known
        self.steps: list[Step] = []
        self.killed: dict[tuple[Cell, int, int], Basis] = {}
        self.out: dict[tuple[Cell, int], list[int]] = {}
        for m, x in enumerate(maps):
            self.out.setdefault((x.source, x.f), []).append(m)
        self.queue: list[int] = []
        self.top = max(len(p.layers) for p in pages.values())

    def put(
        self, cell: Cell, f: int, k: int, v: int, why: tuple[Any, ...]
    ) -> None:
        """Record that v is killed by 2^k, if it is new."""
        basis = self.killed.setdefault((cell, f, k), Basis())
        if not basis.reduce(v)[0]:
            return
        basis.add(v, len(self.steps))
        self.queue.append(len(self.steps))
        self.steps.append(Step(cell, (f, k, v), why))

    def propagate(self) -> None:
        while self.queue:
            i = self.queue.pop(0)
            cell, (f, k, v), _ = self.steps[i]
            for m in self.out.get((cell, f), []):
                x = self.maps[m]
                if w := apply(list(x.columns), v):
                    self.put(x.target, x.g, k, w, ("map", m, i))

    def start(self) -> None:
        for cell, page in sorted(
            self.pages.items(), key=lambda c: (c[0][1], c[0][0])
        ):
            for f in range(len(page.layers)):
                for k in range(1, self.top):
                    if all(
                        page.onto(e, k) for e in range(f + 1, len(page.layers))
                    ):
                        for v in page.kernel(f, k):
                            self.put(cell, f, k, v, ("degree",))
        for g, (cell, exponents) in enumerate(self.known.items()):
            page = self.pages[cell]
            for k in range(1, self.top):
                expected = 1
                for f in range(len(page.layers)):
                    expected *= page.kernel_card(f, k)
                if 2 ** sum(min(e, k) for e in exponents) != expected:
                    continue
                for f in range(len(page.layers)):
                    for v in page.kernel(f, k):
                        self.put(cell, f, k, v, ("group", g))
        self.propagate()

    def step_for(self, cell: Cell, f: int, k: int, v: int) -> int:
        """The step that says that v is killed by 2^k; assumed if nothing else says it."""
        basis = self.killed.setdefault((cell, f, k), Basis())
        parts = basis.express(v)
        if parts is None:
            self.put(cell, f, k, v, ("assumed",))
            self.propagate()
            return (
                self.killed[cell, f, k].added[-1]
                if self.steps[-1].chain == (f, k, v)
                else self.find(cell, f, k, v)
            )
        if len(parts) == 1 and self.steps[parts[0]].chain[2] == v:
            return parts[0]
        total, last = self.steps[parts[0]].chain[2], parts[0]
        for p in parts[1:]:
            total ^= self.steps[p].chain[2]
            self.steps.append(Step(cell, (f, k, total), ("add", last, p)))
            last = len(self.steps) - 1
        return last

    def find(self, cell: Cell, f: int, k: int, v: int) -> int:
        return next(
            i
            for i, s in enumerate(self.steps)
            if s.cell == cell and s.chain == (f, k, v)
        )


def jordan(page: Page, preferred: Any = None) -> list[Chain]:
    """A basis of all layers by chains c, h0 c, ..., h0^(k-1) c, longest first; `preferred(f, k, c)` chooses the first classes if it can."""
    used = [Basis() for _ in page.layers]
    out: list[Chain] = []
    for k in range(len(page.layers), 0, -1):
        for f in range(len(page.layers)):
            candidates = [
                v
                for v in range(1, 1 << page.dim(f))
                if not page.pow(f, k, v) and page.pow(f, k - 1, v)
            ]
            if preferred:
                candidates.sort(key=lambda v: not preferred(f, k, v))
            for v in candidates:
                chain = [(f + j, page.pow(f, j, v)) for j in range(k)]
                if all(used[g].reduce(w)[0] for g, w in chain):
                    for g, w in chain:
                        used[g].add(w)
                    out.append((f, k, v))
    assert sum(k for _, k, _ in out) == page.total
    return out


def walk(o: Any) -> Iterator[dict[str, Any]]:
    """All mappings in a tree of mappings and lists."""
    if isinstance(o, dict):
        yield o
        for v in o.values():
            yield from walk(v)
    elif isinstance(o, list):
        for v in o:
            yield from walk(v)


def exponents(plain: str) -> list[int] | None:
    """[e, ...] for (Z/2^e) + ..., largest first."""
    out: list[int] = []
    for part in plain.split(" + "):
        m = re.fullmatch(r"\(Z/(\d+)\)\^(\d+)|Z/(\d+)", part.strip())
        if part.strip() == "0":
            continue
        if not m:
            return None
        order, count = (int(m[1]), int(m[2])) if m[1] else (int(m[3]), 1)
        if order & (order - 1):
            return None
        out += [order.bit_length() - 1] * count
    return sorted(out, reverse=True)


def atlas_cells() -> Iterator[tuple[Cell, dict[str, Any]]]:
    """The values of the 2-primary unstable tables in the stems 33 to 50."""
    loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
    for m in walk(
        yaml.load(
            (ROOT / "data/atlas.yaml").read_text(encoding="utf-8"),
            Loader=loader,
        )
    ):
        if (
            m.get("atlas") != "classical_unstable"
            or m.get("base") != {"id": "two_primary"}
            or not isinstance(m.get("cells"), list)
        ):
            continue
        for c in m["cells"]:
            n, i = c["target"].get("n"), c["source"].get("i")
            if n is not None and i is not None and i - n in STEMS:
                yield (n, i - n), c.get("value", {})


def atlas_groups() -> dict[Cell, list[int]]:
    out: dict[Cell, list[int]] = {}
    for cell, value in atlas_cells():
        group = exponents(value.get("plain", "?"))
        if group is not None:
            assert out.setdefault(cell, group) == group, cell
    return out


def atlas_orders() -> dict[Cell, int]:
    """The exponent of 2 in the order, where the atlas has it exactly."""
    out: dict[Cell, int] = {}
    for cell, value in atlas_cells():
        group = exponents(value.get("plain", "?"))
        bounds = (value.get("bounds") or {}).get("order") or {}
        if group is not None:
            order = sum(group)
        elif (
            bounds.get("p") == 2
            and bounds.get("log_min") == bounds.get("log_max") is not None
        ):
            order = bounds["log_min"]
        else:
            continue
        assert out.setdefault(cell, order) == order, cell
    return out


def render_orders() -> str:
    data = json.loads(FIXTURE.read_text(encoding="utf-8"))
    pages = {cell_of(c): Page(rows) for c, rows in data["cells"].items()}
    orders = atlas_orders()
    cells = sorted(
        (c for c in orders if c in pages), key=lambda c: (c[1], c[0])
    )
    wrong = [
        (c, orders[c], pages[c].total)
        for c in cells
        if orders[c] != pages[c].total
    ]
    assert not wrong, (
        f"the order of the atlas is not the size of the last page: {wrong}"
    )
    items = [
        f"⟨{n}, {s}, {orders[n, s]}, ⟨{numbers(numbers(x) for x in pages[n, s].layers)}⟩⟩"
        for n, s in cells
    ]
    return ORDERS_TEMPLATE.format(count=len(items), items=wrap(tree(items)))


ORDERS_TEMPLATE = """import AtlasOfSpheres.Theory.Conditional.UnstableCertificate

/-!
# Conditional: orders of unstable groups at 2 in the stems 33 to 50

*Generated by `scripts/conditional_unstable.py`; do not edit.*

*Conditional.* The order of the 2-primary part of $`\\pi_{{n+s}}(S^n)` for {count} cells $`(n, s)`, from
the last page of the unstable Adams spectral sequence alone (`Page`): no extension enters. The pages
are hypotheses, so nothing here proves an order. Each order is the one in the atlas. For
$`(n, s) = (10, 46), (18, 48), (28, 49), (28, 50), (32, 50), (33, 50)` the atlas gives the order only if
no differential longer than $`d_8` occurs there, and the hypothesis includes that.
-/

namespace AtlasOfSpheres.Conditional.Cells

/-- A cell with its sphere, stem and the exponent of $`2` in the order of its group. -/
structure OrderCell where
  /-- The sphere. -/
  sphere : ℕ
  /-- The stem. -/
  stem : ℕ
  /-- The exponent of the order. -/
  order : ℕ
  /-- The last page. -/
  page : Cell

set_option maxRecDepth 100000 in
/-- The cells. -/
noncomputable def orderCells : Tree OrderCell :=
{items}

set_option maxRecDepth 100000 in
/-- The sizes of the pages are the orders. -/
theorem check_orders : (orderCells.toList.all fun c ↦ c.page.total == c.order) = true := by
  decide +kernel

/-- *Conditional*: the order of each group, if it has that last page. -/
theorem card_of_page {{c : OrderCell}} (hc : c ∈ orderCells.toList) {{G : Type*}} [AddCommGroup G]
    (P : Page G c.page) : Nat.card G = 2 ^ c.order := by
  rw [P.card_eq, eq_of_beq (List.all_eq_true.1 check_orders c hc)]

end AtlasOfSpheres.Conditional.Cells
"""


class World(NamedTuple):
    cells: list[Cell]
    pages: dict[Cell, Page]
    maps: list[Map]
    groups: list[tuple[Cell, list[int]]]
    steps: list[Step]
    chains: list[tuple[Cell, list[int]]]


def cell_of(key: str) -> Cell:
    """The cell of a key "sphere,stem" of the fixture."""
    n, s = key.split(",")
    return int(n), int(s)


def build() -> World:
    data = json.loads(FIXTURE.read_text(encoding="utf-8"))
    pages = {cell_of(c): Page(rows) for c, rows in data["cells"].items()}
    maps = []
    for name, source, target, matrix in data["maps"]:
        a, b = (source[0], source[1]), (target[0], target[1])
        if (
            a in pages
            and b in pages
            and len(matrix) == pages[a].dim(source[2])
            and pages[b].dim(target[2])
        ):
            maps.append(Map(a, b, source[2], target[2], tuple(matrix), name))
    atlas = atlas_groups()
    targets = sorted(
        (
            c
            for c, g in atlas.items()
            if c in pages
            and sorted((k for _, k, _ in jordan(pages[c])), reverse=True) == g
        ),
        key=lambda c: (c[1], c[0]),
    )
    known = {
        c: g
        for k, g in data["given"].items()
        if (c := cell_of(k)) in pages
        and c[1] <= KNOWN_TO
        and sorted((n for _, n, _ in jordan(pages[c])), reverse=True)
        == sorted(g, reverse=True)
    }
    cert = Certificate(pages, maps, known)
    cert.start()
    chains = []
    for c in targets:

        def derived(f: int, k: int, v: int, c: Cell = c) -> bool:
            return cert.killed.get((c, f, k), Basis()).express(v) is not None

        chains.append(
            (c, [cert.step_for(c, *x) for x in jordan(pages[c], derived)])
        )
    return prune(pages, maps, list(known.items()), cert.steps, chains)


def prune(
    pages: dict[Cell, Page],
    maps: list[Map],
    groups: list[tuple[Cell, list[int]]],
    steps: list[Step],
    chains: list[tuple[Cell, list[int]]],
) -> World:
    """Only what the chains need, with new numbers."""
    needed: set[int] = set()
    todo = [i for _, ids in chains for i in ids]
    while todo:
        i = todo.pop()
        if i not in needed:
            needed.add(i)
            why = steps[i].why
            todo += (
                [why[2]]
                if why[0] == "map"
                else list(why[1:])
                if why[0] == "add"
                else []
            )
    order = sorted(needed)
    new = {old: i for i, old in enumerate(order)}
    used_maps = sorted(
        {steps[i].why[1] for i in order if steps[i].why[0] == "map"}
    )
    used_groups = sorted(
        {steps[i].why[1] for i in order if steps[i].why[0] == "group"}
    )
    new_map = {old: i for i, old in enumerate(used_maps)}
    new_group = {old: i for i, old in enumerate(used_groups)}

    def renumber(why: tuple[Any, ...]) -> tuple[Any, ...]:
        match why[0]:
            case "map":
                return "map", new_map[why[1]], new[why[2]]
            case "add":
                return "add", new[why[1]], new[why[2]]
            case "group":
                return "group", new_group[why[1]]
        return why

    out = [
        Step(steps[i].cell, steps[i].chain, renumber(steps[i].why))
        for i in order
    ]
    kept_maps = [maps[m] for m in used_maps]
    kept_groups = [groups[g] for g in used_groups]
    cells = (
        {s.cell for s in out}
        | {c for c, _ in chains}
        | {c for m in kept_maps for c in (m.source, m.target)}
    )
    return World(
        sorted(cells, key=lambda c: (c[1], c[0])),
        pages,
        kept_maps,
        kept_groups,
        out,
        [(c, [new[i] for i in ids]) for c, ids in chains],
    )


def tree(items: list[str]) -> str:
    """A balanced search tree by position (Cells.Tree)."""
    if not items:
        return ".leaf"
    mid = len(items) // 2
    return f"(.node {tree(items[:mid])} {mid} {items[mid]} {tree(items[mid + 1 :])})"


def wrap(text: str, width: int = 100, indent: str = "  ") -> str:
    """Break at spaces."""
    lines = [indent]
    for word in text.split(" "):
        if len(lines[-1]) + len(word) + 1 > width and lines[-1].strip():
            lines.append(indent + "  ")
        lines[-1] += word if not lines[-1].strip() else " " + word
    return "\n".join(lines)


def assumed(w: World, ids: list[int]) -> bool:
    """Does a chain rest on an assumed step?"""
    todo, seen = list(ids), set[int]()
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        why = w.steps[i].why
        if why[0] == "assumed":
            return True
        todo += (
            [why[2]]
            if why[0] == "map"
            else list(why[1:])
            if why[0] == "add"
            else []
        )
    return False


def numbers(xs: Any) -> str:
    return "[" + ", ".join(map(str, xs)) + "]"


def block(items: list[str], indent: str = "  ") -> str:
    """A list, a few items on each line."""
    if not items:
        return indent + "[]"
    lines = [indent + "["]
    for x in items:
        sep = "" if lines[-1].endswith("[") else " "
        if len(lines[-1]) + len(sep) + len(x) + 1 > 100 and not lines[
            -1
        ].endswith("["):
            lines.append(indent + " ")
            sep = ""
        lines[-1] += sep + x + ","
    lines[-1] = lines[-1][:-1] + "]"
    return "\n".join(lines)


def why_term(why: tuple[Any, ...]) -> str:
    """The reason of a step as a term of `Why`."""
    return f".{why[0]}" + "".join(f" {x}" for x in why[1:])


def render(w: World) -> str:
    index = {c: i for i, c in enumerate(w.cells)}
    cells = [
        f"⟨{numbers(numbers(layer) for layer in w.pages[c].layers)}⟩"
        for c in w.cells
    ]
    maps = [
        f"⟨{index[m.source]}, {index[m.target]}, {m.f}, {m.g}, {numbers(m.columns)}⟩"
        for m in w.maps
    ]
    groups = [f"({index[c]}, {numbers(g)})" for c, g in w.groups]
    steps = [
        f"⟨{index[s.cell]}, ⟨{s.chain[0]}, {s.chain[1]}, {s.chain[2]}⟩, {why_term(s.why)}⟩"
        for s in w.steps
    ]
    chains = [f"({index[c]}, {numbers(ids)})" for c, ids in w.chains]
    derived = [index[c] for c, ids in w.chains if not assumed(w, ids)]
    count = sum(s.why[0] == "assumed" for s in w.steps)
    return TEMPLATE.format(
        targets=len(w.chains),
        derived=len(derived),
        cells=len(w.cells),
        cell_count=len(w.cells),
        maps=len(w.maps),
        groups=len(w.groups),
        steps=len(w.steps),
        step_count=len(w.steps),
        assumed=count,
        names=block([f"({n}, {s})" for n, s in w.cells]),
        cell_data=wrap(tree(cells)),
        map_data=wrap(tree(maps)),
        map_names=block([f'"{m.name}"' for m in w.maps]),
        group_data=wrap(tree(groups)),
        step_data=wrap(tree(steps)),
        chain_data=block(chains),
        derived_data=block([str(i) for i in derived]),
    )


TEMPLATE = """import AtlasOfSpheres.Theory.Conditional.UnstableCertificate
import AtlasOfSpheres.Theory.Conditional.UnstableStems

/-!
# Conditional: unstable groups at 2 in the stems 33 to 50

*Generated by `scripts/conditional_unstable.py`; do not edit.*

*Conditional.* The 2-primary parts of {targets} groups $`\\pi_{{n+s}}(S^n)`, $`33 \\le s \\le 50`, if the
hypotheses `World.Hypotheses` hold: the last page of the unstable Adams spectral sequence of each of
{cells} cells, {maps} maps between layers, {groups} known groups in the stems to $`32`, and {assumed}
statements that a class is killed by a power of $`2`, which are *assumed*. None of this is proved in
Lean, so nothing here proves a group, and no statement of the atlas uses this file.

The pages, `h0` and the maps are computed by our own programs (`proofs/unstable-groups.md`, §§21 to
23); they rest on stable differentials of Lin, Wang and Xu. The cells whose group is stated are those
where the group in the atlas is the one that `h0` on the last page gives, so no hidden extension occurs
in any of them; {derived} of them need no assumed statement (`derived`). The other cells occur as the
sources and targets of maps.

* `names`: the sphere and the stem of each cell.
* `world`: the data; `mapNames`: what its maps are.
* `check_world`: the data pass the check.
* `groups`: *the groups*, for any family with these pages.
* `sphere_groups`: the same for the groups of spheres.
-/

namespace AtlasOfSpheres.Conditional.Cells

/-- The sphere $`n` and the stem $`s` of each cell. -/
def names : List (ℕ × ℕ) :=
{names}

set_option maxRecDepth 100000 in
/-- What each map of `world` is, in order: the suspension `E`, the Hopf invariant `H` or the map `P`
of the EHP sequence with the sphere it starts from, or a composition with a fixed class (`x∘-` or
`-∘x`, the class as sphere, stem, filtration and number). -/
def mapNames : List String :=
{map_names}

set_option maxRecDepth 100000 in
/-- The data. -/
noncomputable def world : World where
  cells :=
{cell_data}
  cellCount := {cell_count}
  maps :=
{map_data}
  groups :=
{group_data}
  steps :=
{step_data}
  stepCount := {step_count}
  chains :=
{chain_data}

/-- The cells whose group needs no assumed statement. -/
def derived : List ℕ :=
{derived_data}

set_option maxRecDepth 100000 in
/-- The data pass the check. -/
theorem check_world : world.check = true := by decide +kernel

/-- *Conditional*: the group of each cell with chains. -/
theorem groups {{G : ℕ → Type*}} [∀ i, AddCommGroup (G i)] (H : world.Hypotheses G) :
    ∀ c ∈ world.chains, Nonempty (G c.1 ≃+
      ∀ i : Fin (world.towers c.2).length, ZMod (2 ^ ((world.towers c.2).get i).length)) :=
  World.nonempty_addEquiv H check_world

/-- The 2-primary part of the group of the cell number `i`. -/
abbrev SphereCell (i : ℕ) : Type :=
  Two (Unstable.Pi (names.getD i (2, 0)).2 ((names.getD i (2, 0)).1 - 2))

/-- *Conditional*: the 2-primary parts of the groups of spheres. -/
theorem sphere_groups (H : world.Hypotheses SphereCell) :
    ∀ c ∈ world.chains, Nonempty (SphereCell c.1 ≃+
      ∀ i : Fin (world.towers c.2).length, ZMod (2 ^ ((world.towers c.2).get i).length)) :=
  groups H

end AtlasOfSpheres.Conditional.Cells
"""


def values(
    w: World, chains: dict[Cell, list[Chain]], m: Map
) -> list[list[int]]:
    """For each chain of the source the coefficients of the image of its generator, without hidden extensions on either side."""
    source, target = w.pages[m.source], w.pages[m.target]
    out = []
    for f, k, v in chains[m.source]:
        coefficients = [0] * len(chains[m.target])
        if f <= m.f < f + k:
            d = m.f - f
            basis = Basis()
            for t, (ft, kt, c) in enumerate(chains[m.target]):
                if ft + d <= m.g < ft + kt and kt - (m.g - ft) <= k - d:
                    basis.add(target.pow(ft, m.g - ft, c), t)
            found = basis.express(apply(list(m.columns), source.pow(f, d, v)))
            assert found is not None, f"no model for the map {m}"
            for t in found:
                coefficients[t] = 1 << (m.g - chains[m.target][t][0] - d)
        out.append(coefficients)
    return out


def render_model(w: World) -> str:
    chains = {c: jordan(w.pages[c]) for c in w.cells}
    towers = [
        numbers(f"⟨{f}, {k}, {v}⟩" for f, k, v in chains[c]) for c in w.cells
    ]
    images = [
        numbers(numbers(row) for row in values(w, chains, m)) for m in w.maps
    ]
    return MODEL_TEMPLATE.format(
        chain_data=wrap(tree(towers)), value_data=wrap(tree(images))
    )


MODEL_TEMPLATE = """import AtlasOfSpheres.Theory.Conditional.UnstableCellsData
import AtlasOfSpheres.Theory.Conditional.UnstableCellsModel

/-!
# A model of the hypotheses on the unstable groups

*Generated by `scripts/conditional_unstable.py`; do not edit.*

The hypotheses of `Cells.world` do not contradict each other (`exists_model`): there are groups with
all the last pages, maps and known groups, in which the assumed statements hold. The groups are
those without hidden extensions; they are not the groups of spheres.
-/

namespace AtlasOfSpheres.Conditional.Cells

set_option maxRecDepth 100000 in
/-- The chains of the cells and the images of their generators. -/
noncomputable def model : Model where
  chains :=
{chain_data}
  values :=
{value_data}

set_option maxRecDepth 100000 in
/-- The model passes the check. -/
theorem check_model : world.checkModel model = true := by decide +kernel

/-- *The hypotheses do not contradict each other.* -/
theorem exists_model :
    ∃ (G : ℕ → Type) (_ : ∀ i, AddCommGroup (G i)), Nonempty (world.Hypotheses G) :=
  world.exists_model model check_model

end AtlasOfSpheres.Conditional.Cells
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    w = build()
    text = render(w)
    kinds: dict[str, int] = {}
    for s in w.steps:
        kinds[s.why[0]] = kinds.get(s.why[0], 0) + 1
    free = sum(not assumed(w, ids) for _, ids in w.chains)
    print(
        f"{len(w.chains)} groups, {free} without assumptions, {len(w.cells)} cells, {len(w.maps)} maps, {len(w.groups)} known groups; {kinds}"
    )
    for path, text_of in (
        (OUT, text),
        (MODEL, render_model(w)),
        (ORDERS, render_orders()),
    ):
        if args.write:
            path.write_text(text_of, encoding="utf-8")
        elif text_of != path.read_text(encoding="utf-8"):
            sys.exit(f"{path.name} differs; run with --write")


if __name__ == "__main__":
    main()
