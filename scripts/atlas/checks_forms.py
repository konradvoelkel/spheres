"""The real forms of the simple groups (SPEC §3.17): each has a maximal compact subgroup K and is homeomorphic to
K × ℝ^d. The checks compare the dimensions, so that a wrong factor or a wrong number does not pass."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

from .checks_names import _citations, _verification, unknown
from .findings import Finding, Findings, items
from .model import Atlas

EXCEPTIONAL = {2: 14, 4: 52, 6: 78, 7: 133, 8: 248}
# The dimension of the compact group of size n, per atlas.
DIMENSION: dict[str, Callable[[int], int | None]] = {
    "classical_su": lambda n: n * n - 1,
    "classical_so": lambda n: n * (n - 1) // 2,
    "classical_sp": lambda n: n * (2 * n + 1),
    "classical_exceptional": EXCEPTIONAL.get,
}


def dimension(factor: dict[str, Any]) -> int | None:
    """None for a member of a family (n is an expression) and for a group that does not exist."""
    n, f = factor.get("n"), DIMENSION.get(str(factor.get("atlas")))
    return f(n) if f and isinstance(n, int) else None


def check_forms(A: Atlas, d: dict[str, Any]) -> Findings:
    seen: set[str] = set()
    for i, tb in items(d, "real_forms"):
        P = ("real_forms", i)
        yield from _citations(A, tb.get("citations"), P)
        yield from _verification(tb, P)
        for j, form in enumerate(tb.get("forms") or []):
            Q = (*P, "forms", j)
            name = str(form.get("name"))
            if name in seen:
                yield Finding("E105", f"{name!r} is listed twice", (*Q, "name"))
            seen.add(name)
            yield from _form(A, form, Q)


def _form(A: Atlas, form: dict[str, Any], P: tuple[Any, ...]) -> Findings:
    factors = form.get("factors") or []
    dims = []
    for where, f in [
        ("compact", form.get("compact") or {}),
        *(("factors", f) for f in factors),
    ]:
        aid = f.get("atlas")
        if aid not in A.atlases:
            yield from unknown(A, "atlas", aid, (*P, where))
            return
        dim = dimension(f)
        if dim is None and isinstance(f.get("n"), int):
            yield Finding(
                "E105", f"no compact group {aid} {f.get('n')}", (*P, where)
            )
            return
        dims.append(dim)
    if None in dims:  # a family: nothing to add up
        return
    total, *parts = [x for x in dims if x is not None]
    k = sum(parts) + form.get("circles", 0)
    e = form.get("euclidean")
    if e is None:
        yield Finding(
            "E105", "the dimension of the Euclidean factor is missing", P
        )
        return
    if k + e != total:
        yield Finding(
            "E105",
            f"dim K = {k} and the Euclidean factor {e} do not add up to {total}",
            (*P, "euclidean"),
        )
    if "index" in form and form["index"] != e - k:
        yield Finding(
            "E105",
            f"the index is {e} - {k} = {e - k}, not {form['index']}",
            (*P, "index"),
        )
