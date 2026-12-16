"""The frontier: cells of the atlases without a known value, ranked for a systematic literature search.

Reads the browser bundle (`build/atlas-bundle.json`, from `build_browser_data.py`) and lists, per atlas and base,
the cells of the display window whose value is not known: either nothing is recorded there (`empty`), or the
atlas records it as open or conjectural (`open`). A cell ranks higher when

- known cells surround it (it lies on the edge of what is known, not deep in the dark),
- another atlas says something about it (a map carries a proved value to it; through an isomorphism the
  cell is not unknown at all but `derivable`, and the atlas should derive it),
- the atlas already holds a bound, a constraint or a conjecture there,
- it is small (low stem, low sphere): small cells are more likely to have been computed somewhere,
- its base is one of the main ones (ℂ, ℝ, integral, perfect fields, C₂, ℓ-adic).

Searches are recorded, by whoever does them, in a local file (default
`research/literature/frontier-searches.yaml`, gitignored like the rest of the campaign data):

    - cell: classical_unstable integral n=3 i=50
      on: '2026-12-05'
      by: claude-opus-5-5
      outcome: found        # found | not_found | partial
      where: 'Toda 1962, Table 5'   # for found/partial: a lead to read
      note: ''

A cell with a `found` or `not_found` record is left out of the list (it is a lead, or the search is done);
`--all` shows it anyway, with its last outcome. "not_found" means "no source found by our search on that
date", never "unknown to mathematics".

    uv run python scripts/frontier.py                       # the top 40 over all atlases
    uv run python scripts/frontier.py --atlas classical_unstable --base integral --top 20
    uv run python scripts/frontier.py --json build/frontier.json
"""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Iterable
from pathlib import Path
from typing import Any

from ruamel.yaml import YAML

ROOT = Path(__file__).resolve().parent.parent
OPEN = ("open_unknown", "conjecture")
MAIN_BASES = {"C", "R", "integral", "perfect_field", "C2", "l_adic"}
DONE = ("found", "not_found")


def cell_label(atlas: str, base: str, cell: dict[str, Any]) -> str:
    """The stable name of a cell for the searches file: atlas, base and its target and source keys."""
    keys = {**cell.get("target", {}), **cell.get("source", {})}
    return f"{atlas} {base} " + " ".join(f"{k}={v}" for k, v in keys.items())


def _value(cell: dict[str, Any], base: str) -> dict[str, Any] | None:
    view = cell.get("view", {})
    return (view.get("sections") or {}).get(base) or (
        view.get("sheaf") or {}
    ).get(base)


def ancestors(bundle: dict[str, Any]) -> dict[str, set[str]]:
    """Every base of the bundle's vocabulary with the bases it specializes, itself included."""
    bases = {
        str(b["id"]): b
        for b in (bundle.get("vocabularies") or {}).get("bases") or []
    }
    out: dict[str, set[str]] = {}
    for bid in bases:
        seen, todo = {bid}, [bid]
        while todo:
            for parent in bases.get(todo.pop(), {}).get("specializes") or []:
                if parent not in seen:
                    seen.add(parent)
                    todo.append(parent)
        out[bid] = seen
    return out


def _said(
    cell: dict[str, Any],
    base: str,
    anc: dict[str, set[str]] | None = None,
    maps: dict[str, dict[str, Any]] | None = None,
) -> tuple[list[str], bool]:
    """What other atlases say about the cell over this base: the maps carrying a proved value without a `?`,
    and whether one of them is an isomorphism there (then the value is derivable by transport, not unknown).

    A link's `at_base` is a base of the map's source atlas. The cell over `base` is reached from it when the cell
    is the map's source over that base, or when the map sends that base to `base`. An isomorphism counts only
    unqualified and over that source base or a base it specializes (an isomorphism over fields of characteristic
    0 says nothing over a perfect field)."""
    maps_, iso = [], False
    for lnk in cell.get("links", []):
        src = lnk.get("at_base")
        if lnk.get("dir") == "in":
            to = ((maps or {}).get(str(lnk.get("map"))) or {}).get("to_base")
            if not (src == base if to == "same" else to in (None, base)):
                continue
        elif src not in (base, None):
            continue
        else:
            src = base
        val = lnk.get("value")
        if not val or "?" in val or lnk.get("value_status") in OPEN:
            continue
        maps_.append(str(lnk.get("map")))
        if any(
            pr.get("property") == "iso"
            and pr.get("status") not in OPEN
            and not pr.get("qualifier")
            and (
                anc is None
                or pr.get("base") is None
                or pr["base"] in anc.get(str(src), {str(src)})
            )
            for pr in lnk.get("props") or []
        ):
            iso = True
    return sorted(set(maps_)), iso


def _rate(
    cell: dict[str, Any],
    value: dict[str, Any] | None,
    neighbours: int,
    said: tuple[list[str], bool],
    base: str,
    size: int,
) -> tuple[float, dict[str, Any]]:
    """How promising an unknown cell is over a base, and what its row says about it."""
    maps, iso = said
    bounded = bool(cell.get("constraints")) or bool(
        value and value.get("latex") not in (None, "?")
    )
    score = (
        3.0 * neighbours
        + 1.5 * min(len(maps), 2)
        + 2.0 * bounded
        + (1.0 if value else 0.0)
        + (1.5 if base in MAIN_BASES else 0.0)
        - 0.12 * size
    )
    why = []
    if neighbours:
        why.append(f"{neighbours} known neighbour{'s' * (neighbours > 1)}")
    if maps:
        why.append("values from " + ", ".join(maps[:3]))
    if bounded:
        why.append("bound or constraint recorded")
    if value:
        why.append(f"recorded {value['status'].replace('_', ' ')}")
    return score, {
        "kind": "derivable" if iso else ("open" if value else "empty"),
        "value": value.get("plain") if value else None,
        "score": round(score, 2),
        "why": "; ".join(why) or "inside the window, nothing near",
    }


def frontier(
    bundle: dict[str, Any],
    atlases: Iterable[str] | None = None,
    bases: Iterable[str] | None = None,
) -> list[dict[str, Any]]:
    """Every unknown cell of the display windows, one row per cell (its bases listed), best first."""
    want_a = set(atlases) if atlases else None
    want_b = set(bases) if bases else None
    anc = ancestors(bundle)
    vmaps = {
        str(m["id"]): m
        for m in (bundle.get("vocabularies") or {}).get("maps") or []
    }
    rows: list[dict[str, Any]] = []
    for a in bundle["atlases"]:
        if want_a and a["id"] not in want_a:
            continue
        mode = next(iter(a["modes"]))
        cells = [(pg["key"], c) for pg in a["pages"] for c in pg["cells"]]
        abases = [b for b in a["bases"] if not want_b or b in want_b]
        known: dict[str, set[tuple[str, int, int]]] = {b: set() for b in abases}
        for pk, c in cells:
            x, y = c["xy"][mode]
            for b in abases:
                v = _value(c, b)
                if v and v["status"] not in OPEN:
                    known[b].add((pk, x, y))
        for pk, c in cells:
            x, y = c["xy"][mode]
            unknown = [b for b in abases if (pk, x, y) not in known[b]]
            if not unknown:
                continue
            rated = []
            for base in unknown:
                adj = sum(
                    (pk, x + dx, y + dy) in known[base]
                    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
                )
                said = _said(c, base, anc, vmaps)
                score, row = _rate(
                    c, _value(c, base), adj, said, base, abs(x) + abs(y)
                )
                rated.append((score, base, row))
            # of equally promising bases the first one
            _, base, row = max(rated, key=lambda r: r[0])
            rows.append(
                {
                    "cell": cell_label(a["id"], base, c),
                    "atlas": a["id"],
                    "base": base,
                    "bases": unknown,
                    "group_tex": c["group_tex"],
                    **row,
                }
            )
    rows.sort(key=lambda r: (-r["score"], r["cell"]))
    return rows


def load_searches(path: Path) -> dict[str, dict[str, Any]]:
    """The last search record per cell (later records win)."""
    if not path.exists():
        return {}
    doc = YAML(typ="safe").load(path.read_text(encoding="utf-8")) or []
    last: dict[str, dict[str, Any]] = {}
    for rec in doc:
        last[str(rec["cell"])] = rec
    return last


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument(
        "--bundle", type=Path, default=ROOT / "build/atlas-bundle.json"
    )
    ap.add_argument(
        "--searches",
        type=Path,
        default=ROOT / "research/literature/frontier-searches.yaml",
    )
    ap.add_argument("--atlas", action="append")
    ap.add_argument("--base", action="append")
    ap.add_argument("--top", type=int, default=40)
    ap.add_argument(
        "--all", action="store_true", help="also cells already searched"
    )
    ap.add_argument(
        "--json", type=Path, help="write the whole ranked list as JSON"
    )
    args = ap.parse_args(argv)
    if not args.bundle.exists():
        print(
            f"frontier: no bundle at {args.bundle}; run build_browser_data.py first",
            file=sys.stderr,
        )
        return 2
    bundle = json.loads(args.bundle.read_text(encoding="utf-8"))
    rows = frontier(bundle, args.atlas, args.base)
    searched = load_searches(args.searches)
    for r in rows:
        if r["cell"] in searched:
            r["searched"] = searched[r["cell"]]
    if not args.all:
        rows = [
            r for r in rows if r.get("searched", {}).get("outcome") not in DONE
        ]
    if args.json:
        args.json.write_text(
            json.dumps(rows, ensure_ascii=False, indent=1, default=str),
            encoding="utf-8",
        )
    kinds = {
        k: sum(r["kind"] == k for r in rows)
        for k in ("empty", "open", "derivable")
    }
    print(
        f"frontier: {len(rows)} unknown cells ({kinds['empty']} empty, {kinds['open']} recorded open, "
        f"{kinds['derivable']} derivable by an isomorphism from another atlas); {len(searched)} searched"
    )
    for r in rows[: args.top]:
        s = r.get("searched")
        mark = f"  [{s['outcome']} {s.get('on', '')}]" if s else ""
        more = f" (+{len(r['bases']) - 1} bases)" if len(r["bases"]) > 1 else ""
        print(
            f"{r['score']:6.2f}  {r['cell'] + more:<58} {r['kind']:<9} {r['why']}{mark}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
