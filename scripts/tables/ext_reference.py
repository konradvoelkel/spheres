"""Reference tables of Ext over the Steenrod algebra at 2, cut from published data files, for comparison.

The atlas computes its Ext tables itself (scripts/tables/ext_motivic.py); these files are what others computed, kept to the
same range so that tests/test_ext_reference.py can compare the two class by class. Each output file names its source,
its licence (CC BY 4.0 for all of them) and what was changed: only rows with t = stem + f <= TOP are kept, and only
the columns the comparison reads.

The inputs are downloaded by hand from Zenodo into a directory of their own (they are not in the repository):

    uv run python scripts/tables/ext_reference.py DIR

where DIR has the subdirectories 6987157 (Isaksen-Wang-Xu, Adams charts), 7865526 (Lin, S0_AdamsE2_csv.zip) and
8021736 (Beauvais-Feisthauer-Chatham-Chua, rank.csv). A missing subdirectory is skipped with a message.
"""

from __future__ import annotations

import csv
import io
import json
import sys
import zipfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data" / "ext"
TOP = 60
STEMS = 60  # the stems whose classes are counted beyond t = TOP
EINFTY = 95  # the last stem of the E_infinity page (Isaksen, Wang and Xu claim it complete to stem 90)

IWX = {
    "authors": "Daniel C. Isaksen, Guozhen Wang, Zhouli Xu",
    "title": "Classical and C-motivic Adams charts",
    "doi": "10.5281/zenodo.6987156",
    "record": "https://zenodo.org/records/6987157",
    "license": "CC-BY-4.0",
}


LIN = {
    "authors": "Weinan Lin",
    "title": "Cohomology of the Mod 2 Steenrod algebra",
    "version": "t261.2",
    "doi": "10.5281/zenodo.7786289",
    "record": "https://zenodo.org/records/7865526",
    "license": "CC-BY-4.0",
    "file": "S0_AdamsE2_csv.zip, csv/S0_AdamsE2_basis.csv",
}


def _changes(what: str) -> str:
    return f"cut to t = stem + f <= {TOP}; {what}"


def iwx_einfty(src: Path) -> dict[str, Any]:
    """The classical E_infinity page in the stems 30 to EINFTY; `scripts/tables/low_stems.py` has our own for the stems before."""
    with (src / "Adams-classical-Einfty.csv").open(
        newline="", encoding="utf-8"
    ) as fh:
        rows = [
            [
                int(r["stem"]),
                int(r["Adams filtration"]),
                " ".join(r["name"].split()),
                *(
                    " ".join(r[f"{h}{x}"].split())
                    for h in ("h0", "h1", "h2")
                    for x in ("info", "target")
                ),
            ]
            for r in csv.DictReader(fh)
            if 30 <= int(r["stem"]) <= EINFTY
        ]
    return {
        **IWX,
        "file": "Adams-classical-Einfty.csv",
        "changes": f"cut to the stems 30 to {EINFTY}; columns stem, Adams filtration, name, and info and target of the extensions by h0, h1 "
        "and h2 (info h: hidden, p: not known)",
        "columns": [
            "stem",
            "f",
            "name",
            "h0info",
            "h0",
            "h1info",
            "h1",
            "h2info",
            "h2",
        ],
        "rows": rows,
    }


def iwx(src: Path) -> list[tuple[str, dict[str, Any]]]:
    out: list[tuple[str, dict[str, Any]]] = [
        ("iwx-classical-einfty-2.json", iwx_einfty(src))
    ]
    classical = []
    with (src / "Adams-classical-E2.csv").open(
        newline="", encoding="utf-8"
    ) as fh:
        for r in csv.DictReader(fh):
            s, f = int(r["stem"]), int(r["Adams filtration"])
            if s + f <= TOP:
                classical.append(
                    [
                        s,
                        f,
                        r["name"],
                        r["h0info"] == "loc",
                        r["h0target"],
                        r["h1target"],
                        r["h2target"],
                    ]
                )
    out.append(
        (
            "iwx-classical-e2-2.json",
            {
                **IWX,
                "file": "Adams-classical-E2.csv",
                "changes": _changes(
                    "columns stem, Adams filtration, name, whether h0info is loc, h0target, h1target, h2target"
                ),
                "columns": [
                    "stem",
                    "f",
                    "name",
                    "h0_periodic",
                    "h0",
                    "h1",
                    "h2",
                ],
                "rows": classical,
            },
        )
    )
    motivic = []
    with (src / "Adams-motivic-E2.csv").open(
        newline="", encoding="utf-8"
    ) as fh:
        for r in csv.DictReader(fh):
            s, f = int(r["stem"]), int(r["Adams filtration"])
            if s + f <= TOP:
                motivic.append(
                    [
                        s,
                        f,
                        int(r["weight"]),
                        int(r["tautorsion"]),
                        r["name"],
                        r["h1target"] == "loc",
                        r["h0info"],
                        r["h0target"],
                        r["h1info"],
                        r["h1target"],
                        r["h2info"],
                        r["h2target"],
                    ]
                )
    out.append(
        (
            "iwx-motivic-c-e2-2.json",
            {
                **IWX,
                "file": "Adams-motivic-E2.csv",
                "changes": _changes(
                    "columns stem, Adams filtration, weight, tautorsion, name, whether h1target is loc, h0info, h0target, "
                    "h1info, h1target, h2info, h2target"
                ),
                "columns": [
                    "stem",
                    "f",
                    "w",
                    "tautorsion",
                    "name",
                    "h1_periodic",
                    "h0_tau",
                    "h0",
                    "h1_tau",
                    "h1",
                    "h2_tau",
                    "h2",
                ],
                "rows": motivic,
            },
        )
    )
    # the machine table lists every class, the h1-towers too, and reaches further
    stems: dict[int, list[int]] = {}
    last = 0
    with (src / "Adams-motivic-E2-machine.csv").open(
        newline="", encoding="utf-8"
    ) as fh:
        for r in csv.DictReader(fh):
            s, f = int(r["stem"]), int(r["Adams filtration"])
            last = max(last, s + f)
            if 1 <= s <= STEMS:
                n = stems.setdefault(s, [0, 0, 0])
                n[0] += 1
                n[1] += int(r["tautorsion"]) > 0
                n[2] = max(n[2], f)
    out.append(
        (
            "iwx-motivic-c-e2-stems-2.json",
            {
                **IWX,
                "file": "Adams-motivic-E2-machine.csv",
                "changes": f"the classes with 1 <= stem <= {STEMS} counted per stem, over the whole range of the file",
                "tmax": last,
                "columns": ["stem", "classes", "tau_torsion", "top_f"],
                "rows": [[k, *v] for k, v in sorted(stems.items())],
            },
        )
    )
    return out


def _ranks(counts: dict[tuple[int, int], int]) -> list[list[int]]:
    return [[m, f, n] for (m, f), n in sorted(counts.items()) if n]


def lin(src: Path) -> list[tuple[str, dict[str, Any]]]:
    counts: dict[tuple[int, int], int] = {}
    stems: dict[int, list[int]] = {}
    last = 0
    with (
        zipfile.ZipFile(src / "S0_AdamsE2_csv.zip") as z,
        z.open("csv/S0_AdamsE2_basis.csv") as raw,
    ):
        for r in csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8")):
            s, t = int(r["s"]), int(r["t"])
            if t <= TOP:
                counts[(t - s, s)] = counts.get((t - s, s), 0) + 1
            last = max(last, t)
            if 1 <= t - s <= STEMS:
                n = stems.setdefault(t - s, [0, 0])
                n[0] += 1
                n[1] = max(n[1], s)
    return [
        (
            "lin-classical-e2-stems-2.json",
            {
                **LIN,
                "changes": f"the basis rows with 1 <= stem <= {STEMS} counted per stem, over the whole range of the file",
                "tmax": last,
                "columns": ["stem", "classes", "top_f"],
                "rows": [[k, *v] for k, v in sorted(stems.items())],
            },
        ),
        (
            "lin-classical-e2-rank-2.json",
            {
                **LIN,
                "changes": _changes(
                    "the basis rows counted per bidegree (stem = t - s, f = s)"
                ),
                "columns": ["stem", "f", "rank"],
                "rows": _ranks(counts),
            },
        ),
    ]


def bcc(src: Path) -> list[tuple[str, dict[str, Any]]]:
    counts: dict[tuple[int, int], int] = {}
    with (src / "rank.csv").open(newline="", encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            m, f = int(r["stem"]), int(r["Adams_filtration"])
            if m + f <= TOP:
                counts[(m, f)] = int(r["rank"])
    return [
        (
            "bcc-classical-e2-rank-2.json",
            {
                "authors": "Joey Beauvais-Feisthauer, Hood Chatham, Dexter Chua",
                "title": "The E2 page of the 2-primary Adams spectral sequence in a large range",
                "version": "1.0.1",
                "doi": "10.5281/zenodo.7339847",
                "record": "https://zenodo.org/records/8021736",
                "license": "CC-BY-4.0",
                "file": "rank.csv",
                "changes": _changes("rows of rank 0 left out"),
                "columns": ["stem", "f", "rank"],
                "rows": _ranks(counts),
            },
        )
    ]


SOURCES = {
    "6987157": ("Isaksen-Wang-Xu", iwx),
    "7865526": ("Lin", lin),
    "8021736": ("Beauvais-Feisthauer-Chatham-Chua", bcc),
}


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__.strip().splitlines()[-4], file=sys.stderr)
        return 2
    src = Path(argv[1])
    jobs = []
    for sub, (who, read) in SOURCES.items():
        if (src / sub).is_dir():
            jobs += read(src / sub)
        else:
            print(f"ext_reference: no {sub}/, {who} skipped", file=sys.stderr)
    for name, obj in jobs:
        (DATA / name).write_text(
            json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n",
            encoding="utf-8",
        )
        print(f"ext_reference: wrote data/ext/{name} ({len(obj['rows'])} rows)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
