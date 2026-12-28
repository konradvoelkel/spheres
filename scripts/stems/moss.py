"""The hypotheses of Moss's convergence theorem, decided from the facts of the engine.

    uv run python scripts/stems/moss.py --tables DIR --cofibre DIR --products DIR --more-products DIR --max-stem 96 --facts FACTS.csv.gz --triple "h3^2, h0, h1"
    uv run python scripts/stems/moss.py ... --count

Theorem (R. M. F. Moss, Secondary compositions and the Adams spectral sequence, Math. Z. 115 (1970), Theorem 1.2, p. 285; over C and in general
Belmont and Kong, arXiv 2112.08689v2, Theorem 1.1 with Definition 2.4). Let a, b, c be permanent cycles that detect alpha, beta, gamma, with

    (1) a b = 0 and b c = 0 on E_r,
    (2) alpha beta = 0 and beta gamma = 0 in homotopy,
    (3) for (s, f, w) the degree of a b, and the same for b c: every element of E_m in stem s + 1, filtration f' and weight w is a permanent
        cycle, where 0 <= f' <= f - r and m = f - f' + 1.

Then the Massey product <a, b, c> on E_r contains a permanent cycle that detects an element of <alpha, beta, gamma>.

(3) says that no differential crosses: d_t(x) with t >= m ends above filtration f, and x starts at least r below f.

THE PROGRAM DECIDES (1), (3) and that a, b, c are permanent cycles. IT DOES NOT SEE (2), nor which alpha is meant, nor the Massey product.
Its verdicts are

    holds   each of these conditions is proved
    fails   one of them is proved to be false
    open    neither, with the first things that are missing

"holds" is never said when a fact is missing: what the engine does not know is a set that is too large. Facts that rest on the rule `product`
(the full Leibniz rule, `research/stems-procedure.md` §11) are refused.
"""

from __future__ import annotations

import csv
import gzip
import json
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import Path

from cofibre_transport import Ext
from spectra_engine import INF, Deg, Engine, Fact, Spectrum, plus
from spectra_replay import Replay
from spectra_tables import Data, Words, arguments

HOLDS, FAILS, OPEN = "holds", "fails", "open"
WORDS = 100  # stem + filtration up to which a factor of a product may be a sum of words

type Reason = tuple[str, str]  # verdict, text
type Class = tuple[Deg, int]


def worst(verdicts: Iterable[str]) -> str:
    """One false condition is enough to fail, else one unknown is enough to be open."""
    found = set(verdicts)
    return FAILS if FAILS in found else OPEN if OPEN in found else HOLDS


@dataclass(frozen=True)
class Answer:
    page: int
    verdict: str
    reasons: tuple[Reason, ...]  # those that are not "holds"


def read_facts(path: Path) -> tuple[list[Fact], int]:
    """The facts about the sphere, and the largest number of any fact. Stops at a fact by the full Leibniz rule, wherever it is."""
    out, last = [], 0
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt") as fh:
        for r in csv.DictReader(fh):
            if r["rule"] == "product":
                raise SystemExit(
                    f"{path}: fact {r['id']} rests on the full Leibniz rule"
                )
            last = int(r["id"])
            if r["spectrum"] == "S":
                deg = int(r["stem"]), int(r["filtration"]), int(r["weight"])
                x, page = int(r["vector"]), int(r["page"])
                value = int(r["value"], 16)
                out.append(
                    Fact(
                        last,
                        r["kind"],
                        "S",
                        deg,
                        x,
                        page,
                        value,
                        r["rule"],
                        (),
                        (),
                    )
                )
    return out, last


def tell(engine: Engine, facts: Iterable[Fact], last: int) -> None:
    replay = Replay(engine, ())
    for f in facts:
        replay.tell(f)
    # what the engine still works out gets numbers above those that were read
    filler = Fact(0, "", "S", (0, 0, 0), 0, 0, 0, "", (), ())
    engine.facts.extend([filler] * last)


class Moss:
    """`studied`: what `weights` gives; `last`: the last stem in which the engine has looked at the sphere."""

    def __init__(
        self,
        engine: Engine,
        s: Spectrum,
        studied: dict[int, list[int]],
        last: int,
    ) -> None:
        self.engine, self.s = engine, s
        self.studied, self.last = studied, last
        self.crossings: dict[tuple[Deg, int], tuple[Reason, ...]] = {}
        self.left: dict[Class, tuple[tuple[int, ...], bool]] = {}
        # permanent cycles that are taken from elsewhere, for the entries a, b, c only
        self.given: set[Class] = set()

    def weight(self, n: int, w: int) -> int | None:
        """The next weight from w on that is on the list: tau is an isomorphism in between, in the stems n - 1 to n + 1. None: Ext is zero there."""
        return min((v for v in self.studied.get(n, ()) if v >= w), default=None)

    def raised(self, deg: Deg, x: int, w: int) -> int:
        """x = tau^k y, k = w - weight of x, where tau^k is an isomorphism: y."""
        tau = self.engine.map_named("tau") if w > deg[2] else None
        while deg[2] < w:
            assert tau is not None
            up = deg[0], deg[1], deg[2] + 1
            table = tau.table(up)
            assert table is not None
            assert table.count(x) == 1
            x, deg = table.index(x), up
        return x

    def permanent(self, deg: Deg, x: int) -> str:
        if not x or deg[0] == 0 or (deg, x) in self.given:
            return HOLDS
        w = self.weight(deg[0], deg[2])
        if deg[0] > self.last or w is None:
            return OPEN
        x, deg = self.raised(deg, x, w), (deg[0], deg[1], w)
        if self.s.life(deg, x) == INF:
            return HOLDS
        return FAILS if self.s.end(deg, x) < INF else OPEN

    def zero(self, deg: Deg, x: int, r: int) -> str:
        """Is x = 0 on E_r, that is in B_r? For r = INF only a proof that x is hit is looked for."""
        if not x:
            return HOLDS
        w = self.weight(deg[0] + 1, deg[2])
        if deg[0] + 1 > self.last or w is None:
            return OPEN if r > 2 else FAILS
        x, deg = self.raised(deg, x, w), (deg[0], deg[1], w)
        if self.s.low(deg, r).why(x) is not None:
            return HOLDS
        return OPEN if r == INF or self.s.high(deg, r) >> x & 1 else FAILS

    def later(self, deg: Deg, x: int) -> tuple[tuple[int, ...], bool]:
        """The t for which d_t(x) may be nonzero, and whether x is known to support one of them."""
        if (deg, x) not in self.left:
            en, s = self.engine, self.s
            life, end = s.life(deg, x), s.end(deg, x)
            self.left[deg, x] = (
                (
                    (),
                    False,
                )
                if life == INF
                else (
                    tuple(
                        t
                        for t in en.places(s, deg)
                        if life <= t <= end and not en.zero(s, deg, x, t)
                    ),
                    end < INF,
                )
            )
        return self.left[deg, x]

    def crosses(self, deg: Deg, x: int, m: int) -> str:
        """HOLDS if x is not in E_m or is a permanent cycle, FAILS if d_t(x) is not zero for some t >= m."""
        left, dies = self.later(deg, x)
        if not any(t >= m for t in left):
            return HOLDS
        return FAILS if dies and all(t >= m for t in left) else OPEN

    def crossing(self, deg: Deg, r: int) -> tuple[Reason, ...]:
        """Condition (3) for a product in this degree: what is not proved to hold."""
        if (deg, r) not in self.crossings:
            self.crossings[deg, r] = tuple(self.find_crossing(deg, r))
        return self.crossings[deg, r]

    def find_crossing(self, deg: Deg, r: int) -> Iterator[Reason]:
        n, f, _ = deg
        if f < r:
            return
        w = self.weight(n + 1, deg[2])
        if n + 1 > self.last:
            yield OPEN, f"stem {n + 1} is not studied"
            return
        if w is None:
            return  # nothing of this weight in the stem n + 1
        for low in range(f - r + 1):
            src = n + 1, low, w
            d = self.s.dim(src)
            if d is None:
                yield OPEN, f"Ext is not known at {src}"
                continue
            for x in range(1, 1 << d):
                found = self.crosses(src, x, f - low + 1)
                if found != HOLDS:
                    yield (
                        found,
                        f"{'crossed' if found == FAILS else 'may be crossed'} by a d_t, t >= {f - low + 1}, on vector {x} at {src}",
                    )

    def pair(self, deg: Deg, x: int | None, r: int, what: str) -> list[Reason]:
        """(1) and (3) for one product x in degree deg."""
        if x is None:
            return [(OPEN, f"{what} is not in the tables")]
        got = self.zero(deg, x, r)
        out = [] if got == HOLDS else [(got, f"{what} = 0 on E_{r}")]
        return out + [(v, f"{what}: {t}") for v, t in self.crossing(deg, r)]

    def check(
        self,
        classes: tuple[Class, Class, Class],
        ab: int | None,
        bc: int | None,
        r: int,
    ) -> Answer:
        """The hypotheses on E_r; ab and bc are the products in Ext, None if they are not known."""
        reasons: list[Reason] = []
        for name, (deg, x) in zip("abc", classes, strict=True):
            got = self.permanent(deg, x)
            if got != HOLDS:
                reasons.append((got, f"{name} is a permanent cycle"))
        a, b, c = (deg for deg, _ in classes)
        reasons += self.pair(plus(a, b), ab, r, "a b")
        reasons += self.pair(plus(b, c), bc, r, "b c")
        return Answer(r, worst(v for v, _ in reasons), tuple(reasons))

    def pages(
        self,
        classes: tuple[Class, Class, Class],
        ab: int | None,
        bc: int | None,
    ) -> Iterator[Answer]:
        """One answer for each page up to the first on which nothing can cross any more."""
        a, b, c = (deg for deg, _ in classes)
        top = max(a[1] + b[1], b[1] + c[1], 1) + 1
        for r in range(2, max(top, 2) + 1):
            yield self.check(classes, ab, bc, r)


class Classes:
    """Names and products of classes."""

    def __init__(self, data: Data, words: Words, names: Path) -> None:
        self.data, self.words = data, words
        self.names: dict[str, Class] = {"1": ((0, 0, 0), 1)}
        rows = json.loads(names.read_text(encoding="utf-8"))["rows"]
        weight = data.ext.weight
        for n, f, i, name in rows:
            g = n, f, i
            if g in weight:
                deg = n, f, weight[g]
                self.names.setdefault(name, (deg, 1 << data.index((g, 0), deg)))
        for name, (table, deg) in words.factors.items():
            (e, _) = table.factors[name]
            self.names[name] = deg, 1 << data.index(e, deg)

    def times(self, a: Class, b: Class) -> int | None:
        """The product in Ext. One of the two must be a sum of words in the factors."""
        for (d, x), (e, y) in ((a, b), (b, a)):
            if not x or not y:
                return 0
            if d == (0, 0, 0):
                return y
            f = self.words.multiple(d, x)
            table = f.table(e) if f else None
            if table is not None:
                return table[y]
        return None

    def read(self, text: str) -> Class:
        """`h1 x76,6 * t^2 h2 + ...`: names of `names-c-2.json`, factors, or `stem.filtration.index`; `t^k` for tau, `*` for a product, `^` as in a name or for a power."""
        if text in self.names:
            return self.names[text]
        out: Class | None = None
        for term in text.split(" + "):
            got: Class = (0, 0, 0), 1
            for part in term.split("*"):
                nxt = self.one(part.strip())
                v = self.times(got, nxt)
                if v is None:
                    raise KeyError(f"no product for {term}")
                got = plus(got[0], nxt[0]), v
            if out is not None and out[0] != got[0]:
                raise KeyError(f"{text} is not homogeneous")
            out = got if out is None else (out[0], out[1] ^ got[1])
        assert out is not None
        return out

    def one(self, name: str) -> Class:
        if name in self.names:
            return self.names[name]
        if (
            name.count(".") == 2
        ):  # a generator of our table: stem.filtration.index
            n, f, i = map(int, name.split("."))
            deg = n, f, self.data.ext.weight[n, f, i]
            return deg, 1 << self.data.index(((n, f, i), 0), deg)
        head, _, power = name.partition("^")
        if head in self.names and power.isdigit():
            return self.read(" * ".join([head] * int(power)))
        if head == "t" and (not power or power.isdigit()):
            deg = 0, 0, -int(power or 1)
            return deg, 1 << self.data.index(((0, 0, 0), -deg[2]), deg)
        raise KeyError(name)


def weights(ext: Ext, last: int) -> dict[int, list[int]]:
    """For each stem n the weights w where tau from w + 1 to w is no isomorphism on Ext in one of the stems n - 1, n, n + 1, and w + 1 for these.

    A class begins in its weight, and one that tau^k kills ends k - 1 below.
    """
    at: dict[int, set[int]] = defaultdict(set)
    for (n, _, _), w in ext.weight.items():
        at[n] |= {w, w - 1}
    for g, w in ext.weight.items():
        order = ext.torsion[g]
        if order is not None:
            at[g[0]] |= {w - order + 1, w - order}
    return {n: sorted(at[n - 1] | at[n] | at[n + 1]) for n in range(last + 1)}


def loaded(data: Data, path: Path) -> tuple[Moss, Words]:
    facts, last = read_facts(path)
    tell(data.engine, facts, last)
    moss = Moss(
        data.engine, data.s, weights(data.ext, data.last + 1), data.last
    )
    return moss, Words(data.tables, data.s, WORDS)


def summary(answers: Iterable[Answer]) -> tuple[str, Answer]:
    """The first page on which both products are zero is the one that is asked for: later pages have weaker conditions and say less.

    If that page is not known the answer is open; if there is none it fails.
    """
    a = None
    for a in answers:
        zero = worst(
            v for v, t in a.reasons if " = 0 on E_" in t or "tables" in t
        )
        if zero != FAILS:
            return a.verdict, a
    assert a is not None
    return FAILS, a


def count(moss: Moss, classes: Classes) -> dict[str, object]:
    """All <a, b, c> with a and c permanent factors and b a generator, both products zero in Ext or on some page, all stems studied."""
    ends = {
        name: (deg, 1 << classes.data.index(table.factors[name][0], deg))
        for name, (table, deg) in classes.words.factors.items()
        if deg[0] or deg[1]
    }
    ends = {k: c for k, c in ends.items() if moss.permanent(*c) == HOLDS}
    verdicts, why = Counter[str](), Counter[str]()
    by_page: dict[int, Counter[str]] = defaultdict(Counter)
    ext = classes.data.ext
    for g, w in sorted(ext.weight.items()):
        if g[0] + 1 > moss.last or g == (0, 0, 0):
            continue
        db = g[0], g[1], w
        b = db, 1 << classes.data.index((g, 0), db)
        if moss.permanent(*b) != HOLDS:
            continue
        fit = []
        for name, a in ends.items():
            deg = plus(a[0], db)
            if deg[0] + 1 > moss.last:
                continue
            v = classes.times(a, b)
            if v is not None and moss.zero(deg, v, INF) == HOLDS:
                fit.append((name, a, v))
        for i, (_, a, ab) in enumerate(fit):
            for _, c, bc in fit[i:]:
                got, answer = summary(moss.pages((a, b, c), ab, bc))
                verdicts[got] += 1
                by_page[answer.page][got] += 1
                kinds = {
                    "crossing" if "cross" in t else "product"
                    for _, t in answer.reasons
                }
                if got != HOLDS:
                    why[f"{got}: {' and '.join(sorted(kinds))}"] += 1
    return {
        "ends": len(ends),
        "triples": sum(verdicts.values()),
        "verdicts": dict(verdicts),
        "by the first page": {k: dict(v) for k, v in sorted(by_page.items())},
        "because of": dict(why),
    }


NAMES = Path(__file__).resolve().parents[2] / "data/ext/names-c-2.json"


def main() -> None:
    ap = arguments()
    ap.add_argument("--facts", type=Path, required=True)
    ap.add_argument("--triple", action="append", default=[], metavar="A, B, C")
    ap.add_argument("--count", action="store_true")
    args = ap.parse_args()
    args.complexes = args.groups = args.classical = args.classical_d2 = None
    args.duality, args.product = None, 0
    data = Data(args)
    moss, words = loaded(data, args.facts)
    classes = Classes(data, words, NAMES)
    for text in args.triple:
        a, b, c = (classes.read(x) for x in text.split(", "))
        ab, bc = classes.times(a, b), classes.times(b, c)
        print(f"<{text}>")
        for r in moss.pages((a, b, c), ab, bc):
            print(f"  E_{r.page}: {r.verdict}")
            for v, t in r.reasons:
                print(f"      {v}: {t}")
    if args.count:
        print(json.dumps(count(moss, classes), indent=1))


__all__ = ["Answer", "Classes", "Moss", "summary"]

if __name__ == "__main__":
    main()
