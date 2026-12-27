"""Values as terms (SPEC §15.2): parse the `plain` notation, render it, normalize, compare.

Grammar (whitespace around operators is free):

    term   := sum
    sum    := ext ("+" ext)*            direct sum
    ext    := quot ("." quot)*          extension A . B: 0 -> A -> X -> B -> 0
    quot   := power ("/" index)*        A/n = A (x) Z/n
    power  := "(" term ")" "^" n  |  "(" term ")" "^_l"  |  atom
    atom   := "0" | "Z" | "Q" | "Z_l" | "Z_" prime | "?" | symbol | "(" term ")"

`(A)^_l` is the l-adic completion A (x) Z_l of a finitely generated group A (the l of the base
`l_adic`, a parameter that is never evaluated); `Z_l` is `(Z)^_l`, the l-adic integers. `Z_p` for a
concrete prime (`Z_2`, `Z_3`) is the p-adic integers, the value of a cell of an item completed at
p (SPEC §13.11); it is never an integral value. `Q` is the rational numbers, the value of a cell of a
rationalized item (SPEC §13.20); it is never an integral value either.

Symbols come from the vocabulary: each has a plain pattern with numbered slots `#0`, `#1`, ...
(`K^MW_#0`, `pi^s_#0`, `stable pi_{#0,#1}`) and a LaTeX pattern with the same slots. An index is
an integer or, in families, a template `@{expr}` over the family's parameters.

The finitely generated abelian part of a term (sums, powers and quotients of 0, Z, Z/n) has a
normal form Z^r + sum of Z/p^e; its l-adic completion has the normal form Z_l^r + sum of (Z/p^e)^_l
(completion is additive, Z (x) Z_l = Z_l, and (Z/p^e)^_l is Z/p^e for p = l and 0 otherwise, so the
prime powers are kept). A `Z_p` and a `Q` are summands of their own in the normal form. Everything
else (symbols, extensions) is kept as opaque summands. `localize` applies a completion at p to a
normal form, `rationalize` the tensor product with Q, so that an integral value can be compared with
a value of an item completed at p or rationalized.
"""

from __future__ import annotations

import itertools
import math
import re
from collections import Counter
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass, field

import deal

from .expr import ExprError, compile_expr
from .expr import is_prime as is_prime  # re-exported: T.is_prime

# an integer, or the source of an expression (a family template)
Index = int | str


class TermError(ValueError):
    pass


# ---- nodes -------------------------------------------------------------------------------


@dataclass(frozen=True)
class Zero:
    pass


@dataclass(frozen=True)
class Int:
    """The integers Z (the constant sheaf at sheaf level)."""


@dataclass(frozen=True)
class Rat:
    """The rational numbers Q (a value of a rationalized item, SPEC §13.20)."""


@dataclass(frozen=True)
class Unknown:
    pass


@dataclass(frozen=True)
class Sym:
    id: str
    idx: tuple[Index, ...] = ()


@dataclass(frozen=True)
class Sum:
    parts: tuple[Term, ...]


@dataclass(frozen=True)
class Ext:
    sub: Term
    quot: Term


@dataclass(frozen=True)
class Quot:
    base: Term
    n: Index


@dataclass(frozen=True)
class Pow:
    base: Term
    k: int


@dataclass(frozen=True)
class Compl:
    """The l-adic completion A (x) Z_l of a finitely generated group A; l is the base's."""

    base: Term


@dataclass(frozen=True)
class PAdic:
    """The p-adic integers Z_p for a concrete prime p (a value of an item completed at p)."""

    p: int


Term = Zero | Int | Rat | Unknown | Sym | Sum | Ext | Quot | Pow | Compl | PAdic


# ---- vocabulary ----------------------------------------------------------------------------

_SLOT = re.compile(r"#(\d+)")
INDEX = r"-?\d+|@\{[^{}]*\}"  # an index of a symbol: a number or a template
_INDEX = f"({INDEX})"


@dataclass(frozen=True)
class Symbol:
    id: str
    plain: str
    latex: str
    role: str = "group"  # group | sheaf | cell
    arity: int = 0
    regex: re.Pattern[str] = field(
        default=re.compile(""), compare=False, repr=False
    )


@deal.raises(TermError)
@deal.post(lambda r: r.arity == len(set(_SLOT.findall(r.plain))))
def make_symbol(
    sid: str, plain: str, latex: str, role: str = "group"
) -> Symbol:
    """A symbol from its patterns; `#` alone (the sheaf vocabulary's notation) means slot 0."""
    plain = re.sub(r"#(?!\d)", "#0", plain)
    latex = re.sub(r"#(?!\d)", "#0", latex)
    slots = [int(s) for s in _SLOT.findall(plain)]
    if sorted(slots) != list(range(len(slots))):
        raise TermError(f"symbol {sid!r}: slots must be #0..#{len(slots) - 1}")
    if sorted(int(s) for s in _SLOT.findall(latex)) != sorted(slots):
        raise TermError(f"symbol {sid!r}: plain and LaTeX use different slots")
    parts: list[str] = []
    pos = 0
    for m in _SLOT.finditer(plain):
        parts.append(_literal(plain[pos : m.start()]))
        parts.append(f"(?P<s{m.group(1)}>{INDEX})")
        pos = m.end()
    parts.append(_literal(plain[pos:]))
    rx = re.compile("".join(parts))
    return Symbol(sid, plain, latex, role, len(slots), rx)


def _literal(text: str) -> str:
    return r"\s*".join(re.escape(w) for w in text.split(" "))


@dataclass(frozen=True)
class Vocabulary:
    symbols: Mapping[str, Symbol]
    # sheaf id -> [(condition over n, target sheaf id)], applied by normalize()
    normalize_rules: Mapping[str, tuple[tuple[str, str], ...]] = field(
        default_factory=dict
    )
    # text -> term, filled by parse()
    parsed: dict[str, Term] = field(
        default_factory=dict, compare=False, repr=False
    )
    # term -> normal form, filled by normalize()
    forms: dict[Term, NF] = field(
        default_factory=dict, compare=False, repr=False
    )

    def by_length(self) -> list[Symbol]:
        return sorted(
            self.symbols.values(), key=lambda s: -len(s.plain.replace(" ", ""))
        )


# ---- parsing -------------------------------------------------------------------------------


# Far above what the atlas has (135 characters, 3 levels, 12 equal summands): no value may exhaust the interpreter's stack or
# keep the check busy.
MAX_LENGTH = 2000
MAX_DEPTH = 40
MAX_SUMMANDS = 1000


def parse(text: str, voc: Vocabulary) -> Term:
    """The term a plain value writes; each text is read once per vocabulary (terms are immutable). Raises
    TermError."""
    t = voc.parsed.get(text)
    if t is None:
        t = voc.parsed[text] = _parse(text, voc)
    return t


@deal.raises(TermError)
@deal.ensure(lambda text, voc, result: well_formed(result, voc))
def _parse(text: str, voc: Vocabulary) -> Term:
    if len(text) > MAX_LENGTH:
        raise TermError(f"a value of {len(text)} characters")
    p = _Parser(text, voc)
    t = p.sum()
    p.ws()
    if p.pos != len(text):
        raise TermError(f"cannot read {text[p.pos :]!r} in {text!r}")
    if _copies(t) > MAX_SUMMANDS:
        raise TermError(f"more than {MAX_SUMMANDS} summands in {text!r}")
    return t


def _copies(t: Term) -> int:
    """How many summands stand there once every power is written out."""
    match t:
        case Sum(parts):
            return sum(_copies(p) for p in parts)
        case Ext(sub, quo):
            return _copies(sub) + _copies(quo)
        case Pow(base, k):
            return _copies(base) * k
        case Quot(base) | Compl(base):
            return _copies(base)
    return 1


class _Parser:
    def __init__(self, text: str, voc: Vocabulary) -> None:
        self.s, self.pos, self.voc = text, 0, voc
        self.depth = 0
        self.syms = voc.by_length()

    def ws(self) -> None:
        while self.pos < len(self.s) and self.s[self.pos] == " ":
            self.pos += 1

    def eat(self, c: str) -> bool:
        self.ws()
        if self.s.startswith(c, self.pos):
            self.pos += len(c)
            return True
        return False

    def sum(self) -> Term:
        parts = [self.ext()]
        while self.eat("+"):
            parts.append(self.ext())
        return parts[0] if len(parts) == 1 else Sum(tuple(parts))

    def deeper(self) -> None:
        self.depth += 1
        if self.depth > MAX_DEPTH:
            raise TermError(f"nested too deeply: {self.s!r}")

    def ext(self) -> Term:
        first = self.quot()
        if self.eat("."):
            self.deeper()
            rest = self.ext()
            self.depth -= 1
            return Ext(first, rest)
        return first

    def quot(self) -> Term:
        t = self.power()
        quotients = 0
        while self.eat("/"):
            n = self.index()
            if n == 0:
                raise TermError("a quotient by 0: write the group itself")
            if isinstance(n, int):
                prime_powers(n)  # raises for a number we cannot factor
            quotients += 1
            if quotients > MAX_DEPTH:
                raise TermError(f"nested too deeply: {self.s!r}")
            t = Quot(t, n)
        return t

    def index(self) -> Index:
        self.ws()
        m = re.compile(_INDEX).match(self.s, self.pos)
        if not m:
            raise TermError(f"expected an index at {self.s[self.pos :]!r}")
        self.pos = m.end()
        return _index(m.group(0))

    def power(self) -> Term:
        self.ws()
        if self.s.startswith("(", self.pos):
            self.pos += 1
            self.deeper()
            inner = self.sum()
            self.depth -= 1
            if not self.eat(")"):
                raise TermError(f"missing ) in {self.s!r}")
            if self.eat("^_l"):
                return Compl(inner)
            if self.eat("^"):
                k = self.index()
                if not isinstance(k, int) or k < 0:
                    raise TermError(f"a power must be a number in {self.s!r}")
                return Pow(inner, k)
            return inner
        return self.atom()

    def atom(self) -> Term:
        self.ws()
        best: tuple[int, Term] | None = None
        for sym in self.syms:
            m = sym.regex.match(self.s, self.pos)
            if m and (best is None or m.end() > best[0]):
                idx = tuple(_index(m.group(f"s{i}")) for i in range(sym.arity))
                best = (m.end(), Sym(sym.id, idx))
        # built-ins, unless a longer symbol matched (e.g. `Z` is a prefix of nothing here)
        m = _PADIC.match(self.s, self.pos)
        if m and (best is None or m.end() >= best[0]):
            if not is_prime(int(m.group(1))):
                raise TermError(f"Z_{m.group(1)}: not a prime")
            best = (m.end(), PAdic(int(m.group(1))))
        builtins: tuple[tuple[str, Term], ...] = (
            ("?", Unknown()),
            ("0", Zero()),
            ("Z_l", Compl(Int())),
            ("Z", Int()),
            ("Q", Rat()),
        )
        for lit, node in builtins:
            if self.s.startswith(lit, self.pos):
                end = self.pos + len(lit)
                if best is None or end >= best[0]:
                    best = (end, node)
        if best is None:
            raise TermError(f"unknown symbol at {self.s[self.pos :]!r}")
        self.pos = best[0]
        return best[1]


_PADIC = re.compile(r"Z_(\d+)")


def _index(src: str) -> Index:
    if src.startswith("@{"):
        return src[2:-1].strip()
    return int(src)


# ---- rendering -----------------------------------------------------------------------------


def _ix(i: Index) -> str:
    return str(i) if isinstance(i, int) else f"@{{{i}}}"


@deal.pre(lambda t, voc: well_formed(t, voc))
@deal.ensure(lambda t, voc, result: parse(result, voc) == canon(t))
@deal.safe
def render_plain(t: Term, voc: Vocabulary) -> str:
    """Total on well-formed terms; parsing the result gives the term back (up to canon)."""
    return _render(t, voc, latex=False)


@deal.pre(lambda t, voc: well_formed(t, voc))
@deal.safe
def render_latex(t: Term, voc: Vocabulary) -> str:
    return _render(t, voc, latex=True)


def well_formed(t: Term, voc: Vocabulary) -> bool:
    """Symbols known with their arity, sums of two or more parts, powers not negative."""
    match t:
        case Zero() | Int() | Rat() | Unknown():
            return True
        case PAdic(p):
            return is_prime(p)
        case Sym(sid, idx):
            sym = voc.symbols.get(sid)
            return sym is not None and sym.arity == len(idx)
        case Sum(parts):
            return len(parts) >= 2 and all(well_formed(p, voc) for p in parts)
        case Ext(sub, quot):
            return well_formed(sub, voc) and well_formed(quot, voc)
        case Pow(base, k):
            return k >= 0 and well_formed(base, voc)
        case Quot(base) | Compl(base):
            return well_formed(base, voc)
    return False


def subterms(t: Term) -> Iterator[Term]:
    """A term and every term inside it."""
    yield t
    inner: tuple[Term, ...] = ()
    match t:
        case Sum(parts):
            inner = parts
        case Ext(sub, quot):
            inner = (sub, quot)
        case Quot(base) | Pow(base) | Compl(base):
            inner = (base,)
    for x in inner:
        yield from subterms(x)


def canon(t: Term) -> Term:
    """The parser's form of a term: nested sums flattened, one-part sums dropped."""
    match t:
        case Sum(parts):
            flat: list[Term] = []
            for p in map(canon, parts):
                flat += p.parts if isinstance(p, Sum) else [p]
            return flat[0] if len(flat) == 1 else Sum(tuple(flat))
        case Ext(sub, quot):
            return Ext(canon(sub), canon(quot))
        case Quot(base, n):
            return Quot(canon(base), n)
        case Pow(base, k):
            return Pow(canon(base), k)
        case Compl(base):
            return Compl(canon(base))
    return t


# where a term stands, for the parentheses it needs: alone or in a sum, in an extension, in a quotient
_TOP, _IN_EXT, _IN_QUOT = 0, 1, 2


def _render(t: Term, voc: Vocabulary, latex: bool, place: int = _TOP) -> str:
    def sub(part: Term, place: int = _TOP) -> str:
        return _render(part, voc, latex, place)

    match t:
        case Zero():
            return "0"
        case Int():
            return r"\mathbb{Z}" if latex else "Z"
        case Rat():
            return r"\mathbb{Q}" if latex else "Q"
        case PAdic(p):
            return rf"\mathbb{{Z}}_{{{p}}}" if latex else f"Z_{p}"
        case Unknown():
            return "?"
        case Sym(sid, idx):
            sym = voc.symbols[sid]
            pattern = sym.latex if latex else sym.plain
            return _SLOT.sub(lambda m: _ix(idx[int(m.group(1))]), pattern)
        case Sum(parts):
            s = (r"\oplus" if latex else " + ").join(map(sub, parts))
            return f"({s})" if place > _TOP else s
        case Ext(a, b):
            dot = r"\mathbin{.}" if latex else " . "
            s = f"{sub(a, _IN_QUOT)}{dot}{sub(b, _IN_EXT)}"
            return f"({s})" if place > _IN_EXT else s
        case Quot(base, n):
            return f"{sub(base, _IN_QUOT)}/{_ix(n)}"
        case Pow(base, k):
            return f"({sub(base)})^{{{k}}}" if latex else f"({sub(base)})^{k}"
        case Compl(Int()):
            return r"\mathbb{Z}_\ell" if latex else "Z_l"
        case Compl(base):
            return f"({sub(base)})" + (r"^\wedge_\ell" if latex else "^_l")
    raise TermError(f"not a term: {t!r}")


# ---- instantiation -------------------------------------------------------------------------


@deal.raises(ExprError, KeyError)
@deal.post(lambda r: is_concrete(r))
def instantiate(t: Term, env: Mapping[str, int]) -> Term:
    """Evaluate every template index over the family's parameters."""

    def ix(i: Index) -> int:
        if isinstance(i, int):
            return i
        return int(compile_expr(i, set(env))(env))

    match t:
        case Zero() | Int() | Rat() | Unknown() | PAdic():
            return t
        case Sym(sid, idx):
            return Sym(sid, tuple(map(ix, idx)))
        case Sum(parts):
            return Sum(tuple(instantiate(p, env) for p in parts))
        case Ext(sub, quot):
            return Ext(instantiate(sub, env), instantiate(quot, env))
        case Quot(base, n):
            return Quot(instantiate(base, env), ix(n))
        case Pow(base, k):
            return Pow(instantiate(base, env), k)
        case Compl(base):
            return Compl(instantiate(base, env))
    raise TermError(f"not a term: {t!r}")


def is_concrete(t: Term) -> bool:
    """No template index left."""
    match t:
        case Zero() | Int() | Rat() | Unknown() | PAdic():
            return True
        case Sym(_, idx):
            return all(isinstance(i, int) for i in idx)
        case Sum(parts):
            return all(map(is_concrete, parts))
        case Ext(sub, quot):
            return is_concrete(sub) and is_concrete(quot)
        case Quot(base, n):
            return isinstance(n, int) and is_concrete(base)
        case Pow(base) | Compl(base):
            return is_concrete(base)
    raise TermError(f"not a term: {t!r}")


@deal.post(lambda r: not isinstance(r, Sum) or len(r.parts) >= 2)
@deal.safe
def complete(t: Term) -> Term:
    """The l-adic completion of a value, as written in a cell: 0 stays 0, Z becomes Z_l, sums
    are completed summand by summand, a completion is not completed again, `?` stays open;
    anything else A becomes (A)^_l. Normalizing gives the same as normalizing Compl(t)."""
    if isinstance(t, Zero | Unknown | Compl):
        return t
    if isinstance(t, Sum):
        return Sum(tuple(complete(p) for p in t.parts))
    return Compl(t)


# ---- normal form ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NF:
    """Z^rank + sum of Z/q (q prime powers, sorted) + Z_l^lrank + sum of (Z/q)^_l (sorted)
    + Z_p summands + Q^qrank + opaque summands (sorted); or unknown.

    The l-adic part is concrete: two such forms that differ name groups that differ for some
    prime l (look at l = p for each prime p, and at the ranks), so a cell that holds them for
    every l holds different values."""

    rank: int = 0
    torsion: tuple[int, ...] = ()
    other: tuple[str, ...] = ()  # canonical plain renderings of opaque summands
    unknown: bool = False
    lrank: int = 0
    ltorsion: tuple[int, ...] = ()
    padic: tuple[int, ...] = ()  # one prime p per summand Z_p (sorted)
    qrank: int = 0  # summands Q (a rationalized value, SPEC §13.20)

    @property
    def concrete(self) -> bool:
        return not self.other and not self.unknown

    @property
    def integral(self) -> bool:
        """No l-adic, p-adic or rational summand."""
        return (
            self.lrank == 0
            and not self.ltorsion
            and not self.padic
            and self.qrank == 0
        )

    @property
    def zero(self) -> bool:
        return (
            self.concrete
            and self.integral
            and self.rank == 0
            and not self.torsion
        )


MAX_FACTOR = 1_000_000


@deal.raises(TermError)
@deal.ensure(lambda n, result: math.prod(result) == abs(n))
@deal.ensure(lambda n, result: all(_is_prime_power(q) for q in result))
@deal.ensure(lambda n, result: _coprime(result))
def prime_powers(n: int) -> tuple[int, ...]:
    """Z/n as a sum of Z/p^e. Raises for a number with two prime factors above `MAX_FACTOR`, or one above its square:
    the orders that occur have small ones (the largest here is 4446092851200)."""
    n = abs(n)
    if n == 0:
        raise TermError("Z/0 is Z; write Z")
    out, p = [], 2
    while p * p <= n:
        if p > MAX_FACTOR:
            raise TermError(f"cannot factor {n}")
        if n % p == 0:
            q = 1
            while n % p == 0:
                n //= p
                q *= p
            out.append(q)
        p += 1
    if n > 1:
        out.append(n)
    return tuple(out)


def _is_prime_power(q: int) -> bool:
    if q < 2:
        return False
    p = next((d for d in range(2, math.isqrt(q) + 1) if q % d == 0), q)
    while q % p == 0:
        q //= p
    return q == 1


def _coprime(qs: tuple[int, ...]) -> bool:
    return all(
        math.gcd(a, b) == 1 for i, a in enumerate(qs) for b in qs[i + 1 :]
    )


@deal.safe
def nf_ok(nf: NF) -> bool:
    """The invariant of a normal form."""
    return (
        nf.rank >= 0
        and list(nf.torsion) == sorted(nf.torsion)
        and all(_is_prime_power(q) for q in nf.torsion)
        and nf.lrank >= 0
        and list(nf.ltorsion) == sorted(nf.ltorsion)
        and all(_is_prime_power(q) for q in nf.ltorsion)
        and list(nf.padic) == sorted(nf.padic)
        and nf.qrank >= 0
        and all(is_prime(p) for p in nf.padic)
        and list(nf.other) == sorted(nf.other)
        and all(o.strip() for o in nf.other)
    )


def _idempotent(voc: Vocabulary, nf: NF) -> bool:
    """Normalizing the rendering of a normal form gives it back."""
    if nf.unknown:
        return True
    return normalize(parse(nf_plain(nf), voc), voc) == nf


Resolver = Callable[[Sym], "Term | None"]


def normalize(t: Term, voc: Vocabulary, resolve: Resolver | None = None) -> NF:
    """The normal form of a concrete term. Without a resolver each term is brought to it, and the result checked,
    once per vocabulary: a few thousand terms stand in all cells. Raises TermError and ExprError."""
    if resolve is not None:
        return _normal_form(t, voc, resolve)
    nf = voc.forms.get(t)
    if nf is None:
        nf = voc.forms[t] = _normal_form(t, voc)
    return nf


@deal.raises(TermError, ExprError)
@deal.post(nf_ok)
@deal.ensure(
    lambda t, voc, resolve=None, result=None: (
        result is None or resolve is not None or _idempotent(voc, result)
    )
)
def _normal_form(
    t: Term, voc: Vocabulary, resolve: Resolver | None = None
) -> NF:
    if not is_concrete(t):
        raise TermError("instantiate a family's value before normalizing it")
    return _nf(t, voc, resolve, 0)


def _nf(t: Term, voc: Vocabulary, resolve: Resolver | None, depth: int) -> NF:
    if depth > 20:
        raise TermError("symbol resolution does not terminate")

    def nf(part: Term) -> NF:
        return _nf(part, voc, resolve, depth)

    match t:
        case Zero():
            return NF()
        case Int():
            return NF(rank=1)
        case Rat():
            return NF(qrank=1)
        case PAdic(p):
            return NF(padic=(p,))
        case Unknown():
            return NF(unknown=True)
        case Sym():
            to: Term | None = _normalize_sym(t, voc)
            if to == t:
                to = resolve(t) if resolve is not None else None
            if to is None:
                return NF(other=(render_plain(t, voc),))
            return _nf(to, voc, resolve, depth + 1)
        case Sum(parts):
            return _add([nf(p) for p in parts])
        case Pow(base, k):
            return _add([nf(base)] * k)
        case Quot(base, n):
            assert isinstance(n, int), "is_concrete checked the indices"
            return _tensor(nf(base), n, t, voc)
        case Ext(sub, quot):
            return _extension(nf(sub), nf(quot), t, voc)
        case Compl(base):
            return _complete(nf(base), voc)
    raise TermError(f"not a term: {t!r}")


def _extension(a: NF, b: NF, t: Ext, voc: Vocabulary) -> NF:
    """0 -> a -> t -> b -> 0"""
    if a.zero:
        return b
    if b.zero:
        return a
    if a.unknown or b.unknown:
        return NF(unknown=True)
    if _splits(a, b):
        return _add([a, b])
    return NF(other=(render_plain(t, voc),))


def _complete(a: NF, voc: Vocabulary) -> NF:
    """a (x) Z_l: Z becomes Z_l, Z/q becomes (Z/q)^_l, completed parts stay (completion is
    idempotent on finitely generated groups), opaque parts are completed as opaque parts."""
    other = []
    for o in a.other:
        t = parse(o, voc)
        other.append(o if isinstance(t, Compl) else render_plain(Compl(t), voc))
    # Z_p (x) Z_l: not finitely generated, kept opaque
    other += [render_plain(Compl(PAdic(p)), voc) for p in a.padic]
    other += [render_plain(Compl(Rat()), voc)] * a.qrank  # Q (x) Z_l = Q_l
    return NF(
        other=tuple(sorted(other)),
        unknown=a.unknown,
        lrank=a.rank + a.lrank,
        ltorsion=tuple(sorted(a.torsion + a.ltorsion)),
    )


def _normalize_sym(t: Sym, voc: Vocabulary) -> Term:
    for cond, to in voc.normalize_rules.get(t.id, ()):
        if (
            t.idx
            and isinstance(t.idx[0], int)
            and compile_expr(cond, {"n"})({"n": t.idx[0]})
        ):
            return Int() if to == "Z" else Sym(to)
    return t


def _add(parts: list[NF]) -> NF:
    return NF(
        rank=sum(p.rank for p in parts),
        torsion=tuple(sorted(q for p in parts for q in p.torsion)),
        other=tuple(sorted(o for p in parts for o in p.other)),
        unknown=any(p.unknown for p in parts),
        lrank=sum(p.lrank for p in parts),
        ltorsion=tuple(sorted(q for p in parts for q in p.ltorsion)),
        padic=tuple(sorted(q for p in parts for q in p.padic)),
        qrank=sum(p.qrank for p in parts),
    )


def _tensor(a: NF, n: int, t: Quot, voc: Vocabulary) -> NF:
    """a (x) Z/n (Q (x) Z/n = 0)."""
    if abs(n) == 1:
        return NF()
    if a.unknown:
        return a
    tors = [q for _ in range(a.rank) for q in prime_powers(n)]
    tors += [g for q in a.torsion if (g := math.gcd(q, n)) > 1]
    # Z_l/n = (Z/n)^_l, and (Z/q)^_l/n = (Z/gcd(q, n))^_l
    ltors = [q for _ in range(a.lrank) for q in prime_powers(n)]
    ltors += [g for q in a.ltorsion if (g := math.gcd(q, n)) > 1]
    # Z_p/n = Z/p^e with p^e the p-part of n
    tors += [g for p in a.padic if (g := _p_part(n, p)) > 1]
    other = (render_plain(Quot(parse(o, voc), n), voc) for o in a.other)
    return NF(
        torsion=tuple(sorted(tors)),
        other=tuple(sorted(other)),
        ltorsion=tuple(sorted(ltors)),
    )


def _p_part(n: int, p: int) -> int:
    if n == 0:
        raise TermError(f"Z_{p}/0 is Z_{p}; write Z_{p}")
    n, out = abs(n), 1
    while n % p == 0:
        n //= p
        out *= p
    return out


def _splits(a: NF, b: NF) -> bool:
    """0 -> A -> X -> B -> 0 splits: B free, or A and B finite of coprime orders.

    An l-adic summand is not free and its order depends on l: no splitting is claimed for it
    (unless B is free)."""
    if not (a.concrete and b.concrete):
        return False
    if not b.torsion and b.integral:
        return True  # Ext^1(Z^r, A) = 0
    if a.rank or b.rank or not (a.integral and b.integral):
        return False
    return math.gcd(math.prod(a.torsion), math.prod(b.torsion)) == 1


# ---- comparison ----------------------------------------------------------------------------


@deal.post(lambda r: r in ("equal", "different", "incomparable", "open"))
@deal.ensure(lambda a, b, result: _compare(b, a) == result)
@deal.ensure(lambda a, b, result: a != b or result in ("equal", "open"))
@deal.safe
def compare(a: NF, b: NF) -> str:
    """'equal', 'different' (provably), 'incomparable', or 'open' (one side unknown)."""
    return _compare(a, b)


def _compare(a: NF, b: NF) -> str:
    if a.unknown or b.unknown:
        return "open"
    if a == b:
        return "equal"
    if a.concrete and b.concrete:
        return "different"
    return "incomparable"


@deal.safe
def nf_plain(nf: NF) -> str:
    """A readable rendering of a normal form (for messages)."""
    if nf.unknown:
        return "?"
    parts = ["Z"] * nf.rank + [f"Z/{q}" for q in nf.torsion]
    parts += ["Z_l"] * nf.lrank + [f"(Z/{q})^_l" for q in nf.ltorsion]
    parts += [f"Z_{p}" for p in nf.padic]
    parts += ["Q"] * nf.qrank
    parts += list(nf.other)
    return " + ".join(parts) if parts else "0"


# ---- localization (SPEC §13.11) ------------------------------------------------------------


@deal.pre(lambda nf, p: is_prime(p))
@deal.post(lambda r: r is None or nf_ok(r))
@deal.safe
def localize(nf: NF, p: int) -> NF | None:
    """The completion at the prime p of a finitely generated group in normal form: Z becomes
    Z_p, Z/q stays for q a power of p and vanishes otherwise, Z_p stays, Z_q (q != p) vanishes.
    None where that is not determined here (opaque, l-adic or rational summands); unknown stays
    unknown."""
    if nf.unknown:
        return nf
    if nf.other or nf.lrank or nf.ltorsion or nf.qrank:
        return None
    return NF(
        torsion=tuple(q for q in nf.torsion if q % p == 0),
        padic=tuple(sorted([p] * nf.rank + [q for q in nf.padic if q == p])),
    )


def inverted_primes(loc: object) -> tuple[int, ...] | None:
    """The primes a localization `{kind: inversion, at: [2, 3]}` inverts (SPEC §13.41), or None: another
    localization, the inverted characteristic (`at: char`), or a list that is not of distinct primes in
    increasing order (E034)."""
    if not isinstance(loc, Mapping) or loc.get("kind") != "inversion":
        return None
    at = loc.get("at")
    if not isinstance(at, (list, tuple)) or not at:
        return None
    if not all(
        isinstance(p, int) and not isinstance(p, bool) and is_prime(p)
        for p in at
    ):
        return None
    if any(a >= b for a, b in itertools.pairwise(at)):
        return None
    return tuple(at)


@deal.pre(lambda nf, primes: all(is_prime(p) for p in primes))
@deal.post(lambda r: r is None or nf_ok(r))
@deal.safe
def invert(nf: NF, primes: tuple[int, ...]) -> NF | None:
    """A (x) Z[1/N] of a finitely generated group in normal form, N the product of the primes (SPEC §13.41):
    the free rank stays (Z[1/N] is written Z in such a value, as for an inverted characteristic), torsion of
    order divisible by one of the primes vanishes, the rest stays. None for opaque, l-adic, p-adic or rational
    summands; unknown stays unknown."""
    if nf.unknown:
        return nf
    if nf.other or nf.lrank or nf.ltorsion or nf.qrank or nf.padic:
        return None
    return NF(
        rank=nf.rank,
        torsion=tuple(q for q in nf.torsion if all(q % p for p in primes)),
    )


@deal.post(lambda r: r is None or nf_ok(r))
@deal.safe
def rationalize(nf: NF) -> NF | None:
    """A (x) Q of a finitely generated group in normal form (SPEC §13.20): Z and Q become Q,
    torsion vanishes. None for opaque, l-adic or p-adic summands (Z_p (x) Q is not a power of
    Q); unknown stays unknown."""
    if nf.unknown:
        return nf
    if nf.other or nf.lrank or nf.ltorsion or nf.padic:
        return None
    return NF(qrank=nf.rank + nf.qrank)


# ---- exponents (SPEC §2.4.1) ---------------------------------------------------------------


@deal.pre(lambda nf, p: is_prime(p))
@deal.post(lambda r: r >= 0)
@deal.safe
def p_exponent(nf: NF, p: int) -> int:
    """The largest e with Z/p^e a summand of the known torsion of a normal form (0 if none).

    Free, l-adic, p-adic and opaque summands are not counted: what is returned is a lower bound
    for the exponent of the p-primary torsion, exact when the form is concrete and integral."""
    out = 0
    for q in nf.torsion:
        e = 0
        while q % p == 0:
            q //= p
            e += 1
        if q == 1:
            out = max(out, e)
    return out


# ---- display form (UX review 2026-12-06) ---------------------------------------------------


def _summands(t: Term) -> list[Term]:
    """The summands of a value as a flat list (sums and powers unfolded, zeros dropped)."""
    match t:
        case Zero():
            return []
        case Sum(parts):
            return [q for p in parts for q in _summands(p)]
        case Pow(base, k):
            return _summands(base) * k
        case Quot(Int(), int(n)):
            n = abs(n)
            return [] if n == 1 else [Int()] if n == 0 else [Quot(Int(), n)]
    return [t]


def _has_unknown(t: Term) -> bool:
    return any(isinstance(x, Unknown) for x in subterms(t))


def _prime_of(q: int) -> int | None:
    """p for q = p^e (e >= 1), else None."""
    pp = prime_powers(q)
    if len(pp) != 1:
        return None
    p = 2
    while q % p:
        p += 1
    return p


def _display_key(t: Term) -> tuple[int, ...] | None:
    """Where a summand goes when every summand is elementary: Z, Q, then by prime (Z_p before the
    Z/p^e, those from the largest exponent down, as Toda writes Z/8 + Z/2); None for any other
    summand."""
    match t:
        case Int():
            return (0,)
        case Rat():
            return (1,)
        case PAdic(p):
            return (2, p, 0)
        case Quot(Int(), int(n)) if prime := _prime_of(n):
            return (2, prime, 1, -n)
    return None


@deal.pre(lambda t, resolve=None: is_concrete(t))
@deal.post(lambda r: is_concrete(r))
@deal.safe
def tidy(t: Term, resolve: Resolver | None = None) -> Term:
    """The form a value is displayed in (UX review 2026-12-06): the same group, its summands
    flattened, zeros dropped and equal summands merged into one power ((Z/2)^3 + (Z/2)^2 is
    (Z/2)^5). When every summand is Z, Q, Z_p or Z/q with q a prime power, they are ordered Z, Q,
    then by prime, each prime from the largest exponent down (Z/16 + Z/8 + Z/2 + Z/9 + Z/3 + ...);
    otherwise each keeps the place of its first occurrence (Z/264 + Z/2 stays as written).
    Extensions, completions and symbols are single summands, not looked into. A value that is a
    bare cell symbol (`pi^s_3`) is first replaced by its cell's value where `resolve` gives one
    without an unknown part; only the whole value, since in a sum a symbol may mark where its
    summand comes from (the fixed points in the C2 atlases)."""
    for _ in range(20):
        if not (isinstance(t, Sym) and resolve is not None):
            break
        r = resolve(t)
        if r is None or not is_concrete(r) or _has_unknown(r):
            break
        t = r
    counts = Counter(_summands(t))
    order = list(counts)
    keys = {p: _display_key(p) for p in order}
    if all(k is not None for k in keys.values()):
        order.sort(key=lambda p: keys[p] or ())
    out = tuple(p if counts[p] == 1 else Pow(p, counts[p]) for p in order)
    if not out:
        return Zero()
    return out[0] if len(out) == 1 else Sum(out)


def drop_quotients(t: Term, zero: Callable[[str, int], bool]) -> Term:
    """`t` without the summands S_n/m for which `zero(S, n)` holds (K^M_n(C)/m for n >= 1), also
    inside an extension: 0.B is B and A.0 is A. Anything else stays as it is."""
    match t:
        case Quot(Sym(name, (int(n),)), int()) if zero(name, n):
            return Zero()
        case Sum(parts):
            kept = tuple(
                p for q in parts if (p := drop_quotients(q, zero)) != Zero()
            )
            if len(kept) < 2:
                return kept[0] if kept else Zero()
            return Sum(kept)
        case Ext(a, b):
            a, b = drop_quotients(a, zero), drop_quotients(b, zero)
            if a == Zero():
                return b
            return a if b == Zero() else Ext(a, b)
        case Pow(b, k):
            b = drop_quotients(b, zero)
            return Zero() if b == Zero() else Pow(b, k)
    return t


def _shown_parts(t: Term) -> int:
    """How many summands a displayed value has (a power counts once: (Z/2)^3 is one)."""
    if isinstance(t, Sum):
        return len(t.parts)
    return 0 if isinstance(t, Zero) else 1


@deal.pre(lambda t: is_concrete(t))
@deal.safe
def invariant_factors(t: Term) -> Term | None:
    """The invariant-factor form of a finitely generated group, for a grid cell (Konrad,
    2026-12-07): Z^r + Z/d_1 + Z/d_2 + ... with d_1 the largest and each d_(i+1) dividing d_i, as
    Toda and Ravenel write the stems (Z/65520 + Z/24 + Z/2 for stem 23, whose display form `tidy`
    has eight summands by prime). Only where it is shorter: every summand Z or Z/n, some prime
    with two or more summands, and fewer summands than `tidy` shows; else None (the display form
    stays). The same group, so the cell and the drawer name one value."""
    shown = tidy(t)
    rank = 0
    by_prime: dict[int | None, list[int]] = {}
    for s in _summands(shown):
        match s:
            case Int():
                rank += 1
            case Quot(Int(), int(n)):
                for q in prime_powers(n):
                    by_prime.setdefault(_prime_of(q), []).append(q)
            case _:
                return None
    if not any(len(qs) >= 2 for qs in by_prime.values()):
        return None
    for qs in by_prime.values():
        qs.sort(reverse=True)
    d = [
        math.prod(qs[i] for qs in by_prime.values() if i < len(qs))
        for i in range(max(len(qs) for qs in by_prime.values()))
    ]
    parts: list[Term] = [Int() for _ in range(rank)]
    parts += [Quot(Int(), n) for n in d]
    out = tidy(Sum(tuple(parts))) if len(parts) > 1 else parts[0]
    return out if _shown_parts(out) < _shown_parts(shown) else None
