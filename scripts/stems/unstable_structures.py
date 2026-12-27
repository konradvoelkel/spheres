"""Filtered abelian 2-groups on a given last page, and homomorphisms between
them with given leading terms (research/unstable-groups-plan.md, stage 3).

A structure on a page: the basis e_0, e_1, … of the page, highest filtration
first, and for each e_i the element 2e_i, as in `unstable_groups.Group`.
"""

from collections.abc import Callable, Sequence
from itertools import product

from unstable_groups import Group

type Structure = tuple[int, ...]

CAP = 20000  # extensions tried at most in one step
KEEP = 4000  # structures kept at most


def negative(g: Group, a: int) -> int:
    """-a = a + 2a + 4a + … (a finite sum: 2a lies deeper than a)."""
    out = 0
    while a:
        out = g.add(out, a)
        a = g.double(a)
    return out


def remainder(g: Group, v: int, basis: dict[int, int]) -> int:
    """v modulo a subgroup, given as `Group.span` gives it: the element of the
    coset without the leading bits of the subgroup."""
    p = v.bit_length() - 1
    while p >= 0:
        if v >> p & 1 and p in basis:
            v = g.add(v, basis[p])
        p -= 1
    return v


def contains(g: Group, basis: dict[int, int], v: int) -> bool:
    while v:
        p = v.bit_length() - 1
        if p not in basis:
            return False
        v = g.add(v, basis[p])
    return True


def image(g: Group, values: Sequence[int], v: int) -> int:
    out = 0
    i = 0
    while v:
        if v & 1:
            out = g.add(out, values[i])
        v >>= 1
        i += 1
    return out


def _automorphisms(a: Structure, f: Sequence[int]) -> list[list[int]]:
    """Some automorphisms that are the identity on the page."""
    g = Group(a)
    out = []
    for i in range(len(a)):
        for m in range(i):
            if f[m] <= f[i]:
                continue
            values = [1 << k for k in range(len(a))]
            values[i] = g.add(values[i], 1 << m)
            for k in range(len(a)):
                gap = g.add(
                    image(g, values, a[k]), negative(g, g.double(values[k]))
                )
                if not gap:
                    continue
                for t in range(k):
                    if f[t] > f[k] and g.double(1 << t) == gap:
                        values[k] = g.add(values[k], 1 << t)
                        break
                else:
                    break
            else:
                out.append(values)
    return out


def structures(
    f: Sequence[int],
    seen: Sequence[int],
    allowed: Callable[[Structure], bool] = lambda a: True,
) -> list[Structure] | None:
    """The structures on a page, up to isomorphisms that are the identity on
    the page; None if there are too many. f: the filtrations, falling; seen: h0
    of each basis element. `allowed` is asked of every step, that is of the
    subgroup F^k for each k: what it refuses is left out."""
    level: list[Structure] = [()]
    i = 0
    while i < len(f):
        j = i + f[i:].count(f[i])
        deep = sum(k >= f[i] + 2 for k in f)
        new = []
        for a in level:
            g = Group(a)
            doubles = g.span(a)
            free = [k for k in range(deep) if k not in doubles]
            if 2 ** (len(free) * (j - i)) > CAP:
                return None
            hidden = [
                sum(b << k for b, k in zip(c, free, strict=True))
                for c in product((0, 1), repeat=len(free))
            ]
            rows = [
                [remainder(g, h | s, doubles) for h in hidden]
                for s in seen[i:j]
            ]
            todo = dict.fromkeys(product(*rows))
            moves = _automorphisms(a, f[:i])
            while todo:
                first = next(iter(todo))
                orbit = [first]
                del todo[first]
                for c in orbit:
                    for values in moves:
                        d = tuple(
                            remainder(g, image(g, values, v), doubles)
                            for v in c
                        )
                        if d in todo:
                            del todo[d]
                            orbit.append(d)
                if allowed(a + first):
                    new.append(a + first)
            if len(new) > KEEP:
                return None
        level = new
        i = j
    return level


def homomorphism(
    a: Structure,
    fa: Sequence[int],
    b: Structure,
    fb: Sequence[int],
    lead: Sequence[int | None],
    shift: int,
    kill: int | None = None,
) -> bool:
    """Is there a homomorphism a → b that sends e_i to lead[i] plus something of
    filtration > fa[i] + shift, and is it possible with 2^kill times it zero?
    lead[i] None: unknown, anything of filtration ≥ fa[i] + shift.

    The conditions 2φ(e_i) = φ(2e_i) (and 2^kill φ(e_i) = 0) are linear in the
    free parts of the φ(e_i): solved in a power of b, a block for each."""
    g = Group(b)
    size = len(b)
    blocks = len(a) * (1 if kill is None else 2)
    power = Group(tuple(t << size * k for k in range(blocks) for t in b))

    def conditions(i: int, e: int) -> int:
        """What the value e of φ(e_i) adds to the conditions."""
        out = g.double(e) << size * i
        for j in range(i + 1, len(a)):
            if a[j] >> i & 1:
                out |= negative(g, e) << size * j
        if kill is not None:
            for _ in range(kill):
                e = g.double(e)
            out |= e << size * (len(a) + i)
        return out

    total = 0
    free = []
    for i, known in enumerate(lead):
        above = fa[i] + shift
        if known is None:
            above -= 1
        else:
            total = power.add(total, conditions(i, known))
        free += [conditions(i, 1 << m) for m in range(size) if fb[m] > above]
    return not total or contains(power, power.span(free), total)


def exponent(a: Structure, f: Sequence[int], i: int) -> int:
    """The least k with 2^k x = 0 for some x = e_i + deeper."""
    g = Group(a)
    x = 1 << i
    deeper = [1 << j for j in range(len(a)) if f[j] > f[i]]
    k = 0
    while not contains(g, g.span(deeper), x):
        x = g.double(x)
        deeper = [g.double(d) for d in deeper]
        k += 1
    return k
