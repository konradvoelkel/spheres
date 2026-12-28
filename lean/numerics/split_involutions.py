"""Numerical check of the involutions of `AtlasOfSpheres/Theory/Equivariant/EquivariantExceptional.lean`.

The involution of a compact exceptional group is the conjugation by one antilinear map, the complex conjugation
of the coefficients followed by the sign on the second quaternion of each octonion. This script computes the
dimension of the Lie algebra it fixes. For an involution of a simple compact group of dimension d and rank r
that dimension is at least (d - r)/2, with equality only for the involution of the split form; so 6, 24, 36,
63, 120 for G₂, F₄, E₆, E₇, E₈ say that it is this one.

G₂ and F₄: the derivations of the octonions and of the Albert algebra, found by linear algebra. E₆ and E₇: the
spans of the endomorphisms `A ∨ B` and `P × Q`. In a unitary basis of real vectors the compact form is
`φ* = -φ`, so the fixed part has the dimension of the +1 eigenspace of `φ ↦ -g φᵗ g`, with g the signs. E₈:
the same count on 𝔢₈ = 𝔢₇ ⊕ 𝔓 ⊕ 𝔓 ⊕ ℂ³, where the linear map exchanges the two 𝔓 and the last two ℂ and is
-1 on the first ℂ, so that only 𝔢₇ and this ℂ give a trace. It takes a few seconds.

numpy is not a dependency of the project:

    uv run --with numpy python lean/numerics/split_involutions.py
"""

from __future__ import annotations

from collections.abc import Callable

import numpy as np

RNG = np.random.default_rng(1)
Vec = np.ndarray
SIGNS = np.array([1.0] * 4 + [-1.0] * 4)


def quaternion_mul(a: Vec, b: Vec) -> Vec:
    return np.array(
        [
            a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
            a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
            a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
            a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
        ]
    )


def quaternion_conj(a: Vec) -> Vec:
    return np.array([a[0], -a[1], -a[2], -a[3]])


def octonion_mul(x: Vec, y: Vec) -> Vec:
    """The Cayley–Dickson double: (a, b)(c, d) = (ac - d̄b, da + bc̄)."""
    a, b, c, d = x[:4], x[4:], y[:4], y[4:]
    return np.concatenate(
        [
            quaternion_mul(a, c) - quaternion_mul(quaternion_conj(d), b),
            quaternion_mul(d, a) + quaternion_mul(b, quaternion_conj(c)),
        ]
    )


def octonion_conj(x: Vec) -> Vec:
    return np.concatenate([quaternion_conj(x[:4]), -x[4:]])


def albert_mul(p: Vec, q: Vec) -> Vec:
    """The product of `CompactAlbertAlgebra`: three diagonal entries, then three octonions."""
    a, b = p[:3], q[:3]
    x, y = p[3:].reshape(3, 8), q[3:].reshape(3, 8)
    diag, off = [], []
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        traces = [
            2 * octonion_mul(x[m], octonion_conj(y[m]))[0] for m in (j, k)
        ]
        diag.append(a[i] * b[i] + sum(traces) / 2)
        mixed = octonion_mul(x[j], y[k]) + octonion_mul(y[j], x[k])
        off.append(
            ((a[j] + a[k]) * y[i] + (b[j] + b[k]) * x[i] + octonion_conj(mixed))
            / 2
        )
    return np.concatenate([diag, *off])


def structure(mul: Callable[[Vec, Vec], Vec], n: int) -> np.ndarray:
    one = np.eye(n)
    return np.array([[mul(x, y) for y in one] for x in one])


def derivations(t: np.ndarray) -> np.ndarray:
    n = len(t)
    one = np.eye(n)
    m = (
        np.einsum("ijl,km->ijmkl", t, one)
        - np.einsum("kjm,il->ijmkl", t, one)
        - np.einsum("ikm,jl->ijmkl", t, one)
    ).reshape(-1, n * n)
    _, s, v = np.linalg.svd(m.T @ m)
    return v[s < 1e-8].reshape(-1, n, n)


def span(elements: np.ndarray) -> np.ndarray:
    n = elements.shape[1]
    _, s, v = np.linalg.svd(
        elements.reshape(len(elements), -1), full_matrices=False
    )
    return v[s > 1e-8].reshape(-1, n, n)


def fixed(algebra: np.ndarray, f: Callable[[np.ndarray], np.ndarray]) -> float:
    """The dimension of the fixed space of the involution f of the span; fails if f does not map it to itself."""
    n = algebra.shape[1]
    basis = np.linalg.qr(algebra.reshape(len(algebra), -1).T)[0]
    image = np.array([f(b.reshape(n, n)).ravel() for b in basis.T]).T
    assert np.allclose(basis @ (basis.T @ image), image)
    return float((len(algebra) + np.trace(basis.T @ image)) / 2)


ALBERT = structure(albert_mul, 27)
UNIT = np.array([1.0] * 3 + [0.0] * 24)


def product(a: Vec, b: Vec) -> Vec:
    return np.einsum("i,j,ijk", a, b, ALBERT)


def trace(a: Vec) -> float:
    return float(a[:3].sum())


def form(a: Vec, b: Vec) -> float:
    return trace(product(a, b))


def cross(a: Vec, b: Vec) -> Vec:
    c = trace(a) * trace(b) - form(a, b)
    return (2 * product(a, b) - trace(a) * b - trace(b) * a + c * UNIT) / 2


def vee(a: Vec, b: Vec, x: Vec) -> Vec:
    return form(b, x) / 2 * a + form(a, b) / 6 * x - 2 * cross(b, cross(a, x))


def freudenthal_cross(p: Vec, q: Vec, r: Vec) -> Vec:
    x, y, xi, eta = p[:27], p[27:54], p[54], p[55]
    z, w, zeta, om = q[:27], q[27:54], q[54], q[55]
    u, v, c, d = r[:27], r[27:54], r[54], r[55]
    a = -(2 * cross(y, w) - xi * z - zeta * x) / 4
    b = (2 * cross(x, z) - eta * w - om * y) / 4
    nu = (form(x, w) + form(z, y) - 3 * (xi * om + zeta * eta)) / 8
    first = -(vee(x, w, u) + vee(z, y, u)) / 2 - nu / 3 * u
    second = (vee(w, x, v) + vee(y, z, v)) / 2 + nu / 3 * v
    return np.concatenate(
        [
            first + 2 * cross(b, v) + d * a,
            second + 2 * cross(a, u) + c * b,
            [form(a, v) + nu * c, form(b, u) - nu * d],
        ]
    )


def unitary(f: Callable[[Vec], Vec], scale: Vec) -> np.ndarray:
    """The matrix of f in the basis that is orthonormal for the Hermitian form."""
    m = np.array([f(e) for e in np.eye(len(scale))]).T
    return scale[:, None] * m / scale


def main() -> None:
    g27 = np.concatenate([np.ones(3), np.tile(SIGNS, 3)])
    s27 = np.sqrt(np.concatenate([np.ones(3), np.full(24, 2.0)]))
    g56 = np.concatenate([g27, g27, np.ones(2)])
    s56 = np.concatenate([s27, s27, np.ones(2)])

    g2 = derivations(structure(octonion_mul, 8))
    print("G2", len(g2), fixed(g2, lambda d: SIGNS[:, None] * d * SIGNS))
    f4 = derivations(ALBERT)
    print("F4", len(f4), fixed(f4, lambda d: g27[:, None] * d * g27))

    def random_vee() -> np.ndarray:
        a, b = RNG.normal(size=(2, 27))
        return unitary(lambda x: vee(a, b, x), s27)

    e6 = span(np.array([random_vee() for _ in range(90)]))
    print("E6", len(e6), fixed(e6, lambda d: -(g27[:, None] * d * g27).T))

    def random_cross() -> np.ndarray:
        p, q = RNG.normal(size=(2, 56))
        return unitary(lambda r: freudenthal_cross(p, q, r), s56)

    e7 = span(np.array([random_cross() for _ in range(150)]))
    half = fixed(e7, lambda d: -(g56[:, None] * d * g56).T)
    print("E7", len(e7), half)
    dim = len(e7) + 2 * 56 + 3
    print("E8", dim, (dim + (2 * half - len(e7)) - 1) / 2)


if __name__ == "__main__":
    main()
