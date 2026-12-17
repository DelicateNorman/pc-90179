"""Small illustrative checks. No optimizer; see Certificate.lean for the theorem."""

from fractions import Fraction as F
from functools import reduce
from itertools import product
import numpy as np


def kron(xs):
    return reduce(np.kron, xs)


def pt(x, d):
    return x.reshape(d, d, d, d).transpose(0, 3, 2, 1).reshape(x.shape)


def group(xs, dims):
    # permute interleaved Choi legs into input words vs output words
    n = len(xs)
    axes = [j + 2 * i for j in range(2) for i in range(n)]
    y = kron(xs)
    return (
        y.reshape([d for d in dims for _ in (0, 1)] * 2)
        .transpose(axes + [a + 2 * n for a in axes])
        .reshape(y.shape)
    )


def threshold(dims, weights, rect=False):
    rng = np.random.default_rng(179)

    def local(d, u):
        # Separate signed phase for the saturated pair; other rows can differ.
        v = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        v /= np.linalg.norm(v, axis=1)[:, None]
        v[1] = 1j * v[0]
        corr = v @ v.conj().T
        if rect:
            corr = np.eye(d, dtype=complex)
            corr[0, 1] = corr[1, 0] = 1
        K = np.zeros((d * d, d * d), dtype=complex)
        K[:: d + 1, :: d + 1] = corr - np.eye(d)
        Q = np.diag(1 - np.eye(d).ravel())
        a = max(0, u - 1)
        P = np.eye(d * d) + min(u, 1) * K
        J = np.eye(d * d) + u * K
        return P, Q, K, J, a

    data = [local(d, u) for d, u in zip(dims, weights)]
    P, Q, K, J, a = map(list, zip(*data))
    d = int(np.prod(dims))
    total = group(J, dims)
    # Independent subset construction for the positive and co-positive parts.
    X = (2 - np.prod(1 + np.array(a))) * group(P, dims)
    Y = np.zeros_like(X)
    for S in product(range(2), repeat=len(dims)):
        if not any(S):
            continue
        fac = np.prod([w for w, b in zip(a, S) if b])
        q = group([q if b else p for b, q, p in zip(S, Q, P)], dims)
        k = group([k if b else p for b, k, p in zip(S, K, P)], dims)
        X += fac * (group(P, dims) - q)
        Y += fac * pt(q + k, d)
    assert np.linalg.norm(total - X - pt(Y, d)) < 1e-9
    assert np.linalg.eigvalsh(Y)[0] > -1e-10

    active = [int(u >= 1) for u in weights]
    j = np.ravel_multi_index(tuple(active), dims)
    x = np.eye(d, dtype=complex)[0]
    y = x.copy()
    x[j] = 1
    y[j] = -((1j if not rect else 1) ** sum(active))
    xy = np.kron(x, y)
    obs = np.vdot(xy, total @ xy)
    expected = 4 - 2 * np.prod(1 + np.array(a))
    assert abs(obs - expected) < 1e-10
    if expected >= -1e-10:
        assert np.linalg.eigvalsh(X)[0] > -1e-10
    else:
        assert obs.real < 0
        assert np.linalg.eigvalsh(X)[0] < -1e-10
    if any(u > 1 for u in weights):
        assert np.linalg.eigvalsh(total)[0] < -1e-7
        assert np.linalg.eigvalsh(pt(total, d))[0] < -1e-7


def swap_corner(d):
    flip = np.eye(4).reshape(2, 2, 2, 2).transpose(0, 1, 3, 2).reshape(4, 4)
    z = np.eye(2).ravel()
    K = np.outer(z, z) - np.diag(z)
    X = np.kron(np.eye(2), [[0, 1], [1, 0]])
    V = np.kron(np.eye(2), [[0, 1], [-1, 0]])
    for i in range(1, 20):
        f = -F(i, 40)
        u = 1 - 2 * f
        J = (np.eye(4) + float(u) * K) / 4
        assert np.allclose(X @ J @ X.T, pt(J, 2))
        q = V @ J @ V.T
        assert np.isclose(np.trace(flip @ q), float(f))
        # Recover the two eigenvalues from the symmetric/antisymmetric masses.
        sym = (1 + f) / (d * (d + 1))
        asym = (1 - f) / (d * (d - 1))
        assert (sym + asym) / 2 == (d - f) / (d * (d * d - 1))
        assert (sym - asym) / 2 == (d * f - 1) / (d * (d * d - 1))
        assert (sym + asym) / 2 + d * (sym - asym) / 2 == f / d


def direct(d, e):
    # Map X -> tr(X) I + u off-diag(X) at order two, applied
    # directly to the rank-one input (no Choi regrouping).
    for u, v in [(1.25, 1.6), (1.25, 1.601), (1.25, 1.599)]:

        def local(i, j, w, m):
            if i == j:
                return np.eye(m)
            z = np.zeros((m, m))
            z[i, j] = w
            return z

        output = sum(
            np.kron(local(i, j, u, d), local(i, j, v, e))
            for i, j in product(range(2), repeat=2)
        )
        assert abs(np.linalg.eigvalsh(output)[0] - (2 - u * v)) < 1e-13


if __name__ == "__main__":
    for dims, rest in [
        ([2], []),
        ([3, 2], [1.25]),
        ([2, 2, 3], [0.4, 1.35]),
        ([2, 2, 2, 2], [1.1, 1.2, 1.3]),
        ([3, 4], [1.04]),
    ]:
        for t in [1.999, 2, 2.001]:
            for simple in (False, True):
                threshold(dims, rest + [t / np.prod(np.maximum(rest, 1))], simple)
    print("30 subset decompositions / GHZ tests: below, at and above the threshold.")
    for d in range(2, 20):
        swap_corner(d)
        direct(2, d)
    print("342 Werner parameter tests and 54 direct two-factor output tests passed.")
