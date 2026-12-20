"""Rational check for the three output-dependent balls in 138.

Run with python-flint and assertions enabled. The supports index the
directions in capture137.json, then e_r and e_c, then their negatives.
"""
import json
from pathlib import Path

from flint import fmpz_mat as Mat

assert __debug__
here = Path(__file__).parent
V, _ = json.loads((here / 'capture137.json').read_text())
cases = json.loads((here / 'capture_affine.json').read_text())
assert len(V) == 171 and len(cases) == 3
unit = 184770082751410165548000 * 3600**93
V.extend([[0, 0, 0, 0, 0, unit], [0, 0, 0, 0, unit, 0]])
n = len(V)
assert Mat(V).rank() == 6
signed = V + [[-v for v in x] for x in V]
Id = Mat([[int(i == j) for j in range(6)] for i in range(6)])
a, z, t, h, c, r = [Mat([row]) for row in Id.tolist()]
Q = (c-r).transpose()*r
U = (r-c).transpose()*c
H = (h-a).transpose()*(-h-c-r)
den = 2400
scale = 10**10


def step(s, g60):
    """2400 times the length 1/40 Euler step, L=(1-s)/15."""
    transfer = -g60*(a+z+t+h+c)
    binding = 4*(1-s)*a
    rows = [600*z-120*a-binding+120*h, 120*a+300*t+30*c-660*z,
            60*z-360*t, binding-120*h, transfer-30*c, 60*h-transfer]
    return den*Id + Mat([row.entries() for row in rows])


def costs(y, support, slopes):
    """Recover a positive combination, returning its costs at s=0,1."""
    if not support:
        assert not any(y)
        return 0, 0
    assert all(0 <= j < 2*n for j in support)
    basis = Mat([signed[j] for j in support])
    assert basis.rank() == len(support)
    reduced = basis.rref()[0]
    pivots = [next(k for k in range(6) if reduced[i, k])
              for i in range(len(support))]
    sub = Mat([[signed[j][k] for j in support] for k in pivots])
    w = sub.solve(Mat([[y[k]] for k in pivots]))
    assert basis.transpose()*w == Mat([[v] for v in y])
    assert min(w.entries()) >= 0
    return (scale*sum(w.entries()),
            sum(x*(scale+slopes[j % n]) for x, j in zip(w.entries(), support)))


for (lo, hi), (d, supports) in zip([(4, 21), (21, 48), (48, 78)], cases):
    assert len(d) == n and all(type(x) is int and 2*abs(x) <= scale for x in d)
    assert len(supports) == 7*n
    operators = [den*(Id+op) for op in (Q, U, H)]
    operators.extend(step(s, g) for s in (1, 0) for g in (lo, hi))
    costs_at = []
    for k, op in enumerate(operators):
        images = (Mat(V)*op.transpose()).tolist()
        costs_at.append([costs(y, supports[n*k+i], d) for i, y in enumerate(images)])
    for i in range(n):
        b0, b1 = den*scale, den*(scale+d[i])
        for k in range(3):
            u, v = costs_at[k][i]
            assert u <= b0 and v <= b1
        for k in (3, 4):
            c00, c01 = costs_at[k+2][i]  # s=0 image, priced at 0 and 1
            c10, c11 = costs_at[k][i]    # s=1 image, priced at 0 and 1
            assert c00 <= b0 and c11 <= b1 and c01+c10 <= b0+b1
    print(f'g in [{lo}/60, {hi}/60]: {7*n} representations checked')
