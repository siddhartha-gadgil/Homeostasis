"""Area certificates for note 117. Requires SciPy and enabled assertions."""
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path

from scipy.optimize import linprog

pairs = tuple(combinations(range(4), 2))
eye = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
X, U, H, S = eye
zero = (0,)*4


def wedge(a, b):
    return [[a[i][k]*b[j][l] - a[i][l]*b[j][k] for k, l in pairs]
            for i, j in pairs]


def images(v, corners, step, copy_x):
    resets = [(2, X), (2, U), (2, zero), (3, X), (3, U), (3, zero)]
    if copy_x:
        resets.append((0, H))
    for i, dest in resets:
        a = list(eye)
        a[i] = dest
        yield apply(v, wedge(a, a))
    for t, o in corners:
        a = [(-t, 0, t, -1), (0, 0, -o, -1),
             (0, 0, -o, 0), (0, 0, 0, -1)]
        b, c = apply(v, wedge(a, eye)), apply(v, wedge(eye, a))
        yield tuple(x + step*(y + z) for x, y, z in zip(v, b, c))


def apply(v, m):
    return tuple(sum(a*b for a, b in zip(v, col)) for col in zip(*m))


def check(rows, corners, step, copy_x=False):
    # Rational elimination to certify that the forms define a norm.
    basis = {}
    for v in rows:
        u = list(map(F, v))
        for i in range(6):
            if not u[i]:
                continue
            if i not in basis:
                basis[i] = [x/u[i] for x in u]
                break
            u = [x-u[i]*y for x, y in zip(u, basis[i])]
    assert len(basis) == 6
    signed = [tuple(s*a for a in v) for v, s in product(rows, (1, -1))]
    targets = set(y for v in rows for y in images(v, corners, step, copy_x))
    for y in sorted(targets):
        if y in signed or not any(y):
            continue
        # Floating point only suggests a witness. Every coefficient,
        # sum and coordinate of the proposed representation is checked.
        sol = linprog([1]*len(signed), A_eq=list(zip(*signed)), b_eq=list(map(float, y)))
        assert sol.success
        weights = [F(float(x)).limit_denominator(1000000) for x in sol.x]
        assert min(weights) >= 0 and sum(weights) <= 1
        assert apply(weights, signed) == y
    print(len(rows), "forms,", len(targets), "distinct images")


low, mid, high = json.loads(Path(__file__).with_name("transfer_faster.json").read_text())
check(low, [(0, 0), (F(1, 2), 0), (1, 1), (0, 1)], F(1, 4))
check(mid, [(F(1, 2), 0), (1, 0), (F(2, 3), F(1, 3))], F(1, 2))
check(high, [(1, 0), (0, 1)], F(1, 2), True)
