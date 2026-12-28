"""Exact matrix data for the three transfer area measurements in note 466.

The finite inequalities here are inputs for a Lean proof. This script
does not check the reduction from the differential equations.
"""

from fractions import Fraction
from itertools import combinations, product

# Coordinates are a, t, d = p+c, y, h, p on the tangent space.
# Use lexicographic slow minors followed by the five p-first minors.
PAIRS = list(combinations(range(5), 2)) + [(5, j) for j in range(5)]
D = [
    [80, 103, 20, -25, 9, 16, -35, 20, -36, -14],
    [103, 199, 41, -36, -8, 16, -42, 39, -74, -18],
    [20, 41, 46, 20, -1, 12, -4, 13, -14, -32],
    [-25, -36, 20, 96, 0, 9, 7, 13, 5, -23],
    [9, -8, -1, 0, 15, 7, -4, -1, 1, -3],
    [16, 16, 12, 9, 7, 23, -2, 20, -7, -11],
    [-35, -42, -4, 7, -4, -2, 26, -8, 22, 8],
    [20, 39, 13, 13, -1, 20, -8, 36, -19, -17],
    [-36, -74, -14, 5, 1, -7, 22, -19, 46, 12],
    [-14, -18, -32, -23, -3, -11, 8, -17, 12, 38],
]
F = [
    [137, 8, 16, -3, 83],
    [8, 50, 30, 4, 3],
    [16, 30, 47, 28, 32],
    [-3, 4, 28, 43, 33],
    [83, 3, 32, 33, 119],
]
MULTIPLIERS = [[0, 5, 3], [1, 0, 1], [3, 6, 0]]


def transpose(m):
    return [list(row) for row in zip(*m, strict=True)]


def combine(*terms):
    return [[sum(k * m[i][j] for k, m in terms)
             for j in range(len(terms[0][1][0]))]
            for i in range(len(terms[0][1]))]


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in transpose(b)] for row in a]


def wedge(a, b):
    return [a[i]*b[j]-a[j]*b[i] for i, j in PAIRS]


AXES = [[int(i == j) for j in range(6)] for i in range(6)]


def weights():
    slow = [wedge(AXES[i], AXES[j]) for i, j in PAIRS[:10]]
    base = mul(transpose(slow), mul(D, slow))
    # r = p - d - y - h. The third row is p - r.
    for u in (AXES[5], [0, 0, -1, -1, -1, 1], [0, 0, 1, 1, 1, 0]):
        fast = [wedge(u, x) for x in AXES[:5]]
        yield combine((1, base), (1, mul(transpose(fast), mul(F, fast))))


def compound(c, a, y):
    # c denotes ATP binding. The other two inputs are K*a and K*y.
    j = [
        [-2-y, -1, -1, -a, 1, 0],
        [-c, -c-2, -c, 0, -c, 0],
        [0, 1, -1, 0, 0, 1],
        [-y, 0, 1, -a, 1, -1],
        [y, 0, 0, a, -2, 0],
        [0, 1, 1, 0, 0, -1],
    ]
    return [[x+z for x, z in zip(wedge(j[i], AXES[l]), wedge(AXES[i], j[l]), strict=True)]
            for i, l in PAIRS]


def certificates():
    ws = list(weights())
    for c, a, y in product((2, 4), (0, 2), (0, 11)):
        j = compound(c, a, y)
        for i, w in enumerate(ws):
            t = mul(w, j)
            yield (c, a, y, i), combine(
                (-10, t), (-10, transpose(t)), (-sum(MULTIPLIERS[i]), w),
                *zip(MULTIPLIERS[i], ws, strict=True))


def pivots(matrix):
    if matrix != transpose(matrix):
        raise ValueError("Nonsymmetric matrix")
    m = [list(map(Fraction, row)) for row in matrix]
    while m:
        if m[0][0] <= 0:
            raise ValueError("Nonpositive pivot")
        yield m[0]
        m = [[x - row[0]*y/m[0][0] for x, y in zip(row[1:], m[0][1:], strict=True)]
             for row in m[1:]]


if __name__ == "__main__":
    for q in D, F:
        list(pivots(q))
    count = 0
    for corner, matrix in certificates():
        count += len(list(pivots(matrix)))
    if count != 24*15:
        raise ValueError("Incomplete corner checks")
    print("Both metrics and all 24 dissipation matrices are positive definite.")
