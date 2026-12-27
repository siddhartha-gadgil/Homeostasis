"""Small exact solves shared by the weighted hull proof generators."""
from fractions import Fraction
import math


def solve(vertices, indices, y):
    """Express y using signed coefficients of the unsigned columns."""
    ids = [j % len(vertices) for j in indices]
    mat = [[Fraction(vertices[j][i]) for j in ids] + [Fraction(y[i])] for i in range(len(y))]
    for j in range(len(ids)):
        pivot = next(i for i in range(j, len(y)) if mat[i][j])
        mat[pivot], mat[j] = mat[j], mat[pivot]
        mat[j] = [v / mat[j][j] for v in mat[j]]
        for i in range(len(y)):
            if i != j and mat[i][j]:
                mat[i] = [x-mat[i][j]*v for x, v in zip(mat[i], mat[j])]
    assert all(not r[-1] for r in mat[len(ids):])
    return [(i, mat[j][-1]) for j, i in enumerate(ids) if mat[j][-1]]


def terms(w, den):
    return "[" + ",".join(f"({i},{int(a*den)})" for i, a in w) + "]"


def denominator(w):
    return math.lcm(*(a.denominator for _, a in w))
