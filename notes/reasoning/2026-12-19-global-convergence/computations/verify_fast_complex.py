"""Rational area certificate for note 110. Requires python-flint and assertions."""
import json
from itertools import combinations
from pathlib import Path

from flint import fmpz_mat

assert __debug__
pairs = list(combinations(range(5), 2))


def identity(n):
    return fmpz_mat([[int(i == j) for j in range(n)] for i in range(n)])


def wedge(A):
    return fmpz_mat([[A[i, k]*A[j, l] - A[i, l]*A[j, k]
                      for k, l in pairs] for i, j in pairs])


A = fmpz_mat([[0, 0, 1, -1, 0], [-3, -3, 0, 0, 2],
              [1, 1, -2, 0, -1], [0, 0, 0, -1, 0], [0, 0, 1, 0, 0]])
B = wedge(identity(5)+A) - wedge(A) - identity(10)
maps = []
for i, row in [(3, [-1, -1, -1, 0, 0]), (3, [1, 0, 0, 0, -1]),
               (3, [0]*5), (4, [0]*5), (4, [1, 0, 0, 0, 0])]:
    M = identity(5)
    for j, value in enumerate(row):
        M[i, j] = value
    maps.append(5*wedge(M))
maps.append(5*identity(10)+B)

# The data give integer generators and supports, in order of first
# occurrence of distinct nonzero images. No floating point is used.
V, supports = json.loads(Path(__file__).with_name('fast_complex.json').read_text())
assert len(V) == 646 and fmpz_mat(V).rank() == 10
W = V + [[-v for v in row] for row in V]
seen = set()
for M in maps:
    for y in (fmpz_mat(V)*M.transpose()).tolist():
        if not any(y) or tuple(y) in seen:
            continue
        indices = supports[len(seen)]
        seen.add(tuple(y))
        U = 5*fmpz_mat([W[j] for j in indices]).transpose()
        R = U.transpose().rref()[0]
        rows = [next(j for j in range(10) if R[k, j]) for k in range(len(indices))]
        square = fmpz_mat([U.tolist()[j] for j in rows])
        c = square.solve(fmpz_mat([[y[j]] for j in rows]))
        assert U*c == fmpz_mat([[z] for z in y])
        assert min(c.entries()) >= 0 and sum(c.entries()) <= 1
assert len(seen) == len(supports) == 2270
print("Verified 646 opposite pairs and 2270 distinct nonzero images.")
