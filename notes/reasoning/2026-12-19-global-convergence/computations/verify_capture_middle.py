"""Exact norm certificate for note 137. Run with python-flint and assertions enabled.
"""
import json
from pathlib import Path

from flint import fmpz_mat

assert __debug__
Id = fmpz_mat([[int(i == j) for j in range(6)] for i in range(6)])
a, z, t, h, c, r = [fmpz_mat([row]) for row in Id.tolist()]
P = (c-r).transpose()*(-a-z-t-h-c)
Q = (c-r).transpose()*r
H = (h-a).transpose()*(-h-c-r)
U = (r-c).transpose()*c


def check():
    # Multiply the fixed drift at L=1/15 by 30.
    rows = [300*z-62*a+60*h, 60*a+150*t+15*c-330*z,
            30*z-180*t, 2*a-60*h, -15*c, 30*h]
    base = fmpz_mat([row.entries() for row in rows])
    operators = [3000*(Id+M) for M in [H, Q, U]]
    operators.extend(3000*Id+base+q*P for q in (2, 39))
    data = Path(__file__).with_name('capture137.json')
    V, supports = json.loads(data.read_text())
    assert fmpz_mat(V).rank() == 6
    W = V + [[-x for x in row] for row in V]
    seen = set()
    for M in operators:
        for y in (fmpz_mat(V)*M.transpose()).tolist():
            if not any(y) or tuple(y) in seen:
                continue
            indices = supports[len(seen)]
            seen.add(tuple(y))
            T = fmpz_mat([W[j] for j in indices]).transpose()
            R = T.transpose().rref()[0]
            rows = [next(j for j in range(6) if R[k, j]) for k in range(len(indices))]
            square = fmpz_mat([T.tolist()[j] for j in rows])
            weights = square.solve(fmpz_mat([[y[j]] for j in rows]))
            assert T*weights == fmpz_mat([[z] for z in y])
            assert min(weights.entries()) >= 0 and sum(weights.entries()) <= 3000
    assert len(seen) == len(supports)
    print(len(V), 'opposite pairs,', len(seen), 'distinct nonzero images verified')


check()
