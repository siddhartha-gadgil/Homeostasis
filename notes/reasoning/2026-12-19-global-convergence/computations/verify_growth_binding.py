"""Rational certificates for the two closed norms in note 112.
Run with python-flint and assertions enabled.
"""
import json
from itertools import product
from pathlib import Path

from flint import fmpz_mat

assert __debug__
Id = fmpz_mat([[int(i == j) for j in range(6)] for i in range(6)])
a, z, t, h, c, r = [fmpz_mat([row]) for row in Id.tolist()]
P = (c-r).transpose()*(-a-z-t-h-c)
Q = (c-r).transpose()*r
H = (h-a).transpose()*(-h-c-r)
U = (r-c).transpose()*c


def base(j, L):
    rows = [z-(1+L)*a+2*h, a+t+j*c-2*z, z-2*t, L*a-2*h, -j*c, h]
    return fmpz_mat([row.entries() for row in rows])


def check(name, count, expected):
    operators = [100*(Id+M) for M in [H, P, Q, U]]
    for j, L in product([0, 1], repeat=2):
        if name == 'growth':
            operators.append(99*Id+8*base(j, L))
        else:
            operators.extend(100*Id+base(j, L)+G for G in [-2*Id, U, Q])
    data = Path(__file__).with_name('binding_'+name+'.json')
    V, supports = json.loads(data.read_text())
    assert len(V) == count and fmpz_mat(V).rank() == 6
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
            assert min(weights.entries()) >= 0 and sum(weights.entries()) <= 100
    assert len(seen) == len(supports) == expected
    print(name, count, 'opposite pairs,', expected, 'distinct nonzero images verified')


check('growth', 216, 1430)
check('mix', 30, 310)
