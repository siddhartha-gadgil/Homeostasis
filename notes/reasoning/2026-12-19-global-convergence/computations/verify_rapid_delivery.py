"""Rational certificates for note 140.
Run with python-flint and assertions enabled.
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


def base(j, l):
    rows = [z-(1+l)*a+2*h, a+t+j*c-2*z, z-2*t, l*a-2*h, -j*c, h]
    return fmpz_mat([row.entries() for row in rows])


Z = (z-c).transpose()*c
extra = (h-a).transpose()*a - 2*Id


def check(name, count, expected, g2=None):
    if g2 is None:
        # J=2, g=1 and both endpoints of the dissociation interval.
        operators = [100*(Id+M) for M in (H, Q, P, Z)]
        operators.extend(100*Id+base(2, l)+P+i*U
                         for i in (0, 1) for l in (0, 1))
        operators.extend([100*Id+P+U, 100*Id+extra])
    else:
        # J=1, two values of twice the capture rate.
        operators = [100*(Id+M) for M in (H, Q, U, Z)]
        operators.extend(100*Id+2*base(1, l)+g*P
                         for g in (g2, g2+1) for l in (0, 1))
        operators.append(100*Id+2*extra)
    data = Path(__file__).with_name(name+'.json')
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


check('slow_capture', 227, 1565, 0)
check('moderate_capture', 226, 1538, 1)
check('rapid_delivery', 241, 1765)
