"""Rational certificates for the middle interval in note 141.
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


def base2(j2, l):
    rows = [2*z-2*(1+l)*a+4*h, 2*a+2*t+j2*c-4*z,
            2*z-4*t, 2*l*a-4*h, -j2*c, 2*h]
    return fmpz_mat([row.entries() for row in rows])


def check(name, low, count, expected):
    operators = [100*(Id+M) for M in (H, Q, P)]
    operators.append(100*Id+50*(P+U))
    operators.extend(100*Id+base2(j2, l)+2*P
                     for j2 in (low, low+1) for l in (0, 1))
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


check("delivery_lower", 2, 222, 1335)
check("delivery_upper", 3, 235, 1400)
