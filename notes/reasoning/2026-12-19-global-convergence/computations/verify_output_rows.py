"""Exact dual polytope checks for 143. Requires python-flint."""
import json
from itertools import product
from pathlib import Path

from flint import fmpz_mat


def check(name, box, face=None):
    path = Path(__file__).with_name(f"output_rows_{name}.json")
    bounds, rows, supports = json.loads(path.read_text())
    assert bounds == box
    lo, hi, left, right = box  # eight times g and J bounds
    assert all(len(row) == 7 and row[-1] > 0 for row in rows)
    assert fmpz_mat([row[:6] for row in rows]).rank() == 6
    signed = rows + [[-v for v in row[:6]] + [row[6]] for row in rows]
    weights = iter(supports)
    seen = set()

    def verify(y, den):
        if not any(y) or (y, den) in seen:
            return
        seen.add((y, den))
        idx = next(weights)
        assert all(0 <= i < len(signed) for i in idx)
        basis = [signed[i] for i in idx]
        mat = fmpz_mat([row[:6] for row in basis])
        echelon, _, rank = mat.rref()
        assert rank == len(idx)
        cols = [next(j for j in range(6) if echelon[i, j]) for i in range(rank)]
        square = fmpz_mat([[row[j] for row in basis] for j in cols])
        coeff = square.solve(fmpz_mat([[y[j]] for j in cols]))
        assert mat.transpose() * coeff == fmpz_mat([[v] for v in y])
        assert min(coeff.entries()) >= 0
        assert sum(row[-1] * w for row, w in zip(basis, coeff.entries())) <= den

    if face is None:
        # Last coordinate homogenizes the affine dynamics of the slopes.
        assert all(d == r == 10000 and 0 <= c <= d for a,z,t,h,c,r,d in rows)
        assert [0,0,0,0,0,10000,10000] in rows
        for shift in [0, 1]:
            for a,z,t,h,c,r,d in rows:
                u = shift*c
                verify(tuple(200*x for x in (4*a-3*u,4*z-2*u,4*t-u,4*h-3*u,0,4*r)),800*d)
    else:
        for a,z,t,h,c,r,d in face:
            for s in [0,1]:
                A, Z, T = 60000-4*s*a, 40000-4*s*z, 20000-4*s*t
                H, C = 80000-4*s*h, 40000-4*s*c
                verify((A,Z,T,A,C+A-H,40000+A-H),40000)
                u = 10000-s*c
                verify((A-3*u,Z-2*u,T-u,H-3*u,0,0),40000)
        for reset in range(3):
            for a,z,t,h,c,r,d in rows:
                u = a-h
                target = [(a,z,t,a,c+u,r+u), (a,z,t,h,c,c), (a,z,t,h,r,r)][reset]
                verify(tuple(800*v for v in target),800*d)
    for j,g,L in product([left,right],[lo,hi],[0,1]):
        for row in rows:
            a,z,t,h,c,r,d = row
            if face is not None and [2*v for v in row[:6]] == [r*v for v in (3,2,1,4,2,2)] and abs(r)==d:
                continue  # W is the moving row of slope zero
            force = 0
            if face is None:
                force, r = 4*r, 0
            b = g*(r-c)
            drift = (8*(-a+z+L*(h-a))+b+force, 8*(a-2*z+t)+b, 8*(z-2*t)+b,
                     8*(2*a-2*h+r)+b, j*(z-c)+b, 0)
            verify(tuple(800*v+w for v,w in zip(row,drift)),800*d)
    assert len(seen)==len(supports)
    print(name, len(rows), len(seen))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    face = check("face", [0,8,0,8])
    check("upper", [3,8,3,8], face)
    check("lower", [2,3,2,8], face)
