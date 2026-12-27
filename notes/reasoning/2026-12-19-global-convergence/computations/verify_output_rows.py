"""Exact polytope checks for 143, 144, 146, 150 and 151. Requires python-flint."""
import json
from itertools import product
from pathlib import Path


def check(name, box, face=None, *, recover=None):
    """Use Flint by default or pass each selected support to a proof generator."""
    if recover is None:
        from flint import fmpz_mat
    path = Path(__file__).with_name(f"output_rows_{name}.json")
    bounds, rows, supports = json.loads(path.read_text())
    assert bounds == box
    lo, hi, left, right = box
    unit = 100 if name == 'product' else 8
    band = name.startswith('band')
    if band:
        unit = 800
        assert hi == unit
    step = 100*unit
    assert all(len(row) == 7 and row[-1] > 0 for row in rows)
    if recover is None:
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
        if recover is not None:
            recover(rows, idx, y, den)
            return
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

    if name.startswith("tile"):
        unit = 800
        step = unit*100
        j0,j1,l0,l1 = box
        triples = [(j,g,l) for j in (j0,j1) for g in (0,j) for l in (l0,l1)]
    elif name == "far":
        triples = product([left,right],[lo,hi],[0,7])
    else:
        triples = None
    if triples is not None:
        for reset in range(3):
            for a,z,t,h,c,r,d in rows:
                y = -h-c-r
                target = [(a-y,z,t,h+y,c,r), (a,z,t,h,c+r,0), (a,z,t,h,0,c+r)][reset]
                verify(tuple(step*v for v in target),step*d)
        for j,g,L in triples:
            for row in rows:
                a,z,t,h,c,r,d = row
                b = -g*(a+z+t+h+c)
                drift = (unit*(z-a+2*h)-L*a, unit*(a+t-2*z)+j*c, unit*(z-2*t),
                         L*a-2*unit*h, b-j*c, unit*h-b)
                verify(tuple(step*v+w for v,w in zip(row,drift)),step*d)
        assert len(seen)==len(supports)
        print(name, len(rows), len(seen))
        return rows
    if face is None:
        # Last coordinate homogenizes the affine dynamics of the slopes.
        assert all(d == r == 10000 and 0 <= c <= d for a,z,t,h,c,r,d in rows)
        assert [0,0,0,0,0,10000,10000] in rows
        for shift in [0, 1]:
            for a,z,t,h,c,r,d in rows:
                u = shift*c
                verify(tuple(200*x for x in (4*a-3*u,4*z-2*u,4*t-u,4*h-3*u,0,4*r)),800*d)
    else:
        def auxiliary(values):
            if band:
                verify(values,32000000)
                return
            scale = 1 if name in ("near", "product") else 8
            assert all(x % scale == 0 for x in values)
            verify(tuple(x // scale for x in values),320000 // scale)

        for a,z,t,h,c,r,d in face:
            factor = 100 if band else 1
            for s in [0, unit-lo if band else {"near": 1, "product": 2}.get(name, 8)]:
                A, Z, T = 480000*factor-4*s*a, 320000*factor-4*s*z, 160000*factor-4*s*t
                H, C = 640000*factor-4*s*h, 320000*factor-4*s*c
                auxiliary((A,Z,T,A,C+A-H,320000*factor+A-H))
                u = 80000*factor-s*c
                auxiliary((A-3*u,Z-2*u,T-u,H-3*u,0,0))
        for reset in range(4 if name == "product" else 3):
            for a,z,t,h,c,r,d in rows:
                u = a-h
                b = r-c
                target = [(a,z,t,a,c+u,r+u), (a,z,t,h,c,c), (a,z,t,h,r,r),
                          (a+b,z+b,t+b,h+b,r,r)][reset]
                verify(tuple(step*v for v in target),step*d)
    lower = {"near": 7, "product": 75}.get(name, 0)
    corners = product([left,right],[lo,hi],[lower,unit])
    if band:
        corners = ((j,g,L) for j in (left,right) for g in (0,j) for L in (lo,unit))
    for j,g,L in corners:
        if name == "product" and g != 0:
            continue
        for row in rows:
            a,z,t,h,c,r,d = row
            if face is not None and [2*v for v in row[:6]] == [r*v for v in (3,2,1,4,2,2)] and abs(r)==d:
                continue  # W is the moving row of slope zero
            force = 0
            if face is None:
                force, r = 4*r, 0
            b = g*(r-c)
            drift = (unit*(-a+z)+L*(h-a)+b+force, unit*(a-2*z+t)+b, unit*(z-2*t)+b,
                     unit*(2*a-2*h+r)+b, j*(z-c)+b, 0)
            verify(tuple(step*v+w for v,w in zip(row,drift)),step*d)
    assert len(seen)==len(supports)
    print(name, len(rows), len(seen))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    face = check("face", [0,8,0,8])
    check("upper", [3,8,3,8], face)
    check("lower", [2,3,2,8], face)
    check("far", [0,2,2,8])
    check("near", [0,2,2,8], face)
    check("product", [0,3,0,3], face)
    check("tile1", [16,50,0,200])
    check("tile2", [50,200,0,200])
    check("tile3", [50,200,200,600])
    check("tile4", [16,50,200,600])
    check("tile5", [16,50,600,720])
    check("tile6", [50,100,600,700])
    check("tile7", [100,200,600,700])
    check("band1", [700,800,100,200], face)
    check("band2", [720,800,24,50], face)
    check("band3", [700,800,50,100], face)
