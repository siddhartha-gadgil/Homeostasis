"""Rational check of the two area blocks in 147. Run with python-flint."""
from itertools import combinations, product
import json
from pathlib import Path
from flint import fmpz_mat as Mat

if not __debug__:
    raise RuntimeError("Enable assertions")

pairs = list(combinations(range(5), 2))
eye = [[int(i == j) for j in range(5)] for i in range(5)]
rays = [[0,-1,-1,2,0], [0,0,0,0,4], [0,0,4,0,0], [0,4,-4,0,0],
        [4,-4,0,0,0], [4,0,0,-4,0], [4,0,0,-4,4]]  # four times V
reset = Mat([[1,0,0,1,1], eye[1], eye[2], [0,0,0,0,-1], eye[4]])
drifts = [Mat([[-1-L,1,0,2,0], [1,-2,1,0,0], [0,1,-2,0,0],
               [L,0,0,-2,0], eye[3]]) for L in (0,2)]


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def polar():
    # Enumerate the vertices of V^polar, returning twice each up to sign.
    out = set()
    for basis in combinations(rays, 5):
        m = Mat(list(basis))
        if not m.det():
            continue
        for signs in product([-8,8], repeat=4):
            p = m.solve(Mat([[s] for s in (8,)+signs])).entries()
            if max(abs(dot(p, v)) for v in rays) > 8:
                continue
            x = [int(v) for v in p]
            assert all(a == b for a,b in zip(x,p))
            sign = 1 if max(x, key=abs) > 0 else -1
            out.add(tuple(sign*a for a in x))
    return sorted(out)


def wedge(x,y):
    return [x[i]*y[j]-x[j]*y[i] for i,j in pairs]


def exterior(m):
    return Mat([wedge([m[i,k] for k in range(5)], [m[j,k] for k in range(5)])
                for i,j in pairs])


def act(x,m):
    return [int(t) for t in (Mat([list(x)])*m).entries()]


duals = polar()
assert len(duals) == 32
for m in [reset]+[100*Mat(eye)+A for A in drifts]:
    for x in duals:
        assert max(abs(dot(act(x,m),v)) for v in rays) <= (8 if m == reset else 800)

rows, supports = json.loads(Path(__file__).with_name("block_area.json").read_text())
assert all(len(row) == 11 and row[-1] > 0 for row in rows)
assert Mat([row[:10] for row in rows]).rank() == 10
signed = rows + [[-v for v in row[:10]]+[row[-1]] for row in rows]
weights = iter(supports)
seen = set()


def verify(y, den):
    assert den > 0
    key = tuple(y)+(den,)
    if not any(y) or key in seen:
        return
    seen.add(key)
    idx = next(weights)
    assert all(0 <= i < len(signed) for i in idx)
    basis = [signed[i] for i in idx]
    m = Mat([row[:10] for row in basis])
    echelon, _, rank = m.rref()
    assert rank == len(idx)
    cols = [next(j for j in range(10) if echelon[i,j]) for i in range(rank)]
    square = Mat([[row[j] for row in basis] for j in cols])
    coeff = square.solve(Mat([[y[j]] for j in cols]))
    assert m.transpose()*coeff == Mat([[v] for v in y])
    assert min(coeff.entries()) >= 0
    assert dot([row[-1] for row in basis], coeff.entries()) <= den


for G in [eye[4], [1,1,1,1,0]]:
    for p in duals:
        verify(wedge(G,p), 2)
R = exterior(reset)
for row in rows:
    verify(act(row[:10],R),row[-1])
inputs = [wedge([0,1,0,0,-1],v) for v in rays]
for A in drifts:
    B = exterior(Mat(eye)+A)-exterior(A)-exterior(Mat(eye))
    for row in rows:
        x,d = row[:10],row[-1]
        gain = max(abs(dot(x,u)) for u in inputs)
        assert gain <= 12*d
        y = [80*(100*v+w) for v,w in zip(x,act(x,B))]
        verify(y,8000*d-gain)
assert len(seen) == len(supports)
print(len(duals), len(rows), len(seen))
