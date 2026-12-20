"""Exact fixed and moving direction checks for 141. Run with python-flint."""
import json
from itertools import product
from pathlib import Path

from flint import fmpz_mat as Mat

assert __debug__
unit, V, fixed, moving = json.loads(Path(__file__).with_name('moving_capture.json').read_text())
assert len(V) == 390 and unit > 0 and unit % 10 == 0 and Mat(V).rank() == 6
Id = Mat([[int(i == j) for j in range(6)] for i in range(6)])
a, z, t, h, c, r = [Mat([row]) for row in Id.tolist()]
P = (c-r).transpose()*(-a-z-t-h-c)
Q = (c-r).transpose()*r
H = (h-a).transpose()*(-h-c-r)
U = (r-c).transpose()*c
Z = (z-c).transpose()*c
D1 = (h-a).transpose()*a - 2*Id


def base(l):
    rows = [z-(1+l)*a+2*h, a+t-2*z, z-2*t, l*a-2*h, 0*c, h]
    return Mat([row.entries() for row in rows])+P


def verify(directions, indices, target):
    """Check membership of target/100 in the symmetric hull."""
    n = len(directions)
    assert indices and all(0 <= j < 2*n for j in indices)
    rows = [[v if i < n else -v for v in directions[i % n]] for i in indices]
    basis = Mat(rows)
    assert basis.rank() == len(rows)
    R = basis.rref()[0]
    pivots = [next(j for j in range(len(target)) if R[i, j]) for i in range(len(rows))]
    square = Mat([[row[j] for row in rows] for j in pivots])
    weights = square.solve(Mat([[target[j]] for j in pivots]))
    assert basis.transpose()*weights == Mat([[v] for v in target])
    assert min(weights.entries()) >= 0 and sum(weights.entries()) <= 100


def vertex(A, H0, D, X, Y):
    # W=1. A,H0,D,X,Y are ten times a,h,d,x,x+c.
    return tuple(unit*v//10 for v in
                 (A, X-2*A-2*H0, A-D, H0, Y-X, 10+D//2-Y))


def weight2(v):
    return sum(k*x for k, x in zip((3, 2, 1, 4, 2, 2), v))


face = {vertex(A, H0, d, x, y)
        for A, H0, d in product((0, 4), (0, 2), (0, 2))
        for x in (0, 10+d//2) for y in (d//2, 10+d//2)}
assert max(map(lambda v: abs(weight2(v)), V)) == 2*unit
assert face == {tuple(x if weight2(v) > 0 else -x for x in v)
                for v in V if abs(weight2(v)) == 2*unit}

ops = [100*(Id+op) for op in (H, Q, P, Z, U)]
ops += [100*Id+base(l)+2*Z for l in (0, 1)]
ops.append(100*Id+D1)
seen = set()
for op in ops:
    for v, y in zip(V, (Mat(V)*op.transpose()).tolist()):
        if op == 100*(Id+U) and abs(weight2(v)) == 2*unit:
            continue
        if any(y) and tuple(y) not in seen:
            verify(V, fixed[len(seen)], y)
            seen.add(tuple(y))
assert len(seen) == len(fixed)

params = list(product((0, 4), (0, 2)))
ends = [V+[list(vertex(A, H0, 2, 0, y)) for A, H0 in params] for y in (1, 0)]
pairs = [u+v for u, v in zip(*ends)]
i = 0
for j, (A, H0) in enumerate(params):
    vs = [Mat([end[len(V)+j]]).transpose() for end in ends]
    verify(V, moving[i], (100*(Id+H)*vs[1]).entries())
    i += 1
    for op in ([base(0), D1] if A else [D1]):
        # At the moving vertices Jc=d for both endpoints including the limit.
        target = []
        for v in vs:
            image = (100*Id+op)*v
            if op != D1:
                image += (unit//5)*(z-c).transpose()
            target.extend(image.entries())
        verify(pairs, moving[i], target)
        i += 1
assert i == len(moving)
print(len(seen), "fixed images and", i, "moving direction tests verified")
