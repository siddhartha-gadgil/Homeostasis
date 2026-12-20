"""Exact quadratic certificates for all regulator totals above one."""
from itertools import combinations_with_replacement, product
from pathlib import Path
from math import isqrt
import json

from sympy import Matrix, Rational as R, zeros
from verify_unit import block, x

def check(Q):
    assert Q == Q.T
    while Q.rows:
        assert Q[0,0] > 0
        Q = Q[1:,1:] - Q[1:,0]*Q[0,1:]/Q[0,0]

def vertices(d):
    L = min(R(5,2), 1 + R(19,20)*d)
    pairs = [(0,R(1,6)), (0,R(1,2))]
    for k in (2,6):
        D = (k*d)**2 + 4
        scale = 10**12
        n = isqrt(int(D*scale**2))
        if n*n < D*scale**2:
            n += 1
        assert R(n,scale)**2 >= D
        H = (R(n,scale)-k*d)/2
        assert 0 < H <= 1
        pairs.append((H,(1-H)/k))
    for (g,y),(H,M) in product([(0,0),(1+d,0),(0,L),(1+d-L,L)],pairs):
        yield H,g,y,M

def verify():
    data = json.loads(Path(__file__).with_name("unit_all.json").read_text())
    ends = [R(30*i,19*64) for i in [0,1,*range(2,65,2)]] + [R(3)]
    assert len(ends) == len(data)
    count = 0
    for j,row in enumerate(data):
        Q = zeros(6)
        assert len(row) == 21
        for (a,b),v in zip(combinations_with_replacement(range(6),2),row):
            Q[a,b] = Q[b,a] = v
        check(Q)
        if j+1 < len(ends):
            vs = [v for d in ends[j:j+2] for v in vertices(d)]
        else:
            w = Q[:,3]-Q[:,5]
            assert w[0] > 0 and w == w[0]*Matrix([1]*5+[0])
            vs = [(H,1,y,(1-H)/k) for H,y,k in
                  product([R(0),R(1,5)],[0,R(5,2)],[2,6])]
        for H,g,y,M in vs:
            J = block(H,g,y,M)
            P = -Q*J-J.T*Q
            if H == 1 and y == 1:
                assert j == 0 and g == 0 and P*x == zeros(6,1)
                check(P[:5,:5])
            else:
                check(P)
            count += 1
    Q = Matrix([
        [208,185,183,138,186,49],
        [185,208,185,137,184,48],
        [183,185,212,135,181,46],
        [138,137,135,125,138,36],
        [186,184,181,138,210,49],
        [49,48,46,36,49,36]])
    check(Q)
    assert Q[:,3]-Q[:,5] == 89*Matrix([1]*5+[0])
    for H,y,M in product([0,1],[0,R(5,2)],[0,1]):
        J = block(H,0,y,M)-Matrix.eye(6)
        check(-Q*J-J.T*Q)
        count += 1
    print(len(data)+1, "positive definite forms,", count, "vertex checks passed")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify()
