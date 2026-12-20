"""Exact polyhedral norm checks. SciPy suggests supports, SymPy verifies."""
from itertools import product
from scipy.optimize import linprog
import sympy as sp

R = sp.Rational
half = R(1, 2)
vertices = sp.Matrix([
    [-60,0,0,60,-60,0], [-60,0,0,60,0,-60],
    [-60,15,0,30,-30,0], [-60,15,0,30,15,-45],
    [-60,30,0,30,0,30], [-60,30,0,30,30,0],
    [-60,60,0,30,-30,30], [-60,60,0,30,0,0],
    [-48,18,-12,42,-42,0], [-48,18,-12,42,0,-42],
    [-40,0,0,0,0,0], [-40,0,0,0,40,-40],
    [-30,15,0,0,-30,0], [-30,15,0,0,15,-45],
    [-30,60,0,0,-30,30], [-30,60,0,0,0,0],
    [0,-60,0,0,0,0], [0,-60,0,0,60,-60],
    [0,-30,0,30,-30,0], [0,-30,0,30,0,-30],
    [0,-21,6,-12,-18,0], [0,-21,6,-12,27,-45],
    [0,-18,12,6,42,0], [0,-18,12,6,0,42],
    [0,-3,6,-12,-36,0], [0,-3,6,-12,9,-45],
    [0,0,-120,0,0,0], [0,0,-120,0,120,-120],
    [0,0,0,-30,0,0], [0,0,0,-30,30,-30],
    [0,0,0,0,-60,0], [0,0,0,0,0,-60],
]).T
V = vertices.row_join(-vertices)
a, z, t, h, c, r = map(sp.Matrix, sp.eye(6).tolist())
p = -a-z-t-h-c
y = -h-c-r
binding = [(c-r)*p.T, (c-r)*r.T, (h-a)*y.T, (r-c)*c.T]


def base(B, D, O, J, L):
    # A=1, C=B, F=D, N=O, I=D. L=k*y_star.
    return sp.Matrix.hstack(
        B*z-(1+L)*a+2*O*h,
        a+D*t+J*c-2*B*z,
        B*z-2*D*t,
        L*a-2*O*h,
        -(D+J)*c,
        O*h+D*c,
    ).T


def witness(v, M):
    # Mv must lie in the cone of differences from v.
    b = M*v
    if b.is_zero_matrix:
        return 0
    directions = V-v*sp.ones(1, V.cols)
    res = linprog([1]*V.cols, A_eq=directions.tolist(), b_eq=list(b))
    assert res.success
    active = [j for j, x in enumerate(res.x) if x > 0]
    F = directions[:, active]
    weights = F.gauss_jordan_solve(b)[0]
    assert all(x.is_Rational and x >= 0 for x in weights)
    assert F*weights == b
    return sum(weights)


def verify():
    assert V.rank() == 6
    matrices = list(binding)
    for B, (D, O), L in product((half, 1), ((1, 1), (6, 1), (6, 3*half), (3*half, 3*half)), (0, 1)):
        for J in (0, B):
            matrices.append(base(B, D, O, J, L))
    size = max(witness(vertices[:, i], M) for M in matrices for i in range(vertices.cols))
    assert size <= 13
    print(len(matrices)*vertices.cols, "exact tangent checks, maximum weight sum", size)


if __name__ == "__main__":
    verify()
