"""Exact convex witnesses for the rapid transfer area norm (note 108)."""
from itertools import combinations

import sympy as sp
from scipy.optimize import linprog

pairs = list(combinations(range(4), 2))


def wedge(A):
    return sp.Matrix([[A[i, k]*A[j, l] - A[i, l]*A[j, k]
                       for k, l in pairs] for i, j in pairs])


# Start with the coordinate vectors. Generate additional vertices
# by two Euler steps and by resetting the h coordinate.
Id = sp.eye(6)
steps, resets = [], []
for r in (0, 1):
    A = sp.Matrix([[0, 0, 1, -1], [-1-2*r, -3, 0, 0],
                   [r, 1, -2, 0], [0, 0, 0, -1]])
    compound = wedge(sp.eye(4)+A) - wedge(A) - Id
    steps.append(Id + (compound + Id/10)/5)
    for row in ([-1, -1, -1, 0], [r, 0, 0, 0], [0]*4):
        M = sp.eye(4)
        M[3, :] = sp.Matrix([row])
        resets.append(wedge(M))

# One representative from each opposite pair, scaled by 2500.
V = sp.Matrix([
    [-2500,0,0,0,0,0], [-2500,0,0,0,2500,0], [-2500,0,2500,0,-2500,0],
    [-600,-1381,0,1260,0,0], [-600,-1381,0,1260,600,1381],
    [-600,-1381,1161,1260,-1260,-221], [-600,-1381,1571,1260,-1560,-121],
    [-600,-1381,1981,1260,-1860,-121], [0,-2500,0,0,0,0],
    [0,-2500,0,0,0,2500], [0,-2500,2500,0,0,-2500],
    [0,-2050,0,1500,0,0], [0,-2050,0,1500,0,2050],
    [0,-2050,1550,1500,-1500,-550], [0,-2050,2050,1500,-1500,-550],
    [0,-1050,500,1500,0,1050], [0,0,-2500,0,0,0],
    [0,0,-2050,0,1500,-500], [0,0,0,-2500,0,0],
    [0,0,0,-2500,2500,-2500], [0,0,0,0,-2500,0], [0,0,0,0,0,-2500]
]).T
assert V.rank() == 6
W = V.row_join(-V)
for M in steps + resets:
    for i in range(V.cols):
        y = M*V[:, i]
        if y.is_zero_matrix:
            continue
        # Only the support is guessed numerically.
        sol = linprog([1]*W.cols, A_eq=W.tolist(), b_eq=list(y))
        cols = [j for j, x in enumerate(sol.x) if x > 1e-9]
        U = W[:, cols]
        weights = U.gauss_jordan_solve(y)[0]
        assert U*weights == y and min(weights) >= 0 and sum(weights) <= 1
print("Verified 44 signed vertices for both steps and all resets.")
