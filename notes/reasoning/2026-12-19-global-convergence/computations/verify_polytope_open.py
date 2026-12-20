"""Exact relative-interior checks for continuing the norm. SciPy and SymPy."""
import sympy as sp
from scipy.optimize import linprog
from verify_polytope import V, vertices, binding, base, R

Id = sp.eye(6)
P, Q, H = [Id+M for M in binding[:3]]
mass = sp.Matrix([[R(3, 2), 1, R(1, 2), 2, 1, 1]])


def interior(X, target):
    # Give every column of X strictly positive weight. First subtract
    # a fixed positive combination and solve for the residual in its cone.
    residual = target-X*sp.ones(X.cols, 1)/10**7
    res = linprog([1]*X.cols, A_eq=X.tolist(), b_eq=list(residual))
    assert res.success
    basis = X[:, [j for j, x in enumerate(res.x) if x > 0]]
    coeff = basis.gauss_jordan_solve(residual)[0]
    assert all(x.is_Rational and x >= 0 for x in coeff)
    assert basis*coeff == residual


def check():
    A0, B0, C0, D0, F0, I0, J0, N0, O0, L0 = sp.symbols("A B C D F I J N O L")
    a0, z0, t0, h0, c0, r0 = map(sp.Matrix, sp.eye(6).tolist())
    generic = sp.Matrix.hstack(B0*z0-(A0+L0)*a0+(N0+O0)*h0,
        A0*a0+D0*t0+J0*c0-(B0+C0)*z0, C0*z0-(D0+F0)*t0,
        L0*a0-(N0+O0)*h0, -(I0+J0)*c0, O0*h0+I0*c0).T
    assert P*Q == P and Q*P == Q and P*P == P and Q*Q == Q
    assert P*H == H*P and Q*H == H*Q and H*H == H
    face = [i for i in range(32) if (mass*vertices[:, i])[0] == -60]
    assert len(face) == 16
    for i in range(32):
        pair = [vertices[:, i-i%2], vertices[:, i-i%2+1]]
        assert all(B*vertices[:, i] in pair for B in (P, Q))
        assert (i in face) == ((i ^ 1) in face)
    print("face", face)
    F = vertices[:, face]
    augmented = V.col_join(sp.ones(1, V.cols))
    for i in range(32):
        image = (H*vertices[:, i]).col_join(sp.Matrix([1]))
        res = linprog([1]*V.cols, A_eq=augmented.tolist(), b_eq=list(image))
        assert res.success
        basis = augmented[:, [k for k, x in enumerate(res.x) if x > 0]]
        coeff = basis.gauss_jordan_solve(image)[0]
        assert basis*coeff == image and all(x.is_Rational and x >= 0 for x in coeff)
    strict = tangent = 0
    for L in (0, 1):
        M = base(R(3, 4), 2, R(5, 4), R(1, 2), L) + binding[3]
        for i in range(32):
            v = vertices[:, i]
            for a in (v, H*v):
                y = (Id+M/100)*a
                if a == v and i in face and (L == 1 or not v[0]):
                    coords = [j for j in range(6) if y[j] != 0]
                    assert all((generic*v)[j] == v[j] == 0 for j in range(6) if j not in coords)
                    Y = F[:, [k for k in range(F.cols)
                              if all(F[j, k] == 0 for j in range(6) if j not in coords)]]
                    assert Y.rank() == len(coords)
                    assert mass*y == sp.Matrix([-60])
                    interior(Y, y)
                    tangent += 1
                else:
                    interior(augmented, y.col_join(sp.Matrix([1])))
                    strict += 1
    print(strict, "interior and", tangent, "mass face tests")


if __name__ == "__main__":
    check()
