"""Exact endpoint and root checks for 136. Run with SymPy and assertions."""
from sympy import Matrix, Poly, Rational as R, eye, oo, symbols

g, x = symbols("g x")
J, I, L = R(1, 2), R(1, 1000), R(1, 15)
M = Matrix([
    [-2-L, 10, 0, 2, 0],
    [2, -11, 5, 0, J],
    [0, 1, -6, 0, 0],
    [L, 0, 0, -2, 0],
    [-g, -g, -g, -g, -I-J-g],
])
D = x*eye(5)-M
assert (D.cofactor(4, 0)-5*(x+2)*(x+6)).expand() == 0
p = D.det().expand()
assert Poly(p, g).degree() == 1
assert Poly(p, x).nth(4) == g+R(64703, 3000)
for v in [R(1, 3), R(7, 10)]:
    f = Poly(p.subs(g, v), x)
    for t, sign in zip([-135, -134, -56, -55, -21, -20], [-1, 1, 1, -1, -1, 1]):
        assert sign*f.eval(R(t, 10)) > 0
    assert f.count_roots(-2, oo) == 0
    a, b, c, d, e, h = Poly(f.as_expr().subs(x, -2-x), x).all_coeffs()
    assert a < 0 < b and d < 0 and e < 0 < h
print("Capture gap endpoint checks passed.")
