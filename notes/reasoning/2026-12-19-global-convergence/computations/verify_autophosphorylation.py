"""Check the slow and fast blocks and the two special area rows of note 87."""
import sympy as sp

A, B, C, D, I, J, N, O, F, g, v, w, q = sp.symbols(
    "A B C D I J N O F g v w q", positive=True
)
X, U, c, h, Z, T = variables = sp.symbols("X U c h Z T")
ell, beta = J / (I + J), O / (N + O)
pz = 1 / (1 + B / A + C / D)
pt = C / D * pz
P, u = X + ell * c, U - ell * c + beta * h
z, t = Z - pz * X, T - pt * X
p, r, y, a = P - c, -u - c, u - h, -P - h - z - t
dc = g * p + v * r - (I + J) * c
dh = q * a + w * y - (N + O) * h
dx = F * t - J * c - ell * dc
du = J * c - O * h + ell * dc - beta * dh
dz = A * a + D * t + J * c - (B + C) * z
dt = C * z - (D + F) * t
matrix = sp.Matrix([dx, du, dc, dh, dz + pz * dx, dt + pt * dx]).jacobian(variables)
base = matrix.subs(dict.fromkeys((F, g, v, w, q), 0)).applyfunc(sp.cancel)
assert base[:2, :] == sp.zeros(2, 6)
assert base[:, :2] == sp.zeros(6, 2)
assert base[2:4, 2:] == sp.diag(-I - J, -N - O).row_join(sp.zeros(2))
assert base[4:, 4:] == sp.Matrix([[-A - B - C, D - A], [C, -D]])
assert sp.cancel(matrix[:2, :2].trace() + F * pt + ell * (g + v) + beta * w) == 0
# q leaves X fixed and uses no U, so X wedged with any row
# receives only X wedged with fast coordinates from this coefficient.
assert matrix.diff(q)[0, :] == sp.zeros(1, 6)
assert matrix.diff(q)[:, 1] == sp.zeros(6, 1)
print("Slow trace, stable blocks and q dependence verified.")
