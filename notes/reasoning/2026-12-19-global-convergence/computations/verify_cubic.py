"""Exact kernel and frequency checks for 76 and 77. Use python-flint and SymPy."""
import sympy as sp
from flint import fmpq_mpoly_ctx, fmpq as Q

assert __debug__
ctx = fmpq_mpoly_ctx.get(('s', 'a', 'b'))
s, a, b = ctx.gens()
T = 2+s
Z = (3+2*s)*T+s
det = (2*s+2)*Z-4*T
B = (s+1)*(s+b)+a*b
D = det*B*Q(1, 4)
num = (2*a*b*T-s*(B-s-b)*Z)*Q(1, 4)
K = D-s*(num+D*Q(1, 2))
assert D.degrees()[0] == 5 and K.degrees()[0] == 4
assert [det(-Q(x, 1000), 0, 0)*sign > 0 for x, sign in
        [(0, 1), (199, -1), (1556, 1), (3250, -1)]] == [True]*4


def box(L, H, scale, upper=500, slow=610, steps=32):
    lo, hi = Q(1, H), Q(1, L)
    bl, bh = Q(4, H), Q(upper, 1000)
    if upper == 500:
        c, d, factor = Q(scale, 10000), Q(3, 10), 1
    else:
        c, d, factor = Q(scale, 20000), Q(1, 4), 3
    rates = sorted([199, int(1000*d), slow, 1000, 1556, 3250])
    assert B(-Q(slow, 1000), hi, bh) < 0
    assert Q(slow, 1000) < 1
    u = (1+a)*(1+b)

    def sub(f):
        # Clear one copy of the two parameter denominators.
        assert max(f.degrees()[1:]) <= 1
        return sum(r*s**i*(lo+hi*a)**j*(bl+bh*b)**k*(1+a)**(1-j)*(1+b)**(1-k)
                   for (i, j, k), r in f.terms())

    den = sub(D)
    r = sub(K)*(s+d)+factor*c*den
    freq = (s*sub(num)*(d*d-s*s)*d+c*s*s*den)*den.compose(-s, a, b)
    assert freq.degrees()[1:] == (2, 2)
    x = sp.Symbol("x")
    for m in range(3):
        for h in range(3):
            # Real part at s=i sqrt(x), divided by x.
            p = sp.Poly(sum(sp.Rational(str(t))*(-1)**(i//2)*x**(i//2-1)
                            for (i, j, k), t in freq.terms()
                            if i % 2 == 0 and j == m and k == h), x)
            assert p.eval(0) > 0 and p.count_roots(0, sp.oo) == 0

    den *= s+d
    for _ in range(steps):
        assert r.degrees()[0] == 5
        z = sum(t*a**j*b**k for (m, j, k), t in r.terms() if m == 5)
        assert min(z.coeffs()) >= 0
        r = (s+4)*r*u-z*den
    for pole in rates:
        r, z = divmod(r, s+Q(pole, 1000))
        assert min(z.coeffs()) >= 0
    assert not r
    print(L, H, "passed")


for row in [(12, 15, 115), (15, 20, 90), (20, 24, 85), (24, 26, 80),
            (26, 28, 76), (28, 30, 73), (30, 32, 71)]:
    box(*row)

# Fractional powers, 77
box(30, 40, 36, 140, 150, 30)
box(40, 50, 34, 100, 112, 52)
box(50, 60, 36, 80, 84, 64)
