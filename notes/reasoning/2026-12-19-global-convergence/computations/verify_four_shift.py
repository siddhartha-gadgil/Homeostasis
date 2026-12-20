"""Shifted quartic in note 68. Requires python-flint and enabled assertions."""
from flint import fmpz_mpoly_ctx


def coefficients(f):
    data = f.to_dict()
    return [ctx.from_dict({(0,) + k[1:]: v for k, v in data.items() if k[0] == i})
            for i in range(int(f.degrees()[0]) + 1)]


def check(u, z):
    b = gap + c
    ell = z + u + w + b + c
    T = (1+b*s)*(1+c*s)
    Z = (1+u*s)*T
    B = z*Z + (u+w)*T + b+c+b*c*s
    M = a*Z+B+r*s*B
    N = (ell*M-(a+ell)*B)/s
    assert s*N == ell*M-(a+ell)*B
    R = 2*(ell+r)+e

    def shift(f, degree):
        co = coefficients(f)
        assert len(co) == degree+1
        return sum(v*(R*s-1)**i * R**(degree-i) for i, v in enumerate(co))

    m0, m1, m2, m3, m4 = coefficients(shift(M, 4))
    n0, n1, n2, n3 = coefficients(shift(N, 3))
    tests = (n3*m3-n2*m4, n0*m4+n2*m2-n3*m1-n1*m3,
             n1*m1-n0*m2-n2*m0, n0*m0)
    for P in tests:
        terms = P.to_dict()
        assert min(terms.values()) > 0
        # Both differences and the extra shift denominator may vanish.
        assert any(k[2] == k[6] == k[8] == 0 for k in terms)
    print([len(P) for P in tests])


ctx = fmpz_mpoly_ctx.get(('s','a','delta','w','base','r','gap','c','e'))
s, a, delta, w, base, r, gap, c, e = ctx.gens()
check(base+delta, base)
check(base, base+delta)
