"""Shifted quartic in note 115. Requires python-flint and enabled assertions."""
from flint import fmpz_mpoly_ctx


def coefficients(f):
    data = f.to_dict()
    return [ctx.from_dict({(0,) + k[1:]: v for k, v in data.items() if k[0] == i})
            for i in range(int(f.degrees()[0]) + 1)]


def check(u, z):
    b = gap + c
    ell = z + u + w + b + c
    a = alpha*ell
    T = (1+b*s)*(1+c*s)
    Z = (1+u*s)*T
    B = z*Z + (u+w)*T + b+c+b*c*s
    M = a*Z+B+r*s*B
    N = (ell*M-(a+ell)*B)/s
    assert s*N == ell*M-(a+ell)*B
    R = (2*ell+e)*(1+alpha)+r

    def shift(f, degree):
        co = coefficients(f)
        assert len(co) == degree+1
        return sum(v*(R*s-1-alpha)**i * R**(degree-i) for i, v in enumerate(co))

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


ctx = fmpz_mpoly_ctx.get(('s','alpha','delta','w','base','r','gap','c','e'))
s, alpha, delta, w, base, r, gap, c, e = ctx.gens()
check(base+delta, base)
check(base, base+delta)

from fractions import Fraction as F


def exp_lower(x):
    # Taylor through odd degree with positive remainder for any real argument.
    p = F(1)
    for n in range(35, 0, -1):
        p = 1 + p*x/n
    return p


q = F(2, 11)
a = F(5, 2)
for lo, hi in [(0, 2), (2, F(5, 2)), (F(5, 2), 3), (3, 3)]:
    survival = exp_lower(-q*(1+hi))
    correction = hi*q/a
    assert survival > correction
    lower = F(0)
    if lo:
        dens = 1 - 4/exp_lower(F(2*lo-1))
        upper = 1 + 4/exp_lower(F(lo-1))
        occupation = 2*upper*(1+F(hi)/2)/dens
        lower = dens*exp_lower(-q*occupation)
    margin = 2*survival-1-correction+a*lower
    print(lo, hi, int(1000*lower), int(1000*margin))
    assert margin > 0
assert lower > (1-survival)/a

eta = F(25, 2)*a
for k in [a, F(11, 2)]:
    # Worst derivative-test endpoint at a=5/2, eta=25a/2.
    assert 4*a*eta*k**2 > (1+F(3, 8)*k+eta*(k-a))**2
    gamma = 1-(1+a*k/(2*(a+1))+(a+1)/4)/eta
    margin = k*(gamma-F(27, 32))-F(11, 10)*(F(3, 4)-2*gamma/3)-1/(27*eta)
    print(k, margin)
    assert margin > 0
