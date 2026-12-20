"""Algebraic checks for the positivity cone and frequency test in 113."""
import sympy as sp

a, z, u, j, h, d, q, s = sp.symbols('a z u j h d q s', positive=True)
t, r = u*(1+d), q/a
c, e = 1/u, 1/j
alpha = (1+d+q)/z+r
delta = z/(a+z)
sigma = delta/(r*j)
G = sp.Matrix([[-alpha, d/z, 1/z], [c-r, -c, 0], [-r, e, -e]])
row = sp.Matrix([[-delta, sigma, 1]])
Z = (1+u*s)*(1+j*s)
X = z*Z+t*(1+j*s)+j
start = sp.Matrix([1/z+1/a, 1/a, 1/a])
assert sp.cancel(q*((s*sp.eye(3)-G).inv()*start)[0] -
                 (q*Z+r*X)/(s*X+q*Z+r*X)) == 0
assert sp.cancel((row*G*sp.Matrix([1, 0, delta]))[0] -
                 sigma*(c-2*r)-delta*(1+d-delta)/z) == 0
assert sp.cancel((row*G*sp.Matrix([1, r*j, 0]))[0] -
                 sigma*(c*(1-r*j)-r)-delta*(alpha-r*j*d/z)) == 0

b, w = sp.symbols('b w', nonnegative=True)
T = sp.Rational(9, 2)+3*b/10-32*b**2/5
assert sp.discriminant(T-(4+2*b-8*b**2), b) < 0
P = 2250000*(sp.Rational(12, 5)*(T+4*b/5)-(b-sp.Rational(2, 3)+41*T/50)**2)
C = sp.cancel(16*(1+w)**4*P.subs(b, 3*w/(4*(1+w))))
assert sp.Poly(C, w).all_coeffs()[::-1] == [
    59740400, 106819640, 262129431, 641383910, 112618775]
print('Impulse transfer, cone rays and final quartic verified.')
