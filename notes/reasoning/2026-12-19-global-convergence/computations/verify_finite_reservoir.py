"""Symbolic identities and rational inequalities of note 114."""
import sympy as sp
from fractions import Fraction as F
from math import factorial

assert __debug__
z, u, w, b, c, k, om = sp.symbols('z u w b c k om', real=True)
s = sp.I*om
v = om**2
l = z+u+w+b+c
T = (1+b*s)*(1+c*s)
Z = (1+u*s)*T
B = z*Z+(u+w)*T+b+c+b*c*s
D = s*B
P = D+1
A = Z+k*D
e2 = -sp.expand(P).coeff(om, 2)
e3 = sp.I*sp.expand(P).coeff(om, 3)


def pair(x, y=1):
    return sp.expand(sp.re(sp.expand(x*sp.conjugate(y))))


assert sp.expand(P-Z-z*s*Z-w*s*T) == 0
assert sp.expand(pair(A)-1+(u*(b+c)+b*c+k*e2)*v-k*z*u*b*c*v**2) == 0
assert sp.expand(pair(Z, D)-pair(Z, Z)+pair(Z)-w*u*v*pair(T, T)) == 0
assert sp.expand(pair(A, B)-l-z*(pair(Z, Z)-1)-w*(pair(T, T)-1)+u*b*c*v) == 0
assert sp.expand(pair(s*A, P)-v*(z*pair(Z, Z)+w*pair(T, T))-k*(-l*v+e3*v**2)) == 0
assert sp.expand(pair(D, D).coeff(om, 2)-l**2) == 0
residual = sp.expand(pair(D, D)+2*z*u*b*c*v**2)
assert all(x >= 0 for x in sp.Poly(residual, om, z, u, w, b, c).coeffs())
assert sp.expand(residual.coeff(om, 4)).coeff(b, 2).coeff(c, 2) == 1
assert sp.expand(residual.coeff(om, 4)).coeff(z, 2).coeff(u, 2) == 1
# z^2 u^2 + b^2 c^2 covers 2 z u b c.


def exp_bounds(x):
    low = sum(x**i/factorial(i) for i in range(12))
    return low, low + x**12/factorial(12)/(1-x/13)


assert exp_bounds(F(4))[0] > 40
assert exp_bounds(F(3, 2))[0] > 4
assert F(9, 10)/exp_bounds(F(10, 6))[1] > F(1, 8)
assert 1/exp_bounds(F(7, 12))[1] > F(11, 20)
assert F(11,20)-F(5,72) > F(9,20)
g = 1-F(7, 72)
assert 6*(g-F(27, 32)) > F(11, 10)*(F(3, 4)-2*g/3)+F(1, 27*18)
print('Verified the fourth-order transfer expansions, mixing and frequency constants.')
