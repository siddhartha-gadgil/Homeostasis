"""Comparison identities for 106, with nonnegative Aa dropped."""
import sympy as sp

m, E, n, h, Y, j, y = sp.symbols('m E n h Y j y')
e = m*E/(2*(3+m))
Q = h+n/2+e+m*Y
g = j-Q
dn = j-(1+m)*n+m*E
dx = j-h-m*(y+h)-dn


def check(u, v):
    assert sp.cancel(u-v) == 0


check(dx, -(1+m)*(y+h-Y-n)+y-(1+m)*Y-m*E)
slack = m*(E-n-h)/2
check(dn/2+j-(1+m)*h-m*Y, 3*j/2-Q+e-m*h/2+slack)
check(dn/2+n/2+e-m*h, g/2+n/4+(1-m)*h/2+m*Y/2+3*e/2+slack)
gap = Q+8*e-4*m*h
lower = gap.subs(Y, h-n+m*E/(1+m))
bound = E*(3-2*m+2*m**2)/((1+m)*(3+m))
check(lower.subs(n, m*E/(1+m)).subs(h, E/(1+m)), bound)
check(lower.subs(n, E-h).subs(h, E/(1+m)), bound)
check(sp.Rational(4,3)*sp.Rational(9,8), sp.Rational(3,2))
print("Sensor binding comparison identities passed.")
