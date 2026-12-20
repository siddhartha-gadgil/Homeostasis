"""Polynomial identities for the reduced model and its scaled deviations."""
from sympy import symbols, cancel, diff

X, U, C, P, L, t = symbols('X U C P L t')
Z0, u0, c0, p0, r0, s, m, k, b, I, J, scale = symbols(
    'Z0 u0 c0 p0 r0 s m k b I J scale', positive=True
)
Z = Z0 + scale * X
G = X - U
a = m + k * Z0
d = m + s - k * u0
dx = J * C - (s + m) * X
du = J * C - (m + k * Z) * U - k * u0 * X
dc = b * ((p0 + scale * P) * L + r0 * P) - (I + J + m) * C
D = I + m + b * r0
gamma = 1 + (s + m) / J
assert cancel((a+d+k*scale*G)*X*U-G*(dx-du)-a*U**2-d*X**2) == 0
assert cancel(J*((X+C)*(U+C)-C**2-X*U) - X*dx - U*du
              - (s+m)*X**2 - (m+k*Z)*U**2 - k*u0*X*U) == 0
assert cancel(dx.subs(C, -X-P) + J*(P+gamma*X)) == 0
assert cancel((-dx-dc).subs(C, -X-P) - ((s-I)*X-D*P-b*(p0+scale*P)*L)) == 0
frac = ((s-I)*X-D*t)*t/(p0+scale*t)
assert cancel(diff(frac,t,2) + 2*p0*(D*p0+scale*(s-I)*X)/(p0+scale*t)**3) == 0
assert cancel(frac.subs(t,-gamma*X) + gamma*(s-I+D*gamma)*X**2/(p0-scale*gamma*X)) == 0
print('Verified scaled product, transfer, tangent and correlation identities.')
