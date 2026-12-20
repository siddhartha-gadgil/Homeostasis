"""Check the positive-dilution extension of 79. Requires SymPy."""
import sympy as sp
assert __debug__
s, v, z, t, u, m, O, eta, q, a, b = sp.symbols("s v z t u m O eta q a b")
l = z+t
X = l+z*u*s
U = sp.cancel((b*(1+u*s)+(s+m)*X)/q)
L = a*U+X
R = 1+(s+m+O)*L
r0, r1, r2 = [U.expand().coeff(s, i) for i in range(3)]


def real(f):
    f = sp.cancel(f).expand()
    return sum(f.coeff(s, 2*i)*(-v)**i for i in range(5))


def check(f):
    assert sp.cancel(f) == 0


B1 = real(U*(s*X).subs(s,-s))
B2 = real(U*U.subs(s,-s))
B3 = real(U*X.subs(s,-s))
check(B1-v*(b*u*t+l**2+z**2*u**2*v)/q)
check(B2-r0**2-v*((b*u+m*z*u)**2+2*b*u*t+l**2)/q**2-v**2*r2**2)
check(B3-r0*l-v*z*u**2*(b+m*z)/q)
Q = real((1+eta*s)*(1+m/s)*U*R.subs(s,-s))
pred = ((1+eta*m)*(r0-r2*v)-eta*r1*v+m*r1
        +(O+eta*m*(m+O)+eta*v)*(a*B2+B3)
        +(1-eta*O+m*(m+O)/v)*B1)
check(Q-pred)
kept = -z*u-eta*l+eta*b*(l-u)+eta*m*(l**2-2*z*u)+(1-eta*O)*l**2
extra = (O+eta*m*(m+O))*(a*B2+B3).expand().coeff(v,1)+eta*a*r0**2
extra += ((1-eta*O)*b*u*t+m*(m+O)*z**2*u**2)/q
check(q*Q.expand().coeff(v,1)-kept-q*extra)
V, Y, H, n, d, T = sp.symbols("V Y H n d T")
check(T+n*H-(1+n-d)*V-d*Y-(T-V+n*(H-V)+d*(V-Y)))
check(((V-Y)*(1/(1+Y)-1)+U*V-U**2*(1+Y)).subs(V,U+Y+U*Y))
print("Diluted filter symbols and free output identity verified")
