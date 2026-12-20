"""Exact checks for the long and short transfer estimates in 104."""
import sympy as sp

assert __debug__
x, u, v, w, s = sp.symbols("x u v w s", real=True)
T = 2+s
Z = 2*(1+s)*(3+s)
det = 4*(s**3+5*s**2+6*s+1)
D = Z/det
L0 = 2*T/det
assert D.subs(s, 0) == sp.Rational(3, 2)
assert L0.diff(s).subs(s, 0) == -sp.Rational(11, 2)
for j, sign in [(0, 1), (200, -1), (1000, -1), (2000, 1), (3000, 1), (4000, -1)]:
    assert sign * det.subs(s, -sp.Rational(j, 1000)) > 0
d = D.subs(s, -x)
for mu, low, p in [(1, 149, 4), (sp.Rational(1, 2), 160, 5)]:
    lo = sp.Rational(low, 1000)
    assert (1-x-mu*x*d).subs(x, lo) > 0
    num, den = sp.cancel(1+x*(1-x)*d.diff(x)/d-p*(1-x)).as_numer_denom()
    assert (num*den).subs(x, lo)>0
    assert sp.Poly(num, x).count_roots(lo, sp.Rational(1, 5)) == 0
for lo, hi, p in [(0, sp.Rational(1, 2), sp.Rational(1, 5)),
                  (sp.Rational(1, 2), 1, sp.Rational(1, 4))]:
    gap = sp.cancel((1-2*p-(1-x)/13)*(26-8*x)-(13-6*x))
    assert gap.subs(x, lo)>0 and sp.Poly(gap, x).count_roots(lo, hi)==0

# Rectangles for the short return. Polynomial after clearing all denominators.
def check(a, b, c, d, mu, beta):
    l = (a+b*u)/(1+u)
    tau = (c+d*w)/(1+w)
    P = 1+l*s+l*tau*s**2
    W = l*(1+tau*s)
    H = ((1+beta*s)*det+mu*(s*Z))*P-mu*2*T
    Q = (P+W)*det
    poly = sp.Poly(sp.cancel(H*Q.subs(s,-s)*(1+u)**2*(1+w)**2),s,u,w)
    for j in range(3):
        for k in range(3):
            coeff = sum((-v)**(i//2)*t for (i,r,h), t in poly.terms()
                        if i%2==0 and j==r and k==h)
            if not coeff:
                continue
            p = sp.Poly(coeff,v)
            if p.eval(0)==0:
                p = p.exquo(sp.Poly(v,v))
            if not (p.eval(0)>0 and p.count_roots(0, sp.oo)==0):
                print("fail",a,b,c,d,mu,beta,j,k,p)
                return False
    return True

for mu, beta in [(0, sp.Rational(2,3)),(1,1)]:
    for a,b in [(15,20),(20,24),(24,26)]:
        assert check(a,b,0,2,mu,beta)
print("Return motion estimates verified.")
