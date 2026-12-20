"""Exact sign on a two-stage return region in 73. Run with assertions."""
import sympy as sp

s, v, l, tau, n, G, r, w = sp.symbols("s v l tau n G r w")
T = 2+s
Z = (3+2*s)*T+s
det = (2*s+2)*Z-4*T
P = 1+l*s+l*tau*s**2
W = l+l*tau*s
Q = (P+W)*det
X = (1+n+s)*P*det*G+(1+n)*(s*P*Z-2*T)
prod = sp.Poly(X*Q.subs(s,-s),s)
real = sum(c*(-v)**(i//2) for (i,),c in prod.terms() if i%2==0)
d = sp.symbols("d")
adjusted = sp.cancel(G*real.subs(n,n+(G-1)/(2*G))).subs(G,1+d)
assert sp.Poly(adjusted,d).degree()==2


def check(f, low, high, power):
    # l=(high+low*r)/(1+r), tau=l/(4*(1+w)).
    terms = []
    for (i,j),c in sp.Poly(f,l,tau).terms():
        assert i+j <= power and j <= 2
        terms.append(c*(high+low*r)**(i+j)*(1+r)**(power-i-j)
                     *4**(2-j)*(1+w)**(power-2-j))
    coefficients = sp.Poly(sum(terms),r,w,n).terms()
    sturm = 0
    for _,c in coefficients:
        p = sp.Poly(c,v)
        p = p.exquo(sp.Poly(v**min(i for (i,),a in p.terms()),v))
        assert p.eval(0) > 0
        if min(p.all_coeffs()) < 0:
            assert p.count_roots(0,sp.oo)==0
            sturm += 1
    print(low,high,len(coefficients),"positive polynomials,",sturm,"root counts")


for k in range(3):
    f = adjusted.expand().coeff(d,k)
    check(f,0,4,5)
    check(f,4,15,4)

# Just beyond the interval the static sign can reverse.
point = {G:1,n:sp.Rational(1,1000),l:16,tau:sp.Rational(399,100),v:sp.Rational(1,5)}
assert real.subs(point) == -sp.Rational(52209697397,244140625)
print("Static sign reversal at l=16 verified")
