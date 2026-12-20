"""Amplitude-dependent sign checks in 75. Run with SymPy and assertions."""
import sympy as sp
from verify_return_box import X, G, s, v, n, real, check

# X and Q in verify_return_box are cleared numerators.
x = X.subs(G,1)
p = sp.Poly(x*x.subs(s,-s),s)
xx = sum(c*(-v)**(i//2) for (i,),c in p.terms() if i%2==0)
for bound, high in [(100,16),(40,17),(20,18),(10,22),(5,30)]:
    print('Sector bound',bound)
    f = sp.expand(real.subs(G,1)*(1+n)*bound+xx)
    check(f,15,high,4)

# Uniform-in-growth example at N >= 1/2 and R/s0 <= 9/8.
g = sp.symbols("g")
margin = sp.Rational(441,512)-(g+sp.Rational(1,2))*(sp.Rational(9,8)-1/g)*(
    sp.Rational(2,3)+sp.Rational(3,2)/g-sp.Rational(7,8))
poly = sp.Poly(sp.cancel(g*g*margin),g)
assert poly.eval(1)>0 and poly.count_roots(1,sp.oo)==0
print("Uniform example verified",poly.as_expr())
