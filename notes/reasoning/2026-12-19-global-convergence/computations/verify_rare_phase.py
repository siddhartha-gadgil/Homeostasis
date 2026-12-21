"""Exact coefficient checks for 180_rare_phase.md."""
import sympy as sp
C,D,F,g,v,I,J,s = sp.symbols('C D F g v I J s')
L=C+D+F
P=s*(s+L)+C*F
ell=(s+g+v+I+J)*P+g*J*(s+L)
den=s*ell+J*v*P
for num, n in [(den+J*g*C*F,1),(ell,0),(s*ell,2)]:
    pair = (num*den.subs(s,-s)+num.subs(s,-s)*den)/2
    poly = sp.Poly(sp.expand(pair),s)
    for (i,),coeff in poly.terms():
        assert i%2==0
        q=(-1)**(i//2)*coeff
        if i==4:
            q-=sp.Rational(n,2)*(C*F-J*g)**2
        assert min(sp.Poly(q,C,D,F,g,v,I,J).coeffs())>=0
    if n==1:
        assert poly.nth(8)==1
        assert sp.expand(poly.nth(0)-J**2*v*(v+g)*C**2*F**2)==0
    print(n, 'passed')
