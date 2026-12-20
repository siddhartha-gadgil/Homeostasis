"""Exact coefficient certificates for 127. Run with assertions enabled."""
import sympy as t
A,B,C,D,F,N,O,m,u,v,s,w,x=t.symbols('A B C D F N O m u v s w x')
W=u+v+s*u*v
P=1+s*W
L=(s+B+C)*(s+D+F)-C*D
Z=L*P-C*F
T=Z+A*(s+D+F+C)*P+A*C*F*W
Q=(s+O)*T+A*C*F
def poly(z):
 return t.Poly(z,A,B,C,D,F,N,O,m,u,v,x,w)
def make():
 a=poly(((s+N+O)*Z*s).subs(s,m+w))
 b=poly((-w)*Q.subs(s,m-w))
 return t.Poly.from_dict({p[:-2]+(p[-1]//2-1,):v*(-1)**(p[-1]//2) for p,v in (a*b).terms() if not p[-1]%2},*a.gens[:-1])
pp=make()
def test(rules,p=pp):
 for sym,rule in rules:
  i=p.gens.index(sym)
  powers=[t.Poly(rule**r,*p.gens).terms() for r in range(p.degree(sym)+1)]
  dic={}
  for z,c in p.terms():
   for q,h in powers[z[i]]:
    a=tuple(j+k if index!=i else k for index,(j,k) in enumerate(zip(z,q)))
    dic[a]=dic.get(a,0)+h*c
  p=t.Poly.from_dict(dic,*p.gens)
 assert all(c>0 for c in p.coeffs()),rules
 smaller = F if (C,C+F) in rules else C
 factor = smaller if (O,O+F) in rules else O
 assert p.coeff_monomial(B**2*smaller**3*factor)>0,rules
 print(rules,len(p.terms()),flush=True)

assert pp.degree(A)==1 and pp.degree(x)==5
ordered=[(u,u+v)]
low=[(F,F+C)]
high=[(C,C+F)]
release=[(D,D+F/2)]
for endpoint in (0,F,O):
 for region in (low,(release if endpoint==O else [])+high):
  test(ordered+[(A,endpoint),(O,O+F)]+region)
rest=pp-t.Poly(x*A*B*C*O*((1-F*u)**2+(1-F*v)**2)/2,*pp.gens)
for region in (low,release+high,[(A,0)]+high,[(A,6*F)]+high):
 test(ordered+[(N,N+F+O)]+region,rest)
