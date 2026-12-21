"""Exact coefficient certificates for 173. Run with assertions enabled."""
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
def expand(rules,p=pp):
    for sym,rule in rules:
        i=p.gens.index(sym)
        powers=[t.Poly(rule**r,*p.gens).terms() for r in range(p.degree(sym)+1)]
        dic={}
        for z,c in p.terms():
            for q,h in powers[z[i]]:
                a=tuple(j+k if index!=i else k for index,(j,k) in enumerate(zip(z,q)))
                dic[a]=dic.get(a,0)+h*c
        p=t.Poly.from_dict(dic,*p.gens)
    return p

def check(p,base=None):
    assert all(c>0 for c in p.coeffs())
    if base is not None:
        assert p.coeff_monomial(B**4*base**2)>0
    print(len(p.terms()),flush=True)

assert pp.degree(A)==pp.degree(O)-1==1 and pp.degree(N)==1
assert pp.degree(O)==2
# At fixed K=N+O the expression is affine in O.
assert expand([(N,N-O)]).degree(O)==1
order=[(u,u+v)]
top=[(O,O+B+C)]
rest=pp-t.Poly(x*A*B*C*O*((1-F*u)**2+(1-F*v)**2)/2,*pp.gens)
for split,square,base in [
    ([(F,F+C)],C**2*x*((A*(C+F)*(u+2*v)/2-(C+2*F)/3)**2+(A-F/3)**2),C),
    ([(D,D+F/2)],C**2*F**2*x*(A*(u+2*v)/2-t.Rational(1,2))**2,F)]:
    check(expand(order+[(O,0),(N,N+B+C)]+split))
    for end in [0,O]:
        check(expand(order+[(A,end)]+top+split),base)
    check(expand(order+[(N,N+A/3),(A,A+O)]+top+split,rest)-t.Poly(square,*pp.gens),base)

high=[(C,C+F)]
a=expand(order+[(N,A/3)]+top+high)
assert a.degree(A)==2
for end in [0,6]:
    check(expand(order+[(O,0),(N,N+B+C),(A,end*F)]+high))
    # Homogenize the A polynomial between 3F and end*F.
    for power in range(3):
        out={}
        for q,c in a.terms():
            k=q[0]
            b=list(q)
            b[4]+=k
            b[0]=0
            val=t.expand((1+w)**(2-k)*(3+end*w)**k).coeff(w,power)
            out[tuple(b)]=out.get(tuple(b),0)+c*val
        check(t.Poly.from_dict(out,*a.gens),F)
