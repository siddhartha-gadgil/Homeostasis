"""Exact certificate for the ADP model. Run with Python 3, SymPy and python-flint."""
from itertools import product
import sympy as sym
from flint import fmpz_mpoly_ctx

names = "A B C D F G H I J L M N O m".split()
variables = sym.symbols(names)
A,B,C,D,F,G,H,I,J,L,M,N,O,m = variables
a,z,t,p,r,c,y,h = v = sym.symbols("a z t p r c y h")
# First variation of each reaction flux, with totals allowed to vary.
bind, trap = G*p+H*r, L*a+M*y
field = sym.Matrix([
    -A*a+B*z-trap+(N+O)*h, A*a-B*z-C*z+D*t+J*c,
    C*z-(D+F)*t, F*t-bind+I*c, O*h-bind+I*c,
    bind-(I+J)*c, J*c-trap+N*h, trap-(N+O)*h
]) - m*sym.Matrix(v)
coords = sym.Matrix([a,t,p,c,y,h,a+z+t+p+c+h,r+c+y+h]).jacobian(v)
matrix = coords*field.jacobian(v)*coords.inv()
assert matrix[6:,:] == sym.zeros(2,6).row_join(-m*sym.eye(2))
coeff = matrix[:6,:6].charpoly().all_coeffs()
u = sym.symbols("u0:7")
hurwitz = sym.Matrix(5,5,lambda i,j: u[2*j-i+1] if 0<=2*j-i+1<=6 else 0)

def minors(row):
    _,a,b,c,d,e,f = row
    d2 = a*b-c
    d3 = c*d2-a*a*d+a*e
    d4 = d*d3-e*(b*d2-a*d+e)+a*d2*f
    d5 = e*d4-f*(c*d3-a*e*d2+a**3*f)
    return a,d2,d3,d4,d5

for i,formula in enumerate(minors(u),1):
    assert sym.expand(hurwitz[:i,:i].det(method="berkowitz").subs(u[0],1)-formula)==0

ring = fmpz_mpoly_ctx.get(names, ordering="lex")
A,B,C,D,F,G,H,I,J,L,M,N,O,m = ring.gens()
U,T = D+F+m,N+O+m
W = (A+m)*T+m*L
V = G*(J+m)+m*(I+J+m)
row = [ring.from_dict({k:int(v) for k,v in sym.Poly(q,variables).terms()}) for q in coeff]

def negatives(poly):
    return {poly.monomial(i):int(poly.coefficient(i)) for i in range(len(poly))
            if poly.coefficient(i)<0}

def strict(poly, label):
    assert not negatives(poly)
    # A surviving term independent of m gives strictness even at m=0.
    assert any(poly.monomial(i)[-1]==0 for i in range(len(poly)))
    print(label,len(poly),"positive terms",flush=True)

def replace(poly, bad, left, right):
    # Replace negative multiples of left by the same multiples of right >= left.
    exponent = left.monomial(0)
    quot = {}
    for t,k in bad.items():
        diff = tuple(i-j for i,j in zip(t,exponent))
        if min(diff)>=0:
            quot[diff] = k
    return poly+ring.from_dict(quot)*(right-left)

def certify():
    strict(row[6]+H*J*(B*U*L*O-C*F*W),"constant lower bound")
    *small,poly = minors(row)
    for i,q in enumerate(small,1):
        strict(q,"minor "+str(i))
    for _ in range(5):
        bad = negatives(poly)
        print("minor 5",len(poly),"terms,",len(bad),"negative",flush=True)
        if not any(t[1]*t[9]*t[12] for t in bad):
            break
        poly = replace(poly,bad,B*L*O,C*W)
    else:
        raise ArithmeticError("first reduction incomplete")
    poly = replace(poly,{t:k for t,k in bad.items() if t[9]==0},
                   A*C*F*G*J*M,B*U*L*V*(M+m))
    bad = negatives(poly)
    assert len(bad)==16
    # Double the polynomial. For each -2k X^t spend k copies each of
    # X^u and X^w where u+w=2t. Check available coefficients after all debits.
    debit = {}
    for t,k in sorted(bad.items()):
        def pairs():
            for u in product(*(range(max(0,2*i-5),min(2*i,5)+1) for i in t)):
                if sum(u)!=15 or u>=t:
                    continue
                w = tuple(2*i-j for i,j in zip(t,u))
                b,c = (2*int(poly[v])-debit.get(v,0) for v in (u,w))
                if min(b,c)>=-k:
                    yield b*c,u,w
        _,u,w = max(pairs())
        assert all(i+j==2*l for i,j,l in zip(u,w,t))
        debit[t] = 2*k
        for v in (u,w):
            debit[v] = debit.get(v,0)-k
    strict(2*poly-ring.from_dict(debit),"minor 5 remainder after 16 AM-GM pairs")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    certify()
