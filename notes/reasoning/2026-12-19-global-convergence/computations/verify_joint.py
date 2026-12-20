"""Exact two-input frequency calculation of 66. Requires python-flint."""
from collections import defaultdict
from flint import fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(('s','q','c','h','l','n','u','d'))
s,q,c,h,l,n,u,d = ctx.gens()
a,z,t = q*l,q*n,u*(1+d)
M,G,Z,L = 1+c*s,1+h*s,1+u*s,q+a*s
B = (1+z*s)*Z+d*u*s
K = B*L+q*a*s*Z
E = a+z+t+c+h
C = [K*G, 0*s]
Y = C[::-1]
H = [K, -K*s]
T = [L*G-q*s*h, h*q*s**2]
A = [q*Z*G-s*h*(B+q*Z), s**2*h*(B+q*Z)]
P = [(i-M*j)/s for i,j in zip(T,C)]
R = [-c*i-j-h*k for i,j,k in zip(C,Y,H)]
for j in range(2):
    assert s*(a*A[j]+h*H[j]) == q*(Z*T[j]-A[j])
    assert z*s*Z*T[j] == q*(A[j]-Z*T[j])+C[j]-Z*T[j]+d*(T[j]-Z*T[j])
    assert s*P[j] == T[j]-M*C[j]
    assert P[j] == -a*A[j]-z*Z*T[j]-t*T[j]-c*C[j]-h*H[j]
    assert s*R[j] == H[j]-M*C[j]
    assert s*Y[j] == C[j]-G*H[j]

def bar(f):
    return ctx.from_dict({k: (-1)**k[0]*v for k,v in f.to_dict().items()})

def cell(i,j):
    def prod(X,V):
        return bar(X[i])*V[j]+bar(V[i])*X[j]
    W = q*(E*prod(A,[s*j for j in Y])-prod(P,[s*j for j in R]))
    return (W-(q+h)*s**2*prod(P,R))/(-s*s)

x,b,y = cell(0,0),cell(0,1),cell(1,1)
assert bar(b) == cell(1,0) and bar(x) == x and bar(y) == y
det = (x*y-b*bar(b))/(K*G*bar(K*G))
assert det*K*G*bar(K*G) == x*y-b*bar(b)
assert x(0,1,1,1,1,1,1,0) > 0
assert det(0,1,1,1,1,1,1,0) > 0

def multiply(poly, a, b):
    return [a*u+b*v for u,v in zip(poly+[0],[0]+poly)]

# Apply positive linear-fractional substitutions to the four boxes,
# then put u=1/(1+d) and clear with (1+d)^4.
bounds = [(0,1,1,1),(1,2,1,1),(2,3,3,2),(2,3,3,2)]
degree = tuple(map(int,det.degrees()))
out = defaultdict(int)
for (i,j,k,m,l0,n0,u0,d0),v in det.to_dict().items():
    assert i%2 == 0 and 0 <= d0 <= u0 <= 4
    terms = {(i//2,j): int(v)*(-1)**(i//2)}
    for (aa,bb,cc,dd),power,deg in zip(bounds,[k,m,l0,n0],degree[2:6]):
        coeff = [1]
        for _ in range(power):
            coeff = multiply(coeff,aa,bb)
        for _ in range(deg-power):
            coeff = multiply(coeff,cc,dd)
        terms = {p+(r,): w*g for p,w in terms.items()
                 for r,g in enumerate(coeff) if g}
    factor = [1]
    for _ in range(4-u0):
        factor = multiply(factor,1,1)
    for p,w in terms.items():
        for r,g in enumerate(factor):
            out[p+(r+d0,)] += w*g

assert min(out.values()) > 0
# All endpoint choices of the four boxes retain a term independent of frequency.
from itertools import product
for face in product(*[(0,k) for k in degree[2:6]]):
    assert any(p[0] == 0 and p[2:6] == face and w > 0 for p,w in out.items())
print(len(out), 'positive coefficients, minimum',min(out.values()),'and all faces verified')
