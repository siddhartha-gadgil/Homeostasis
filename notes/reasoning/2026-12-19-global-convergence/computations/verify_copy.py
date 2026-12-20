"""Exact checks of the jump decomposition and all two-row configurations in 63."""
from itertools import product, combinations
import sympy as sp

A,B,C,D,F,I,J,N,O,u,v,w,l = sp.symbols('A B C D F I J N O u v w l')
# rows are x, g, h, y, z, s (s = -delta c)
T = sp.eye(6)
x,g,h,y,z,s = [T[i,:] for i in range(6)]
updates = [(F,{0:z}), (O,{1:g-h,2:0*h}), (J,{0:x-s,1:g-s,4:z-s,5:0*s}),
           (N,{2:0*h}),(u,{2:y}),(v,{2:g}),(A,{3:h}),(B,{3:z}),
           (C,{4:y}),(D,{4:x}),(I,{5:0*s}),(w,{5:x}),(l,{5:g})]
L = sp.Matrix.vstack(F*(z-x)-J*s,-O*h-J*s,u*(y-h)+v*(g-h)-(N+O)*h,
                     A*(h-y)+B*(z-y),C*(y-z)+D*(x-z)-J*s,w*(x-s)+l*(g-s)-(I+J)*s)
def compound(M):
    return sp.Matrix([[M[i,k]*M[j,n]-M[i,n]*M[j,k]
                       for k,n in pairs] for i,j in pairs])

pairs = list(combinations(range(6),2))
base = sp.zeros(6)
area = sp.zeros(15)
for rate, change in updates:
    R = T.copy()
    for idx, row in change.items():
        R[idx,:] = row
    assert (R-T).rank() == 1
    base += rate*(R-T)
    area += rate*(compound(R)-sp.eye(15))
q = sp.Symbol('q')
assert (L-base).expand() == sp.zeros(6)
assert (compound(T+q*L).diff(q).subs(q,0)-area).expand() == sp.zeros(15)

o, e, f = (0,0), (1,0), (0,1)
def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
def wedge(V):
    return [det(V[i],V[j]) for i,j in pairs]
def regular(V):
    a,b,*rest = V
    return abs(det(a,b)) == 1 and all(t in (o,a,b) for t in rest)
def dependent(V):
    a,b,*rest = V
    return (a == o or b == o or a == b) and all(
        abs(det(c,t)) <= 1 for c in (a,b) for t in rest)
def jump(V):
    a,b,c,d,j,k = V
    return [(j,b,c,d,j,k),(a,sub(b,c),o,d,j,k),
            (sub(a,k),sub(b,k),c,d,sub(j,k),o)]
R = [(e,f,*p) for p in product((o,e,f),repeat=4)]
assert sp.Matrix([wedge(V) for V in R]).rank() == 15
for V in R:
    _,_,c,d,j,k = V
    U,W,Z = jump(V)
    assert dependent(U) if j != e else regular(U)
    assert dependent(Z) if k != o else regular(Z)
    if c == f:
        assert dependent(W)
    elif c == o or f not in (d,j,k):
        assert regular(W)
# Fast ancestry in a dependent configuration leaves only one extra vector H.
for a,b in [(e,o),(o,e),(e,e)]:
    for rest in product((o,a,b,f),repeat=3):
        for k in (o,a,b):
            for U in jump((a,b,*rest,k)):
                # Discard the three non-core rows immediately after the event.
                V = (*U[:3],o,o,o)
                assert not any(wedge(V)) or regular(V) or dependent(V), V
print('13 updates, full area identity, spanning and finite configuration checks passed')

# Occupation bounds and the integrated mark filter.
Q = sp.Matrix([[-N-u-v,u,0],[A,-A-B,B],[0,C,-C-D]])
weights = sp.Matrix([1,1,1-D/(2*(C+D))])
assert sp.simplify(Q*weights+sp.Matrix([N+v,B*D/(2*(C+D)),D/2])) == sp.zeros(3,1)
H = -Q[1:,1:]
den = A*(C+D)+B*D
assert sp.simplify(den*H.inv()-sp.Matrix([[C+D,B],[C,A+B]])) == sp.zeros(2,2)
assert sp.simplify(den*H.inv()*sp.Matrix([A,0])-sp.Matrix([A*(C+D),A*C])) == sp.zeros(2,1)
print('Backward occupation weights and integrated mark filter verified')
