"""Check the fast-clock identities of note 125, in units O=1."""
import sympy as sp
from verify_frozen_copy import A,B,C,D,F,N,O,y,P,L,b,ez

assert __debug__
K = N+1
Y = sp.Symbol('Y',positive=True)
rates = {O:1, y:K*Y}
d = b.subs(rates)
theta = d[3]
chain = L.subs(rates)
lift = P.subs(rates)
kernel = d.col_join(sp.Matrix([1,1,theta-1]))
zero = sp.zeros(6,1)
assert (lift*kernel).applyfunc(sp.cancel)==zero
correction = sp.Matrix([0,0,0,-1,0,0,-1])
forcing = K*sp.Matrix([-1,0,0,1,0,0])
for v in [correction, correction-kernel/(1-theta)]:
    assert (lift*v-forcing).applyfunc(sp.cancel)==zero
assert sp.cancel((correction-kernel/(1-theta))[6])==0

# The backward chain when the read of q_1 is suppressed.
diag = sp.diag(*d)
G = (diag.inv()*chain*diag+sp.diag(0,1/d[1],0,0)).applyfunc(sp.cancel)
assert (G*sp.ones(4,1)).applyfunc(sp.cancel)==sp.zeros(4,1)
weights = sp.diag(B/A,1,C*D/(D+F)**2,B*Y/A)
assert (weights*G-G.T*weights).applyfunc(sp.cancel)==sp.zeros(4)
ta = (1+Y)/A
times = sp.Matrix([ta,0,1/(D+F),ta+1/K])
drift = (G*times).applyfunc(sp.cancel)
assert all(drift[i]==-1 for i in (0,2,3))
assert (chain*d+ez).applyfunc(sp.cancel)==sp.zeros(4,1)
print('Fast correction, detailed balance and hitting-time equations verified')
