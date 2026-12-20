"""Symbolic check of the lift and finite check of the copying events in 70."""
import sympy as sp

A,B,C,D,F,N,O,y,g,v,I,J = sp.symbols('A B C D F N O y g v I J', positive=True)
L = sp.Matrix([[-A-y,B,0,N+O],[A,-B-C,D,0],[0,C,-D-F,0],[y,0,0,-N-O]])
ez = sp.eye(4)[:,1]
s = A*C*F*(N+O)/(B*(D+F)*O)
b = sp.Matrix([B*(D+F)/(A*C*F), (D+F)/(C*F), 1/F, y/(O*s)])
assert (L*b+ez).applyfunc(sp.cancel) == sp.zeros(4,1)
wa,wz,wt,wh,q,h,r = sp.symbols("wa wz wt wh q h r")
x = sp.Matrix([wa,wz,wt,wh,q,h,r])
X = L*x[:4,0]+ez*q
u = q-O*wh+r
c = h-q
lift = X.col_join(sp.Matrix([u,c]))
P = lift.jacobian(x)
fast = X.col_join(sp.Matrix([J*c,g*(F*wt-h)+v*(O*wh-r-h)+I*(q-h),0]))
physical = (L*X+ez*J*c).col_join(sp.Matrix([
    J*c-O*X[3], -g*(sum(X)+c)-v*(u+c)-(I+J)*c]))
assert (P*fast-physical).expand() == sp.zeros(6,1)
assert (P[:,0:6].det()-L.det()*(1-y/s)).cancel() == 0
assert P[:,[0,1,2,3,5,6]].det().cancel() != 0
assert (P.subs(y,s)*(b.subs(y,s).col_join(sp.Matrix([1,1,0])))).applyfunc(sp.cancel)==sp.zeros(6,1)
print('Lift, determinant and threshold kernel verified')

# Track the two schedules simultaneously. In the trial the core
# labels stay at 0. In the other schedule the core reads Q and
# then propagates that label. Pair reads can be arbitrarily interleaved.
def close(states, require_read=False):
    todo = [(state,False) for state in states]
    seen = set()
    while todo:
        state, read = todo.pop()
        if (state,read) in seen:
            continue
        seen.add((state,read))
        q,h,x,y,*core = state
        todo.append(((h,h,y,y,*core),True))
        todo.append(((q,q,x,x,*core),read))
        for label in core:
            todo.append(((q,0,x,label,*core),read))
    return {s for s,read in seen if read or not require_read}

for size in (3,4):
    states = close({(1,2,1,2,*([0]*size))},require_read=True)
    # Order z, a, t, h. In the three-node case the h reset reads z
    # with zero multiplier, so it needs no extra label.
    for dst,src in enumerate((2,4,4,5)[:size]):
        states = close({(*s[:4+dst],s[src],*s[5+dst:]) for s in states})
    states = close(states,require_read=True)
    assert all((q,h)==(0,0) or len(set(rest))==1 for q,h,*rest in states)
    print(size, 'core nodes:',len(states),'terminal configurations verified')
