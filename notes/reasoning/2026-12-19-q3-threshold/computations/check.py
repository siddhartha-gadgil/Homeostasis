"""Local root and full residual check in envz_field order, unit rates."""
from decimal import Decimal as D, getcontext
getcontext().prec = 55

def state(e, m):
    y, q = 1-e, 2+m
    def reconstruct(a):
        h = a*y/q
        z = (1+m)*a+m*h
        t = z/q
        c = (1+m)*h+m*y
        p = 1-a-z-t-c-h
        return a,z,t,p,c,y,h
    def balance(a):
        a,z,t,p,c,y,h = reconstruct(a)
        return t-(1+m)*c-m*p
    b = balance(D(0))
    a,z,t,p,c,y,h = reconstruct(b/(b-balance(D(1))))
    return a,z,t,p,q*c/p,c,y,h

def solve(m, delta):
    lo, hi = m.sqrt(), 5*m.sqrt()
    for _ in range(160):
        e = (lo+hi)/2
        x = state(e,m)
        if sum(x[4:]) > 1+delta:
            lo = e
        else:
            hi = e
    a,z,t,p,r,c,y,h = x
    f = [-a+2*h+z-a*y, a-2*z+t+c, z-2*t, t-p*r+c,
         h-p*r+c, p*r-2*c, h+c-a*y, a*y-2*h]
    assert min(x)>0
    assert max(abs(v+m*(s-u)) for v,s,u in zip(f,[0,1,0,0,1+delta,0,0,0],x)) < D('1e-43')
    return e

for power in (6,8,12):
    m = D(10)**(-power)
    t = m.sqrt()
    d = t*D('1e-6')
    print(power, float(solve(m,0)/t), float((solve(m,-d)-solve(m,d))/(2*d)),
          [float(solve(m,k*t)/t) for k in (-1,1)])
