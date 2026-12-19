"""Exact rational stress test of Fig. 2D coordinates, including positive D slope."""
from fractions import Fraction as F
from random import Random

rng = Random(93)
def draw():
    return F(rng.randint(1, 20), rng.randint(1, 20))

positive = 0
for _ in range(500):
    k = [0] + [draw() for i in range(11)]
    m = draw()
    H = k[9]/(k[10]+k[11]+m)
    J = k[3]*k[5]/((k[4]+k[5]+m)*k[2])
    g = 1+m/k[8]
    b = (k[11]+m)*H/k[8]
    n = (k[7]+k[8]+m)/k[6]
    d0, d1 = J*(k[1]+m), H*(m*J-g*(k[11]+m))
    positive += d1 > 0
    y = draw() if d1 >= 0 else d0/(-3*d1)
    s = draw()

    def test(y, s):
        f = m*y/(d0+d1*y)
        p = y/s
        a = f*(1/s+g)
        h = H*a*y
        z = ((k[1]+m)*a+m*h)/k[2]
        t = k[3]*z/(k[4]+k[5]+m)
        c = b*a*y+m*y/k[8]
        r = n*c/p
        E, I = a+z+t+p+c+h, r+c+y+h
        rates = [k[1]*a-k[2]*z, k[3]*z-k[4]*t, k[5]*t,
                 k[6]*p*r-k[7]*c, k[8]*c, k[9]*a*y-k[10]*h, k[11]*h]
        u,v,w,l,o,j,i = rates
        field = [-u-j+i,u-v+o,v-w,w-l,i-l,l-o,o-j,j-i]
        assert all(dx+m*(source-x)==0 for dx,source,x in
                   zip(field,[0,E,0,0,I,0,0,0],[a,z,t,p,r,c,y,h]))
        A = (H+b)*y*f
        B = n*(b*g*f+m/k[8])
        C = y+m*y/k[8]+g*A+n*b*f
        assert I == C+A/s+B*s
        return E,I,A,B
    E,I,A,B = test(y,s)
    E2,I2,*_ = test(2*y,s)
    E3,I3,*_ = test(y,2*s)
    assert E2>E>E3 and I2>I
    assert (I3-I)*2*s == 2*B*s*s-A
print('500 rational cases passed, including', positive, 'positive slopes')
