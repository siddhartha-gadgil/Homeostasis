"""Exact checks for 149. Time mesh and slopes are rational."""
from fractions import Fraction as F
from itertools import pairwise
from math import ceil

SCALE = 10**10
# Peak endpoints in units of 1/80.
CUTS = [160, 165, 173, 184, 200, 222, 252, 290, 340, 400, 460, 520,
        575, 625, 665, 700, 735, 780, 840, 930, 1050, 1220, 1340, 1460,
        1600, 1760, 1940, 2150, 2400, 2700, 3020, 3400, 3800, 4250,
        4750, 5300, 5900, 6400]


def discount(upper):
    y = F(upper,80)
    n = F(99,50)
    r = 1-F(1,50)*(1+y/n)
    den = (n-1/n)*r-1
    h = F(71,5)
    if den > 0:
        assert r > 0
        h = min(h,y/n/den)
    assert h >= F(12,5)
    return ceil(800*(h+F(17,100))/50)


def drift(x, u, d):
    """Minimum discounted adjoint at either endpoint, times 800."""
    a,z,t,h = x
    return (800*(z-a)-d*a-10*u*max(a-h,0), 800*(a+t-2*z)-d*z,
            800*(z-2*t)-d*t, 1600*(a-h)-d*h)


def check(lower, upper):
    d = discount(upper)
    x = (lower*SCALE//80,0,0,-SCALE)
    assert 80*x[0] <= lower*SCALE
    total = moment = clock = 0
    for i in range(1600+15*80):
        ticks = 1 if i < 1600 else 20
        den = 800*(1600//ticks)
        y = tuple(v+w//den for v,w in zip(x,drift(x,upper,d)))
        for _ in range(20):
            new = tuple(min(r,v+w//den) for r,v,w in zip(y,x,drift(y,upper,d)))
            if new == y:
                break
            y = new
        for b in (x,y):
            for v,r,w in zip(x,y,drift(b,upper,d)):
                assert den*(r-v) <= w
        assert min(x[1],y[1]) >= 0
        clock += ticks
        mass = (x[1]+y[1])*ticks
        total += mass
        moment += clock*mass  # upper sum using the right time in ticks
        x = y
    assert min(x) >= 0
    assert total > 3200*SCALE
    assert moment <= 8*1600*total
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(len(CUTS)-1, min(check(l,u) for l,u in pairwise(CUTS)), 3200*SCALE)
