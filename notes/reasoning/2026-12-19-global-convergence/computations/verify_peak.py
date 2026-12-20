"""Exact subsolutions for the actual output peak in 148. No dependencies."""
from itertools import pairwise

SCALE = 10**10
# Endpoints in units of 1/80.
CUTS = [160, 164, 172, 180, 190, 205, 220, 260, 295, 330, 420,
        550, 750, 1000, 1400, 1850, 2560]


def drift(x, u, d):
    """Componentwise minimum of 80 times the discounted adjoint."""
    a,z,t,h = x
    return (80*(z-a)-d*a-u*max(a-h,0), 80*(a+t-2*z)-d*z,
            80*(z-2*t)-d*t, 160*(a-h)-d*h)


def check(lower, upper, discount):
    x = (lower*SCALE//80, 0, 0, -SCALE)
    assert x[0]*80 <= lower*SCALE
    total = 0
    for i in range(800 + 17*80):
        n = 800 if i < 800 else 80
        den = 80*n
        f = drift(x, upper, discount)
        # Predict with an Euler step. Decrease entries until both tests fit.
        y = tuple(v+w//den for v,w in zip(x,f))
        for _ in range(20):
            g = drift(y, upper, discount)
            new = tuple(min(r,v+w//den) for r,v,w in zip(y,x,g))
            if new == y:
                break
            y = new

        # Only these inequalities, the signs and the integral enter the proof.
        for b in (x,y):
            for v,r,w in zip(x,y,drift(b,upper,discount)):
                assert den*(r-v) <= w
        assert min(x[1],y[1]) >= 0
        total += (x[1]+y[1])*(800//n)
        x = y
    assert min(x) >= 0
    return total  # in units of 1/(1600*SCALE)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for d, numerator in [(5,3), (16,2)]:
        result = min(check(lo,hi,d) for lo,hi in pairwise(CUTS))
        assert 3*result > numerator*1600*SCALE
        print(d, result, 1600*SCALE)
