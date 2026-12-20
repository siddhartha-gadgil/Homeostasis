"""An outward projected direction at a globally convergent equilibrium."""
import sympy as sp
from itertools import product

R = sp.Rational
Q = sp.Matrix([
    [26153843, 3003146, 20426181, 9350108, 11517393, -5208113],
    [3003146, 3003146, 0, 0, -3003146, 0],
    [20426181, 0, 21000632, 10775681, 18994003, -9315763],
    [9350108, 0, 10775681, 5953800, 10988700, -6099553],
    [11517393, -3003146, 18994003, 10988700, 27898771, -15412082],
    [-5208113, 0, -9315763, -6099553, -15412082, 15989808]])


def positive(M):
    assert M == M.T
    assert all(M[:i, :i].det() > 0 for i in range(1, 7))


def direct():
    positive(Q)
    x, c, z, t, v, a = map(sp.Matrix, sp.eye(6).tolist())
    p, r, h = -x-z-t-c, -x+v-c, x-a
    assert Q*c == -Q[1, 1]*r
    for G, K, U in product([R(9, 10), R(11, 10)], [R(1, 200), R(1, 2)], [0, R(1, 4)]):
        dx = z-a
        M = sp.Matrix.hstack(dx, G*p-2*c, a+t+c-2*z, z-2*t,
                             dx-c+h, dx-U*a-K*(a-v)+2*h).T
        positive(-Q*M-M.T*Q)


def example():
    m = R(1, 100)
    aa = pp = 1
    rr, hh = m, R(1, 10)
    zz = (1+m)*aa+m*hh
    tt = zz/(2+m)
    cc = (tt-m*pp)/(1+m)
    yy = (cc-(1+m)*hh)/m
    b, k = (2+m)*cc/(pp*rr), (2+m)*hh/(aa*yy)
    assert min(zz, tt, cc, yy, b, k) > 0
    assert R(9, 10) < b*rr < R(11, 10)
    assert R(1, 200) < k*aa < R(1, 2)
    assert k*(rr+cc+yy+hh) < R(1, 4)

    v, w, t, g = map(sp.Matrix, sp.eye(4).tolist())
    z = -v-w-t
    a = aa*v/(aa+yy)
    h = g+v-a
    c = rr*w/(pp+rr)-g
    N = sp.Matrix.hstack(z-a-c+h, t-h, z-2*t, c-h).T
    left, right = [(s*sp.eye(4)-N).det() for s in [R(1, 3), R(1, 2)]]
    print("characteristic signs", left, right)
    assert left < 0 < right


if __name__ == "__main__":
    direct()
    example()
