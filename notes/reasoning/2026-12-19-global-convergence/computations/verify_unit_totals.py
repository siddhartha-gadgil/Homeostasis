"""Exact unit-rate stability certificates for every total. Requires SymPy only."""
import json
from pathlib import Path
from itertools import product
import sympy as s
from verify_unit import block

data = json.loads(Path(__file__).with_name("unit_totals.json").read_text())
Q = s.Rational
I = s.eye(6)
Z = s.zeros(6)
base = block(0, 0, 0, 0)
P, G, Y, M = [block(*s.eye(4).row(i))-base for i in range(4)]
counts = [0, 0]


def matrix(entries):
    A = s.Matrix(6, 6, entries)
    assert A == A.T and all(v.is_Integer for v in A)
    return A


def loss(A):
    return -A-A.T


def psd(A, strict=False):
    """Fraction-free Schur complements, allowing identically zero rows."""
    assert A == A.T
    counts[int(strict)] += 1
    while A.rows:
        a = A[0, 0]
        if not a:
            assert not strict and A[0, :].is_zero_matrix, A
            A = A[1:, 1:]
        else:
            assert a > 0, A
            A = a*A[1:, 1:]-A[1:, :1]*A[:1, 1:]


def coefficients(A, variables):
    out = {}
    for i, j in product(range(A.rows), range(A.cols)):
        for key, val in s.Poly(s.cancel(A[i, j]), *variables).terms():
            if val:
                out.setdefault(key, s.zeros(*A.shape))[i, j] = val
    return out


def poly(A, variables, at_zero=False):
    mats = coefficients(A, variables)
    for V in mats.values():
        psd(V)
    psd(sum((V for key, V in mats.items() if not at_zero or key[0] == 0),
            s.zeros(*A.shape)), strict=True)


def check_reduction():
    H, a, m, v = s.symbols("H a m v")
    den = a*((1+m)**2-m/(2+m))+m*(1+m)*(2+m)
    y = (a*(1+m)-m*H*(2+m))/den
    h = a*y/(2+m)
    z = (1+m)*a+m*h
    t = z/(2+m)
    c = (1+m)*h+m*y
    Gstar = (2+m)*c/H
    R = y+c+h+Gstar
    assert s.cancel((1+m)*c+m*H-t) == 0
    assert s.cancel(Gstar*H-a-m*(h-(2+m)*H)/(1+m)) == 0
    test = s.cancel((H*(1+a-R)+a)*den*(2+m)/m)
    assert min(s.Poly(test.subs(H, 1+v), v, a, m).coeffs()) >= 0
    A, Z1, T, C, U, r = s.symbols("A Z1 T C U r")
    err = s.Matrix([A, Z1, T, C, U, r])
    p1, y1 = -sum(err[:5]), -r-C-U
    pp, rr, yy = H+p1, Gstar+r, y+y1
    f = pp*rr-H*Gstar
    g = (a+A)*yy-a*y
    force = s.Matrix([-A+Z1+2*U-g, A-2*Z1+T+C, Z1-2*T,
                      f-2*C, g-2*U, U+C-f])
    for P1, G1 in [(H, rr), (pp, Gstar)]:
        assert (block(P1, G1, yy, a)*err-force).applyfunc(s.cancel).is_zero_matrix
    print('equilibrium identities, high-H sign and secant maps verified')


def triangle(name):
    x, d = s.symbols('x d')
    A = Z.copy()
    for key, entries in data[name].items():
        i, j = map(int, key.split())
        A += matrix(entries)*x**i*d**j
    psd(A.subs({x: 1, d: 1}), True)
    if name == 'int':
        H = 1+x
        a = H*d/(1+H)
        R = 1+d
        scale = 1+H
        T = I
    else:
        H = x/(1+x)
        a = H*4*d/(1+d)
        R = 1+4*d*(1+H)/(1+d)
        scale = (1+x)*(1+d)
        T = s.diag(1, 1, 1, 1, 1, 1/H)
    for r, y in [(0, R), (R, 0), (0, 0)]:
        B = loss(A*(scale*block(H, r, y, a)).applyfunc(s.cancel))
        if y != 0:
            v = s.Matrix([H, H, H/2, H/2, H/2, 1])
            assert (B*v).applyfunc(s.cancel).is_zero_matrix
            B = B[:5, :5]
        else:
            B = T*B*T
        poly(B, (x, d), name == 'int')
    print(name, 'triangle verified')


def pairs(name):
    A, B = map(matrix, data[name])
    return A, B


def tiny():
    A, B = pairs('tiny')
    x = s.Symbol('x')
    a = x/(2*(1+x))
    T = s.diag(1, 1, 1, 1, 1, 1/a)
    D = A+a*B
    psd(A)
    psd(A+B/2, True)
    for U in (A, B):
        psd(loss(U*G))
    p = Q(23, 4)*a
    for u, y in [(0, 0), (p, 0), (p, 1), (0, 1+3*p/2)]:
        V = loss(D*block(u, Q(5, 2), y, a))
        poly((1+x)**2*T*V*T, (x,))
        psd((T*V*T).applyfunc(lambda f: s.cancel(f).subs(x, 1)), True)
        psd((T*V*T).applyfunc(lambda f: s.limit(s.cancel(f), x, s.oo)), True)
    print('tiny chart verified')


def big():
    boxes = [(0, Q(1, 8), [Q(5, 4), 2, None]),
             (Q(1, 8), Q(1, 4), [2, None]), (Q(1, 4), 1, [None])]
    for i, (ml, mh, steps) in enumerate(boxes):
        lo = max(Q(5, 8), 1-mh*Q(1, 2))
        K = Q(15, 4)+2*mh
        for j, hi in enumerate(steps):
            A, X = pairs(f'big{i}{j}')
            if hi is None:
                psd(loss(X*G))
                psd(loss(A*G))
            Ymax = min(3*K/2, 1+hi) if hi else 3*K/2
            for L in set([lo, hi or lo]):
                for p, y, slope in [(0, 0, 0), (K, 0, 0), (K, 0, 1),
                                    (K-2*Ymax/3, Ymax, 1), (0, Ymax, 1)]:
                    V = p*P+L*G+y*Y+M
                    W = V+2*(base-ml*I+slope*Y)
                    psd(loss(A*V))
                    psd(loss(A*W+X*V), True)
                    psd(loss(X*W), True)
                    # Actual m can exceed ml. Need nonnegative storage.
            psd(A)
            psd(X, True)
            lo = hi
    print('large chart verified')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_reduction()
    triangle("int")
    triangle("small")
    tiny()
    big()
    print('PSD and strict tests:', *counts)
