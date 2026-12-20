"""Static binding graphs and an externally switched comparison.
Requires SymPy and python-flint.
"""
import sympy as sp
from flint import arb_mat, ctx, fmpq_mat


v, w, t, g, a, b = sp.eye(6).tolist()
v, w, t, g, a, b = map(sp.Matrix, (v, w, t, g, a, b))
z, h, c = -v-w-t, g+v-a, b-g
W = sp.eye(6)[:4, :]
N = sp.Matrix.hstack(z/306-50*a-c+50*h, t-50*h, z-2*t, c-50*h).T
Q = sp.Matrix([[5353418, -5854, -22851, 5302532],
               [-5854, 6096, 12441, -10500],
               [-22851, 12441, 115297, -29879],
               [5302532, -10500, -29879, 5256549]])
L, K, U, V = 4037341, 4845, 9990876, 9124


def positive(X):
    assert X == X.T
    determinants = [X[:j, :j].det() for j in range(1, X.rows+1)]
    assert min(determinants) > 0
    print("strict leading minors", len(determinants))


def generator(l, r):
    X = W.T + l*a*v.T*W.T + r*b*w.T*W.T
    G = (N-W)*X
    return fmpq_mat([[str(x) for x in row] for row in G.tolist()])


def check():
    positive(Q)
    D = N-sp.Rational(9999, 10000)*W
    F = (W.T*Q+L*a*v.T*W.T+K*b*w.T*W.T)*D+U*a*(v-a).T+V*b*(w-b).T
    positive(-F-F.T)
    ctx.prec = 192
    M = arb_mat(generator(1, 0)/50).exp()*arb_mat(generator(0, 1)/2).exp()
    trace = sum(M[i, i] for i in range(4))
    print("switch trace", trace)
    assert 100*trace < -454


if __name__ == "__main__":
    check()
