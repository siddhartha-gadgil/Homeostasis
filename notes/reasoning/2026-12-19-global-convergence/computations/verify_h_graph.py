"""Exact kinetic certificates using the h nullcline. Requires SymPy."""
from itertools import product
import sympy as sp

R = sp.Rational
X, z, t, g, c, e = map(sp.Matrix, sp.eye(6).tolist())
W = sp.eye(6)[:, :5]
p, r = -X-z-t-c, -g-c


def positive(M):
    assert M == M.T
    assert all(M[:i, :i].det() > 0 for i in range(1, M.rows+1))


def check(m, a, b, rows, gamma):
    Q = sp.Matrix(rows)
    positive(Q)
    assert gamma > 0
    assert Q[:, 4] == -Q[4, 4]*r[:5, :]
    count = 0
    for l, j in product((0, a), (0, b)):
        for u, v, G in product((0, a), (0, b), (R(9, 10), R(11, 10))):
            h = (u*X+v*g)/(1+u+v)-e
            field = sp.Matrix.hstack(z-X+h, X-h+t+c-2*z, z-2*t, c-h, G*p-2*c)-m*W
            de = l*field[:, 0]+j*field[:, 3]-2*e
            D = W*Q*field.T+gamma*e*de.T
            positive(-D-D.T)
            count += 1
        loss = W*Q*W.T+gamma*e*(l*X+j*g+e).T
        positive(loss+loss.T)
        count += 1
    print(m, a, b, count, "strict forms")


if __name__ == "__main__":
    check(R(1, 100), R(3, 20), R(3, 40), [
        [37543,11973,6702,-14601,0], [11973,17952,6616,-11274,0],
        [6702,6616,5351,-6468,0], [-14601,-11274,-6468,16281,1766],
        [0,0,0,1766,1766]], 921106)
    check(R(1, 20), R(3, 10), R(1, 4), [
        [171223,66171,39747,-62432,0], [66171,69111,27671,-47760,0],
        [39747,27671,18981,-25495,0], [-62432,-47760,-25495,62343,6683],
        [0,0,0,6683,6683]], 671659)
    check(R(1, 10), R(2, 5), R(2, 5), [
        [251233,88980,56369,-66322,0], [88980,99656,38511,-58597,0],
        [56369,38511,22842,-30047,0], [-66322,-58597,-30047,85652,12635],
        [0,0,0,12635,12635]], 527982)
