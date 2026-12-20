"""Rate-uniform lifted graph energy. Run with Python and SymPy."""
from itertools import product
import sympy as sp

R = sp.Rational
q, c, z, t, v, u, w = map(sp.Matrix, sp.eye(7).tolist())


def check(m, bound, weights, multipliers, lower, width):
    wc, wz, wt, wv = [R(x, 100) for x in weights]
    mu = [R(x, 100) for x in multipliers]
    edges = (1-width, 1+width)
    cases = 0
    for o, l in product((0, 1), repeat=2):
        x = o*(q+c)
        p, r = -x-z-t-c, -x+v-c
        sector = p*r.T - R(1, 4)*(q+c)*(q+c).T
        for high in (0, 1):
            box = [(0, 0, 0, 0, 0)] if high else [
                (C, D, F, B, d) for C, D, F in product(edges, repeat=3)
                for B, d in [(0, 0), (0, bound), (bound, bound)]]
            for C, D, F, B, d in box:
                M = 1 if high else m
                H = -M*(l*p+(1-l)*r)
                if not high:
                    H += l*(F*t-c)+(1-l)*(q-w)
                L = (wc*c-q)*H.T - mu[l+2*high]*sector
                for a, weight in [(q, 1), (c, wc), (z, wz), (t, wt), (v, wv)]:
                    L -= M*weight*a*a.T
                if not high:
                    L += d*(q+u)*z.T-u*u.T-lower*w*w.T+wv*v*(q+B*z).T
                    L += wz*z*(u+D*t+c-(B+C)*z).T
                    L += wt*t*(C*z-(D+F)*t).T
                loss = -L-L.T
                size = 5 if high else 7
                for j in range(1, size+1):
                    assert (loss[:j, :j]-sp.eye(j)/500).det() > 0, (m, o, l, high, C, D, F, B, d, j)
                cases += 1
    print("threshold", m, "product bound", bound, "width", width, "strict matrices", cases)


if __name__ == "__main__":
    check(R(2, 3), R(1, 5), [42, 101, 295, 75], [28, 24, 74, 73], 1, R(1, 10))
    check(R(3, 4), R(1, 2), [36, 91, 217, 81], [23, 25, 70, 71], 3, R(1, 10))
