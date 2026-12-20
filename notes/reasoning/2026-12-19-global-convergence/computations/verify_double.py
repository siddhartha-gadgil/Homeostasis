"""Frozen fast-binding slopes at a double transition. Exact SymPy check."""
from itertools import product
import sympy as sp

A, B, C, D, F, J, O = rates = sp.symbols("A B C D F J O")
l, r, s = sp.symbols("l r s")
H = 1 + D + F
bits = list(product(range(2), repeat=2))


def characteristic():
    v, w, t, g = map(sp.Matrix, sp.eye(4).tolist())
    z = -v-w-t
    h = g+(1-l)*v
    c = r*w-g
    M = sp.Matrix.hstack(B*z-A*l*v-J*c+O*h, F*t-O*h,
                         C*z-(D+F)*t, J*c-O*h)
    p = M.charpoly(s).as_expr().subs(s, 1+s)
    assert sp.degree(p, l) == sp.degree(p, r) == 1
    return p


def positive(p):
    assert not p.is_zero and min(p.coeffs()) > 0
    return len(p.terms())


def check(endpoint, polynomial):
    corner = {}
    for i, j in bits:
        p = H*polynomial.subs({l: i, r: j})
        if (i, j) == (0, 0):
            p += (H*B*O*J-endpoint*(1+J)*(H*(1+B)+C*(F+1)))*(s+H)
        coeff = sp.Poly(p, s).all_coeffs()
        assert len(coeff) == 5
        corner[i, j] = [sp.Poly(b, *rates, domain=sp.ZZ) for b in coeff]
        for index, b in enumerate(corner[i, j]):
            if endpoint == 1 and (i, j) == (0, 0) and index == 4:
                assert b.is_zero
                continue
            positive(b)

    # Collect the degree-(3,3) Bernstein numerators. Multiplicities are
    # included by using ordered triples of corners.
    result = {}
    for u, v, w in product(bits, repeat=3):
        a, b, c = corner[u], corner[v], corner[w]
        key = tuple(map(sum, zip(u, v, w)))
        term = a[1]*b[2]*c[3] - a[0]*b[3]*c[3] - a[1]*b[1]*c[4]
        result[key] = result.get(key, 0) + term
    assert len(result) == 16
    print("endpoint", endpoint, "positive terms in 16 blocks",
          sum(positive(p) for p in result.values()), flush=True)


if __name__ == "__main__":
    polynomial = characteristic()
    for endpoint in (0, 1):
        check(endpoint, polynomial)
