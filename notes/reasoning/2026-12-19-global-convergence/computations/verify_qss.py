"""Hurwitz tests for the three total quasi-steady reductions.
Run with SymPy and python-flint and assertions enabled.
"""
from itertools import product
import sympy as sp
from flint import fmpz_mpoly_ctx

names = "A B C D F J O m i j u v d".split()
symbols = sp.symbols(names)
ring = fmpz_mpoly_ctx.get(names, ordering="lex")
A, B, C, D, F, J, O, m, i, j, u, v, d = ring.gens()
W = A + m + m*u
U = D + F + m


def coefficients(case):
    A, B, C, D, F, J, O, m, i, j, u, v, d = symbols
    n = 4 if case == "both" else 5
    X, z, t, g, *tail = map(sp.Matrix, sp.eye(n).tolist())
    c = -(i*(X+z+t)+j*g)/(1+i+j)
    h = (u*X+v*g)/(1+u+v)
    scale = (1+i+j)*(1+u+v)
    extra = []
    if case == "c":
        h = tail[0]
        scale = 1+i+j
        extra = [-(O+m+d)*((1+u+v)*h-u*X-v*g)]
    if case == "h":
        c = tail[0]
        scale = 1+u+v
        extra = [-(J+m+d)*((1+i+j)*c+i*(X+z+t)+j*g)]
    matrix = sp.Matrix.hstack(B*z-A*(X-h)-m*X, A*(X-h)+D*t+J*c-(B+C+m)*z,
                              C*z-(D+F+m)*t, J*c-O*h-m*g, *extra)
    # This is the transpose of the field matrix.
    row = []
    for coeff in matrix.charpoly().all_coeffs():
        p = sp.Poly(sp.cancel(coeff*scale), *symbols, domain=sp.ZZ)
        row.append(ring.from_dict({k: int(value) for k, value in p.terms()}))
    return row


def negatives(p):
    return {p.monomial(k): int(p.coefficient(k)) for k in range(len(p))
            if p.coefficient(k) < 0}


def positive(p):
    assert not negatives(p)
    assert any(p.monomial(k)[7] == 0 for k in range(len(p)))


def lower(p, bad, left, right):
    key = left.monomial(0)
    coeff = {tuple(x-y for x, y in zip(t, key)): q for t, q in bad.items()
             if all(x >= y for x, y in zip(t, key))}
    return p + ring.from_dict(coeff)*(right-left)


def squares(p, bad):
    # Start from 2p and subtract positive multiples of squares.
    spent = {}
    for t, coeff in sorted(bad.items()):
        def pairs():
            for x in product(*(range(2*a+1) for a in t)):
                if x >= t or sum(x) != sum(t):
                    continue
                y = tuple(2*a-b for a, b in zip(t, x))
                left, right = (2*int(p[z])-spent.get(z, 0) for z in (x, y))
                if min(left, right) >= -coeff:
                    yield left*right, x, y
        _, x, y = max(pairs())
        assert all(a+b == 2*c for a, b, c in zip(x, y, t))
        spent[t] = 2*coeff
        for index in (x, y):
            spent[index] = spent.get(index, 0)-coeff
    return 2*p-ring.from_dict(spent)


def verify():
    quartic = coefficients("both")
    positive(quartic[-1]+J*j*(B*O*U*u-C*F*W))
    for case in ("both", "h", "c"):
        row = quartic if case == "both" else coefficients(case)
        if case != "both":
            assert row[-1] == quartic[-1]*(m+d+(J if case == "h" else O))
        a, b, c, f, g, *last = row
        h = last[0] if last else 0
        second = b*c-a*f
        third = f*second-b*b*g+a*b*h
        positive(a)
        positive(b)
        positive(second)
        if last:
            positive(third)
            p = g*third-h*(c*second-a*b*g+a*a*h)
        else:
            p = third
        counts = []
        for _ in range(6):
            bad = negatives(p)
            counts.append(len(bad))
            smaller = lower(p, bad, B*O*u, C*W)
            if smaller == p:
                break
            p = smaller
        else:
            raise ArithmeticError("reduction incomplete")
        if case == "c":
            p = lower(p, {t: q for t, q in bad.items() if not t[10]},
                      A*C*F*i*J*v, B*U*u*(i*(J+m)+m)*((O+m)*v+m))
        if case == "h":
            p = squares(p, bad)
        positive(p)
        print(case, counts, "final positive terms", len(p), flush=True)


if __name__ == "__main__":
    verify()
