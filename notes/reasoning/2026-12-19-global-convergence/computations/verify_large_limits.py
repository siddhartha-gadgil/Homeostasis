"""Three frequency inequalities for the fast binding limit. SymPy only."""
import sympy as sp

z, q, u, a, c, d, h, m = variables = sp.symbols("z q u a c d h m", real=True)


def check(name, left, right):
    value = sp.expand(left*sp.conjugate(right)).as_real_imag()[0]
    D = sp.Poly(value, *variables).as_dict()
    options = {}
    for n, coeff in D.items():
        if coeff >= 0:
            continue
        choices = []
        for i in D:
            j = tuple(2*r-t for r,t in zip(n,i))
            if i < j and D[i] > 0 and D.get(j,0) > 0:
                choices.append((i,j))
        options[n] = choices

    # Every subtraction below is nonnegative by AM-GM on two monomials.
    # Resolve the least flexible terms first, conserving shared endpoints.
    def popularity(i):
        return sum(i in pair for pairs in options.values() for pair in pairs)

    for n, choices in sorted(options.items(), key=lambda item: len(item[1])):
        i,j = max(choices, key=lambda pair: D[pair[0]]*D[pair[1]])
        if popularity(i)<popularity(j):
            i,j = j,i
        assert tuple(x+y for x,y in zip(i,j)) == tuple(2*x for x in n)
        assert D[n] < 0 and D[j] > 0
        D[i] -= D[n]**2/(4*D[j])
        D[n] = D[j] = 0
    assert min(D.values()) >= 0
    assert any(v > 0 and n[-1] == 0 for n,v in D.items())
    print(name, len(D), "terms,", len(options), "square subtractions")


def main():
    s = m+sp.I
    M = 1+c*s
    G = 1+h*s
    Z = 1+u*s
    L = q+a*s
    B = (1+z*s)*Z+d*u*s
    K = B*L+q*a*s*Z
    N = L*G-q*h*s
    check("y fixed", M*K*G-N, K*(G*M-1))
    X = z*Z*M+u*(1+d)*M+c
    V = q*Z*M+s*X
    check("p fixed", V, h*q+G*(a*V+q*X))
    check("r fixed", q*Z-h*s*M*(B+q*Z), -sp.I*(c+h*M)*K)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
