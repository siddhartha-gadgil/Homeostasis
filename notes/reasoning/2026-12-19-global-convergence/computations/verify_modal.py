"""Exact inequalities for note 120. Requires SymPy and assertions enabled."""
import sympy as s

q, b, x, y = s.symbols('q b x y')
checked = 0


def check(p):
    """Positivity on 0 < q < 1, 0 < b <= 1/5."""
    global checked
    a, d = s.cancel(p).as_numer_denom()
    if d.subs({q: 0, b: 0}) < 0:
        a, d = -a, -d
    for poly in [a, d]:
        f = s.Poly(poly, q, b)
        assert not f.is_zero
        for k in range(4):
            # q=(k+(k+1)x)/(4(1+x)), b=y/(5(1+y)).
            z = sum(c*(k+(k+1)*x)**i * (4*(1+x))**(f.degree(q)-i)
                    * y**j * (5*(1+y))**(f.degree(b)-j)
                    for (i, j), c in f.terms())
            terms = s.Poly(z, x, y).as_dict()
            assert min(terms.values()) > 0
            # b=1/5 is the leading y coefficient, including x=0
            # at internal quarter points.
            assert any(j == f.degree(b) and (k == 0 or i == 0)
                       for i, j in terms)
    checked += 1


L = 1+b*q*(1-q)/2
c = 1/(1+b*q*q)
M0 = (1-q+q*q-(4+q)*q*(1-q)/10)/(1-q+q/5)
a = (1-b+b*q)*c
d = b*(1-q+b*q)*c
check((1-a*L-d*M0)/(1-5*b))
for M in [1+q, M0]:
    check(M-q)
    for k, l in [(c, q*c), ((1+b*q)*c, (1-q)*c)]:
        A = k*M+l*L
        for p in [k*M-l*L, 2*M-A, 3*(M-q)-A]:
            check(p)
        if M == 1+q:
            check(1-2*b*A)
print(checked, "positive rational expressions verified")
