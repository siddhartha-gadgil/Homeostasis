"""Verify the closed frequency inequality using rational arithmetic."""
import json
from pathlib import Path
import sympy as sy

def check():
    variables = sy.symbols("a z u b p v w h k d", positive=True)
    a,z,u,b,p,v,w,h,k,d = variables
    c = v+b
    s = sy.I
    M = (1+w)*(1+c*s)+p*s*(1+v*s)
    Z0 = 1+u*s
    G = (1+z*s)*Z0+d*u*s
    J = (1+s*a*k)*G+s*a*Z0
    H = sy.expand(J*M-(1+s*a*k))
    C = sy.expand(w*J-s*h)
    T = sy.expand(M*C-w*H)
    Z = sy.expand(Z0*T)
    D = sy.expand(G*T-C)
    A = sy.expand(Z+k*D)
    assert sy.expand(D+s*(a*A+h*H)) == 0

    def dot(X,Y):
        return sy.re(sy.expand(X*sy.conjugate(Y))).expand()
    form = 4*(dot(A-H,C-H)+dot(A,D))-2*dot(C-H,C-H)
    # Check 4 times this polynomial after subtracting the AM-GM pairs.
    poly = sy.Poly(form,*variables)
    coeff = {m:4*x for m,x in poly.terms()}
    before = sum(x < 0 for x in map(int,coeff.values()))
    data = json.loads(Path(__file__).with_name("phase_pairs.json").read_text())
    for mid,left,n in data:
        assert type(n) is int and n>0 and len(left)==len(mid)==len(variables)
        right = tuple(2*c-b for c,b in zip(mid,left))
        coeff[tuple(left)] -= n
        coeff[right] -= n
        coeff[tuple(mid)] += 2*n
    assert all(x >= 0 for x in coeff.values()) and any(x > 0 for x in coeff.values())
    print(len(coeff), "terms,", before, "negative coefficients,", len(data), "pairs verified")

    # The driven example in the note
    s = sy.I
    A,Z,T,C,R = sy.Matrix([-2335-1307*s,-1028-229*s,-914+228*s,
                            394-636*s,242-2383*s])/3413
    H = 1
    P = -A-Z-T-C-H
    U = P+R
    assert sy.expand(s*(A+H))==Z-A
    assert sy.expand(s*Z)==A+T+C-3*Z and sy.expand(s*T)==2*(Z-T)
    assert sy.expand(s*C)==2*(U-C) and sy.expand(s*R)==H+C-2*U
    assert dot(T-U,U)==-sy.Rational(425,3413)
    print("Driven example verified")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
