"""Check global convergence with a logarithmic correction at both obstruction points."""
from itertools import combinations_with_replacement as pairs
from pathlib import Path
import json
import sympy as s
from verify_dual import model

def verify(m, filename):
    data = json.loads(Path(__file__).with_name(filename).read_text())
    def read(xs):
        return [s.Rational(v,data["denominator"]) for v in xs]

    values = "0.1 0.01 0.1 0.1 100 0.01 100 100 0.1 0.01 100 0.1 0.01".split()
    a,z,t,p,r,c,y,h,A,D,I,N,O = map(s.Rational,values)
    e,d,field,w = model(values,m)
    J = ((O+m)*h+m*y)/c
    rate = (J*c+N*h)/y
    assert s.expand(-field[3]-field[4]-field[5] -
                    rate*y*((J*w[3]+N*w[4])/(J*c+N*h) -
                            (1+(rate-m)*d[0]/(a*rate))*w[7]/y))==0
    if m==0:
        # Add the positive shifted integrator, normalized at equilibrium.
        F=J*c/t
        B=A*a/z
        C=(D+F)*t/z
        tau=D/(D+F)
        alpha=C*(1-tau)/B
        beta=O/(N+O)
        W=(1+alpha)*w[0]+w[1]+tau*w[2]+w[3]+(1+alpha+beta)*w[4]+w[5]
        V=W-(r+c+h)
        w.append(V/V.subs(dict.fromkeys(d,0)))

    mon = {k:[s.prod(xs) for xs in pairs(d,k)] for k in [1,2,3]}
    poly = sum(v*x for v,x in zip(read(data["V"]),mon[2]+mon[3],strict=True))
    residual = sum(s.diff(poly,x)*f for x,f in zip(d,field))
    gs = iter(data["grams"])
    def matrix(n):
        Q=s.zeros(n)
        for (i,j),v in zip(pairs(range(n),2),read(next(gs)),strict=True):
            Q[i,j]=Q[j,i]=v
        return Q
    def check(Q):
        # Exact symmetric elimination with positive pivots.
        while Q.rows:
            assert Q[0,0]>0
            Q=Q[1:,1:] - Q[1:,:1]*Q[:1,1:]/Q[0,0]

    weights = [v/v.subs(dict.fromkeys(d,0)) for v in w]
    for i,j in pairs(range(len(w)),2):
        Q=matrix(6)
        check(Q)
        residual += weights[i]*weights[j]*(d.T*Q*d)[0]
    R=matrix(27)
    B=matrix(13)
    assert next(gs,None) is None
    check(B)
    Y=weights[7]
    ell=1+(rate-m)*d[0]/(a*rate)
    residual += ell*(Y-1)**2*B[0,0]
    for q,idx in [(1,3),(7,4)]:
        G=(J if idx==3 else N)*w[idx]/(J*c+N*h)
        v=slice(q,q+6)
        residual += G*(2*(Y-1)*(B[:1,v]*d)[0]+Y*(d.T*B[v,v]*d)[0])
    basis=s.Matrix(mon[1]+mon[2])
    residual += (basis.T*R*basis)[0]
    err=s.Poly(s.expand(residual),*d)
    # The unweighted block is specified by a seed plus a canonical rational
    # correction. All basis products with equal exponent share the correction.
    counts={}
    for u in basis:
        for v in basis:
            counts[u*v]=counts.get(u*v,0)+1
    S=s.Matrix(27,27,lambda i,j: -err.coeff_monomial(basis[i]*basis[j])/counts[basis[i]*basis[j]])
    assert s.expand(err.as_expr()+(basis.T*S*basis)[0])==0
    check(R+S)
    print("Exact global certificate verified for m =",m)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    verify(s.Integer(0),"log_y_0.json")
    verify(s.Rational(1,10000),"log_y_1.json")
