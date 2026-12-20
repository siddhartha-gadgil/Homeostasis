"""Exact obstruction to the degree-three certificate described in the notes."""
from itertools import combinations_with_replacement
from pathlib import Path
import sympy as s

def model(values,m):
    a,z,t,p,r,c,y,h,A,D,I,N,O = map(s.Rational,values)
    assert min(a,z,t,p,r,c,y,h,A,D,I,N,O)>0 and m>=0
    J = ((O+m)*h+m*y)/c
    F = ((J+m)*c+m*p)/t
    B = ((A+m)*a+m*h)/z
    C = (D+F+m)*t/z
    b = (I+J+m)*c/(p*r)
    k = (N+O+m)*h/(a*y)
    e = s.Matrix([a,z,t,c,h,r])
    d = s.Matrix(s.symbols('d0:6'))
    da,dz,dt,dc,dh,dr = d
    dp = -(da+dz+dt+dc+dh)
    dy = -(dr+dc+dh)
    f = b*((p+dp)*(r+dr)-p*r)
    g = k*((a+da)*(y+dy)-a*y)
    field = s.Matrix([-A*da+B*dz+(N+O)*dh-g,A*da-(B+C)*dz+D*dt+J*dc,
        C*dz-(D+F)*dt,f-(I+J)*dc,g-(N+O)*dh,O*dh+I*dc-f])-m*d
    return e,d,field,[*list(e+d),p+dp,y+dy]

def verify(m,path):
    values = "0.1 0.01 0.1 0.1 100 0.01 100 100 0.1 0.01 100 0.1 0.01".split()
    e,d,field,weights = model(values,m)
    # Order the monomials of total degree 2 to 4 in descending lexicographic order.
    exps = sorted((tuple(seq.count(i) for i in range(6)) for k in [2,3,4]
                   for seq in combinations_with_replacement(range(6),k)), reverse=True)
    moments = list(map(s.Rational,Path(__file__).with_name(path).read_text().split()))
    assert len(exps)==len(moments)==203
    table = dict(zip(exps,moments))
    def evaluate(poly):
        return sum(coeff*table[t] for t,coeff in s.Poly(poly,*d).terms() if coeff)
    for degree in (2,3):
        for factors in combinations_with_replacement(d,degree):
            V = s.prod(factors)
            assert evaluate(sum(s.diff(V,x)*f for x,f in zip(d,field)))==0
    for i,j in combinations_with_replacement(range(8),2):
        v = d if m or i<6 else d[:5,:]-e[:5,:]*d[5]/e[5]
        B = s.Matrix(len(v),len(v),lambda a,b:evaluate(v[a]*v[b]*weights[i]*weights[j]))
        assert B.is_symmetric()
        assert all(B[:k,:k].det()>0 for k in range(1,len(v)+1))
    # A true moment functional must be nonnegative on squares.
    basis = list(d)+[a*b for a,b in combinations_with_replacement(d,2)]
    n = 17 if m else 9
    moment = s.Matrix(n,n,lambda i,j:evaluate(basis[i]*basis[j]))
    assert moment.det(method="domain-ge")<0
    print("Negative moment minor of order",n)
    print("Verified 77 identities and 36 positive definite matrices at dilution",m)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    verify(0,'witness0.txt')
    verify(s.Rational(1,10000),'witness2.txt')
