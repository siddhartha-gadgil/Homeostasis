"""Exact two-dimensional tangent test for separable Lyapunov functions."""
from sympy import Matrix, Rational as Q

def check():
    capacities = list(map(Q, ".01 1 1 10 100 100 1 1".split()))
    q,d,i,n = Q(1,100),Q(1,10),100,100
    V = Matrix([[2940,104081],[5,792],[2,419],[-Q("75.14"),-Q("895.081")],
                [-10,921],[-24,14],[285,-98799],[3115,5299]])
    totals = Matrix([[1,1,1,1,0,1,0,1],[0,0,0,0,1,1,1,1]])
    if not (totals*Matrix.diag(*capacities)*V).is_zero_matrix:
        raise ValueError("not tangent")
    A,Z,T,P,R,C,Y,H = [V.row(j) for j in range(8)]
    U,W,D = P+R,A+Y,q*(A-Z)
    rates = [-D+(1+n)*(H-W), D+C-Z+d*(T-Z), (1+d)*(Z-T),
             T-U+i*(C-U), H-U+i*(C-U), (1+i)*(U-C),
             C-W+n*(H-W), (1+n)*(W-H)]
    products = [V.row(j).dot(row) for j,row in enumerate(rates)]
    if min(products)<=0:
        raise ValueError("ellipse sign failed")
    print(products)

if __name__=="__main__":
    check()
