"""Common quadratic form for E=1, regulator total at most one, all unit rates."""
from itertools import product
from sympy import Matrix, Rational, eye

Q = Matrix([
    [1521,627,163,511,1512,0],
    [627,632,348,488,916,0],
    [163,348,358,317,408,0],
    [511,488,317,640,892,0],
    [1512,916,408,892,2045,0],
    [0,0,0,0,0,0]])
x = Matrix([2,2,1,1,1,2])
l = Matrix([3,2,1,2,4,2])
for j in range(6):
    Q[j,5] = Q[5,j] = (2496*l[j] - (Q*x)[j])/2
def check(P):
    assert P==P.T
    for i in range(1,P.rows+1):
        assert P[:i,:i].det()>0

def block(G,H,L,M):
    a,z,t,c,h,r = [eye(6).row(j) for j in range(6)]
    f = G*r-H*(a+z+t+c+h)
    g = L*a-M*(r+c+h)
    return Matrix.vstack(-a+z+2*h-g,a-2*z+t+c,z-2*t,f-2*c,g-2*h,h+c-f)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Q)
    assert Q*x==2496*l
    for (G,M),(L,H) in product([(1,0),(0,Rational(1,6)),(0,Rational(1,2))],
                                [(0,0),(0,1),(1,0)]):
        J = block(G,H,L,M)
        P = -(Q*J+J.T*Q)
        if G==1 and L==1:
            assert P*x==0*x
            check(P[:5,:5])
        else:
            check(P)
    print("Q positive definite. Eight strict vertices and one corank-one vertex.")
