"""An exact obstruction to the three-vertex quadratic test, not to convergence."""
from sympy import Rational as Q, Matrix, eye

def check(values,m):
    a,z,t,p,r,c,y,h,A,D,I,N,O = map(Q,values)
    J = ((O+m)*h+m*y)/c
    F = ((J+m)*c+m*p)/t
    B = ((A+m)*a+m*h)/z
    C = (D+F+m)*t/z
    b = (I+J+m)*c/(p*r)
    k = (N+O+m)*h/(a*y)
    regulator = r+c+y+h
    # Error matrix at r(t)=regulator, y(t)=0 using G=bp*, M=ka*.
    da,dz,dt,dc,dh,dr = [eye(6).row(i) for i in range(6)]
    f = b*(p*dr-regulator*(da+dz+dt+dc+dh))
    g = -k*a*(dr+dc+dh)
    mat = Matrix.vstack(-A*da+B*dz+(N+O)*dh-g,
        A*da-(B+C)*dz+D*dt+J*dc,C*dz-(D+F)*dt,
        f-(I+J)*dc,g-(N+O)*dh,O*dh+I*dc-f)-m*eye(6)
    u = mat.charpoly().all_coeffs()
    H = Matrix(5,5,lambda i,j:u[2*j-i+1] if 0<=2*j-i+1<=6 else 0)
    assert H.det()<0
    print("m =",m,"fifth Hurwitz minor",H.det())

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check("0.01 0.01 1 0.1 1 0.01 100 100 10 100 0.1 0.01 100".split(),1)
    check("0.1 0.01 0.1 0.1 100 0.01 100 100 0.1 0.01 100 0.1 0.01".split(),0)
