"""Two admissible states obstructing a constant area norm with affine log scaling."""
from itertools import combinations
from sympy import Matrix, Rational as Q, eye, zeros

def check():
    amounts = Matrix(list(map(Q, "0.1 0.01 0.1 0.1 100 0.01 100 100".split())))
    q,d,i,n = Q(1,100),Q(1,1000),1,10
    y0,v = Q(1,200),Q(31,20)
    u = v*Q(400,3)
    w = 3*u/2
    tau = (1-y0)/(u*v)

    def sample(j):
        A,P,Y = 1+j*u,1+j*w,y0+j*v
        H = 1-j*(u+w)/1000
        R = 3-Y-H
        x = amounts.multiply_elementwise(Matrix([A,1,1,P,R,1,Y,H]))
        assert min(x)>0
        a,z,t,p,r,c,y,h = x
        assert a+z+t+p+c+h==Q('100.32') and r+c+y+h==Q('300.01')
        U,V,D = P*R,A*Y,q*(A-1)
        field = Matrix([-D+(1+n)*(H-V),D,0,1+i-(1+i)*U,
                        H+i-(1+i)*U,(1+i)*(U-1),1+n*H-(1+n)*V,(1+n)*(V-H)])
        da,dz,dt,dc,dh,dr = [eye(6).row(k) for k in range(6)]
        dp,dy = -da-dz-dt-dc-dh,-dr-dc-dh
        dA,dZ,dT,dP,dR,dC,dY,dH = [dx/b for dx,b in zip(
            [da,dz,dt,dp,dr,dc,dy,dh],amounts)]
        dD,dU,dV = q*(dA-dZ),R*dP+P*dR,Y*dA+A*dY
        jac = Matrix.vstack(-dD+(1+n)*(dH-dV),dD+dC-dZ+d*(dT-dZ),
            (1+d)*(dZ-dT),(1+i)*(dU-dC),(1+n)*(dV-dH),dH+i*dC-(1+i)*dU)
        return x,field,jac
    hi,lo = sample(1),sample(-tau)
    mean = lambda a,b: (tau*a+b)/(1+tau)
    assert mean(hi[1],lo[1])==zeros(8,1)
    assert mean(hi[0][0]*hi[1][0],lo[0][0]*lo[1][0])<0
    J = mean(hi[2],lo[2])
    pairs = list(combinations(range(6),2))
    def entry(k,l):
        a,b=pairs[k]
        c,d=pairs[l]
        return (J[a,c]*int(b==d)-J[b,c]*int(a==d)
                +J[b,d]*int(a==c)-J[a,d]*int(b==c))
    compound=Matrix(15,15,entry)
    assert (-compound).det()<0
    assert (eye(15)-compound).det()>0
    print("Both totals, mean drift, quadratic drift and positive area eigenvalue verified.")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
