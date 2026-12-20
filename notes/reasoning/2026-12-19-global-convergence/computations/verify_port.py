"""Exact check of the clamped total-output port in the closed model."""
from sympy import Rational as Q, eye, Matrix, I, cancel, re, im, Symbol

def port(params):
    a,z,t,p,r,c,y,h,q,d,i,n=map(Q,params)
    A,Z,T,C,H,signal=[eye(6).row(j) for j in range(6)]
    R=(-signal-c*C)/r
    Y=(signal-h*H)/y
    P=-(a*A+z*Z+t*T+c*C+h*H)/p
    V=A+Y
    U=P+R
    D=q*(A-Z)
    M=Matrix.vstack((-D+(1+n)*(H-V))/a,(D+C-Z+d*(T-Z))/z,
                    (1+d)*(Z-T)/t,(1+i)*(U-C)/c,(1+n)*(V-H)/h)
    J,B=M[:,:5],M[:,5]
    out=(H-C)[:,:5]
    s=Symbol("s")
    return cancel((out*(s*eye(5)-J).inv()*B)[0])

def check():
    G=port([".1",".1",10,".1",".1",".1",10,".1",10,".1",".1",".1"])
    s=Symbol("s")
    print(G)
    low=G.subs(s,0)
    mid=G.subs(s,I).expand()
    print(low,mid,float(low),complex(mid))
    assert low>0 and re(mid)<-low
    num,den=[part.as_poly(s) for part in G.as_numer_denom()]
    assert den.degree()==num.degree()+1 and num.LC()/den.LC()==Q(1111,10)
    return G
if __name__=="__main__":
    check()


def check_shift():
    G = port([".01", ".1", 1, ".1", 1000, ".0001", 10, 10000,
              1, ".001", 1000, ".1"])
    value = G.subs(Symbol("s"), 2*I).expand()
    assert re(value) < -Q(2,1000) and im(value) < -Q(14,1000)


if __name__ == "__main__":
    check_shift()
