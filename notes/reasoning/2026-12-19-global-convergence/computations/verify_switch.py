"""Validated switching calculation for the closed secant equations. Requires python-flint."""
from flint import arb_mat, ctx, fmpq as Q, fmpq_mat

def generator(v):
    a,z,t,p,c,h,q,d,i,n = map(Q, ["1/100","1","100","1/100","10","10",
                                    "1/100","10","100","1/100"])
    A,Z,T,R,C,H = (fmpq_mat([[int(j==k) for j in range(6)]]) for k in range(6))
    P = -(a*A+z*Z+t*T+c*C+h*H)/p
    Y = -c*C-h*H-R
    V = A+v*Y
    U = P+R
    D = q*(A-Z)
    rows = [(-D+(1+n)*(H-V))/a, (D+C-Z+d*(T-Z))/z, (1+d)*(Z-T)/t,
            H-U+i*(C-U), (1+i)*(U-C)/c, (1+n)*(V-H)/h]
    return fmpq_mat([row.entries() for row in rows])

def check():
    ctx.prec = 256
    M = arb_mat(generator(Q(1,1000))*1000).exp()*arb_mat(generator(1000)*3).exp()
    tr = sum(M[j,j] for j in range(6))
    print(tr)
    if not abs(tr)>39:
        raise ArithmeticError("trace bound failed")

if __name__ == "__main__":
    check()
