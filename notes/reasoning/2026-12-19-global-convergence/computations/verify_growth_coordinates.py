"""Algebraic identities for notes 21 and 24–26. Requires SymPy.

These checks concern exact equations, not the compactness, stability
or averaging arguments in the proofs.
"""
from sympy import Matrix, cancel, symbols


def check_balances():
    a,z,t,p,r,c,y,h,d,i,n,q,m = symbols('a z t p r c y h d i n q m')
    A,Z,T,P,R,C,Y,H = symbols('A Z T P R C Y H')
    g = 1-m*(y+h)
    b = q+m*(a+h)
    F = 1+m*(p+c)
    k = n+g+m*h
    E, L = a+z+t+p+c+h, r+c+y+h
    x, ell = z*Z+t*T+p*P+c*C, z+t+p+c
    # Derivatives of actual amounts, in units of the transfer flux.
    da = b*Z-q*A+(n+g)*H-k*A*Y-m*a*A
    dz = q*A+d*T+C-(b+d+F+m*t)*Z+m*(E-z*Z)
    dt = (d+F+m*t)*(Z-T)
    dp = F*T+i*C-(1+i+m*c)*P*R-m*p*P
    dr = g*H+i*C-(1+i+m*c)*P*R+m*(L-r*R)
    dc = (1+i+m*c)*(P*R-C)
    dy = C+n*H-k*A*Y-m*y*Y
    dh = k*(A*Y-H)
    # Use both totals.
    def zero(expr):
        val = cancel(expr.subs({H:(E-x-a*A)/h,
                                R:(L-y*Y-c*C-E+x+a*A)/r}))
        assert val == 0, val

    D = q*(A-1)-b*(Z-1)-m*(x-ell)
    zero(dz+dt+dp+dc-D)
    zero(da+dh+D)
    zero(dr+dc+dy+dh)
    zero(da-dy-((1-m*y)*(H-1)-(C-1)-D+m*y*(Y-1)))
    tau = d/(d+F)
    alpha = F*(d+F+m*t)/(b*(d+F))
    gamma = (q+m*a)*alpha
    L0 = (1-tau)*t+p+c+y
    zero(dy-da-dz-tau*dt+alpha*D-gamma*(A-H)
         -m*(L0*H-(1-tau)*t*T-p*P-c*C-y*Y))
    B = (1+i+m*c)*P*R-(i+m*c)*C
    zero(dp+B-T-m*((p+c)*T-p*P-c*C))
    zero(dr+B-1-g*(H-1)+m*(r*(R-1)+c*(C-1)))
    zero(dc-B+C)
    zero(dt-(1+d)*(Z-T)-m*(p+c+t)*(Z-T))
    zero(dp-T-i*C+(1+i)*P*R-m*((p+c)*T-p*P-c*P*R))
    zero(dc-(1+i)*(P*R-C)-m*c*(P*R-C))


def check_exchange():
    B,C,D,F,s1,s0 = symbols("B C D F s1 s0")
    U1,U2,U4,U6 = symbols("U1 U2 U4 U6")
    # Shifted derivatives include the dilution term on the left.
    delta = B*(D+F)/(C*F)
    V = (F*U1+D*U2)/(D+F)
    Z = s0+U4+delta*U6-U1-delta*V
    d1,d2 = C*Z-D*(U1-U2), F*(U1-U2)
    assert cancel(delta*(F*d1+D*d2)/(D+F)-B*Z) == 0
    W = U2+F*(U1-U2)/s1
    s2 = C+B+D+F-s1
    err = d2+F*(d1-d2)/s1-s2*((s0+U4+delta*U6)/(1+delta)-W)
    char = s1*s2-C*F-B*(D+F)
    assert cancel(s1*err-char*(U2-(s0+U4+delta*U6)/(1+delta))) == 0


def check_lag():
    z,t,p,c,d,i = symbols("z t p c d i")
    ell = z+t+p+c
    u,v = t/(1+d), c/(1+i)
    K = z*(u+p+c)+t*(p+c)+p*v
    C = -K/ell**2
    P,T,Z = C+v/ell, C+(p+c)/ell, C+(p+c+u)/ell
    assert cancel(z*Z+t*T+p*P+c*C) == 0
    rhs = Matrix([1+C-Z+d*(T-Z), (1+d)*(Z-T),
                  T+i*C-(1+i)*P, (1+i)*(P-C)])
    assert all(cancel(e) == 0 for e in (rhs-Matrix([z,t,p,c])/ell))


if __name__ == '__main__':
    check_balances()
    check_exchange()
    check_lag()
    print('Growth balances, exchange transformation and lag identities verified.')
