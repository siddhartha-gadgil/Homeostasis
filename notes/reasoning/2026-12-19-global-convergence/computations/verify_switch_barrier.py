"""Check the limiting barriers, transfer projection and c=0 sign in 81."""
import sympy as sp

assert __debug__
A,B,C,D,F,O,m,E,R = sp.symbols("A B C D F O m E R", positive=True)
a,z,t,h,y = sp.symbols("a z t h y", nonnegative=True)
u = F*t-O*h-B*z-m*y
v = m*h-B*z
tp = C*z-(D+F+m)*t
j = sp.Symbol("j")
zp = A*a+D*t+j-(B+C+m)*z+m*E
loss = (D+F)*(1+B/F)
gap = B*(loss-B)+B*O-(B+F)*C
# u' after discarding -m y' and using h' >= Bz-mh.
up = F*tp-O*(B*z-m*h)-B*zp.subs(j,F*t)
assert sp.cancel(up+gap*z+(loss+m)*u+loss*O*h
                 +(loss+m)*m*y+B*(A*a+m*E)) == 0
# v' after using h' <= 0.
vp = -B*zp.subs(j,O*h+m*R)
assert sp.expand(vp+(B+C)*v+(B*O-m*(C-B))*h
                 +B*(A*a+D*t+m*(R-h)+m*(E-z-h))) == 0
assert sp.expand(u-v-(F*t-O*h-m*R)).subs(R,h+y).expand() == 0
# A nonzero limiting equilibrium has free ADP-bound sensor.
assert sp.cancel(B*(D+F+m)*(O+m)-m*C*F
                 -m*F*gap/(B+F)-B*(O*(D+F)+m**2+m*(O+F)*B/(B+F))) == 0
I,J,sigma = sp.symbols("I J sigma", positive=True)
K = I+J+m
L = sp.Matrix([[-sigma,I+m],[sigma,-K]])
assert (sp.Matrix([[1,1-J/(2*K)]])*L-
        sp.Matrix([[-J*sigma/(2*K),-J/2]])).applyfunc(sp.cancel).is_zero_matrix
print("Both face barriers, switching difference, equilibrium and weighted loss verified")

from verify_large_limits import check, variables
z,q,u,a,c,d,h,m = variables
s = m+sp.I
G,Z,L = 1+h*s,1+u*s,q+a*s
B = (1+z*s)*Z+d*u*s
K = B*L+q*a*s*Z
check("zero transfer residence, y fixed", K*G-(L*G-q*h*s), K*(G-1))
