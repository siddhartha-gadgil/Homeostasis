"""Check the changes of variables, gains and identities in 71."""
import sympy as sp

A,B,C,D,F,N,O,b,I,J,m,E = sp.symbols('A B C D F N O b I J m E')
a,z,t,h,p,r,y,c = sp.symbols('a z t h p r y c')
M = sp.Matrix([[-A,B,0],[A,-B-C,D],[0,C,-D-F]])
e = sp.Matrix([0,1,0])
d = sp.Matrix([A,-A,0])
x = sp.Matrix([a+h,z,t])
u = y+h
ad = B*z-A*a-a*y+(N+O)*h-m*a
zd = A*a+D*t+J*c-(B+C+m)*z+m*E
td = C*z-(D+F+m)*t
hd = a*y-(N+O+m)*h
yd = J*c+N*h-a*y-m*y
cd = b*p*r-(I+J+m)*c
lhs = sp.Matrix([ad+hd,zd,td])-e*(yd+hd)
rhs = (M-m*sp.eye(3))*(x-e*u)+(d+O*e)*h+M*e*u+e*m*E
assert (lhs-rhs).expand()==sp.zeros(3,1)
x0 = (m*sp.eye(3)-M).inv()*e
assert sp.cancel(1-m*sum(x0)-F*x0[2])==0
U,H,C1,da,dp = sp.symbols("U H C1 da dp")
star = {a:a-da, p:p-dp, h:h-H, c:c-C1, y:y-U+H, r:r+U+C1}
def delta(expr):
    return (expr-expr.subs(star,simultaneous=True)).expand()
ac,pc = a-da,p-dp
Lh,Lc = ac+N+O+m,b*pc+I+J+m
assert sp.expand(delta(cd)+Lc*C1+b*pc*U-b*r*dp)==0
assert sp.expand(delta(hd)+Lh*H-ac*U-y*da)==0
assert sp.expand(delta(hd+yd)+m*U-J*C1+O*H)==0
for w,g,f in [(ac,O,N+m),(b*pc,J,I+m)]:
    assert sp.expand((w+g+f)**2-4*w*g-(w-g)**2-f*(2*w+2*g+f))==0
print('Flux cancellation, free sensor baseline, product identities and gain bounds verified')
