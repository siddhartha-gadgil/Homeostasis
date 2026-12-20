"""Exact algebra for the limiting system in note 96."""
from sympy import Matrix, symbols, expand, cancel

s,w,q,J,g,v,L,t = symbols("s w q J g v L t")
A = Matrix([[-s,0,J],[-q,-w,J],[-g,-v,-L]])
assert expand(A.charpoly(t).as_expr() -
              ((t+s)*(t+w)*(t+L)+J*g*(t+w)+J*v*(t+s-q))) == 0
A2 = Matrix([[-s-w,J,-J],[-v,-s-L,0],[g,-q,-w-L]])
x,y,c,u,z,h = symbols("x y c u z h")
B = Matrix([[x,u],[y,z],[c,h]])
areas = lambda M: Matrix([M[[i,j],:].det() for i,j in [(0,1),(0,2),(1,2)]])
assert (areas(B+t*A*B).diff(t).subs(t,0)-A2*areas(B)).applyfunc(expand).is_zero_matrix

X,U,C,Q,I,b,Z0,R0,C0,lam,q0 = symbols("X U C Q I b Z0 R0 C0 lam q0")
p0=1-Q*(Z0+C0)
p=p0-Q*(X+C)
r=R0-U-C
dc=b*(p*r-p0*R0)-(I+J)*C
dx=J*C-s*X
du=J*C-lam*(Z0+X)*U-(q0-lam*(R0+C0))*X
P=-X-C
D=I+b*Q*R0
assert expand(b*p*(-U-C)-((s-I)*X-D*P+dx+dc)) == 0
assert cancel((D*p0+Q*(s-I)*X-Q*s*(Z0+X)-I*(1-Q*(Z0+X))
               -Q*(b*p0*R0-(I+J)*C0)-Q*(J*C0-s*Z0))) == 0
d=s-q0+lam*(R0+C0)
assert expand((lam*Z0+d+lam*(X-U))*X*U-(X-U)*(dx-du)
              -lam*Z0*U**2-d*X**2) == 0
print("Area, characteristic polynomial, transfer and output identities verified.")
