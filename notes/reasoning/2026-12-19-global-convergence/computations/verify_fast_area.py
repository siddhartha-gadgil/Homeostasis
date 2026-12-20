"""Check the coordinate equations and scalar margins of 62 with SymPy."""
import sympy as sp

A,B,C,D,F,b,I,J,k,N,O,m,E,R = sp.symbols('A B C D F b I J k N O m E R')
P,g,h,X,Z,c = state = sp.symbols('P g h X Z c')
a,z,t,p,r,y = X-h,Z-X,E-P-Z,P-c,R-g-c,g-h
da = B*z-A*a-k*a*y+(N+O)*h-m*a
dz = A*a+D*t+J*c-(B+C+m)*z+m*E
dh = k*a*y-(N+O+m)*h
dc = b*p*r-(I+J+m)*c
field = sp.Matrix([F*t-J*c-m*P,J*c-O*h-m*g,dh,dh+da,dh+da+dz,dc])
jac = field.jacobian(state)+m*sp.eye(6)
u,v,d = k*y,k*a,I+J+b*(r+p)
L0 = sp.diag(-F,0)
L1 = sp.Matrix([[0,0,-F,-J],[-O,0,0,J]])
Q = sp.Matrix([[-u-N-O-v,u,0,0],[A,-A-B,B,0],[0,C,-C-D,0],[0,0,0,-d]])
H = sp.zeros(4)
H[2,3] = J
U = sp.Matrix([[0,v],[0,0],[-D,0],[b*r,-b*p]])
assert (jac-L0.row_join(L1).col_join(U.row_join(Q+H))).expand() == sp.zeros(6)
weights = sp.Matrix([1,1,1-D/(2*(C+D)),1])
assert sp.simplify(Q*weights+sp.Matrix([N+O+v,B*D/(2*(C+D)),D/2,d])) == sp.zeros(4,1)
M = sp.Matrix(4,2,sp.symbols('x:8'))
L = L0+L1*M
change = sp.eye(2).col_join(M).row_join(sp.zeros(2,4).col_join(sp.eye(4)))
deriv = sp.zeros(6)
deriv[2:,:2] = (Q+H)*M+U-M*L
target = L.row_join(L1).col_join(sp.zeros(4,2).row_join(Q+H-M*L1))
assert (jac*change-deriv-change*target).expand() == sp.zeros(6)
ell = 2000
assert 44 < ell and 4*19 < ell-46 and 2*4*70 < ell-46 and 10 < ell-20
print('Full Jacobian, fast weights, moving graph, triangular blocks and margins verified')
