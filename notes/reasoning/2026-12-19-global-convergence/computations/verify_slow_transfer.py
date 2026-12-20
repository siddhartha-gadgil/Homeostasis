"""Check the variational and area equations of 69 using SymPy."""
import sympy as sp

A,B,C,D,F,N,O,b,I,J,m,E,R = sp.symbols("A B C D F N O b I J m E R")
u,c,a,z,t,h = sp.symbols("u c a z t h")
X = sp.Matrix([a,z,t,h])
p = E-c-sum(X)
r = R-u-c
y = u-h
field = sp.Matrix([
    J*c-O*h-m*u,
    b*p*r-(I+J+m)*c,
    B*z-A*a-a*y+(N+O)*h-m*a,
    A*a+D*t+J*c-(B+C+m)*z+m*E,
    C*z-(D+F+m)*t,
    a*y-(N+O+m)*h,
])
L0 = sp.Matrix([[-A-y,B,0,N+O],[A,-B-C,D,0],[0,C,-D-F,0],[y,0,0,-N-O]])
ea, ez, et, eh = [sp.eye(4)[:,i] for i in range(4)]
e = eh-ea
assert L0*eh == -(N+O)*e
H = L0-m*sp.eye(4)-a*e*eh.T
g, v = b*r, b*p
L = I+J+m+g+v
M = field.jacobian([u,c,*X])
assert (M[2:,2:]-H).expand() == sp.zeros(4)
# Arbitrary antisymmetric area, without imposing decomposability.
Y = sp.zeros(6)
for i in range(6):
    for j in range(i+1,6):
        Y[i,j] = sp.Symbol(f"x{i}{j}")
        Y[j,i] = -Y[i,j]
S, V, W, T = Y[0,1], Y[0,2:].T, Y[1,2:].T, Y[2:,2:]
def wedge(x,y):
    return x*y.T-y*x.T
actual = M*Y+Y*M.T
s1 = -(m+L)*S+O*W[3]-g*sum(V)
v1 = (H-m*sp.eye(4))*V+J*W-O*T[3,:].T+J*ez*S
w1 = (H-L*sp.eye(4))*W-g*T.T*sp.ones(4,1)-v*V-a*e*S
t1 = H*T+T*H.T+a*wedge(e,V)+J*wedge(ez,W)
assert sp.expand(actual[0,1]-s1) == 0
assert (actual[0,2:].T-v1).expand() == sp.zeros(4,1)
assert (actual[1,2:].T-w1).expand() == sp.zeros(4,1)
assert (actual[2:,2:]-t1).expand() == sp.zeros(4)
print("All 15 area equations and the frozen response identity verified")
