"""Algebra supporting 123, including the singular removal limit."""
import sympy as s
from verify_uniform_transfer import A, B, C, D, F, M

assert __debug__
assert s.cancel((-M.inv())[0, 0] - 1/A - B*(1+D/F)/(A*C)) == 0

# Write dH as h and use v=y+h. Avoid dividing by beta.
y, y0, h, a0, beta = s.symbols("y y0 h a0 beta", positive=True)
yp = s.Symbol("yp")
v = y+h
energy = beta*(v*s.log(v/y)+y-v)+a0*y0*((v-y0)/y0-s.log(v/y0))
derivative = s.diff(energy, y)*yp+s.diff(energy, h)*(-h-yp)
da = ((1-beta)*h-a0*(y-y0)-beta*yp)/y
diss = (a0*y0/(y*v)+(1-beta)/y)*h**2+beta*h*s.log(v/y)
assert s.simplify(da*h-derivative-diss) == 0
H, U, a1 = s.symbols("H U a1")
beta_hp = -H + a0*(U-H)+y0*a1
assert s.expand(y0*a1*H-H*beta_hp+a0*U*H-(1+a0)*H**2) == 0

# Path generator in order h,a,z,t. Columns sum to zero except exit F.
K, a, ymax = s.symbols("K a ymax", positive=True)
L = s.diag(0, M)
L[:2,:2] += K*s.Matrix([[-1-a, y], [1+a, -y]])
assert (s.ones(1,4)*L).expand() == s.Matrix([[0,0,0,-F]])
az = (1+ymax)/A
zt = (1+B*az)/C
wt = (1+D*zt)/F
weights = s.Matrix([[wt+zt+az+1/K, wt+zt+az, wt+zt, wt]])
assert (weights*L-s.Matrix([[-1-a,-1+y-ymax,-1,-1]])).expand() == s.zeros(1,4)
# Backward differences include the value at t relative to the zero sink.
diff = s.eye(4)
for i in range(3):
    diff[i,i+1] = -1
gradient = (diff*L.T*diff.inv()).expand()
assert all(gradient[i,j].is_nonnegative for i in range(4) for j in range(4) if i != j)
print("Singular energy identity, linear limit, path drift and adjoint cone verified")
