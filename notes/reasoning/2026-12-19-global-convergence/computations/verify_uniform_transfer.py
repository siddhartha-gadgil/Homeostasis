"""Symbolic identities for 78. Run with SymPy and assertions enabled."""
import sympy as sp

assert __debug__
A, B, C, D, F, N, O = sp.symbols("A B C D F N O", positive=True)
b, J, I, m, scale = sp.symbols("b J I m scale", positive=True)
p, r, c, p0, r0, c0, X, X0, u, u0 = sp.symbols("p r c p0 r0 c0 X X0 u u0")
dp, dr = -(X-X0)-(c-c0), -(u-u0)-(c-c0)
diff = (p0+dp)*(r0+dr)-p0*r0
assert sp.expand(diff-((r0+dr)*dp+p0*dr)) == 0
assert sp.cancel((J/scale)*b*(p+r)/(I+J+m) -
                 J*c0*(p+r)/(scale*p0*r0)).subs(b, (I+J+m)*c0/(p0*r0)).simplify() == 0

# Symmetrize the open sensor subsystem with input -h' into a.
M = sp.Matrix([[-A,B,0],[A,-B-C,D],[0,C,-D-F]])
P = sp.diag(1, B/A, B*D/(A*C))
assert P*M == M.T*P
assert (-P*M).det().simplify() == B**2*D*F/A
assert (-M.inv())[0,1].simplify() == B*(D+F)/(A*C*F)

# The output-side storage with derivatives taken along u'=-O H.
y, ys, h, K = sp.symbols("y ys h K", positive=True)
yp = sp.Symbol("yp")
v = y+h
W = (v*sp.log(y/v)+h - K/O*((v-ys)/ys-sp.log(v/ys)))
# Derivative of v log(y/v)+h is h*y'/y + v'*log(y/v).
dW = sp.diff(W,y)*yp + sp.diff(W,h)*(-O*h-yp)
da = K*(1/y-1/ys)+N*h/y-yp/y
target = (K/(y*v)+N/y)*h**2-O*h*sp.log(y/v)
assert sp.simplify(da*h+dW-target) == 0
print("Transfer differences, sensor symmetrization and output identity verified")

# Check the zero-amplitude limit separately.
H, U, Y, aa = sp.symbols("H U Y aa", real=True)
Ydot = N*H-K*Y/ys-ys*aa
Hdot = -O*H-Ydot
energy_dot = H*Hdot/ys-K*U*H/ys**2
residual = aa*H-energy_dot-((N+O)/ys+K/ys**2)*H**2
assert sp.expand(residual.subs(U, Y+H)) == 0

# Pull the verified area system through a constant change of coordinates.
from verify_slow_transfer import M as jac, L, g, v as bp, T, V, W, S, Y as wedge
from verify_slow_transfer import H as sensor, e, ez, a, O, J, m
sigma = sp.Symbol("sigma", positive=True)
scaling = sp.diag(1, sigma, 1, 1, 1, 1)
jac = scaling*jac*scaling.inv()
areas = jac*wedge+wedge*jac.T
flux, g, bp = J/sigma, g*sigma, bp*sigma
expected = -(m+L)*S+O*W[3]-g*sum(V)
assert sp.expand(areas[0,1]-expected) == 0
expected = (sensor-m*sp.eye(4))*V+flux*W-O*T[3,:].T+flux*ez*S
assert (areas[0,2:].T-expected).expand() == sp.zeros(4,1)
expected = (sensor-L*sp.eye(4))*W-g*T.T*sp.ones(4,1)-bp*V-a*e*S
assert (areas[1,2:].T-expected).expand() == sp.zeros(4,1)
expected = sensor*T+T*sensor.T+a*(e*V.T-V*e.T)+flux*(ez*W.T-W*ez.T)
assert (areas[2:,2:]-expected).expand() == sp.zeros(4)
print("Zero-amplitude identity and all 15 scaled area equations verified")
