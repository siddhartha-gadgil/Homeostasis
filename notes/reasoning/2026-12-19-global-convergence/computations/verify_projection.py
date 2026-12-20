"""Projection identities for the original binding dynamics. SymPy only."""
import sympy as sp

A, B, C, D, F, O, I, N, m = sp.symbols("A B C D F O I N m")
l, j, P, Y = sp.symbols("lambda ell P Y")
wc, wz, wt, wv = sp.symbols("wc wz wt wv")
q, c, z, t, v, a, e, f = sp.symbols("q c z t v a e f")
x = (q+c)/O
p, r, h = -x-z-t-c, -x+v-c, x-a
u, w = A*a, O*a
Kc, Kh = I+1+m, N+O+m


def field(e, f):
    # P and Y are reaction coefficients multiplying the two graph errors.
    cdot = P*e-Kc*(c-e)
    hdot = Y*f-Kh*(h-f)
    xdot = B*z-A*(a+f)-m*x
    gdot = (c-e)-O*(h-f)-m*(x-v)
    vdot = xdot-gdot
    zdot = A*(a+f)+D*t+c-e-(B+C+m)*z
    tdot = C*z-(D+F+m)*t
    pc = F*t-(c-e)-m*(p+c)
    rc = O*(h-f)-(c-e)-m*(r+c)
    projected = l*pc+(1-l)*rc
    qdot = O*xdot-projected
    energy = q*qdot+wc*c*projected+wz*z*zdot+wt*t*tdot+(wv*v+O*u)*vdot
    return projected-cdot, xdot-j*vdot-hdot, energy


E, G, V = field(e, f)
H = l*(F*t-c-m*p)+(1-l)*(q-w-m*r)
Re = H+(I+1)*c
Rf = B*z-u-m*x-j*(q+B*z-u-w-m*v)+Kh*(x-a)
Ge = -q+wc*c-wz*z+wv*v+O*u
Gf = O*(1-l-A)*q-wc*(1-l)*O*c+wz*A*z-(A+O)*(wv*v+O*u)

assert sp.expand(E-Re+(I+m+P)*e+(1-l)*O*f) == 0
assert sp.expand(G-Rf+j*e+((1-j)*(A+O)+N+m+Y)*f) == 0
assert sp.expand(V-field(0, 0)[2]-Ge*e-Gf*f) == 0
print("Both lag equations and energy correction verified.")
