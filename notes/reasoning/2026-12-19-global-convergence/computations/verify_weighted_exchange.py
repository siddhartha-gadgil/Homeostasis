"""Exact polynomial checks for the planar comparison in 99 and 100."""
import sympy as sp

f, O, l, j, lam, q1, q2, det = sp.symbols('f O l j lam q1 q2 det')
M = sp.Matrix([[-f*(1-l), f*j], [-O*l, -O*j]])
q = sp.Matrix([q1, q2])
d = -M.trace()
dq = M.adjugate()*q + lam*q
ddet = (lam-d)*det
b1, b2 = q1+1-det, q2+1-det


def zero(expr):
    assert sp.cancel(expr) == 0, expr


zero(dq[0]-dq[1] - ((lam-O*(l+j))*q1 + (f*(1-l-j)-lam)*q2))
zero(dq[0]-ddet - ((lam-j*(O+f))*b1+j*O-lam+f*(1-l-j)*det)
     - j*f*(1+q1-q2))
zero(dq[1]-ddet - ((lam-f*(1-l))*b2+f*(1-l)-O*l-lam+O*j*det)
     - O*l*(1+q1))

x, y, sigma, delta = sp.symbols('x y sigma delta', positive=True)
D = 1+x+y
V = x-y+sigma
subs = {f: O*sigma, l: y/D, j: x/D}
for bound, scaled in zip([O*j, f*(1-l)-O*l, O*(l+j), f*(1-l-j)],
                         [x, V-x+sigma*x, x+y, sigma]):
    zero(bound.subs(subs)*D - O*scaled)
zero(1+V+sigma-D-2*(V-x))
zero(x*y-sigma*x-x*(x-V))
zero(x*(x-V) - (V+delta)*(x-V-delta) - ((x-V-delta/2)**2+delta*V+3*delta**2/4))
print('Weighted adjugate and shifted-integrator identities verified.')
