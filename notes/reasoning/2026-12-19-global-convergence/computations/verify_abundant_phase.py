"""Exact frequency sign in note 126. Requires SymPy and assertions."""
import sympy as sp

assert __debug__
s, f, j, d, N, m, x, y, z, w = sp.symbols("s f j d N m x y z w")
K = 1+N
B = s*s+d*s+j
P = B+f*(s+d)
Q = (1+s)*P+f*j
assert sp.expand(Q-((s+1+f)*B+f*(s+d))) == 0

# w is imaginary. Divide the real part by |w|^2 and put x=|w|^2.
raw = sp.expand(((K+s)*B*s).subs(s, m+w)*(-w)*Q.subs(s, m-w))
V = sum(raw.coeff(w, 2*i)*(-1)**i*x**(i-1) for i in range(1, 5))
base = (K*j*(d*f+f*j+j)
        + (K*(d*d-2*j)+f*(N*(d*d-2*j)-j)+j*j)*x
        + (d*d-2*j+f*N+K)*x*x+x**3)
assert sp.expand(V.subs(m,0)-base) == 0
extra = sp.Poly((V-base).subs({d:2*y+z, j:y*y}), f,y,z,N,x,m)
assert all(c > 0 for c in extra.coeffs())
print(len(extra.terms()), "positive growth terms")

# The lower bound at d=2 sqrt(j), K=1; x is now rescaled frequency.
test = base.subs({d:2*y,j:y*y,N:0,x:x*y*y})
T = x*x+(2-f)*x+f+1
A = x+2*x*x+x**3
assert sp.cancel(test/y**4-(y*y*A+T+2*f/y)) == 0
poly = sp.Poly((T**3+27*f*f*A).subs(f,78),x)
assert poly.eval(0)>0 and poly.count_roots(0, sp.oo)==0
print("Lower bound and sextic positivity verified")
