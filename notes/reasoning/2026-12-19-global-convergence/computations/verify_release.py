"""Exact scalar reductions for the release comparison in 85."""
import sympy as sp

assert __debug__
t, u, x, y, n = sp.symbols("t u x y n", positive=True)
a, b = sp.exp(-x), sp.exp(-y)
margin = a + sp.Rational(4,3)*(1-a-x*(b-a)/(x-y)) - (1-b)
diff = 3*sp.exp(t)*margin.subs({x:t+u,y:t-u}) - (
    sp.exp(t)+sp.exp(u)+sp.exp(-u)-2*t*(sp.exp(u)-sp.exp(-u))/u)
assert sp.simplify(diff) == 0
func = sp.log(4*sp.sinh(u)/u)-1-u*sp.coth(u)/2
num = u*sp.sinh(2*u)-2*sp.cosh(2*u)+2+2*u**2
assert sp.simplify(sp.expand_trig(4*u*sp.sinh(u)**2*sp.diff(func,u)-num)) == 0
assert sp.expand(num.series(u,0,6).removeO()) == 0
# Coefficient at u^(2n), n >= 3.
assert sp.simplify(2**(2*n-1)/sp.gamma(2*n)-2*2**(2*n)/sp.gamma(2*n+1)
                   -(n-2)*2**(2*n)/sp.gamma(2*n+1)) == 0
print("Step response, hyperbolic inequality and coefficient identity verified")
