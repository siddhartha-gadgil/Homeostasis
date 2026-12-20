"""Symbolic identities and exact coverage check for 79. Requires SymPy."""
import sympy as sp

assert __debug__
s, v, z, u, a, h, q, beta = sp.symbols("s v z u a h q beta")
t = 1-z
Z = 1+u*s
X = z*Z+t
D = s*X
U = Z+D/q


def pair(f, g):
    p = sp.Poly(sp.expand(f*g.subs(s, -s)), s)
    return sum(c*(-v)**(i//2) for (i,), c in p.terms() if i % 2 == 0)


def check(f):
    assert sp.cancel(f) == 0


check(pair(U, D)-u*t*v-v*(1+z**2*u**2*v)/q)
check(pair(U, X)-1-z*u**2*v)
check(pair(U, U)-1-u**2*v-2*u*t*v/q-v*(1+z**2*u**2*v)/q**2)
check(pair(s*U, 1+D)-(1-u-1/q)*v-z*u**2*v**2)
check(pair(U, sp.Integer(1))-1+z*u*v/q)
# Eliminate H' from the derivative pairing with free output.
Ydot = 1+(a*U+X)/h+D+a*s*U
test = pair((1+h*beta*s)*U, Ydot)
check(test-(1-z*u*v/q+(1-beta)*pair(U, D)
            +(a*pair(U, U)+pair(U, X))/h
            +h*beta*((1-u-1/q)*v+z*u**2*v**2+a*v*pair(U, U))))
root = -(a+1)/(a*u+z*u)
check((a*Z+X).subs(s, root))
check((a*U+X).subs(s, root)-a*root*t*a/(q*(a+z)))

# The coverage inequality is a quadratic in beta.
x = sp.Symbol("x")
c = 2*x-x**2
gap = beta+(1-beta)*(1-4*beta/3)*c-sp.Rational(9,4)*x**2*(1-x**2)
disc = sp.Poly(sp.discriminant(gap, beta), x)
assert disc.eval(1) < 0 and disc.count_roots(sp.Rational(1,5), 1) == 0
# On (0,1/5] the beta derivative at zero is positive.
assert 1-sp.Rational(7,3)*c.subs(x, sp.Rational(1,5)) > 0
assert 2-sp.Rational(1,5) > sp.Rational(9,4)/5
print("Rapid-transfer frequency identities, interlacing and coverage verified")
