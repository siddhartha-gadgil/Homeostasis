"""Exact checks of the two-stage limiting transfer and signs in 72-73."""
import sympy as sp

s,a,z,t,h,g,q,d,l,tau,eta = sp.symbols("s a z t h g q d l tau eta", positive=True)
P = 1+l*s+l*tau*s**2
W = l*(1+tau*s)
assert sp.expand(s*W+1-P)==0
T = t*s+d+g
B0 = z*s+g+d*t*s/T
B,P0 = sp.symbols('B P0')
D = 1/(a*s+q-q*q/(q+B))
L = D*q/(q+B)
U = L-h*D*s*P0
Z = (q*U+1)/(q+B)
assert sp.factor(a*s*U-q*(Z-U)+h*s*P0)==0
assert sp.factor((q+B)*Z-q*U-1)==0
Z = sp.Symbol("Z")
T1 = (d+g)*Z/T
assert sp.factor((B0-z*s-g)*Z-d*(Z-T1))==0
assert sp.factor(t*s*T1-(d+g)*(Z-T1))==0

j = sp.I
b,k,x,r,v,e,f = sp.symbols('b k x r v e f',real=True)
p = 1-k+j*l
w = l+j*k
M = l*l-k+k*k
X = (1+j*h*(b+r-j*v))*p-(e-j*f)
Q = h*p+w
abs2 = (1-k)**2+l*l
assert sp.expand(p*w.conjugate()-l-j*M)==0
assert sp.expand(sp.re(X*Q.conjugate())-(
    (1+h*v)*(h*abs2+l)-h*(b+r)*M-e*(h*(1-k)+l)+f*(h*l+k)))==0
assert sp.expand(sp.im(X*Q.conjugate())-(
    (1+h*v)*M+h*(b+r)*(h*abs2+l)+e*(h*l+k)+f*(h*(1-k)+l)))==0
assert sp.expand(l*l*abs2-l*l-k*k-((l*l-2*k)*l*l+(l*l-1)*k*k))==0
assert sp.expand(8*(abs2-(k-1)/8)-7*M-((k-3)**2+l*l-4*k))==0
# Real part of a cascade of two normalized first-order filters >= -1/8.
u,v = sp.symbols("u v",real=True)
assert sp.expand((1+u*u)*(1+v*v)+8*(1-u*v)-(u-v)**2-(u*v-3)**2)==0
print("Transfer identities, real and imaginary parts, cascade and lag bounds checked")
