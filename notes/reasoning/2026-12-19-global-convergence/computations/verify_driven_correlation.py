"""Driven linear response on the two sides of rapid nucleotide equilibration."""
from sympy import I as s, Rational, cancel, conjugate, re, symbols, Poly

a, h, y, e, b, c = symbols("a h y e b c", positive=True)
H = 1 + s*(a+y)
A = 1 + s*y*(1+e*s)
Y = (1+e*s)*H-A
Z = a*A+h*H
U = y*Y+h*H
C = A+s*Z
assert (C-H-s*U).expand() == 0
terms = Poly(re((Z+c*C)*conjugate(U+c*C)).expand(), c)
for power, correction in [(0, -h**2*y**2), (1, e*h*y), (2, -h**2)]:
    # Complete the squares before testing the remaining coefficients.
    x = terms.nth(power)+correction
    if power == 1:
        x -= a*(1-e*y)**2
    if power == 2:
        x -= (1+a**2)*(1-e*y)**2
    poly = Poly(x.expand().subs(h, e+b).expand(), a,b,e,y)
    assert all(k >= 0 for k in poly.coeffs())
print("Rapid nucleotide sign checked.")

a=z=h=d=n=c=Rational(1,16)
q=1
t=16
y=Rational(1,4)
Z0=1+t*s/(1+d)
G=Z0+z*s*Z0+d*t*s/(1+d)
H0=1+h*s/(1+n)+(1+h*s)/(y*s)
M=q+a*s-q**2*Z0/(G+q*Z0)
H=cancel((q*Z0/(G+q*Z0)+M/(y*s))/(M*H0+h*s))
A=cancel(H0*H-1/(y*s))
T=cancel((1+q*A)/(G+q*Z0))
Z=cancel(T*Z0)
Y=cancel((1-H-h*s*H)/(y*s))
X=a*A+z*Z+t*T+h*H
U=y*Y+h*H
assert all(cancel(r)==0 for r in [
    q*(Z-A)-s*(a*A+h*H), q*(A-Z)+1-Z+d*(T-Z)-z*s*Z,
    (1+d)*(Z-T)-t*s*T, (1+n)*(A+Y-H)-h*s*H,
    1-H-s*U, 1-T-s*X])
product = re(cancel((X+c)*conjugate(U+c)))
assert product < -Rational(3,100)
print("Full driven product", product)

# The five forced coordinates have a stable homogeneous linearization.
from sympy import Matrix
F = Matrix([
    [-q-1-n,q,0,1+n,-1-n],
    [q,-q-1-d,d,0,0],
    [0,1+d,-1-d,0,0],
    [1+n,0,0,-1-n,1+n],
    [-1-n,0,0,n,-1-n],
])
B = Matrix.diag(a,z,t,h,y).inv()*F
coeffs=B.charpoly().all_coeffs()
hurwitz = Matrix(5,5,lambda i,j: coeffs[2*j-i+1] if 0<=2*j-i+1<=5 else 0)
assert all(hurwitz[:i,:i].det()>0 for i in range(1,6))
print("Driven stability checked.")
