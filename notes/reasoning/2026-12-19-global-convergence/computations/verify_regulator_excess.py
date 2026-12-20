"""Exact scalar checks for 107. Uses SymPy with assertions enabled."""
import sympy as sp

s, l, t, x, m = sp.symbols('s l t x m')
P = 1+l*s*(1+t*s)
W = l*(1+t*s)
A = s**2+5*s+5
B = (s+1)*(s+3)
D = (s+1)*B-s-2


def zero(f):
    assert sp.cancel(f) == 0


zero((B+s+3)*P-1+W-A*P-(s+1)*W)
zero((s+1)*W+A*P - (A*(P+W/5)-s**2*W/5))
zero((s+1)*(B*P-1)-(s+2)*P-s*(A*P+(s+1)*W))
z = sp.symbols('z')
zero((z+sp.Rational(1,10))**2/3-z/5+sp.Rational(1,100) -
     (z-sp.Rational(1,5))**2/3)

def positive(f, lo, hi):
    num, den = sp.cancel(f).as_numer_denom()
    for a in (num, den):
        assert sp.Poly(a,x).count_roots(lo,hi) == 0, (f,lo,hi)
    assert (num*den).subs(x, lo) > 0


delta = D.subs(s,-x)
G = B.subs(s,-x)/delta
gm = (1+x)**2/(2+2*x+x**2)
am = A.subs(s,x)
dm = D.subs(s,x)
for lo,hi,x0,p0 in [(0,10,148,247),(10,30,147,252),(30,100,145,265),(100,300,140,290),(300,1000,130,340)]:
    lo,hi,x0,p0 = [sp.Rational(a,1000) for a in (lo,hi,x0,p0)]
    assert (1-x-gm.subs(x,hi)*x*G).subs(x,x0)>0
    # Clear the logarithmic derivative before counting roots up to .2
    margin = sp.cancel((1+x*(1-x)*G.diff(x)/G)*delta)
    positive(p0*margin-(1-x)*delta, x0, sp.Rational(1,5))
    gain=1/(1+gm*x*(x+3)/dm)-2*p0/(1+5*x)
    positive(gain-(1+gm*(1+x)*(2+x)/dm)/(5-gm*(2+x)/dm),lo,hi)
print('High-regulator convolution bounds passed.')
# Shifted cubic Routh-Hurwitz test, 1 <= x <= 7/5.
q = sp.Poly(sp.expand((A*P+(1+s)*W).subs(s,s-x)),s)
c0,c1,c2,c3=[q.nth(i) for i in range(1,5)]
u,v,z=sp.symbols('u v z')
for f in (c0,c1,c2,c1*c2-c0*c3):
    h=sp.Poly(f,x,l,t)
    a1,a2,a3=h.degree_list()
    num=sp.cancel(f.subs({x:1+sp.Rational(2,5)*u/(1+u),l:v/(1+v),t:z/(4+4*z)})*
                  (1+u)**a1*(1+v)**a2*(1+z)**a3)
    assert min(sp.Poly(num,u,v,z).coeffs())>0, f
    assert num.subs({u:0,v:1,z:0})>0
assert (sp.Rational(5,4)**10*sp.Rational(3,8)**6/5**5)<sp.Rational(313,1000)**10
assert sum(sp.Rational(54,10)**i/sp.factorial(i) for i in range(16))>201
assert sp.Rational(101,100)/(6*(1-sp.Rational(313,2000)))<sp.Rational(1,5)
print('Recycling estimate passed.')
