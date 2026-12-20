"""Exact shifted transfer check for 67. Run with assertions enabled."""
import sympy as sp

a,z,u,j,g,r,s,d,v,w = sp.symbols("a z u j g r s d v w")
t = u*(1+d)
ell = z+t+j
B = z*(1+u*s)*(1+j*s)+t*(1+j*s)+j
M = a*(1+u*s)*(1+j*s)+B+a*g*s*B
N = ((ell*M-(a+ell)*B)/s).expand()
assert sp.expand(s*N-ell*M+(a+ell)*B)==0
c3,c2,c1,c0 = sp.Poly(M.subs(s,s-r),s).all_coeffs()
assert sp.expand(c3-a*g*z*u*j)==0

def check_shift():
    """Clear the shifted polynomials before taking the real part."""
    from flint import fmpz_mpoly_ctx
    ctx=fmpz_mpoly_ctx.get(('s','a','u','d','z','g','j','w'))
    s,a,u,d,z,g,j,w=ctx.gens()

    def poly(c):
        return [ctx.from_dict({(0,)+k[1:]:v for k,v in c.to_dict().items() if k[0]==i})
                for i in range(int(c.degrees()[0])+1)]

    l=z+u*(1+d)+j
    L=l+a
    B=z*(1+u*s)*(1+j*s)+(1+d)*u*(1+j*s)+j
    M=a*(1+u*s)*(1+j*s)+B+a*g*s*B
    N=(l*M-L*B)/s
    R=(w+l)*L+a*g*l

    def shift(f):
        co=poly(f)
        return sum(v*(R*s-L)**k * R**(len(co)-1-k) for k,v in enumerate(co))

    m0,m1,m2,m3=poly(shift(M))
    n0,n1,n2=poly(shift(N))
    assert m3 == a*g*z*u*j*R**3
    for P in (m2,m1,m0,m1*m2-m0*m3,n2*m2-n1*m3,n1*m1-n0*m2-n2*m0,n0*m0):
        terms=P.to_dict()
        assert min(terms.values())>0 and any(k[-1]==0 for k in terms)
        print(len(P),'strictly positive coefficients')

check_shift()

# A point where positivity of the convolution kernel in 11 is unavailable.
par = {a:sp.Rational(1,10),z:10,u:sp.Rational(100,11),j:10,
       g:1,d:sp.Rational(1,10)}
assert sp.discriminant(M.subs(par),s)<0
assert sp.gcd(M.subs(par),B.subs(par))==1
intervals = sp.Poly(M.subs(par),s).intervals(eps=sp.Rational(1,10))
assert len(intervals)==1
(left,right),_ = intervals[0]
assert right < -9
assert (c2/c3).subs(par).subs(r,0)<12
s0 = sp.I/20
Z = (1+u*s)*(1+j*s)
D = s*B
U = Z+g*D
def pair(X,Y):
    return sp.re((X*Y.subs(s,-s)).subs(par).subs(s,s0))
beta = sp.Rational(10,11)
Q23 = (pair(U,sp.S.One)+(1-beta)*pair(U,D)+(par[a]*pair(U,U)+pair(U,B))/100
       +100*beta*(pair(s*U,1+D)+par[a]*pair(s*U,s*U)))
assert Q23 < 0
print('Earlier derivative criterion at frequency 1/20:',Q23)
