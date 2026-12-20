"""Exact certificates for 105. Requires SymPy and python-flint.

Run without -O. The polynomial variables a,b are reused after each
rectangle substitution. See the proof for why these checks suffice.
"""
import sympy as sp
from flint import fmpq_mpoly_ctx, fmpq as Q

assert __debug__
ctx = fmpq_mpoly_ctx.get(('s', 'a', 'b'))
s, a, b = ctx.gens()
T = 2+s
Z = (3+2*s)*T+s
det = (2*s+2)*Z-4*T
B = (s+1)*(s+b)+a*b
D = det*B*Q(1, 4)
num = (2*a*b*T-s*(B-s-b)*Z)*Q(1, 4)
K = D-s*(num+D*Q(1, 2))
assert D.degrees()[0] == 5 and K.degrees()[0] == 4
assert [det(-Q(x, 1000), 0, 0)*sign > 0 for x, sign in
        [(0, 1), (199, -1), (1556, 1), (3250, -1)]] == [True]*4


def freq(lo,c,d=Q(1,4)):
    # Whole wedge a >= lo, b >= 4a.
    def sub(f):
        return sum(r*s**i*(lo+a)**j*(4*(lo+a)+b)**k
                   for (i,j,k),r in f.terms())
    den=sub(D)
    F=(s*sub(num)*(d*d-s*s)*d+c*s*s*den)*den.compose(-s,a,b)
    assert F.degrees()[1:] == (4,2)
    x=sp.symbols("x")
    for m in range(5):
        for h in range(3):
            p=sp.Poly(sum(sp.Rational(str(t))*(-1)**(i//2)*x**(i//2-1)
                            for (i,j,k),t in F.terms()
                            if i%2==0 and j==m and k==h),x)
            if not p.is_zero and (p.eval(0)<=0 or p.count_roots(0,sp.oo)>0):return m,h,p
    return 'ok'
# Ascending coefficient vectors of the remainder polynomial in s.
# Each recursion clears another copy of the parameter denominator u.
def trial(mode,lo,hi,bl,bh,c,shift,steps,rates):
    d=Q(1,4)
    u=(1+a)*(1+b)
    def sub(f):
        return sum(r*s**i*(lo+hi*a)**j*(bl+bh*b)**k*(1+a)**(1-j)*(1+b)**(1-k)
                   for (i,j,k),r in f.terms())
    if mode=='complex':
        u=(1+a)*(1+b)**2
        def sub(f):
            x=bl+bh*b
            y=1+b
            ab=(x-y)**2*(1+a)*Q(1,4)+(2*x-y)*y*(lo+hi*a)*Q(1,4)
            return sum(r*s**i*(ab if j else x**k*y**(2-k)*(1+a)) for (i,j,k),r in f.terms())
    def coeffs(f):
        return [sum((t*a**j*b**k for (i,j,k),t in f.terms() if i==m),0*a) for m in range(7)]
    den=sub(D); R=sub(K)*(s+d)+c*den
    A=coeffs(den*(s+d))
    R=coeffs(R)[:6]
    def ok(f):return all(z>=0 for z in f.coeffs())
    for n in range(steps):
        z=R[5]
        if not ok(z):return 'z',n
        R=[(shift*R[i]+(R[i-1] if i else 0))*u-z*A[i] for i in range(6)]
    r=(1+bl+(1+bh)*b)*Q(1,2)
    w=1+b
    for p in rates:
        if p=='r':
            m=len(R)-1
            for i in range(m-1,-1,-1):
                R[i]=w**(m-i)*R[i]-r*R[i+1]
            if not ok(R.pop(0)):return 'r'
            R=[w**i*t for i,t in enumerate(R)]
            continue
        for i in range(4,-1,-1):
            if i<len(R)-1:R[i]-=p*R[i+1]
        if not ok(R.pop(0)):return 'rate',p
    if not ok(R[-1]):return 'last'
    return 'ok'
def check(mode,a1,a2,b1,b2,c,n,r):
 rates=[Q(199,1000),Q(1556,1000),Q(3250,1000),'r','r']
 rates.sort(key=lambda x:((b1+b2+2)*Q(1,4) if x=='r' else x))
 return trial(mode,a1,a2,b1,b2,c,r,n,rates)
# Real quadratic poles at -X/(1+a), -Y/(1+b).
def trial2(x1,x2,y1,y2,c,shift,steps):
    d=Q(1,4)
    u=(1+a)*(1+b)
    X=x1+x2*a; Y=y1+y2*b
    def sub(f):
        return sum(r*s**i*((X-1-a)*(Y-1-b) if j else X*(1+b)+Y*(1+a)-u if k else u)
                   for (i,j,k),r in f.terms())
    def coeffs(f):
        return [sum((t*a**j*b**k for (i,j,k),t in f.terms() if i==m),0*a) for m in range(7)]
    den=sub(D); R=sub(K)*(s+d)+c*den
    A=coeffs(den*(s+d))
    R=coeffs(R)[:6]
    rates=[(Q(198063,1000000),1),(d,1),(Q(1556,1000),1),(Q(3250,1000),1),(X,1+a)]
    rates.append((Y,1+b))
    def ok(f):return all(z>=0 for z in f.coeffs())
    for n in range(steps):
        z=R[-1]
        if not ok(z):return 'z',n
        R=[(shift*R[i]+(R[i-1] if i else 0))*u-z*A[i] for i in range(len(R))]
    rates.sort(key=lambda pair: (x1+x2)*Q(1,2) if pair[0]==X else (y1+y2)*Q(1,2) if pair[0]==Y else pair[0])
    for p,w in rates[:-1]:
        m=len(R)-1
        for i in range(m-1,-1,-1):
            R[i]=w**(m-i)*R[i]-p*R[i+1]
        if not ok(R.pop(0)) and p!=Q(198063,1000000):return 'rate',p
        R=[w**i*t for i,t in enumerate(R)]
    if not ok(R[-1]):return 'last'
    return 'ok'
# Cancel the fast real pole first. For x>=11 use y=x+b.
def large(inf,lo=Q(25,24),hi=5):
    d=Q(17,100);c=Q(15,10000)
    w=1+a if not inf else 1+a*0
    X=11+a if inf else lo+hi*a
    Y=11+b+(a if inf else 0)
    def sub(f):
        return sum(r*s**i*((X-w)*(Y-1) if j else X+w*(Y-1) if k else w)
                   for (i,j,k),r in f.terms())
    den2=det*Q(1,4)*(s*w+X)*(s+d)
    R=sub(K)*(s+d)+c*sub(D)-(2+c)*den2
    for n in range(0 if inf else 50):
        z=sum(t*a**j*b**k for (i,j,k),t in R.terms() if i==4)
        if min(z.coeffs())<0:return 'z',n
        R=(s+12)*R*w-z*den2
    for l in [170,199,1556,3250]:
        R,z=divmod(R,s+Q(l,1000))
        if min(z.coeffs())<0:return 'p',l
    return min(R.coeffs())
def bounded_real():
    # At the first prefix division the remainder is nonnegative on
    # the actual domain even if the covering rectangle spills beyond it.
    p=Q(198063,1000000)
    assert det(-p,0,0)<0
    for cc in [48,180]:
        assert min(((s+Q(1,4))*K+Q(cc,10000)*D).compose(-p+0*s,a+Q(1,24),b+1).coeffs())>=0
    grid=[Q(1,4),Q(3,10),Q(2,5),Q(1,2),Q(3,4),1,2,3,5,10]
    for u,v in zip(grid,grid[1:]):
        t=Q(1+v)/(24*v-1)
        for xl,xh,c in [(t,Q(1,4),48),(Q(1,4),1,48),(1,10,180)]:
            if xl>=v: continue
            hi=min(xh,v)
            ans=trial2(1+xl,1+hi,1+u,1+v,Q(c,10000),16,90)
            assert ans=='ok',(ans,u,v,xl,hi)
    print('Real pole boxes passed.',flush=True)

def small():
    # b >= 1/2 when a<1/12 by 76.
    for aa,bb,c,top in [(Q(1,24),Q(5,100),48,156),(Q(5,100),Q(6,100),58,163),
              (Q(6,100),Q(8,100),69,175),(Q(8,100),Q(1,8),89,200),
              (Q(1,8),Q(2,10),130,200),(Q(2,10),Q(3,10),180,200),
              (Q(3,10),Q(2,5),220,200),(Q(2,5),Q(1,2),260,200)]:
        assert freq(aa,Q(c,10000))=='ok'
        if top<200: assert (Q(top,100)-1)**2>=4*bb*Q(top,100)
        for bl,bh in [(Q(1,3),Q(1,2)),(Q(1,2),1),(1,2)]:
            if 4*aa>=bh or (bh==Q(1,2) and bb<=Q(8,100)): continue
            l=max(4*aa,bl)
            n,r=(90,16) if bl<1 else (120,22) if aa<Q(3,10) else (104,18)
            ans=check('box',aa,min(bb,Q(bh)/4),l,min(bh,Q(top,100)),Q(c,10000),n,r)
            assert ans=='ok',(aa,bb,l,bh,ans)
    print('Small b boxes passed.',flush=True)

def complex_boxes():
    for u,v,c in [(2,Q(23,10),130),(Q(23,10),3,175),(3,4,220),(4,5,290),(5,6,290),
                   (6,8,260),(8,12,260),(12,16,260),(16,20,260),(20,24,260),(24,27,260)]:
        assert freq(Q(u-1)**2/(4*u),Q(c,10000))=='ok'
        n,r=(145,25) if u<6 else (80,16) if u==6 else (110,22)
        ans=check('complex',0,1,u,v,Q(c,10000),n,r)
        assert ans=='ok',(ans,u,v)
    print('Complex pole boxes passed.',flush=True)

def large_real():
    assert freq(Q(1,24),Q(15,10000),Q(17,100))=='ok'
    for result in [large(True),large(False),large(False,5,11)]:
        assert isinstance(result,Q) and result>=0,result
    print('Unbounded real pole boxes passed.',flush=True)

def tail():
    # Sharpen the split in 104, reducing the cutoff to l = 24.
    x=sp.symbols("x")
    Dm=(1-x)*(3-x)/(2*(1-6*x+5*x**2-x**3))
    split=sp.Rational(7,10)
    assert (1-x-split*x*Dm).subs(x,sp.Rational(16,100))>0
    for lo,hi,p in [(0,split,sp.Rational(1,5)),(split,1,sp.Rational(1,4))]:
        gap=sp.cancel((1-2*p-(1-x)/12)*(24-8*x)-(12-5*x))
        assert gap.subs(x,lo)>0 and sp.Poly(gap,x).count_roots(lo,hi)==0

    assert freq(6,100*Q(1,10000))=='ok'
    delta=1-6*x+5*x**2-x**3
    q0=(4*x*x-11*x+2)/(2*(3*x*x-10*x+6))
    q1=-x*(x*x-2*x-2)/(2*(3*x*x-10*x+6))
    for z,r0,r1 in [(198062,-27,564),(1554958,11831,-9117),(3246979,8194,-6448)]:
        lo,hi=sp.Rational(z,10**6),sp.Rational(z+1,10**6)
        assert delta.subs(x,lo)*delta.subs(x,hi)<0
        for f,t in [(q0,r0),(q1,r1)]:
            for sign,val in [(1,t),(-1,t+1)]:
                num,den=sp.cancel(sign*(10000*f-val)).as_numer_denom()
                assert (num*den).subs(x,lo)>0
                assert sp.Poly(num*den,x).count_roots(lo,hi)==0
    assert -27+564*Q(25,29)>450
    assert 11831-9117/(1-Q(556,6250))>1800
    assert 8194-6448/(1-Q(2247,6250))>-1900
    assert sum(sp.Rational(5**i,sp.factorial(i)) for i in range(12))>140
    print("Long return and large complex rates passed.",flush=True)

if __name__=='__main__':
    tail()
    large_real()
    bounded_real()
    small()
    complex_boxes()
