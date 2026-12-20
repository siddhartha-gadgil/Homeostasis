"""Exact polynomial bounds and rigorous log enclosures for note 124.
Run with assertions, sympy and python-flint.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from flint import arb
import sympy as sp
assert __debug__

q,b=sp.symbols('q b')
c=1/(1+b*q*q)
a=(1-b+b*q)*c
d=b*(1-q+b*q)*c
h=b*b*q*(1-q)
s=q/(1+b*q)
pairs=[(c,q*c),((1+b*q)*c,(1-q)*c)]
def poly(expr):
    return sp.Poly(sp.cancel(expr),q,b)
def coefficients(expr,deg):
    # Polynomial on q in [0,1], b in [1/5,2/3], in tensor Bernstein basis
    n,m=deg
    terms=poly(sp.expand(expr.as_expr().subs(b,(3+7*b)/15))).terms()
    return [[F(0)+sum(F(int(z.p),int(z.q))*F(comb(i,r)*comb(j,t),comb(n,r)*comb(m,t))
                 for (r,t),z in terms if i>=r and j>=t)
             for j in range(m+1)] for i in range(n+1)]
def split1(row):
    left=[]; right=[]
    while row:
        left.append(row[0]); right.append(row[-1])
        row=[(x+y)/2 for x,y in zip(row,row[1:])]
    return left,right[::-1]
def split(grid,axis):
    if axis==0:
        return [list(zip(*g)) for g in split(list(zip(*grid)),1)]
    return list(zip(*(split1(r) for r in grid)))
def positive(grid,n=0):
    if min(map(min,grid))>0:
        return
    assert n<16, (n,grid)
    for g in split(grid,n%2):
        positive(g,n+1)
def certify(expr):
    num,den=map(poly,sp.fraction(sp.cancel(expr)))
    sign=sp.sign(den.eval({q:0,b:sp.Rational(1,2)}))
    assert sign
    for p in (num,den):
        positive(coefficients(p*sign,p.degree_list()))

def ball(x):
    return arb(x.numerator)/x.denominator
@lru_cache(None)
def left(p):
    return -arb(1) if p==1 else ball(p)*ball(p).log()/ball(1-p)
def right(p,k):
    return -ball(k) if p==1 else ball(1-(1-p)*k).log()/ball(1-p)
def envelope(q0,k,r):
    # For p<=1/40 see the analytic bound. p*r>=1 is automatic.
    p=max(F(1,40),q0/(1+2*q0/3))
    end=1/r
    target=ball(r).log()
    todo=[(p,end,0)] if p<end else []
    while todo:
        lo,hi,n=todo.pop()
        if (1-hi)*k>=1 or left(lo)+right(hi,k)<target:
            continue
        if n==13:
            return False
        mid=(lo+hi)/2
        todo.extend([(lo,mid,n+1),(mid,hi,n+1)])
    return True
def verify(grids,lo=F(0),hi=F(1),n=0):
    triples=list(zip(*(sum(map(list,g),[]) for g in grids)))
    if min(z for x,y,z in triples)>0:
        k=min(x/z for x,y,z in triples)
        r=min(y/z for x,y,z in triples)
        if k>0 and r>0 and envelope(lo,k,r):
            return 1
    assert n<21,(lo,hi,k,r)
    axis=int(n%4==3)
    halves=list(zip(*(split(g,axis) for g in grids)))
    mid=(lo+hi)/2
    return (verify(halves[0],lo,hi if axis else mid,n+1)
           +verify(halves[1],lo if axis else mid,hi,n+1))

for z,(k,l) in enumerate(pairs):
    base=(1-a)/d
    divisor=1+h*(k*a/d-l)
    certify(divisor)
    A=sp.cancel((k*base+l)/divisor)
    D=sp.cancel(base-a/d*h*A)
    L=sp.cancel(1+h*A)
    assert sp.cancel(a*L+d*D-1)==sp.cancel(k*D+l*L-A)==0
    certify(A)
    certify(D-q)
    for i,(ki,li) in enumerate(pairs):
        certify((ki*D-li*L+s*(D-q))/(q if i else 1))
    K=sp.cancel((D+q)/A)
    R=sp.cancel((D-q)/A)
    for expr in [K-sp.Rational(1,2),R-sp.Rational(1,2)+q]:
        certify(expr/(q if z else 1))
    den=sp.fraction(K)[1]
    graphs=[poly(x*den) for x in (K,R,1)]
    degree=tuple(map(max,zip(*(p.degree_list() for p in graphs))))
    print("Verified input",z+1,"on",verify([coefficients(p,degree) for p in graphs]),"boxes")
