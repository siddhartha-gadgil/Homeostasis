"""Exact two-input small-gain certificate for note 128. Run with assertions enabled."""
import numpy as np
import sympy as t
s,g,v,n,x,l,h,y=t.symbols('s g v n x l h y')
A,B,C,D,F,I,J,N,O=t.symbols("A B C D F I J N O")
def matrix(rates):
 A,B,C,D,F,I,J,N,O=rates
 a,z,T,c,H,r=t.eye(6).tolist()
 a,z,T,c,H,r=map(t.Matrix,[a,z,T,c,H,r])
 p=-a-z-T-c-H
 Y=-H-r-c
 f=v*r+g*h*p
 j=l*a+n*Y
 M=t.Matrix.hstack(-A*a+B*z+(N+O)*H-j,A*a-(B+C)*z+D*T+J*c,C*z-(D+F)*T,f-(I+J)*c,j-(N+O)*H,O*H+I*c-f).T
 U=t.Matrix([[-1,0],[0,0],[0,0],[0,g],[1,0],[0,-g]])
 return s*t.eye(6)-M,U,t.Matrix.hstack(a,p).T
def transfers(rates):
 M,U,L=matrix(rates)
 # adjugate using characteristic coefficients
 P=t.eye(6)
 d=s**6
 H=t.zeros(2)
 for i in range(1,7):
  H+=L*P*U*s**(6-i)
  P=(s*t.eye(6)-M)*P
  d1=t.expand(-P.trace()/i)
  P=P.applyfunc(t.expand)+d1*t.eye(6)
  d+=d1*s**(6-i)
 return t.expand(d),H.applyfunc(t.expand)

rates=[A,B,C,D,F,I,J,N,O]
d,H=transfers(rates)
assert H[1,0].free_symbols.isdisjoint({l,h})
assert H[0,1].free_symbols.isdisjoint({l,h})

def vectors():
 # Interpolate multiquadratic polynomials at 8,9,10 using Python integers.
 grid=np.indices((3,)*9).reshape(9,-1).astype(object)+8
 def make(p):
  poly=t.Poly(p,s,g,v,n,*rates,domain=t.ZZ)
  assert all(poly.degree(q)<=1 for q in rates+[n])
  z=t.Poly(p,s,g,v,n)
  result={}
  for e,c in z.terms():
   value=t.lambdify(rates,c,'numpy')(*grid)
   if isinstance(value,int):
    value=np.full(grid.shape[1:],value,dtype=object)
   assert value.dtype==object and all(type(i) is int for i in value)
   result[e]=value
  return result
 out={}
 def bilinear(p,q,fac):
  left,right=make(p),make(q)
  for (i,j,k,a),c in left.items():
   for (i1,j1,k1,a1),b in right.items():
    if (i+i1)%2:continue
    r=(i+i1)//2,j+j1,k+k1,a+a1
    sign=-1 if (i-i1)%4 else 1
    out[r]=out.get(r,0)+fac*sign*c*b
 def dc(l0,h0):return d.subs({l:l0,h:h0})
 # 576 times the determinant expression after cancellation.
 low=t.Rational(5,6)
 bilinear(dc(0,1),6*dc(30,low),48)
 bilinear(6*dc(0,low),dc(30,1),48)
 bilinear(H[1,0],H[1,0],-8100)
 bilinear(H[0,1],H[0,1],-64)
 return out
def bern(c):
 c=c.reshape((3,)*9).copy()
 for j in range(9):
  a,b,d=np.moveaxis(c,j,0)
  b[:]=4*b-a-d
  a[:]*=2
  d[:]*=2
 return c.flatten()
def test():
 limit=6
 out=vectors()
 # DC n to n+limit*v
 r={}
 for (i,j,k,a),c in out.items():
  for q in range((a if i==0 else 0)+1):
   m=i,j,k+q,a-q
   r[m]=r.get(m,0)+c*limit**q*(2 if q==1 and a==2 else 1)
 z={m:bern(c) for m,c in r.items()}
 for (i,j,k,a),b in z.items():
  if b.min()<0:
   assert i>0 and a==1
   u=z[i,j,k,0]
   w=z[i,j,k,2]
   print(i,j,k,a,min(u+2*b),min(u+4*b+16*w),flush=True)
   assert min(u+2*b)>=0 and min(u+4*b+16*w)>=0
 print('dc',min(z[0,0,0,2]),min(z[0,0,2,0]),len(z))
 assert min(z[0,0,0,2])>0 and min(z[0,0,2,0])>0
test()
