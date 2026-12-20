"""Numerical feasibility probe using monotone projections. No certified conclusions."""
import numpy as np
import cvxpy as cp
from scipy.linalg import orth
from lift_probe import cases

def test(x,m=0,rhos=(1.,1.),filters=(),use_der=True,frac=1.):
    a,z,t,p,r,c,y,h,q,d,i,n=x
    E=a+z+t+p+c+h
    I=r+c+y+h
    B=q+m*(a+h);F=1+m*(p+c);k=n+1-m*y
    if k<=n+m*h:raise ValueError()
    count=2*len(rhos)
    N=8+count*(1+2*len(filters)+int(use_der))
    M=np.eye(N)
    A,Z,T,R,C,H,U,V=M[:8]
    P=-(a*A+z*Z+t*T+c*C+h*H)/p
    Y=-(r*R+c*C+h*H)/y
    ratios=[A,Z,T,P,R,C,Y,H]
    drs=[(B*Z-(q+m*a)*A+(k-m*h)*H-k*V)/a,
         (q*A+d*T+C-(B+d+F+m*t+m*z)*Z)/z,
         (d+F+m*t)*(Z-T)/t,
         (F*T+i*C-(1+i+m*c)*U-m*p*P)/p,
         ((k-n-m*h)*H+i*C-(1+i+m*c)*U-m*r*R)/r,
         (1+i+m*c)*(U-C)/c,
         (C+n*H-k*V-m*y*Y)/y,k*(V-H)/h]
    dom=list(M[:6]);vel=[drs[j] for j in [0,1,2,4,5,7]]
    eq=[];sg=[]
    def form(x,y):return .5*(np.outer(x,y)+np.outer(y,x))
    index=8
    for j,l,O in [(0,6,V),(3,4,U)]:
        X,W=ratios[j],ratios[l]
        xmax=1+frac*(E/x[j]-1); wmax=1+frac*(I/x[l]-1)
        sg.extend([form(O-X,xmax*W-(O-X)),form(O-W,wmax*X-(O-W))])
        for rho in rhos:
            # s=X-W/rho. b solves (1+b)(1+rho(b-s))=1.
            s=X-W/rho; ds=drs[j]-drs[l]/rho
            b=M[index];index+=1
            Lmin=np.sqrt(rho)
            Lmax=wmax+1+rho*xmax+np.sqrt(rho)
            e=X-b
            sg.append(form(O-Lmin*e,Lmax*e-O))
            sg.append(form(b,s-b))
            eq.append(form(b,ds))
            if use_der:
                db=M[index];index+=1
                dom.append(b);vel.append(db)
                sg.append(form(db,ds-db))
            for alpha in filters:
                sf,bf=M[index:index+2];index+=2
                dom.extend([sf,bf]);vel.extend([alpha*(s-sf),alpha*(b-bf)])
                sg.extend([form(b,s-b-sf+bf),form(b-bf,s-b)])
    for j,dj in enumerate(dom):
        for l in range(j+1):
            eq.append(form(dj,vel[l])+form(dom[l],vel[j]))
    free=orth(np.array(eq).reshape(-1,N*N).T,rcond=1e-11)
    K=np.array(sg).reshape(-1,N*N)
    K/=np.linalg.norm(K,axis=1)[:,None]
    w=cp.Variable(K.shape[0],nonneg=True)
    v=cp.Variable(free.shape[1])
    mat=cp.reshape(free@v-K.T@w,(N,N),order='C')
    gamma=cp.Variable()
    obj=cp.Problem(cp.Maximize(gamma),[mat>>gamma*np.eye(N),cp.trace(mat)==1])
    try:obj.solve(solver='CLARABEL')
    except Exception:return np.nan
    return obj.value
if __name__=='__main__':
    for x in cases:
        for m in [0,.2/(x[6]+x[7])]:
            for rhos in [(1.,),(.01,1.,100.)]:
                print(x[0],m,rhos,test(x,m,rhos,(),False),test(x,m,rhos),test(x,m,rhos,(1.,)) if len(rhos)==1 else '-',flush=True)
