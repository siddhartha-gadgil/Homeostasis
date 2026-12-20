"""Exploratory moment relaxation. Floating point results only."""
import numpy as np
from itertools import combinations_with_replacement, product
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog
import sys

def moments(x,m=0,degree=3,verbose=False):
    # Lower case equilibrium amounts in a,z,t,p,r,c,y,h order, plus fluxes
    a,z,t,p,r,c,y,h,q,d,i,n = x
    g=1-m*(y+h)
    assert g>0
    e=np.array(x[:8])
    E=a+z+t+p+c+h
    I=y+h+c+r
    B=q+m*(a+h);F=1+m*(p+c);k=n+g+m*h
    # derivative monomial dictionary
    A,Z,T,P,R,C,Y,H=range(8)
    f=[{(A,):-q-m*a,(Z,):B,(H,):n+g,(A,Y):-k},
       {(A,):q,(Z,):-B-d-F-m*t-m*z,(T,):d,(C,):1,():m*E},
       {(Z,):d+F+m*t,(T,):-d-F-m*t},
       {(T,):F,(C,):i,(P,R,):-1-i-m*c,(P,):-m*p},
       {(H,):g,(C,):i,(P,R,):-1-i-m*c,(R,):-m*r,():m*I},
       {(P,R,):1+i+m*c,(C,):-1-i-m*c},
       {(C,):1,(H,):n,(A,Y):-k,(Y,):-m*y},
       {(A,Y):k,(H,):-k}]
    ms=[tup for k0 in range(degree+1) for tup in combinations_with_replacement(range(8),k0)]
    lookup={a0:9*j for j,a0 in enumerate(ms)}
    N=9*len(ms)
    def idx(a0,k0=-1):
        return lookup[tuple(sorted(a0))]+k0+1
    class Rows:
        def __init__(self):self.entries=[];self.b=[]
        def add(self,terms,rhs=0):
            self.entries.extend((len(self.b),j,x) for j,x in terms if x)
            self.b.append(rhs)
        def get(self):
            rr,cc,vv=zip(*self.entries)
            return coo_matrix((vv,(rr,cc)),shape=(len(self.b),N)).tocsr(),np.array(self.b)
    eq=Rows()
    for alpha in ms:
        if len(alpha)==degree:continue
        for log in range(-1,8):
            for pool,total in [([A,Z,T,P,C,H],E),([R,C,Y,H],I)]:
                eq.add([(idx(alpha+(j,),log),e[j]) for j in pool]+[(idx(alpha,log),-total)])
        for log in set(alpha)|{-1}:
            terms=[]
            for j0,j in enumerate(alpha):
                b0=alpha[:j0]+alpha[j0+1:]
                for v,u in f[j].items():
                    terms.append((idx(b0+v,log),u/e[j]))
                    if j==log:
                        terms.append((idx(b0+v),u/(e[j]*alpha.count(j))))
            eq.add(terms)
    # homogeneity: seek nonzero variance functional, finite mass arbitrarily large.
    objective=[(idx((j,j)),1) for j in range(8)]+[(idx((j,)),-2) for j in range(8)]+[(0,8)]
    eq.add(objective,1)
    # first derivative of W squared etc follows from polynomial constraints
    ineq=Rows()
    for alpha in ms:
        ineq.add([(idx(alpha),-1)])
        for j in range(8):
            if len(alpha)+2<=degree:
                ineq.add([(idx(alpha+(j,j)),-1),(idx(alpha+(j,)),2),(idx(alpha),-1)])
    if m==0:
        beta=1/(1+n)
        V={A:(1+1/q)*a,Z:z,T:d*t/(1+d),H:(1/q+beta)*h,Y:-y}
        for alpha in ms:
            if len(alpha)<degree:
                ineq.add([(idx(alpha),-y)]+[(idx(alpha+(j,)),-vj) for j,vj in V.items()])
        if degree>=3:
            for j in range(8):
                ineq.add([(idx(a0+t0),-val*coef)
                          for t0,val in [((),y)]+[((l,),v) for l,v in V.items()]
                          for a0,coef in [((),1),((j,),-2),((j,j),1)]])
    ee,bb=eq.get()
    # separation for KL constraints
    pairs=set()
    powers=np.array([np.bincount(tup,minlength=8) for tup in ms])
    for turn in range(24):
        if not turn:
            new=[(u,v) for u in range(len(ms)) for v in range(len(ms)) if sum(abs(powers[u]-powers[v]))==1]
        for u,v in new:
            pairs.add((u,v))
            ineq.add([(9*u,1),(9*v,-1)]+[(9*u+1+j,c0) for j,c0 in enumerate(powers[v]-powers[u])])
        ii,bi=ineq.get()
        cost=np.zeros(N);cost[0]=1
        sol=linprog(cost,ii,bi,ee,bb,bounds=(None,None),method="highs-ipm",options={'time_limit':35})
        if verbose: print(turn,ii.shape,sol.status,sol.fun,flush=True)
        if not sol.success:return sol.status
        v0=sol.x.reshape(-1,9)
        kl=v0[:,1:]@powers.T
        kl+=v0[:,[0]]-v0[:,0][None,:]-np.diag(kl)[:,None]
        for u,v in pairs:kl[u,v]=0
        new=list(zip(*np.where(kl>1e-6)))
        ncuts=0
        for a0 in ms:
            if len(a0)+2>degree:continue
            basis=[()]+[(j,) for j in range(8)]
            inds=np.array([[idx(a0+bi+bj) for bi in basis] for bj in basis])
            ev,U0=np.linalg.eigh(sol.x[inds])
            for v in U0[:,ev<-1e-7].T:
                ineq.add(list(zip(inds.flatten(),-np.outer(v,v).flatten())))
                ncuts+=1
        if not new and not ncuts:
            if verbose: print(v0[:9].round(5),sol.x[inds].round(4))
            return 0
    return -1

cases=[[1]*12,[12,1,1,1,4,1,1,1,.001,1,1,1],[.1,.01,.1,.1,100,.01,100,100,.01,.001,1,10]]
if __name__=='__main__':
    k=int(sys.argv[1])
    print(moments(cases[k],float(sys.argv[2]),int(sys.argv[3]),True))
