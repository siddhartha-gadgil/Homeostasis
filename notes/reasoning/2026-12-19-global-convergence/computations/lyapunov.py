"""Find and verify exact global convergence certificates for rational parameters.
The equilibrium and five rates are inputs. The remaining rates follow from balances.
No floating-point solver result is accepted without exact reconstruction.
"""
from itertools import combinations_with_replacement
import numpy as np
import cvxpy as cp
import sympy as s
import scipy.linalg as la

def model(values,m):
    a,z,t,p,r,c,y,h,A,D,I,N,O = map(s.Rational,values)
    assert min(a,z,t,p,r,c,y,h,A,D,I,N,O)>0 and m>=0
    J = ((O+m)*h+m*y)/c
    F = ((J+m)*c+m*p)/t
    B = ((A+m)*a+m*h)/z
    C = (D+F+m)*t/z
    b = (I+J+m)*c/(p*r)
    k = (N+O+m)*h/(a*y)
    e = s.Matrix([a,z,t,c,h,r])
    d = s.Matrix(s.symbols('d0:6'))
    da,dz,dt,dc,dh,dr = d
    dp = -(da+dz+dt+dc+dh)
    dy = -(dr+dc+dh)
    f = b*((p+dp)*(r+dr)-p*r)
    g = k*((a+da)*(y+dy)-a*y)
    field = s.Matrix([-A*da+B*dz+(N+O)*dh-g,A*da-(B+C)*dz+D*dt+J*dc,
        C*dz-(D+F)*dt,f-(I+J)*dc,g-(N+O)*dh,O*dh+I*dc-f])-m*d
    return e,d,field,[*list(e+d),p+dp,y+dy]

def system(values,m):
    e,d,field,weights = model(values,m)
    # At the undiluted boundary d=-e the Gram forms for p,y must vanish.
    n = 0
    def take(k):
        nonlocal n
        n += k
        return s.symbols('q%d:%d'%(n-k,n))
    def symmat(size):
        Z = s.zeros(size)
        for i,j in combinations_with_replacement(range(size),2):
            Z[i,j] = Z[j,i] = take(1)[0]
        return Z
    Q = symmat(6)
    da,dz,dt,dc,dh,dr = d
    # Each invariant below annihilates both bilinear directions.
    basis = [da+dh,dz,dt,dc+dr]
    cubic = sum(take(1)[0]*x*y*z for x,y,z in combinations_with_replacement(basis,3))
    V = (d.T*Q*d)[0]/2+cubic
    residual = sum(s.diff(V,x)*f for x,f in zip(d,field))
    grams = []
    for i,w in enumerate(weights):
        v = d if m or i<6 else d[:5,:]-e[:5,:]*dr/e[5]
        Z = symmat(len(v))
        grams.append(Z)
        residual += w*(v.T*Z*v)[0]
    q = s.symbols('q0:%d'%n)
    equations = s.Poly(s.expand(residual),*d).coeffs()
    mat,rhs = s.linear_eq_to_matrix(equations,q)
    assert rhs.is_zero_matrix
    return q,mat,grams,V,field,d

def prove(values,m):
    q,mat,grams,V,field,d = system(values,s.Rational(m))
    ids = {v:i for i,v in enumerate(q)}
    nums = cp.Variable(len(q))
    gap = cp.Variable()
    gc = [cp.bmat([[nums[ids[v]] for v in row] for row in G.tolist()]) for G in grams]
    A = np.array(mat,dtype=float)
    cons = [A@nums==0,sum(cp.trace(G) for G in gc)==48]
    cons += [G>>gap*np.eye(G.shape[0]) for G in gc]
    pr = cp.Problem(cp.Maximize(gap),cons)
    pr.solve(solver="CLARABEL")
    if pr.value is None or pr.value<1e-9:
        raise ArithmeticError("No usable candidate found")
    # Select independent rows and columns, reconstruct an exact null vector.
    rank = mat.to_DM().rank()
    rows = list(map(int,la.qr(A.T,pivoting=True)[2][:rank]))
    cols = list(map(int,la.qr(A,pivoting=True)[2][:rank]))
    ans = s.Matrix([s.Rational(round(float(u)*10**10),10**10) for u in nums.value])
    delta = mat.extract(rows,cols).inv(method='DM')*(mat[rows,:]*ans)
    for i,v in zip(cols,delta):
        ans[i] -= v
    assert (mat*ans).is_zero_matrix
    sub = dict(zip(q,ans))
    for G in grams:
        Z = G.xreplace(sub)
        assert Z.is_symmetric()
        assert all(Z[:i,:i].det()>0 for i in range(1,Z.rows+1))
    print("Certified exact identity and eight positive Gram matrices, m =",m,flush=True)
    return V.xreplace(sub),[G.xreplace(sub) for G in grams]

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    for m in [0,1]:
        prove([1]*13,m)
