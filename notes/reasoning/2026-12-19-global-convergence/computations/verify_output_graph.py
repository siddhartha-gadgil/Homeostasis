"""Joint sign for fast output binding in 74. Requires python-flint."""
from flint import fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(('s','a','z','u','w','q','tau','r','h'))
s,a,z,u,w,q,tau,r,h = ctx.gens()
l = 4*tau + r
T = 1+u*s
Z = (q+z*s+1)*T+w*s
det = (a*s+q)*Z-q*q*T
P = 1+l*s+l*tau*s*s
W = l+l*tau*s
Q = (h*P+W)*det
X = (q*T-h*s*P*Z)*(q+a*s)


def coeffs(f):
    entries = f.to_dict()
    return [ctx.from_dict({(0,)+k[1:]: v for k,v in entries.items() if k[0]==i})
            for i in range(int(f.degrees()[0])+1)]


def pair(A,B):
    # Real part at i omega. In the result the first variable is omega squared.
    return sum(x*y*(-1)**(abs(i-j)//2)*s**((i+j)//2)
               for i,x in enumerate(coeffs(A)) for j,y in enumerate(coeffs(B))
               if (i-j)%2==0)


for branch, left, right in [('finite',X,Q), ('zero',X.subs({'tau':0,'r':0}),
                                               Q.subs({'tau':0,'r':0})),
                             ('infinite',-(q+a*s)*s*s*Z,(1+h*s)*det)]:
    # In the infinite branch h is divided out of the first argument.
    F = -pair(left,s*right)
    terms = {k: int(v) for k,v in F.to_dict().items()}
    print(branch, [len(p) for p in coeffs(F)])
    negative = sorted((k,-v) for k,v in terms.items() if v<0)
    for k,cost in negative:
        # Subtract two positive terms paying for this negative
        # monomial by AM-GM. Their exponent midpoint is k.
        i = (k[0]-1,2,0,k[3],0,2,2,0,0)
        j = tuple(2*x-y for x,y in zip(k,i))
        cost_j = (cost*cost+3)//4
        assert terms[i]>=1 and terms[j]>=cost_j, (i,j,terms[k])
        terms[i] -= 1
        terms[j] -= cost_j
        terms[k] += cost
    assert all(v>=0 for v in terms.values())
    assert any(k[0]==(2 if branch=="infinite" else 1) and k[6:8]==(0,0) and v>0 for k,v in terms.items())
    print(len(negative),'AM-GM pairs, strict leading low-frequency term')
