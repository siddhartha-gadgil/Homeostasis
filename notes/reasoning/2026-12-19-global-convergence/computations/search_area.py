"""Offline support search. Only the indices are saved, all equations are rechecked in Lean."""
import numpy as np
import highspy as hs
import scipy.sparse as sp
from verify_block_area import duals
from emit_area import compound, matrices, image, vectors, here, F, solve, json

rows=vectors(duals)
V=np.array([[x/r[-1] for x in r[:-1]] for r in rows])
n=len(rows)
h=hs.Highs()
for k,v in dict(output_flag=False,threads=1,presolve="off",solver="simplex",
                primal_feasibility_tolerance=1e-9,dual_feasibility_tolerance=1e-9).items():
    h.setOptionValue(k,v)
h.addCols(2*n,np.ones(2*n),np.zeros(2*n),np.full(2*n,np.inf),0,[],[],[])
d=sp.csr_matrix(np.r_[V,-V].T)
h.addRows(15,np.zeros(15),np.zeros(15),d.nnz,d.indptr,d.indices,d.data)
def recover(y,den):
    z=np.array([v/den for v in y])
    h.changeRowsBounds(15,np.arange(15,dtype=np.int32),z,z)
    h.run()
    assert h.getModelStatus()==hs.HighsModelStatus.kOptimal
    idx=[int(i)%n for i in h.getBasicVariables()[1] if i>=0]
    w=solve(rows,idx,y)
    cost=sum(abs(a)*rows[i][-1] for i,a in w)
    assert cost<=den,(cost,den,h.getObjectiveValue())
    return [i for i,a in w]

out=[]
for j,m in enumerate(map(compound,matrices())):
    vals=[]
    for i,r in enumerate(rows):
        y=image(r[:-1],m)
        try:
            vals.append(recover(y,r[-1]*2000))
        except Exception:
            print(j,i,y,r[-1],flush=True)
            raise
    print(j,len(vals),flush=True)
    out.append(vals)
(here / "area_supports.json").write_text(json.dumps([duals,out],separators=(',',':'))+'\n')
