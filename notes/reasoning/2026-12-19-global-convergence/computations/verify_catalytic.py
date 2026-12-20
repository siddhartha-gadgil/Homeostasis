"""Check the area norm with exact LP witnesses. Run with assertions enabled."""
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Import the checked six independent pool coordinates.
from verify_copy import T, updates, compound

def oriented(v):
    v = tuple(map(int, v))
    if next((a for a in v if a),0) < 0:
        return tuple(-a for a in v)
    return v

def verify(path, numerator, denominator):
    ratio = sp.Rational(numerator,denominator)
    data = np.loadtxt(path,dtype=np.int64)
    exps = data[:,0]
    raw = data[:,1:]
    assert raw.shape[1] == 15 and 0 <= exps.min() <= exps.max() <= 25
    assert np.max(abs(raw)) <= 100000
    known = {oriented(v): e for v,e in zip(raw,exps)}
    assert all(known[oriented(v)] == 0 for v in np.eye(15,dtype=int))
    targets = {}
    for i, (_,change) in enumerate(updates):
        M = T.copy()
        for idx, row in change.items():
            M[idx,:] = row
        # J and O have indices 2 and 1. Dual vectors stored as rows.
        images = raw @ np.array(compound(M).tolist(),dtype=np.int64)
        if i in (1,2):
            images += raw  # Twice the half-step image.
        for v,n in zip(images, exps):
            a = oriented(v)
            n = int(n) + int(i in (1,2))
            if n < known.get(a,100) and sum(map(abs,a)) > ratio**n:
                targets[a] = min(n,targets.get(a,100))

    signed = np.vstack((raw,-raw))
    powers = np.tile(exps,2)
    costs = float(ratio)**powers
    for v,n in targets.items():
        res = linprog(costs, A_eq=signed.T, b_eq=v, bounds=(0,None))
        assert res.success
        support = np.flatnonzero(res.x > 1e-8)
        basis = sp.Matrix(signed[support].T.tolist())
        weights = basis.gauss_jordan_solve(sp.Matrix(v))[0]
        assert all(w.is_Rational and w >= 0 for w in weights)
        assert basis*weights == sp.Matrix(v)
        assert sum(w*ratio**int(powers[k]) for k,w in zip(support,weights)) <= ratio**n
    print(ratio, len(raw), 'rows,',len(targets),'distinct nontrivial targets verified')

if __name__ == '__main__':
    verify(Path(__file__).with_name('catalytic.txt'),5,2)
