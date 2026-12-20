"""Check the moving polytope for an explicit box using rational arithmetic."""
from pathlib import Path
import sympy as s
from scipy.optimize import linprog
from verify_polytope_open import P, Q, H, mass, Id

delta = s.Rational(1, 10000)
rho = 4*delta
T = s.Matrix([list(map(int, line.split())) for line in
              Path(__file__).with_name('ball.txt').read_text().splitlines()]).T/1600
V = T.row_join(-T)
F = V[:, [i for i, x in enumerate(mass*V) if x == -60]]
assert T.rank() == 6 and max(map(abs, mass*T)) == 60
ops = [Id, P, Q, H, P*H, Q*H]
assert all(a*b in ops for a in ops for b in ops)
B,C,D,f,I,J,N,O,L = rates = s.symbols('B C D F I J N O L')
a,z,t,h,c,r = Id.tolist()
a,z,t,h,c,r = map(s.Matrix, (a,z,t,h,c,r))
M = s.Matrix.hstack(B*z-(1+L)*a+(N+O)*h, a+D*t+J*c-(B+C)*z,
                    C*z-(D+f)*t, L*a-(N+O)*h, -(I+J)*c, O*h+I*c).T
directions = [M.diff(q) for q in rates]
data = {X.cols: X.tolist() for X in (V,F)}


def verify(X, target):
    res = linprog([1]*X.cols, A_eq=data[X.cols], b_eq=list(target))
    assert res.success, target
    basis = X[:, [i for i, n in enumerate(res.x) if n > 1e-9]]
    coeff = basis.gauss_jordan_solve(target)[0]
    assert all(n.is_Rational and n >= 0 for n in coeff)
    assert basis*coeff == target
    assert X is F or sum(coeff) <= (1-rho)/(1+rho), (target, sum(coeff))


def check():
    seen = set()
    for v in [T[:, i] for i in range(T.cols)]:
        if (mass*v)[0] > 0:
            v = -v
        active = (mass*v)[0] == -60
        if active:
            assert 2*abs(v[0]+v[3])+(abs(v[2])+abs(v[3]))/2 <= 240
        for op in ops:
            u = op*v
            for l in (0,1):
                cone = (mass*u)[0] == -60 and (l or u[0] == 0)
                if cone:
                    assert active and u-v == (c-r)*(u[4]-v[4])
                key = (tuple(u), l, bool(cone))
                if key in seen:
                    continue
                seen.add(key)
                center = u+M.subs(dict(zip(rates, [1]*8+[l])))*u/10
                images = {tuple(center+sign*13*delta*G*u/10)
                          for G in directions[:8+l] for sign in (-1,1)}
                for target in images:
                    verify(F if cone else V, s.Matrix(target))
    print(len(seen), 'distinct endpoint tests passed')


if __name__ == '__main__':
    check()
