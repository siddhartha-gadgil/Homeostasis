"""Extra strictness and rank tests for the uniform open neighbourhood of unit rates."""
from verify_unit_totals import *
from itertools import combinations_with_replacement

wc = I[:, 3]-I[:, 5]
wh = I[:, 4]-I[:, 0]
S = s.Matrix([1, 1, 1, 1, 1, 0])
e = I[:, 5]
v0 = s.Matrix([1, 1, Q(1, 2), Q(1, 2), Q(1, 2), 0])


def general_identities():
    A,B,C,D,F,b,I0,J,k,N,O = s.symbols("A B C D F b I J k N O")
    H, a, m = s.symbols("H a m")
    tau = D/(D+F)
    f = A*C*F/(B*(D+F))
    c, h = f/J, f/O
    gamma = (I0+J)*c/b
    setpoint = f*(N+O)/(k*O)
    R = setpoint+(c+h)*a+gamma*a/H
    v = s.Matrix([H, H*A/B, H*f/F, H*c, H*h, gamma])
    l = s.Matrix([(1+f/A)*R,R,tau*R,setpoint+h*a+f*a/(b*H),
                  (1+f/A)*R+f/k,setpoint+h*a])
    da,dz,dt,dc,dh,dr = [I.row(j) for j in range(6)]
    u = b*H*dr
    w = k*(R*da-a*(dh+dc+dr))
    T = s.Matrix.vstack(-A*da+B*dz+(N+O)*dh-w,
        A*da+D*dt+J*dc-(B+C)*dz,C*dz-(D+F)*dt,
        u-(I0+J)*dc,w-(N+O)*dh,O*dh+I0*dc-u)
    assert (T*v).applyfunc(s.cancel).is_zero_matrix
    assert (T.T*l).applyfunc(s.cancel).is_zero_matrix
    delta = m*(1+m)+a*((1+m)**2-m/(2+m))/(2+m)
    y = (a*(1+m)/(2+m)-m*H)/delta
    actual = (1+a+m)*y+(a*(1+m)+m*(2+m))*y/H
    polynomial = ((H*(1+3*m+m**2)-1)*a**2
        +(H**2*(m+2)**2+H*(2*m**3+10*m**2+16*m+7))*a
        +H**2*(m**3+5*m**2+8*m+4)+H*(m**4+7*m**3+17*m**2+16*m+4))
    assert s.cancel((1+a+a/H-actual)*H*delta*(2+m)**2/m-polynomial) == 0
    print("General null vectors and equilibrium expansion verified")


def rank_and_signs(name):
    x, d = s.symbols('x d')
    small = name == 'small'
    H = x/(1+x) if small else x+1
    mult = (1+x)*(1+d) if small else 1+H
    a = H*4*d/(1+d) if small else H*d/mult
    R = 1+a+a/H
    v = (v0*H+e)*(1+x if small else 1)
    l = (s.Matrix([3*R, 2*R, R, 1+R, 3*R+1, 2+a])*mult/2).applyfunc(s.cancel)
    v = v.applyfunc(s.cancel)
    assert (block(H, 0, R, a).T*l).applyfunc(s.cancel).is_zero_matrix
    vars_ = iter(s.symbols('z0:189'))
    rows = []
    values = {}
    A = Z.copy()
    for i, j in product(range(3), repeat=2):
        W = Z.copy()
        T = matrix(data[name][f'{i} {j}'])
        for u, w in combinations_with_replacement(range(6), 2):
            z = next(vars_)
            W[u, w] = W[w, u] = z
            values[z] = T[u, w]
        if small:
            if i == 0:
                rows.extend(W*e)
        else:
            if j == 2:
                rows.extend(W*wh)
                rows.extend(W*wc if i == 2 else W*wc-(W*wc)[0]*S)
                if i < 2:
                    assert (T*wc)[0] > 0
            elif i == 2:
                rows.extend((W*wc)[:5, :])
                assert (T*wc)[5] < 0
        A += W*x**i*d**j

    exact = A.xreplace(values)
    rho_exact = s.cancel((wh.T*exact*v)[0]/(wh.T*l)[0])
    assert s.Poly(rho_exact, x, d).degree_list() == (2, 1)
    rho = 0
    for i in range(int(small), 3):
        for j in range(2):
            z = s.Symbol(f'r{i}{j}')
            values[z] = rho_exact.expand().coeff(x, i).coeff(d, j)
            rho += z*x**i*d**j
    for expr in A*v-l*rho:
        rows.extend(s.Poly(expr, x, d).coeffs())
    K, rhs = s.linear_eq_to_matrix(rows, list(values))
    assert rhs.is_zero_matrix and (K*s.Matrix(list(values.values()))).is_zero_matrix
    rank = K.to_DM().rank()
    assert rank == (72 if small else 106)
    print(name, "equation rank", rank)

    for r, y in [(0, R), (R, 0), (0, 0)]:
        B = loss(exact*(mult*block(H, r, y, a)).applyfunc(s.cancel))
        if y != 0:
            B = B[:5, :5]
        elif small:
            T = s.diag(1, 1, 1, 1, 1, 1/H)
            B = T*B*T
        D = coefficients(B, (x, d))
        for i, j in product(range(4), range(4 if small else 3)):
            C = D[i, j]
            if not small and y != 0 and (i == 3 or (i, j) == (2, 2)):
                assert (C*v0[:5, :]).is_zero_matrix
                C = C[1:, 1:]
            psd(C, True)


def ends():
    A, B = pairs('tiny')
    assert (A*e).is_zero_matrix
    for X in [A,B]:
        assert (X*wc)[0] > 0
    x = s.Symbol('x')
    a = x/(2*(1+x))
    T = s.diag(1, 1, 1, 1, 1, 1/a)
    p = Q(23, 4)*a
    for u, y in [(0, 0), (p, 0), (p, 1), (0, 1+3*p/2)]:
        D = loss((A+a*B)*block(u, Q(5, 2), y, a))
        V = coefficients((1+x)**2*T*D*T, (x,))
        for i in range(3):
            psd(V[i,], True)
    for name in data:
        if name.startswith('big'):
            A, X = pairs(name)
            assert (A*wc).is_zero_matrix and (A*wh).is_zero_matrix


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    general_identities()
    rank_and_signs("int")
    rank_and_signs("small")
    ends()
    print("Extra strict minors verified", counts[1])
