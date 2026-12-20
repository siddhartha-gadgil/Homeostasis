"""All-abundance projection certificates. Python and SymPy, no SDP solver."""
import json
from itertools import product
from pathlib import Path
import sympy as sp

R = sp.Rational
x, c, z, t, v, a, e, f = map(sp.Matrix, sp.eye(8).tolist())
W = sp.eye(8)[:, :5]
p, r, h = -x-z-t-c, -x+v-c, x-a


def positive(M):
    assert M == M.T
    # Fraction-free symmetric elimination, with a positive rescaling.
    den = sp.ilcm(*[entry.q for entry in M])
    M = M*den
    previous = 1
    while M.rows:
        pivot = M[0, 0]
        assert pivot > 0
        M = (pivot*M[1:, 1:]-M[1:, :1]*M[:1, 1:])/previous
        previous = pivot


def vertices(low, high, radius, threshold):
    for B, i, sign in product((low, high), (0, 2, 3, 4, 5, 6, 7, 8), (-1, 1)):
        rates = [1, B, 1, 1, 1, 1, 1, 1, 1, threshold]
        rates[i] += sign*radius
        yield rates
    yield [0]*9+[1]


def check(data, box):
    Q = sp.Matrix(data["Q"])
    positive(Q)
    ge, gf = data["g"]
    alpha = data["alpha"]
    assert min(ge, gf, alpha) > 0
    count = 0
    for A, B, C, D, F, I, J, N, O, m in vertices(*box):
        for l, j in product((0, 1), repeat=2):
            dx = B*z-A*(a+f)-m*x
            dg = J*(c-e)-O*(h-f)-m*(x-v)
            dv = dx-dg
            dz = A*(a+f)+D*t+J*(c-e)-(B+C+m)*z
            dt = C*z-(D+F+m)*t
            dpc = F*t-J*(c-e)-m*(p+c)
            drc = O*(h-f)-J*(c-e)-m*(r+c)
            dc = l*dpc+(1-l)*drc
            # Drop only the two nonpositive squared-error terms.
            de = dc+(I+J+m)*(c-e)
            df = dx-j*dv+(N+O+m)*(h-f)
            field = sp.Matrix.hstack(dx, dc, dz, dt, dv)
            mu, nu = data["ys"][2*l+j]
            assert min(mu, nu) >= 0
            L = W*Q*field.T+alpha*a*dv.T+ge*e*de.T+gf*f*df.T
            L -= mu*p*r.T+nu*a*(a-v).T
            positive(-L-L.T)
            count += 1
    print(box, count, "strict dissipation matrices")


if __name__ == "__main__":
    forms = json.loads(Path(__file__).with_name("lag_forms.json").read_text())
    boxes = [(0, 1, R(1, 25), R(1, 2)), (1, 2, R(1, 25), R(1, 2)),
             (0, 3, R(1, 10), R(3, 5)), (0, 10, R(1, 10), R(3, 4))]
    assert len(forms) == len(boxes)
    for data, box in zip(forms, boxes):
        check(data, box)
