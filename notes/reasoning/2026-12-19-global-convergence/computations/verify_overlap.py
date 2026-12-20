"""Integer area certificate for note 116. Run with assertions enabled."""
from itertools import combinations

pairs = list(combinations(range(4), 2))
eye = [tuple(int(i == j) for i in range(4)) for j in range(4)]
X, U, H, S = eye
zero = (0,)*4

forms = [
    (-1, 0, 2, 0, -1, 0),
    (-1, 2, 0, -1, 0, 0),
    (0, 0, 0, 0, 0, 1),
    (0, 0, 0, 0, 1, 0),
    (0, 0, 0, 1, -1, 1),
    (0, 0, 0, 1, -1, 2),
    (0, 0, 0, 1, 0, 0),
    (0, 0, 1, 0, 0, 0),
    (0, 1, 0, -1, 0, 0),
    (0, 1, 0, 0, 0, 0),
    (1, -1, -1, 0, 1, -1),
    (1, -1, 0, 0, 0, 0),
    (1, -1, 0, 1, 0, 0),
    (1, 0, -1, 0, 1, 0),
    (1, 0, 0, 0, 0, 0),
]
signed = set(forms) | {tuple(-a for a in v) for v in forms} | {(0,)*6}
assert all(tuple(int(i == j) for i in range(6)) in signed for j in range(6))


def add(v, w):
    return tuple(a + b for a, b in zip(v, w))


def wedge(m):
    return [[m[i][k]*m[j][l] - m[i][l]*m[j][k] for k, l in pairs]
            for i, j in pairs]


def act(v, m):
    return tuple(sum(a*b for a, b in zip(v, col)) for col in zip(*m))


for i, new in [(0, H), (2, X), (2, U), (2, zero), (3, X), (3, U), (3, zero)]:
    m = eye.copy()
    m[i] = new
    assert all(act(v, wedge(m)) in signed for v in forms)

sums = {add(v, w) for v in signed for w in signed}
for o in (0, 1):
    b = [(0, 0, 0, -1), (0, 0, -o, -1), (0, 0, -1, 0), (0, 0, 0, -1)]
    # (Id+B)^(2) - B^(2) = Id + B^[2] by bilinearity.
    ib = wedge([add(v, w) for v, w in zip(eye, b)])
    gen = [[u-v for u, v in zip(x, y)] for x, y in zip(ib, wedge(b))]
    assert all(add(v, act(v, gen)) in sums for v in forms)
print("105 copies and 30 midpoint checks passed")
