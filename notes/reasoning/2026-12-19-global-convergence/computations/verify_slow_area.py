"""Verify the seven signed-vertex maps and the vanishing word of 61."""
import sympy as sp

f, O, N, i, j, u, v, m = sp.symbols('f O N i j u v m')
Id = sp.eye(3)
L = sp.Matrix([[-f-i, j, -f], [i, -j, -O], [-u, v, -N-O-u-v]]) - m*Id
x, y, z = sp.symbols('x y z')
maps = {f: (x, 0, x), O: (0, 0, z+y), N: (0, 0, z),
        i: (x-y, 0, 0), j: (0, y-x, 0), u: (z, 0, z), v: (0, -z, z)}
T = {r: sp.Matrix(image).jacobian([x, y, z]) for r, image in maps.items()}
area = sum((r*(M-Id) for r, M in T.items()), -2*m*Id)
assert (sp.trace(L)*Id - L.T - area).expand() == sp.zeros(3)
vertices = [Id[:, k] for k in range(3)] + [sp.Matrix([1, 0, 1]), sp.Matrix([0, -1, 1])]
for M in T.values():
    for a in vertices:
        assert M*a in vertices or -M*a in vertices or M*a == sp.zeros(3, 1)
assert T[f]*T[O] == sp.zeros(3)
print('Area identity, 35 vertex images and zero product verified')
