"""Exact dual polytope checks for 142. Requires python-flint."""
import json
from itertools import product
from pathlib import Path

from flint import fmpz_mat


def check(name, box):
    path = Path(__file__).with_name(f"closed_transfer_{name}.json")
    bounds, rows, supports = json.loads(path.read_text())
    assert bounds == box
    lo, hi, left, right = box  # eight times g and J bounds
    assert all(len(row) == 7 and row[-1] > 0 for row in rows)
    assert fmpz_mat([row[:6] for row in rows]).rank() == 6
    signed = rows + [[-v for v in row[:6]] + [row[6]] for row in rows]
    weights = iter(supports)
    seen = set()

    def verify(y, den):
        if not any(y) or (y, den) in seen:
            return
        seen.add((y, den))
        idx = next(weights)
        assert all(0 <= i < len(signed) for i in idx)
        basis = [signed[i] for i in idx]
        mat = fmpz_mat([row[:6] for row in basis])
        echelon, _, rank = mat.rref()
        assert rank == len(idx)
        cols = [next(j for j in range(6) if echelon[i, j]) for i in range(rank)]
        square = fmpz_mat([[row[j] for row in basis] for j in cols])
        coeff = square.solve(fmpz_mat([[y[j]] for j in cols]))
        assert mat.transpose() * coeff == fmpz_mat([[v] for v in y])
        assert min(coeff.entries()) >= 0
        assert sum(row[-1] * w for row, w in zip(basis, coeff.entries())) <= den

    for reset in range(3):
        for a, z, t, h, c, r, d in rows:
            u = a - h
            target = [(a, z, t, a, c+u, r+u),
                      (a, z, t, h, c, c),
                      (a, z, t, h, r, r)][reset]
            verify(tuple(800*v for v in target), 800*d)
    for j, g in product([left, right], [lo, hi]):
        for row in rows:
            a, z, t, h, c, r, d = row
            b = g*(r-c)
            drift = (8*(-2*a+z+h)+b, 8*(a-2*z+t)+b, 8*(z-2*t)+b,
                     8*(2*a-2*h+r)+b, j*(z-c)+b, 0)
            verify(tuple(800*v+w for v, w in zip(row, drift)), 800*d)
    assert len(seen) == len(supports)
    print(name, len(rows), len(seen))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check("small", [0, 2, 0, 1])
    check("middle", [0, 2, 1, 8])
    check("upper", [2, 8, 0, 8])
