"""Emit Lean witnesses for the three price families in note 138.

Only the Python standard library is used. Lean checks all weights, signs,
images, prices and spanning identities. Run with an output directory.
"""
from fractions import Fraction
from pathlib import Path
import json
import math
import sys

here = Path(__file__).resolve().parent
rows, _ = json.loads((here / "capture137.json").read_text())
cases = json.loads((here / "capture_affine.json").read_text())
unit = 184770082751410165548000 * 3600**93
rows.extend([[0, 0, 0, 0, 0, unit], [0, 0, 0, 0, unit, 0]])
vertices = [(a, z, t, h, c+r, c) for a, z, t, h, c, r in rows]
n = len(vertices)
assert n == 173 and len(cases) == 3
scale = 10**10
intervals = [(4, 21), (21, 48), (48, 78)]


def solve(indices, y):
    """Express y using signed coefficients of the unsigned columns."""
    ids = [j % n for j in indices]
    mat = [[Fraction(vertices[j][i]) for j in ids] + [Fraction(y[i])] for i in range(6)]
    for j in range(len(ids)):
        pivot = next(i for i in range(j, 6) if mat[i][j])
        mat[pivot], mat[j] = mat[j], mat[pivot]
        mat[j] = [v / mat[j][j] for v in mat[j]]
        for i in range(6):
            if i != j and mat[i][j]:
                mat[i] = [x-mat[i][j]*v for x, v in zip(mat[i], mat[j])]
    assert all(not r[-1] for r in mat[len(ids):])
    return [(i, mat[j][-1]) for j, i in enumerate(ids) if mat[j][-1]]


def image(i, j, s, ends):
    a, z, t, h, w, c = vertices[i]
    if j < 3:
        return [(a, z, t, h, w, w), (a, z, t, h, w, 0), (a+h+w, z, t, -w, w, c)][j]
    flux = ends[j-3] * (-a-z-t-h-c)
    binding = 4*(1-s)*a
    delta = [600*z-120*a-binding+120*h, 120*a+300*t+30*c-660*z,
             60*z-360*t, binding-120*h, 60*h-30*c, flux-30*c]
    return [v+Fraction(d, 2400) for v, d in zip(vertices[i], delta)]


def terms(w, den):
    return "[" + ",".join(f"({i},{int(a*den)})" for i, a in w) + "]"


def denominator(w):
    return math.lcm(*(a.denominator for _, a in w))


def vector_file():
    lines = ["import AffineCapture", "namespace GlobalEnvZ.Priced", "def columns : ℕ → Row"]
    for i, v in enumerate(vertices):
        lines.append(f"  | {i} => !{list(v)}")
    lines.extend(["  | _ => 0", "", "theorem axes (d : Data) (hv : d.v = columns) (hn : d.n = 173) :",
                  "    ∀ i : Fin 6, ∃ a w, d.axis i a w = true := by",
                  "  intro i", "  fin_cases i"])
    for i in range(6):
        w = solve([164, 57, 50, 44, 171, 172], [int(j == i) for j in range(6)])
        a = denominator(w)
        lines.append(f"  · refine ⟨{a},{terms(w,a)},?_⟩")
        lines.append("    unfold Data.axis Data.valid")
        lines.append("    simp only [Data.total,hv,hn]")
        lines.append("    kernel_fact")
    lines += ["end GlobalEnvZ.Priced", ""]
    return "\n".join(lines)


def family(k, ends):
    slopes, supports = cases[k]
    assert len(slopes) == n and len(supports) == 7*n
    lo, hi = ends
    lines = ["import CaptureColumns", f"namespace GlobalEnvZ.Priced.Family{k}",
             "def price : ℕ → ℤ"]
    for i, a in enumerate(slopes):
        lines.append(f"  | {i} => {scale+a}")
    lines += ["  | _ => 0", f"def data : Data := ⟨173,columns,fun b => if b then price else fun _ => {scale}⟩",
              "theorem positive : data.priceOK = true := by kernel_fact"]
    for i in range(n):
        lines += [f"private theorem row{i} : ∀ j, j < 5 → ∃ p,",
                  f"    data.good {i} 2400 (target {lo} {hi} j false (data.v {i}))",
                  f"      (target {lo} {hi} j true (data.v {i})) p = true := by",
                  "  intro j hj", "  interval_cases j"]
        for j in range(5):
            pair = []
            for s in range(2):
                idx = j if j < 3 else j+2*(1-s)
                pair.append(solve(supports[idx*n+i], image(i, j, s, ends)))
            den = denominator(pair[0]+pair[1])
            lines += [f"  · refine ⟨⟨{den},{terms(pair[0],den)},{terms(pair[1],den)}⟩,?_⟩",
                      "    kernel_fact"]
    lines += [f"theorem complete : data.verified {lo} {hi} := by",
              "  intro i hi", "  change i < 173 at hi", "  interval_cases i"]
    lines += [f"  · exact row{i}" for i in range(n)]
    lines += ["#print axioms complete", f"end GlobalEnvZ.Priced.Family{k}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    (out / "CaptureColumns.lean").write_text(vector_file())
    for k, ends in enumerate(intervals):
        (out / f"CaptureFamily{k}.lean").write_text(family(k, ends))
