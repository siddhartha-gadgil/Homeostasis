"""Primal columns and exact endpoint decompositions for notes 144 and 150."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys

from emit_delivery import basis_indices
from emit_face import normalize, recover
from price_tools import denominator, solve, terms


def apply(v, rule):
    a, z, t, h, c, r = v
    d, j, g, l, m, q, u = rule
    bind = l*a-m*(h+c+r)
    change = -g*(a+z+t+h+c)+q*r-u*c
    delta = (d*(z-a+2*h)-bind, d*(a+t-2*z)+j*c, d*(z-2*t), bind-2*d*h,
             change-j*c, d*h-change)
    return tuple(x+y/80000 for x, y in zip(v, delta))


def emit(name, box):
    rows, table = recover(name, box)
    vs = list(map(normalize, rows))
    n = len(vs)
    den = lcm(*(x.denominator for v in vs for x in v))
    cols = [[int(x*den) for x in (a, z, t, h, r+c, c)] for a, z, t, h, c, r in vs]
    resets = [(0, 0, 0, 0, 80000, 0, 0), (0, 0, 0, 0, 0, 80000, 0),
              (0, 0, 0, 0, 0, 0, 80000)]
    rules = [(r, r) for r in resets]
    if name == "far":
        corners = product([200, 800], [0, 200])
        levels = (0, 700)
    else:
        corners = [(j, g) for j in box[:2] for g in (0, j)]
        levels = box[2:]
    rules += [tuple((800, j, g, l, 0, 0, 0) for l in levels) for j, g in corners]
    ns = "GlobalEnvZ.Priced.Face."+name.title()
    lines = ["import TileData", f"namespace {ns}", "open Delivery", "def columns : ℕ → Row"]
    lines += [f"  | {i} => !{v}" for i, v in enumerate(cols)]
    lines += ["  | _ => 0", f"def data : Data := ⟨{n},columns,fun _ _ => 1⟩",
              "theorem axes : ∀ i : Fin 6, ∃ a w, data.axis i a w = true := by",
              "  intro i", "  fin_cases i"]
    basis = basis_indices(cols)
    for i in range(6):
        w = solve(cols, basis, [int(j == i) for j in range(6)])
        a = denominator(w)
        lines.append(f"  · refine ⟨{a},{terms(w,a)},?_⟩; kernel_fact")
    lines += ["def cert : Family := ⟨data,by kernel_fact,by change 0 < "+str(n)+"; norm_num,axes⟩",
              "def rule : ℕ → Map × Map"]
    for j, pair in enumerate(rules):
        a, b = ["⟨"+",".join(map(str, r))+"⟩" for r in pair]
        lines += [f"  | {j} => ({a},{b})"]
    lines.append("  | _ => (⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩)")
    for i, v in enumerate(vs):
        lines += [f"private theorem row{i} : ∀ j, j < 7 → ∃ p,",
                  f"    data.good {i} 80000 ((rule j).1.direct (data.v {i}))",
                  f"      ((rule j).2.direct (data.v {i})) p = true := by",
                  "  intro j hj", "  interval_cases j"]
        for a, b in rules:
            x, y = table[apply(v, a)], table[apply(v, b)]
            d = denominator(x+y)
            lines += [f"  · refine ⟨⟨{d},{terms(x,d)},{terms(y,d)}⟩,?_⟩", "    kernel_fact"]
    lines += ["theorem complete (j : ℕ) (hj : j < 7) : Direct cert.data (rule j).1 (rule j).2 := by",
              "  intro i hi", f"  change i < {n} at hi", "  interval_cases i"]
    lines += [f"  · exact row{i} j hj" for i in range(n)]
    lines += ["#print axioms complete", f"end {ns}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    (out / "FaceFar.lean").write_text(emit("far", [0, 2, 2, 8]))
