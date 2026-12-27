"""Exact signed decompositions for the three dual balls in note 142."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys

from emit_delivery import basis_indices
from price_tools import solve, denominator, terms


def image(v, rule):
    a, z, t, h, w, c = v
    d, j, g, i, q, m, _ = rule
    b = -g*c
    u = m*(a-h)
    delta = (d*(-2*a+z+h)+b, d*(a-2*z+t)+b, d*(z-2*t)+b,
             d*(2*a-2*h+w)+b+u, u+q*c, j*(z-w-c)+b-i*c-q*c)
    return tuple(x+Fraction(y, 800) for x, y in zip(v, delta))


def emit(name):
    path = Path(__file__).with_name(f"closed_transfer_{name}.json")
    (lo, hi, left, right), rows, supports = json.loads(path.read_text())
    rules = [(0, 0, 0, 0, 0, 800, 0), (0, 0, 0, 0, 800, 0, 0),
             (0, 0, 0, 800, 0, 0, 0)]
    rules += [(8, j, g, 0, 0, 0, 0) for j, g in product([left, right], [lo, hi])]
    vs = [(a, z, t, h, r, c-r) for a, z, t, h, c, r, _ in rows]
    n = len(vs)
    seen = {}
    for rule in rules:
        for v, row in zip(vs, rows):
            y = image(v, rule)
            key = y, row[-1]
            if any(y) and key not in seen:
                seen[key] = solve(vs, supports[len(seen)], y)
    assert len(seen) == len(supports)
    print(name, n, len(seen), flush=True)
    ns = "GlobalEnvZ.Priced.Dual."+name.title()
    lines = ["import DualRule", f"namespace {ns}", "open Delivery", "def columns : ℕ → Row"]
    for i, v in enumerate(vs):
        lines.append(f"  | {i} => !{list(v)}")
    lines += ["  | _ => 0", "def cost : ℕ → ℤ"]
    lines += [f"  | {i} => {row[-1]}" for i, row in enumerate(rows)]
    lines += ["  | _ => 1", f"def data : Data := ⟨{n},columns,fun _ => cost⟩",
              "theorem axes : ∀ i : Fin 6, ∃ a w, data.axis i a w = true := by",
              "  intro i", "  fin_cases i"]
    basis = basis_indices(vs)
    for i in range(6):
        w = solve(vs, basis, [int(j == i) for j in range(6)])
        a = denominator(w)
        lines.append(f"  · refine ⟨{a},{terms(w,a)},?_⟩; kernel_fact")
    lines += ["def cert : Family := ⟨data,by kernel_fact,by change 0 < "+str(n)+"; norm_num,axes⟩",
              "def rule : ℕ → Rule"]
    for j, rule in enumerate(rules):
        lines.append(f"  | {j} => ⟨"+",".join(map(str, rule))+"⟩")
    lines.append("  | _ => ⟨0,0,0,0,0,0,0⟩")
    for i, v in enumerate(vs):
        y = f"(image (rule j) (data.v {i}))"
        lines += [f"private theorem row{i} : ∀ j, j < 7 → ∃ p,",
                  f"    data.good {i} 800 {y} {y} p = true := by",
                  "  intro j hj", "  interval_cases j"]
        for rule in rules:
            w = seen.get((image(v, rule), rows[i][-1]), [])
            a = denominator(w)
            lines += [f"  · refine ⟨⟨{a},{terms(w,a)},{terms(w,a)}⟩,?_⟩", "    kernel_fact"]
    lines += ["theorem complete (j : ℕ) (hj : j < 7) : Valid cert.data (rule j) := by",
              "  intro i hi", f"  change i < {n} at hi", "  interval_cases i"]
    lines += [f"  · exact row{i} j hj" for i in range(n)]
    lines += ["#print axioms complete", f"end {ns}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    for name in ["upper", "small", "middle"]:
        (out / f"Dual{name.title()}.lean").write_text(emit(name))
