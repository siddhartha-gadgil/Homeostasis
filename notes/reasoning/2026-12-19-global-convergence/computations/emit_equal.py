"""Generate the Lean proof inputs for note 139 with exact rational arithmetic."""
from fractions import Fraction
import json
from pathlib import Path
import sys

from price_tools import solve, denominator, terms

here = Path(__file__).resolve().parent


def image(v, j, s, strong):
    a, z, t, h, w, c = v
    p = -a-z-t-h-c
    if j in (0, 1, 2, 5):
        return {0: (a, z, t, h, w, w), 1: (a, z, t, h, w, 0),
                2: (a+h+w, z, t, -w, w, c), 5: (a, z, t, h, w, c+p)}[j]
    transfer = p if strong or j == 4 else 0
    release = c if not strong or j == 4 else 0
    delta = [z-(1+s)*a+2*h, a+t+release-2*z, z-2*t, s*a-2*h, h-release, transfer-release]
    return tuple(x+Fraction(y, 100) for x, y in zip(v, delta))


def emit(strong):
    name = "strong" if strong else "weak"
    flag = name == "strong"
    b = str(flag).lower()
    rows, supports = json.loads((here / f"equal_growth_{name}.json").read_text())
    n = len(rows)
    vs = [(a, z, t, h, c+r, c) for a, z, t, h, c, r in rows]
    basis = [next(i for i, v in enumerate(rows) if v[k] and sum(x != 0 for x in v) == 1)
             for k in range(6)]
    seen = {}
    for j, s in [(2, 0), (0, 0), (1, 0)] + ([(5, 0)] if strong else []) + [
            (j, s) for j in (3, 4) for s in (0, 1)]:
        for v in vs:
            y = image(v, j, s, strong)
            if any(y) and y not in seen:
                seen[y] = solve(vs, supports[len(seen)], y)
    assert len(seen) == len(supports) == (825 if strong else 552)
    lines = ["import EqualTarget", f"namespace GlobalEnvZ.Priced.Equal.{name.title()}",
             "def columns : ℕ → Row"]
    for i, v in enumerate(vs):
        lines.append(f"  | {i} => !{list(v)}")
    lines += ["  | _ => 0", f"def data : Data := ⟨{n},columns,fun _ _ => 1⟩",
              "theorem axes : ∀ i : Fin 6, ∃ a w, data.axis i a w = true := by",
              "  intro i", "  fin_cases i"]
    for k in range(6):
        w = solve(vs, basis, [int(j == k) for j in range(6)])
        a = denominator(w)
        lines.append(f"  · refine ⟨{a},{terms(w,a)},?_⟩; kernel_fact")
    for i, v in enumerate(vs):
        lines += [f"private theorem row{i} : ∀ j, j < {6 if strong else 5} → ∃ p,",
                  f"    data.good {i} 100 (target {b} j false (data.v {i}))",
                  f"      (target {b} j true (data.v {i})) p = true := by",
                  "  intro j hj", "  interval_cases j"]
        for j in range(6 if strong else 5):
            x, y = (seen.get(image(v, j, s, strong), []) for s in (0, 1))
            a = denominator(x+y)
            lines += [f"  · refine ⟨⟨{a},{terms(x,a)},{terms(y,a)}⟩,?_⟩", "    kernel_fact"]
    lines += [f"def cert : Family {b} := by",
              "  refine ⟨data,by kernel_fact,by change 0 < "+str(n)+"; norm_num,axes,?_⟩",
              "  intro i hi", f"  change i < {n} at hi", "  interval_cases i"]
    lines += [f"  · exact row{i}" for i in range(n)]
    lines += ["#print axioms cert", f"end GlobalEnvZ.Priced.Equal.{name.title()}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    for strong in (False, True):
        name = "Strong" if strong else "Weak"
        (out / f"Equal{name}.lean").write_text(emit(strong))
