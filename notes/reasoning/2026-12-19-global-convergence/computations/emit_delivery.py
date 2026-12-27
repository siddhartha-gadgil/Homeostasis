"""Lean input for the fixed direction certificates in notes 140 and 141."""
from fractions import Fraction
import json
from pathlib import Path
import sys

from price_tools import solve, denominator, terms

here = Path(__file__).resolve().parent
H = (0, 0, 0, 0, 0, 100, 0)
Q = (0, 0, 0, 0, 100, 0, 0)
P = (0, 0, 100, 0, 0, 0, 0)
U = (0, 0, 0, 100, 0, 0, 0)
Z = (0, 100, 0, 0, 0, 0, 0)
EX = (0, 0, 0, 0, 0, 0, 1)


def protocols():
    for g, name in enumerate(["slow_capture", "moderate_capture"]):
        yield name, [H, Q, U, Z, (2, 2, g, 0, 0, 0, 0),
                     (2, 2, g+1, 0, 0, 0, 0), tuple(2*x for x in EX)]
    for j, name in enumerate(["delivery_lower", "delivery_upper"], 2):
        yield name, [H, Q, P, (0, 0, 50, 50, 0, 0, 0),
                     (2, j, 2, 0, 0, 0, 0), (2, j+1, 2, 0, 0, 0, 0)]
    yield "rapid_delivery", [H, Q, P, Z, (1, 2, 1, 0, 0, 0, 0),
                             (1, 2, 1, 1, 0, 0, 0), (0, 0, 1, 1, 0, 0, 0), EX]


def image(v, rule, s):
    a, z, t, h, w, c = v
    d, j, g, i, q, m, e = rule
    binding = (s*d+e)*a-m*(h+w)
    dp = g*(-a-z-t-h-c)+q*(w-c)-i*c
    delta = [d*(z-a+2*h)-binding, d*(a+t-2*z)+j*c, d*(z-2*t),
             binding-2*d*h, d*h-j*c, dp-j*c]
    return tuple(Fraction((100-2*e)*x+y, 100) for x, y in zip(v, delta))


def basis_indices(vs):
    rows, pivots = [], []
    for i, v in sorted(enumerate(vs), key=lambda p: sum(x != 0 for x in p[1])):
        u = list(map(Fraction, v))
        for j, w in rows:
            u = [x-u[j]*y for x, y in zip(u, w)]
        if any(u):
            j = next(j for j, a in enumerate(u) if a)
            rows.append((j, [x/u[j] for x in u]))
            pivots.append(i)
        if len(rows) == 6:
            return pivots
    raise ValueError("directions do not span")


def emit(name, rules, k):
    rows, supports = json.loads((here / (name+".json")).read_text())
    vs = [(a, z, t, h, c+r, c) for a, z, t, h, c, r in rows]
    n = len(vs)
    seen = {}
    for rule in rules:
        for s in (0, 1):
            for v in vs:
                y = image(v, rule, s)
                if any(y) and y not in seen:
                    seen[y] = solve(vs, supports[len(seen)], y)
    assert len(seen) == len(supports)
    print(name, n, len(seen), flush=True)
    lines = ["import DeliveryRule", f"namespace GlobalEnvZ.Priced.Delivery.Case{k}",
             "def columns : ℕ → Row"]
    for i, v in enumerate(vs):
        lines.append(f"  | {i} => !{list(v)}")
    lines += ["  | _ => 0", f"def data : Data := ⟨{n},columns,fun _ _ => 1⟩",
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
        lines += [f"private theorem row{i} : ∀ j, j < {len(rules)} → ∃ p,",
                  f"    data.good {i} 100 ((rule j).image false (data.v {i}))",
                  f"      ((rule j).image true (data.v {i})) p = true := by",
                  "  intro j hj", "  interval_cases j"]
        for rule in rules:
            x, y = (seen.get(image(v, rule, s), []) for s in (0, 1))
            a = denominator(x+y)
            lines += [f"  · refine ⟨⟨{a},{terms(x,a)},{terms(y,a)}⟩,?_⟩", "    kernel_fact"]
    lines += [f"theorem complete (j : ℕ) (hj : j < {len(rules)}) : Checked cert.data (rule j) := by",
              "  intro i hi", f"  change i < {n} at hi", "  interval_cases i"]
    lines += [f"  · exact row{i} j hj" for i in range(n)]
    lines += ["#print axioms complete", f"end GlobalEnvZ.Priced.Delivery.Case{k}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    for k, (name, rules) in enumerate(protocols()):
        (out / f"DeliveryCase{k}.lean").write_text(emit(name, rules, k))
