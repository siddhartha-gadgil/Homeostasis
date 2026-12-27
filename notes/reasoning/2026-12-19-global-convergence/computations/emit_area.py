"""Integer area matrices and Lean certificates for the equal-centre test in 147."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import sys

from price_tools import solve, denominator, terms

here = Path(__file__).resolve().parent
pairs = list(combinations(range(5), 2)) + [(5, i) for i in range(5)]


def matrices():
    for row, v in [([1,0,0,-1,0,0], [0,0,0,1,1,0]),
                   ([0,0,0,0,0,1], [0,0,0,0,1,-1]),
                   ([0,0,0,0,0,1], [0,0,0,0,0,-1]),
                   ([0,0,0,0,0,1], [-1,-1,-1,-1,0,-1])]:
        yield [[2000*x*y for y in v] for x in row]
    for l, j in product([0, 2], [0, 1]):
        yield [[-20*(1+l),20,0,40,0,0], [20,-40,20,0,0,j], [0,20,-40,0,0,0],
               [20*l,0,0,-40,0,0], [0,0,0,20,0,-j], [0,0,0,0,0,-j]]


def compound(m):
    def col(i, j, k, l):
        return (m[i][k]*(j == l)-m[i][l]*(j == k)
                +m[j][l]*(i == k)-m[j][k]*(i == l))
    return [[col(i,j,k,l) for k,l in pairs] for i,j in pairs]


def image(x, m):
    return [2000*v+sum(a*b for a,b in zip(x,col)) for v,col in zip(x,zip(*m))]


def vectors(duals):
    rows = json.loads((here / "block_area.json").read_text())[0]
    return [r[:-1]+[0]*5+[r[-1]] for r in rows]+[[0]*10+list(v)+[2] for v in duals]

def expr(row, v, base=None):
    parts = [] if base is None else [base]
    parts.extend(f"({a})*{v} {i}" for i,a in enumerate(row) if a)
    return "+".join(parts) or "0"


def operators():
    lines = ["import AreaData", "namespace GlobalEnvZ.Area", "noncomputable section"]
    for name, tp in [("image", "Row"), ("act", "Space")]:
        lines += [f"def {name} : ℕ → {tp} → {tp}"]
        for j,m in enumerate(map(compound,matrices())):
            vals = ([expr(r, "x", f"2000*x {i}") for i,r in enumerate(zip(*m))]
                    if tp == "Row" else [expr(r,"x") for r in m])
            lines += [f"  | {j}, x => !["+",\n      ".join(vals)+"]"]
        lines += ["  | _, _ => 0"]
    lines += ["end", "end GlobalEnvZ.Area", ""]
    return "\n".join(lines)


def emit():
    duals, proof = json.loads((here/"area_supports.json").read_text())
    rows = vectors(duals)
    n = len(rows)
    lines = ["import AreaOperators", "namespace GlobalEnvZ.Area.Cert",
             "def columns : ℕ → Row"]
    lines += [f"  | {i} => !{r[:-1]}" for i,r in enumerate(rows)]
    lines += ["  | _ => 0", "def price : ℕ → ℤ"]
    lines += [f"  | {i} => {r[-1]}" for i,r in enumerate(rows)]
    lines += ["  | _ => 1", f"def data : Data := ⟨{n},columns,price⟩",
              "theorem positive : (List.range data.n).all (fun i => 0 < data.price i) = true := by",
              "  kernel_fact", "theorem spans : data.Spans := by", "  intro i", "  fin_cases i"]
    basis, echelon = [], []
    for i,r in enumerate(rows):
        x = [F(a) for a in r[:-1]]
        for k,v in echelon:
            x = [a-x[k]*b for a,b in zip(x,v)]
        if any(x):
            j = next(j for j,a in enumerate(x) if a)
            echelon.append((j,[a/x[j] for a in x]))
            basis.append(i)
        if len(basis) == 15:
            break
    for j in range(15):
        w = solve(rows,basis,[int(i==j) for i in range(15)])
        a = denominator(w)
        lines += [f"  · refine ⟨{a},{terms(w,a)},?_⟩; kernel_fact"]
    ops = list(map(compound,matrices()))
    for i,r in enumerate(rows):
        lines += [f"private theorem row{i} : ∀ j, j < 8 → ∃ a w,",
                  f"    data.good {i} (image j (data.v {i})) a w = true := by",
                  "  intro j hj", "  interval_cases j"]
        for j,m in enumerate(ops):
            w = solve(rows,proof[j][i],image(r[:-1],m))
            a = denominator(w)
            lines += [f"  · refine ⟨{a},{terms(w,a)},?_⟩; kernel_fact"]
    lines += ["theorem complete (j : ℕ) (hj : j < 8) : data.Verified (image j) := by",
              "  intro i hi", f"  change i < {n} at hi", "  interval_cases i"]
    lines += [f"  · exact row{i} j hj" for i in range(n)]
    lines += ["#print axioms complete", "#print axioms spans", "end GlobalEnvZ.Area.Cert", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    (out / "AreaOperators.lean").write_text(operators())
    (out / "AreaGenerated.lean").write_text(emit())
