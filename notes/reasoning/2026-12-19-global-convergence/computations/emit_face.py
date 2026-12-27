"""Recover quadratic Bernstein weights for the moving dual face in 143."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys

from emit_delivery import basis_indices
from price_tools import denominator, solve, terms
from verify_output_rows import check

W = (F(3, 2), F(1), F(1, 2), F(2), F(1), F(1))
ZERO = (F(0),)*6
BOXES = {"upper": [3, 8, 3, 8], "lower": [2, 3, 2, 8], "near": [0, 2, 2, 8]}


def recover(name, box, face=None):
    table = {ZERO: []}

    def save(rows, idx, y, den):
        key = tuple(F(x, den) for x in y)
        if key not in table:
            coeff = solve(rows, idx, key)
            table[key] = [(i, w*rows[i][-1]) for i, w in coeff]
            assert sum(abs(w) for i, w in table[key]) <= 1

    rows = check(name, box, face, recover=save)
    return rows, table


def normalize(row):
    return tuple(F(x, row[-1]) for x in row[:6])


def transform(v):
    a, z, t, h, c, r = v
    return a, z, t, h, r, c-r


def apply(v, rule, slope=False):
    a, z, t, h, c, r = v
    d, j, g, l, m, q, u = rule
    b = g*(r-c)
    delta = [d*(z-a)+l*(h-a)+b, d*(a-2*z+t)+b, d*(z-2*t)+b,
             d*(2*a-2*h+r)+b+m*(a-h), j*(z-c)+b+m*(a-h)+u*(r-c),
             m*(a-h)+q*(c-r)]
    if slope:
        delta[0] += F(d, 2)
    return tuple(x+y/80000 for x, y in zip(v, delta))


def average(a, b):
    return [(i, x/2) for i, x in a+b]


def linear(a, b):
    return a, average(a, b), b


def emit(name, box=None):
    face, slopes = recover("face", [0, 8, 0, 8])
    box = box or BOXES[name]
    rows, fixed = recover(name, box, face)
    vs = list(map(normalize, rows))
    ds = [normalize(v)[:5]+(F(0),) for v in face]
    n = len(vs)
    lo, hi, left, right = box
    s = F(1, 8) if name == "near" else F(1)
    if name.startswith("band"):
        s = F(800-lo, 800)
    if name == "product":
        s = F(1, 4)
    last = [tuple(x-s*y for x, y in zip(W, v)) for v in ds]
    den = lcm(*(x.denominator for v in vs+last for x in v))

    def integers(v):
        return [int(x*den) for x in transform(v)]

    start = [integers(v) for v in vs+[W]*len(ds)]
    finish = [integers(v) for v in vs+last]
    resets = [(0, 0, 0, 0, 80000, 0, 0), (0, 0, 0, 0, 0, 80000, 0),
              (0, 0, 0, 0, 0, 0, 80000)]
    rules = [(r, r) for r in resets]
    if name.startswith("band"):
        corners = [(j, g) for j in [left, right] for g in [0, j]]
    elif name == "product":
        corners = product([0, 24], [0, 800])
    else:
        corners = product([100*left, 100*right], [100*lo, 100*hi])
    rules += [tuple((800, j, g, l, 0, 0, 0) for l in (800, int(800*(1-s))))
              for j, g in corners]

    def move(v):
        weights = slopes[v[:5]+(F(1),)]
        assert sum(w for i, w in weights) == 1
        return [(n+i, w) for i, w in weights]

    def weights(i, j):
        a, b = rules[j]
        if name == "product" and j >= 3 and i < n and vs[i] != W:
            v = vs[i]
            shift = v[5]-v[4]
            reset = tuple(x+shift for x in v[:4])+v[5:]*2

            def fixed_step(rule):
                d, rate, g, l, *_ = rule
                step = apply(v, (d, rate, 0, l, 0, 0, 0))
                return ([(k, w/2) for k, w in fixed[step]] +
                        [(k, w*F(g, 160000)) for k, w in fixed[reset]] +
                        [(i, F(80000-g, 160000))])

            return linear(fixed_step(a), fixed_step(b))
        if i < n and vs[i] != W:
            return linear(fixed[apply(vs[i], a)], fixed[apply(vs[i], b)])
        k = ds.index(ZERO) if i < n else i-n
        v = ds[k]
        if j == 0:
            return linear(fixed[apply(W, a)], fixed[apply(last[k], b)])
        if j == 1:
            u = (F(3, 4), F(1, 2), F(1, 4), F(3, 4), F(1), F(0))
            shifted = tuple(x-v[4]*y for x, y in zip(v, u))
            base = move(shifted)
            factor = s*v[4]

            def end(t):
                residual = tuple(x-y-t*z for x, y, z in zip(W[:4], u[:4], shifted[:4]))+(0, 0)
                return ([(i, (1-factor)*w) for i, w in base] +
                        [(i, factor*w) for i, w in fixed[residual]])

            return base, average(base, end(0)), end(s)
        def inside(rule):
            d, j0, g0, l0, *_ = rule
            out = []
            for j1, g1, l1 in product([0, 800], repeat=3):
                weight = F(1)
                for x, y in [(j0, j1), (g0, g1), (l0, l1)]:
                    weight *= F(x if y else 800-x, 800)
                if weight:
                    target = apply(v, (d, j1, g1, l1, *rule[4:]), True)
                    out += [(i, w*weight) for i, w in move(target)]
            if name == "product" and j >= 3:
                return average(out, [(n+k, F(1))])
            return out

        return linear(inside(a), inside(b))

    ns = "GlobalEnvZ.Priced.Face."+name.title()
    lines = ["import FaceData", f"namespace {ns}", "open Moving"]
    if name in ("band1", "band3"):
        lines += ["noncomputable section", "set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000"]
    for label, values in [("start", start), ("finish", finish)]:
        lines += [f"def {label} : ℕ → Row"]
        lines += [f"  | {i} => !{v}" for i, v in enumerate(values)]
        lines += ["  | _ => 0"]
    lines += [f"def frame : Frame := ⟨start,finish,{len(start)},{n}⟩",
              "def rule : ℕ → Map × Map"]
    for j, pair in enumerate(rules):
        if name == "product" and j >= 3:
            pair = [tuple(x//2 for x in r) for r in pair]
        a, b = ["⟨"+",".join(map(str, r))+"⟩" for r in pair]
        lines += [f"  | {j} => ({a},{b})"]
    lines += ["  | _ => (⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩)",
              "theorem axes : ∀ i : Fin 6, ∃ a w, (Data.mk frame.fixed frame.start (fun _ _ => 1)).axis i a w = true := by",
              "  intro i", "  fin_cases i"]
    basis = basis_indices(start[:n])
    for i in range(6):
        w = solve(start, basis, [int(j == i) for j in range(6)])
        a = denominator(w)
        lines.append(f"  · refine ⟨{a},{terms(w,a)},?_⟩; kernel_fact")
    lines += ["theorem same : (List.range frame.fixed).all (fun i => (List.finRange 6).all",
              "    (fun j => frame.start i j == frame.finish i j)) = true := by kernel_fact"]
    for i in range(len(start)):
        lines += [f"private theorem row{i} : ∀ j, j < 7 → ∃ w,",
                  f"    checked frame (rule j).1 (rule j).2 {i} w = true := by",
                  "  intro j hj", "  interval_cases j"]
        for j in range(7):
            x, y, z = weights(i, j)
            d = denominator(x+y+z)
            lines += [f"  · refine ⟨⟨{d},{terms(x,d)},{terms(y,d)},{terms(z,d)}⟩,?_⟩",
                      "    kernel_fact"]
    lines += ["theorem complete (j : ℕ) (hj : j < 7) : Valid frame (rule j).1 (rule j).2 := by",
              "  intro i hi", f"  change i < {len(start)} at hi", "  interval_cases i"]
    lines += [f"  · exact row{i} j hj" for i in range(len(start))]
    if name in ("band1", "band3"):
        lines += ["end"]
    lines += ["#print axioms complete", f"end {ns}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    for name in BOXES:
        (out / f"Face{name.title()}.lean").write_text(emit(name))
    (out / "FaceProduct.lean").write_text(emit("product", [0, 3, 0, 3]))
