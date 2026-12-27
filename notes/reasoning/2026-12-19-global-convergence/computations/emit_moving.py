"""Reconstruct signed endpoint weights for the moving directions in note 141."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys
from price_tools import solve, denominator, terms
from emit_delivery import basis_indices

unit, raw, fixed, moving = json.loads(Path(__file__).with_name("moving_capture.json").read_text())
vs = [(a, z, t, h, c+r, c) for a, z, t, h, c, r in raw]
assert len(vs) == 390 and unit > 0 and unit % 10 == 0
params = list(product((0, 4), (0, 2)))


def vertex(a, h, d, x, y):
    return tuple(v*unit//10 for v in (a, x-2*a-2*h, a-d, h, 10+d//2-x, y-x))


start, finish = [vs+[vertex(a, h, 2, 0, y) for a, h in params] for y in (0, 1)]
paired = [v+w for v, w in zip(finish, start)]
idx = {tuple(sign*x for x in v): (i, sign) for i, v in enumerate(vs) for sign in (-1, 1)}


def target(i, j, s):
    v = (finish if s else start)[i]
    a, z, t, h, w, c = v
    cp = -a-z-t-h
    if j in (4, 5):
        rel = 2*finish[i][5]
        binding = a if j == 5 else 0
        return (99*a+z+2*h-binding, 98*z+a+t+rel, 98*t+z, 98*h+binding, 100*w+h-rel, 99*c+cp-rel)
    if j == 6:
        return (97*a, 98*z, 98*t, 98*h+a, 98*w, 98*c)
    y = {0: (a+h+w, z, t, -w, w, c), 1: (a, z, t, h, w, w),
         2: (a, z, t, h, w, cp), 3: (a, z, t, h, w, F(s*cp, 2)),
         7: (a, z+c, t, h, w-c, 0)}[j]
    return tuple(100*x for x in y)


def face(v):
    a, z, t, h, w, _ = v
    return abs(3*a+2*z+t+4*h+2*w) == 2*unit


def normalized(basis, support, y):
    return solve(basis, support, [F(t, 100) for t in y])


def fixed_weights():
    seen = {}
    for j in [0, 1, 2, 7, 3, 4, 5, 6]:
        for i, v in enumerate(vs):
            if j == 3 and face(v):
                continue
            y = target(i, j, 0)
            if any(y) and y not in seen:
                seen[y] = normalized(vs, fixed[len(seen)], y)
    assert len(seen) == len(fixed)
    return seen


def moving_weights():
    data = {}
    supports = iter(moving)
    for i, (a, _) in enumerate(params, 390):
        data[i, 0] = normalized(vs, next(supports), target(i, 0, 0))
        for j in ([4, 6] if a else [6]):
            data[i, j] = normalized(paired, next(supports), target(i, j, 1)+target(i, j, 0))
    assert next(supports, None) is None
    return data


def bracket(i, j, low):
    y = [F(x, 100) for x in target(i, j, 0)]
    sign = 1 if 3*y[0]+2*y[1]+y[2]+4*y[3]+2*y[4] > 0 else -1
    a, z, t, h, w, _ = [x*10*sign/unit for x in y]
    d, x = a-t, z+2*(a+h)
    assert x in (0, 10+d/2)
    bottom = low == (sign == 1)
    weights = []
    for A, H, D in product((0, 4), (0, 2), (0, 2)):
        coef = (a/4 if A else 1-a/4)*(h/2 if H else 1-h/2)*(d/2 if D else 1-d/2)
        if not coef:
            continue
        assert coef > 0
        X = 10+D//2 if x else 0
        if bottom and not X and D:
            index, orientation = 390+params.index((A, H)), 1
        else:
            index, orientation = idx[vertex(A, H, D, X, D//2 if bottom else 10+D//2)]
        weights.append((index, sign*orientation*coef))
    return weights, weights


def weights(i, j, low, old, extra):
    if i < 390:
        if j != 3:
            x = old.get(target(i, j, 0), [])
            return x, x
        if not face(vs[i]):
            x = old.get(target(i, 3, 0), [])
            y = old.get(target(i, 2, 0), [])
            return x, [(k, a/2) for k, a in x+y]
    elif j == 0:
        y = target(i, j, 1)
        return extra[i, j], (old[y] if y in old else [(k, -a) for k, a in old[tuple(-x for x in y)]])
    elif (i, j) in extra:
        return extra[i, j], extra[i, j]
    return bracket(i, j, low)


def encode(i, j, low, old, extra):
    x, y = weights(i, j, low, old, extra)
    for s, w in enumerate([x, y]):
        v = finish if s else start
        assert sum(abs(a) for _, a in w) <= 1
        diff = [sum(100*a*v[k][t] for k, a in w)-value for t, value in enumerate(target(i, j, s))]
        assert not any(diff[:5]) and (diff[5] <= 0 if low else diff[5] >= 0), (i, j, low, diff)
    a = denominator(x+y)
    return f"⟨{a},{terms(x,a)},{terms(y,a)}⟩"


def emit():
    old, extra = fixed_weights(), moving_weights()
    lines = ["import MovingData", "namespace GlobalEnvZ.Priced.Moving.Generated",
             "def start : ℕ → Row"]
    for i, v in enumerate(start):
        lines.append(f"  | {i} => !{list(v)}")
    lines += ["  | _ => 0", "def finish : ℕ → Row"]
    for i in range(390, 394):
        lines.append(f"  | {i} => !{list(finish[i])}")
    lines += ["  | i => start i", "def frame : Frame := ⟨start,finish,394,390⟩",
              "def base : Data := ⟨390,start,fun _ _ => 1⟩",
              "theorem axes : ∀ i : Fin 6, ∃ a w, base.axis i a w = true := by",
              "  intro i", "  fin_cases i"]
    basis = basis_indices(vs)
    for i in range(6):
        w = solve(vs, basis, [int(j == i) for j in range(6)])
        a = denominator(w)
        lines.append(f"  · refine ⟨{a},{terms(w,a)},?_⟩; kernel_fact")
    for i in range(394):
        n = 8 if i < 390 else 7
        lines += [f"private theorem row{i} : frame.matchCols {i} = true ∧",
                  f"    ∀ j, j < {n} → frame.rows {i} j := by",
                  "  refine ⟨by kernel_fact,?_⟩", "  intro j hj", "  interval_cases j"]
        for j in range(n):
            lo, hi = [encode(i, j, low, old, extra) for low in (True, False)]
            lines += [f"  · refine ⟨{lo},{hi},?_,?_⟩ <;> kernel_fact"]
    lines += ["set_option maxHeartbeats 2000000 in",
              "theorem complete : frame.certified := by", "  intro i hi",
              "  change i < 394 at hi", "  interval_cases i"]
    lines += [f"  · exact row{i}" for i in range(394)]
    lines += ["#print axioms complete", "end GlobalEnvZ.Priced.Moving.Generated", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    (out / "MovingGenerated.lean").write_text(emit())
