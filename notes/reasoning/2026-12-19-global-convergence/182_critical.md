# 182. Critical relaxation at arbitrary positive rates

[Lean source](../../../LeanTheory/Design/EnvZCritical.lean) in namespace Critical.

On a prescribed class let W weight the six species absent from the fully
phosphorylated corner. The exact drift in drift is
W' = d a (y − s) + m(E+R−W), with d the effective removal coefficient.
For zero dilution and R ≤ s this only gives weak monotonicity.
In particular a can temporarily vanish while precursors remain.

Theorem estimate constructs a strict correction V = W − ε a h − η W F.
The linear precursor functional F has derivative at least W − C a − m F.
The product derivative pays for the residual a² term by using y = R − (R−y).
On any positive compact abundance interval and 0 ≤ m ≤ 1 we get

    W/2 ≤ V ≤ W
    V' ≤ d W max(R−s,0) + m(E+R) − c W².

Thus critical_relaxation gives convergence on and below threshold with
c t W(t) ≤ 2 and W(t) ≤ 2 W(0). At equality W(t) ≥ W(0)/(1+d t W(0)).
The reciprocal tail describes the aggregate, with only an upper estimate
on the free output deficit. Sensor.initial_value supplies global nonnegative
solutions. This regime addresses the depletion of phosphate acceptors in the
model. It makes no claim about the abundance of those acceptors in vivo.

Next target is alignment of differences on compact invariant sets near
the corner to handle positive dilution and slightly supercritical totals.
