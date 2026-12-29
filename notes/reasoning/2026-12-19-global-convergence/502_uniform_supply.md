# 502. Uniform low-supply stability across transfer speeds and total abundances

**Theorem** ([uniform_supply](lean/NetSlowCoreBoundaryWindowLowInputUniform.lean),
[RangeData](lean/NetSlowCoreBoundaryWindowLowInputCutoffs.lean)).
In fixed model units, for every r > 0 and T there is q > 0 such that
all positive rates and totals satisfying

    E,R,A,B,J,N,O in [r,T],    I ≤ T,    Y + r ≤ R,
    Q = CF/(D+F) ≤ q,          Q ≤ q b

give global asymptotic stability of the positive equilibrium for all
dilutions m ≥ 0. For m > 0 all nonnegative starts are included. At
m = 0 use the stated totals and exclude the absorbing corner. The
uniformity concerns the kinetic cutoff, with no uniform settling time.

Here b is association of phosphorylated EnvZ with unphosphorylated
OmpR, I dissociation and J transfer catalysis. N and O describe
release and catalysis on the removal branch. A,B govern ADP exchange.
K is unrestricted subject to Y = AQ(N+O)/(BKO) ≤ R−r.

The same guarantee holds across ranges of sensor and regulator
abundance and rate uncertainty. It permits arbitrarily fast transfer
association and arbitrarily slow association if supply falls with b.
Dissociation I can approach zero. In particular the theorem does not
require a positive lower bound on the undiluted output or a separation
of ATP time scales. It still requires a positive regulator reserve
and low supply in the indicated units. It gives no measured cutoff.

## Proof

The earlier donor bound was multiplied by b, losing uniformity for
fast association. Retaining the [weighted pool bound](lean/NetSlowCoreBoundaryWindowLowInputPool.lean)
gives p+(1−w)c ≤ U with w ≤ 1/2. The ATP excursion argument then
yields a lower bound εE/2 on free OmpR throughout the invariant core.
At a maximum of phosphorylated sensor p the equation gives

    b p εE/2 ≤ QE + 2 I U.

Combining this with p ≤ U gives [b p ≤ min(1,b)L](lean/NetSlowCoreBoundaryWindowLowInputAssociation.lean)
for a suitable L ≥ U. This factor matches the b dependence in the
[donor deviation estimates](lean/NetSlowCoreBoundaryWindowLowInputTransfer.lean).
The two smallness conditions on Q suffice on both sides of b = 1.

The [scale choice](lean/NetSlowCoreBoundaryWindowLowInputCutoffs.lean)
uses strict inequalities at zero, successively choosing positive
constants depending only on r,T. The [selection](lean/NetSlowCoreBoundaryWindowLowInputSelection.lean)
and [three cases](lean/NetSlowCoreBoundaryWindowLowInputPaths.lean)
cover small min(C,F)/(D+F), small C with weak removal binding, and
small C with sufficiently low output. The last two use the shifted
ATP excursion estimates of 499 and 500.
