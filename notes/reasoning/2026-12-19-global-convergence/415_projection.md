# Uniform velocity and a monotone graph at high removal association

Use positive rates and totals, nonnegative growth m, and a positive
equilibrium v on the prescribed totals. Let P bound A,B,C,D,F,N,O,m
above. Write M for an upper bound on every absolute species deviation
from v throughout a compact invariant core. Write K for the association
rate of free ADP-bound EnvZ a and free OmpR-P y.

## All eight velocities

Every [species velocity](lean/NetSlowCoreAbundantVelocity.lean) is
bounded by 10PM. In particular, this bound is independent of b,I,J,K.
At a nontrivial core we can [choose a complete trajectory](lean/NetSlowCoreAbundantPath.lean)
attaining the maximum absolute deviation at time zero. After division by
this maximum the deviations lie in the unit cube, attain absolute value
one in at least one coordinate, and are 10P-Lipschitz.

Indeed [403](403_transfer_deviation.md) bounds the deviations of the
net transfer and delivery fluxes by 2PM via the two inputs in its peak
test. Now [378](378_product.md) applies with the new delivery bound,
giving [K|ay−a*y*|≤5PM](lean/NetSlowCoreAbundantProduct.lean) without
any smallness requirement on transfer speed. Substitute in the rows.

## A finite graph approximation

[abundant_projection](lean/NetSlowCoreAbundantProjection.lean) uses in
addition the window of [411](411_uniform_axes.md) and its assumptions on
the class. On failure of global stability, for sufficiently large R/E
and for every 0<ε≤1 and sufficiently large KE depending on P and ε, the
following holds. For any admissible core and any M>0 as above write

    x=(a−a*)/M,   y₁=(y−y*)/M,   d=x−y₁.

There is one nondecreasing 1-Lipschitz function φ on the real line
with φ(0)=0 such that everywhere on the core

    |x−φ(d)| ≤ ε,   |y₁−(φ(d)−d)| ≤ ε.

The two free concentrations therefore approach opposite monotone
functions of their difference. This holds also at arbitrarily small
amplitudes. No approximation of their derivatives is asserted.

For the [pair comparison](lean/NetSlowCoreAbundantOrder.lean), if a
and y both increase by more than εM between two points, then the
product increase is at least εM times either final concentration.
Thus εKa and εKy are at most 10P there, and ε²KM≤10P. In particular
ε²K(a*+y*)≤40P. When this is violated, take the upper envelope of
the [ramps](lean/NetSlowCoreAbundantEnvelope.lean)
a(u)−max(0,a(u)−y(u)−r) over the core with v adjoined. At r=a−y
the envelope is between a and a+εM. Subtract its value at equilibrium
and rescale to obtain φ.

Finally [413](413_abundant_reduction.md) gives r*≥R/2 and ℓ≤L at
high abundance on failure. The [steady filter](lean/NetSlowCoreAbundantTransit.lean)
gives p*+c*≤2ℓFt*. The steady sensor balances imply
[E≤C(a*+h*)](lean/NetSlowCoreAbundantInventory.lean) with
C=1+(1+(1+2LP)P)2P². If K(a*+y*)≤q then h*≤Pqa*, so
[KE≤C(1+Pq)q](lean/NetSlowCoreAbundantScale.lean). Take q=40P/ε².

This gives the graph step of [127](127_finite_abundance.md) at finite
parameters. Excluding nonzero limiting paths remains separate.
