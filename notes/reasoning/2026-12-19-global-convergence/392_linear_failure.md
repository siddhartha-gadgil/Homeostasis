# The mobile pool on a hypothetical unstable core

[linear_failure](lean/NetSlowCoreThinLinear.lean) sharpens the
vanishing statement of [388](388_thin_failure.md) to a linear bound.
In the same window P, for sufficiently small η and positive growth,
failure of global asymptotic stability implies

    m < driftCost(2P) η,
    Z ≤ thinPoolCost(P) (1+driftCost(2P)) η Y

everywhere on every compact invariant core. Thus after normalizing
concentrations by the closed set point, all four mobile sensor
concentrations are O(η) in the remaining case of [123](123_uniform_slow.md).

## Proof

Adjoin the equilibrium. By [391](391_offset_global.md),
w=m+Kβa* < driftCost(2P) η, so we can assume m≤1.
Enlarge the window in [388](388_thin_failure.md) to ensure Z≤Y
and hence, using the enlarged bound also for factor Z, y≤2Y.

The reverse set point inequality and 1/O≤P give
a*≤reserveCost(P) w Y. At equilibrium h*≤2P⁴a*,
z*≤P(2+2P⁴)a* and t*≤Pz* by the removal, a+h and t balances.
This [bounds Z*](lean/NetSlowCoreThinReserveScale.lean) by
equilibriumCost(P) a*.

The sum M of the five absolute deviations is at most 6Y.
The shifted sensor estimate of 391 with L=6ηY and W=6wY+L gives
[a≤adpCost(P)(η+w)Y](lean/NetSlowCoreThinMobileScale.lean).
Use this directly in the first cumulative peak inequality of
[389](389_closed_uniform.md) to bound K a |Δy|. Since Ky*≤2P⁴(N+O),
the [unshifted inequalities](lean/NetSlowCoreThinPoolScale.lean)
then give Z≤thinPoolCost(P)(η+w)Y as required.
