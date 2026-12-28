# Output recovery at positive dilution

Write a and y for ADP-bound EnvZ and free OmpR-P, v for the
equilibrium, Δ for deviation from v, Y for the closed set point,
and λ=Kβ. Put w=m+λa*. At either extremum of W on a compact
invariant core, subtract the equilibrium balance to obtain

    w ΔW = λa*(ΔW+Δy) + λ Δa (y−Y).

Thus a bound D on the four cumulative sensor deviations of
[389](389_closed_uniform.md) and a bound B on |λ Δa (y−Y)|
at the two extrema give the [extremum estimate](lean/NetSlowCoreThinDrift.lean)

    w |ΔW| ≤ w (1+factor) D + B.

The same inequality holds throughout the core. By conservation
and differencing the cumulative coordinates, the maximum M of
the sum of absolute deviations of a,z,t,h,y then satisfies

    w M ≤ w (9+2 factor) D + B.

See [drift_recovery](lean/NetSlowCoreThinRecovery.lean). This
estimate holds for every nonnegative dilution, without a
positive lower bound on m or on the mobile sensor pool.

## A necessary change in ADP-bound EnvZ

Assume the exchange window P, K y* ≤ P⁴(N+O), η≤d, Z≤dY,
factor d≤1 and 2(9+2 factor) swingCost(P) d < 1. Use the usual
exclusion of the absorbing corner at zero dilution. Then
D=swingCost(P)dM is admissible by [389](389_closed_uniform.md),
and the output bound y≤Y+factor Z implies |y−Y|≤Y.
If M>0, [adp_necessary](lean/NetSlowCoreThinNecessary.lean)
gives an extremum of W with

    2 λ Y |Δa| > (m+λa*) M.

This localizes the remaining problem to controlling the free
ADP-bound sensor variation. The cumulative bound alone only
gives |Δa|≤2D, which can be too large when both m and a* are
small. A possible refinement is to subtract the response of the
removal complex to changes in pooled output from each cumulative
coordinate before estimating their maxima.
