# Every remaining limit must move

[moving_obstruction](lean/NetSlowCoreAbundantObstruction.lean)
strengthens [417](417_pooled_limit.md). Any family of failures with
simultaneously arbitrarily large R/E and KE supplies a limiting path
on which at least one of the five pooled derivatives is nonzero at
time zero. Its coefficients lie in the closure of those in the family.
The only stationary point along a limiting path is zero.

## Zero limiting growth

With sensor exchange window P, at mP⁴≤1/2 and free regulator at least
R/2 at equilibrium, the [steady balances](lean/NetSlowCoreAbundantReserveADP.lean)
give E≤Ca* with C depending only on P and the upper bound for ℓ.
Indeed h*≤P²t*≤P³z*≤P⁴(a*+m(a*+h*)). Apply the inventory bound of
[415](415_projection.md). Write M for the displacement scale, and
use y≤BE from [413](413_abundant_reduction.md). The product bound gives

    |Δy|/M ≤ C(5P/(KE)+B|Δa|/M).

Therefore at [zero limiting growth](lean/NetSlowCoreAbundantClosedLink.lean)
the normalized output is controlled by the normalized deviation of
ADP-bound EnvZ. This additional constraint matters when the limiting
equations have lost the dilution term.

## Stationary equations

Use normalized deviations and orient so z≥0. Then t≥0. With H=p+c
and j=Ft−mH, the [two transfer rows](lean/NetSlowCoreAbundantStatic.lean)
imply H=ℓ(1+mτ)j and hence j,H≥0, including at ℓ=0. If z>0 the sensor
total gives a+h<0, so Bz=Aa+m(a+h) forces a>0. The graph gives y≤0.
Then h<0 contradicts j=Oh+m(y+h). Thus z=0 and t,H,c,a,h vanish.
The output equation gives my=0 and the extra zero-growth constraint
gives y=0 also at m=0. Both totals then give zero in every coordinate,
contradicting [unit displacement at the origin](lean/NetSlowCoreAbundantStationary.lean).
