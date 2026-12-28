# A necessary displacement of the removal complex

Fix the exchange window W of [396](396_uniform_slow.md), l>0 and U>0.
Take positive growth, l≤θ=y*/Y≤1−l and 2/J≤U. Suppose

    m(N+O) ≤ KE centerLimit(W).

This inequality holds on failure by [400](400_center.md).
Normalize the centered rows by their largest absolute weighted
deviation M on a compact invariant core, using weight θ at row 4 and
one elsewhere. Choose the sign of c=±1/M to make an extremal row
positive. The [extremum argument](lean/NetSlowCoreAxisExtremum.lean)
produces a stationary zero deficit whenever the core contains a point
distinct from equilibrium.

For every δ>0, [interior_necessary](lean/NetSlowCoreAxisNecessary.lean)
gives a common e>0 such that if

    KE [centerLimit(W)+W(4+4W)/l] ≤ e(N+O),

then at every such stationary zero

    c Δh > 1/2,       |c ΔZ| ≤ δ.

Here h is the removal complex and Z=a+z+t+h. A candidate failure must
therefore redistribute sensor within this pool even while the net
pool deviation is arbitrarily small on the normalized scale. This
constraint concerns deviations at selected extrema, not steady
concentrations or measured cellular thresholds.

## From the physical equations to the comparison

Use any error allowance ε≤e satisfying the same dosage condition with
ε in place of e. The [budget](lean/NetSlowCoreAxisBudget.lean) implies

    KE β centerCost(k,m) ≤ (ε−m)(1−θ).

By [400](400_center.md), the [normalized forcing](lean/NetSlowCoreAxisError.lean)
and dilution together cost at most ε. The [exact row equations](lean/NetSlowCoreAxisBox.lean)
give the centered Box and v'≥−ε when v≤min(q,t,l), in the deficit
notation of [405](405_six_deficits.md). The difference v−q equals
−c(1−θ)Δcomplex for the phosphate transfer complex. Thus [403](403_transfer_deviation.md)
gives [q'≤2 pulseCost(k,m)+ε](lean/NetSlowCoreAxisRate.lean), uniformly
bounded even for large J. Consequently [interior_uniform](lean/NetSlowCoreAxisPhysical.lean)
makes the four-state average small at a zero of any deficit.

The [upstream and average estimates](lean/NetSlowCoreAxisNear.lean)
then make q and t small. We have (1−θ)c ΔZ=t−q. All incoming terms
at a zero deficit are nonnegative, and dilution contributes strictly
positively, forcing [c Δy<0](lean/NetSlowCoreAxisSign.lean).
Finally (1−θ)c Δ(y+h)=1−θ−q plus the nonnegative deficit in row 4.
For q≤(1−θ)/2 this yields [c Δh>1/2](lean/NetSlowCoreAxisDemand.lean).

The remaining problem in this range is to bound the internal
redistribution using the dynamics of the physical sensor species.
