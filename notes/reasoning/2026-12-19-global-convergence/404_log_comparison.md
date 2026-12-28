# Simultaneous control of four centered deficits

[LogScale.compare](lean/NetSlowCoreAxisLogApply.lean) gives a common
smallness test for four centered sensor deficits under the balance and
bound hypotheses of [LogScale](lean/NetSlowCoreAxisLogScale.lean).
For a compact invariant set satisfying the centered Box estimates,
take the four deficits in order h/θ,a,z,t, add the positive error
allowance ε to each and divide by three to obtain f. Assume h≤2θ
and ε≤1. Write π for the four weights and D=Σπᵢfᵢ/(4P).
For every δ>0, if any fᵢ is below the common cutoff, then D<δ
at the same point. Hence every fⱼ is at most 4Pδ/c by
[the mean bound](lean/NetSlowCoreAxisLogMean.lean).

The [comparison proof](lean/NetSlowCoreAxisLogCompare.lean) maximizes

    16P log D − Σπᵢ log fᵢ.

On a path through the maximum the derivative vanishes.
[Weighted row identities](lean/NetSlowCoreAxisLogRows.lean) pair the
two directions of each internal edge. In the logarithmic derivative
their contribution is a positive conductance times x/y+y/x−2.
[Keeping one ratio](lean/NetSlowCoreAxisLogDissipation.lean) and using
D'≤1 bounds each adjacent ratio by a constant times 1/D there.
At least one entry is at least D. Three edges thus give a common
lower bound proportional to D⁴ at the maximum. This bounds the
maximum itself because the total weight is at most 4P.

This step needs no upper bound on internal edge conductances.
Applying it uniformly in [125](125_uniform_axes.md) still requires
constructing the weights for the kinetic window, incorporating the
transfer rows and recovering the free output.
