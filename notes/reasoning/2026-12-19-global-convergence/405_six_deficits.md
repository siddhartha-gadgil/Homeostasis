# Uniform propagation from any of the six centered deficits

[log_uniform](lean/NetSlowCoreAxisLogUniform.lean) extends
[404](404_log_comparison.md) to include the transfer states. Write
q,z,a,t,h,v for the six nonnegative deficits in row order. Fix an
exchange window W as in [396](396_uniform_slow.md), a positive
lower bound on θ≤1, and positive constants C,U,s. Assume the centered
Box inequalities with error ε>0, h≤2θ, and

    q'≤C,   2/J≤U,   v'≥−ε whenever v≤min(q,t,s).

For every δ>0 a single e>0 suffices for all these systems. If ε≤e
and any of q,z,a,t,h/θ,v is at most e then the weighted average D
from 404 is less than δ at that point. This controls the four
internal deficits via 404 and q via the estimate below. There is no
conclusion that v is small whenever q is small.

## Weights and comparison

Write ρ for the sensor ratio, τ for the return fraction, and A,B,C₀,D₀,F
for the first five rates. The [weights](lean/NetSlowCoreAxisLogWindow.lean)
are θ Bρ/O, B/A, 1, C₀τ/(D₀+F). The identity
Bρ=C₀F/(D₀+F) and the lower bound C₀/(D₀+F)≥1/(W+W²)
give uniform lower bounds on all weights and edge conductances.
Write P for their weight upper bound and c for the common lower bound.
With α a positive lower bound on Bρ/(12P), the
[mean derivative](lean/NetSlowCoreAxisLogSlope.lean) satisfies

    α q − (P/c)D − ε ≤ D' ≤ q − α z + ε.

The [upstream estimate](lean/NetSlowCoreAxisLogUpstream.lean) gives
q²≤L D+2Lε for Lα≥2C+2P/c+1.

## Transfer at arbitrary speed

Maximize D+2q/J−B₁ min(q,v) with a large penalty B₁≥U.
If D≥δ at a point with sufficiently small min(q,v), the maximum
is at least δ/2. There D+2q/J≥δ/2, so the upstream estimate
forces D above a fixed positive bound for sufficiently small ε.
By 404, z and t then exceed a [common positive threshold](lean/NetSlowCoreAxisLogGuard.lean).
Meanwhile min(q,v)≤(1+2U)/B₁.

At the maximum [an active smooth branch](lean/NetSlowCoreAxisLogPeak.lean)
has derivative zero, including at a tie. If q≤v then q'≥−ε.
If v≤q, choose B₁ large enough that v≤min(t,s), giving v'≥−ε.
In the second case 2q'/J contributes 2(v−q) up to error,
cancelling the positive q term in the upper estimate on D'.
[Both cases](lean/NetSlowCoreAxisLogTransfer.lean) imply

    α z ≤ 2 min(q,v)+(1+2B₁)ε.

Choosing B₁ first and then shrinking ε contradicts the lower bound
on z. The [choice of constants](lean/NetSlowCoreAxisLogChoice.lean)
and [six cases](lean/NetSlowCoreAxisLogSix.lean) are verified in Lean.

For the scarce EnvZ application we still need to supply the Box and
derivative bounds from the physical equations and control the deviation
in bound OmpR-P to recover the sign of free output. The lower bound s
also needs separate attention as θ approaches one.
