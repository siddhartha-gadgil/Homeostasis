# Convergence from partial recovery of bound OmpR-P

Let y be free OmpR-P and h the removal complex. For every fixed
fraction α in [0,1], existence of a limit of y + αh implies convergence
of the full state to its positive equilibrium
([Mixed.limit](lean/NetSlowCoreBoundaryMixLimit.lean)). Assume positive
kinetic rates and totals, nonnegative growth and admissible initial
conditions. At zero growth require the supercritical class.

[Mixed.uniform_readings](lean/NetSlowCoreBoundaryMixTest.lean) gives
one finite schedule of nonnegative offsets and one positive margin ε
common to a compact parameter range and to **all** α in [0,1]. At
each sufficiently late base time, simultaneously for every α, the
solution converges if and only if every scheduled reading differs
from the base reading by at most ε. The offset detecting a change can
depend on α. The baseline and subsequent readings in each comparison
must use the same α. This model allows an unknown fraction of the
complex to contribute to a phosphorylation assay. It requires no
equilibrium calibration. It supplies neither an experimental error
budget nor a time at which a finite observation becomes conclusive.

## Peak comparison

Take a compact invariant set in the failure bundle of [446](446_detector.md)
and suppose y + αh = Y is constant. Free output alone was already
handled, so take 0 < α ≤ 1. Use the cumulative coordinates

    X = a + αh,   Z = X + z,   W = Z + t.

Write + and − for separate maxima and minima. By the joint crossing
theorem h+ > h−. With A,B,C,D,F the sensor rates, K the association
rate, and N,O the dissociation and removal rates, the upper estimates
of [Mixed.peak](lean/NetSlowCoreBoundaryMixPeak.lean) are

    (A+B+m) X+ ≤ B Z+ + (αA − (1−α)m) h+,
    (C+D+m) Z+ ≤ C X+ + D W+ + O h+ + m(E+Y),
    (F+m) W+ ≤ F Z+ + O h+ + m(E+Y).

The lower estimates reverse all inequalities. For the
[first estimate](lean/NetSlowCoreBoundaryMixFirst.lean), compare
the point attaining X+ to the point attaining h+. At the former
both a and y are at least as large. Use the resulting order of Kay
and the stationary h balance at the latter. This works regardless
of the sign of the coefficient of h+.

Multiply each upper bound by h−, subtract the lower bound times h+,
and denote the differences by ΔX, ΔZ and ΔW. The terms in h cancel.
If ΔX > 0, the first row gives ΔZ > ΔX, the third gives ΔW ≤ ΔZ
and the second contradicts these two comparisons
([Mixed.order](lean/NetSlowCoreBoundaryMix.lean)).
Yet at the extrema of h, Kay = (N+O+m)h. Free output is strictly
smaller at h+ than at h−. Positivity of a and the stationary balances
therefore give X(at h+) h− > X(at h−) h+, forcing ΔX > 0
([Mixed.ratio](lean/NetSlowCoreBoundaryMixRatio.lean)). This
[excludes constant readings](lean/NetSlowCoreBoundaryMixVary.lean).

Compactness of the product of the observation family with complete
trajectories gives [finite offsets](lean/NetSlowCoreBoundaryDifference.lean).
Projecting the compact set of missed readings gives
[transfer to forward solutions](lean/NetSlowCoreBoundaryChange.lean)
even if the fraction changes between windows. Both arguments apply
to any compact, jointly continuous family of observations for which
constancy is excluded on every invariant subset of the failure bundle.
