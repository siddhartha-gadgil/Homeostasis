# Global stability in a common relative band across rate and dosage ranges

[uniform_band](lean/NetSlowCoreBoundaryBand.lean) fixes any compact
set of positive kinetic rates, nonnegative growth and positive totals.
There is one δ > 0 such that throughout this set

    m < δ A,     R < (1+δ) Y(k)

imply global asymptotic stability of the positive equilibrium. Here
A is k 0 and Y is the undiluted free OmpR-P set point. As usual
at m = 0 require R > Y, prescribed totals and exclusion of the
absorbing corner. For positive growth all nonnegative starts qualify.
At each qualifying parameter, attraction is uniform on compact sets
of admissible starts. The relative margin is common to the whole
parameter range. No numerical value or common convergence time is
asserted.

This extends the fixed-rate, fixed-sensor-total result to simultaneous
variation of all rates and both totals, with the threshold moving
with the rates. Thus at sufficiently slow replacement, a failure of
convergence within the chosen ranges would need a definite relative
excess of regulator over the set point. The estimate does not locate a
particular culture relative to that boundary.

At a strictly subcritical closed limit, freeze the linear gauge of
the fixed-rate proof. Its [decay at the corner](lean/NetSlowCoreBoundaryDamping.lean)
dominates the critical stock of the coordinatewise absolute difference.
The sign vector used to differentiate absolute values can jump at zero.
Bound the error by applying the gauge to the absolute perturbation of
the secant field. This continuous bound gives [strict decrease](lean/NetSlowCoreBoundaryLoss.lean)
uniformly on the unit sphere of fixed-total differences. By the
compact projection argument in [444](444_moving_threshold.md), nearby
cores lie in this region. A [maximum diameter](lean/NetSlowCoreBoundaryDiameter.lean)
argument forces each core to be a singleton.

Together with the critical cone proof this gives [local global stability](lean/NetSlowCoreBoundaryRegion.lean)
around each closed parameter point at or below threshold, subject to
the admissibility conditions above. On the compact complement of the
interior of the implication, max(m/A, R/Y − 1) has positive minimum
if that complement is nonempty. This proves the common margin.
