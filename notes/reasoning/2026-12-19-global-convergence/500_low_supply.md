# 500. Global stability at low effective phosphate supply

**Theorem** ([low_supply](lean/NetSlowCoreBoundaryWindowLowInputUnified.lean)).
Fix positive sensor and regulator totals E,R and arbitrary positive
values of the eight rates other than ATP capture C, dissociation D
and autophosphorylation F. There exists q > 0 such that

    Q = CF/(D+F) ≤ q

suffices for global asymptotic stability of the positive equilibrium
for **all** positive C,D,F and every dilution m ≥ 0. Positive growth
allows every nonnegative start. At zero growth fix the totals and
exclude the absorbing corner. Attraction is uniform on compact sets
of admissible starts at fixed parameters.

**Uniform version** ([supply_cutoff](lean/NetSlowCoreBoundaryWindowLowInputUnified.lean)).
Allow the removal association rate K to vary too. Given any positive
upper bound on K and any ceiling Ymax < R on the undiluted set point
Y, a common q works. This includes the prescribed-output result 499.
The cutoff can depend on both bounds and the remaining rates and totals.

At zero-growth equilibrium, Q is phosphorylation flux per unit free
EnvZ. The theorem separates this quantity from ATP occupancy and the
time scale of ATP exchange. For instance, scaling C,D,F together
towards zero preserves their ratios. The ATP-bound to free EnvZ ratio
C/(D+F) can then remain large while supply falls, even at fixed K.
The result does not quantify the relaxation rate, locate measured
kinetics relative to q, or establish stability at arbitrary supply.

## Proof

Use 499 for small K and 498 when min(C,F)/(D+F) is small. In the
remaining region K is bounded below, so Y = AQ(N+O)/(BKO) is small,
and F/(D+F) is bounded below, so C is small too. The new
[narrow_cutoff](lean/NetSlowCoreBoundaryWindowLowInputCeiling.lean)
handles small C and Y independently of D,F. It uses two cancellations.

1. Put l = C/(A+B+m), n = lA/O. Introduce the
   [linear functional](lean/NetSlowCoreBoundaryWindowLowInputOffset.lean)
   X = t − l(a+h) + n(r−p). Its derivative is

       X' = l(A+m)(E−p−c) − [l(A+m)+D+F+m+nF]t + nm(R−r+p).

   The last term in X cancels the removal complex h in the derivative
   since (r−p)' = Oh−Ft+m(R−r+p). Both l and n are small.
   Comparing extrema controls the [range of t](lean/NetSlowCoreBoundaryWindowLowInputRange.lean)
   by max(p+c) plus a small error, and the [deviation from equilibrium](lean/NetSlowCoreBoundaryWindowLowInputDeviation.lean)
   by small donor deviations and a small multiple of the full deviation.
   These two bounds replace the use of small K at different stages of 499.

2. Subtract (1−ε/100)βh from the test functional in 499, where
   β = O/(N+O). This reduces the contribution of h to the comparison
   error and introduces positive removal terms in the derivative.
   At a sufficiently low minimum, the [derivative estimate](lean/NetSlowCoreBoundaryWindowLowInputCost.lean)
   gives εy ≤ 102Y and 100h ≤ εE, as well as the donor bounds.
   Choose ε small and then Y small enough that 102Y+ε²E ≤ εR.
   The [free OmpR reserve](lean/NetSlowCoreBoundaryWindowLowInputNarrow.lean)
   at the weighted donor peak follows by cancellation with the range
   bound. The [convergence argument](lean/NetSlowCoreBoundaryWindowLowInputClosure.lean)
   uses the deviation estimate above and the earlier removal estimate
   with a gain chosen for the given upper bound on K.
