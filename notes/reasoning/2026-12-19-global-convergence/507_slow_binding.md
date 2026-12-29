# 507. Slow transfer binding allows unrestricted abundance and target ratios under growth

[Lean theorem slow_bind](lean/NetSlowCoreBoundaryWindowLowInputSlowBind.lean).
Write Q = CF/(D+F), G = Q/(1+B/A+C/(D+F)), j = J/(I+J).
For 0 < r ≤ 1 ≤ T there is q > 0 depending only on r,T.
For positive rates and totals suppose B/A and N/O lie in [r,T] and

    Q ≤ q min(A,O),    b(R+E) ≤ q(I+J),    jbE ≤ q(G+m).

Then the positive equilibrium is globally asymptotically stable at
m > 0 for all nonnegative starts. At m = 0 require Y < R and
start with the prescribed totals outside the absorbing corner.
At fixed parameters attraction is uniform on compact sets of admissible starts.

The second inequality limits binding relative to transfer complex exit.
The third compares effective transfer capacity per regulator with donor
replenishment and dilution. Using G alone on the right gives one test
for every dilution where the positive equilibrium exists.
The test allows arbitrary E/R by taking b sufficiently small. At positive
dilution it permits Y below, at or above R, with no condition on removal
association K. Neither J nor I is required to be comparable to A or O.
This gives a regime where even crossing the undiluted threshold need
not cause loss of convergence. It gives no fitted cutoff or relaxation time.

## Argument

In the [two donor comparisons](lean/NetSlowCoreBoundaryWindowLowInputSeparation.lean)
of 505, let M be the largest absolute species deviation on the invariant core,
and let v be the equilibrium. Replace the reserve estimate by

    jb p ≤ η(jb v₄ + G + m).

This follows either from the old reserve condition or directly from p ≤ E
and the last rate test, as shown in [rare_dual](lean/NetSlowCoreBoundaryWindowLowInputRare.lean).
At a large [forward peak](lean/NetSlowCoreBoundaryWindowLowInputForward.lean)
the dilution term absorbs mηM, and G ≤ F allows an adverse ATP complex
deviation of at most ηM in the signed estimate. At a
[reverse peak](lean/NetSlowCoreBoundaryWindowLowInputReverse.lean) of the
corrected stock Z, split off the trivial case |ΔZ| < ηM. Otherwise
dilution again absorbs mηM. The errors in the two comparisons are now
6ηM and 8ηM, within the existing separation bound 20η < δσ.
The [rigidity argument](lean/NetSlowCoreBoundaryWindowLowInputComparison.lean)
then applies with only the equilibrium existence condition.
