# 492. Small ATP capture at arbitrary totals and prescribed set point

Assume positive rates and positive protein totals E,R with

    B ≥ 20 max(A,F),   min(J,O) ≥ 20F.

Write b_eff = bJ/(I+J). For δ > 0 set

    L = max(δ,7E,2R/9+E),
    C₀(δ) = δ²(D+F) min(1, δ b_eff/(8F)) / (3L²).

This is positive and independent of C, K and N. The
[cutoff lemma](lean/NetSlowCoreBoundaryWindowMobileFamily.lean)
follows from 491 by bounding Y by R in the denominator.

**Theorem** (fixed_target). Choose 0 < δ < R. For every
0 < C ≤ C₀(δ) and every target 0 < y ≤ R−δ, set

    K = ACF(N+O)/(B(D+F)Oy).

The undiluted set point equals y. At every m ≥ 0 the positive
equilibrium is globally asymptotically stable, with attraction
uniform on compact sets of admissible starts at fixed parameters.
All nonnegative starts qualify at positive growth. At zero growth
fix the totals and exclude the absorbing corner. The proof updates K
by the factor Y/y, giving the displayed value and exactly Y_new = y.

**Theorem** (small_capture). Keeping all other rates fixed, there
exists a positive cutoff such that every smaller positive C gives
the same stability conclusion for all m ≥ 0. Indeed if C_old and
Y_old denote the original capture rate and set point, take the
minimum of C₀(R/2) and R C_old/(2 Y_old). The new set point is
at most R/2 by linearity.

Both theorems are [formalized here](lean/NetSlowCoreBoundaryWindowMobileFamily.lean).
The first separates low ATP occupancy from a low undiluted output.
It allows any fraction of total OmpR strictly between zero and one
at zero growth, even when OmpR is less abundant than EnvZ. K is
the association rate for the removal complex. This mathematical
family does not establish independent experimental control of the
rates, adaptation under dilution or a uniform relaxation time.
