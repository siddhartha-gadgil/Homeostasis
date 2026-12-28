# Linear sensor dosage test uniform over removal dissociation

[center_global](lean/NetSlowCoreAxisCenterGlobal.lean) sharpens the
dependence on removal dissociation in the linear test of [189](189_centered_supply.md).
Use Y for the closed set point, K for removal association,
L=N+O and β=O/L. For arbitrary positive rates, totals and growth put

    C₀=4+4C/(D+F+m),    G=Kβ C₀(1+KY/L).

If (F/Y+G)E<m then the positive equilibrium is globally asymptotically
stable from every nonnegative start. There is no bound on OmpR dosage
or transfer kinetics. In particular the test depends on binding through
K/L, even for large N. This accounts for the possibility that many
binding events release the regulator without removing its phosphate.
It is a sufficient condition only. For small N the test of 189
can give a better constant.

In the exchange window of 396, [center_failure](lean/NetSlowCoreAxisCenterLimit.lean)
gives the necessary condition for failure

    m(N+O) ≤ K E [P(P(P+P²)P²)+P(4+4P)(1+P⁴)].

This replaces the square-root dependence on scaled sensor dosage in
398 by a linear one without a bound on regulator dosage. Thus along
any failures with KE/(N+O) tending to zero, dilution is at most of
the same order. Neither this estimate nor 189 proves convergence at
every smaller dilution.

## Reconstruct before bounding the feedback

Write θ=y*/Y. For any compact invariant core with a≤Q throughout,
[center_collapse](lean/NetSlowCoreAxisCenterGlobal.lean) proves it is
a singleton if GQ<(1−θ)m. For the total dosage test take Q=E
and use my*≤FE.

Use the six centered rows of 189 at their joint weighted maximum M,
with the weight of row 4 at most one. For deviations from equilibrium,
the differences of row 0 with rows 3 and 4 are exactly (1−θ) times
the mobile EnvZ and pooled OmpR-P deviations. Thus [both pools](lean/NetSlowCoreAxisCenterPools.lean)
are bounded in absolute value by B=2M/(1−θ). The ATP peak bounds
the ATP-bound deviation by 2CB/(D+F+m). The a+h peak and removal
balance now bound the h deviation by B+2CB/(D+F+m). Hence

    (1−θ)|Δy| ≤ C₀ M.

This [physical output estimate](lean/NetSlowCoreAxisCenterOutput.lean)
allows the [peak argument](lean/NetSlowCoreAxisCenterCore.lean) to
retain the factor β in the common forcing KβaΔy. Use the
[balanced comparison](lean/NetSlowCoreAxisCenterTest.lean) of 189 with
effective bound Qβ C₀/(1+θ) in place of E. Indeed
(L+m+KY)/(L+m+θKY)≤1+KY/L. This gives strict decrease
at an active row whenever M>0, forcing equality to equilibrium.
