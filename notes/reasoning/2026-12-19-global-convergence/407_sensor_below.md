# Uniform global stability for scarce EnvZ below the set point

[scarce_sensor_below](lean/NetSlowCoreAxisSensorBelow.lean) fixes the
exchange window W of [396](396_uniform_slow.md) and any l>0.
A single ε>0 gives global asymptotic stability from all nonnegative
starts at every positive growth rate whenever

    KE < ε(N+O),    y* ≤ (1−l)Y.

The output is free OmpR-P at equilibrium. There is no constraint on
OmpR dosage, the transfer rates, or removal dissociation N. This gives
the scarce sensor side of [125](125_uniform_axes.md) below any fixed
fraction of the set point. In particular large regulator pools cannot
sustain oscillations in this range even when growth becomes very slow.
The cutoff is existential and may deteriorate as l tends to zero.

## Bounding internal redistribution

By [402](402_output_floor.md) and KY≤W⁴(N+O) we may assume
θ=y*/Y is bounded away from zero. Shrink l so l≤θ≤1−l.
By 396 we may bound 2/J above. Use the normalization of
[406](406_bound_demand.md). Write H,X,T for the signed normalized
deviations in h,a+h,−t and Z,U for those in the mobile sensor and
total phosphorylated regulator pools. The [sensor equations](lean/NetSlowCoreAxisSensorRows.lean)
are

    H' = Ky*(X−H) − (N+O+m)H + Ka(U−H),
    X' = A(H−X) + B(T+Z−X) − mX,
    T' = C(X−Z−T) − (D+F+m)T.

For ν>0 small in terms of W, let the three readings be H,X/(1+ν),T.
If the largest reading exceeds 1/4 and |Z|≤ν/4, its derivative is
[strictly below −d](lean/NetSlowCoreAxisSensorDrift.lean) for a
uniform d>0. Indeed 2νKy*≤N+O and 2νC≤D. Since |U|≤2/l,
32KE≤l(N+O) makes KaU≤(N+O)/16. These are the
[required margins](lean/NetSlowCoreAxisSensorMargin.lean). All
readings have a [common upper bound](lean/NetSlowCoreAxisSensorCap.lean)
B₀=2(1+2W)/l from the pool estimates.

## A logarithmic penalty

Let D₀ be the weighted mean in [405](405_six_deficits.md). For
error allowance at most t, its slope satisfies D₀'≥−C₀(D₀+t)
with C₀ fixed by the window and l. Choose 0<a₀≤1/4 sufficiently
small that the drift estimate holds with d=a₀C₀. Maximize over
the invariant core and each reading r the [score](lean/NetSlowCoreAxisBarrier.lean)

    r − a₀ log((D₀+t)/t).

If H>1/2 where D₀≤t, the maximum exceeds 1/4. At the maximum
r>1/4 and D₀≤t exp(B₀/a₀). Choose t small enough that this forces
|Z|≤ν/4 by [interior_mobile](lean/NetSlowCoreAxisSensorChoice.lean).
The derivative of the score is then strictly negative, impossible
on a complete trajectory through a maximum. Thus
[H≤1/2](lean/NetSlowCoreAxisSensorBarrier.lean) whenever D₀≤t.

Finally shrink the dosage cutoff so [406](406_bound_demand.md)
forces both H>1/2 and D₀≤t at a stationary zero deficit. This
[excludes](lean/NetSlowCoreAxisSensorExclude.lean) a nontrivial core
and gives [interior_stability](lean/NetSlowCoreAxisSensorGlobal.lean).
The argument still needs separation from θ=1.
